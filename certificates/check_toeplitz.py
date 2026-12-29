"""Rational finite tests of the spatial sign, boundary and full Ad integral."""
from fractions import Fraction as F
from math import factorial

N = 6
ix = range(N)
alpha = F(7, 5)
b0 = F(-5, 3)
a = {1: F(1), 2: F(-2, 7), 4: F(1, 9)}
da = {1: F(2, 5), 3: F(2, 9)}


def symbol(l):
    return a.get(abs(l), F(0))


def gauge(l, coeff=a):
    return -coeff.get(abs(l), F(0))/(2*alpha*l) if l else F(0)


def matrix(f):
    return tuple(tuple(F(f(i, j)) for j in ix) for i in ix)


def add(*terms):
    return matrix(lambda i, j: sum(M[i][j] for M in terms))


def scale(r, A):
    return matrix(lambda i, j: r*A[i][j])


def mul(A, B):
    return matrix(lambda i, j: sum(A[i][k]*B[k][j] for k in ix))


def comm(A, B):
    return add(mul(A, B), scale(-1, mul(B, A)))


def band_test():
    # Evaluate the true half-line products, with no second boundary at a finite cutoff.
    residuals = []
    boundary = 0
    for i in range(17):
        for j in range(17):
            def term(k):
                return (symbol(i-k)*gauge(k-j) - gauge(i-k)*symbol(k-j))
            half = sum(term(k) for k in range(max(i, j)+5))
            lower = -sum(term(k) for k in range(-4, 0))
            assert half == lower
            if lower:
                boundary += 1
                assert max(i, j) < 4
            # [V,X] = ({J,[T,X]} + {[J,X],T})/2
            lhs = sum(F(i+k, 2)*symbol(i-k)*gauge(k-j) -
                      F(j+k, 2)*gauge(i-k)*symbol(k-j)
                      for k in range(max(i, j)+5))
            rhs = F(i+j, 2)*lower + sum(
                ((i-k)*gauge(i-k)*symbol(k-j) +
                 symbol(i-k)*(k-j)*gauge(k-j))/2 for k in range(max(i, j)+5))
            assert lhs == rhs
            residuals.append(lhs)
    assert boundary > 0 and any(residuals)
    print("Toeplitz: 289 exact half-line entries, nonzero boundary entries", boundary)


def series_test():
    A = matrix(lambda i, j: alpha*i*i if i == j else 0)
    D = matrix(lambda i, j: b0*i if i == j else 0)
    V = matrix(lambda i, j: F(i+j, 2)*symbol(i-j))
    X = matrix(lambda i, j: gauge(i-j))
    dX = matrix(lambda i, j: gauge(i-j, da))
    B = matrix(lambda i, j: F(1, i+j+1))
    Z = matrix(lambda i, j: 0)
    I = matrix(lambda i, j: i == j)
    assert comm(A, X) == scale(-1, V)
    assert comm(A, scale(-1, X)) != scale(-1, V)
    assert comm(V, X) != Z and comm(X, dX) != Z
    P = add(D, V, B)
    # exp(hX) and its angular derivative by a product recurrence.
    E, dE = [I], [Z]
    for n in range(1, 9):
        dE.append(scale(F(1, n), add(mul(dX, E[-1]), mul(X, dE[-1]))))
        E.append(scale(F(1, n), mul(X, E[-1])))
    L = [scale((-1)**n, M) for n, M in enumerate(E)]
    def degree(M, n):
        if n < 0:
            return Z
        return add(*(mul(L[j], mul(M, E[n-j])) for j in range(n+1)))

    def ad_coefficient(M, n):
        for _ in range(n):
            M = comm(M, X)
        return scale(F(1, factorial(n)), M)

    for n in range(1, 9):
        direct = add(degree(A, n), degree(P, n-1))
        direct_im = add(*(mul(L[j], dE[n-j]) for j in range(n+1)))
        rhs = ad_coefficient(B, n-1)
        if n == 1:
            rhs = add(D, rhs)
        else:
            weighted = ad_coefficient(comm(V, X), n-2)
            rhs = add(rhs, scale(F(1, n), weighted),
                      scale(F(1, n-1), ad_coefficient(comm(D, X), n-2)))
            if n == 2:
                assert direct != add(rhs, scale(F(1, 2), weighted))
        rhs_im = scale(F(1, n), ad_coefficient(dX, n-1))
        assert direct == rhs and direct_im == rhs_im, n
    print("Toeplitz: all 8 rational matrix coefficients and derivatives agree")
    print("Toeplitz: rejected reversed spatial sign and unweighted remainder")


if __name__ == "__main__":
    band_test()
    series_test()

