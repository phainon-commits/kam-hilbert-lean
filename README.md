# KAM · Two-channel Hilbert dynamics

This verification project continues the v40 fixed-gap construction. The new proof starts in `src/Flow41.lean`. Main goals are `KAMDrift.MatrixNF.Wiener40.original_flow41` and `KAMDrift.MatrixNF.double40_original_flow41`. The candidate flow solves the **reduced** equation on the selected balanced shell. Common spatial generators, arbitrary state-dependent perturbations and measure estimates are outside the scope of those Lean declarations.

`src/SpinCore.lean` collects independent identities and scalar bounds for the nonzero-radius Gram system. These include automatic reduction, the correction equation and a quadratic bootstrap. Analytic existence of a family of invariant tori requires additional arguments.

The historical sources in `base/` come from KAM-Return-v40. The three largest v37 groups are separated at complete source sections. Read `origin.json` for the grouping and original checksums. The fixed toolchain and Mathlib revision are in `lean-toolchain` and `lake-manifest.json`. No proof placeholders or new axioms are permitted.

See the Actions run attached to the exact commit for build, axiom audit, replay status and exclusions. The relaxed status of one stage never stands for verification of the next one. Only project objects may be reused via a source-keyed baseline cache. The extension is built anew on every verification run.

