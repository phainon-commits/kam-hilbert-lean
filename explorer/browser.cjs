const assert=require("node:assert/strict"),{chromium}=require("playwright-core");
const {pathToFileURL}=require("node:url");
async function main(){
  const browser=await chromium.launch({executablePath:process.argv[2],headless:true});
  try{
    const page=await browser.newPage({viewport:{width:1280,height:960},locale:"zh-CN"});
    const errors=[],network=[];
    page.on("pageerror",e=>errors.push(String(e)));
    page.on("request",r=>{if(!r.url().startsWith("file:")) network.push(r.url())});
    await page.goto(pathToFileURL(__dirname+"/KAM-Return-v41.html").href);
    const state=async (s,n)=>{
      assert.equal(await page.locator("body").getAttribute("data-state"),s);
      assert.equal(await page.locator("circle.match").count(),n);
      assert(!await page.locator("#feedback").isVisible());
    };
    const layout=async w=>{
      await page.setViewportSize({width:w,height:w>800?960:844});
      await page.evaluate(()=>document.fonts.ready);
      assert(await page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth));
      if(w===1280 || w===390) await page.screenshot({path:"preview-"+w+".png",fullPage:true});
    };
    await state("double",2);
    assert.match(await page.locator("#resultNote").innerText(),/0\.01640/);
    for(const width of [1280,970,932,850,551,550,390,360,320]) await layout(width);
    await page.locator("#winding").press("Home");
    assert.equal(await page.locator("#windPair").innerText(),"k = (17, −12)");
    for(let n=0;n<=23;n++){
      if(n) await page.locator("#winding").press("ArrowRight");
      assert.equal(await page.inputValue("#winding"),String(n));
      const m=await page.locator("#newMass").innerText();
      assert.match(m,/^0\.[0-9]{42}$/);
      assert.notEqual(m,await page.locator("#limitMass").innerText());
      assert(await page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth));
    }
    await state("double",2);
    await page.click("[data-x='0.04']");
    await state("single",1);
    assert.equal(await page.locator("#full").getAttribute("aria-pressed"),"true");
    assert(await page.locator("#close").isDisabled());
    await page.click("[data-x='0.305']");
    await state("above",0);
    await page.fill("#x","0.3031893729272946");
    await page.press("#x","Enter");
    await state("peak",0);
    await page.fill("#x","0.29032085");
    await page.click("#enter");
    await state("edge",1);
    const pasted="0.30000000000000000000001";
    await page.fill("#x",pasted);
    await page.press("#x","Enter");
    assert.equal(await page.inputValue("#x"),pasted);
    assert(await page.locator("#feedback").isVisible());
    assert.equal(await page.locator("#chosen").innerText(),"|ε| = 0.29032085");
    await page.fill("#x","-0.5");
    await page.click("#enter");
    assert(await page.locator("#feedback").isVisible());
    assert.equal(await page.locator("#chosen").innerText(),"|ε| = 0.29032085");
    await page.fill("#x","0.3000000000000000000000");
    await page.click("#enter");
    await state("double",2);
    assert(await page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth));
    await page.click("[data-x='0.30']");
    await page.click("#full");
    await page.click("#close");
    assert.equal(await page.locator("#close").getAttribute("aria-pressed"),"true");
    await page.locator("#slider").press("ArrowLeft");
    assert.equal(await page.inputValue("#x"),"0.29999");
    await state("double",2);
    await page.locator("#slider").press("Home");
    await state("single",1);
    await page.locator("#slider").press("End");
    await state("above",0);
    assert.deepEqual(errors,[]);
    assert.deepEqual(network,[]);
    console.log("Chrome verified nine viewport widths, five outcomes, 24 windings, rejected long paste, 22 decimals, invalid input, keyboard, zoom. No network requests.");
  }finally{await browser.close()}
}
main().catch(e=>{console.error(e);process.exitCode=1});
