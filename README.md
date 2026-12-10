# Capillary Shielding and Optical Degradation Before a Model Tear-Film Breakup Threshold

> **Status: Preprint — not yet peer reviewed.** All formal Lean 4 theorems verify mathematical properties of the stated optical/physical models (`[propext, Classical.choice, Quot.sound]` only); numerical solvers and modeled witnesses are not clinical prescribing directives or regulatory clearances.

**Author:** Christopher Hamilton, O.D. (`christopherhamiltonresearch@gmail.com`)  

## Verified Key Findings
- **Dual Unmodified FormalGen Proof Artifacts (`84c9d2a5`):**
  - `continuous_chain` (`Dyn.lean`): 55 Lean 4.12.0 theorems and 100 audited declarations (`accepted = True`, zero `sorry`, standard axioms only), proving forward linear modal intertwining of the linearized capillary-equilibrium dimple ODE `da/dt = dJ_0 * q - k_cap * a` (`q = 1 - RH`) onto decoupled exponential relaxation.
  - `static_maps` (`Static.lean`): 29 Lean 4.12.0 theorems and 55 audited declarations (`accepted = True`, zero `sorry`, standard axioms only), proving humidity-scaled evaporation `J_evap = J_0*(1 - RH)`, flat-film breakup time `t_TBUT`, and air–tear OPD `(n_tear - 1)*delta_h`.
- **Lean 4.12.0 Fluid-Optical Theorems (`OptoFormalWave3.TearFilmWavefront` + `Projects.P11`, 12 audited theorems):**
  - Strict humidity monotonicity of TBUT, local lipid-defect breakup acceleration, strict capillary shielding below both unshielded flat-film growth and capillary ceiling `dJ / k_cap`, exact quartic width scaling (`w -> 2w` cuts `k_cap` by `1/16`), exact Maréchal Strehl collapse equivalence, and the same-state Maréchal pre-breakup inequality.
- **Independent Float64 JAX 4th-Order Lubrication PDE & 2D Fourier Wave Optics (`bwrap --unshare-net`, `20/20` checks passed, complete `12`-pair `(w_d, RH)` matrix):**
  - Exact discrete global mass conservation across 100% of executed pre-breakup steps `2.42e-16`; zero-surface-tension ablation error `5.93e-15`; uniform `r = 2.0` 3-grid PDE Celik GCI (`N = 64 -> 128 -> 256`): `h_min(5 s)` `p = 2.003`, GCI `0.038%`; `t_TBUT` `p = 2.006`, GCI `0.021%`.
  - Wave-optics Parseval `4.25e-16`, sampled Nyquist max `0.056 cycles/cell < 0.50`, 3-grid onset Strehl GCI `0.0025%` (`p = 1.50`).
  - **Quartic Capillary-Shielding Transition (`RH = 20%`):** Narrow micro-defects (`w_d = 0.035 mm`) persist `16.65 s` (`2.61x` local flat-film estimate `6.38 s`), whereas wide defects (`w_d = 0.60 mm`) rupture at `6.28 s` (`1.004x`).
  - **Pre-Breakup Optical Collapse (`w_d = 0.35 mm` vertical streak, `D = 4.0 mm` pupil):** Exact 2D Fourier Strehl drops below `0.50` at `1.65 s` (`25.7%` of model TBUT `6.44 s` at `RH = 20%`; `25.5%` at `RH = 50%`, fitted OPD curvature `+0.094`–`+0.125 D`), and by `t = 5.0 s` (`77.6%` of TBUT, `h_min = 1.19 um > 0.50 um`) generates `19.8x` across-streak horizontal vs along-streak vertical MTF(15 cpd) blur anisotropy (`0.043` vs `0.850`) and `+0.31 D` fitted 1D quadratic OPD curvature.

---

## Licensing & Inquiries

Open-research repository (Apache-2.0). Commercial licensing inquiries: `christopherhamiltonresearch@gmail.com`.
