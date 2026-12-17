# Capillary Shielding and Optical Degradation Before a Model Tear-Film Breakup Threshold

> **Status: Preprint — not yet peer reviewed.** All formal Lean 4 theorems verify mathematical properties of the stated reduced models (`[propext, Classical.choice, Quot.sound]` only); numerical thin-film and diffraction outputs are idealized model outputs with no regulatory clearance and are not clinical diagnostic devices or treatment directives.

**Author:** Christopher Hamilton, O.D. (ORCID [0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615); `christopherhamiltonresearch@gmail.com`)

[Paper (PDF)](paper/paper.pdf) · [Typst source](paper/paper.typ) · [Figure script](paper/make_figures.py) · [Results](evidence/results.json) · [Checks](evidence/checks.json) · [Expected gates](evidence/expected.json) · [Historical receipt](evidence/receipt.json) · [Lean audit](evidence/lean_audit.json) · [Lean proofs](lean/) · [License](LICENSE)

- **Preprint PDF (11 pages, v1.1.0):** [`paper/paper.pdf`](paper/paper.pdf) (SHA-256 `1b9c2ee4cf43341a1f30b99345c55ab3f5752d04a5b065bd05796f979f0ece3d`)
- **Zenodo DOI (`v1.1.0`):** [`10.5281/zenodo.25334310`](https://doi.org/10.5281/zenodo.25334310) (evergreen concept DOI: [`10.5281/zenodo.25059342`](https://doi.org/10.5281/zenodo.25059342); historical `v1.0.0`: [`10.5281/zenodo.25059343`](https://doi.org/10.5281/zenodo.25059343))

## Abstract
Fluorescein tear breakup time (TBUT) measures tear-film instability and not retinal image quality. We ask how far optical quality falls before a model film thins to a prescribed minimum of 0.50 µm. Lean 4 proofs cover reduced models. Drier air shortens the flat-film threshold time, capillary leveling keeps a linearized dimple below its unshielded growth and below a ceiling, and the exponential Maréchal approximation reaches a given Strehl ratio at an exact path error. Separate simulations solve a one-dimensional lubrication equation with evaporation and compute two-dimensional diffraction over a 4.0 mm pupil. At 20% relative humidity (RH), a streak of width 0.035 mm reaches the threshold at 16.65 s, 2.61 times its flat-film time. A streak of 0.60 mm needs 6.28 s, or 1.004 times. For a 0.35 mm streak, the Strehl ratio falls below 0.50 at about 1.65 s at 20% RH and 2.66 s at 50% RH, which is 25.7% and 25.5% of the model threshold time. At 20% RH and 4.0 s, the Maréchal approximation underestimates the computed Strehl ratio about twelvefold. At 5.0 s, modulation at 15 cycles per degree is 19.8 times higher along the streak than across it. These are outputs of an idealized model with an extruded streak. They do not estimate patient outcomes, and the study is not a diagnostic or treatment rule.

## Verified Key Findings (Idealized Reduced & Numerical Models — Not a Clinical Directive)
- **Dual Unmodified FormalGen Proof Artifacts (`84c9d2a5`):**
  - Dynamic artifact (`lean/FormalGenP11DynCertificate.lean`): 55 Lean 4.12.0 theorems and 100 audited declarations (including 14 from FormalGen's library; `accepted = True`, zero `sorry`, standard axioms only; 7 definedness theorems state only `True` and both compared dynamic routes use the same formula).
  - Static artifact (`lean/FormalGenP11StaticCertificate.lean`): 29 Lean 4.12.0 theorems and 55 audited declarations (including 8 from FormalGen's library; `accepted = True`, zero `sorry`, standard axioms only), covering humidity-scaled evaporation, flat-film threshold time, and air–tear OPD.
- **Library (`OptoFormalWave3.TearFilmWavefront`, 9 theorems) & Bridges (`Projects.P11`, 3 bridges; all 12 audited in `lean/Projects/P11Audit.lean`):**
  - The 3 bridges tie FormalGen's emitted maps to evaporation, flat-film threshold time, OPD, and the linearized modal map.
  - The 9 library theorems cover humidity monotonicity of flat-film time, defect-time factor `J_bg / J_def`, linearized dimple solution and strict capillary shielding bounds, `w^-4` single-rate scaling, linear OPD scaling and quarter-wave equivalence, exact Maréchal collapse equivalence, and the same-state Maréchal inequality (which compares two quantities in the same state and does not prove temporal order).
- **Independent Float64 JAX 1D Lubrication PDE & 2D Scalar Diffraction (`bwrap` sandbox, 20/20 recorded checks passed):**
  - **Checks & grid refinement (`64 -> 128 -> 256` film cells with `dt = 0.10 -> 0.05 -> 0.025 s`; `128 -> 256 -> 512` pupil columns at `2.0 s`):** Mean-thickness mass error approximately `2.42e-16` (gate `1e-12`), zero-surface-tension check approximately `5.93e-15`, Parseval error approximately `4.25e-16`, max phase slope approximately `0.056 cycles/cell` (gate `0.50`), phase-removal Strehl gain `4.26x` at `4.0 s`. Film joint refinement gives `p = 2.003` (fine GCI `0.038%`) for `h_min(5 s)` and `p = 2.006` (`0.021%`) for threshold time; diffraction refinement at `2.0 s` gives `p = 1.50` (`0.0025%`) for Strehl and `p = 0.61` (`0.238%`) for across-streak MTF(15 cpd).
  - **Capillary shielding (`20% RH` width sweep + 12-pair `(w_d, RH)` matrix):** At `20% RH`, `0.035 mm` persists `16.65 s` (`2.61x` flat-film `6.38 s`, 256 cells) while `0.60 mm` reaches `0.50 um` at `6.28 s` (`1.004x`, 128 cells). At `0.035 mm` and `75% RH`, the run ends at `55 s` without reaching `0.50 um` (`> 55.00 s`, ratio `> 2.695`). The stored `0.035 mm` trough at `4.0 s` (`0.286 um`) is about `245x` deeper than the single-rate reduced ceiling (`0.0012 um`) due largely to slowly decaying long periodic waves.
  - **Pre-breakup optical degradation (`0.35 mm` extruded vertical streak, `4.0 mm` pupil, `555 nm`):** Computed Strehl drops below `0.50` at interpolated `1.65 s` (`25.7%` of `6.44 s`, between `1.5` and `2.0 s` snapshots) at `20% RH` and `2.66 s` (`25.5%` of `10.45 s`, between `2.0` and `3.0 s` 1-s snapshots) at `50% RH`. At `20% RH` and `4.0 s`, Maréchal (`0.020`) underestimates computed Strehl (`0.235`) by `11.7x`, and across-streak MTF sits near an OTF sign change (`~0.00516` by interpolating `|OTF|` magnitudes vs `0.00472` if taking magnitude after linear interpolation), so assuming the absolute pupil-grid error estimated at `2.0 s` gives a conditional sensitivity band of `~133–216` around the `164.6x` ratio. At `5.0 s` (`77.6%` of threshold, `h_min = 1.19 um`), MTF(15 cpd) is `0.043` across vs `0.850` along (`19.8x`) with `+0.31 D` fitted OPD curvature.

## Verify Released Artifacts & Reproduce Figures/Paper (Offline)
To verify the integrity of the downloaded release files without rebuilding:

```bash
sha256sum -c SHA256SUMS
```

To regenerate the four pure vector figures (which verify 93 rounded receipt values, 18 gates, and recompute diffraction optics for three stored film profiles in NumPy) and manuscript PDF from source (requires Python 3.12+ with `numpy`, `matplotlib` — release PDFs were rendered with `matplotlib 3.11.2` and embed its producer string — the `Liberation Sans` system font, and `typst 0.15.1`):

```bash
python3 paper/make_figures.py
typst compile --root . --creation-timestamp 1797465600 paper/paper.typ paper/paper.pdf
```

External-environment proof & solver replay commands (not self-contained in this public archive; require the unbundled inputs listed below):

```bash
# Standalone JAX 1D lubrication + 2D diffraction worker:
python3 sim/p11_sandbox_worker.py /tmp/p11_raw.json
# Inside an external Lean 4.12.0 + Mathlib + FormalGen (Static & Dyn) project:
lake build OptoFormalWave3.TearFilmWavefront Projects.P11 Projects.P11Audit
# FormalGen proof generation (requires unbundled fgo.verify):
python3 sim/formalgen_p11.py
# Study driver (requires unbundled sandbox runner and standalone driver_summary.json files; parsed summaries are archived in evidence/results.json under formalgen_static/formalgen_dyn):
python3 sim/run_p11_study.py
# Historical full-replay entry point recorded in review/adversarial_review_receipt.json is the unbundled verify_p11.sh (while evidence/receipt.json records sim/verify_p11_open.sh).
```

*(Note on byte-for-byte regeneration and historical receipts: Using a different `matplotlib` version updates the PDF producer metadata inside `paper/figures/*.pdf` and changes the SHA-256 digests of regenerated PDFs relative to `SHA256SUMS`, even when plotted geometry matches. In `v1.1.0`, the two v1.0.0 raster PNGs `paper/fig1_p11_capillary_shielding_and_profiles.png` and `paper/fig2_p11_prebreakup_optics_and_gci.png` are replaced by four pure vector `paper/figures/*.pdf` files and remain preserved verbatim in Git tag `v1.0.0` and Zenodo `v1.0.0` `10.5281/zenodo.25059343`. The preserved `evidence/receipt.json` and v1.0.0 `SHA256SUMS` record different digests for `paper/paper.pdf` (`ab9fa60e...` vs `d54861f2...`), `paper/paper.typ` (`634f50a5...` vs `f0308e55...`), and `evidence/results.json` (`7f4cf1fa...` vs `02cdcb96...`), so `sim/verify_p11_open.sh` stops at `evidence/results.json` against those historical digests.)*

## Release History
- **v1.1.0 (2026-12-17):** Rewrites the manuscript to Rule 18 house style with clickable DOI and arXiv links across references (`paper/refs.yml`, preserving PubMed IDs and Celik `p. 078001`), replaces the two v1.0.0 raster PNGs with four pure `Liberation Sans` vector PDFs (`paper/make_figures.py`, verifying 93 values, 18 gates, and three recomputed optical states), adds the full 12-pair humidity-width table and `0.25`/`0.50 mm` widths, and corrects v1.0.0 inaccuracies on the unfinished `0.035 mm / 75% RH` run (`> 55.00 s`), 256-cell narrow-streak grids, 1.0-s snapshots at 50% RH, long-wave dimple depth (`~245x` reduced ceiling), `6.0 s` thickness deviation (`1.56–1.92 um`), threshold-step optical records, exact bridge scope (3 of 12 theorems) and same-state Maréchal theorem, 7 trivial `True` dynamic theorems and identical routes, null-adjacent `164.6x` MTF ratio sensitivity (`~133–216`), check categorization, receipt digest discrepancies, and missing rebuild inputs. All v1.0.0 Lean files, study code, and evidence receipts are preserved unchanged.
- **v1.0.0 (2026-12-09):** First public release (`10.5281/zenodo.25059343`).

## Citation
```bibtex
@misc{hamilton2026p11tearfilm,
  author    = {Hamilton, Christopher},
  title     = {Capillary Shielding and Optical Degradation Before a Model Tear-Film Breakup Threshold},
  year      = {2026},
  month     = dec,
  publisher = {Zenodo},
  version   = {1.1.0},
  doi       = {10.5281/zenodo.25334310},
  url       = {https://doi.org/10.5281/zenodo.25334310}
}
```

---

## Licensing & Inquiries

Open-research repository (Apache-2.0). Commercial licensing inquiries: `christopherhamiltonresearch@gmail.com`.
