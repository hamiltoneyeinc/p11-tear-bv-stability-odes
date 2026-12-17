// Compile from the repository root: typst compile --root . --creation-timestamp 1797465600 paper/paper.typ paper/paper.pdf
#import "opto_paper.typ": opto_paper, R, doi_link, toprule, midrule, bottomrule

#let data = json("../evidence/results.json")
#let expected = json("../evidence/expected.json")
#let receipt = json("../evidence/receipt.json")
#let checks = json("../evidence/checks.json")
#let audit = json("../evidence/lean_audit.json")
#let review = json("../review/adversarial_review_receipt.json")
#let limits = expected.checks
#let sim = data.sim
#let summary = sim.summary

#let sci(value) = {
  let (mantissa, exponent) = value.split("e")
  $#mantissa times 10^(#int(exponent))$
}
#let pow10(x) = $10^(#int(calc.round(calc.log(x))))$

// Print the magnitude of a float with a fixed number of decimals.
#let fixed(x, digits) = {
  let unit = calc.pow(10, digits)
  let scaled = int(calc.round(calc.abs(x) * unit))
  let fraction = str(calc.rem(scaled, unit))
  str(calc.quo(scaled, unit)) + "." + "0" * (digits - fraction.len()) + fraction
}
#let whole(x) = str(int(calc.round(x)))

// Theorem and audit counts come from the Lean sources and must match the receipts.
#let count_lines(path, prefix) = read(path).matches(regex("(?m)^" + prefix)).len()
#let theorem_names(path) = read(path).matches(regex("(?m)^theorem (\\w+)")).map(m => m.captures.first())
#let static_path = "../lean/FormalGenP11StaticCertificate.lean"
#let dyn_path = "../lean/FormalGenP11DynCertificate.lean"
#let library_path = "../lean/OptoFormalWave3/TearFilmWavefront.lean"
#let bridge_path = "../lean/Projects/P11.lean"
#let n_static = count_lines(static_path, "theorem ")
#let n_static_audit = count_lines(static_path, "#print axioms ")
#let n_static_upstream = count_lines(static_path, "#print axioms FormalGen\\.")
#let n_dyn = count_lines(dyn_path, "theorem ")
#let n_dyn_audit = count_lines(dyn_path, "#print axioms ")
#let n_dyn_upstream = count_lines(dyn_path, "#print axioms FormalGen\\.")
#let n_dyn_trivial = count_lines(dyn_path, "theorem .*: True := by")
#let n_library = count_lines(library_path, "theorem ")
#let n_bridge = count_lines(bridge_path, "theorem ")
#let n_audited = count_lines("../lean/Projects/P11Audit.lean", "#print axioms ")
#assert.eq((str(n_static), str(n_static_audit)), (R(data, "fg_static_theorems"), R(data, "fg_static_audited")))
#assert.eq((str(n_dyn), str(n_dyn_audit)), (R(data, "fg_dyn_theorems"), R(data, "fg_dyn_audited")))
#assert.eq(str(n_library + n_bridge), R(data, "custom_lean_count"))
#assert.eq((n_static, n_static_audit, n_static_upstream), (29, 55, 8))
#assert.eq((n_dyn, n_dyn_audit, n_dyn_upstream, n_dyn_trivial), (55, 100, 14, 7))
#assert.eq((n_library, n_bridge, n_audited), (9, 3, 12))
#assert.eq((audit.audited_count, receipt.custom_lean_theorems), (n_audited, n_audited))
#assert.eq((receipt.formalgen_static.theorems, receipt.formalgen_static.audited), (n_static, n_static_audit))
#assert.eq((receipt.formalgen_dyn.theorems, receipt.formalgen_dyn.audited), (n_dyn, n_dyn_audit))
#assert(audit.passed and receipt.formalgen_static.accepted and receipt.formalgen_dyn.accepted)
#assert.eq(data.lean_audit, audit)
#assert.eq(
  audit.axioms.keys().sorted(),
  (
    theorem_names(library_path).map(name => "OptoFormalWave3.TearFilmWavefront." + name)
      + theorem_names(bridge_path).map(name => "Projects.P11." + name)
  ).sorted(),
)
#for axioms in audit.axioms.values() { assert.eq(axioms, ("propext", "Classical.choice", "Quot.sound")) }
#assert.eq(receipt.files_sha256.at("lean/FormalGenP11StaticCertificate.lean"), data.formalgen_static.certificate_sha256)
#assert.eq(receipt.files_sha256.at("lean/FormalGenP11DynCertificate.lean"), data.formalgen_dyn.certificate_sha256)
#assert.eq(receipt.vendor_commit.slice(0, 8), R(data, "vendor_commit_short"))
// Each namespace wrapper must equal its artifact without the audit commands and with the prefix added.
#let wrapped(path, prefix) = {
  let text = read(path).split("\n").filter(line => not line.starts-with("#print axioms ")).join("\n")
  for name in ("LeanStaticComposition", "Generated") {
    text = text.replace("namespace " + name, "namespace " + prefix + "." + name)
    text = text.replace("end " + name, "end " + prefix + "." + name)
  }
  text.trim()
}
#assert(wrapped(static_path, "P11StaticFG") == read("../lean/Projects/P11StaticCert.lean").trim())
#assert(wrapped(dyn_path, "P11DynFG") == read("../lean/Projects/P11DynCert.lean").trim())

// Every gate must pass, and the observed values must lie inside the stored limits.
#assert.eq((limits.len(), checks.total_count, checks.passed_count), (18, 20, 20))
#assert(checks.all_passed and receipt.all_passed and checks.checks.values().all(c => c.passed))
#assert.eq((R(data, "checks_passed"), receipt.checks_passed), ("20/20", "20/20"))
#for (name, limit) in limits {
  let observed = checks.checks.at(name).observed
  let (kind, bound) = limit.pairs().first()
  assert(if kind == "must_be" { observed == bound } else if kind.starts-with("max") { observed <= bound } else { observed >= bound })
}
#assert.eq((review.initial_verdict, review.verdict, review.blocking_findings_closed.len()), ("BLOCKED", "APPROVED", 4))

// Rounded receipts must follow from the stored full-precision output.
#let sweep(width) = sim.width_sweep.find(r => r.wd_mm == width)
#let pair(width, rh) = sim.full_matrix_4x3.find(r => r.wd_mm == width and r.rh == rh)
#let dry(t) = sim.time_course_dry.find(r => r.t_s == t)
#let humid(t) = sim.time_course_50.find(r => r.t_s == t)
#let t_dry = summary.mid_0p35_dry_tbut_s
#let t_humid = summary.rh50_tbut_s
#for (key, value, digits) in (
  ("pde_hmin_p", sim.pde_gci.gci_hmin_5s.p_obs, 3),
  ("pde_hmin_gci_pct", sim.pde_gci.gci_hmin_5s.gci_fine_pct, 3),
  ("pde_tbut_p", sim.pde_gci.gci_tbut.p_obs, 3),
  ("pde_tbut_gci_pct", sim.pde_gci.gci_tbut.gci_fine_pct, 3),
  ("wave_s_p", sim.wave_gci.gci_strehl.p_obs, 2),
  ("wave_s_gci_pct", sim.wave_gci.gci_strehl.gci_fine_pct, 4),
  ("wave_m_p", sim.wave_gci.gci_mtf15_x.p_obs, 2),
  ("wave_m_gci_pct", sim.wave_gci.gci_mtf15_x.gci_fine_pct, 3),
  ("nyquist_max", summary.max_nyquist_cycles_per_cell, 3),
  ("tear_disable_ratio", 1 / dry(4.0).strehl_exact, 2),
  ("w0035_flat", sweep(0.035).t_flat_local_s, 2),
  ("dry_t_s50", summary.dry_t_strehl_half_s, 2),
  ("dry_s50_pct", 100 * summary.dry_t_strehl_half_s / t_dry, 1),
  ("rh50_t_s50", summary.rh50_t_strehl_half_s, 2),
  ("rh50_s50_pct", 100 * summary.rh50_t_strehl_half_s / t_humid, 1),
  ("rh20_s5", pair(0.35, 0.2).strehl_5s, 3),
  ("rh50_s5", pair(0.35, 0.5).strehl_5s, 3),
  ("rh75_s5", pair(0.35, 0.75).strehl_5s, 3),
  ("pb1p5_cyl", dry(1.5).equiv_cyl_D, 3),
  ("pb2_cyl", dry(2.0).equiv_cyl_D, 3),
  ("pb4_strehl", dry(4.0).strehl_exact, 3),
  ("pb4_marechal", dry(4.0).strehl_marechal, 3),
  ("pb4_aniso", dry(4.0).mtf15_y / dry(4.0).mtf15_x, 1),
  ("pb5_tbut_pct", 500 / t_dry, 1),
  ("pb5_aniso", dry(5.0).mtf15_y / dry(5.0).mtf15_x, 1),
) { assert.eq(fixed(value, digits), R(data, key).trim("+"), message: key) }

// Closed forms in micrometers, millimeters, and seconds.
#let (h0, h_crit, dn, lambda_um) = (expected.h0_um, expected.h_crit_um, expected.n_tear - 1, expected.wavelength_nm / 1000)
#let coefficient = expected.sigma_N_m / (3 * expected.mu_Pa_s)
#let mobility = coefficient * calc.pow(h0 * 1e-6, 3)
#let tau_cap(width) = calc.pow(width * 1e-3, 4) / mobility
#assert.eq(fixed(coefficient, 3), "11.538")
#for r in sim.width_sweep { assert(calc.abs(tau_cap(r.wd_mm) / r.tau_cap_s - 1) < 1e-9) }
#assert.eq((0.035, 0.35, 0.6).map(w => 1 / tau_cap(w)).zip((1, 4, 5)).map(((k, d)) => fixed(k, d)), ("329.7", "0.0330", "0.00382"))
#let width_at_rate(k) = fixed(1000 * calc.root(mobility / k, 4), 3)
#let sigma_half = lambda_um / (2 * calc.pi) * calc.sqrt(calc.ln(2))
#assert.eq((fixed(sigma_half, 5), fixed(sigma_half / dn, 4), fixed(100 * sigma_half / dn / h0, 2)), ("0.07354", "0.2182", "6.23"))
#let exit_time = fixed(calc.ln(1 / (1 - 10 / 16)) / 0.05, 2)
#assert.eq(exit_time, "19.62")
#let clear_mtf = {
  let nu = 15 / (expected.pupil_diam_mm * 1e-3 / (lambda_um * 1e-6) * calc.pi / 180)
  2 / calc.pi * (calc.acos(nu).rad() - nu * calc.sqrt(1 - nu * nu))
}
#assert.eq(fixed(clear_mtf, 4), "0.8485")
#let floor_share = whole(expected.J_bg0_um_s * 0.5 * 600) // rate check in tenths of um/min at 50% humidity
#assert.eq((floor_share, whole(expected.J_def0_um_s * 0.8 * 600)), ("36", "288"))

// Narrow streak at 4.0 s: the single-rate ceiling, the stored profile, and a linear sum over periodic waves.
#let drive = (expected.J_def0_um_s - expected.J_bg0_um_s) * 0.8
#let mean_bump(width) = calc.sqrt(2 * calc.pi) * width / 4
#let narrow = sim.profiles_4s.narrow_0p035.h_um
#let ceiling = drive * tau_cap(0.035)
#let trough = calc.max(..narrow) - calc.min(..narrow)
#let trough_mean = narrow.sum() / narrow.len() - calc.min(..narrow)
#let linear_trough = range(1, 65).map(n => {
  let k = 2 * calc.pi * n / 4
  let rate = mobility * calc.pow(1000 * k, 4)
  2 * drive * mean_bump(0.035) * calc.exp(-calc.pow(k * 0.035, 2) / 2) * (1 - calc.exp(-4 * rate)) / rate
}).sum()
#assert.eq((fixed(ceiling, 4), fixed(trough, 3), whole(trough / ceiling)), ("0.0012", "0.286", "245"))
#assert.eq((fixed(linear_trough, 2), fixed(trough_mean, 2)), ("0.21", "0.24"))

// Largest thickness deviation from the pupil mean at 6.0 s. The lower limit uses mass balance and the largest ratio
// of chord weight to uniform weight (4/pi). The upper limit uses the variance inequality for a bounded variable.
#let late = dry(6.0)
#let late_span = late.opd_pv_um / dn
#let late_mean = h0 - 6 * 0.8 * (expected.J_bg0_um_s + (expected.J_def0_um_s - expected.J_bg0_um_s) * mean_bump(0.35))
#let deviation_low = late_span - 4 / calc.pi * (late.h_max_um - late_mean)
#let deviation_high = (late_span + calc.sqrt(calc.pow(late_span, 2) - 4 * calc.pow(late.sigma_h_um, 2))) / 2
#assert(1.5 < deviation_low and deviation_high < 2.0)

// One of the twelve runs stops at its end time without reaching the threshold.
#let t_cap = 55.0
#let capped = sim.full_matrix_4x3.filter(r => r.t_tbut_s >= t_cap)
#assert.eq(capped.map(r => (r.wd_mm, r.rh)), ((0.035, 0.75),))
#assert.eq(str(sim.full_matrix_4x3.len()), R(data, "matrix_pairs_count"))
#let capped_ratio = fixed(calc.floor(capped.first().shielding_ratio * 1000) / 1000, 3)

// Pupil-grid error of the modulation at 2.0 s, applied to the ratio at 4.0 s.
#let mtf_error = sim.wave_gci.runs.at(1).mtf15_x - sim.wave_gci.gci_mtf15_x.f_ext
#let ratio_low = whole(dry(4.0).mtf15_y / (dry(4.0).mtf15_x + mtf_error))
#let ratio_high = whole(dry(4.0).mtf15_y / (dry(4.0).mtf15_x - mtf_error))
#let marechal_factor = fixed(dry(4.0).strehl_exact / dry(4.0).strehl_marechal, 1)
#assert.eq(marechal_factor, "11.7")

// Table rows
#let sweep_row(width, cells, prefix, tau_digits, ratio_digits) = {
  let r = sweep(width)
  let (tau, time, ratio) = (fixed(r.tau_cap_s, tau_digits), fixed(r.t_tbut_s, 2), fixed(r.shielding_ratio, ratio_digits))
  let strehl = fixed(r.strehl_4s, 3)
  if prefix != none {
    let keys = ("_tau", "_tbut", "_ratio", "_s4").map(name => R(data, prefix + name))
    assert.eq((tau, time, ratio, strehl), keys, message: prefix)
  }
  (
    fixed(width, if width < 0.1 { 3 } else { 2 }), cells, tau, fixed(r.t_flat_local_s, 2), time, ratio, strehl,
    fixed(r.mtf15_x_4s, 3), "+" + fixed(r.equiv_cyl_4s_D, 2),
  )
}
#let matrix_row(r) = {
  let done = r.t_tbut_s < t_cap
  (
    fixed(r.wd_mm, if r.wd_mm < 0.1 { 3 } else { 2 }),
    whole(100 * r.rh) + "%",
    fixed(r.t_flat_local_s, 2),
    if done { fixed(r.t_tbut_s, 2) } else { "> " + fixed(t_cap, 2) },
    if done { fixed(r.shielding_ratio, 3) } else { "> " + capped_ratio },
    fixed(r.strehl_5s, 3),
    fixed(r.mtf15_x_5s, 3),
    fixed(r.mtf15_aniso_5s, 2),
    "+" + fixed(r.equiv_cyl_5s_D, 2),
  )
}
#let state_row(humidity, r, end) = {
  assert(r.h_min_um > h_crit)
  (
    humidity, fixed(r.t_s, 1), fixed(100 * r.t_s / end, 1), fixed(r.h_min_um, 2), fixed(r.sigma_opd_um, 3),
    fixed(r.strehl_exact, 3), fixed(r.strehl_marechal, 4), fixed(r.mtf15_x, 4), fixed(r.mtf15_anisotropy, 1),
    "+" + fixed(r.equiv_cyl_D, 2),
  )
}

#let repo = "https://github.com/hamiltoneyeinc/p11-tear-bv-stability-odes"

#show: opto_paper.with(
  title: "Capillary Shielding and Optical Degradation Before a Model Tear-Film Breakup Threshold",
  running_title: "Capillary Shielding and Pre-Breakup Optics",
  subtitle: [Lean 4.12.0 Reduced-Model Proofs and Numerical Thin-Film Lubrication Coupled to 2D Scalar Diffraction],
  authors: ("Christopher Hamilton, O.D.",),
  affiliations: ("Hamilton Eye, Brandon, Florida, USA",),
  orcid: "0009-0007-5367-8615",
  email: "christopherhamiltonresearch@gmail.com",
  date: "December 17, 2026 (v1.1.0; first released December 9, 2026)",
  doi: "10.5281/zenodo.25334310",
  concept_doi: "10.5281/zenodo.25059342",
  keywords: (
    "tear film breakup",
    "lubrication PDE",
    "capillary leveling",
    "dry eye disease",
    "wavefront aberration",
    "Strehl ratio",
    "Fourier optics",
    "FormalGen",
    "Lean 4",
  ),
  abstract: [
    Fluorescein tear breakup time (TBUT) measures tear-film instability and not retinal image quality. We ask how far optical quality falls before a model film thins to a prescribed minimum of 0.50 µm. Lean 4 proofs cover reduced models. Drier air shortens the flat-film threshold time, capillary leveling keeps a linearized dimple below its unshielded growth and below a ceiling, and the exponential Maréchal approximation reaches a given Strehl ratio at an exact path error. Separate simulations solve a one-dimensional lubrication equation with evaporation and compute two-dimensional diffraction over a 4.0 mm pupil. At 20% relative humidity (RH), a streak of width 0.035 mm reaches the threshold at #R(data, "w0035_tbut") s, #R(data, "w0035_ratio") times its flat-film time. A streak of 0.60 mm needs #R(data, "w0600_tbut") s, or #R(data, "w0600_ratio") times. For a 0.35 mm streak, the Strehl ratio falls below 0.50 at about #R(data, "dry_t_s50") s at 20% RH and #R(data, "rh50_t_s50") s at 50% RH, which is #R(data, "dry_s50_pct")% and #R(data, "rh50_s50_pct")% of the model threshold time. At 20% RH and 4.0 s, the Maréchal approximation underestimates the computed Strehl ratio about twelvefold. At 5.0 s, modulation at 15 cycles per degree is #R(data, "pb5_aniso") times higher along the streak than across it. These are outputs of an idealized model with an extruded streak. They do not estimate patient outcomes, and the study is not a diagnostic or treatment rule.
  ],
)

= Introduction

Patients with evaporative dry eye disease may report fluctuating vision during sustained visual tasks. Wavefront studies have documented dynamic aberrations associated with tear-film instability @koh2002 @montesmico2005. Interferometric measurements indicate that evaporation through defects in the lipid layer drives local thinning and breakup of the precorneal film @nichols2005 @kingsmith2008 @kingsmith2013.

Thin-film lubrication theory describes the competition between evaporation and capillary leveling. Surface tension acts through a fourth-order operator that opposes the growth of a local dimple. It sets a length scale that separates small defects, which capillary flow refills, from wide defects, which thin almost as fast as the local evaporation rate allows @braun2012 @peng2014 @braun2015 @kingsmith2018.

A single TBUT value does not say how image quality changes between blinks. We therefore follow a model film and its optics together. Breakup here means that the minimum thickness reaches $h_"crit" = 0.50$ µm. This is a prescribed model threshold and not a clinical fluorescein breakup or a dry spot, and pre-breakup means strictly $h_"min" > h_"crit"$.

The study has two separate parts. First, Lean 4.12.0 proofs, with unmodified upstream FormalGen @marom2026, establish exact statements for reduced models: flat-film time, a linearized dimple, and the exponential Maréchal approximation @mahajan1983. Second, simulations of a nonlinear lubrication equation feed a scalar-diffraction model @goodman2005 for an idealized 4.0 mm pupil. They estimate how the streak width changes the threshold time (@fig:shield), how early the Strehl ratio falls, and how strongly contrast depends on direction. The proofs do not establish the simulation results.

#figure(
  image("figures/fig1_capillary_shielding.pdf", width: 100%),
  caption: [Capillary shielding in the model at 20% relative humidity. (a) Film thickness at 4.0 s for three streak widths $w_d$ (Gaussian standard deviation). Every film is still above the model threshold. Capillary flow keeps the narrow trough shallow, while the two wider streaks thin almost locally. (b) Time to the threshold for eight widths. Labels give the ratio to the flat-film time at the peak evaporation rate on the grid (dashed).],
) <fig:shield>

= Reduced Models

== FormalGen Compositions

Unmodified upstream FormalGen (commit #raw(R(data, "vendor_commit_short")), Apache-2.0) accepts two compositions under Lean 4.12.0 with Mathlib. The author supplied the map specifications. Both use SI units. They contain no `sorry` and depend only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

*Dynamic composition.* The state is the depth $a$ of a linearized dimple and a constant dryness factor $q = 1 - "RH"$, which prescribes the saturation deficit at fixed temperature and airflow:

$ (d a) / (d t) = Delta J_0 q - k_"cap" a, quad (d q) / (d t) = 0. $

The declared box is $k_"cap" in [0.05, 5.0]$ s#super[−1], $Delta J_0 in [0.1, 1.0]$ µm/s, $a in (-1, 10)$ µm, and $q in (0.05, 0.95)$, which includes the studied humidities and the start $a(0) = 0$. FormalGen checks that the linear map $(a, q) |-> (q, u)$ with $u = k_"cap" a - Delta J_0 q$ carries every solution in this box to the decoupled system $dot(q) = 0$, $dot(u) = -k_"cap" u$. The image lies in $(0.05, 0.95) times (-6 "µm/s", 50 "µm/s")$.

The artifact has #R(data, "fg_dyn_theorems") theorems and audits the axioms of #R(data, "fg_dyn_audited") declarations, #n_dyn_upstream of them from FormalGen's own library. Of these theorems, #n_dyn_trivial state only `True`, because the expressions they cover contain no division. The two compared routes use the same formula, so their proved equality adds no physical information.

Hand arithmetic, not Lean, gives two limits. The map is invertible on $RR^2$ for $k_"cap" > 0$. The box is not invariant: with $Delta J_0 = 1$ µm/s, $q = 0.8$, and $k_"cap" = 0.05$ s#super[−1], the dimple tends to 16 µm and leaves the box at $t = #exit_time$ s.

*Static composition.* The first map takes humidity to the evaporation rate and the flat-film threshold time. The second takes a thickness difference $Delta h$ to an optical path difference $W$ and its value in waves:

$ J = J_0 (1 - "RH"), quad t_"flat" = (h_0 - h_"crit") / J, quad W = (n_"tear" - 1) Delta h, quad W / lambda. $

The box is $h_0 in [2.5, 6.0]$ µm, $h_"crit" in [0.2, 1.0]$ µm, $J_0 in [0.1, 1.0]$ µm/s, $n_"tear" in [1.335, 1.339]$, $lambda in [500, 600]$ nm, $"RH" in [0.05, 0.90]$, and $Delta h in [0, 2.0]$ µm. The proved ranges are $J in [0.01, 1.0]$ µm/s, $t_"flat" in [1.5, 600]$ s, $W in [0, 0.70]$ µm, and $W\/lambda in [0, 1.40]$. The closed forms attain only 0.01 to 0.95 µm/s and 1.58 to 580 s. With the signed change $Delta h = h - h_"ref"$, a dimple of depth $a = h_"ref" - h$ gives $W = -(n_"tear" - 1) a$. This artifact has #R(data, "fg_static_theorems") theorems and #R(data, "fg_static_audited") audited declarations, #n_static_upstream of them from FormalGen's library.

== Companion Theorems

The library module `OptoFormalWave3.TearFilmWavefront` proves #n_library theorems, and `Projects.P11` adds #n_bridge bridges to FormalGen's emitted maps. The file `Projects/P11Audit.lean` audits the axioms of all #R(data, "custom_lean_count"), which @tbl:theorems states. The formulas are

$ k_"cap" (w) = (sigma h_0^3) / (3 mu w^4), quad a(t) = (Delta J) / k_"cap" (1 - e^(-k_"cap" t)), quad S_"Mar" (s) = exp(-((2 pi s) / lambda)^2), $

where $sigma$ is surface tension, $mu$ is viscosity, $w$ is a nominal width, and $s$ is the root-mean-square (RMS) path error over the pupil after removal of the mean.

#figure(
  table(
    columns: (2.62in, 1fr),
    align: left + top,
    toprule,
    table.header([*Lean theorem*], [*Proved statement*]),
    midrule,
    [`evap_rate_pos_and_antitone_rh`],
    [For $J_0 > 0$ and $"RH"_1 < "RH"_2 < 1$, $0 < J("RH"_2) < J("RH"_1)$.],
    [`flat_tbut_strict_mono_rh`],
    [If also $h_"crit" < h_0$, drier air gives a strictly shorter $t_"flat"$.],
    [`lipid_defect_breakup_acceleration`],
    [For $h_"crit" < h_0$ and $0 < J_"bg" < J_"def"$, the defect has the shorter flat-film time. The ratio of the two times is exactly $J_"bg" \/ J_"def"$.],
    [`capillary_dimple_ode_exact_solution`],
    [For $k_"cap" != 0$, $a(0) = 0$ and $dot(a) = Delta J - k_"cap" a$ at every $t$.],
    [`capillary_shielding_strict_bound`],
    [For $Delta J, k_"cap", t > 0$, $0 < a(t) < Delta J t$ and $a(t) < Delta J \/ k_"cap"$.],
    [`capillary_quartic_width_scaling`],
    [For $sigma, mu, h_0, w > 0$, doubling $w$ divides $k_"cap"$ by 16 and multiplies $Delta J \/ k_"cap"$ by 16.],
    [`opd_linear_thickness_scaling`],
    [For $n_"tear" > 1$, $W$ increases strictly with $Delta h$, and $lambda\/4 <= W$ if and only if $lambda \/ (4(n_"tear" - 1)) <= Delta h$.],
    [`marechal_strehl_collapse_iff`],
    [For $s >= 0$, $lambda > 0$, and $0 < S_"crit" <= 1$, $S_"Mar" (s) <= S_"crit"$ if and only if $lambda / (2 pi) sqrt(-ln S_"crit") <= s$.],
    [`pre_breakup_optical_collapse_criterion`],
    [For $n_"tear" > 1$, $lambda > 0$, $0 < S_"crit" <= 1$, and $sigma_h >= 0$, if $h_"crit" < h_"min"$ and the RMS thickness variation $sigma_h$ is at least $lambda / (2 pi (n_"tear" - 1)) sqrt(-ln S_"crit")$, then $S_"Mar" <= S_"crit"$ and $h_"crit" < h_"min"$ hold in that same state.],
    midrule,
    [`p11_fg_static_bridge_tbut_and_opd`],
    [On the static box, the emitted $J$, $W$, and $t_"flat"$ equal the library formulas, $t_"flat" >= 1.5$ s, and $W \/ lambda <= 1.4$.],
    [`p11_fg_static_bridge_dry_air_penalty`],
    [On the static box, lower humidity gives a strictly shorter emitted $t_"flat"$.],
    [`p11_fg_dyn_bridge_capillary_equilibrium`],
    [On the dynamic box, the emitted map equals $(q, k_"cap" a - Delta J_0 q)$ and stays in the modal box.],
    bottomrule,
  ),
  caption: [Machine-checked companion theorems (Lean 4.12.0). Names that begin with `p11` belong to `Projects.P11`, and all others belong to the library module. Every proof uses standard axioms only and contains no `sorry`.],
) <tbl:theorems>

== Proof Limits

*Bridges.* The bridges cover flat-film time, evaporation, path difference, and the modal map. The dimple solution, the shielding bound, the width scaling, and both Maréchal results are library theorems that no bridge ties to an emitted map.

*Same state, not first event.* The last library theorem compares two quantities in one state. It has no time variable. It does not prove which event comes first, and it bounds the Maréchal formula and not the computed Strehl ratio. At $lambda = 555$ nm and $n_"tear" = 1.337$, $S_"crit" = 0.50$ corresponds to $s = #fixed(sigma_half, 5)$ µm, or $sigma_h = #fixed(sigma_half / dn, 4)$ µm. This is #fixed(100 * sigma_half / dn / h0, 2)% of a 3.50 µm film.

*Single rate.* The scaling $k_"cap" prop w^(-4)$ holds for one nominal rate at fixed $h_0$, $mu$, and $sigma$, consistent with capillary scaling in the literature @peng2014 @kingsmith2018. A Gaussian streak contains many waves, and the nonlinear threshold time does not scale as $w^4$. The FormalGen range of $k_"cap"$ corresponds to nominal widths of about #width_at_rate(5.0) to #width_at_rate(0.05) mm. It includes the simulated widths 0.15 and 0.25 mm. Streaks of 0.035, 0.35, and 0.60 mm have nominal rates of about 330, 0.0330, and 0.00382 s#super[−1] and lie outside it.

= Numerical Method

== Lubrication Solver

We solve a one-dimensional lubrication equation with evaporation @braun2012 @peng2014 in double-precision JAX:

$ (partial h) / (partial t) + partial / (partial x) (sigma / (3 mu) h^3 (partial^3 h) / (partial x^3)) = -J(x, "RH"). $

The domain $x in [-2, 2]$ mm is periodic and as wide as the pupil. The model inputs are $h_0 = 3.50$ µm, $sigma = 45$ mN/m, and $mu = 1.3$ mPa·s, so $sigma \/ (3 mu) = #fixed(coefficient, 3)$ m/s. The evaporation rate is a background with a Gaussian peak of standard deviation $w_d$:

$ J(x, "RH") = (1 - "RH") [J_"bg" + (J_"def" - J_"bg") sum_(m=-1)^1 exp(-1/2 ((x - m L) / w_d)^2)], quad L = 4.0 "mm". $

The sum over neighboring images reduces the discontinuity at the periodic seam to below $10^(-10)$. The background rate $J_"bg" = 0.12$ µm/s gives 3.6 µm/min at 50% RH @nichols2005. The peak rate $J_"def" = 0.60$ µm/s gives 28.8 µm/min at 20% RH @kingsmith2008 @kingsmith2013.

With curvature $kappa_i = (h_(i+1) - 2 h_i + h_(i-1)) \/ Delta x^2$, the conservative flux between cells is

$ q_(i + 1\/2) = sigma / (3 mu) (h_i^3 + h_(i+1)^3) / 2 (kappa_(i+1) - kappa_i) / (Delta x). $

Each Crank-Nicolson step uses five Newton iterations with an automatically differentiated Jacobian. The number of iterations is fixed, and the code applies no convergence test. A run stops at the first step with $h_"min" <= h_"crit"$, and linear interpolation across that step gives the threshold time, which the receipts label $t_"TBUT"$.

Streaks of 0.08 mm or less use 256 cells, and wider ones use 128 cells, all with a step of 0.05 s. The optical time course at 20% RH uses 256 cells and 0.025 s, and the one at 50% RH uses 256 cells and 0.05 s. For the narrowest streak, $2 w_d$ spans only about 4.5 cells. The flat-film reference therefore uses the largest rate at a cell center, which gives #R(data, "w0035_flat") s instead of the continuum 6.25 s.

== Diffraction Model

Trigonometric interpolation maps the film to 256 pupil columns. The film is uniform along the vertical axis $y$, so the pupil field is

$ U(x_i, y_j) = A_(j i) exp((2 pi i) / lambda W(x_i, t)), quad W = (n_"tear" - 1)(h - macron(h)), $

with $lambda = 555$ nm and $macron(h)$ the mean over the pupil. The weight $A_(j i)$ is the fraction of the cell height inside the circular pupil at the column midpoint. Zero padding to 1024×1024 samples and a fast Fourier transform give the point-spread function. The Strehl ratio is the highest intensity at fixed focus divided by that of the same pupil without aberration. We also report the modulation transfer function (MTF) at 15 cycles per degree (cpd) across the streak (horizontal) and along it (vertical). The worker computes each 1D MTF by taking the magnitude of the normalized optical transfer function (OTF) on the discrete frequency grid first and then linearly interpolating those magnitudes to 15 cpd. Near a sign change of the OTF, that order of operations matters: at 4.0 s on the 256-column pupil, the adjacent normalized horizontal OTF samples are approximately +0.000470 and −0.009375, so interpolating magnitudes yields 0.005164 (giving the 164.6× ratio), whereas taking the magnitude after linear interpolation would yield 0.004720.

The fitted path curvature is the weighted least-squares value

$ C = (2 "Cov"(W, x^2)) / ("Var"(x^2)) quad "for" quad W approx c_0 + C x^2 / 2. $

It is a wavefront diagnostic and not a phoropter refraction.

Snapshots are taken every 0.5 s at 20% RH and every 1.0 s at 50% RH. Linear interpolation between them gives the time at which the Strehl ratio first falls to 0.50. Only states with $h_"min" > h_"crit"$ are reported as pre-breakup. The receipts also hold optics for the first step at or below the threshold. Those states enter only the Parseval and phase-slope maxima in @tbl:checks.

== Numerical Checks

@tbl:checks lists the main checks, and @tbl:grid and @fig:refine show grid refinement.

#figure(
  table(
    columns: (2.5fr, 1.6fr, 1.3fr),
    align: left + top,
    toprule,
    table.header([*Check*], [*Result*], [*Gate*]),
    midrule,
    [Relative error of mean thickness against evaporated volume (normalized by $h_0$)], [approximately #sci(R(data, "mass_err_max"))], [at most #pow10(limits.pde_mass_conservation_max_err.max_err)],
    [No surface tension, max cell error against exact thinning at 5.0 s (normalized by $h_0$)], [approximately #sci(R(data, "zero_sigma_err"))], [at most #pow10(limits.pde_zero_sigma_ablation_max_err.max_err)],
    [Relative Parseval error of the transform], [approximately #sci(R(data, "parseval_max"))], [at most #pow10(limits.parseval_max_rel_err.max_err)],
    [Largest sampled phase slope (cycles per pupil cell)], [approximately #R(data, "nyquist_max")], [under #fixed(limits.wave_optics_nyquist_safe.max_cycles_per_cell, 2)],
    [Strehl gain when the tear phase is removed at 4.0 s], [#R(data, "tear_disable_ratio") times], [at least #fixed(limits.wave_optics_tear_phase_disable_ratio.min_ratio, 1) times],
    bottomrule,
  ),
  caption: [Implementation checks. The mass error covers every executed step of the runs with surface tension, and the run without it is checked separately. The phase slope is a finite difference between pupil columns and does not bound the error at the hard pupil edge.],
) <tbl:checks>

*Film refinement.* Grid and time step are halved together for the 0.35 mm streak at 20% RH. Following #cite(<celik2008>, form: "prose"), the observed orders are #R(data, "pde_hmin_p") and #R(data, "pde_tbut_p"), and the fine-grid convergence index (GCI) is approximately #R(data, "pde_hmin_gci_pct")% for the minimum thickness at 5.0 s and #R(data, "pde_tbut_gci_pct")% for the threshold time. No refinement study of the narrowest streak is stored. The review record reports 16.65 s at both 256 and 1024 cells, but the output of that comparison is not public.

#figure(
  table(
    columns: (2.5fr, 1fr, 1fr, 1fr, 0.8fr, 1fr),
    align: (left, center, center, center, center, center),
    toprule,
    table.header([*Output*], [*Coarse*], [*Medium*], [*Fine*], [*Order $p$*], [*Fine GCI (%)*]),
    midrule,
    [Minimum thickness at 5.0 s (µm)], R(data, "pde_hmin_f3"), R(data, "pde_hmin_f2"), R(data, "pde_hmin_f1"), R(data, "pde_hmin_p"), R(data, "pde_hmin_gci_pct"),
    [Threshold time (s)], R(data, "pde_tbut_f3"), R(data, "pde_tbut_f2"), R(data, "pde_tbut_f1"), R(data, "pde_tbut_p"), R(data, "pde_tbut_gci_pct"),
    midrule,
    [Strehl ratio at 2.0 s], ..sim.wave_gci.runs.map(r => fixed(r.strehl, 6)), R(data, "wave_s_p"), R(data, "wave_s_gci_pct"),
    [MTF across the streak at 2.0 s], ..sim.wave_gci.runs.map(r => fixed(r.mtf15_x, 6)), R(data, "wave_m_p"), R(data, "wave_m_gci_pct"),
    bottomrule,
  ),
  caption: [Three-grid studies with a refinement ratio of 2 for the 0.35 mm streak at 20% RH. Film rows use 64, 128, and 256 cells with steps of 0.10, 0.05, and 0.025 s. Optical rows use 128, 256, and 512 pupil columns on the finest film.],
) <tbl:grid>

*Optical refinement.* The Strehl ratio converges with order #R(data, "wave_s_p"). The MTF across the streak converges slowly, with order #R(data, "wave_m_p"), and no gate applies to that order. At 2.0 s the 256-column value lies about #fixed(mtf_error, 4) above its extrapolate. The stored study does not refine the pupil at 4.0 s, where the MTF itself is only about #fixed(dry(4.0).mtf15_x, 5).

#figure(
  image("figures/fig2_refinement.pdf", width: 100%),
  caption: [Grid refinement for the 0.35 mm streak at 20% RH. Each curve shows the distance from its own Richardson extrapolate. (a) Both film outputs follow second order. (b) The Strehl ratio converges with order #R(data, "wave_s_p"), and the MTF across the streak with order #R(data, "wave_m_p") only.],
) <fig:refine>

*Clear pupil.* The MTF along the streak is fixed by the extruded geometry at #R(data, "pb4_mtfy"), the diffraction-limited value of the discrete pupil. The analytical value for a clear 4.0 mm pupil at 15 cpd is #fixed(clear_mtf, 4).

= Results

== Capillary Shielding

At 20% RH, the threshold time falls steadily as the streak widens (@tbl:sweep). The 0.035 mm streak reaches 0.50 µm at #R(data, "w0035_tbut") s, #R(data, "w0035_ratio") times its flat-film reference. The 0.60 mm streak needs #R(data, "w0600_tbut") s, only #R(data, "w0600_ratio") times its reference.

#figure(
  table(
    columns: (0.9fr, 0.7fr, 1.1fr, 1fr, 1fr, 0.9fr, 0.9fr, 1fr, 1fr),
    align: center,
    toprule,
    table.header([*$w_d$ (mm)*], [*Cells*], [*Nominal $1\/k_"cap"$ (s)*], [*Flat film (s)*], [*Model (s)*], [*Ratio*], [*Strehl at 4 s*], [*MTF across, 4 s*], [*Curvature, 4 s (D)*]),
    midrule,
    ..sweep_row(0.035, "256", "w0035", 4, 2),
    ..sweep_row(0.05, "256", "w0050", 3, 2),
    ..sweep_row(0.08, "256", "w0080", 3, 2),
    ..sweep_row(0.15, "128", "w0150", 2, 2),
    ..sweep_row(0.25, "128", none, 2, 2),
    ..sweep_row(0.35, "128", "w0350", 1, 3),
    ..sweep_row(0.5, "128", none, 1, 3),
    ..sweep_row(0.6, "128", "w0600", 1, 3),
    bottomrule,
  ),
  caption: [Width sweep at 20% RH. The nominal capillary time uses the initial film. Flat film is the threshold time at the largest evaporation rate on the grid. Ratios use unrounded times.],
) <tbl:sweep>

*Depth of the dimple.* The fixed-rate equation is a poor guide to the depth. For the 0.035 mm streak at 20% RH, it caps the dimple at about #fixed(ceiling, 4) µm. The simulated film at 4.0 s is #fixed(trough, 3) µm deep from rim to trough, about #whole(trough / ceiling) times that cap. The nominal rate describes one short wave. The Gaussian source also drives long waves that relax much more slowly, so the depression spreads far beyond the source (@fig:shield(a)).

A linear sum over all periodic waves at the initial thickness puts the trough about #fixed(linear_trough, 2) µm below the mean film at 4.0 s, against #fixed(trough_mean, 2) µm in the simulation. The cap is therefore a property of the reduced equation. It neither bounds the simulated film nor stops the background from thinning. As the whole film thins, the mobility $h^3$ also falls, and even this streak reaches the threshold.

*Humidity.* Moister air delays the threshold for the 0.35 mm streak from #R(data, "rh20_tbut") s at 20% RH to #R(data, "rh50_tbut") s at 50% and #R(data, "rh75_tbut") s at 75%. The continuum flat-film times at the peak rate are #fixed((h0 - h_crit) / (0.8 * expected.J_def0_um_s), 2), #fixed((h0 - h_crit) / (0.5 * expected.J_def0_um_s), 2), and #fixed((h0 - h_crit) / (0.25 * expected.J_def0_um_s), 2) s. @tbl:matrix gives all #R(data, "matrix_pairs_count") pairs. For widths from 0.15 to 0.60 mm, the ratio to the flat-film time also rises with humidity, because slower evaporation leaves capillary flow more time.

#figure(
  table(
    columns: (0.9fr, 0.8fr, 1fr, 1fr, 1fr, 1fr, 1fr, 1.1fr, 1.1fr),
    align: center,
    toprule,
    table.header([*$w_d$ (mm)*], [*RH*], [*Flat film (s)*], [*Model (s)*], [*Ratio*], [*Strehl at 5 s*], [*MTF across, 5 s*], [*MTF along / across*], [*Curvature, 5 s (D)*]),
    ..sim.full_matrix_4x3.chunks(3).map(group => (midrule, ..group.map(matrix_row).flatten())).flatten(),
    bottomrule,
  ),
  caption: [All twelve humidity-width pairs. The run for 0.035 mm at 75% RH ended at 55 s with the film still above the threshold, so its time and ratio are lower limits. At 5 s, every film is above the threshold.],
) <tbl:matrix>

One of the twelve runs never reaches the threshold. The film of 0.035 mm at 75% RH is still thicker than 0.50 µm when the run ends at 55 s. The stored threshold time for this pair is that end time, so it is a lower limit.

At 5.0 s, the fitted curvature of the 0.35 mm streak falls with humidity (#R(data, "rh20_cyl5"), #R(data, "rh50_cyl5"), and #R(data, "rh75_cyl5") D). The Strehl ratio does not follow the same order. Its values are #R(data, "rh20_s5"), #R(data, "rh50_s5"), and #R(data, "rh75_s5"), and the first is higher than the value of #R(data, "pb4_strehl") at 4.0 s.

== Early Strehl Loss

The optics fail long before the threshold (@fig:course). For the 0.35 mm streak at 20% RH, the computed Strehl ratio first falls below 0.50 at about #R(data, "dry_t_s50") s, #R(data, "dry_s50_pct")% of the #R(data, "w0350_tbut") s threshold time. At 50% RH it does so at about #R(data, "rh50_t_s50") s, #R(data, "rh50_s50_pct")% of #R(data, "rh50_tbut") s. The film has lost little thickness by then. At 20% RH, $h_"min"$ is still #fixed(dry(2.0).h_min_um, 2) µm at 2.0 s.

#figure(
  image("figures/fig3_time_course.pdf", width: 100%),
  caption: [Optical quality of the 0.35 mm streak before the model threshold. (a) At 20% RH, the computed Strehl ratio and the MTF across the streak fall early, while the MTF along the streak is fixed by the geometry. The open circle marks the interpolated crossing of 0.50. (b) Against relative time, the first crossings at 20% and 50% RH lie close together at #R(data, "dry_s50_pct")% and #R(data, "rh50_s50_pct")%.],
) <fig:course>

These times (#fixed(summary.dry_t_strehl_half_s, 3) and #fixed(summary.rh50_t_strehl_half_s, 3) s to three decimals) are interpolated between snapshots. The stored states alone place the crossing between 1.5 and 2.0 s (#fixed(150 / t_dry, 1)% to #fixed(200 / t_dry, 1)% of the threshold time) at 20% RH and between 2.0 and 3.0 s (#fixed(200 / t_humid, 1)% to #fixed(300 / t_humid, 1)%) at 50% RH. The fitted curvature at 20% RH is #R(data, "pb1p5_cyl") D at 1.5 s and #R(data, "pb2_cyl") D at 2.0 s.

== Maréchal Departure

While the path error is small, the Maréchal approximation follows the computed Strehl ratio (@fig:marechal(a)). At 2.0 s and 20% RH, it gives #fixed(dry(2.0).strehl_marechal, 3) against #fixed(dry(2.0).strehl_exact, 3). It then keeps falling, while the computed value levels off and partly recovers. At 4.0 s it gives #R(data, "pb4_marechal") against #R(data, "pb4_strehl"), a factor of #marechal_factor from unrounded values. The minimum thickness at that time is #R(data, "pb4_hmin") µm, more than three times $h_"crit"$.

The trough is narrow compared with the pupil. The outer film stays comparatively flat, so light through it still adds in phase at the image peak. The RMS path error averages over the trough and the flanks. It no longer determines the peak intensity in this regime.

#figure(
  image("figures/fig4_marechal_curvature.pdf", width: 100%),
  caption: [Two views of the 0.35 mm streak before the threshold. (a) Computed Strehl ratio against RMS path error. The states at 20% and 50% RH lie close to one curve, which leaves the Maréchal approximation (dashed) beyond about 0.1 µm. The arrow marks the gap at 20% RH and 4.0 s. (b) The fitted path curvature grows almost linearly with time, although the Strehl ratio does not fall steadily.],
) <fig:marechal>

== Directional Contrast

The streak blurs detail in one direction only. @tbl:states follows the 0.35 mm streak at 20% and 50% RH. At 20% RH and 5.0 s, #R(data, "pb5_tbut_pct")% of the threshold time, the minimum thickness is #R(data, "pb5_hmin") µm. The MTF at 15 cpd is then #R(data, "pb5_mtfx") across the streak and #R(data, "pb5_mtfy") along it, a ratio of #R(data, "pb5_aniso"). The fitted curvature is #R(data, "pb5_cyl") D.

#figure(
  table(
    columns: (0.7fr, 0.8fr, 1.2fr, 0.9fr, 0.95fr, 0.9fr, 1fr, 0.95fr, 1.05fr, 1.05fr),
    align: center,
    toprule,
    table.header([*RH*], [*Time (s)*], [*% of threshold*], [*$h_"min"$ (µm)*], [*RMS path (µm)*], [*Strehl*], [*Maréchal*], [*MTF across*], [*MTF along / across*], [*Curvature (D)*]),
    midrule,
    ..state_row("20%", dry(1.5), t_dry),
    ..state_row("20%", dry(2.0), t_dry),
    ..state_row("20%", dry(4.0), t_dry),
    ..state_row("20%", dry(5.0), t_dry),
    ..state_row("20%", dry(6.0), t_dry),
    midrule,
    ..state_row("50%", humid(2.0), t_humid),
    ..state_row("50%", humid(3.0), t_humid),
    ..state_row("50%", humid(5.0), t_humid),
    ..state_row("50%", humid(10.0), t_humid),
    bottomrule,
  ),
  caption: [Selected pre-breakup states of the 0.35 mm streak. The MTF along the streak is #R(data, "pb5_mtfy") in every state. Ratios near a null of the transfer function, as at 20% RH and 4.0 s, depend strongly on small errors.],
) <tbl:states>

The larger ratio of #R(data, "pb4_aniso") at 4.0 s needs care. There the MTF across the streak is close to a null (about #fixed(dry(4.0).mtf15_x, 5)), and the fitted curvature is #R(data, "pb4_cyl") D. If the pupil grid caused the same absolute error as at 2.0 s, the ratio could lie anywhere from about #ratio_low to #ratio_high. The size of this ratio is therefore not a robust result. Its direction follows from the geometry.

The stored trough also exceeds what v1.0.0 stated. At 20% RH and 6.0 s, the largest deviation from the mean pupil thickness lies between about #fixed(deviation_low, 2) and #fixed(deviation_high, 2) µm, as mass balance and the stored variance show. Its magnitude stays inside the static FormalGen range of 2.0 µm. The FormalGen box covers nonnegative differences only, and the deviation in the trough is negative.

= Scope and Limits

@tbl:scope separates what is proved, what is computed, and what remains open.

#figure(
  table(
    columns: (1.4in, 1fr),
    align: left + top,
    toprule,
    table.header([*Evidence layer*], [*Scope and status in this study*]),
    midrule,
    [Mathematically proved \ (Lean 4.12.0)],
    [For reduced models: humidity monotonicity of the flat-film time, the defect time factor $J_"bg" \/ J_"def"$, the dimple solution with its bounds, the $w^(-4)$ rate scaling, the linear path difference, the Maréchal equivalence, and the same-state inequality. FormalGen's static and dynamic maps are checked on their declared boxes. Nothing is proved about the nonlinear film equation, the computed Strehl ratio, or the order of events in time.],
    [Numerically computed \ (JAX)],
    [The film equation with a mass error of approximately #sci(R(data, "mass_err_max")), orders of #R(data, "pde_hmin_p") and #R(data, "pde_tbut_p") in joint refinement, and diffraction with a Strehl GCI of approximately #R(data, "wave_s_gci_pct")% at 2.0 s. Eight widths at 20% RH and twelve humidity-width pairs, one of which did not reach the threshold. No second code checks the film solver.],
    [Physical and clinical],
    [Not established: the thickness at which a real film breaks, fluorescein breakup times, refraction, visual performance, symptoms, and any effect of treatment.],
    bottomrule,
  ),
  caption: [Separation of proved reduced-model statements, numerical estimates, and physical or clinical questions that this study does not answer.],
) <tbl:scope>

*Film model.* The film varies along one horizontal axis and is uniform along the other. This geometry fixes the MTF along the streak and omits radial healing of round spots. The periodic domain repeats the streak every 4.0 mm. The model also omits Marangoni flow, osmotic water influx from the cornea, lid shear during blinks, and gravitational drainage at the meniscus.

*Optical model.* The eye is otherwise perfect, the pupil is fixed at 4.0 mm, and the light is monochromatic at 555 nm. Ocular aberrations, polychromatic blur, and neural adaptation are not modeled.

*Clinical use.* The study states mechanistic hypotheses. It is not a clinical diagnostic device or a treatment directive. All times, Strehl ratios, curvatures, and MTF ratios are outputs of an idealized model.

*Verified code.* The Lean theorems concern real-valued formulas. The Python solvers are tested but not formally verified.

*Gate history.* All #checks.total_count recorded checks pass. Three concern Lean and FormalGen acceptance, and the others mix implementation tests with limits on the results themselves, such as a minimum shielding ratio. The file `evidence/expected.json` holds #limits.len() limits and labels them as frozen before the simulation, but the public record cannot confirm that order. Two further checks exist only in the driver. An internal adversarial review first blocked the work on #review.blocking_findings_closed.len() findings. The solver was then changed to stop at the threshold, the streak orientation and the separation of early and late optical effects were corrected, and the full set of humidity-width pairs was added. The study was replayed, and the record gives a final verdict of approved. No second review round was run.

= Conclusion and Discussion

Threshold time and image quality answer different questions about the same film. The threshold depends on the thinnest point. The optics depend on how unevenly the film is spread over the pupil, so a uniformly thinning film would leave them unchanged. An RMS thickness variation of about #fixed(sigma_half / dn, 2) µm is enough to halve the Maréchal value, whatever the film thickness. This explains why the streak degrades the modeled image while most of the film is still in place.

The comparison of humidities supports the same reading. Drier air speeds up both processes, and the two crossings stay near one quarter of the threshold time in these two cases. Whether this fraction holds for other widths or initial films was not tested.

No single optical number tracks the film. The Strehl ratio levels off and partly recovers while the trough deepens, and the Maréchal value falls far below it. The fitted curvature rises steadily. A measurement that follows a drying film should therefore report at least a wavefront measure and a directional contrast measure, and not a Strehl ratio alone.

The reduced model ranks widths correctly but fails on depth. Its single rate misses the long waves that carry most of the depression under a narrow source. A reduced equation with several rates would be the natural next step, and the present proofs extend to each rate separately.

The simulations motivate two questions for patient studies. First, do narrow evaporative features of the lipid layer thin more slowly than wide ones under comparable ambient conditions? Second, can optical quality between blinks degrade substantially before breakup is visible with fluorescein? Both need controlled ambient humidity, measured lipid-layer features, and dynamic wavefront or topographic tracking. Equal thinning of narrow and wide features, or stable optics until breakup, would contradict the model.

= Disclosures and Availability

*Financial disclosures.* The author has no financial interest in any dry-eye diagnostic or therapeutic product. The repository invites commercial licensing inquiries.

*Availability.* Proofs, axiom audits, simulation code, and receipts are distributed under Apache-2.0 at #link(repo) (Zenodo DOI #doi_link("10.5281/zenodo.25334310")\; concept DOI #doi_link("10.5281/zenodo.25059342")). FormalGen is at #link("https://github.com/lamm-mit/FormalGen"). The file `evidence/results.json` contains the simulation output at full precision, including the twelve pairs, both time courses, and three film profiles.

*Missing build inputs.* The public tree does not contain everything needed to rebuild the proofs or replay the full study. Rebuilding the proofs also requires a Lean project with Mathlib and FormalGen's `Static` and `Dyn` modules. Regenerating the FormalGen proof artifacts (`sim/formalgen_p11.py`) requires the helper module `fgo.verify`. Replaying `sim/run_p11_study.py` requires the sandbox runner and the two standalone `driver_summary.json` files (though their parsed contents are already archived inside `evidence/results.json` under `formalgen_static` and `formalgen_dyn`, which suffice to re-evaluate the 20 driver checks), while the historical end-to-end replay uses the unbundled script `verify_p11.sh` named in the review record. The files `sim/formalgen_p11.py` and `sim/run_p11_study.py` contain a placeholder for the workspace path. The simulation worker, `sim/p11_sandbox_worker.py`, runs on its own with JAX when it is given an output path. The axiom printouts of the two FormalGen artifacts are not included. The file `evidence/lean_audit.json` covers the #R(data, "custom_lean_count") companion theorems.

*Reproduction.* The figures (Python 3 with `numpy`, `matplotlib`, and the Liberation Sans font) and this document (Typst 0.15.1) can be regenerated from the repository root:

```bash
python3 paper/make_figures.py
typst compile --root . --creation-timestamp 1797465600 paper/paper.typ paper/paper.pdf
```

The figure script draws the stored output and does not solve the film equation again. It first rebuilds every rounded receipt, the convergence indices, and the crossing times from that output, and it recomputes the optics of the three stored profiles in NumPy. It stops on any disagreement.

#set list(tight: true, spacing: 0.30em)
*Version history.* Version 1.1.0 revises the text and figures and leaves the proofs, study code, and receipts of v1.0.0 (#doi_link("10.5281/zenodo.25059343")) unchanged. It corrects or clarifies the following points in the v1.0.0 text:

- *Unfinished run.* Version 1.0.0 did not say that one of its twelve pairs, 0.035 mm at 75% RH, never reached the threshold. Its stored time of 55 s is the end of the run. @tbl:matrix now lists every pair.
- *Grids.* The v1.0.0 table caption gave 128 cells for all rows. Streaks of 0.08 mm or less use 256 cells.
- *Snapshot spacing.* Version 1.0.0 gave a spacing of 0.5 s for both crossings of 0.50. The spacing is 1.0 s at 50% RH. The intervals that contain the crossings are now stated.
- *Dimple depth.* Version 1.0.0 attributed the behavior of the narrow streak to falling mobility. The stored profile is about #whole(trough / ceiling) times deeper than the reduced ceiling after 4.0 s, mostly because of long waves.
- *Thickness range.* Version 1.0.0 said that thickness deviations stay within 1.5 µm in all pre-breakup states. They exceed 1.5 µm at 6.0 s but stay below 2.0 µm there.
- *States at the threshold.* Version 1.0.0 said that only pre-breakup states were kept for optical analysis. The receipts also hold optics at the threshold step, which enter two checks but no reported optical result.
- *Bridge scope.* The scope table of v1.0.0 linked all reduced-model results to the FormalGen maps. Only evaporation, flat-film time, path difference, and the modal map have bridges.
- *Theorem names.* Version 1.0.0 named no theorems. @tbl:theorems names all #R(data, "custom_lean_count"), including the quarter-wave equivalence, which was not described. The source comment on the last library theorem says that optical collapse precedes breakup, but the theorem states no order in time. The comment on the first bridge mentions an upper limit of 600 s, which only the FormalGen artifact proves.
- *Artifact content.* Version 1.0.0 did not say that #n_dyn_trivial dynamic theorems state only `True` or that the two dynamic routes are identical. The names `Static.lean` and `Dyn.lean` in the v1.0.0 README refer to FormalGen library modules.
- *Checks.* Version 1.0.0 called all #checks.total_count checks implementation checks. Some are limits on the results. The receipt key `pde_3grid_spatial` refers to a joint refinement in space and time.
- *Rounded maxima.* The mass error is given as approximate, because its unrounded value is slightly larger than the printed one.
- *Contrast near a null.* The review record says that the sensitivity of the MTF near nulls was disclosed, but the v1.0.0 text did not contain it. It is stated here.
- *Availability.* Version 1.0.0 said that the materials were available on request and not archived. The released repository subset (proofs, simulation code, and receipts) is public, while the missing rebuild inputs listed above are excluded.
- *Figures and tables.* All figures are new pure vector drawings (`paper/figures/*.pdf`) replacing the two v1.0.0 raster PNGs (`paper/fig1_p11_capillary_shielding_and_profiles.png` and `paper/fig2_p11_prebreakup_optics_and_gci.png`, preserved verbatim in Git tag `v1.0.0` and Zenodo `v1.0.0` #doi_link("10.5281/zenodo.25059343")). The time course now covers 50% RH up to 10 s, and the refinement plot includes the MTF. The label "exact" for the computed Strehl ratio is removed. The widths 0.25 and 0.50 mm are new in the text.

The preserved `evidence/receipt.json` and the v1.0.0 `SHA256SUMS` list different digests for three files: the paper PDF (#raw(receipt.files_sha256.at("paper/paper.pdf").slice(0, 8) + "...") against `d54861f2...`), its source (#raw(receipt.files_sha256.at("paper/paper.typ").slice(0, 8) + "...") against `f0308e55...`), and `evidence/results.json` (#raw(receipt.files_sha256.at("evidence/results.json").slice(0, 8) + "...") against `02cdcb96...`). The script `sim/verify_p11_open.sh` compares files with the receipt after it reruns the simulation. By these digests, that comparison stops at `evidence/results.json`. The PubMed identifiers of v1.0.0 are retained in `paper/refs.yml`.

#bibliography("refs.yml", style: "harvard-cite-them-right", title: [References])
