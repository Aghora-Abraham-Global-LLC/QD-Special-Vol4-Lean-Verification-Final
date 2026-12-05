# Quantum Dilaton Special Series Vol. IV - Lean 4.36.0 Formal Verification Archive

Mathlib-free Lean 4.36.0 / Lake 5.0.0 (`QdVol4Core` + `QdVol4Audit`) **100% standalone** formal verification archive for **Quantum Dilaton Special Series - Volume IV** (*Horizon-Induced Lindblad Decoherence, Bell--CHSH Decay, and Krylov Complexity Saturation*, `v1.2-Dilaton-Audited`):

- **Preprint DOI:** `10.5281/zenodo.24775584`
- **Companion Software DOI:** `10.5281/zenodo.24780013`
- **Archive Role:** 100% standalone Lean 4.36.0 verification repository (zero cross-volume dependencies).
- **Kernel Audit:** `25 / 25` audited `QuantumDilatonVol4` theorems (`KERNEL_ONLY`, `0 sorry`, `0 SAT_LRAT_CERT`, `0 native_decide`).

## Modules
- **`QdVol4Core.LindbladPurity` (`IVV-QD4-01`, `IVV-QD4-04`):** `single_qubit_purity_bounds_2x2`, `gksl_cptp_t2_le_2t1_iff`, `cptp_clamp_valid` (T2_clamp=50 us), `xstate_concurrence_exact_factor`, `xstate_esd_vanishes_when_d_le_p`, and `ivv_qd4_01_esd_crossing_and_rates` (Taylor-bracketed ESD on (10, 12) us).
- **`QdVol4Core.WernerBellChsh` (`IVV-QD4-02`, `IVV-QD4-04`):** `chsh_local_hidden_variable_bound_2` (|S|<=2), `werner_mixed_component_traceless`, `singlet_correlator_exact`, `optical_chsh_tsirelson_exact` (cos(2*theta) -> S^2=8R^4), `werner_chsh_scales_linearly`, and `ivv_qd4_02_and_04_werner_brackets` (S(0.70)<2<S(0.72)).
- **`QdVol4Core.CayleyRmtKrylov` (`IVV-QD4-01..04`):** `gksl_trace_preserving_any_dim` (arbitrary-n GKSL trace=0), `cayley_crank_nicolson_unitary_any_dim` (arbitrary-n TDSE unitarity), `robertson_heisenberg_cauchy_schwarz_any_dim` (complex Cauchy-Schwarz), `lanczos_diagonal_vanishes_any_dim` (a_n=0), `rmt_gap_ratio_unit_interval`, `krylov_mss_saturation_strict_lt_half_dim` (K_MSS < D/2), and `ivv_qd4_02_03_04_rmt_mss_krylov_bounds`.
- **`QdVol4Audit` (`qd_vol4_master_certificate`):** Lake executable classifying theorems via `Lean.collectAxioms` into `generated/proof-manifest.json`.

## Formal Scope (Strict Scope Boundary)
- **Proven in Mathlib-Free Lean 4.36.0 (`KERNEL_ONLY`):** Arbitrary-n GKSL trace preservation, 2x2 PSD purity bounds, CPTP T2<=2T1 clamping, Taylor ESD bracket on (10, 12) us, CHSH |S|<=2, optical Tsirelson 2*sqrt(2) & Werner 1/sqrt(2), arbitrary-n complex Cauchy-Schwarz, arbitrary-n Cayley unitarity, arbitrary-n Lanczos a_n=0, RMT gap-ratio bounds, and strict K_MSS(x) < D/2.
- **Outside Lean Scope (Verified Classically & Numerically):** Transcendental Poisson integral 2*ln(2)-1, Atas-Bogomolny-Giraud-Roux Wigner-surmise curves, continuous ESD crossing 11.038 us, sub-stepped RK4 GKSL integration, Parker's analytic Wightman strip derivation of lambda_K <= 2*pi*T, continuous (1+1)D TDSE grids, and Dilaton Studio TypeScript IV&V gates (4/4 GREEN).

**OPSEC / IP Governance:** Public CC-BY-4.0 formal verification artifacts only; proprietary production applets and TMD-Hash scripts remain excluded.

## Build & Verify
    lake build && lake exe qd_vol4_audit
# QD-Special-Vol4-Lean-Verification-Final
