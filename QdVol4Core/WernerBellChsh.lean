namespace QuantumDilatonVol4.WernerBellChsh

/-!
## Quantum Dilaton Special Vol. IV — Werner Bell-CHSH & Optical Polarizer Tsirelson Bound
Covers Lemma 3.1, Eq. (3.1)-(3.2), IVV-QD4-02, and IVV-QD4-04.
-/

structure Mat2Int where
  m00 : Int
  m01 : Int
  m10 : Int
  m11 : Int
  deriving DecidableEq, Repr

/-- Exact trace of tensor product A (x) B = Tr(A) * Tr(B). -/
def kronTrace4 (A B : Mat2Int) : Int :=
  A.m00 * B.m00 + A.m00 * B.m11 + A.m11 * B.m00 + A.m11 * B.m11

theorem kron_trace_eq_mul_traces (A B : Mat2Int) :
    kronTrace4 A B = (A.m00 + A.m11) * (B.m00 + B.m11) := by
  unfold kronTrace4
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  omega

/-- Traceless optical-polarizer observable sigma_theta = cos(2*theta)*sigma_z + sin(2*theta)*sigma_x. -/
def opticalPolarizerMat (c s : Int) : Mat2Int :=
  ⟨c, s, s, -c⟩

/-- Lemma 3.1: Maximally mixed noise component I_4 contributes identically zero to every polarization correlator. -/
theorem werner_mixed_component_traceless (cA sA cB sB : Int) :
    kronTrace4 (opticalPolarizerMat cA sA) (opticalPolarizerMat cB sB) = 0 := by
  rw [kron_trace_eq_mul_traces]
  dsimp [opticalPolarizerMat]
  have ha : cA + -cA = 0 := by omega
  rw [ha, Int.zero_mul]

/-- Exact 4x4 singlet trace 2 * Tr((sigma_A (x) sigma_B) * rho_{Psi^-}) = -2 * (cA*cB + sA*sB). -/
def singletScaledCorrelator (cA sA cB sB : Int) : Int :=
  let a := opticalPolarizerMat cA sA
  let b := opticalPolarizerMat cB sB
  a.m00 * b.m11 - a.m01 * b.m10 - a.m10 * b.m01 + a.m11 * b.m00

theorem singlet_correlator_exact (cA sA cB sB : Int) :
    singletScaledCorrelator cA sA cB sB = -2 * (cA * cB + sA * sB) := by
  unfold singletScaledCorrelator opticalPolarizerMat
  simp only [Int.mul_neg, Int.neg_mul]
  omega

/-- Optical polarizer Bell-CHSH at (0, 45, 22.5, 67.5) deg (doubled angles 0, 90, 45, 135 deg) hits Tsirelson S^2 = 8*R^4. -/
theorem optical_chsh_tsirelson_exact (c45 R : Int) (h45 : 2 * (c45 * c45) = R * R) :
    let e0_22  := -(R * c45 + 0 * c45)
    let e0_67  := -(R * (-c45) + 0 * c45)
    let e45_22 := -(0 * c45 + R * c45)
    let e45_67 := -(0 * (-c45) + R * c45)
    let S_num  := e0_22 - e0_67 + e45_22 + e45_67
    S_num * S_num = 8 * (R * R) * (R * R) := by
  intro e0_22 e0_67 e45_22 e45_67 S_num
  have hS : S_num = -4 * (R * c45) := by
    dsimp [S_num, e0_22, e0_67, e45_22, e45_67]
    simp only [Int.mul_neg, Int.zero_mul, Int.add_zero, Int.zero_add]
    omega
  rw [hS]
  have h16 : (-4 * (R * c45)) * (-4 * (R * c45)) = 16 * ((R * R) * (c45 * c45)) := by
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    calc
      4 * (R * c45) * (4 * (R * c45))
        = (4 * 4) * ((R * c45) * (R * c45)) := by
            rw [Int.mul_assoc 4 (R * c45) _, Int.mul_left_comm (R * c45) 4 _, ← Int.mul_assoc 4 4 _]
      _ = 16 * ((R * R) * (c45 * c45)) := by
            have h44 : (4 : Int) * 4 = 16 := by decide
            rw [h44, Int.mul_assoc R c45 _, Int.mul_left_comm c45 R c45, ← Int.mul_assoc R R _]
  calc
    (-4 * (R * c45)) * (-4 * (R * c45))
      = 16 * ((R * R) * (c45 * c45)) := h16
    _ = 8 * ((R * R) * (2 * (c45 * c45))) := by
          have h82 : (16 : Int) = 8 * 2 := by decide
          rw [h82, Int.mul_assoc 8 2 _, Int.mul_left_comm 2 (R * R) (c45 * c45)]
    _ = 8 * ((R * R) * (R * R)) := by rw [h45]
    _ = 8 * (R * R) * (R * R) := (Int.mul_assoc 8 (R * R) (R * R)).symm

/-- Linear Werner visibility scaling: S_W(V) = V * S_{Psi^-} gives S_W^2 = 8 * V^2 * R^2. -/
theorem werner_chsh_scales_linearly (V R S_singlet : Int) (hS : S_singlet * S_singlet = 8 * (R * R)) :
    (V * S_singlet) * (V * S_singlet) = 8 * (V * R) * (V * R) := by
  calc
    (V * S_singlet) * (V * S_singlet)
      = (V * V) * (S_singlet * S_singlet) := by
          rw [Int.mul_assoc V S_singlet _, Int.mul_left_comm S_singlet V S_singlet, ← Int.mul_assoc V V _]
    _ = (V * V) * (8 * (R * R)) := by rw [hS]
    _ = 8 * ((V * R) * (V * R)) := by
          rw [Int.mul_left_comm (V * V) 8 (R * R), Int.mul_assoc V V (R * R),
              Int.mul_left_comm V R R, ← Int.mul_assoc V R _]
    _ = 8 * (V * R) * (V * R) := (Int.mul_assoc 8 (V * R) (V * R)).symm

/-- IVV-QD4-02 & IVV-QD4-04: Exact rational brackets for Tsirelson 2.8284, V_c=0.7071, and S(0.70)=1.9799 < 2 < S(0.72)=2.0365. -/
theorem ivv_qd4_02_and_04_werner_brackets :
    (28284 * 28284 < 8 * 10 ^ 8 ∧ 8 * 10 ^ 8 < 28285 * 28285) ∧
    (7071 * 7071 * 2 < 10 ^ 8 ∧ 10 ^ 8 < 7072 * 7072 * 2) ∧
    (8 * (70 * 100) ^ 2 < 20000 ^ 2 ∧ 20000 ^ 2 < 8 * (72 * 100) ^ 2) ∧
    (19798 * 19798 < 8 * 7000 * 7000 ∧ 8 * 7000 * 7000 < 19799 * 19799) ∧
    (20364 * 20364 < 8 * 7200 * 7200 ∧ 8 * 7200 * 7200 < 20365 * 20365) := by
  decide

/-- Eq. (3.1): Classical local hidden-variable signs in {-1, 1} satisfy |ab - ab' + a'b + a'b'| <= 2. -/
theorem chsh_local_hidden_variable_bound_2 :
    let signs : List Int := [-1, 1]
    signs.all (fun a => signs.all (fun a' => signs.all (fun b => signs.all (fun b' =>
      let s := a * b - a * b' + a' * b + a' * b'
      decide (-2 ≤ s ∧ s ≤ 2))))) = true := by
  decide

end QuantumDilatonVol4.WernerBellChsh
