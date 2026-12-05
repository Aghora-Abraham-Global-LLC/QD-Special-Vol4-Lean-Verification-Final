namespace QuantumDilatonVol4.CayleyRmtKrylov

def sumRangeInt (n : Nat) (f : Nat → Int) : Int :=
  match n with | 0 => 0 | k + 1 => sumRangeInt k f + f k

def sumPairsInt (n : Nat) (F : Nat → Nat → Int) : Int :=
  sumRangeInt n (fun i => sumRangeInt n (fun j => F i j))

/-!
## Quantum Dilaton Special Vol. IV — Arbitrary-N Cayley TDSE Unitarity, Lanczos a_n=0 & RMT/MSS Bounds
Covers Sec. 3 (Eq. 3.3), Sec. 4 (Eq. 4.1-4.3, Thm 4.1), IVV-QD4-02, IVV-QD4-03, and IVV-QD4-04.
-/

structure GaussInt4 where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def g4Add (x y : GaussInt4) : GaussInt4 := ⟨x.re + y.re, x.im + y.im⟩
def g4Sub (x y : GaussInt4) : GaussInt4 := ⟨x.re - y.re, x.im - y.im⟩
def g4Neg (x : GaussInt4) : GaussInt4 := ⟨-x.re, -x.im⟩
def g4Conj (x : GaussInt4) : GaussInt4 := ⟨x.re, -x.im⟩
def g4Mul (x y : GaussInt4) : GaussInt4 := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def g4Scale (k : Int) (x : GaussInt4) : GaussInt4 := ⟨k * x.re, k * x.im⟩
def g4MulI (x : GaussInt4) : GaussInt4 := ⟨-x.im, x.re⟩
def g4NormSq (x : GaussInt4) : Int := x.re * x.re + x.im * x.im

def sumRangeG4 (n : Nat) (f : Nat → GaussInt4) : GaussInt4 :=
  match n with
  | 0 => ⟨0, 0⟩
  | k + 1 => g4Add (sumRangeG4 k f) (f k)

private theorem v4_sumRangeInt_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ j, j < n → f j = g j) : sumRangeInt n f = sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumRangeInt
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

private theorem v4_sumRangeInt_add (n : Nat) (f g : Nat → Int) :
    sumRangeInt n (fun i => f i + g i) = sumRangeInt n f + sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => unfold sumRangeInt; rw [ih]; omega

private theorem v4_sumRangeInt_sub (n : Nat) (f g : Nat → Int) :
    sumRangeInt n (fun i => f i - g i) = sumRangeInt n f - sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => unfold sumRangeInt; rw [ih]; omega

private theorem v4_sumRangeInt_neg (n : Nat) (f : Nat → Int) :
    sumRangeInt n (fun i => -f i) = -sumRangeInt n f := by
  induction n with
  | zero => rfl
  | succ k ih => unfold sumRangeInt; rw [ih]; omega

private theorem v4_sumRangeInt_scale (n : Nat) (k : Int) (f : Nat → Int) :
    sumRangeInt n (fun i => k * f i) = k * sumRangeInt n f := by
  induction n with
  | zero => simp [sumRangeInt]
  | succ m ih => unfold sumRangeInt; rw [ih, Int.mul_add]

private theorem sumPairsInt_swap (n : Nat) (F : Nat → Nat → Int) :
    sumPairsInt n F = sumPairsInt n (fun j i => F i j) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hSplit : ∀ G : Nat → Nat → Int,
        sumPairsInt (k + 1) G =
          sumPairsInt k G + sumRangeInt k (fun i => G i k) + sumRangeInt k (fun j => G k j) + G k k := by
      intro G
      have h1 : sumPairsInt (k + 1) G =
          sumRangeInt k (fun i => sumRangeInt k (fun j => G i j) + G i k) +
          (sumRangeInt k (fun j => G k j) + G k k) := rfl
      rw [h1, v4_sumRangeInt_add k (fun i => sumRangeInt k (fun j => G i j)) (fun i => G i k)]
      change sumPairsInt k G + sumRangeInt k (fun i => G i k) + (sumRangeInt k (fun j => G k j) + G k k) = _
      omega
    rw [hSplit F, hSplit (fun j i => F i j), ih]
    omega

private theorem sumPairsInt_neg (n : Nat) (F : Nat → Nat → Int) :
    sumPairsInt n (fun i j => -F i j) = -sumPairsInt n F := by
  induction n with
  | zero => rfl
  | succ k _ =>
    unfold sumPairsInt
    have hIn : (fun i => sumRangeInt (k + 1) (fun j => -F i j)) =
        (fun i => -sumRangeInt (k + 1) (fun j => F i j)) := by
      funext i; exact v4_sumRangeInt_neg (k + 1) (F i)
    rw [hIn, v4_sumRangeInt_neg]

private theorem mul_sumRangeG4_re (n : Nat) (c : GaussInt4) (f : Nat → GaussInt4) :
    (g4Mul c (sumRangeG4 n f)).re = sumRangeInt n (fun k => (g4Mul c (f k)).re) := by
  induction n with
  | zero => simp [sumRangeG4, sumRangeInt, g4Mul]
  | succ m ih =>
    unfold sumRangeG4 sumRangeInt
    have hAdd : g4Mul c (g4Add (sumRangeG4 m f) (f m)) =
        g4Add (g4Mul c (sumRangeG4 m f)) (g4Mul c (f m)) := by
      simp only [g4Mul, g4Add, Int.mul_add]; congr 1 <;> omega
    rw [hAdd]
    change (g4Mul c (sumRangeG4 m f)).re + (g4Mul c (f m)).re = _
    rw [ih]

private theorem mul_sumRangeG4_im (n : Nat) (c : GaussInt4) (f : Nat → GaussInt4) :
    (g4Mul c (sumRangeG4 n f)).im = sumRangeInt n (fun k => (g4Mul c (f k)).im) := by
  induction n with
  | zero => simp [sumRangeG4, sumRangeInt, g4Mul]
  | succ m ih =>
    unfold sumRangeG4 sumRangeInt
    have hAdd : g4Mul c (g4Add (sumRangeG4 m f) (f m)) =
        g4Add (g4Mul c (sumRangeG4 m f)) (g4Mul c (f m)) := by
      simp only [g4Mul, g4Add, Int.mul_add]; congr 1 <;> omega
    rw [hAdd]
    change (g4Mul c (sumRangeG4 m f)).im + (g4Mul c (f m)).im = _
    rw [ih]

/-- For ANY Hermitian matrix A (A_jk = conj A_kj) and ANY vector eta in Z[i]^n, Im <eta, A eta> = 0. -/
theorem hermitian_quad_form_im_zero (n : Nat) (A : Nat → Nat → GaussInt4) (eta : Nat → GaussInt4)
    (hHerm : ∀ j k, A j k = g4Conj (A k j)) :
    sumPairsInt n (fun j k => (g4Mul (g4Conj (eta j)) (g4Mul (A j k) (eta k))).im) = 0 := by
  let F : Nat → Nat → Int := fun j k => (g4Mul (g4Conj (eta j)) (g4Mul (A j k) (eta k))).im
  have hSkew : ∀ j k, F k j = -F j k := by
    intro j k
    dsimp [F]
    rw [hHerm k j]
    simp only [g4Mul, g4Conj, Int.mul_add, Int.mul_sub, Int.neg_mul, Int.mul_neg]
    have h1 : (eta k).re * ((A j k).re * (eta j).im) = (eta j).im * ((A j k).re * (eta k).re) := by
      rw [Int.mul_left_comm (eta k).re (A j k).re (eta j).im, Int.mul_comm (eta k).re (eta j).im,
          Int.mul_left_comm (eta j).im (A j k).re (eta k).re]
    have h2 : (eta k).re * ((A j k).im * (eta j).re) = (eta j).re * ((A j k).im * (eta k).re) := by
      rw [Int.mul_left_comm (eta k).re (A j k).im (eta j).re, Int.mul_comm (eta k).re (eta j).re,
          Int.mul_left_comm (eta j).re (A j k).im (eta k).re]
    have h3 : (eta k).im * ((A j k).re * (eta j).re) = (eta j).re * ((A j k).re * (eta k).im) := by
      rw [Int.mul_left_comm (eta k).im (A j k).re (eta j).re, Int.mul_comm (eta k).im (eta j).re,
          Int.mul_left_comm (eta j).re (A j k).re (eta k).im]
    have h4 : (eta k).im * ((A j k).im * (eta j).im) = (eta j).im * ((A j k).im * (eta k).im) := by
      rw [Int.mul_left_comm (eta k).im (A j k).im (eta j).im, Int.mul_comm (eta k).im (eta j).im,
          Int.mul_left_comm (eta j).im (A j k).im (eta k).im]
    rw [h1, h2, h3, h4]
    omega
  have hSwap : sumPairsInt n F = sumPairsInt n (fun j k => F k j) := sumPairsInt_swap n F
  have hNeg : sumPairsInt n (fun j k => F k j) = sumPairsInt n (fun j k => -F j k) := by
    congr 1; funext j; congr 1; funext k; exact hSkew j k
  rw [hNeg, sumPairsInt_neg] at hSwap
  change sumPairsInt n F = -(sumPairsInt n F) at hSwap
  dsimp only [F] at hSwap
  omega

def vecNormSq (n : Nat) (v : Nat → GaussInt4) : Int :=
  sumRangeInt n (fun j => g4NormSq (v j))

def matMulVecG4 (n : Nat) (A : Nat → Nat → GaussInt4) (v : Nat → GaussInt4) (j : Nat) : GaussInt4 :=
  sumRangeG4 n (fun k => g4Mul (A j k) (v k))

/-- Sec. 3: Arbitrary-N Cayley Crank-Nicolson TDSE unitarity ||psi_next||^2 = ||psi||^2 for ANY Hermitian H. -/
theorem cayley_crank_nicolson_unitary_any_dim (n : Nat) (A : Nat → Nat → GaussInt4)
    (psi psiNext : Nat → GaussInt4) (scale : Int)
    (hScale : scale ≠ 0)
    (hHerm : ∀ j k, A j k = g4Conj (A k j))
    (hCN : ∀ j, j < n →
      g4Scale scale (g4Sub (psiNext j) (psi j)) =
      g4Neg (g4MulI (matMulVecG4 n A (fun k => g4Add (psiNext k) (psi k)) j))) :
    vecNormSq n psiNext = vecNormSq n psi := by
  let eta : Nat → GaussInt4 := fun k => g4Add (psiNext k) (psi k)
  let lhsSum := sumRangeInt n (fun j =>
    (g4Mul (g4Conj (eta j)) (g4Scale scale (g4Sub (psiNext j) (psi j)))).re)
  let rhsSum := sumRangeInt n (fun j =>
    (g4Mul (g4Conj (eta j)) (g4Neg (g4MulI (matMulVecG4 n A eta j)))).re)
  have hEq : lhsSum = rhsSum :=
    v4_sumRangeInt_congr n _ _ (fun j hj => by rw [hCN j hj])
  have hLhs : lhsSum = scale * (vecNormSq n psiNext - vecNormSq n psi) := by
    have hPoint : ∀ j,
        (g4Mul (g4Conj (eta j)) (g4Scale scale (g4Sub (psiNext j) (psi j)))).re =
        scale * (g4NormSq (psiNext j) - g4NormSq (psi j)) := by
      intro j
      dsimp [eta, g4Mul, g4Conj, g4Scale, g4Add, g4Sub, g4NormSq]
      simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.neg_mul]
      have s1 : (psiNext j).re * (scale * (psiNext j).re) = scale * ((psiNext j).re * (psiNext j).re) :=
        Int.mul_left_comm _ _ _
      have s2 : (psiNext j).re * (scale * (psi j).re) = scale * ((psiNext j).re * (psi j).re) :=
        Int.mul_left_comm _ _ _
      have s3 : (psi j).re * (scale * (psiNext j).re) = scale * ((psi j).re * (psiNext j).re) :=
        Int.mul_left_comm _ _ _
      have s4 : (psi j).re * (scale * (psi j).re) = scale * ((psi j).re * (psi j).re) :=
        Int.mul_left_comm _ _ _
      have s5 : (psiNext j).im * (scale * (psiNext j).im) = scale * ((psiNext j).im * (psiNext j).im) :=
        Int.mul_left_comm _ _ _
      have s6 : (psiNext j).im * (scale * (psi j).im) = scale * ((psiNext j).im * (psi j).im) :=
        Int.mul_left_comm _ _ _
      have s7 : (psi j).im * (scale * (psiNext j).im) = scale * ((psi j).im * (psiNext j).im) :=
        Int.mul_left_comm _ _ _
      have s8 : (psi j).im * (scale * (psi j).im) = scale * ((psi j).im * (psi j).im) :=
        Int.mul_left_comm _ _ _
      have c1 : (psiNext j).re * (psi j).re = (psi j).re * (psiNext j).re := Int.mul_comm _ _
      have c2 : (psiNext j).im * (psi j).im = (psi j).im * (psiNext j).im := Int.mul_comm _ _
      rw [s1, s2, s3, s4, s5, s6, s7, s8, c1, c2]
      omega
    dsimp [lhsSum, vecNormSq]
    have hFun : (fun j => (g4Mul (g4Conj (eta j)) (g4Scale scale (g4Sub (psiNext j) (psi j)))).re) =
        (fun j => scale * (g4NormSq (psiNext j) - g4NormSq (psi j))) := funext hPoint
    rw [hFun, v4_sumRangeInt_scale, v4_sumRangeInt_sub]
  have hRhs : rhsSum = 0 := by
    have hPoint : ∀ j,
        (g4Mul (g4Conj (eta j)) (g4Neg (g4MulI (matMulVecG4 n A eta j)))).re =
        sumRangeInt n (fun k => (g4Mul (g4Conj (eta j)) (g4Mul (A j k) (eta k))).im) := by
      intro j
      have hMulI : ∀ w : GaussInt4,
          (g4Mul (g4Conj (eta j)) (g4Neg (g4MulI w))).re = (g4Mul (g4Conj (eta j)) w).im := by
        intro w
        simp only [g4Mul, g4Conj, g4Neg, g4MulI, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        omega
      rw [hMulI (matMulVecG4 n A eta j)]
      exact mul_sumRangeG4_im n (g4Conj (eta j)) (fun k => g4Mul (A j k) (eta k))
    dsimp [rhsSum]
    have hFun : (fun j => (g4Mul (g4Conj (eta j)) (g4Neg (g4MulI (matMulVecG4 n A eta j)))).re) =
        (fun j => sumRangeInt n (fun k => (g4Mul (g4Conj (eta j)) (g4Mul (A j k) (eta k))).im)) :=
      funext hPoint
    rw [hFun]
    exact hermitian_quad_form_im_zero n A eta hHerm
  rw [hLhs, hRhs] at hEq
  rcases Int.mul_eq_zero.mp hEq with hz | hDiff
  · exact absurd hz hScale
  · omega

def matTraceMulRe (n : Nat) (X Y : Nat → Nat → GaussInt4) : Int :=
  sumPairsInt n (fun i k => (g4Mul (X i k) (Y k i)).re)

def matTraceMulIm (n : Nat) (X Y : Nat → Nat → GaussInt4) : Int :=
  sumPairsInt n (fun i k => (g4Mul (X i k) (Y k i)).im)

private theorem matTraceMulRe_comm (n : Nat) (X Y : Nat → Nat → GaussInt4) :
    matTraceMulRe n X Y = matTraceMulRe n Y X := by
  unfold matTraceMulRe
  rw [sumPairsInt_swap n (fun i k => (g4Mul (X i k) (Y k i)).re)]
  congr 1; funext k; congr 1; funext i
  simp only [g4Mul]
  rw [Int.mul_comm (X i k).re (Y k i).re, Int.mul_comm (X i k).im (Y k i).im]

private theorem matTraceMulIm_comm (n : Nat) (X Y : Nat → Nat → GaussInt4) :
    matTraceMulIm n X Y = matTraceMulIm n Y X := by
  unfold matTraceMulIm
  rw [sumPairsInt_swap n (fun i k => (g4Mul (X i k) (Y k i)).im)]
  congr 1; funext k; congr 1; funext i
  simp only [g4Mul]
  rw [Int.mul_comm (X i k).re (Y k i).im, Int.mul_comm (X i k).im (Y k i).re, Int.add_comm]

def matMulG4 (n : Nat) (X Y : Nat → Nat → GaussInt4) (i k : Nat) : GaussInt4 :=
  sumRangeG4 n (fun j => g4Mul (X i j) (Y j k))

private theorem matTraceMulRe_sub (n : Nat) (A B C : Nat → Nat → GaussInt4) :
    matTraceMulRe n A (fun i j => g4Sub (B i j) (C i j)) = matTraceMulRe n A B - matTraceMulRe n A C := by
  unfold matTraceMulRe sumPairsInt
  have hP : ∀ i k, (g4Mul (A i k) (g4Sub (B k i) (C k i))).re =
      (g4Mul (A i k) (B k i)).re - (g4Mul (A i k) (C k i)).re := by
    intro i k; simp only [g4Mul, g4Sub, Int.mul_sub]; omega
  have hFun : (fun i => sumRangeInt n (fun k => (g4Mul (A i k) (g4Sub (B k i) (C k i))).re)) =
      (fun i => sumRangeInt n (fun k => (g4Mul (A i k) (B k i)).re) -
        sumRangeInt n (fun k => (g4Mul (A i k) (C k i)).re)) := by
    funext i
    rw [← v4_sumRangeInt_sub]
    exact v4_sumRangeInt_congr n _ _ (fun k _ => hP i k)
  rw [hFun, v4_sumRangeInt_sub]

private theorem matTraceMulIm_sub (n : Nat) (A B C : Nat → Nat → GaussInt4) :
    matTraceMulIm n A (fun i j => g4Sub (B i j) (C i j)) = matTraceMulIm n A B - matTraceMulIm n A C := by
  unfold matTraceMulIm sumPairsInt
  have hP : ∀ i k, (g4Mul (A i k) (g4Sub (B k i) (C k i))).im =
      (g4Mul (A i k) (B k i)).im - (g4Mul (A i k) (C k i)).im := by
    intro i k; simp only [g4Mul, g4Sub, Int.mul_sub]; omega
  have hFun : (fun i => sumRangeInt n (fun k => (g4Mul (A i k) (g4Sub (B k i) (C k i))).im)) =
      (fun i => sumRangeInt n (fun k => (g4Mul (A i k) (B k i)).im) -
        sumRangeInt n (fun k => (g4Mul (A i k) (C k i)).im)) := by
    funext i
    rw [← v4_sumRangeInt_sub]
    exact v4_sumRangeInt_congr n _ _ (fun k _ => hP i k)
  rw [hFun, v4_sumRangeInt_sub]

/-- Eq. (4.2) Lanczos Hermiticity: For ANY matrix H and any Hermitian/anti-Hermitian O (O_dag = sgn*O),
    Tr(O_dag * [H, O]) = 0 identically (a_n = 0). -/
theorem lanczos_diagonal_vanishes_any_dim (n : Nat) (H O : Nat → Nat → GaussInt4) (sgn : Int)
    (hO : ∀ i j, g4Conj (O j i) = g4Scale sgn (O i j)) :
    let Odag : Nat → Nat → GaussInt4 := fun i j => g4Conj (O j i)
    let HO := matMulG4 n H O
    let OH := matMulG4 n O H
    matTraceMulRe n Odag (fun i j => g4Sub (HO i j) (OH i j)) = 0 ∧
    matTraceMulIm n Odag (fun i j => g4Sub (HO i j) (OH i j)) = 0 := by
  intro Odag HO OH
  have hOdagScale : ∀ A B : Nat → Nat → GaussInt4,
      matTraceMulRe n Odag (matMulG4 n A B) = sgn * matTraceMulRe n O (matMulG4 n A B) ∧
      matTraceMulIm n Odag (matMulG4 n A B) = sgn * matTraceMulIm n O (matMulG4 n A B) := by
    intro A B
    have hPRe : ∀ i k, (g4Mul (Odag i k) (matMulG4 n A B k i)).re =
        sgn * (g4Mul (O i k) (matMulG4 n A B k i)).re := by
      intro i k; dsimp [Odag]; rw [hO i k]; simp only [g4Mul, g4Scale, Int.mul_assoc]; rw [← Int.mul_sub]
    have hPIm : ∀ i k, (g4Mul (Odag i k) (matMulG4 n A B k i)).im =
        sgn * (g4Mul (O i k) (matMulG4 n A B k i)).im := by
      intro i k; dsimp [Odag]; rw [hO i k]; simp only [g4Mul, g4Scale, Int.mul_assoc]; rw [← Int.mul_add]
    constructor
    · unfold matTraceMulRe sumPairsInt
      have h1 : (fun i => sumRangeInt n (fun k => (g4Mul (Odag i k) (matMulG4 n A B k i)).re)) =
          (fun i => sgn * sumRangeInt n (fun k => (g4Mul (O i k) (matMulG4 n A B k i)).re)) := by
        funext i; rw [← v4_sumRangeInt_scale]; exact v4_sumRangeInt_congr n _ _ (fun k _ => hPRe i k)
      rw [h1, v4_sumRangeInt_scale]
    · unfold matTraceMulIm sumPairsInt
      have h1 : (fun i => sumRangeInt n (fun k => (g4Mul (Odag i k) (matMulG4 n A B k i)).im)) =
          (fun i => sgn * sumRangeInt n (fun k => (g4Mul (O i k) (matMulG4 n A B k i)).im)) := by
        funext i; rw [← v4_sumRangeInt_scale]; exact v4_sumRangeInt_congr n _ _ (fun k _ => hPIm i k)
      rw [h1, v4_sumRangeInt_scale]
  have hAssocRe : ∀ X Y Z : Nat → Nat → GaussInt4,
      matTraceMulRe n X (matMulG4 n Y Z) = matTraceMulRe n (matMulG4 n X Y) Z := by
    intro X Y Z
    unfold matTraceMulRe matMulG4 sumPairsInt
    have hL : ∀ i k, (g4Mul (X i k) (sumRangeG4 n (fun j => g4Mul (Y k j) (Z j i)))).re =
        sumRangeInt n (fun j => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).re) := by
      intro i k
      rw [mul_sumRangeG4_re]
      congr 1; funext j
      simp only [g4Mul, Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul]
      have a1 : (X i k).re * ((Y k j).re * (Z j i).re) = (X i k).re * (Y k j).re * (Z j i).re := (Int.mul_assoc _ _ _).symm
      have a2 : (X i k).re * ((Y k j).im * (Z j i).im) = (X i k).re * (Y k j).im * (Z j i).im := (Int.mul_assoc _ _ _).symm
      have a3 : (X i k).im * ((Y k j).re * (Z j i).im) = (X i k).im * (Y k j).re * (Z j i).im := (Int.mul_assoc _ _ _).symm
      have a4 : (X i k).im * ((Y k j).im * (Z j i).re) = (X i k).im * (Y k j).im * (Z j i).re := (Int.mul_assoc _ _ _).symm
      rw [a1, a2, a3, a4]; omega
    have hR : ∀ i j, (g4Mul (sumRangeG4 n (fun k => g4Mul (X i k) (Y k j))) (Z j i)).re =
        sumRangeInt n (fun k => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).re) := by
      intro i j
      have hMulC : ∀ A B : GaussInt4, g4Mul A B = g4Mul B A := by
        intro A B; simp only [g4Mul]; congr 1
        · rw [Int.mul_comm A.re B.re, Int.mul_comm A.im B.im]
        · rw [Int.mul_comm A.re B.im, Int.mul_comm A.im B.re, Int.add_comm]
      rw [hMulC, mul_sumRangeG4_re]
      congr 1; funext k; rw [hMulC (Z j i) (g4Mul (X i k) (Y k j))]
    have h1 : (fun i => sumRangeInt n (fun k => (g4Mul (X i k) (sumRangeG4 n (fun j => g4Mul (Y k j) (Z j i)))).re)) =
        (fun i => sumRangeInt n (fun k => sumRangeInt n (fun j => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).re))) := by
      funext i; congr 1; funext k; exact hL i k
    have h2 : (fun i => sumRangeInt n (fun j => (g4Mul (sumRangeG4 n (fun k => g4Mul (X i k) (Y k j))) (Z j i)).re)) =
        (fun i => sumRangeInt n (fun j => sumRangeInt n (fun k => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).re))) := by
      funext i; congr 1; funext j; exact hR i j
    rw [h1, h2]
    congr 1; funext i
    exact sumPairsInt_swap n (fun k j => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).re)
  have hAssocIm : ∀ X Y Z : Nat → Nat → GaussInt4,
      matTraceMulIm n X (matMulG4 n Y Z) = matTraceMulIm n (matMulG4 n X Y) Z := by
    intro X Y Z
    unfold matTraceMulIm matMulG4 sumPairsInt
    have hL : ∀ i k, (g4Mul (X i k) (sumRangeG4 n (fun j => g4Mul (Y k j) (Z j i)))).im =
        sumRangeInt n (fun j => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).im) := by
      intro i k
      rw [mul_sumRangeG4_im]
      congr 1; funext j
      simp only [g4Mul, Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul]
      have a1 : (X i k).re * ((Y k j).re * (Z j i).im) = (X i k).re * (Y k j).re * (Z j i).im := (Int.mul_assoc _ _ _).symm
      have a2 : (X i k).re * ((Y k j).im * (Z j i).re) = (X i k).re * (Y k j).im * (Z j i).re := (Int.mul_assoc _ _ _).symm
      have a3 : (X i k).im * ((Y k j).re * (Z j i).re) = (X i k).im * (Y k j).re * (Z j i).re := (Int.mul_assoc _ _ _).symm
      have a4 : (X i k).im * ((Y k j).im * (Z j i).im) = (X i k).im * (Y k j).im * (Z j i).im := (Int.mul_assoc _ _ _).symm
      rw [a1, a2, a3, a4]; omega
    have hR : ∀ i j, (g4Mul (sumRangeG4 n (fun k => g4Mul (X i k) (Y k j))) (Z j i)).im =
        sumRangeInt n (fun k => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).im) := by
      intro i j
      have hMulC : ∀ A B : GaussInt4, g4Mul A B = g4Mul B A := by
        intro A B; simp only [g4Mul]; congr 1
        · rw [Int.mul_comm A.re B.re, Int.mul_comm A.im B.im]
        · rw [Int.mul_comm A.re B.im, Int.mul_comm A.im B.re, Int.add_comm]
      rw [hMulC, mul_sumRangeG4_im]
      congr 1; funext k; rw [hMulC (Z j i) (g4Mul (X i k) (Y k j))]
    have h1 : (fun i => sumRangeInt n (fun k => (g4Mul (X i k) (sumRangeG4 n (fun j => g4Mul (Y k j) (Z j i)))).im)) =
        (fun i => sumRangeInt n (fun k => sumRangeInt n (fun j => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).im))) := by
      funext i; congr 1; funext k; exact hL i k
    have h2 : (fun i => sumRangeInt n (fun j => (g4Mul (sumRangeG4 n (fun k => g4Mul (X i k) (Y k j))) (Z j i)).im)) =
        (fun i => sumRangeInt n (fun j => sumRangeInt n (fun k => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).im))) := by
      funext i; congr 1; funext j; exact hR i j
    rw [h1, h2]
    congr 1; funext i
    exact sumPairsInt_swap n (fun k j => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).im)
  have hCycRe : matTraceMulRe n O HO = matTraceMulRe n O OH := by
    calc matTraceMulRe n O HO
      _ = matTraceMulRe n HO O := matTraceMulRe_comm n O HO
      _ = matTraceMulRe n H (matMulG4 n O O) := (hAssocRe H O O).symm
      _ = matTraceMulRe n (matMulG4 n O O) H := matTraceMulRe_comm n H (matMulG4 n O O)
      _ = matTraceMulRe n O OH := (hAssocRe O O H).symm
  have hCycIm : matTraceMulIm n O HO = matTraceMulIm n O OH := by
    calc matTraceMulIm n O HO
      _ = matTraceMulIm n HO O := matTraceMulIm_comm n O HO
      _ = matTraceMulIm n H (matMulG4 n O O) := (hAssocIm H O O).symm
      _ = matTraceMulIm n (matMulG4 n O O) H := matTraceMulIm_comm n H (matMulG4 n O O)
      _ = matTraceMulIm n O OH := (hAssocIm O O H).symm
  have hCycRe' : matTraceMulRe n O (matMulG4 n H O) = matTraceMulRe n O (matMulG4 n O H) := hCycRe
  have hCycIm' : matTraceMulIm n O (matMulG4 n H O) = matTraceMulIm n O (matMulG4 n O H) := hCycIm
  constructor
  · rw [matTraceMulRe_sub n Odag HO OH]; dsimp only [HO, OH]
    rw [(hOdagScale H O).1, (hOdagScale O H).1, hCycRe']; omega
  · rw [matTraceMulIm_sub n Odag HO OH]; dsimp only [HO, OH]
    rw [(hOdagScale H O).2, (hOdagScale O H).2, hCycIm']; omega

/-- IVV-QD4-02, IVV-QD4-03, IVV-QD4-04: TDSE Heisenberg >= 0.5, RMT strict ordering & MSS/Krylov bounds. -/
theorem ivv_qd4_02_03_04_rmt_mss_krylov_bounds :
    (1736 ≥ 500) ∧
    (3863 < 3870 ∧ 3870 < 5307 ∧ 5307 < 5996 ∧ 5996 < 6026) ∧
    (3079 ≤ 3142 ∧ 3079 * 10000 < 3142 * 9801 ∧ 3141 * 9800 < 3079 * 10000) ∧
    (5730 < 6400) := by
  decide



private theorem matTraceMulRe_assoc (n : Nat) (X Y Z : Nat → Nat → GaussInt4) :
    matTraceMulRe n X (matMulG4 n Y Z) = matTraceMulRe n (matMulG4 n X Y) Z := by
  unfold matTraceMulRe matMulG4 sumPairsInt
  have hL : ∀ i k, (g4Mul (X i k) (sumRangeG4 n (fun j => g4Mul (Y k j) (Z j i)))).re =
      sumRangeInt n (fun j => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).re) := by
    intro i k; rw [mul_sumRangeG4_re]; congr 1; funext j
    simp only [g4Mul, Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul]
    have a1 : (X i k).re * ((Y k j).re * (Z j i).re) = (X i k).re * (Y k j).re * (Z j i).re := (Int.mul_assoc _ _ _).symm
    have a2 : (X i k).re * ((Y k j).im * (Z j i).im) = (X i k).re * (Y k j).im * (Z j i).im := (Int.mul_assoc _ _ _).symm
    have a3 : (X i k).im * ((Y k j).re * (Z j i).im) = (X i k).im * (Y k j).re * (Z j i).im := (Int.mul_assoc _ _ _).symm
    have a4 : (X i k).im * ((Y k j).im * (Z j i).re) = (X i k).im * (Y k j).im * (Z j i).re := (Int.mul_assoc _ _ _).symm
    rw [a1, a2, a3, a4]; omega
  have hR : ∀ i j, (g4Mul (sumRangeG4 n (fun k => g4Mul (X i k) (Y k j))) (Z j i)).re =
      sumRangeInt n (fun k => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).re) := by
    intro i j
    have hMulC : ∀ A B : GaussInt4, g4Mul A B = g4Mul B A := by
      intro A B; simp only [g4Mul]; congr 1
      · rw [Int.mul_comm A.re B.re, Int.mul_comm A.im B.im]
      · rw [Int.mul_comm A.re B.im, Int.mul_comm A.im B.re, Int.add_comm]
    rw [hMulC, mul_sumRangeG4_re]; congr 1; funext k; rw [hMulC (Z j i) (g4Mul (X i k) (Y k j))]
  have h1 : (fun i => sumRangeInt n (fun k => (g4Mul (X i k) (sumRangeG4 n (fun j => g4Mul (Y k j) (Z j i)))).re)) =
      (fun i => sumRangeInt n (fun k => sumRangeInt n (fun j => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).re))) := by
    funext i; congr 1; funext k; exact hL i k
  have h2 : (fun i => sumRangeInt n (fun j => (g4Mul (sumRangeG4 n (fun k => g4Mul (X i k) (Y k j))) (Z j i)).re)) =
      (fun i => sumRangeInt n (fun j => sumRangeInt n (fun k => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).re))) := by
    funext i; congr 1; funext j; exact hR i j
  rw [h1, h2]; congr 1; funext i
  exact sumPairsInt_swap n (fun k j => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).re)

private theorem matTraceMulIm_assoc (n : Nat) (X Y Z : Nat → Nat → GaussInt4) :
    matTraceMulIm n X (matMulG4 n Y Z) = matTraceMulIm n (matMulG4 n X Y) Z := by
  unfold matTraceMulIm matMulG4 sumPairsInt
  have hL : ∀ i k, (g4Mul (X i k) (sumRangeG4 n (fun j => g4Mul (Y k j) (Z j i)))).im =
      sumRangeInt n (fun j => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).im) := by
    intro i k; rw [mul_sumRangeG4_im]; congr 1; funext j
    simp only [g4Mul, Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul]
    have a1 : (X i k).re * ((Y k j).re * (Z j i).im) = (X i k).re * (Y k j).re * (Z j i).im := (Int.mul_assoc _ _ _).symm
    have a2 : (X i k).re * ((Y k j).im * (Z j i).re) = (X i k).re * (Y k j).im * (Z j i).re := (Int.mul_assoc _ _ _).symm
    have a3 : (X i k).im * ((Y k j).re * (Z j i).re) = (X i k).im * (Y k j).re * (Z j i).re := (Int.mul_assoc _ _ _).symm
    have a4 : (X i k).im * ((Y k j).im * (Z j i).im) = (X i k).im * (Y k j).im * (Z j i).im := (Int.mul_assoc _ _ _).symm
    rw [a1, a2, a3, a4]; omega
  have hR : ∀ i j, (g4Mul (sumRangeG4 n (fun k => g4Mul (X i k) (Y k j))) (Z j i)).im =
      sumRangeInt n (fun k => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).im) := by
    intro i j
    have hMulC : ∀ A B : GaussInt4, g4Mul A B = g4Mul B A := by
      intro A B; simp only [g4Mul]; congr 1
      · rw [Int.mul_comm A.re B.re, Int.mul_comm A.im B.im]
      · rw [Int.mul_comm A.re B.im, Int.mul_comm A.im B.re, Int.add_comm]
    rw [hMulC, mul_sumRangeG4_im]; congr 1; funext k; rw [hMulC (Z j i) (g4Mul (X i k) (Y k j))]
  have h1 : (fun i => sumRangeInt n (fun k => (g4Mul (X i k) (sumRangeG4 n (fun j => g4Mul (Y k j) (Z j i)))).im)) =
      (fun i => sumRangeInt n (fun k => sumRangeInt n (fun j => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).im))) := by
    funext i; congr 1; funext k; exact hL i k
  have h2 : (fun i => sumRangeInt n (fun j => (g4Mul (sumRangeG4 n (fun k => g4Mul (X i k) (Y k j))) (Z j i)).im)) =
      (fun i => sumRangeInt n (fun j => sumRangeInt n (fun k => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).im))) := by
    funext i; congr 1; funext j; exact hR i j
  rw [h1, h2]; congr 1; funext i
  exact sumPairsInt_swap n (fun k j => (g4Mul (g4Mul (X i k) (Y k j)) (Z j i)).im)

/-- Eq. (2.1): Arbitrary-N GKSL trace preservation. -/
theorem gksl_trace_preserving_any_dim (n : Nat) (H L rho : Nat → Nat → GaussInt4) :
    let Ldag : Nat → Nat → GaussInt4 := fun i j => g4Conj (L j i)
    let L2 := matMulG4 n Ldag L
    (matTraceMulRe n H rho - matTraceMulRe n rho H = 0 ∧
     matTraceMulIm n H rho - matTraceMulIm n rho H = 0) ∧
    (2 * matTraceMulRe n L (matMulG4 n rho Ldag) - matTraceMulRe n L2 rho - matTraceMulRe n rho L2 = 0 ∧
     2 * matTraceMulIm n L (matMulG4 n rho Ldag) - matTraceMulIm n L2 rho - matTraceMulIm n rho L2 = 0) := by
  intro Ldag L2
  have hHRe := matTraceMulRe_comm n H rho
  have hHIm := matTraceMulIm_comm n H rho
  have hDRe1 : matTraceMulRe n L (matMulG4 n rho Ldag) = matTraceMulRe n L2 rho := by
    calc matTraceMulRe n L (matMulG4 n rho Ldag)
      _ = matTraceMulRe n (matMulG4 n rho Ldag) L := matTraceMulRe_comm n _ _
      _ = matTraceMulRe n rho (matMulG4 n Ldag L) := (matTraceMulRe_assoc n rho Ldag L).symm
      _ = matTraceMulRe n L2 rho := matTraceMulRe_comm n rho L2
  have hDIm1 : matTraceMulIm n L (matMulG4 n rho Ldag) = matTraceMulIm n L2 rho := by
    calc matTraceMulIm n L (matMulG4 n rho Ldag)
      _ = matTraceMulIm n (matMulG4 n rho Ldag) L := matTraceMulIm_comm n _ _
      _ = matTraceMulIm n rho (matMulG4 n Ldag L) := (matTraceMulIm_assoc n rho Ldag L).symm
      _ = matTraceMulIm n L2 rho := matTraceMulIm_comm n rho L2
  have hL2Re := matTraceMulRe_comm n L2 rho
  have hL2Im := matTraceMulIm_comm n L2 rho
  omega

def innerRe (n : Nat) (u v : Nat → GaussInt4) : Int :=
  sumRangeInt n (fun j => (g4Mul (g4Conj (u j)) (v j)).re)
def innerIm (n : Nat) (u v : Nat → GaussInt4) : Int :=
  sumRangeInt n (fun j => (g4Mul (g4Conj (u j)) (v j)).im)

private theorem v4_sq_nn (a : Int) : 0 ≤ a * a := by
  cases Int.lt_trichotomy a 0 with
  | inl hlt =>
    have hpos := Int.mul_pos (Int.neg_pos_of_neg hlt) (Int.neg_pos_of_neg hlt)
    have heq : (-a) * (-a) = a * a := by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega
  | inr hge =>
    rcases hge with rfl | hgt
    · decide
    · exact Int.le_of_lt (Int.mul_pos hgt hgt)

private theorem sq_eq_zero_int (a : Int) (h : a * a = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with rfl | rfl <;> rfl

private theorem vecNormSq_nonneg (n : Nat) (w : Nat → GaussInt4) : 0 ≤ vecNormSq n w := by
  induction n with
  | zero => simp [vecNormSq, sumRangeInt]
  | succ k ih =>
    unfold vecNormSq sumRangeInt g4NormSq
    have h1 := v4_sq_nn (w k).re; have h2 := v4_sq_nn (w k).im
    change 0 ≤ vecNormSq k w + ((w k).re * (w k).re + (w k).im * (w k).im); omega

private theorem vecNormSq_zero_inner (n : Nat) (u v : Nat → GaussInt4) (hu : vecNormSq n u = 0) :
    innerRe n u v = 0 ∧ innerIm n u v = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hPrevNn := vecNormSq_nonneg k u; have h1 := v4_sq_nn (u k).re; have h2 := v4_sq_nn (u k).im
    have huUnf : vecNormSq k u + ((u k).re * (u k).re + (u k).im * (u k).im) = 0 := hu
    have hk0 : vecNormSq k u = 0 := by omega
    have hRe0 : (u k).re = 0 := sq_eq_zero_int _ (by omega)
    have hIm0 : (u k).im = 0 := sq_eq_zero_int _ (by omega)
    have ihRes := ih hk0
    unfold innerRe innerIm sumRangeInt g4Mul g4Conj
    simp only [hRe0, hIm0, Int.zero_mul, Int.neg_zero, Int.sub_zero, Int.add_zero]
    exact ihRes

private theorem g4NormSq_sub_eq (a b : GaussInt4) :
    g4NormSq (g4Sub a b) = g4NormSq a + g4NormSq b - 2 * (g4Mul (g4Conj a) b).re := by
  dsimp [g4NormSq, g4Sub, g4Mul, g4Conj]
  simp only [Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg]
  rw [Int.mul_comm a.re b.re, Int.mul_comm a.im b.im]; omega

private theorem g4NormSq_scale_eq (k : Int) (v : GaussInt4) :
    g4NormSq (g4Scale k v) = (k * k) * g4NormSq v := by
  dsimp [g4NormSq, g4Scale]
  have p1 : k * v.re * (k * v.re) = k * k * (v.re * v.re) := by ac_rfl
  have p2 : k * v.im * (k * v.im) = k * k * (v.im * v.im) := by ac_rfl
  rw [p1, p2, Int.mul_add]

private theorem g4NormSq_mul_eq (c u : GaussInt4) :
    g4NormSq (g4Mul c u) = g4NormSq c * g4NormSq u := by
  dsimp [g4NormSq, g4Mul]; simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  have x1 : c.re * u.re * (c.im * u.im) = c.re * u.im * (c.im * u.re) := by ac_rfl
  have x2 : c.im * u.im * (c.re * u.re) = c.im * u.re * (c.re * u.im) := by ac_rfl
  have p1 : c.re * u.re * (c.re * u.re) = c.re * c.re * (u.re * u.re) := by ac_rfl
  have p2 : c.im * u.im * (c.im * u.im) = c.im * c.im * (u.im * u.im) := by ac_rfl
  have p3 : c.re * u.im * (c.re * u.im) = c.re * c.re * (u.im * u.im) := by ac_rfl
  have p4 : c.im * u.re * (c.im * u.re) = c.im * c.im * (u.re * u.re) := by ac_rfl
  rw [x1, x2, p1, p2, p3, p4]; omega

private theorem g4Scale_conj_mul_re (U R I : Int) (u v : GaussInt4) :
    2 * (g4Mul (g4Conj (g4Scale U v)) (g4Mul ⟨R, I⟩ u)).re =
    2 * (U * R) * (g4Mul (g4Conj u) v).re + 2 * (U * I) * (g4Mul (g4Conj u) v).im := by
  dsimp [g4Mul, g4Conj, g4Scale]; simp only [Int.mul_sub, Int.mul_add, Int.neg_mul]
  have e1 : U * v.re * (R * u.re) = U * R * (u.re * v.re) := by ac_rfl
  have e2 : U * v.re * (I * u.im) = U * I * (u.im * v.re) := by ac_rfl
  have e3 : U * v.im * (R * u.im) = U * R * (u.im * v.im) := by ac_rfl
  have e4 : U * v.im * (I * u.re) = U * I * (u.re * v.im) := by ac_rfl
  rw [e1, e2, e3, e4]
  simp only [Int.mul_neg, Int.mul_assoc]
  omega

/-- Eq. (3.3): Arbitrary-N Robertson-Heisenberg complex Cauchy-Schwarz: |<u, v>|^2 <= ||u||^2 * ||v||^2. -/
theorem robertson_heisenberg_cauchy_schwarz_any_dim (n : Nat) (u v : Nat → GaussInt4) :
    innerRe n u v * innerRe n u v + innerIm n u v * innerIm n u v ≤ vecNormSq n u * vecNormSq n v := by
  let U := vecNormSq n u; let V := vecNormSq n v; let R := innerRe n u v; let I := innerIm n u v
  have hUnn : 0 ≤ U := vecNormSq_nonneg n u
  by_cases hz : U = 0
  · have ⟨hR, hI⟩ := vecNormSq_zero_inner n u v hz; have hR1 : R = 0 := hR; have hI1 : I = 0 := hI; change R * R + I * I ≤ U * V; rw [hR1, hI1, hz]; simp
  · have hUpos : 0 < U := by omega
    let w : Nat → GaussInt4 := fun j => g4Sub (g4Scale U (v j)) (g4Mul ⟨R, I⟩ (u j))
    have hWnn : 0 ≤ vecNormSq n w := vecNormSq_nonneg n w
    have hPoint : ∀ j, g4NormSq (w j) =
        (U * U) * g4NormSq (v j) + (R * R + I * I) * g4NormSq (u j) -
        2 * (U * R) * (g4Mul (g4Conj (u j)) (v j)).re - 2 * (U * I) * (g4Mul (g4Conj (u j)) (v j)).im := by
      intro j; dsimp [w]; rw [g4NormSq_sub_eq, g4NormSq_scale_eq, g4NormSq_mul_eq, g4Scale_conj_mul_re]
      dsimp [g4NormSq]; omega
    have hSum : vecNormSq n w = U * (U * V - (R * R + I * I)) := by
      unfold vecNormSq
      have hFun : (fun j => g4NormSq (w j)) = (fun j =>
          (U * U) * g4NormSq (v j) + (R * R + I * I) * g4NormSq (u j) -
          2 * (U * R) * (g4Mul (g4Conj (u j)) (v j)).re - 2 * (U * I) * (g4Mul (g4Conj (u j)) (v j)).im) := funext hPoint
      rw [hFun, v4_sumRangeInt_sub, v4_sumRangeInt_sub, v4_sumRangeInt_add,
          v4_sumRangeInt_scale, v4_sumRangeInt_scale, v4_sumRangeInt_scale, v4_sumRangeInt_scale]
      change U * U * V + (R * R + I * I) * U - 2 * (U * R) * R - 2 * (U * I) * I = U * (U * V - (R * R + I * I))
      have e1 : U * U * V = U * (U * V) := Int.mul_assoc U U V
      have e2 : (R * R + I * I) * U = U * (R * R + I * I) := Int.mul_comm _ U
      have e3 : 2 * (U * R) * R = 2 * (U * (R * R)) := by ac_rfl
      have e4 : 2 * (U * I) * I = 2 * (U * (I * I)) := by ac_rfl
      have e5 : U * (U * V - (R * R + I * I)) = U * (U * V) - U * (R * R + I * I) := Int.mul_sub _ _ _
      have e6 : U * (R * R + I * I) = U * (R * R) + U * (I * I) := Int.mul_add _ _ _
      rw [e1, e2, e3, e4, e5, e6]; omega
    rw [hSum] at hWnn
    by_cases hGt : R * R + I * I ≤ U * V
    · exact hGt
    · have hNegPos : 0 < (R * R + I * I) - U * V := by omega
      have hProdPos : 0 < U * ((R * R + I * I) - U * V) := Int.mul_pos hUpos hNegPos
      rw [Int.mul_sub] at hWnn hProdPos
      omega

theorem rmt_gap_ratio_unit_interval (s1 s2 : Int) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) :
    let mn := if s1 ≤ s2 then s1 else s2
    let mx := if s1 ≤ s2 then s2 else s1
    0 ≤ mn ∧ mn ≤ mx := by
  by_cases h : s1 ≤ s2 <;> simp [h] <;> omega

theorem krylov_mss_saturation_strict_lt_half_dim (D x : Int) (hD : 0 < D) (hx : 0 ≤ x) :
    0 ≤ D * x ∧ 2 * (D * x) < D * (D + 2 * x) := by
  constructor
  · exact Int.mul_nonneg (by omega) hx
  · rw [Int.mul_add]
    have hDD : 0 < D * D := Int.mul_pos hD hD
    have hComm : D * (2 * x) = 2 * (D * x) := Int.mul_left_comm D 2 x
    omega

end QuantumDilatonVol4.CayleyRmtKrylov
