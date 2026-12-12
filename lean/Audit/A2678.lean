import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace Audit.A2678

open Matrix
open scoped ComplexOrder

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Vec (d : ℕ) := Fin d → ℂ

def upper {m : ℕ} (z : Vec m) : Prop := ∀ i, 0 < (z i).im

def stableV4 {m : ℕ} (f : Vec m → ℂ) : Prop :=
  ∀ z : Vec m, upper z → f z ≠ 0

def stableWithZero {m : ℕ} (f : Vec m → ℂ) : Prop :=
  (∀ z, f z = 0) ∨ stableV4 f

def claim_1 : Prop :=
  ∀ (m d : ℕ) (A : Fin m → Mat d), (∀ i, (A i).PosSemidef) →
    (∃ q : MvPolynomial (Fin m) ℝ, ∀ z : Vec m,
       MvPolynomial.eval₂ Complex.ofRealHom z q = det (∑ i, z i • A i)) ∧
    stableV4 (fun z : Vec m => det (∑ i, z i • A i))

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have e := (h 1 1 (fun _ => 0) (fun _ => PosSemidef.zero)).2
    (fun _ => Complex.I) (by intro i; simp)
  exact e (by simp)

theorem zeroPencilWithJournalConvention :
    stableWithZero (fun z : Vec 1 => det (∑ i, z i • (0 : Mat 1))) := by
  left
  intro z
  simp

def claim_2 : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial (Fin (n+1)) ℝ) (a : ℝ),
    stableV4 (fun z : Vec (n+1) => MvPolynomial.eval₂ Complex.ofRealHom z p) →
    stableV4 (fun w : Vec n =>
      MvPolynomial.eval₂ Complex.ofRealHom (Fin.cons (a : ℂ) w) p)

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have hx : ∀ z : Vec 2, upper z →
      MvPolynomial.eval₂ Complex.ofRealHom z (MvPolynomial.X (0 : Fin 2)) ≠ 0 := by
    intro z hz
    rw [MvPolynomial.eval₂_X]
    intro h0
    have hi := hz 0
    simp [h0] at hi
  have hh := h 1 (MvPolynomial.X 0) 0 hx (fun _ => Complex.I) (by intro i; simp)
  exact hh (by simp)

theorem zeroSpecializationWithJournalConvention :
    stableWithZero (fun w : Vec 1 =>
      MvPolynomial.eval₂ Complex.ofRealHom (Fin.cons (0 : ℂ) w)
        (MvPolynomial.X (0 : Fin 2))) := by
  left
  intro w
  simp

def claim_3 : Prop :=
  ∀ (d : ℕ) (A : Mat d) (u v : Vec d), IsUnit A.det →
    det (A + replicateCol (Fin 1) u * replicateRow (Fin 1) (star v)) =
     A.det * (1 + (replicateRow (Fin 1) (star v) * A⁻¹ * replicateCol (Fin 1) u) 0 0)

theorem prove_claim_3 : claim_3 := by
  intro d A u v h
  simpa only [Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq] using
    (Matrix.det_add_mul (replicateCol (Fin 1) u) (replicateRow (Fin 1) (star v)) h)

def claim_4 : Prop :=
  ∀ (k n : ℕ) (A : Matrix (Fin k) (Fin n) ℂ) (B : Matrix (Fin n) (Fin k) ℂ),
    trace (A * B) = trace (B * A)

theorem prove_claim_4 : claim_4 := by
  intro k n A B
  exact trace_mul_comm A B

def opBound {d : ℕ} (M : Mat d) (r : ℝ) : Prop :=
  ∀ x : Vec d, (∑ i, Complex.normSq (x i)) = 1 →
    Real.sqrt (∑ i, Complex.normSq ((M.mulVec x) i)) ≤ r

def outerM {d : ℕ} (u : Vec d) : Mat d := vecMulVec u (star u)

def claim_5 : Prop :=
  ∀ (d m r : ℕ) (δ : ℝ) (u : Fin m → Vec d), 0 < d → 0 < m → 0 < r →
    (∑ i, outerM (u i)) = 1 → (∀ i, (∑ j, Complex.normSq (u i j)) ≤ δ) →
    ∃ c : Fin m → Fin r, ∀ j, opBound (∑ i with c i = j, outerM (u i))
        ((1 / Real.sqrt r + Real.sqrt δ)^2)

def claim_6 : Prop :=
  ∀ (d m : ℕ) (ε : ℝ) (n : Fin m → ℕ)
    (v : (i : Fin m) → Fin (n i) → Vec d) (p : (i : Fin m) → Fin (n i) → ℝ),
    0 < d → 0 < m → 0 < ε → (∀ i j, 0 < p i j) → (∀ i, ∑ j, p i j = 1) →
    (∑ i, ∑ j, (p i j : ℂ) • outerM (v i j)) = 1 →
    (∀ i, (∑ j, p i j * ∑ k, Complex.normSq (v i j k)) ≤ ε) →
    ∃ s : (i : Fin m) → Fin (n i), opBound (∑ i, outerM (v i (s i))) ((1 + Real.sqrt ε)^2)

def claim_7 : Prop :=
  ∀ (d : ℕ) (A B : Mat d), (∃ C : Mat d, A = Cᴴ * C) → B.PosSemidef →
    0 ≤ trace (A * B)

theorem prove_claim_7 : claim_7 := by
  rintro d A B ⟨C, rfl⟩ hB
  rw [Matrix.mul_assoc, trace_mul_comm]
  exact (hB.mul_mul_conjTranspose_same C).trace_nonneg


noncomputable def lengthV {d : ℕ} (v : Vec d) := Real.sqrt (∑ i, Complex.normSq (v i))

noncomputable def frame {d m : ℕ} (w : Fin m → Vec d) (x : Vec d) (s : Finset (Fin m)) :=
  ∑ i ∈ s, Complex.normSq (star x ⬝ᵥ w i)

def claim_8 : Prop :=
  ∃ η θ : ℝ, 2 ≤ η ∧ 0 < θ ∧ ∀ (d m : ℕ) (w : Fin m → Vec d),
    (∀ i, lengthV (w i) ≤ 1) → (∀ x : Vec d, lengthV x = 1 → frame w x Finset.univ = η) →
    ∃ c : Fin m → Fin 2, ∀ x : Vec d, lengthV x = 1 →
      ∀ j, frame w x (Finset.univ.filter fun i => c i = j) ≤ η - θ

def isPaving {d : ℕ} (T : Mat d) (r : ℕ) (ε : ℝ) : Prop :=
  ∃ c : Fin d → Fin r, ∀ j : Fin r, ∀ b : ℝ, 0 ≤ b → opBound T b →
    opBound (Matrix.of fun x y => if c x = j ∧ c y = j then T x y else 0) (ε * b)

def claim_9 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℕ, ∀ (d : ℕ) (T : Mat d),
    T.IsHermitian → (∀ i, T i i = 0) → isPaving T r ε

def claim_27 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ (d : ℕ) (T : Mat d), T.IsHermitian → (∀ i, T i i = 0) →
    ∃ r : ℕ, (r : ℝ) = (6 / ε)^4 ∧ isPaving T r ε

theorem refute_claim_27 : ¬ claim_27 := by
  intro h
  obtain ⟨r, he, _⟩ := h (4/5) (by norm_num) 1 0 (by simp) (by simp)
  have hu : (r : ℝ) < 3165 := by rw [he]; norm_num
  have hl : (3164 : ℝ) < r := by rw [he]; norm_num
  have hr : 3164 < r := by exact_mod_cast hl
  have hu' : r < 3165 := by exact_mod_cast hu
  omega

def claim_28 : Prop :=
  ∀ r : {ε : ℝ // 0 < ε} → ℕ,
  (∀ (n : ℕ) (Q : Mat (2*n)), Q.IsHermitian → Q * Q = Q → (∀ i, Q i i = 1/2) →
    ∀ ε, isPaving Q (r ε) ((1 + ε.val)/2)) →
  ∀ (n : ℕ) (T : Mat n), T.IsHermitian → (∀ i, T i i = 0) →
    ∀ ε, isPaving T (r ε ^ 2) ε.val

def claim_15 : Prop :=
  ∀ (d : ℕ) (A B : Mat d), IsUnit A.det →
    HasDerivAt (fun t : ℂ => (A + t • B).det) (A.det * trace (A⁻¹ * B)) 0

def jacobiUnrestrictedParameter : Prop :=
  ∀ (d : ℕ) (A B : Mat d), IsUnit A.det → ∀ t : ℂ,
    HasDerivAt (fun s : ℂ => (A + s • B).det) (A.det * trace (A⁻¹ * B)) t

theorem jacobiUnrestrictedParameterFails : ¬ jacobiUnrestrictedParameter := by
  intro h
  have H := h 2 1 1 (by simp) 1
  have f : (fun s : ℂ => ((1 : Mat 2) + s • (1 : Mat 2)).det) =
      (fun s : ℂ => (1 + s)^2) := by
    funext s
    simp [Matrix.det_fin_two, pow_two]
  rw [f] at H
  have hd : HasDerivAt (fun s : ℂ => (1+s)^2) (2*(1+1)^1*(0+1)) 1 := by
    have hg : HasDerivAt (fun z : ℂ => 1 + z) (0 + 1) 1 := HasDerivAt.add (hasDerivAt_const _ _) (hasDerivAt_id' _)
    simpa [Pi.pow_def] using hg.pow 2
  have impossible := H.unique hd
  norm_num [Matrix.trace, Fin.sum_univ_two] at impossible

abbrev Multi (n : ℕ) := MvPolynomial (Fin n) ℝ
def realStable {n : ℕ} (p : Multi n) : Prop :=
  ∀ z : Vec n, upper z → MvPolynomial.eval₂ Complex.ofRealHom z p ≠ 0

def claim_14 : Prop :=
  ∀ (m : ℕ) (p : Multi (m+1)), realStable p →
    realStable (p - MvPolynomial.pderiv 0 p)

def pencilRep (p : Multi 2) {d : ℕ} (A B C : Mat d) : Prop :=
  A.PosSemidef ∧ B.PosSemidef ∧ C.IsHermitian ∧
  ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∀ z : Vec 2, MvPolynomial.eval₂ Complex.ofRealHom z p =
    s * (z 0 • A + z 1 • B + C).det

def claim_22 : Prop :=
  ∀ (p : Multi 2) (d : ℕ), realStable p → p.totalDegree = d →
    ∃ A B C : Mat d, pencilRep p A B C

theorem degreeZeroPencilNecessity (p : Multi 2) (A B C : Mat 0)
    (h : pencilRep p A B C) :
    ∀ z : Vec 2, MvPolynomial.eval₂ Complex.ofRealHom z p = 1 ∨
                  MvPolynomial.eval₂ Complex.ofRealHom z p = -1 := by
  obtain ⟨_, _, _, s, hs, he⟩ := h
  intro z
  rw [he, Matrix.det_isEmpty, mul_one]
  exact hs

theorem refute_claim_22 : ¬ claim_22 := by
  intro h
  have hc : realStable (MvPolynomial.C (2 : ℝ) : Multi 2) := by
    intro z hz
    simp
  obtain ⟨A,B,C,hp⟩ := h _ 0 hc (by simp)
  have heq := degreeZeroPencilNecessity _ A B C hp 0
  norm_num at heq

def claim_23 : Prop :=
  ∀ (p : Multi 2) (d : ℕ), realStable p → p.totalDegree = d →
    ∀ A B C : Mat d, pencilRep p A B C → ∀ s t : ℝ, 0 < s → 0 < t →
      ((s : ℂ) • A + (t : ℂ) • B).PosDef

abbrev CR := ℂ → ℂ

def factored {d : ℕ} (f : CR) (a : Fin d → ℝ) : Prop :=
  Monotone a ∧ ∃ k : ℝ, 0 < k ∧ ∀ z : ℂ, f z = k * ∏ i, (z - a i)

def common {ι : Type} (n : ℕ) (f : ι → CR) : Prop :=
  ∃ b : Fin n → ℝ, Monotone b ∧ ∀ i, ∃ a : Fin (n+1) → ℝ,
    factored (f i) a ∧ ∀ j, a (Fin.castSucc j) ≤ b j ∧ b j ≤ a (Fin.succ j)

def maxroot (f : CR) (r : ℝ) : Prop :=
  f r = 0 ∧ ∀ s : ℝ, f s = 0 → s ≤ r

def rootLe (f g : CR) : Prop :=
  ∃ x y, maxroot f x ∧ maxroot g y ∧ x ≤ y

def claim_10 : Prop :=
  ∀ (n k : ℕ) (f : Fin k → CR), 0 < k →
    (∀ i, ∃ a : Fin (n+1) → ℝ, factored (f i) a) →
    common n f → ∃ i, rootLe (f i) (fun z => ∑ j, f j z)

abbrev ChoiceAt {m : ℕ} (l : Fin m → ℕ) := (i : Fin m) → Fin (l i)

def family {m : ℕ} (n : ℕ) (l : Fin m → ℕ) (f : ChoiceAt l → CR) : Prop :=
  (∀ s, ∃ a : Fin (n+1) → ℝ, factored (f s) a) ∧
  ∀ (s : ChoiceAt l) (i : Fin m),
    common n (fun j : Fin (l i) => fun z =>
      ∑ t : ChoiceAt l, if (∀ k : Fin m, k < i → t k = s k) ∧ t i = j then f t z else 0)

def claim_11 : Prop :=
  ∀ (n m : ℕ) (l : Fin m → ℕ) (f : ChoiceAt l → CR),
    (∀ i, 0 < l i) → family n l f → ∃ s, rootLe (f s) (fun z => ∑ t, f t z)

def claim_12 : Prop :=
  ∀ (n k : ℕ) (f : Fin k → Polynomial ℝ), 0 < k →
    (∀ i, (f i).natDegree = n+1 ∧ 0 < (f i).leadingCoeff) →
    (common n (fun i z => (f i).eval₂ Complex.ofRealHom z) ↔
      ∀ c : Fin k → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i = 1 →
        ∃ a : Fin (n+1) → ℝ, factored (fun z => ∑ i, (c i : ℂ) * (f i).eval₂ Complex.ofRealHom z) a)

def closedCircular (A : Set ℂ) : Prop :=
  (∃ (c : ℂ) (r : ℝ), 0 ≤ r ∧ A = {z | ‖z-c‖ ≤ r}) ∨
  (∃ (a : ℂ) (b : ℝ), a ≠ 0 ∧ A = {z | (a*z).re ≤ b}) ∨
  (∃ (c : ℂ) (r : ℝ), 0 ≤ r ∧ A = {z | r ≤ ‖z-c‖})

def claim_13 : Prop :=
  ∀ (q : Polynomial ℂ) (A : Set ℂ), q ≠ 0 → closedCircular A →
    (∀ z : ℂ, q.eval z = 0 → z ∈ A) → ∀ scalar z : ℂ,
    q.eval z - scalar * q.derivative.eval z = 0 →
    z ∈ convexHull ℝ {w : ℂ | ∃ a ∈ A, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      w = a + (t : ℂ) * q.natDegree * scalar}

noncomputable def charF {d : ℕ} (A : Mat d) (x : ℂ) := (x • (1 : Mat d) - A).det

noncomputable def act {d : ℕ} (A : Mat d) (F : Mat d → ℂ) (M : Mat d) :=
  F M - deriv (fun t : ℂ => F (M + t • A)) 0

noncomputable def mixed {d m : ℕ} (A : Fin m → Mat d) (x : ℂ) :=
  ((List.finRange m).foldr (fun i F => act (A i) F) Matrix.det) (x • (1 : Mat d))

def weights {m : ℕ} {l : Fin m → ℕ} (p : (i : Fin m) → Fin (l i) → ℝ) : Prop :=
  (∀ i j, 0 < p i j) ∧ ∀ i, ∑ j, p i j = 1

noncomputable def leaf {d m : ℕ} {l : Fin m → ℕ}
    (v : (i : Fin m) → Fin (l i) → Vec d)
    (p : (i : Fin m) → Fin (l i) → ℝ) (s : ChoiceAt l) (x : ℂ) :=
  (∏ i, (p i (s i) : ℂ)) * charF (∑ i, outerM (v i (s i))) x

def claim_16 : Prop :=
  ∀ (d m : ℕ) (l : Fin m → ℕ) (v : (i : Fin m) → Fin (l i) → Vec d)
    (p : (i : Fin m) → Fin (l i) → ℝ), weights p →
    ∀ x : ℂ, (∑ s : ChoiceAt l, leaf v p s x) =
      mixed (fun i => ∑ j, (p i j : ℂ) • outerM (v i j)) x

open MeasureTheory

def claim_17 : Prop :=
  ∀ (d : ℕ) (A : Mat d) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (v : Ω → Vec d), Measurable v →
    (∀ i j, Integrable (fun w => outerM (v w) i j) μ) →
    Integrable (fun w => (A - outerM (v w)).det) μ →
    (∫ w, (A - outerM (v w)).det ∂μ) =
      act (Matrix.of fun i j => ∫ w, outerM (v w) i j ∂μ) Matrix.det A

def claim_18 : Prop :=
  ∀ (d m : ℕ) (A : Fin m → Mat d), (∀ i, (A i).PosSemidef) →
    ∃ a : Fin d → ℝ, factored (mixed A) a

def claim_19 : Prop :=
  ∀ (n m : ℕ) (l : Fin m → ℕ) (v : (i : Fin m) → Fin (l i) → Vec (n+1))
    (p : (i : Fin m) → Fin (l i) → ℝ), weights p →
    (∀ i, Function.Injective (v i)) → family n l (leaf v p)

def claim_20 : Prop :=
  ∀ (d m : ℕ) (A : Fin m → Mat d) (ε : ℝ), 0 < d →
    (∀ i, (A i).PosSemidef) → (∑ i, A i) = 1 → (∀ i, trace (A i) ≤ (ε : ℂ)) →
    ∃ r, maxroot (mixed A) r ∧ r ≤ (1 + Real.sqrt ε)^2

noncomputable def varAct {m : ℕ} (i : Fin m) (F : Vec m → ℂ) (y : Vec m) :=
  F y - deriv (fun t : ℂ => F (y + Pi.single i t)) 0

def claim_21 : Prop :=
  ∀ (d m : ℕ) (A : Fin m → Mat d), (∀ i, (A i).PosSemidef) → (∑ i, A i) = 1 →
    ∀ x : ℂ, mixed A x = ((List.finRange m).foldr varAct
      (fun y => det (∑ i, y i • A i))) (fun _ => x)

theorem translate_pencil {d m : ℕ} (A : Fin m → Mat d) (is : List (Fin m))
    (y : Vec m) : (is.foldr varAct (fun w => det (∑ i, w i • A i))) y =
      (is.foldr (fun i F => act (A i) F) Matrix.det) (∑ i, y i • A i) := by
  induction is generalizing y with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldr_cons, varAct, act, ih]
    have hs : ∀ t : ℂ, (∑ j, (y + (Pi.single i t : Vec m)) j • A j) =
        (∑ j, y j • A j) + t • A i := by
      intro t
      simp [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]
    simp only [hs]

theorem prove_claim_21 : claim_21 := by
  intro d m A _ hs x
  rw [translate_pencil, ← Finset.smul_sum, hs]
  rfl

abbrev RV (m : ℕ) := Fin m → ℝ

noncomputable def valR {m : ℕ} (p : Multi m) (z : RV m) :=
  MvPolynomial.eval z p

def isAbove {m : ℕ} (p : Multi m) (z : RV m) : Prop :=
  ∀ t : RV m, (∀ i, 0 ≤ t i) → 0 < valR p (z+t)

noncomputable def barrier {m : ℕ} (p : Multi m) (i : Fin m) (z : RV m) :=
  valR (MvPolynomial.pderiv i p) z / valR p z

def claim_24 : Prop :=
  ∀ (m : ℕ) (p : Multi m) (z : RV m), realStable p → isAbove p z →
  ∀ (i j : Fin m) (δ : ℝ), 0 ≤ δ →
    barrier p i (z + Pi.single j δ) ≤ barrier p i z ∧
    barrier p i (z + Pi.single j δ) ≤ barrier p i z +
      δ * deriv (fun s : ℝ => barrier p i (z + Pi.single j s)) δ

def claim_25 : Prop :=
  ∀ (m : ℕ) (p : Multi m) (z : RV m) (i : Fin m),
    realStable p → isAbove p z → barrier p i z < 1 →
    isAbove (p - MvPolynomial.pderiv i p) z

def claim_26 : Prop :=
  ∀ (m : ℕ) (p : Multi m) (z : RV m) (j : Fin m) (δ : ℝ),
    realStable p → isAbove p z → 0 < δ → barrier p j z ≤ 1 - 1 / δ →
    ∀ i, valR (p - MvPolynomial.pderiv j p) (z + Pi.single j δ) ≠ 0 ∧
      barrier (p - MvPolynomial.pderiv j p) i (z + Pi.single j δ) ≤ barrier p i z

def claim_35 : Prop :=
  ∀ (m : ℕ) (p : Multi m) (z : RV m) (i : Fin m),
    realStable p → isAbove p z →
    let q := fun t : ℝ => valR p (Function.update z i t)
    ∃ (r : ℕ) (l : Fin r → ℝ) (c : ℝ), c ≠ 0 ∧
      (∀ t, q t = c * ∏ j, (t - l j)) ∧ (∀ j, z i ≠ l j) ∧
      barrier p i z = deriv q (z i) / q (z i) ∧
      deriv q (z i) / q (z i) = ∑ j, 1 / (z i - l j)

noncomputable def md {d : ℕ} (L : List (Mat d)) :=
  let Ds := L ++ List.replicate (d - L.length) (1 : Mat d)
  (Ds.foldr (fun A (F : Mat d → ℂ) M => deriv (fun t : ℂ => F (M + t • A)) 0)
    Matrix.det) (0 : Mat d) / ((d - L.length).factorial : ℂ)

def claim_29 : Prop :=
  ∀ (d : ℕ) (A : Fin d → Mat d),
    mixed A 0 = md (List.ofFn A)

def claim_30 : Prop :=
  ∀ (d : ℕ) (A : Mat d), 0 < d → md [A] = trace A

def claim_31 : Prop :=
  ∀ (d m : ℕ) (A : Fin m → Mat d) (x : ℂ),
    mixed A x = ∑ k ∈ Finset.range (d+1), x^(d-k) * (-1 : ℂ)^k *
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, md ((S.sort (· ≤ ·)).map A)

def diagOnly {d : ℕ} (A : Mat d) := ∀ i j, i ≠ j → A i j = 0

def matching {d : ℕ} (S : Finset (Fin d × Fin d)) : Prop :=
  Set.InjOn Prod.fst (S : Set (Fin d × Fin d)) ∧ Set.InjOn Prod.snd (S : Set (Fin d × Fin d))

noncomputable def matchPoly {d : ℕ} (A : Fin d → Mat d) (x : ℂ) : ℂ := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset (Fin d × Fin d)).powerset.filter matching,
    (-1 : ℂ)^S.card * x^(d-S.card) * ∏ ij ∈ S, A ij.1 ij.2 ij.2

def claim_32 : Prop :=
  ∀ (d : ℕ) (A : Fin d → Mat d), (∀ i, diagOnly (A i)) →
    ∀ x, mixed A x = matchPoly A x

noncomputable def lag {d : ℕ} (m : ℕ) (x : ℂ) :=
  ∑ k ∈ Finset.range (d+1), ((m.choose (d-k) : ℕ) : ℂ) *
    (-(m : ℂ) * x)^k / (k.factorial : ℂ)

def claim_34 : Prop :=
  ∀ d m : ℕ, 0 < d → 0 < m →
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x, mixed (fun _ : Fin m => (1 / (m : ℂ)) • (1 : Mat d)) x =
      c * lag (d := d) m x

def claim_36 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ k ≥ N, 0 < k → ∃ r : ℝ, maxroot (lag (d := k*a) (k*b)) r ∧
      |r - (1 + Real.sqrt ((a : ℝ) / b))^2| < ε
noncomputable def weight33 {d : ℕ} (A : Fin d → Mat d) (e : Fin d × Fin d) : ℝ :=
  (A e.1 e.2 e.2).re

def extrema33 {d : ℕ} (A : Fin d → Mat d) (a b : ℝ) :=
  (∃ e, weight33 A e = a) ∧ (∃ e, weight33 A e = b) ∧ 0 < a ∧
  ∀ e, 0 < weight33 A e → a ≤ weight33 A e ∧ weight33 A e ≤ b

noncomputable def mssBound33 {d : ℕ} (A : Fin d → Mat d) (i : Fin d) : ℝ :=
  (1 + Real.sqrt (trace (A i)).re)^2
noncomputable def heilmannLieb33 (smallest largest : ℝ) : ℝ :=
  2 * Real.sqrt (max (1 - smallest) (largest / 4))
def growingDegree33 {d : ℕ} (A : Fin d → Mat d) (r : ℕ) :=
  ∃ i : Fin d, ∃ S : Finset (Fin d), r ≤ S.card ∧ ∀ j ∈ S, 0 < weight33 A (i,j)
def claim_33 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ R : ℕ, 1 ≤ R ∧
  ∀ (d : ℕ) (A : Fin d → Mat d), 0 < d →
    (∀ i, (A i).PosSemidef ∧ diagOnly (A i)) →
    (∀ i j, trace (A i) = trace (A j)) → (∑ i, A i) = 1 →
    (∀ i, (∑ j, A i j j) = 1) ∧ (∀ j, (∑ i, A i j j) = 1) ∧
    ∃ a b : ℝ, extrema33 A a b ∧ ∀ i,
      0 ≤ mssBound33 A i - (heilmannLieb33 a b)^2 ∧
      mssBound33 A i - (heilmannLieb33 a b)^2 ≤ 4 * a ∧
      (R ≤ d → growingDegree33 A R →
       |(heilmannLieb33 a b)^2 / mssBound33 A i - 1| < η)
theorem prove_claim_33 : claim_33 := by
  classical
  intro η hη
  obtain ⟨R,hR⟩ := exists_nat_gt (1/η)
  have hr : (0:ℝ) < R := (one_div_pos.mpr hη).trans hR
  refine ⟨R,by exact_mod_cast (show 0 < R by exact_mod_cast hr),?_⟩
  intro d A hd hA htr hI
  have hrow : ∀ i, (∑ j, A i j j) = 1 := by
    intro i
    change trace (A i) = 1
    have e := congrArg Matrix.trace hI
    rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at e
    have f : (∑ j, trace (A j)) = ∑ _j : Fin d, trace (A i) :=
      Finset.sum_congr rfl (fun j _ => htr j i)
    rw [f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
    exact mul_left_cancel₀ (show (d : ℂ) ≠ 0 by exact_mod_cast hd.ne') (by simpa using e)
  have hw (i j : Fin d) : 0 ≤ weight33 A (i,j) :=
    (Complex.nonneg_iff.mp (show 0 ≤ A i j j from (hA i).1.diag_nonneg)).1
  have sumw (i : Fin d) : ∑ j, weight33 A (i,j) = 1 := by
    simpa [weight33,Complex.re_sum] using congrArg Complex.re (hrow i)
  let E := Finset.univ.filter (fun e : Fin d × Fin d => 0 < weight33 A e)
  have ne : E.Nonempty := by
    let i : Fin d := ⟨0,hd⟩
    by_contra bad
    have he : ∑ j, weight33 A (i,j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact le_antisymm (le_of_not_gt (fun h => bad ⟨(i,j),Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h⟩⟩)) (hw i j)
    exact one_ne_zero ((sumw i).symm.trans he)
  obtain ⟨l,hl,minw⟩ := E.exists_min_image (weight33 A) ne
  obtain ⟨u,hu,maxw⟩ := E.exists_max_image (weight33 A) ne
  let a := weight33 A l
  let b := weight33 A u
  have ha : 0 < a := (Finset.mem_filter.mp hl).2
  have hb : 0 < b := (Finset.mem_filter.mp hu).2
  have hb1 : b ≤ 1 := by
    rw [← sumw u.1]
    exact Finset.single_le_sum (f := fun j => weight33 A (u.1,j))
      (fun j _ => hw u.1 j) (Finset.mem_univ u.2)
  have hcol : ∀ j, (∑ i, A i j j) = 1 := by
    intro j
    rw [← Matrix.sum_apply,hI,Matrix.one_apply_eq]
  refine ⟨hrow,hcol,a,b,⟨⟨l,rfl⟩,⟨u,rfl⟩,ha,?_⟩,?_⟩
  · intro e he
    have mem : e ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    exact ⟨minw e mem,maxw e mem⟩
  intro i
  have mss : mssBound33 A i = 4 := by
    have tr : trace (A i) = 1 := hrow i
    norm_num [mssBound33,tr]
  have pos : 0 ≤ max (1-a) (b/4) := le_trans (by linarith : 0 ≤ b/4) (le_max_right _ _)
  have up : max (1-a) (b/4) ≤ 1 := max_le (by linarith) (by linarith)
  have low := le_max_left (1-a) (b/4)
  have eq : (heilmannLieb33 a b)^2 = 4 * max (1-a) (b/4) := by
    rw [heilmannLieb33,mul_pow,Real.sq_sqrt pos]
    norm_num
  rw [mss,eq]
  refine ⟨by linarith,by linarith,?_⟩
  rintro _ ⟨k,S,hS,edge⟩
  have small : (R:ℝ)*a ≤ 1 := by
    calc
      (R:ℝ)*a ≤ (S.card:ℝ)*a := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) ha.le
      _ = ∑ _j ∈ S, a := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, weight33 A (k,j) := Finset.sum_le_sum (fun j hj =>
        minw (k,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge j hj⟩))
      _ ≤ ∑ j, weight33 A (k,j) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun j _ _ => hw k j)
      _ = 1 := sumw k
  have lt : a < η := lt_of_mul_lt_mul_left
    (lt_of_le_of_lt small ((div_lt_iff₀ hη).mp hR)) hr.le
  exact abs_lt.mpr ⟨by linarith,by linarith⟩


theorem refute_claim_29 : ¬ claim_29 := by
  intro h
  have h1 := h 1 (fun _ => (1 : Mat 1))
  have a : (List.finRange 1) = [0] := by decide
  have b : (List.ofFn (fun _ : Fin 1 => (1 : Mat 1))) = [1] := by rfl
  have ht : (fun t : ℂ => det ((0 : Mat 1) + t • (1 : Mat 1))) = (fun t => t) := by
    funext t
    simp [Matrix.det_fin_one]
  have hh : deriv (fun t : ℂ => det ((0 : Mat 1) + t • (1 : Mat 1))) 0 = 1 := by
    rw [ht]
    exact (hasDerivAt_id' (0 : ℂ)).deriv
  simp only [mixed, a, md, b, List.length_cons, List.length_nil, Nat.sub_self,
    List.replicate_zero, List.append_nil, List.foldr_cons, List.foldr_nil, act,
    zero_smul, hh, Matrix.det_fin_one, Matrix.zero_apply] at h1
  norm_num at h1

theorem atLast {n : ℕ} {a : Fin (n+1) → ℝ} {f : CR} (h : factored f a) :
    maxroot f (a (Fin.last n)) := by
  obtain ⟨mono,k,pos,eq⟩ := h
  constructor
  · rw [eq,Finset.prod_eq_zero (Finset.mem_univ (Fin.last n)) (by simp),mul_zero]
  · intro s e
    rw [eq] at e
    have w : (k:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left w)
    have u : s = a i := Complex.ofReal_injective (sub_eq_zero.mp hi)
    exact u ▸ mono (Fin.le_last i)

theorem prove_claim_10 : claim_10 := by
  classical
  intro n k f pos _ commonF
  obtain ⟨b,_,ha⟩ := commonF
  choose a data inter using ha
  choose c cp hf using (fun i => (data i).2)
  let last := Fin.last n
  let r := fun i => a i last
  let : Nonempty (Fin k) := ⟨⟨0,pos⟩⟩
  obtain ⟨u,_,lo⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨v,_,hi⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  let F := fun t : ℝ => ∑ i, c i * ∏ j, (t - a i j)
  have eq (t : ℝ) : (∑ i, f i t) = (F t : ℂ) := by
    simp only [F,hf,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_sub]
  have cont : Continuous F := by
    unfold F
    apply continuous_finsetSum
    intro i _
    apply continuous_const.mul
    exact continuous_finsetProd (f:=fun j (t:ℝ) => t - a i j) Finset.univ
      (fun j _ => continuous_id.sub continuous_const)
  have neg : F (r u) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    apply mul_nonpos_of_nonneg_of_nonpos (cp i).le
    rw [Fin.prod_univ_castSucc]
    refine mul_nonpos_of_nonneg_of_nonpos (Finset.prod_nonneg ?_) (sub_nonpos.mpr (lo i (Finset.mem_univ i)))
    intro j _
    exact sub_nonneg.mpr (((inter i j).1.trans (inter u j).2).trans ((data u).1 (Fin.le_last _)))
  have large (x : ℝ) (g : r v < x) : 0 < F x := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    apply mul_pos (cp i)
    apply Finset.prod_pos
    intro j _
    exact sub_pos.mpr (lt_of_le_of_lt (((data i).1 (Fin.le_last j)).trans (hi i (Finset.mem_univ i))) g)
  let t := r v + 1
  have vt : r v < t := by unfold t;linarith
  have root : ∃ w ∈ Set.Icc (r u) t, F w = 0 :=
    intermediate_value_Icc ((lo v (Finset.mem_univ v)).trans vt.le) cont.continuousOn
      (show (0:ℝ) ∈ Set.Icc (F (r u)) (F t) from ⟨neg,(large _ vt).le⟩)
  obtain ⟨w,hw,zw⟩ := root
  let Z := Set.Icc (r u) t ∩ F ⁻¹' {0}
  have compact : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage cont)
  obtain ⟨y,hy,my⟩ := compact.exists_isMaxOn (show Z.Nonempty from ⟨w,hw,zw⟩) continuousOn_id
  refine ⟨u,r u,y,atLast (data u),⟨?_,?_⟩,hy.1.1⟩
  · have yy : F y = 0 := hy.2
    change (∑ j, f j y) = 0
    rw [eq,yy,Complex.ofReal_zero]
  · intro s es
    change (∑ j, f j s) = 0 at es
    rw [eq] at es
    have ze := Complex.ofReal_eq_zero.mp es
    by_cases su : s < r u
    · exact su.le.trans hy.1.1
    have st : s ≤ t := le_of_not_gt (fun h => (large s (vt.trans h)).ne' ze)
    exact my (show s ∈ Z from ⟨⟨le_of_not_gt su,st⟩,ze⟩)
theorem rootTrans {f g h : CR} (fg : rootLe f g) (gh : rootLe g h) : rootLe f h := by
  obtain ⟨a,b,ha,hb,ab⟩ := fg
  obtain ⟨b',c,hb',hc,bc⟩ := gh
  exact ⟨a,c,ha,hc,ab.trans ((hb'.2 _ hb.1).trans bc)⟩

theorem prove_claim_11 : claim_11 := by
  classical
  intro n m l f pos fam
  let pref (s : ChoiceAt l) (j : ℕ) : CR := fun z =>
    ∑ t : ChoiceAt l, if ∀ k : Fin m, k.val < j → t k = s k then f t z else 0
  have descend : ∀ j, j ≤ m → ∀ s, ∃ t, rootLe (f t) (pref s j) := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self =>
      intro s
      have full : pref s m = f s := by
        funext z
        have cond (t : ChoiceAt l) : (∀ k : Fin m, k.val < m → t k = s k) ↔ t = s :=
          ⟨fun h => funext (fun k => h k k.isLt),fun e k _ => congrFun e k⟩
        simp only [pref,cond,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      obtain ⟨a,ha⟩ := fam.1 s
      rw [full]
      exact ⟨s,_,_,atLast ha,atLast ha,le_rfl⟩
    | of_succ j hj ih =>
      intro s
      let i : Fin m := ⟨j,hj⟩
      let G := fun b : Fin (l i) => fun z : ℂ =>
        ∑ t : ChoiceAt l, if (∀ k : Fin m, k < i → t k = s k) ∧ t i = b then f t z else 0
      have cm : common n G := fam.2 s i
      have ft : ∀ b, ∃ a : Fin (n+1) → ℝ, factored (G b) a := by
        obtain ⟨_,_,u⟩ := cm
        intro b
        obtain ⟨a,h,_⟩ := u b
        exact ⟨a,h⟩
      obtain ⟨b,step⟩ := prove_claim_10 n (l i) G (pos i) ft cm
      have total : (fun z => ∑ b, G b z) = pref s j := by
        funext z
        unfold G pref
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_eq_single (t i)]
        · simp only [and_true,eq_self]
          rfl
        · intro d _ nd
          exact ite_eq_right (fun h => nd h.2.symm)
        · simp
      let s' : ChoiceAt l := Function.update s i b
      have one : G b = pref s' (j+1) := by
        funext z
        unfold G pref
        apply Finset.sum_congr rfl
        intro t _
        have key : ((∀ k : Fin m, k < i → t k = s k) ∧ t i = b) ↔
            ∀ k : Fin m, k.val < j+1 → t k = s' k := by
          constructor
          · rintro ⟨first,now⟩ k h
            by_cases eq : k = i
            · subst k;simpa [s'] using now
            · rw [show s' k = s k from Function.update_of_ne eq _ _]
              exact first k (lt_of_le_of_ne (show k ≤ i from Nat.le_of_lt_succ h) eq)
          · intro h
            refine ⟨fun k ht => ?_,?_⟩
            · have a := h k (Nat.lt_succ_of_lt (show k.val < j from ht))
              simpa [s',ne_of_lt ht] using a
            · simpa [s'] using h i (Nat.lt_succ_self j)
        simp only [key]
      obtain ⟨t,ht⟩ := ih s'
      rw [total,one] at step
      exact ⟨t,rootTrans ht step⟩
  let s : ChoiceAt l := fun i => ⟨0,pos i⟩
  simpa [pref] using descend 0 (Nat.zero_le _) s


open Polynomial in
theorem shiftPolyD (p : Polynomial ℂ) (s : ℂ) :
    HasDerivAt (fun x : ℂ => p.eval (s+x)) (p.derivative.eval s) 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using! hp.add hq
  | monomial n a =>
    have h := ((hasDerivAt_id' (0:ℂ)).const_add s).pow n
    simpa [mul_assoc, derivative_monomial] using! h.const_mul a

noncomputable def moveI {d : ℕ} (k : ℕ) :=
  (List.replicate k (1 : Mat d)).foldr
    (fun A (F : Mat d → ℂ) M => deriv (fun t : ℂ => F (M + t • A)) 0) Matrix.det

theorem moveI_eval {d : ℕ} (k : ℕ) (A : Mat d) (z : ℂ) :
    moveI k (A + z • (1:Mat d)) =
    (Polynomial.derivative^[k] (-A).charpoly).eval z := by
  induction k generalizing z with
  | zero =>
    have idscalar : scalar (Fin d) z = z • (1:Mat d) := by
      ext i j
      by_cases h : i=j <;> simp [Matrix.scalar_apply,h]
    simp [moveI,Matrix.eval_charpoly,idscalar,add_comm]
  | succ k ih =>
    have step : (fun t : ℂ => moveI k (A + z • (1:Mat d) + t • (1:Mat d))) =
        (fun t => (Polynomial.derivative^[k] (-A).charpoly).eval (z+t)) := by
      funext t
      rw [add_assoc,← add_smul,ih]
    rw [Function.iterate_succ_apply']
    simp only [moveI,List.replicate_succ,List.foldr_cons]
    change deriv (fun t : ℂ => moveI k (A + z • (1:Mat d) + t • (1:Mat d))) 0 = _
    rw [step]
    exact (shiftPolyD _ z).deriv

theorem moveI_trace {d : ℕ} (A : Mat d) (hd : 0 < d) :
    moveI (d-1) A = ((d-1).factorial:ℂ) * trace A := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have coeff : (-A).charpoly.coeff (d-1) = trace A := by
    simpa using (Matrix.trace_eq_neg_charpoly_coeff (-A)).symm
  have H := moveI_eval (d-1) A 0
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative] at H
  simpa [
    Nat.descFactorial_self,nsmul_eq_mul,coeff] using H

theorem prove_claim_30 : claim_30 := by
  intro d A hd
  simp only [md,List.length_cons,List.length_nil,List.cons_append,List.nil_append,
    List.foldr_cons,zero_add]
  change deriv (fun t : ℂ => moveI (d-1) (t • A)) 0 / _ = _
  have F : (fun t : ℂ => moveI (d-1) (t • A)) =
      fun t : ℂ => ((d-1).factorial:ℂ) * (t * trace A) := by
    funext t
    rw [moveI_trace _ hd,Matrix.trace_smul,smul_eq_mul]
  rw [F,(((hasDerivAt_id' (0:ℂ)).mul_const (trace A)).const_mul ((d-1).factorial:ℂ)).deriv]
  have hn : ((d-1).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (d-1)
  rw [one_mul,mul_comm,mul_div_cancel_right₀ _ hn]

noncomputable def addRows17 {d : ℕ} (A : Mat d) (x y : Vec d) (s : Finset (Fin d)) : Mat d :=
  Matrix.of fun i j => A i j + (if i ∈ s then x i else 0) * y j

theorem expand17 {d : ℕ} (A : Mat d) (x y : Vec d) (s : Finset (Fin d)) :
    (addRows17 A x y s).det = A.det + ∑ i ∈ s, x i * (A.updateRow i y).det := by
  induction s using Finset.induction_on with
  | empty =>
    have h : addRows17 A x y ∅ = A := by ext; simp [addRows17]
    simp [h]
  | @insert i s hi ih =>
    let B := addRows17 A x y s
    have he : addRows17 A x y (insert i s) = B.updateRow i (B i + x i • y) := by
      ext j k
      by_cases e : j = i
      · subst j
        simp [B,addRows17,hi]
      · simp [B,addRows17,e,updateRow_ne]
    have rem : (B.updateRow i y).det = (A.updateRow i y).det := by
      apply det_eq_of_forall_row_eq_smul_add_const (fun j => if j ∈ s then x j else 0) i (by simp [hi])
      intro j k
      by_cases e : j = i
      · subst j; simp [hi]
      · simp [B,addRows17,e,updateRow_ne]
    rw [he,det_updateRow_add,updateRow_eq_self,det_updateRow_smul,rem,Finset.sum_insert hi]
    unfold B
    rw [ih]
    ring

theorem rankLine17 {d : ℕ} (A : Mat d) (x : Vec d) (t : ℂ) :
    (A + t • outerM x).det = A.det + t * ∑ i, x i * (A.updateRow i (star x)).det := by
  have e : A + t • outerM x = addRows17 A (t • x) (star x) Finset.univ := by
    ext i j; simp [addRows17,outerM,vecMulVec,mul_assoc]
  rw [e,expand17,Finset.mul_sum]
  simp [mul_assoc]

noncomputable def linDet17 {d : ℕ} (A B : Mat d) : ℂ :=
  ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∑ i, (∏ j ∈ Finset.univ.erase i, A (σ j) j) * B (σ i) i

theorem detDeriv17 {d : ℕ} (A B : Mat d) :
    HasDerivAt (fun t : ℂ => (A + t • B).det) (linDet17 A B) 0 := by
  simp only [linDet17,Matrix.det_apply',Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  have step (i : Fin d) : HasDerivAt (fun t : ℂ => A (σ i) i + t * B (σ i) i) (B (σ i) i) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℂ)).mul_const (B (σ i) i)).const_add (A (σ i) i)
  simpa using! HasDerivAt.fun_finsetProd (u:=Finset.univ) (fun i _ => step i)

theorem rankDet17 {d : ℕ} (A : Mat d) (x : Vec d) :
    (A - outerM x).det = A.det - linDet17 A (outerM x) := by
  let a := ∑ i, x i * (A.updateRow i (star x)).det
  have h : HasDerivAt (fun t : ℂ => (A + t • outerM x).det) a 0 := by
    simp_rw [rankLine17]
    simpa [a] using! ((hasDerivAt_id' (0:ℂ)).mul_const a).const_add A.det
  have ha := (detDeriv17 A (outerM x)).unique h
  rw [ha]
  simpa [sub_eq_add_neg,a] using rankLine17 A x (-1)

theorem prove_claim_17 : claim_17 := by
  intro d A Ω _ μ _ v _ hv _
  let B := fun w => outerM (v w)
  let coeff := fun (σ : Equiv.Perm (Fin d)) (i : Fin d) => ∏ j ∈ Finset.univ.erase i, A (σ j) j
  have h (σ : Equiv.Perm (Fin d)) (i : Fin d) :
      Integrable (fun w => coeff σ i * B w (σ i) i) μ := (hv _ _).const_mul _
  have h' (σ : Equiv.Perm (Fin d)) :
      Integrable (fun w => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ i, coeff σ i * B w (σ i) i) μ :=
    (integrable_finsetSum _ (fun i _ => h σ i)).const_mul _
  have h'' : Integrable (fun w => linDet17 A (outerM (v w))) μ :=
    integrable_finsetSum _ (fun σ _ => h' σ)
  simp_rw [rankDet17]
  rw [integral_sub (integrable_const _) h'', integral_const, probReal_univ, one_smul]
  unfold act
  rw [(detDeriv17 _ _).deriv]
  congr 1
  unfold linDet17
  rw [integral_finsetSum _ (fun σ _ => h' σ)]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => h σ i)]
  simp [integral_const_mul,coeff,B]

theorem linAvg16 {d r : ℕ} (A : Mat d) (v : Fin r → Vec d) (p : Fin r → ℝ) :
    linDet17 A (∑ j, (p j : ℂ) • outerM (v j)) =
      ∑ j, (p j : ℂ) * linDet17 A (outerM (v j)) := by
  unfold linDet17
  simp only [Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem avg16 {d r : ℕ} (A : Mat d) (v : Fin r → Vec d) (p : Fin r → ℝ)
    (hp : ∑ j, p j = 1) :
    (∑ j, (p j : ℂ) * (A - outerM (v j)).det) =
    A.det - linDet17 A (∑ j, (p j : ℂ) • outerM (v j)) := by
  simp_rw [rankDet17,mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Complex.ofReal_sum,hp,
    Complex.ofReal_one,one_mul,linAvg16]

theorem peel16 {d r : ℕ} {ι : Type} [Fintype ι] (A : Mat d) (v : Fin r → Vec d)
    (p : Fin r → ℝ) (hp : ∑ j, p j = 1) (w : ι → ℂ) (M : ι → Mat d) :
    (∑ j, ∑ s, ((p j:ℂ) * w s) * (A - (outerM (v j) + M s)).det) =
    act (∑ j, (p j:ℂ) • outerM (v j)) (fun B => ∑ s, w s * (B - M s).det) A := by
  let U := ∑ j, (p j:ℂ) • outerM (v j)
  have H : HasDerivAt (fun t : ℂ => ∑ s, w s * (A + t • U - M s).det)
      (∑ s, w s * linDet17 (A-M s) U) 0 := by
    apply HasDerivAt.fun_sum
    intro s _
    simp_rw [add_sub_right_comm]
    exact (detDeriv17 (A-M s) U).const_mul (w s)
  unfold act
  rw [H.deriv,← Finset.sum_sub_distrib,Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [← mul_sub,← avg16 _ _ _ hp, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [add_comm (outerM _),← sub_sub]
  ring

theorem iter16 {d m : ℕ} (l : Fin m → ℕ) (v : (i : Fin m) → Fin (l i) → Vec d)
    (p : (i : Fin m) → Fin (l i) → ℝ) (hp : ∀ i, ∑ j, p i j = 1) (A : Mat d) :
    (∑ s : ChoiceAt l, (∏ i, (p i (s i):ℂ)) * (A - ∑ i, outerM (v i (s i))).det) =
    ((List.finRange m).foldr (fun i F => act (∑ j, (p i j : ℂ) • outerM (v i j)) F)
      Matrix.det) A := by
  induction m generalizing A with
  | zero => simp [ChoiceAt]
  | succ m ih =>
    let l' : Fin m → ℕ := fun i => l i.succ
    let v' := fun (i : Fin m) => v i.succ
    let p' := fun (i : Fin m) => p i.succ
    have htail : ((List.finRange m).foldr (fun i F => act (∑ j, (p' i j : ℂ) • outerM (v' i j)) F)
        Matrix.det) = (fun B => ∑ s : ChoiceAt l', (∏ i, (p' i (s i):ℂ)) * (B - ∑ i, outerM (v' i (s i))).det) := by
      funext B
      exact (ih l' v' p' (fun i => hp i.succ) B).symm
    rw [← (Fin.consEquiv (fun i => Fin (l i))).sum_comp, Fintype.sum_prod_type,
      List.finRange_succ, List.foldr_cons, List.foldr_map]
    simp only [Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]
    rw [htail]
    exact peel16 A (v 0) (p 0) (hp 0) (fun s : ChoiceAt l' => ∏ i, (p' i (s i):ℂ))
      (fun s => ∑ i, outerM (v' i (s i)))

theorem prove_claim_16 : claim_16 := by
  intro d m l v p hp x
  exact iter16 l v p hp.2 (x • (1:Mat d))

theorem sweep13 {n : ℕ} (A : Set ℂ) (r : Fin n → ℂ) (z b : ℂ)
    (ha : ∀ i, r i ∈ A) (hne : ∀ i, z ≠ r i) (hs : b * (∑ i, 1 / (z-r i)) = 1) :
    z ∈ convexHull ℝ {w : ℂ | ∃ a ∈ A, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      w = a + (t : ℂ) * n * b} := by
  let u := fun i => 1 / (z-r i)
  let S := ∑ i, u i
  let w := fun i => Complex.normSq (u i)
  let W := ∑ i, w i
  change b*S = 1 at hs
  have ns : S ≠ 0 := by intro h; simp [h] at hs
  have spos := Complex.normSq_pos.mpr ns
  have bound : Complex.normSq S ≤ (n:ℝ)*W := by
    have tri := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ u) 2
    have cauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) (fun i => ‖u i‖)
    rw [Complex.normSq_eq_norm_sq]
    refine le_trans tri ?_
    simpa [W,w,Complex.normSq_eq_norm_sq] using cauchy
  have den := spos.trans_le bound
  have dn : 0 < (n:ℝ) := pos_of_mul_pos_left den (Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
  have dw := pos_of_mul_pos_right den dn.le
  let t := Complex.normSq S / ((n:ℝ)*W)
  have ht : t ≤ 1 := (div_le_one den).mpr bound
  have h0 : 0 ≤ t := (div_pos spos den).le
  let a : ℂ := (t:ℂ)*n*b
  have wa : (W:ℂ)*a = (starRingEnd ℂ) S := by
    have dnc : (n:ℂ) ≠ 0 := by exact_mod_cast dn.ne'
    have dwc : (W:ℂ) ≠ 0 := by exact_mod_cast dw.ne'
    unfold a t
    rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,← Complex.mul_conj]
    calc
      _ = (b*S) * (starRingEnd ℂ) S := by field_simp
      _ = _ := by rw [hs,one_mul]
  have term (i : Fin n) : (w i : ℂ) * (z-r i) = (starRingEnd ℂ) (u i) := by
    have cancel : u i * (z-r i) = 1 := one_div_mul_cancel (sub_ne_zero.mpr (hne i))
    unfold w
    rw [← Complex.mul_conj,mul_right_comm,cancel,one_mul]
  have mid : (∑ i, (w i:ℂ) * r i) + (W:ℂ)*a = (W:ℂ)*z := by
    rw [wa]
    change _ + (starRingEnd ℂ) (∑ i, u i) = _
    rw [map_sum]
    simp_rw [← term,mul_sub,Finset.sum_sub_distrib]
    unfold W
    rw [Complex.ofReal_sum,Finset.sum_mul]
    ring
  have avg : (∑ i, (w i/W) • (r i + a)) = z := by
    simp only [Complex.real_smul,Complex.ofReal_div,div_mul_eq_mul_div,← Finset.sum_div]
    apply (div_eq_iff (by exact_mod_cast dw.ne' : (W:ℂ) ≠ 0)).mpr
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,← Complex.ofReal_sum]
    rw [mul_comm z]
    exact mid
  have sum1 : (∑ i, w i/W) = 1 := by rw [← Finset.sum_div]; exact div_self dw.ne'
  rw [← avg]
  apply (convex_convexHull ℝ _).sum_mem (fun i _ => div_nonneg (Complex.normSq_nonneg _) dw.le) sum1
  intro i _
  exact subset_convexHull ℝ _ ⟨r i,ha i,t,h0,ht,rfl⟩

theorem prove_claim_13 : claim_13 := by
  intro q A hq _ ha b z e
  by_cases h : q.eval z = 0
  · exact subset_convexHull ℝ _ ⟨z,ha z h,0,by norm_num,by norm_num,by simp⟩
  let l := q.roots.toList
  have hl : (↑l : Multiset ℂ) = q.roots := Multiset.coe_toList _
  have mem (i : Fin l.length) : q.eval (l.get i) = 0 := by
    apply (Polynomial.mem_roots hq).mp
    rw [← hl]
    exact List.get_mem l i
  have ht := (IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero h
  have H : b * (∑ i, 1 / (z-l.get i)) = 1 := by
    have sumEq : (q.roots.map fun r => 1 / (z-r)).sum = ∑ i, 1 / (z-l.get i) := by
      rw [← hl,Multiset.map_coe, Multiset.sum_coe]
      conv_lhs => rw [← List.ofFn_get l,List.map_ofFn,Fin.sum_ofFn]
      rfl
    rw [← sumEq,← ht,← mul_div_assoc,← sub_eq_zero.mp e,div_self h]
  have len : q.natDegree = l.length := by rw [(IsAlgClosed.splits q).natDegree_eq_card_roots,← hl];simp
  rw [len]
  exact sweep13 A l.get z b (fun i => ha _ (mem i)) (fun i eq => h (eq.symm ▸ mem i)) H

noncomputable def linearSlice14 {m : ℕ} (i : Fin m) (z : Vec m) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Complex.ofRealHom)
    (fun j => if j=i then Polynomial.X else Polynomial.C (z j))

theorem sliceDeriv14 {m : ℕ} (i : Fin m) (z : Vec m) (p : Multi m) :
    Polynomial.derivative (linearSlice14 i z p) = linearSlice14 i z (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [linearSlice14]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.derivative_mul,hp,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul]
    by_cases e : j=i
    · subst j; simp [linearSlice14,add_comm]
    · simp [linearSlice14,e,MvPolynomial.pderiv_X_of_ne e]

theorem sliceEval14 {m : ℕ} (i : Fin m) (z : Vec m) (p : Multi m) (x : ℂ) :
    (linearSlice14 i z p).eval x =
      MvPolynomial.eval₂ Complex.ofRealHom (Function.update z i x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [linearSlice14]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.eval_mul,hp,MvPolynomial.eval₂_mul]
    by_cases e : j=i
    · subst j; simp [linearSlice14]
    · simp [linearSlice14,e]

theorem sumNegative14 (z : ℂ) (s : Multiset ℂ)
    (h : ∀ r ∈ s, r.im < z.im) :
    (s.map fun r => 1/(z-r)).sum = 0 ∨ ((s.map fun r => 1/(z-r)).sum).im < 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r s ih =>
    have h' : 0 < (z-r).im := sub_pos.mpr (h r (by simp))
    have hn : z-r ≠ 0 := by intro e; simp [e] at h'
    have neg : (1/(z-r)).im < 0 := by
      rw [one_div,Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr h') (Complex.normSq_pos.mpr hn)
    simp only [Multiset.map_cons,Multiset.sum_cons,Complex.add_im]
    right
    rcases ih (fun x hx => h x (by simp [hx])) with e|e
    · rw [e,Complex.zero_im,add_zero]; exact neg
    · exact add_neg neg e

theorem prove_claim_14 : claim_14 := by
  intro m p hp z hz
  let q := linearSlice14 0 z p
  have hval (a : Multi (m+1)) : (linearSlice14 0 z a).eval (z 0) =
      MvPolynomial.eval₂ Complex.ofRealHom z a := by simp [sliceEval14]
  have nz : q.eval (z 0) ≠ 0 := by unfold q; rw [hval]; exact hp _ hz
  have hr : ∀ r ∈ q.roots, r.im < (z 0).im := by
    intro r hr
    have qr : q.eval r = 0 := (Polynomial.mem_roots (by intro e; simp [e] at nz)).mp hr
    rw [show q = linearSlice14 0 z p from rfl,sliceEval14] at qr
    by_contra! bad
    apply hp _ _ qr
    intro j
    by_cases hj : j = 0
    · subst j; simpa using (hz 0).trans_le bad
    · simpa [hj] using hz j
  have e := (IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero nz
  intro bad
  have eq : q.eval (z 0) = q.derivative.eval (z 0) := by
    unfold q
    rw [sliceDeriv14,hval,hval]
    change MvPolynomial.eval₂Hom Complex.ofRealHom z (p - MvPolynomial.pderiv 0 p) = 0 at bad
    rw [map_sub] at bad
    exact sub_eq_zero.mp bad
  rw [← eq,div_self nz] at e
  rcases sumNegative14 (z 0) q.roots hr with l|l <;> rw [← e] at l <;> simp at l

noncomputable def L34 (d r : ℕ) (y : ℂ) :=
  ∑ k ∈ Finset.range (d+1), (r.choose (d-k) : ℂ) * y^k / (k.factorial:ℂ)

theorem LagStep34 (d r : ℕ) (y : ℂ) :
    HasDerivAt (fun t : ℂ => L34 d r (y-t)) (L34 d r y - L34 d (r+1) y) 0 := by
  let C := fun k : ℕ => (r.choose (d-k) : ℂ)
  let D := fun k : ℕ => - (C k * (k * y^(k-1)) / (k.factorial:ℂ))
  have hk (k : ℕ) : HasDerivAt (fun t : ℂ => C k * (y-t)^k / (k.factorial:ℂ)) (D k) 0 := by
    have h := ((((hasDerivAt_id' (0:ℂ)).const_sub y).pow k).const_mul (C k)).div_const (k.factorial:ℂ)
    simpa [D,neg_div] using! h
  have sum : (∑ k ∈ Finset.range (d+1), D k) = L34 d r y - L34 d (r+1) y := by
    unfold L34
    rw [Finset.sum_range_succ' D, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
    have ez : D 0 = 0 := by simp [D]
    rw [ez]
    congr 1
    · refine Finset.sum_congr rfl (fun k hk' => ?_)
      have lt := Finset.mem_range.mp hk'
      have sub : d-k = (d-(k+1))+1 := by omega
      have n : ((k:ℂ)+1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
      unfold D C
      rw [sub,Nat.choose_succ_succ,Nat.factorial_succ,Nat.succ_sub_one,Nat.cast_add,Nat.cast_mul,
        Nat.cast_add,Nat.cast_one]
      simp only [Nat.cast_add,Nat.succ_eq_add_one]
      have f : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      field_simp
      ring
    · simp
  rw [← sum]
  exact HasDerivAt.fun_sum (fun k _ => hk k)

theorem lagIter34 {d : ℕ} {m : ℕ} (hm : 0 < m) (r : ℕ) (x : ℂ) :
    mixed (fun _ : Fin r => (1 / (m:ℂ)) • (1 : Mat d)) x =
    ((d.factorial : ℂ) / (-(m:ℂ))^d) * L34 d r (-(m:ℂ)*x) := by
  have mn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have fn : (d.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  induction r generalizing x with
  | zero =>
    have h : L34 d 0 (-(m:ℂ)*x) = (-(m:ℂ)*x)^d/(d.factorial:ℂ) := by
      unfold L34
      rw [Finset.sum_eq_single_of_mem d (by simp)]
      · simp
      · intro k hk ne
        have lt := Finset.mem_range.mp hk
        rw [Nat.choose_eq_zero_of_lt (by omega : 0 < d-k)]
        simp
    rw [h]
    simp only [mixed,List.finRange_zero,List.foldr_nil,det_smul,Fintype.card_fin,det_one,mul_one,mul_pow]
    field_simp
    exact (mul_div_cancel_right₀ _ (pow_ne_zero d (neg_ne_zero.mpr mn))).symm
  | succ r ih =>
    have h : (fun t : ℂ => mixed (fun _ : Fin r => (1/(m:ℂ)) • (1:Mat d)) (x+t*(1/(m:ℂ)))) =
        fun t : ℂ => ((d.factorial:ℂ) / (-(m:ℂ))^d) * L34 d r (-(m:ℂ)*x-t) := by
      funext t
      rw [ih]
      congr 2
      field_simp
      <;> ring
    unfold mixed
    rw [List.finRange_succ,List.foldr_cons,List.foldr_map]
    rw [act]
    simp only [smul_smul,← add_smul]
    unfold mixed at ih h
    rw [ih,h,((LagStep34 d r (-(m:ℂ)*x)).const_mul ((d.factorial:ℂ)/(-(m:ℂ))^d)).deriv]
    rw [mul_sub,sub_sub_cancel]

theorem prove_claim_34 : claim_34 := by
  intro d m _ hm
  refine ⟨(d.factorial:ℂ) / (-(m:ℂ))^d, ?_, fun x => lagIter34 hm m x⟩
  exact div_ne_zero (by exact_mod_cast Nat.factorial_ne_zero d) (pow_ne_zero _ (neg_ne_zero.mpr (by exact_mod_cast hm.ne')))

open MvPolynomial in
theorem topPart23 (p : MvPolynomial (Fin 2) ℂ) (d : ℕ) (hd : p.totalDegree = d)
    (A B C : Mat d) (u : ℂ)
    (h : ∀ z : Vec 2, eval z p = u * (z 0 • A + z 1 • B + C).det)
    (bad : ∀ z : Vec 2, (z 0 • A + z 1 • B).det = 0) :
    homogeneousComponent d p = 0 := by
  apply MvPolynomial.funext
  intro z
  let M := z 0 • A + z 1 • B
  let f := fun i => eval z (homogeneousComponent i p)
  let g : Polynomial ℂ := ∑ i ∈ Finset.range (d+1), Polynomial.C (f i) * Polynomial.X ^ i
  have eq : g = Polynomial.C u *
      ((Polynomial.X : Polynomial ℂ) • M.map Polynomial.C + C.map Polynomial.C).det := by
    apply Polynomial.funext
    intro t
    have h1 : g.eval t = eval (t • z) p := by
      have su := sum_homogeneousComponent p
      rw [hd] at su
      conv_rhs => rw [← su, map_sum]
      unfold g f
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(homogeneousComponent_isHomogeneous i p).eval_smul]
      rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,mul_comm]
    rw [h1,h,Polynomial.eval_mul,Polynomial.eval_C]
    change _ = u * Polynomial.evalRingHom t _
    rw [RingHom.map_det]
    congr 2
    have sm : (t • z) 0 • A + (t • z) 1 • B = t • M := by
      simp [M,smul_add,smul_smul]
    rw [sm]
    ext i j
    simp
    exact mul_comm _ _
  have coeff : g.coeff d = f d := by
    simp [g]
  rw [eq,Polynomial.coeff_C_mul] at coeff
  have dd := Polynomial.coeff_det_X_add_C_card M C
  rw [Fintype.card_fin,show M.det = 0 from bad z] at dd
  rw [dd,mul_zero] at coeff
  rw [map_zero]; exact coeff.symm

theorem prove_claim_23 : claim_23 := by
  rintro p d hp hd A B C ⟨ha,hb,_,u,_,h⟩ s t hs ht
  have sp : 0 < (s:ℂ) := by exact_mod_cast hs
  have tp : 0 < (t:ℂ) := by exact_mod_cast ht
  have sa := ha.smul sp.le
  have tb := hb.smul tp.le
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨(sa.add tb).isHermitian,?_⟩
  intro x hx
  rw [Matrix.add_mulVec,dotProduct_add]
  by_contra hh
  have ax := sa.dotProduct_mulVec_nonneg x
  have bx := tb.dotProduct_mulVec_nonneg x
  have a0 : ((s:ℂ) • A) *ᵥ x = 0 := sa.dotProduct_mulVec_zero_iff.mp
    (by by_contra n; exact hh (add_pos_of_pos_of_nonneg (lt_of_le_of_ne ax (Ne.symm n)) bx))
  have b0 : ((t:ℂ) • B) *ᵥ x = 0 := tb.dotProduct_mulVec_zero_iff.mp
    (by by_contra n; exact hh (add_pos_of_nonneg_of_pos ax (lt_of_le_of_ne bx (Ne.symm n))))
  rw [Matrix.smul_mulVec, smul_eq_zero] at a0 b0
  have det0 (z : Vec 2) : (z 0 • A + z 1 • B).det = 0 := by
    by_contra hdet
    apply hx
    apply (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (z 0 • A + z 1 • B)).mpr (isUnit_iff_ne_zero.mpr hdet)))
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,a0.resolve_left sp.ne',b0.resolve_left tp.ne']
    simp
  let P := MvPolynomial.map Complex.ofRealHom p
  have deg : P.totalDegree = d := by
    unfold P
    rw [← hd,MvPolynomial.totalDegree,MvPolynomial.totalDegree,
      MvPolynomial.support_map_of_injective p (show Function.Injective Complex.ofRealHom from Complex.ofReal_injective)]
  have nz : P ≠ 0 := by
    have hs' := hp (fun _ => Complex.I) (by intro; simp)
    rw [MvPolynomial.eval₂_eq_eval_map] at hs'
    intro h'; exact hs' (by change MvPolynomial.eval _ P = _;rw [h',map_zero])
  have top := topPart23 P d deg A B C u (by intro z;rw [← h,MvPolynomial.eval₂_eq_eval_map]) det0
  have sn := MvPolynomial.support_nonempty.mpr nz
  obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup P.support sn (fun i => i.degree)
  have eq' : i.degree = d := eq.symm.trans deg
  have ce := congrArg (fun a : MvPolynomial (Fin 2) ℂ => a.coeff i) top
  simp only [MvPolynomial.coeff_homogeneousComponent,eq',ite_true] at ce
  exact MvPolynomial.mem_support_iff.mp hi ce

theorem upperBound35 (p : Polynomial ℂ) (a z : ℂ) (hz : 0 < z.im)
    (h : ∀ x : ℂ, 0 < x.im → p.eval x ≠ 0) :
    ‖p.eval a‖ ≤ ‖p.eval z‖ * (1 + ‖a-z‖/z.im)^p.natDegree := by
  let b := 1 + ‖a-z‖/z.im
  have bp : 0 ≤ b := by unfold b; positivity
  have hr (r : ℂ) (hr : r ∈ p.roots) : ‖a-r‖ ≤ ‖z-r‖ * b := by
    have rr : p.eval r = 0 := (Polynomial.mem_roots (by intro e; exact h z hz (by simp [e]))).mp hr
    have nr : r.im ≤ 0 := le_of_not_gt (fun w => h r w rr)
    have bd : z.im ≤ ‖z-r‖ := calc
      _ ≤ (z-r).im := by rw [Complex.sub_im]; linarith
      _ ≤ _ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have D := mul_le_mul_of_nonneg_right bd (div_nonneg (norm_nonneg (a-z)) hz.le)
    rw [mul_div_cancel₀ _ hz.ne'] at D
    unfold b
    rw [mul_add,mul_one]
    have l := norm_add_le (a-z) (z-r)
    rw [sub_add_sub_cancel] at l
    linarith
  have prodBd (s : Multiset ℂ) (hs : ∀ i ∈ s, i ∈ p.roots) :
      ‖(s.map (a-·)).prod‖ ≤ ‖(s.map (z-·)).prod‖ * b^s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons r s ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ]
      calc
        _ ≤ (‖z-r‖ * b) * (‖(s.map (z-·)).prod‖ * b^s.card) :=
          mul_le_mul (hr r (hs _ (by simp))) (ih (fun i hi => hs i (by simp [hi]))) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have sp := IsAlgClosed.splits p
  rw [sp.eval_eq_prod_roots a,sp.eval_eq_prod_roots z,sp.natDegree_eq_card_roots,
    norm_mul,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (prodBd p.roots (fun _ h => h)) (norm_nonneg _)

theorem sliceDegree35 {m : ℕ} (i : Fin m) (p : Multi m) :
    ∃ n : ℕ, ∀ z, (linearSlice14 i z p).natDegree ≤ n := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0,by simp [linearSlice14]⟩
  | add p q hp hq =>
    obtain ⟨n,h⟩ := hp
    obtain ⟨k,g⟩ := hq
    refine ⟨max n k,fun z => ?_⟩
    rw [map_add]
    exact Polynomial.natDegree_add_le _ _ |>.trans (max_le_max (h z) (g z))
  | mul_X p j hp =>
    obtain ⟨n,h⟩ := hp
    refine ⟨n+1,fun z => ?_⟩
    rw [map_mul]
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add (h z) (by by_cases e : j=i <;> simp [linearSlice14,e]))

theorem continuousEval35 {m : ℕ} (p : Multi m) (v : ℝ → Vec m)
    (hv : ∀ j, Continuous (fun t => v t j)) :
    Continuous (fun t => MvPolynomial.eval₂ Complex.ofRealHom (v t) p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp; exact continuous_const
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add] using! hp.add hq
  | mul_X p j hp => simpa only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X] using! hp.mul (hv j)

theorem evalReal35 {m : ℕ} (p : Multi m) (z : RV m) :
    MvPolynomial.eval₂ Complex.ofRealHom (fun j => (z j:ℂ)) p = (MvPolynomial.eval z p:ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp => simp [hp]

theorem sliceUpper35 {m : ℕ} (i : Fin m) (p : Multi m) (z : RV m)
    (hp : realStable p) (hn : valR p z ≠ 0) (u : ℂ) (hu : 0 < u.im) :
    (linearSlice14 i (fun j => z j) p).eval u ≠ 0 := by
  let v := fun (t : ℝ) (j : Fin m) => (z j : ℂ) + t * Complex.I
  let F := fun (x : ℂ) (t : ℝ) => (linearSlice14 i (v t) p).eval x
  have cont (x : ℂ) : Continuous (F x) := by
    unfold F
    simp_rw [sliceEval14]
    apply continuousEval35
    intro j
    by_cases e : j=i <;> simp [v,e] <;> fun_prop
  obtain ⟨n,hn'⟩ := sliceDegree35 i p
  let B := 1 + ‖(z i:ℂ)-u‖/u.im
  have bb : 1 ≤ B := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hu.le)
  have H (t : ℝ) (ht : 0 < t) : ‖F (z i) t‖ ≤ ‖F u t‖ * B^n := by
    have no (x : ℂ) (hx : 0 < x.im) : F x t ≠ 0 := by
      unfold F
      rw [sliceEval14]
      apply hp
      intro j
      by_cases e : j=i <;> simp [v,e,hx,ht]
    exact (upperBound35 _ (z i) u hu no).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ bb (hn' (v t))) (norm_nonneg _))
  have zero : ‖F (z i) 0‖ ≤ ‖F u 0‖ * B^n := by
    have cl := isClosed_le (cont (z i)).norm ((cont u).norm.mul (continuous_const (y:=B^n)))
    exact (closure_minimal (s:=Set.Ioi 0) (fun x h => H x h) cl)
      (show (0:ℝ) ∈ closure (Set.Ioi 0) by simp [closure_Ioi])
  intro h
  have vu : v 0 = fun j => (z j:ℂ) := by funext; simp [v]
  have ev : F (z i) 0 = (valR p z:ℂ) := by
    unfold F valR
    rw [vu,sliceEval14]
    have e : Function.update (fun j => (z j:ℂ)) i (z i:ℂ) = fun j => (z j:ℂ) := Function.update_eq_self _ _
    rw [e]
    exact evalReal35 p z
  rw [ev,show F u 0 = 0 by unfold F; rw [vu,h],norm_zero,zero_mul] at zero
  exact hn (Complex.ofReal_eq_zero.mp (norm_le_zero_iff.mp zero))
theorem sliceReal35 {m : ℕ} (i : Fin m) (p : Multi m) (z : RV m) (t : ℝ) :
    (linearSlice14 i (fun j => z j) p).eval (t:ℂ) = (valR p (Function.update z i t) : ℂ) := by
  rw [sliceEval14]
  have e : Function.update (fun j => (z j:ℂ)) i (t:ℂ) =
      (fun j => ((Function.update z i t) j:ℂ)) := by
    funext j; by_cases h : j=i <;> simp [h]
  rw [e];exact evalReal35 _ _

theorem sliceConj35 {m : ℕ} (i : Fin m) (p : Multi m) (z : RV m) (x : ℂ) :
    (linearSlice14 i (fun j => z j) p).eval (starRingEnd ℂ x) =
    starRingEnd ℂ ((linearSlice14 i (fun j => z j) p).eval x) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [linearSlice14]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    by_cases h : j = i <;> simp [linearSlice14,h] at hp ⊢ <;> exact Or.inl hp

theorem prove_claim_35 : claim_35 := by
  intro m p z i hp hz
  let q := linearSlice14 i (fun j => z j) p
  have pos : 0 < valR p z := by simpa using hz 0 (by simp)
  have atZ (P : Multi m) : (linearSlice14 i (fun j => z j) P).eval (z i:ℂ) = (valR P z:ℂ) := by
    rw [sliceReal35,Function.update_eq_self]
  have nz : q.eval (z i : ℂ) ≠ 0 := by unfold q;rw [atZ]; exact_mod_cast pos.ne'
  have nq : q ≠ 0 := by intro e; simp [e] at nz
  let L := q.roots.toList
  let l := fun j : Fin L.length => (L.get j).re
  have eqL : (↑L : Multiset ℂ) = q.roots := Multiset.coe_toList _
  have root (j : Fin L.length) : q.eval (L.get j) = 0 := by
    apply (Polynomial.mem_roots nq).mp
    rw [← eqL]; exact List.get_mem L j
  have real (j : Fin L.length) : (l j:ℂ) = L.get j := by
    have w : (L.get j).im = 0 := by
      apply le_antisymm
      · exact le_of_not_gt fun h => sliceUpper35 i p z hp pos.ne' _ h (root j)
      · by_contra! h
        apply sliceUpper35 i p z hp pos.ne' (starRingEnd ℂ (L.get j)) (by simpa using h)
        rw [sliceConj35, show (linearSlice14 i (fun j => z j) p).eval (L.get j) = 0 from root j,map_zero]
    exact Complex.ext rfl w.symm
  have nzi (j : Fin L.length) : z i ≠ l j := by
    intro e
    apply nz
    rw [e,real,root]
  have prod (t : ℝ) : valR p (Function.update z i t) = q.leadingCoeff.re * ∏ j, (t-l j) := by
    have e := (IsAlgClosed.splits q).eval_eq_prod_roots (t:ℂ)
    have eL : (q.roots.map ((t:ℂ)-·)).prod = ((∏ j, (t-l j) : ℝ):ℂ) := by
      rw [← eqL,Multiset.map_coe,Multiset.prod_coe,Complex.ofReal_prod]
      conv_lhs => rw [← List.ofFn_get L,List.map_ofFn,Fin.prod_ofFn]
      simp [real]
    rw [eL] at e
    have val : q.eval (t:ℂ) = (valR p (Function.update z i t):ℂ) := sliceReal35 i p z t
    rw [val] at e
    simpa only [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero] using congrArg Complex.re e
  have nc : q.leadingCoeff.re ≠ 0 := by
    intro e
    have h := prod (z i)
    rw [Function.update_eq_self,e,zero_mul] at h
    exact pos.ne' h
  have derivQ : deriv (fun t => valR p (Function.update z i t)) (z i) =
      valR (MvPolynomial.pderiv i p) z := by
    have hh := (q.hasDerivAt (z i:ℂ)).real_of_complex
    unfold q at hh
    simp_rw [sliceReal35, Complex.ofReal_re, sliceDeriv14, atZ, Complex.ofReal_re] at hh
    exact hh.deriv
  refine ⟨L.length,l,q.leadingCoeff.re,nc,prod,nzi,?_,?_⟩
  · simp [barrier,derivQ]
  · simp only [derivQ,Function.update_eq_self]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_div,← atZ,← atZ,← sliceDeriv14,
      (IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero nz,← eqL,Multiset.map_coe,Multiset.sum_coe,Complex.ofReal_sum]
    conv_lhs => rw [← List.ofFn_get L,List.map_ofFn,Fin.sum_ofFn]
    simp [real]


noncomputable def d31 {d : ℕ} (A : Mat d) (f : Mat d → ℂ) (M : Mat d) :=
  deriv (fun t : ℂ => f (M + t • A)) 0
inductive Reg31 {d : ℕ} : (Mat d → ℂ) → Prop
  | c (a : ℂ) : Reg31 (fun _ => a)
  | ent (i j : Fin d) : Reg31 (fun M => M i j)
  | add {f g} (hf : Reg31 f) (hg : Reg31 g) : Reg31 (fun M => f M + g M)
  | mul {f g} (hf : Reg31 f) (hg : Reg31 g) : Reg31 (fun M => f M * g M)

variable {d m : ℕ} {f g : Mat d → ℂ}
theorem sumReg31 {ι : Type} (s : Finset ι) (F : ι → Mat d → ℂ) (h : ∀ i ∈ s, Reg31 (F i)) :
    Reg31 (fun M => ∑ i ∈ s, F i M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact Reg31.c _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem prodReg31 {ι : Type} (s : Finset ι) (F : ι → Mat d → ℂ) (h : ∀ i ∈ s, Reg31 (F i)) :
    Reg31 (fun M => ∏ i ∈ s, F i M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact Reg31.c _
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))

theorem detReg31 : Reg31 (d:=d) Matrix.det := by
  change Reg31 (fun M : Mat d => M.det)
  simp only [Matrix.det_apply']
  apply sumReg31
  intro σ _
  apply (Reg31.c _).mul
  apply prodReg31
  intro i _
  exact Reg31.ent _ _

theorem diffReg31 (hf : Reg31 f) (A M : Mat d) :
    HasDerivAt (fun t : ℂ => f (M+t • A)) (d31 A f M) 0 := by
  apply DifferentiableAt.hasDerivAt
  induction hf with
  | c a => exact differentiableAt_const _
  | ent i j =>
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v

theorem d31_c (A : Mat d) (a : ℂ) : d31 A (fun _ => a) = (fun _ => 0) := by
  funext M; exact (hasDerivAt_const _ _).deriv

theorem d31_ent (A : Mat d) (i j : Fin d) : d31 A (fun M => M i j) = (fun _ => A i j) := by
  funext M
  simp [d31]

theorem d31_add (A : Mat d) (hf : Reg31 f) (hg : Reg31 g) :
    d31 A (fun M => f M + g M) = fun M => d31 A f M + d31 A g M := by
  funext M; exact ((diffReg31 hf A M).add (diffReg31 hg A M)).deriv

theorem d31_mul (A : Mat d) (hf : Reg31 f) (hg : Reg31 g) :
    d31 A (fun M => f M * g M) = fun M => d31 A f M * g M + f M * d31 A g M := by
  funext M
  simpa using! ((diffReg31 hf A M).mul (diffReg31 hg A M)).deriv

theorem regD31 (A : Mat d) (hf : Reg31 f) : Reg31 (d31 A f) := by
  induction hf with
  | c a => rw [d31_c]; exact Reg31.c _
  | ent i j => rw [d31_ent]; exact Reg31.c _
  | add hf hg u v => rw [d31_add A hf hg]; exact u.add v
  | mul hf hg u v => rw [d31_mul A hf hg]; exact (u.mul hg).add (hf.mul v)

theorem commuteD31 (A B : Mat d) (hf : Reg31 f) : d31 B (d31 A f) = d31 A (d31 B f) := by
  induction hf with
  | c a => simp only [d31_c]
  | ent i j => simp only [d31_ent,d31_c]
  | add hf hg u v =>
    rw [d31_add A hf hg,d31_add B hf hg,d31_add B (regD31 A hf) (regD31 A hg),
      d31_add A (regD31 B hf) (regD31 B hg),u,v]
  | mul hf hg u v =>
    rw [d31_mul A hf hg,d31_mul B hf hg,
        d31_add B ((regD31 A hf).mul hg) (hf.mul (regD31 A hg)),
        d31_add A ((regD31 B hf).mul hg) (hf.mul (regD31 B hg)),
        d31_mul B (regD31 A hf) hg,d31_mul B hf (regD31 A hg),
        d31_mul A (regD31 B hf) hg,d31_mul A hf (regD31 B hg),u,v]
    funext M; ring

theorem poly31 (hf : Reg31 f) : ∃ p : Polynomial ℂ, ∀ t : ℂ, f (t • (1:Mat d)) = p.eval t := by
  induction hf with
  | c a => exact ⟨Polynomial.C a,by simp⟩
  | ent i j => exact ⟨Polynomial.X * Polynomial.C ((1:Mat d) i j),by simp; intro t; exact mul_comm _ _⟩
  | add _ _ u v =>
    obtain ⟨p,hp⟩ := u; obtain ⟨q,hq⟩ := v
    exact ⟨p+q,by simp [hp,hq]⟩
  | mul _ _ u v =>
    obtain ⟨p,hp⟩ := u; obtain ⟨q,hq⟩ := v
    exact ⟨p*q,by simp [hp,hq]⟩


noncomputable def dirs31 {d : ℕ} (l : List (Mat d)) (f : Mat d → ℂ) := l.foldr d31 f


theorem regDirs31 (l : List (Mat d)) (hf : Reg31 f) : Reg31 (dirs31 l f) := by
  induction l with
  | nil => exact hf
  | cons a l ih => exact regD31 a ih

theorem scaleDirs31 (l : List (Mat d)) (x : ℂ) (M : Mat d) :
    x^l.length * dirs31 l det (x • M) = x^d * dirs31 l det M := by
  induction l generalizing M with
  | nil => simp [dirs31]
  | cons a l ih =>
    have h := regDirs31 l detReg31
    have lhs : HasDerivAt (fun t : ℂ => x^l.length * dirs31 l det (x • M + (x*t) • a))
        (x^l.length * (x * d31 a (dirs31 l det) (x • M))) 0 := by
      have h' := (diffReg31 h a (x • M)).scomp_of_eq (0:ℂ)
        ((hasDerivAt_id' (0:ℂ)).const_mul x) (by simp)
      simpa [Function.comp_def,smul_eq_mul] using! h'.const_mul (x^l.length)
    have rhs := (diffReg31 h a M).const_mul (x^d)
    have e : (fun t : ℂ => x^l.length * dirs31 l det (x • M + (x*t) • a)) =
        (fun t : ℂ => x^d * dirs31 l det (M+t • a)) := by
      funext t
      rw [← smul_smul,← smul_add,ih]
    rw [e] at lhs
    rw [List.length_cons,pow_succ,mul_assoc]
    exact lhs.unique rhs

theorem commRep31 (l : List (Mat d)) (n : ℕ) (hf : Reg31 f) :
    dirs31 (l ++ List.replicate n 1) f = dirs31 (List.replicate n 1) (dirs31 l f) := by
  have swap (g : Mat d → ℂ) (hg : Reg31 g) :
      dirs31 l (d31 1 g) = d31 1 (dirs31 l g) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change d31 a (dirs31 l (d31 1 g)) = d31 1 (d31 a (dirs31 l g))
      rw [ih,commuteD31 1 a (regDirs31 l hg)]
  induction n with
  | zero => simp [dirs31]
  | succ n ih =>
    have h0 : dirs31 (l ++ List.replicate n 1) f = dirs31 l (dirs31 (List.replicate n 1) f) := by
      simp [dirs31,List.foldr_append]
    rw [List.replicate_succ]
    change dirs31 (l ++ (1 :: List.replicate n 1)) f = d31 1 (dirs31 (List.replicate n 1) (dirs31 l f))
    rw [← ih,h0,← swap _ (regDirs31 _ hf)]
    simp [dirs31,List.foldr_append]

theorem repEval31 (p : Polynomial ℂ) (hp : ∀ z : ℂ, f (z • (1:Mat d)) = p.eval z)
    (n : ℕ) (z : ℂ) :
    dirs31 (List.replicate n (1:Mat d)) f (z • (1:Mat d)) = (Polynomial.derivative^[n] p).eval z := by
  induction n generalizing z with
  | zero => simpa [dirs31] using hp z
  | succ n ih =>
    have step : (fun t : ℂ => dirs31 (List.replicate n (1:Mat d)) f (z • (1:Mat d) + t • (1:Mat d))) =
        (fun t => (Polynomial.derivative^[n] p).eval (z+t)) := by
      funext t
      rw [← add_smul,ih]
    rw [Function.iterate_succ_apply',List.replicate_succ]
    change deriv (fun t : ℂ => dirs31 (List.replicate n (1:Mat d)) f (z • (1:Mat d) + t • (1:Mat d))) 0 = _
    rw [step]
    exact (shiftPolyD _ z).deriv

theorem mdCoeff31 (l : List (Mat d)) (p : Polynomial ℂ)
    (hp : ∀ t : ℂ, dirs31 l det (t • (1:Mat d)) = p.eval t) :
    md l = p.coeff (d-l.length) := by
  let n := d-l.length
  have eq := repEval31 p hp n 0
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative] at eq
  change dirs31 (l ++ List.replicate n 1) det 0 / (n.factorial:ℂ) = p.coeff n
  rw [commRep31 _ _ detReg31]
  have heq : dirs31 (List.replicate n (1:Mat d)) (dirs31 l det) 0 =
      (n.factorial:ℂ) * p.coeff n := by
    simpa [Nat.descFactorial_self,nsmul_eq_mul] using eq
  rw [heq,mul_comm,mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero n : (n.factorial:ℂ) ≠ 0)]

open Polynomial in
theorem evalDirs31 (l : List (Mat d)) (x : ℂ) :
    dirs31 l det (x • (1:Mat d)) = if l.length ≤ d then x^(d-l.length) * md l else 0 := by
  obtain ⟨p,hp⟩ := poly31 (regDirs31 l detReg31)
  let c := dirs31 l det 1
  have heq : (X:Polynomial ℂ)^l.length * p = X^d * C c := by
    apply Polynomial.funext
    intro t
    simp only [eval_mul,eval_pow,eval_X,eval_C,← hp]
    exact scaleDirs31 l t 1
  rw [hp,mdCoeff31 l p hp]
  by_cases h : l.length ≤ d
  · rw [ite_eq_left h]
    have hp' : p = X^(d-l.length) * C c := by
      apply mul_left_cancel₀ (pow_ne_zero l.length (X_ne_zero (R:=ℂ)))
      rw [heq,← mul_assoc,← pow_add,Nat.add_sub_of_le h]
    rw [hp']; simp; exact mul_comm _ _
  · rw [ite_eq_right h]
    have h' : X^(l.length-d) * p = C c := by
      apply mul_left_cancel₀ (pow_ne_zero d (X_ne_zero (R:=ℂ)))
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega),heq]
    have nz : l.length-d ≠ 0 := by omega
    have cz := congrArg (eval (0:ℂ)) h'
    simp [zero_pow nz] at cz
    rw [← cz,map_zero] at heq
    have hp0 := (mul_eq_zero.mp (by simpa only [mul_zero] using heq)).resolve_left
      (pow_ne_zero _ X_ne_zero)
    simp [hp0]

noncomputable def part31 (A : Fin m → Mat d) (S : Finset (Fin m)) :=
  dirs31 ((S.sort (· ≤ ·)).map A) Matrix.det

theorem expand31 (A : Fin m → Mat d) (s : Finset (Fin m)) (M : Mat d) :
    ((s.sort (· ≤ ·)).foldr (fun i F => act (A i) F) Matrix.det) M =
      ∑ S ∈ s.powerset, (-1:ℂ)^S.card * part31 A S M := by
  induction s using Finset.induction_on_min generalizing M with
  | empty => simp [part31,dirs31]
  | insert a s ha ih =>
    have na : a ∉ s := fun h => lt_irrefl _ (ha a h)
    rw [Finset.sort_insert _ (fun j hj => (ha j hj).le) na,List.foldr_cons,act,ih,
        Finset.sum_powerset_insert na]
    simp_rw [ih]
    have diff : HasDerivAt
        (fun t : ℂ => ∑ S ∈ s.powerset, (-1:ℂ)^S.card * part31 A S (M + t • A a))
        (∑ S ∈ s.powerset, (-1:ℂ)^S.card * d31 (A a) (part31 A S) M) 0 := by
      apply HasDerivAt.fun_sum
      intro S _
      exact (diffReg31 (regDirs31 _ detReg31) (A a) M).const_mul _
    rw [diff.deriv,sub_eq_add_neg,← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro S hS
    have sub := Finset.mem_powerset.mp hS
    have ne : a ∉ S := fun h => na (sub h)
    rw [Finset.card_insert_of_notMem ne,pow_succ]
    unfold part31
    rw [Finset.sort_insert _ (fun j hj => (ha j (sub hj)).le) ne,List.map_cons]
    simp only [dirs31,List.foldr_cons,mul_neg_one,neg_mul]

theorem prove_claim_31 : claim_31 := by
  intro d m A x
  unfold mixed
  rw [← Fin.sort_univ m,expand31]
  simp_rw [part31,evalDirs31,List.length_map,Finset.length_sort]
  simp_rw [Finset.powersetCard_eq_filter,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.range (d+1))]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : S.card ≤ d
  · rw [Finset.sum_eq_single_of_mem S.card (Finset.mem_range.mpr (by omega))]
    · simp [h]; ring
    · intro j _ hj
      simp [Ne.symm hj]
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro j hj
      have := Finset.mem_range.mp hj
      simp [show S.card ≠ j by omega]



noncomputable def ways32 (s : Finset (Fin d)) : Finset (Finset (Fin d × Fin d)) := by
  classical
  exact (Finset.univ : Finset (Fin d × Fin d)).powerset.filter
    (fun S => matching S ∧ S.image Prod.fst ⊆ s)
def slots32 (S : Finset (Fin d × Fin d)) := Finset.univ \ S.image Prod.snd

theorem waysMem32 (s : Finset (Fin d)) (S : Finset (Fin d × Fin d)) :
    S ∈ ways32 s ↔ matching S ∧ S.image Prod.fst ⊆ s := by
  classical
  simp [ways32]

theorem slotsMem32 (S : Finset (Fin d × Fin d)) (j : Fin d) :
    j ∈ slots32 S ↔ j ∉ S.image Prod.snd := by simp [slots32]

theorem fstOff32 {s : Finset (Fin d)} {a : Fin d} (ha : a ∉ s)
    {S : Finset (Fin d × Fin d)} (hs : S ∈ ways32 s) (j : Fin d) : (a,j) ∉ S := by
  intro hj
  exact ha ((waysMem32 _ _ |>.mp hs).2 (Finset.mem_image.mpr ⟨(a,j),hj,rfl⟩))

theorem grow32 {s : Finset (Fin d)} {a : Fin d} (ha : a ∉ s)
    {S : Finset (Fin d × Fin d)} (hs : S ∈ ways32 s) {j : Fin d} (hj : j ∈ slots32 S) :
    insert (a,j) S ∈ ways32 (insert a s) := by
  have ne := fstOff32 ha hs j
  obtain ⟨⟨hf,hg⟩,sub⟩ := (waysMem32 _ _).mp hs
  rw [waysMem32,matching,Finset.coe_insert,Set.injOn_insert ne,Set.injOn_insert ne,Finset.image_insert]
  exact ⟨⟨⟨hf,fun ⟨z,hz,h⟩ => ha (sub (Finset.mem_image.mpr ⟨z,hz,h⟩))⟩,
    hg,fun ⟨z,hz,h⟩ => (slotsMem32 S j).mp hj (Finset.mem_image.mpr ⟨z,hz,h⟩)⟩,
    Finset.insert_subset_insert a sub⟩

theorem shrink32 {s : Finset (Fin d)} {a j : Fin d} {S : Finset (Fin d × Fin d)}
    (hs : S ∈ ways32 (insert a s)) (hj : (a,j) ∈ S) :
    S.erase (a,j) ∈ ways32 s ∧ j ∈ slots32 (S.erase (a,j)) := by
  obtain ⟨⟨hf,hg⟩,sub⟩ := (waysMem32 _ _).mp hs
  have er : (↑(S.erase (a,j)) : Set (Fin d × Fin d)) ⊆ S := Finset.erase_subset _ _
  refine ⟨(waysMem32 _ _).mpr ⟨⟨hf.mono er,hg.mono er⟩,?_⟩,(slotsMem32 _ _).mpr ?_⟩
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    rcases Finset.mem_insert.mp (sub (Finset.mem_image.mpr ⟨z,er hz,rfl⟩)) with he|he
    · exact ((Finset.mem_erase.mp hz).1 (hf (er hz) hj he)).elim
    · exact he
  · intro bad
    obtain ⟨z,hz,e⟩ := Finset.mem_image.mp bad
    exact (Finset.mem_erase.mp hz).1 (hg (er hz) hj e)

theorem sumWays32 {s : Finset (Fin d)} {a : Fin d} (ha : a ∉ s)
    (f : Finset (Fin d × Fin d) → ℂ) :
    (∑ S ∈ ways32 (insert a s), f S) = (∑ S ∈ ways32 s, f S) +
      ∑ S ∈ ways32 s, ∑ j ∈ slots32 S, f (insert (a,j) S) := by
  classical
  have sub : ways32 s ⊆ ways32 (insert a s) := by
    intro S h
    obtain ⟨hm,hs⟩ := (waysMem32 _ _).mp h
    exact (waysMem32 _ _).mpr ⟨hm,hs.trans (Finset.subset_insert _ _)⟩
  rw [← Finset.sum_sdiff sub, add_comm]
  congr 1
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun z _ => insert (a,z.2) z.1)
  · intro z hz
    obtain ⟨hs,hj⟩ := Finset.mem_sigma.mp hz
    exact Finset.mem_sdiff.mpr ⟨grow32 ha hs hj,fun h => fstOff32 ha h _ (Finset.mem_insert_self _ _)⟩
  · rintro ⟨S,j⟩ h ⟨T,k⟩ h' e
    obtain ⟨hs,hj⟩ := Finset.mem_sigma.mp h
    obtain ⟨ht,hk⟩ := Finset.mem_sigma.mp h'
    change insert (a,j) S = insert (a,k) T at e
    have mem : (a,j) ∈ insert (a,k) T := e ▸ Finset.mem_insert_self _ _
    have jk := (Finset.mem_insert.mp mem).resolve_right (fstOff32 ha ht j)
    obtain rfl : j = k := (Prod.mk.inj jk).2
    have T' := congrArg (fun x : Finset (Fin d × Fin d) => x.erase (a,j)) e
    simp only [Finset.erase_insert (fstOff32 ha hs j),Finset.erase_insert (fstOff32 ha ht j)] at T'
    subst T; rfl
  · intro S hS
    obtain ⟨h,w⟩ := Finset.mem_sdiff.mp hS
    have hit : a ∈ S.image Prod.fst := by
      by_contra no
      obtain ⟨hm,sub'⟩ := (waysMem32 _ _).mp h
      apply w
      exact (waysMem32 _ _).mpr ⟨hm,fun i hi => (Finset.mem_insert.mp (sub' hi)).resolve_left
        (fun e => no (e ▸ hi))⟩
    obtain ⟨⟨b,j⟩,hj,eq⟩ := Finset.mem_image.mp hit
    change b=a at eq
    subst b
    exact ⟨⟨S.erase (a,j),j⟩,Finset.mem_sigma.mpr (shrink32 h hj),Finset.insert_erase hj⟩
  · intros; rfl

noncomputable def scalar32 (A : Fin d → Mat d) (S : Finset (Fin d × Fin d)) :=
  (-1:ℂ)^S.card * ∏ ij ∈ S, A ij.1 ij.2 ij.2
noncomputable def val32 (A : Fin d → Mat d) (M : Mat d) (S : Finset (Fin d × Fin d)) :=
  scalar32 A S * ∏ j ∈ slots32 S, M j j

theorem derivVal32 (A : Fin d → Mat d) (M : Mat d) {s : Finset (Fin d)}
    {a : Fin d} (ha : a ∉ s) {S : Finset (Fin d × Fin d)} (hs : S ∈ ways32 s) :
    HasDerivAt (fun t : ℂ => val32 A (M + t • A a) S)
      (-(∑ j ∈ slots32 S, val32 A M (insert (a,j) S))) 0 := by
  have step (j : Fin d) : HasDerivAt (fun t : ℂ => (M+t • A a) j j) (A a j j) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℂ)).mul_const (A a j j)).const_add (M j j)
  have hp := (HasDerivAt.fun_finsetProd (u:=slots32 S) (fun j _ => step j)).const_mul (scalar32 A S)
  convert hp using 1
  · rfl
  rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have e := fstOff32 ha hs j
  simp only [val32,scalar32,Finset.card_insert_of_notMem e,Finset.prod_insert e,pow_succ,
    slots32,Finset.image_insert,Finset.sdiff_insert,zero_smul,add_zero,smul_eq_mul]
  ring

theorem noEdge32 : ways32 (∅ : Finset (Fin d)) = {∅} := by
  ext S
  rw [waysMem32,Finset.mem_singleton]
  constructor
  · intro h
    exact Finset.eq_empty_of_forall_notMem fun z hz =>
      (Finset.notMem_empty _ (h.2 (Finset.mem_image_of_mem _ hz)))
  · rintro rfl
    simp [matching]

theorem induct32 (A : Fin d → Mat d) (ha : ∀ i, diagOnly (A i))
    (s : Finset (Fin d)) (M : Mat d) (hm : diagOnly M) :
    ((s.sort (· ≤ ·)).foldr (fun i F => act (A i) F) Matrix.det) M =
    ∑ S ∈ ways32 s, val32 A M S := by
  induction s using Finset.induction_on_min generalizing M with
  | empty =>
    rw [Finset.sort_empty,List.foldr_nil,noEdge32,Finset.sum_singleton]
    have ht : M.IsUpperTriangular := fun i j h => hm i j (ne_of_gt h)
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [val32,slots32,scalar32]
  | insert a s small ih =>
    have na : a ∉ s := fun h => lt_irrefl _ (small a h)
    have line (t : ℂ) : diagOnly (M+t • A a) := by
      intro i j ne
      simp [hm _ _ ne,ha a _ _ ne]
    rw [Finset.sort_insert _ (fun j hj => (small j hj).le) na,List.foldr_cons,act,ih M hm,
      sumWays32 na]
    simp_rw [fun t => ih _ (line t)]
    have dh : HasDerivAt (fun t : ℂ => ∑ S ∈ ways32 s, val32 A (M+t • A a) S)
        (∑ S ∈ ways32 s, -(∑ j ∈ slots32 S, val32 A M (insert (a,j) S))) 0 :=
      HasDerivAt.fun_sum (fun S h => derivVal32 A M na h)
    rw [dh.deriv,Finset.sum_neg_distrib,sub_neg_eq_add]

theorem prove_claim_32 : claim_32 := by
  classical
  intro d A ha x
  have only : diagOnly (x • (1:Mat d)) := by intro i j h; simp [h]
  unfold mixed
  rw [← Fin.sort_univ d,induct32 A ha _ _ only]
  have full : ways32 (Finset.univ : Finset (Fin d)) =
      (Finset.univ : Finset (Fin d × Fin d)).powerset.filter matching := by
    ext S; simp [waysMem32]
  unfold matchPoly
  rw [full]
  apply Finset.sum_congr rfl
  intro S hs
  have h := (Finset.mem_filter.mp hs).2
  have card : (slots32 S).card = d - S.card := by
    unfold slots32
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_image_of_injOn h.2]
  simp [val32,scalar32,card]
  ring




def upper18 (b : ℝ) (M : Mat d) := ∀ v : Fin d → ℂ, v ≠ 0 → 0 < b * (star v ⬝ᵥ M *ᵥ v).im

theorem upperI18 {z : ℂ} {b : ℝ} (hz : 0 < b*z.im) : upper18 b (z • (1:Mat d)) := by
  intro v hv
  have h0 : (1:Mat d).PosDef := Matrix.PosDef.one
  obtain ⟨h,e⟩ := Complex.pos_iff.mp (h0.dotProduct_mulVec_pos hv)
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,Complex.mul_im,← e,mul_zero,zero_add,← mul_assoc]
  exact mul_pos hz h

theorem upperAdd18 {z : ℂ} {b : ℝ} {M A : Mat d} (hm : upper18 b M) (ha : A.PosSemidef)
    (hz : 0 ≤ b*z.im) : upper18 b (M+z • A) := by
  intro v hv
  obtain ⟨h,e⟩ := Complex.nonneg_iff.mp (ha.dotProduct_mulVec_nonneg v)
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,Complex.add_im,
    Complex.mul_im,← e,mul_zero,zero_add,mul_add,← mul_assoc]
  exact add_pos_of_pos_of_nonneg (hm v hv) (mul_nonneg hz h)

theorem neverZero18 {b : ℝ} {M : Mat d} (hm : upper18 b M) : M.det ≠ 0 := by
  intro e
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  have := hm v hv
  simp [h] at this

theorem negSum18 (b : ℝ) (s : Multiset ℂ) (h : ∀ r ∈ s, b*r.im < 0) :
    (s.map fun r => 1/((0:ℂ)-r)).sum = 0 ∨ b * ((s.map fun r => 1/((0:ℂ)-r)).sum).im < 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r s ih =>
    have neg : b*r.im < 0 := h r (by simp)
    have rn : r ≠ 0 := by intro e; simp [e] at neg
    have im : b * (1/((0:ℂ)-r)).im < 0 := by
      rw [zero_sub,one_div,inv_neg,Complex.neg_im,Complex.inv_im,← neg_div,neg_neg,← mul_div_assoc]
      exact div_neg_of_neg_of_pos neg (Complex.normSq_pos.mpr rn)
    simp only [Multiset.map_cons,Multiset.sum_cons,Complex.add_im,mul_add]
    right
    rcases ih (fun r hr => h r (by simp [hr])) with e|e
    · rw [e,Complex.zero_im,mul_zero,add_zero]; exact im
    · exact add_neg im e

theorem regLine18 {f : Mat d → ℂ} (hf : Reg31 f) (M A : Mat d) :
    ∃ p : Polynomial ℂ, ∀ t : ℂ, f (M+t • A) = p.eval t := by
  induction hf with
  | c a => exact ⟨Polynomial.C a,by simp⟩
  | ent i j =>
    exact ⟨Polynomial.C (M i j) + Polynomial.C (A i j) * Polynomial.X,
      by intro t; simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
        Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];rw [mul_comm (A i j)]⟩
  | add _ _ u v =>
    obtain ⟨p,hp⟩ := u; obtain ⟨q,hq⟩ := v
    exact ⟨p+q,by simp [hp,hq]⟩
  | mul _ _ u v =>
    obtain ⟨p,hp⟩ := u; obtain ⟨q,hq⟩ := v
    exact ⟨p*q,by simp [hp,hq]⟩

theorem actNZ18 {f : Mat d → ℂ} (hf : Reg31 f) {b : ℝ} {A M : Mat d}
    (stable : ∀ B, upper18 b B → f B ≠ 0) (ha : A.PosSemidef) (hm : upper18 b M) :
    act A f M ≠ 0 := by
  obtain ⟨q,hq⟩ := regLine18 hf M A
  have init : f M = q.eval 0 := by simpa using hq 0
  have nz : q.eval 0 ≠ 0 := init ▸ stable M hm
  have qnz : q ≠ 0 := by intro e; simp [e] at nz
  have roots : ∀ r ∈ q.roots, b*r.im < 0 := by
    intro r hr
    by_contra! ge
    exact stable _ (upperAdd18 hm ha ge) ((hq r).trans ((Polynomial.mem_roots qnz).mp hr))
  have eq := (IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero nz
  intro bad
  unfold act at bad
  simp_rw [hq] at bad
  have shift : HasDerivAt (fun t : ℂ => q.eval t) (q.derivative.eval 0) 0 := by
    simpa using shiftPolyD q 0
  rw [shift.deriv,init] at bad
  rw [← sub_eq_zero.mp bad,div_self nz] at eq
  rcases negSum18 b q.roots roots with h|h <;> rw [← eq] at h <;> simp at h

theorem mixedNZ18 {m : ℕ} (A : Fin m → Mat d) (ha : ∀ i, (A i).PosSemidef) (b : ℝ)
    (l : List (Fin m)) :
    let F := l.foldr (fun i F => act (A i) F) Matrix.det
    Reg31 F ∧ ∀ M, upper18 b M → F M ≠ 0 := by
  induction l with
  | nil => exact ⟨detReg31,fun _ => neverZero18⟩
  | cons a l ih =>
    refine ⟨?_,fun M hm => actNZ18 ih.1 ih.2 (ha a) hm⟩
    have h := ih.1.add ((Reg31.c (-1)).mul (regD31 (A a) ih.1))
    simpa only [List.foldr_cons,neg_one_mul,← sub_eq_add_neg] using! h

open Polynomial in
theorem mixedPoly18 {d m : ℕ} (A : Fin m → Mat d) :
    ∃ p : Polynomial ℂ, p.Monic ∧ p.natDegree = d ∧ ∀ x, mixed A x = p.eval x := by
  let b := fun k : ℕ => (-1:ℂ)^k *
       ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, md ((S.sort (· ≤ ·)).map A)
  let p : Polynomial ℂ := ∑ k ∈ Finset.range (d+1), (monomial (d-k)) (b k)
  have em : md ([] : List (Mat d)) = 1 := by
    have e := evalDirs31 ([] : List (Mat d)) 1
    simpa [dirs31] using e.symm
  have b0 : b 0 = 1 := by simp [b,em]
  have dn : p.natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_monomial_le _).trans (Nat.sub_le d k)
  have hc : p.coeff d = 1 := by
    unfold p
    rw [finsetSum_coeff,Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp [b0]
    · intro k hk ne
      have hk' := Finset.mem_range.mp hk
      have neq : d-k ≠ d := by omega
      simp [coeff_monomial,neq]
  refine ⟨p,monic_of_natDegree_le_of_coeff_eq_one d dn hc,natDegree_eq_of_le_of_coeff_ne_zero dn
    (by rw [hc];exact one_ne_zero),?_⟩
  intro x
  rw [prove_claim_31 d m A x]
  unfold p
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [eval_monomial,mul_comm (b k)]
  unfold b
  rw [mul_assoc]

theorem sortedRoots18 (n : ℕ) (p : Polynomial ℂ) (hp : p.Monic) (hd : p.natDegree = n)
    (hr : ∀ z : ℂ, p.eval z = 0 → z.im = 0) :
    ∃ a : Fin n → ℝ, factored (fun z => p.eval z) a := by
  let l := (p.roots.map Complex.re).sort (· ≤ ·)
  have le : (↑l : Multiset ℝ) = p.roots.map Complex.re := Multiset.sort_eq _ _
  have hs : l.SortedLE := List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)
  have len : l.length = n := by
    unfold l
    rw [Multiset.length_sort,Multiset.card_map,← (IsAlgClosed.splits p).natDegree_eq_card_roots,hd]
  have roots : Multiset.map Complex.ofReal (↑l : Multiset ℝ) = p.roots := by
    rw [le,Multiset.map_map]
    refine (Multiset.map_congr rfl ?_).trans (Multiset.map_id _)
    intro z hz
    exact Complex.ext rfl (hr _ ((Polynomial.mem_roots hp.ne_zero).mp hz)).symm
  rw [← len]
  refine ⟨l.get,hs.monotone_get,1,by norm_num,?_⟩
  intro z
  dsimp only
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots,hp.leadingCoeff,Complex.ofReal_one,
    ← roots,Multiset.map_map,Multiset.map_coe,Multiset.prod_coe]
  conv_lhs => rw [← List.ofFn_get l,List.map_ofFn,Fin.prod_ofFn]
  rfl

theorem prove_claim_18 : claim_18 := by
  intro d m A ha
  obtain ⟨p,hp,hd,he⟩ := mixedPoly18 A
  have hr (z : ℂ) (h : p.eval z = 0) : z.im = 0 := by
    by_contra nz
    have H := (mixedNZ18 A ha z.im (List.finRange m)).2 _ (upperI18 (mul_self_pos.mpr nz))
    exact H ((he z).trans h)
  rw [show mixed A = (fun z => p.eval z) from funext he]
  exact sortedRoots18 d p hp hd hr



open Finset
theorem linearId15 {d : ℕ} (C : Mat d) : linDet17 1 C = C.trace := by
  unfold linDet17
  rw [sum_eq_single (1 : Equiv.Perm (Fin d))]
  · have pr (i : Fin d) : (∏ j ∈ univ.erase i,
        (1 : Mat d) ((1 : Equiv.Perm (Fin d)) j) j) = 1 := by
      apply prod_eq_one
      intro j _
      change (1 : Mat d) j j = 1
      simp
    simp only [pr]
    simp [Matrix.trace]
  · intro σ _ hn
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro i _
    have ex : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra! h
      apply hn
      apply Equiv.ext
      intro j
      change σ j = j
      by_cases ji : j = i
      · subst j
        by_contra ne
        exact ne (σ.injective (h (σ i) ne))
      · exact h j ji
    obtain ⟨j,ji,moved⟩ := ex
    have z : (1 : Mat d) (σ j) j = 0 := by simp [moved]
    have eq : (∏ a ∈ univ.erase i, (1 : Mat d) (σ a) a) = 0 := by
      apply prod_eq_zero (mem_erase.mpr ⟨ji,mem_univ _⟩)
      exact z
    rw [eq, zero_mul]
  · simp

theorem jacobiAtZero15 {d : ℕ} (A B : Mat d) (h : IsUnit A.det) :
    HasDerivAt (fun s : ℂ => (A + s • B).det) (A.det * trace (A⁻¹ * B)) 0 := by
  have eq : (fun s : ℂ => (A + s • B).det) =
      (fun s : ℂ => A.det * (1 + s • (A⁻¹ * B)).det) := by
    funext s
    rw [← Matrix.det_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,
      ← Matrix.mul_assoc,Matrix.mul_nonsing_inv A h,Matrix.one_mul]
  rw [eq,← linearId15]
  exact (detDeriv17 1 (A⁻¹ * B)).const_mul A.det

theorem prove_claim_15 : claim_15 := by
  intro d A B h
  exact jacobiAtZero15 A B h

theorem signedCoefficient29 {d : ℕ} (A : Fin d → Mat d) :
    mixed A 0 = (-1 : ℂ)^d * md (List.ofFn A) := by
  rw [prove_claim_31 d d A 0,Finset.sum_eq_single d]
  · have h : (Finset.univ : Finset (Fin d)).powersetCard d = {Finset.univ} := by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin d))
    rw [h,Finset.sum_singleton,Fin.sort_univ,List.ofFn_eq_map]
    simp
  · intro k hk he
    have h : k < d+1 := Finset.mem_range.mp hk
    have h1 : d-k ≠ 0 := by omega
    rw [zero_pow h1,zero_mul,zero_mul]
  · simp

theorem printedCoefficientEvenDimension {d : ℕ} (A : Fin d → Mat d)
    (h : Even d) : mixed A 0 = md (List.ofFn A) := by
  rw [signedCoefficient29 A, h.neg_one_pow, one_mul]

end Audit.A2678
