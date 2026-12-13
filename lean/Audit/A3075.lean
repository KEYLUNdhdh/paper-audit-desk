import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

set_option autoImplicit false

namespace Audit.A3075

-- Core definitions for Generalized Twisted Gabidulin codes (arXiv:1507.07855v3)

/-- Integer power of the q-Frobenius map x -> x^{q^m} reduced modulo n. -/
def frobPow (q n : ℕ) [NeZero n] {L : Type*} [Monoid L] (m : ℤ) (x : L) : L :=
  x ^ (q ^ (m : ZMod n).val)

/-- Field norm expression N_{q^{sn}/q^s}(η) = ∏_{j=0}^{n-1} η^{q^{sj}}. -/
def normPow (q s n : ℕ) {L : Type*} [CommMonoid L] (η : L) : L :=
  ∏ j ∈ Finset.range n, η ^ (q ^ (s * j))

/-- Evaluation of a q-polynomial f = ∑_{i ∈ ZMod n} f(i) x^{q^i} as a K-linear map on L. -/
def evalLinPoly (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (f : ZMod n → L) : L →ₗ[K] L where
  toFun x := ∑ i : ZMod n, f i * x ^ ((Fintype.card K) ^ i.val)
  map_add' x y := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hadd : (x + y) ^ ((Fintype.card K) ^ i.val) =
        x ^ ((Fintype.card K) ^ i.val) + y ^ ((Fintype.card K) ^ i.val) := by
      have h := map_add ((FiniteField.frobeniusAlgEquivOfAlgebraic K L) ^ i.val) x y
      simpa only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] using h
    rw [hadd, mul_add]
  map_smul' c x := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hsmul : (c • x) ^ ((Fintype.card K) ^ i.val) =
        c • (x ^ ((Fintype.card K) ^ i.val)) := by
      have h := map_smul ((FiniteField.frobeniusAlgEquivOfAlgebraic K L) ^ i.val) c x
      simpa only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] using h
    rw [hsmul, mul_smul_comm]

/-- Composition of q-polynomials modulo x^{q^n} - x. -/
def compLinPoly (q n : ℕ) [NeZero n] {L : Type*} [CommSemiring L] (f g : ZMod n → L) : ZMod n → L :=
  fun l => ∑ j : ZMod n, f j * (g (l - j)) ^ (q ^ j.val)

/-- Identity q-polynomial x. -/
def idLinPoly (n : ℕ) [DecidableEq (ZMod n)] {L : Type*} [Zero L] [One L] : ZMod n → L :=
  fun i => if i = 0 then 1 else 0

/-- A q-polynomial is a permutation polynomial if its evaluation on L is bijective. -/
def IsPermLinPoly (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (f : ZMod n → L) : Prop :=
  Function.Bijective (evalLinPoly K L f)

/-- Coefficient-wise action of a field automorphism ρ on a q-polynomial. -/
def mapLinPoly {n : ℕ} {L : Type*} [Semiring L] (ρ : L ≃+* L) (f : ZMod n → L) : ZMod n → L :=
  fun i => ρ (f i)

/-- Rank of a q-polynomial viewed as an n x n matrix over K. -/
noncomputable def linPolyRank (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (f : ZMod n → L) : ℕ :=
  Module.finrank K (LinearMap.range (evalLinPoly K L f))

/-- Minimum rank distance d of a rank-metric code of q-polynomials. -/
def HasMinDist (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (C : Set (ZMod n → L)) (d : ℕ) : Prop :=
  (∃ f ∈ C, ∃ g ∈ C, f ≠ g) ∧
  (∀ f ∈ C, ∀ g ∈ C, f ≠ g → d ≤ linPolyRank K L (f - g)) ∧
  (∃ f ∈ C, ∃ g ∈ C, f ≠ g ∧ linPolyRank K L (f - g) = d)

/-- C is a K-linear code (subspace over K). -/
def IsKLinearCode (K L : Type*) [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : Set (ZMod n → L)) : Prop :=
  ∃ V : Submodule K (ZMod n → L), (V : Set (ZMod n → L)) = C

/-- C is an MRD code of n x n matrices (represented as q-polynomials over L). -/
def IsMRDCode (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (C : Set (ZMod n → L)) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ n ∧ HasMinDist K L C d ∧
    Nat.card C = (Fintype.card K) ^ (n * (n - d + 1))

/-- Delsarte symmetric bilinear form b(f, g) = Tr_{q^n/q}(∑ a_i b_i). -/
noncomputable def delsarteBilin (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (f g : ZMod n → L) : K :=
  Algebra.trace K L (∑ i : ZMod n, f i * g i)

/-- Delsarte dual code C^perp. -/
def delsarteDual (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (C : Set (ZMod n → L)) : Set (ZMod n → L) :=
  { f | ∀ g ∈ C, delsarteBilin K L f g = 0 }

/-- Adjoint linearized polynomial \hat{f}(x) = ∑ a_i^{q^{n-i}} x^{q^{n-i}}. -/
def adjointLinPoly (q n : ℕ) [NeZero n] {L : Type*} [CommSemiring L] (f : ZMod n → L) : ZMod n → L :=
  fun i => (f (-i)) ^ (q ^ i.val)

/-- Parameterized polynomial in H_{k,s}(η, h). -/
def gtgPoly (q n k s : ℕ) [NeZero n] (h : ℤ) {L : Type*} [Monoid L] [AddCommMonoid L]
    (η : L) (a : Fin k → L) : ZMod n → L :=
  fun j =>
    (∑ i : Fin k, if j = ((s * i.1 : ℕ) : ZMod n) then a i else 0) +
    (if j = ((s * k : ℕ) : ZMod n) then
      if hk : 0 < k then η * frobPow q n h (a ⟨0, hk⟩) else 0
     else 0)

/-- Generalized twisted Gabidulin code H_{k,s}(η, h). -/
def gtgCode (q n k s : ℕ) [NeZero n] (h : ℤ) {L : Type*} [Monoid L] [AddCommMonoid L]
    (η : L) : Set (ZMod n → L) :=
  Set.range (gtgPoly q n k s h η)

/-- Semilinear equivalence map τ(f) = L₁ ∘ f^ρ ∘ L₂. -/
def applyEquiv (q n : ℕ) [NeZero n] {L : Type*} [CommSemiring L]
    (L₁ L₂ : ZMod n → L) (ρ : L ≃+* L) (f : ZMod n → L) : ZMod n → L :=
  compLinPoly q n L₁ (compLinPoly q n (mapLinPoly ρ f) L₂)

/-- Equivalence of rank-metric codes of q-polynomials (Definition 4.1). -/
def CodeEquiv (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (C₁ C₂ : Set (ZMod n → L)) : Prop :=
  ∃ (L₁ L₂ : ZMod n → L) (ρ : L ≃+* L),
    IsPermLinPoly K L L₁ ∧ IsPermLinPoly K L L₂ ∧
    C₂ = applyEquiv (Fintype.card K) n L₁ L₂ ρ '' C₁

/-- Universal support S(C) of a set of q-polynomials. -/
def univSupp {n : ℕ} {L : Type*} [Zero L] (C : Set (ZMod n → L)) : Set (ZMod n) :=
  { i | ∃ f ∈ C, f i ≠ 0 }

/-- B is an independent support of C. -/
def IsIndepSupp {n : ℕ} {L : Type*} [Zero L]
    (C : Set (ZMod n → L)) (B : Set (ZMod n)) : Prop :=
  ∃ (h : ZMod n → L → L), (∀ i ∈ B, Function.Bijective (h i)) ∧
    ∀ a : L, ∃ f ∈ C, (∀ i ∈ B, f i = h i a) ∧ (∀ i ∉ B, f i = 0)

/-- Unique sumset A^B in ZMod n. -/
def uniqueSumSet {n : ℕ} (A B : Set (ZMod n)) : Set (ZMod n) :=
  { k | ∃! p : ZMod n × ZMod n, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = k }

/-- Embedding of a q-polynomial over F_{q^n} as a q^s-polynomial over F_{q^{sn}}. -/
def embedQPolyToQsPoly {Fqn Fqsn : Type*} [CommSemiring Fqn] [Semiring Fqsn] [Algebra Fqn Fqsn]
    (s n : ℕ) (g : ZMod n → Fqn) : ZMod n → Fqsn :=
  fun i => algebraMap Fqn Fqsn (g (((s : ZMod n) * i)))

-- Core finite-field and linearized-polynomial helper lemmas

lemma card_L_eq_pow (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L] :
    Fintype.card L = (Fintype.card K) ^ (Module.finrank K L) := by
  simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := K) (V := L)

lemma frob_pow_n_eq_one (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L] :
    (FiniteField.frobeniusAlgEquivOfAlgebraic K L) ^ (Module.finrank K L) = 1 := by
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L]
  exact pow_orderOf_eq_one _

lemma pow_q_pow_n (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    (x : L) : x ^ ((Fintype.card K) ^ (Module.finrank K L)) = x := by
  have h := congrArg (fun e : L ≃ₐ[K] L => e x) (frob_pow_n_eq_one K L)
  simpa only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    AlgEquiv.one_apply] using h

lemma pow_q_pow_add_mul_n (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    (r t : ℕ) (x : L) :
    x ^ ((Fintype.card K) ^ (r + Module.finrank K L * t)) = x ^ ((Fintype.card K) ^ r) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← add_assoc, pow_add, pow_mul, pow_q_pow_n K L, ih]

lemma pow_q_pow_eq_frobPow (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (m : ℕ) (x : L) :
    x ^ ((Fintype.card K) ^ m) = frobPow (Fintype.card K) n (m : ℤ) x := by
  unfold frobPow
  have hval : ((m : ℤ) : ZMod n).val = m % n := by
    rw [Int.cast_natCast, ZMod.val_natCast]
  rw [hval]
  have hdiv : m = m % n + n * (m / n) := by
    have := (Nat.div_add_mod m n).symm
    omega
  calc x ^ ((Fintype.card K) ^ m)
      = x ^ ((Fintype.card K) ^ (m % n + n * (m / n))) := by rw [← hdiv]
    _ = x ^ ((Fintype.card K) ^ (m % n + Module.finrank K L * (m / n))) := by rw [hn]
    _ = x ^ ((Fintype.card K) ^ (m % n)) := pow_q_pow_add_mul_n K L (m % n) (m / n) x

lemma pow_q_pow_zmod_val (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (i : ZMod n) (x : L) :
    x ^ ((Fintype.card K) ^ i.val) = frobPow (Fintype.card K) n (i.val : ℤ) x := by
  exact pow_q_pow_eq_frobPow K L hn i.val x

lemma frobPow_eq_algEquiv (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (m : ℤ) (x : L) :
    frobPow (Fintype.card K) n m x =
      ((FiniteField.frobeniusAlgEquivOfAlgebraic K L) ^ (m : ZMod n).val) x := by
  unfold frobPow
  simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

lemma frobPow_add (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (m₁ m₂ : ℤ) (x : L) :
    frobPow (Fintype.card K) n (m₁ + m₂) x =
      frobPow (Fintype.card K) n m₁ (frobPow (Fintype.card K) n m₂ x) := by
  unfold frobPow
  rw [← pow_mul, ← pow_add]
  have h1 := pow_q_pow_eq_frobPow K L hn ((m₂ : ZMod n).val + (m₁ : ZMod n).val) x
  rw [h1]
  unfold frobPow
  congr 2
  have hcast : (((m₂ : ZMod n).val + (m₁ : ZMod n).val : ℕ) : ZMod n) = ((m₁ + m₂ : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_comm]
  rw [Int.cast_natCast, hcast]

lemma frobPow_zero (q n : ℕ) [NeZero n] {L : Type*} [Monoid L] (x : L) :
    frobPow q n 0 x = x := by
  unfold frobPow
  simp

lemma frobPow_map_add (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (m : ℤ) (x y : L) :
    frobPow (Fintype.card K) n m (x + y) =
      frobPow (Fintype.card K) n m x + frobPow (Fintype.card K) n m y := by
  rw [frobPow_eq_algEquiv K L hn, frobPow_eq_algEquiv K L hn, frobPow_eq_algEquiv K L hn, map_add]

lemma frobPow_map_mul (q n : ℕ) [NeZero n] {L : Type*} [CommMonoid L] (m : ℤ) (x y : L) :
    frobPow q n m (x * y) = frobPow q n m x * frobPow q n m y := by
  unfold frobPow
  exact mul_pow x y _

lemma frobPow_map_zero (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (m : ℤ) :
    frobPow (Fintype.card K) n m (0 : L) = 0 := by
  rw [frobPow_eq_algEquiv K L hn, map_zero]

lemma frobPow_map_one (q n : ℕ) [NeZero n] {L : Type*} [Monoid L] (m : ℤ) :
    frobPow q n m (1 : L) = 1 := by
  unfold frobPow
  exact one_pow _

lemma frobPow_map_neg (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (m : ℤ) (x : L) :
    frobPow (Fintype.card K) n m (-x) = -frobPow (Fintype.card K) n m x := by
  rw [frobPow_eq_algEquiv K L hn, frobPow_eq_algEquiv K L hn, map_neg]

lemma frobPow_map_inv (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (m : ℤ) (x : L) :
    frobPow (Fintype.card K) n m x⁻¹ = (frobPow (Fintype.card K) n m x)⁻¹ := by
  rw [frobPow_eq_algEquiv K L hn, frobPow_eq_algEquiv K L hn, map_inv₀]

lemma frobPow_map_smul (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (m : ℤ) (c : K) (x : L) :
    frobPow (Fintype.card K) n m (c • x) = c • frobPow (Fintype.card K) n m x := by
  rw [frobPow_eq_algEquiv K L hn, frobPow_eq_algEquiv K L hn, map_smul]

lemma frobPow_bijective (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (m : ℤ) :
    Function.Bijective (frobPow (Fintype.card K) n m : L → L) := by
  have heq : (frobPow (Fintype.card K) n m : L → L) =
      ⇑((FiniteField.frobeniusAlgEquivOfAlgebraic K L) ^ (m : ZMod n).val) := by
    funext x; exact frobPow_eq_algEquiv K L hn m x
  rw [heq]
  exact AlgEquiv.bijective _

lemma frobPow_zmod_eq (q n : ℕ) [NeZero n] {L : Type*} [Monoid L] {m₁ m₂ : ℤ}
    (h : (m₁ : ZMod n) = (m₂ : ZMod n)) (x : L) :
    frobPow q n m₁ x = frobPow q n m₂ x := by
  unfold frobPow
  rw [h]

lemma frobPow_comm_ringEquiv (q n : ℕ) [NeZero n] {L : Type*} [Field L] (ρ : L ≃+* L)
    (m : ℤ) (x : L) :
    ρ (frobPow q n m x) = frobPow q n m (ρ x) := by
  unfold frobPow
  exact map_pow ρ x _

lemma pow_q_pow_sum_zmod (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (i j : ZMod n) (x : L) :
    (x ^ ((Fintype.card K) ^ i.val)) ^ ((Fintype.card K) ^ j.val) =
      x ^ ((Fintype.card K) ^ (i + j).val) := by
  rw [pow_q_pow_eq_frobPow K L hn, pow_q_pow_eq_frobPow K L hn, pow_q_pow_eq_frobPow K L hn,
    ← frobPow_add K L hn]
  apply frobPow_zmod_eq
  push_cast
  simp [add_comm]

lemma evalLinPoly_injective (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) :
    Function.Injective (evalLinPoly K L (n := n)) := by
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  intro f g hfg
  have hzero : evalLinPoly K L (f - g) = 0 := by
    ext x
    have h1 := LinearMap.congr_fun hfg x
    change ∑ i : ZMod n, (f i - g i) * x ^ ((Fintype.card K) ^ i.val) = 0
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h1
  let P : Polynomial L :=
    ∑ i : ZMod n, Polynomial.C ((f - g) i) * Polynomial.X ^ ((Fintype.card K) ^ i.val)
  have hPeval : ∀ x : L, Polynomial.eval x P = 0 := by
    intro x
    change Polynomial.evalRingHom x P = 0
    simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
    exact LinearMap.congr_fun hzero x
  have hP0 : P = 0 := by
    by_contra hPne
    have hdeg_lt : P.natDegree < (Fintype.card K) ^ n := by
      apply lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
      have hle : (Finset.univ.sup fun i : ZMod n =>
          (Polynomial.C ((f - g) i) * Polynomial.X ^ ((Fintype.card K) ^ i.val)).natDegree) ≤
          (Fintype.card K) ^ (n - 1) := by
        rw [Finset.sup_le_iff]
        intro i _
        calc (Polynomial.C ((f - g) i) * Polynomial.X ^ ((Fintype.card K) ^ i.val)).natDegree
            ≤ (Polynomial.C ((f - g) i)).natDegree +
                (Polynomial.X ^ ((Fintype.card K) ^ i.val) : Polynomial L).natDegree :=
              Polynomial.natDegree_mul_le
          _ = (Fintype.card K) ^ i.val := by simp
          _ ≤ (Fintype.card K) ^ (n - 1) :=
              Nat.pow_le_pow_right (by omega) (Nat.le_sub_one_of_lt i.val_lt)
      have hlt : (Fintype.card K) ^ (n - 1) < (Fintype.card K) ^ n :=
        Nat.pow_lt_pow_right hq (Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one)
      exact lt_of_le_of_lt hle hlt
    have hroots : Fintype.card L ≤ P.roots.card := by
      have hsub : (Finset.univ : Finset L) ⊆ P.roots.toFinset := by
        intro x _
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
        exact hPeval x
      calc Fintype.card L = (Finset.univ : Finset L).card := rfl
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
    have hcard := Polynomial.card_roots' P
    rw [card_L_eq_pow K L, hn] at hroots
    omega
  funext i
  have hc := congrArg (fun Q : Polynomial L => Polynomial.lcoeff L ((Fintype.card K) ^ i.val) Q) hP0
  simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    map_zero] at hc
  have hsingle : (∑ j : ZMod n, (f - g) j *
      if (Fintype.card K) ^ i.val = (Fintype.card K) ^ j.val then 1 else 0) = (f - g) i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : (Fintype.card K) ^ i.val ≠ (Fintype.card K) ^ j.val := by
        intro heq
        have hv : i.val = j.val := Nat.pow_right_injective hq heq
        exact hji (ZMod.val_injective n hv.symm)
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsingle] at hc
  exact sub_eq_zero.1 hc

lemma evalLinPoly_bijective (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) :
    Function.Bijective (evalLinPoly K L (n := n)) := by
  classical
  haveI : Finite (L →ₗ[K] L) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  haveI : Fintype (L →ₗ[K] L) := Fintype.ofFinite _
  have hinj := evalLinPoly_injective K L hn
  have hcard : Fintype.card (ZMod n → L) = Fintype.card (L →ₗ[K] L) := by
    have h1 : Fintype.card (ZMod n → L) = (Fintype.card K) ^ (n * n) := by
      rw [Fintype.card_fun, ZMod.card, card_L_eq_pow K L, hn, ← pow_mul]
    have h2 : Fintype.card (L →ₗ[K] L) = (Fintype.card K) ^ (n * n) := by
      have hfr : Module.finrank K (L →ₗ[K] L) = n * n := by
        rw [Module.finrank_linearMap, hn]
      simpa only [Nat.card_eq_fintype_card, hfr] using
        Module.card_eq_pow_finrank (K := K) (V := L →ₗ[K] L)
    rw [h1, h2]
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩

lemma evalLinPoly_comp (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (f g : ZMod n → L) :
    evalLinPoly K L (compLinPoly (Fintype.card K) n f g) =
      (evalLinPoly K L f).comp (evalLinPoly K L g) := by
  ext x
  simp only [evalLinPoly, compLinPoly, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
  have hadd : ∀ (j : ZMod n),
      (∑ m : ZMod n, g m * x ^ ((Fintype.card K) ^ m.val)) ^ ((Fintype.card K) ^ j.val) =
        ∑ m : ZMod n, (g m) ^ ((Fintype.card K) ^ j.val) *
          x ^ ((Fintype.card K) ^ (m + j).val) := by
    intro j
    have hmap := map_sum ((FiniteField.frobeniusAlgEquivOfAlgebraic K L) ^ j.val)
      (fun m : ZMod n => g m * x ^ ((Fintype.card K) ^ m.val)) Finset.univ
    simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at hmap
    rw [hmap]
    apply Finset.sum_congr rfl
    intro m _
    rw [mul_pow, pow_q_pow_sum_zmod K L hn]
  simp_rw [hadd, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  refine Finset.sum_bij (fun l _ => l - j) (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ hab => sub_left_inj.1 hab)
    (fun m _ => ⟨m + j, Finset.mem_univ _, by ring⟩) ?_
  intro l _
  simp only [sub_add_cancel, mul_assoc]

lemma evalLinPoly_id (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] :
    evalLinPoly K L (idLinPoly n) = LinearMap.id := by
  ext x
  simp [evalLinPoly, idLinPoly]

lemma evalLinPoly_add (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (f g : ZMod n → L) :
    evalLinPoly K L (f + g) = evalLinPoly K L f + evalLinPoly K L g := by
  ext x
  simp [evalLinPoly, add_mul, Finset.sum_add_distrib]

lemma evalLinPoly_sub (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (f g : ZMod n → L) :
    evalLinPoly K L (f - g) = evalLinPoly K L f - evalLinPoly K L g := by
  ext x
  simp [evalLinPoly, sub_mul, Finset.sum_sub_distrib]

lemma evalLinPoly_zero (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] :
    evalLinPoly K L (0 : ZMod n → L) = 0 := by
  ext x
  simp [evalLinPoly]

lemma compLinPoly_assoc (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (f g h : ZMod n → L) :
    compLinPoly (Fintype.card K) n (compLinPoly (Fintype.card K) n f g) h =
      compLinPoly (Fintype.card K) n f (compLinPoly (Fintype.card K) n g h) := by
  apply evalLinPoly_injective K L hn
  simp only [evalLinPoly_comp K L hn, LinearMap.comp_assoc]

lemma compLinPoly_id (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (f : ZMod n → L) :
    compLinPoly (Fintype.card K) n f (idLinPoly n) = f := by
  apply evalLinPoly_injective K L hn
  simp [evalLinPoly_comp K L hn, evalLinPoly_id]

lemma id_compLinPoly (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (f : ZMod n → L) :
    compLinPoly (Fintype.card K) n (idLinPoly n) f = f := by
  apply evalLinPoly_injective K L hn
  simp [evalLinPoly_comp K L hn, evalLinPoly_id]

lemma compLinPoly_add_right (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (f g₁ g₂ : ZMod n → L) :
    compLinPoly (Fintype.card K) n f (g₁ + g₂) =
      compLinPoly (Fintype.card K) n f g₁ + compLinPoly (Fintype.card K) n f g₂ := by
  apply evalLinPoly_injective K L hn
  simp [evalLinPoly_comp K L hn, evalLinPoly_add, LinearMap.comp_add]

lemma compLinPoly_add_left (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (f₁ f₂ g : ZMod n → L) :
    compLinPoly (Fintype.card K) n (f₁ + f₂) g =
      compLinPoly (Fintype.card K) n f₁ g + compLinPoly (Fintype.card K) n f₂ g := by
  apply evalLinPoly_injective K L hn
  simp [evalLinPoly_comp K L hn, evalLinPoly_add, LinearMap.add_comp]

lemma mapLinPoly_comp (q n : ℕ) [NeZero n] {L : Type*} [Field L] (ρ : L ≃+* L)
    (f g : ZMod n → L) :
    mapLinPoly ρ (compLinPoly q n f g) = compLinPoly q n (mapLinPoly ρ f) (mapLinPoly ρ g) := by
  funext l
  simp [mapLinPoly, compLinPoly, map_sum, map_mul, map_pow]

lemma mapLinPoly_id (n : ℕ) {L : Type*} [Field L] (ρ : L ≃+* L) :
    mapLinPoly ρ (idLinPoly n) = idLinPoly n := by
  funext i
  by_cases hi : i = 0 <;> simp [mapLinPoly, idLinPoly, hi]

lemma mapLinPoly_add {n : ℕ} {L : Type*} [Field L] (ρ : L ≃+* L) (f g : ZMod n → L) :
    mapLinPoly ρ (f + g) = mapLinPoly ρ f + mapLinPoly ρ g := by
  funext i
  simp [mapLinPoly]

lemma mapLinPoly_comp_equiv {n : ℕ} {L : Type*} [Field L] (ρ₁ ρ₂ : L ≃+* L) (f : ZMod n → L) :
    mapLinPoly ρ₂ (mapLinPoly ρ₁ f) = mapLinPoly (ρ₁.trans ρ₂) f := by
  funext i; rfl

lemma isPermLinPoly_iff_exists_inv (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (f : ZMod n → L) :
    IsPermLinPoly K L f ↔
      ∃ g : ZMod n → L,
        compLinPoly (Fintype.card K) n f g = idLinPoly n ∧
        compLinPoly (Fintype.card K) n g f = idLinPoly n := by
  constructor
  · intro hf
    let e : L ≃ₗ[K] L := LinearEquiv.ofBijective (evalLinPoly K L f) hf
    obtain ⟨g, hg⟩ := (evalLinPoly_bijective K L hn).2 e.symm.toLinearMap
    refine ⟨g, ?_, ?_⟩
    · apply evalLinPoly_injective K L hn
      rw [evalLinPoly_comp K L hn, evalLinPoly_id, hg]
      ext x; exact e.apply_symm_apply x
    · apply evalLinPoly_injective K L hn
      rw [evalLinPoly_comp K L hn, evalLinPoly_id, hg]
      ext x; exact e.symm_apply_apply x
  · rintro ⟨g, hfg, hgf⟩
    have h1 : (evalLinPoly K L f).comp (evalLinPoly K L g) = LinearMap.id := by
      rw [← evalLinPoly_comp K L hn, hfg, evalLinPoly_id]
    have h2 : (evalLinPoly K L g).comp (evalLinPoly K L f) = LinearMap.id := by
      rw [← evalLinPoly_comp K L hn, hgf, evalLinPoly_id]
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have := congrArg (evalLinPoly K L g) hxy
      have hx := LinearMap.congr_fun h2 x
      have hy := LinearMap.congr_fun h2 y
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
      rw [hx, hy] at this
      exact this
    · intro y
      refine ⟨evalLinPoly K L g y, ?_⟩
      have hy := LinearMap.congr_fun h1 y
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using hy

lemma isPermLinPoly_id (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] : IsPermLinPoly K L (idLinPoly n) := by
  rw [IsPermLinPoly, evalLinPoly_id]
  exact Function.bijective_id

lemma isPermLinPoly_comp (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) {f g : ZMod n → L}
    (hf : IsPermLinPoly K L f) (hg : IsPermLinPoly K L g) :
    IsPermLinPoly K L (compLinPoly (Fintype.card K) n f g) := by
  rw [IsPermLinPoly, evalLinPoly_comp K L hn]
  exact hf.comp hg

lemma isPermLinPoly_map (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (ρ : L ≃+* L) {f : ZMod n → L}
    (hf : IsPermLinPoly K L f) : IsPermLinPoly K L (mapLinPoly ρ f) := by
  rw [isPermLinPoly_iff_exists_inv K L hn] at hf ⊢
  rcases hf with ⟨g, hfg, hgf⟩
  refine ⟨mapLinPoly ρ g, ?_, ?_⟩
  · rw [← mapLinPoly_comp, hfg, mapLinPoly_id]
  · rw [← mapLinPoly_comp, hgf, mapLinPoly_id]

lemma isPermLinPoly_monomial (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (r : ZMod n) {c : L} (hc : c ≠ 0) :
    IsPermLinPoly K L (fun i => if i = r then c else 0) := by
  rw [IsPermLinPoly]
  have hev : ⇑(evalLinPoly K L (fun i : ZMod n => if i = r then c else 0)) =
      fun x : L => c * frobPow (Fintype.card K) n (r.val : ℤ) x := by
    funext x
    simp only [evalLinPoly, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single r]
    · simp [pow_q_pow_eq_frobPow K L hn]
    · intro j _ hj; simp [hj]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rw [hev]
  have hmul_bij : Function.Bijective (fun y : L => c * y) :=
    ⟨mul_right_injective₀ hc, fun y => ⟨c⁻¹ * y, by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]⟩⟩
  exact hmul_bij.comp (frobPow_bijective K L hn _)

lemma codeEquiv_refl (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (C : Set (ZMod n → L)) :
    CodeEquiv K L C C := by
  refine ⟨idLinPoly n, idLinPoly n, RingEquiv.refl L, isPermLinPoly_id K L, isPermLinPoly_id K L, ?_⟩
  ext f
  have hrid : ∀ g : ZMod n → L, mapLinPoly (RingEquiv.refl L) g = g := fun _ => rfl
  simp [applyEquiv, hrid, compLinPoly_id K L hn, id_compLinPoly K L hn]

lemma codeEquiv_trans (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) {C₁ C₂ C₃ : Set (ZMod n → L)}
    (h12 : CodeEquiv K L C₁ C₂) (h23 : CodeEquiv K L C₂ C₃) :
    CodeEquiv K L C₁ C₃ := by
  rcases h12 with ⟨L₁, L₂, ρ₁, hL₁, hL₂, rfl⟩
  rcases h23 with ⟨M₁, M₂, ρ₂, hM₁, hM₂, rfl⟩
  refine ⟨compLinPoly (Fintype.card K) n M₁ (mapLinPoly ρ₂ L₁),
    compLinPoly (Fintype.card K) n (mapLinPoly ρ₂ L₂) M₂,
    ρ₁.trans ρ₂,
    isPermLinPoly_comp K L hn hM₁ (isPermLinPoly_map K L hn ρ₂ hL₁),
    isPermLinPoly_comp K L hn (isPermLinPoly_map K L hn ρ₂ hL₂) hM₂, ?_⟩
  rw [← Set.image_comp]
  congr 1
  funext f
  simp only [Function.comp_apply, applyEquiv, mapLinPoly_comp, mapLinPoly_comp_equiv,
    compLinPoly_assoc K L hn]

lemma codeEquiv_symm (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) {C₁ C₂ : Set (ZMod n → L)}
    (h12 : CodeEquiv K L C₁ C₂) : CodeEquiv K L C₂ C₁ := by
  rcases h12 with ⟨L₁, L₂, ρ, hL₁, hL₂, rfl⟩
  obtain ⟨M₁, hLM₁, hML₁⟩ := (isPermLinPoly_iff_exists_inv K L hn L₁).1 hL₁
  obtain ⟨M₂, hLM₂, hML₂⟩ := (isPermLinPoly_iff_exists_inv K L hn L₂).1 hL₂
  have hM₁ : IsPermLinPoly K L M₁ := (isPermLinPoly_iff_exists_inv K L hn M₁).2 ⟨L₁, hML₁, hLM₁⟩
  have hM₂ : IsPermLinPoly K L M₂ := (isPermLinPoly_iff_exists_inv K L hn M₂).2 ⟨L₂, hML₂, hLM₂⟩
  refine ⟨mapLinPoly ρ.symm M₁, mapLinPoly ρ.symm M₂, ρ.symm,
    isPermLinPoly_map K L hn ρ.symm hM₁, isPermLinPoly_map K L hn ρ.symm hM₂, ?_⟩
  rw [← Set.image_comp]
  have hid : (applyEquiv (Fintype.card K) n (mapLinPoly ρ.symm M₁) (mapLinPoly ρ.symm M₂) ρ.symm ∘
      applyEquiv (Fintype.card K) n L₁ L₂ ρ) = id := by
    funext f
    simp only [Function.comp_apply, id_eq, applyEquiv, mapLinPoly_comp, mapLinPoly_comp_equiv,
      RingEquiv.self_trans_symm]
    have hmapid : mapLinPoly (RingEquiv.refl L) f = f := by funext i; rfl
    rw [hmapid, ← compLinPoly_assoc K L hn, ← compLinPoly_assoc K L hn, ← mapLinPoly_comp, hML₁,
      mapLinPoly_id, id_compLinPoly K L hn, compLinPoly_assoc K L hn, ← mapLinPoly_comp, hLM₂,
      mapLinPoly_id, compLinPoly_id K L hn]
  rw [hid, Set.image_id]

-- Adjoint and Delsarte bilinear form properties

lemma adjointLinPoly_involutive (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (f : ZMod n → L) :
    adjointLinPoly (Fintype.card K) n (adjointLinPoly (Fintype.card K) n f) = f := by
  funext i
  simp only [adjointLinPoly, neg_neg]
  rw [pow_q_pow_sum_zmod K L hn, neg_add_cancel]
  simp

lemma adjointLinPoly_comp (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (f g : ZMod n → L) :
    adjointLinPoly (Fintype.card K) n (compLinPoly (Fintype.card K) n f g) =
      compLinPoly (Fintype.card K) n (adjointLinPoly (Fintype.card K) n g)
        (adjointLinPoly (Fintype.card K) n f) := by
  funext l
  simp only [adjointLinPoly, compLinPoly]
  have hmap := map_sum ((FiniteField.frobeniusAlgEquivOfAlgebraic K L) ^ l.val)
    (fun j : ZMod n => f j * g (-l - j) ^ ((Fintype.card K) ^ j.val)) Finset.univ
  simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at hmap
  rw [hmap]
  refine Finset.sum_bij (fun j _ => l + j) (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ hab => add_left_cancel hab)
    (fun m _ => ⟨m - l, Finset.mem_univ _, by ring⟩) ?_
  intro j _
  rw [mul_pow, pow_q_pow_sum_zmod K L hn, mul_comm]
  have h1 : -(l + j) = -l - j := by ring
  have h2 : -(l - (l + j)) = j := by ring
  rw [h1, h2, pow_q_pow_sum_zmod K L hn, add_comm j l]
  congr 1
  rw [sub_add_cancel]

lemma adjointLinPoly_id' (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] :
    adjointLinPoly (Fintype.card K) n (idLinPoly n : ZMod n → L) = idLinPoly n := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [adjointLinPoly, idLinPoly]
  · have hni : -i ≠ 0 := by simpa using hi
    have hqpos : 0 < (Fintype.card K) ^ i.val := pow_pos Fintype.card_pos _
    simp [adjointLinPoly, idLinPoly, hi, hni, zero_pow (Nat.ne_of_gt hqpos)]

lemma isPermLinPoly_adjoint (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) {f : ZMod n → L}
    (hf : IsPermLinPoly K L f) : IsPermLinPoly K L (adjointLinPoly (Fintype.card K) n f) := by
  rw [isPermLinPoly_iff_exists_inv K L hn] at hf ⊢
  rcases hf with ⟨g, hfg, hgf⟩
  refine ⟨adjointLinPoly (Fintype.card K) n g, ?_, ?_⟩
  · rw [← adjointLinPoly_comp K L hn, hgf, adjointLinPoly_id' K L]
  · rw [← adjointLinPoly_comp K L hn, hfg, adjointLinPoly_id' K L]

lemma trace_frobPow (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (m : ℤ) (x : L) :
    Algebra.trace K L (frobPow (Fintype.card K) n m x) = Algebra.trace K L x := by
  apply FaithfulSMul.algebraMap_injective K L
  rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow, hn]
  simp_rw [Nat.card_eq_fintype_card, pow_q_pow_eq_frobPow K L hn, ← frobPow_add K L hn]
  have h1 : ∀ r ∈ Finset.range n,
      frobPow (Fintype.card K) n ((r : ℤ) + m) x =
        frobPow (Fintype.card K) n ((((r : ZMod n) + (m : ZMod n)).val : ℕ) : ℤ) x := by
    intro r _
    apply frobPow_zmod_eq
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_bij (fun r _ => ((r : ZMod n) + (m : ZMod n)).val)
    (fun r _ => Finset.mem_range.2 (ZMod.val_lt _))
    (fun a ha b hb hab => ?_)
    (fun k hk => ⟨(((k : ZMod n) - (m : ZMod n)).val), Finset.mem_range.2 (ZMod.val_lt _), ?_⟩)
    (fun _ _ => rfl)
  · have hcast : (a : ZMod n) + (m : ZMod n) = (b : ZMod n) + (m : ZMod n) := ZMod.val_injective n hab
    have hab' : (a : ZMod n) = (b : ZMod n) := add_right_cancel hcast
    have ha' : a < n := Finset.mem_range.1 ha
    have hb' : b < n := Finset.mem_range.1 hb
    have hval := congrArg ZMod.val hab'
    rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval
  · simp [ZMod.natCast_zmod_val, ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)]

lemma trace_nondegenerate (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {x : L} (h : ∀ y : L, Algebra.trace K L (x * y) = 0) : x = 0 := by
  have hnd := (traceForm_nondegenerate K L).1 x
  exact hnd (fun y => by simpa only [Algebra.traceForm_apply] using h y)

lemma delsarteBilin_comp_left (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (L₁ f g : ZMod n → L) :
    delsarteBilin K L (compLinPoly (Fintype.card K) n L₁ f) g =
      delsarteBilin K L f (compLinPoly (Fintype.card K) n (adjointLinPoly (Fintype.card K) n L₁) g) := by
  unfold delsarteBilin compLinPoly adjointLinPoly
  simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_bij (fun j _ => -j) (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ hab => neg_inj.1 hab)
    (fun m _ => ⟨-m, Finset.mem_univ _, neg_neg m⟩) ?_
  intro j _
  refine Finset.sum_bij (fun l _ => l - j) (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ hab => sub_left_inj.1 hab)
    (fun i _ => ⟨i + j, Finset.mem_univ _, by ring⟩) ?_
  intro l _
  have htr := trace_frobPow K L hn (((-j).val : ℕ) : ℤ)
    (L₁ j * f (l - j) ^ ((Fintype.card K) ^ j.val) * g l)
  rw [← htr]
  congr 1
  rw [frobPow_map_mul, frobPow_map_mul, pow_q_pow_eq_frobPow K L hn, ← frobPow_add K L hn]
  have h0 : (((-j).val : ℕ) : ℤ) + (j.val : ℤ) = (0 : ZMod n).val ∨
      (((((-j).val : ℕ) : ℤ) + (j.val : ℤ) : ℤ) : ZMod n) = (0 : ZMod n) := by
    right; push_cast; simp
  have hf0 : frobPow (Fintype.card K) n ((((-j).val : ℕ) : ℤ) + (j.val : ℤ)) (f (l - j)) = f (l - j) := by
    have hcast : (((((-j).val : ℕ) : ℤ) + (j.val : ℤ) : ℤ) : ZMod n) = ((0 : ℤ) : ZMod n) := by
      push_cast; simp
    rw [frobPow_zmod_eq _ _ hcast, frobPow_zero]
  rw [hf0]
  have hsub : l - j - -j = l := by ring
  rw [neg_neg, hsub, ← pow_q_pow_eq_frobPow K L hn, ← pow_q_pow_eq_frobPow K L hn]
  ring

lemma delsarteBilin_comp_right (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (f L₂ g : ZMod n → L) :
    delsarteBilin K L (compLinPoly (Fintype.card K) n f L₂) g =
      delsarteBilin K L f (compLinPoly (Fintype.card K) n g (adjointLinPoly (Fintype.card K) n L₂)) := by
  unfold delsarteBilin compLinPoly adjointLinPoly
  simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  refine Finset.sum_bij (fun l _ => l) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => h) (fun l _ => ⟨l, Finset.mem_univ _, rfl⟩) ?_
  intro l _
  congr 1
  have h1 : -(j - l) = l - j := by ring
  rw [h1, pow_q_pow_sum_zmod K L hn, sub_add_cancel]
  ring

lemma delsarteBilin_mapLinPoly_eq_zero (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (ρ : L ≃+* L)
    (f g : ZMod n → L) :
    delsarteBilin K L (mapLinPoly ρ f) g = 0 ↔
      delsarteBilin K L f (mapLinPoly ρ.symm g) = 0 := by
  unfold delsarteBilin mapLinPoly
  have hinj := FaithfulSMul.algebraMap_injective K L
  have h1 : Algebra.trace K L (∑ i : ZMod n, ρ (f i) * g i) = 0 ↔
      algebraMap K L (Algebra.trace K L (∑ i : ZMod n, ρ (f i) * g i)) = 0 :=
    ⟨fun h => by rw [h, map_zero], fun h => hinj (by rw [h, map_zero])⟩
  have h2 : Algebra.trace K L (∑ i : ZMod n, f i * ρ.symm (g i)) = 0 ↔
      algebraMap K L (Algebra.trace K L (∑ i : ZMod n, f i * ρ.symm (g i))) = 0 :=
    ⟨fun h => by rw [h, map_zero], fun h => hinj (by rw [h, map_zero])⟩
  rw [h1, h2, FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow]
  have heq : (∑ i ∈ Finset.range (Module.finrank K L),
      (∑ x : ZMod n, ρ (f x) * g x) ^ (Nat.card K ^ i)) =
      ρ (∑ i ∈ Finset.range (Module.finrank K L),
        (∑ x : ZMod n, f x * ρ.symm (g x)) ^ (Nat.card K ^ i)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_pow, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [map_mul, ρ.apply_symm_apply]
  rw [heq]
  exact ⟨fun h => ρ.injective (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

lemma delsarteBilin_symm (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (f g : ZMod n → L) :
    delsarteBilin K L f g = delsarteBilin K L g f := by
  unfold delsarteBilin
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

lemma codeEquiv_delsarteDual (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) {C₁ C₂ : Set (ZMod n → L)}
    (heq : CodeEquiv K L C₁ C₂) :
    CodeEquiv K L (delsarteDual K L C₁) (delsarteDual K L C₂) := by
  rcases heq with ⟨L₁, L₂, ρ, hL₁, hL₂, rfl⟩
  have hL₁a : IsPermLinPoly K L (adjointLinPoly (Fintype.card K) n L₁) := isPermLinPoly_adjoint K L hn hL₁
  have hL₂a : IsPermLinPoly K L (adjointLinPoly (Fintype.card K) n L₂) := isPermLinPoly_adjoint K L hn hL₂
  obtain ⟨M₁, hLM₁, hML₁⟩ := (isPermLinPoly_iff_exists_inv K L hn _).1 hL₁a
  obtain ⟨M₂, hLM₂, hML₂⟩ := (isPermLinPoly_iff_exists_inv K L hn _).1 hL₂a
  have hM₁ : IsPermLinPoly K L M₁ := (isPermLinPoly_iff_exists_inv K L hn M₁).2 ⟨_, hML₁, hLM₁⟩
  have hM₂ : IsPermLinPoly K L M₂ := (isPermLinPoly_iff_exists_inv K L hn M₂).2 ⟨_, hML₂, hLM₂⟩
  refine ⟨M₁, M₂, ρ, hM₁, hM₂, ?_⟩
  ext h
  simp only [Set.mem_image, delsarteDual, Set.mem_setOf_eq]
  constructor
  · intro hh
    let g := mapLinPoly ρ.symm (compLinPoly (Fintype.card K) n
      (adjointLinPoly (Fintype.card K) n L₁) (compLinPoly (Fintype.card K) n h
        (adjointLinPoly (Fintype.card K) n L₂)))
    refine ⟨g, ?_, ?_⟩
    · intro f hf
      have h0 := hh (applyEquiv (Fintype.card K) n L₁ L₂ ρ f) ⟨f, hf, rfl⟩
      rw [delsarteBilin_symm, applyEquiv, delsarteBilin_comp_left K L hn,
        delsarteBilin_comp_right K L hn, delsarteBilin_mapLinPoly_eq_zero K L hn] at h0
      rw [delsarteBilin_symm]
      simpa only [g, compLinPoly_assoc K L hn] using h0
    · simp only [applyEquiv, g, mapLinPoly_comp_equiv, RingEquiv.symm_trans_self]
      have hrid : ∀ u : ZMod n → L, mapLinPoly (RingEquiv.refl L) u = u := fun _ => rfl
      rw [hrid, ← compLinPoly_assoc K L hn, ← compLinPoly_assoc K L hn, hML₁,
        id_compLinPoly K L hn, compLinPoly_assoc K L hn, hLM₂, compLinPoly_id K L hn]
  · rintro ⟨g, hg, rfl⟩ _ ⟨f, hf, rfl⟩
    rw [delsarteBilin_symm, applyEquiv, delsarteBilin_comp_left K L hn,
      delsarteBilin_comp_right K L hn, delsarteBilin_mapLinPoly_eq_zero K L hn]
    have hsimp : mapLinPoly ρ.symm
        (compLinPoly (Fintype.card K) n
          (compLinPoly (Fintype.card K) n (adjointLinPoly (Fintype.card K) n L₁)
            (applyEquiv (Fintype.card K) n M₁ M₂ ρ g))
          (adjointLinPoly (Fintype.card K) n L₂)) = g := by
      simp only [applyEquiv, ← compLinPoly_assoc K L hn, hLM₁, id_compLinPoly K L hn]
      rw [compLinPoly_assoc K L hn, hML₂, compLinPoly_id K L hn, mapLinPoly_comp_equiv,
        RingEquiv.self_trans_symm]
      rfl
    rw [hsimp, delsarteBilin_symm]
    exact hg f hf

-- Singleton bound helper

lemma linPolyRank_add_ker (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (f : ZMod n → L) :
    linPolyRank K L f + Module.finrank K (LinearMap.ker (evalLinPoly K L f)) = n := by
  unfold linPolyRank
  have h := LinearMap.finrank_range_add_finrank_ker (evalLinPoly K L f)
  rwa [hn] at h

lemma singleton_bound_linPoly (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (C : Set (ZMod n → L)) (d : ℕ)
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (hdist : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → d ≤ linPolyRank K L (f - g)) :
    Nat.card C ≤ (Fintype.card K) ^ (n * (n - d + 1)) := by
  classical
  have hle : n - d + 1 ≤ Module.finrank K L := by omega
  let bL := Module.finBasis K L
  let S : Finset (Fin (Module.finrank K L)) :=
    Finset.univ.filter (fun i : Fin (Module.finrank K L) => i.1 < n - d + 1)
  let fam : S → L := fun i => bL i.1
  have hliS : LinearIndependent K fam := bL.linearIndependent.comp Subtype.val Subtype.val_injective
  let W' : Submodule K L := Submodule.span K (Set.range fam)
  have hW'dim : Module.finrank K W' = n - d + 1 := by
    rw [finrank_span_eq_card hliS, Fintype.card_coe, ← Finset.card_range (n - d + 1)]
    refine Finset.card_bij (fun i _ => i.1) (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2)
      (fun a _ b _ hab => Fin.ext hab)
      (fun m hm => ⟨⟨m, by
        have h1 : m < n - d + 1 := Finset.mem_range.1 hm
        have h2 : m < Module.finrank K L := by omega
        exact h2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hm⟩, rfl⟩)
  let restrictMap : C → (W' →ₗ[K] L) := fun f => (evalLinPoly K L f.1).comp W'.subtype
  have hinj : Function.Injective restrictMap := by
    intro f₁ f₂ heq
    by_contra hne
    have hne' : f₁.1 ≠ f₂.1 := fun h => hne (Subtype.ext h)
    have hsub : W' ≤ LinearMap.ker (evalLinPoly K L (f₁.1 - f₂.1)) := by
      intro w hw
      rw [LinearMap.mem_ker, evalLinPoly_sub, LinearMap.sub_apply, sub_eq_zero]
      exact LinearMap.congr_fun heq ⟨w, hw⟩
    have hker_ge : n - d + 1 ≤ Module.finrank K (LinearMap.ker (evalLinPoly K L (f₁.1 - f₂.1))) := by
      rw [← hW'dim]
      exact Submodule.finrank_mono hsub
    have hrank := hdist f₁.1 f₁.2 f₂.1 f₂.2 hne'
    have hsum := linPolyRank_add_ker K L hn (f₁.1 - f₂.1)
    omega
  haveI : Fintype W' := Fintype.ofFinite _
  haveI : Finite (W' →ₗ[K] L) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  haveI : Fintype (W' →ₗ[K] L) := Fintype.ofFinite _
  have hcard_le : Nat.card C ≤ Nat.card (W' →ₗ[K] L) := Nat.card_le_card_of_injective restrictMap hinj
  have hcard_lin : Nat.card (W' →ₗ[K] L) = (Fintype.card K) ^ (n * (n - d + 1)) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K) (V := W' →ₗ[K] L),
      Module.finrank_linearMap, hW'dim, hn, mul_comm]
  omega

-- ============================================================================
-- Claim 1: Lemma 3.1 (le:restriction)
-- ============================================================================

def claim_1 : Prop :=
  ∀ (Fq Fqs Fqn Fqsn : Type)
    [Field Fq] [Fintype Fq] [Field Fqs] [Fintype Fqs]
    [Field Fqn] [Fintype Fqn] [Field Fqsn] [Fintype Fqsn]
    [Algebra Fq Fqs] [Algebra Fq Fqn] [Algebra Fq Fqsn]
    [Algebra Fqs Fqsn] [Algebra Fqn Fqsn]
    [IsScalarTower Fq Fqs Fqsn] [IsScalarTower Fq Fqn Fqsn]
    (δ s n : ℕ),
    0 < δ → 0 < s → 0 < n → Nat.Coprime n s → δ < n →
    Module.finrank Fq Fqs = s → Module.finrank Fq Fqn = n → Module.finrank Fq Fqsn = s * n →
    ∀ (U : Submodule Fqs Fqsn), Module.finrank Fqs U = δ →
      Module.finrank Fq ↥(U.restrictScalars Fq ⊓
        LinearMap.range (IsScalarTower.toAlgHom Fq Fqn Fqsn).toLinearMap) ≤ δ

theorem prove_claim_1 : claim_1 := by
  intro Fq Fqs Fqn Fqsn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ δ s n hδ hs hn hcop hδn hds hdn hdsn U hU
  let W : Submodule Fq Fqsn :=
    U.restrictScalars Fq ⊓ LinearMap.range (IsScalarTower.toAlgHom Fq Fqn Fqsn).toLinearMap
  let bE := Module.finBasis Fq Fqs
  let Φ : (Fin (Module.finrank Fq Fqs) → Fqn) →ₗ[Fqn] Fqsn :=
    { toFun := fun v => ∑ j, v j • algebraMap Fqs Fqsn (bE j)
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum, mul_smul] }
  -- Show Φ is injective: its range is closed under both Fqn and Fqs scalar multiplication
  have hΦ_inj : Function.Injective Φ := by
    have hfin_dom : Module.finrank Fqn (Fin (Module.finrank Fq Fqs) → Fqn) = s := by
      simp [hds]
    have hfin_cod : Module.finrank Fqn Fqsn = s := by
      have hmul := Module.finrank_mul_finrank Fq Fqn Fqsn
      rw [hdn, hdsn, mul_comm] at hmul
      exact Nat.mul_right_cancel hn hmul
    rw [← LinearMap.ker_eq_bot]
    -- Show Φ is surjective, then use equal finite dimensions
    have hsurj : Function.Surjective Φ := by
      rw [← LinearMap.range_eq_top]
      let R : Submodule Fq Fqsn := (LinearMap.range Φ).restrictScalars Fq
      -- R is also closed under Fqs-scalar multiplication!
      have hR_smul_Fqs : ∀ (a : Fqs) (x : Fqsn), x ∈ LinearMap.range Φ → a • x ∈ LinearMap.range Φ := by
        rintro a _ ⟨v, rfl⟩
        -- For each j, a * bE j = ∑ k, c_{j,k} • bE k with c_{j,k} ∈ Fq
        let w : Fin (Module.finrank Fq Fqs) → Fqn := fun k =>
          ∑ j, (bE.repr (a * bE j) k) • v j
        refine ⟨w, ?_⟩
        change ∑ k, (∑ j, (bE.repr (a * bE j) k) • v j) • algebraMap Fqs Fqsn (bE k) =
          a • ∑ j, v j • algebraMap Fqs Fqsn (bE j)
        simp_rw [Finset.sum_smul]
        rw [Finset.sum_comm, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hdecomp : a * bE j = ∑ k, bE.repr (a * bE j) k • bE k := (bE.sum_repr (a * bE j)).symm
        have hmap : algebraMap Fqs Fqsn (a * bE j) =
            ∑ k, algebraMap Fq Fqsn (bE.repr (a * bE j) k) * algebraMap Fqs Fqsn (bE k) := by
          conv_lhs => rw [hdecomp]
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply Fq Fqs Fqsn]
        calc ∑ k, (bE.repr (a * bE j) k • v j) • algebraMap Fqs Fqsn (bE k)
            = ∑ k, algebraMap Fqn Fqsn (algebraMap Fq Fqn (bE.repr (a * bE j) k) * v j) *
                algebraMap Fqs Fqsn (bE k) := by
              apply Finset.sum_congr rfl; intro k _
              rw [Algebra.smul_def, Algebra.smul_def]
          _ = algebraMap Fqn Fqsn (v j) *
                ∑ k, algebraMap Fq Fqsn (bE.repr (a * bE j) k) * algebraMap Fqs Fqsn (bE k) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro k _
              rw [map_mul, ← IsScalarTower.algebraMap_apply Fq Fqn Fqsn]
              ring
          _ = algebraMap Fqn Fqsn (v j) * algebraMap Fqs Fqsn (a * bE j) := by rw [← hmap]
          _ = a • (v j • algebraMap Fqs Fqsn (bE j)) := by
              rw [map_mul, Algebra.smul_def, Algebra.smul_def]
              ring
      let R_Fqs : Submodule Fqs Fqsn :=
        { carrier := LinearMap.range Φ
          add_mem' := (LinearMap.range Φ).add_mem'
          zero_mem' := (LinearMap.range Φ).zero_mem'
          smul_mem' := hR_smul_Fqs }
      have hne : (1 : Fqsn) ∈ LinearMap.range Φ := by
        refine ⟨fun j => algebraMap Fq Fqn (bE.repr 1 j), ?_⟩
        change ∑ j, algebraMap Fq Fqn (bE.repr 1 j) • algebraMap Fqs Fqsn (bE j) = 1
        have h1 : (1 : Fqs) = ∑ j, bE.repr 1 j • bE j := (bE.sum_repr 1).symm
        have h2 := congrArg (algebraMap Fqs Fqsn) h1
        rw [map_one, map_sum] at h2
        rw [h2]
        apply Finset.sum_congr rfl
        intro j _
        rw [Algebra.smul_def, Algebra.smul_def, map_mul,
          ← IsScalarTower.algebraMap_apply Fq Fqn Fqsn,
          ← IsScalarTower.algebraMap_apply Fq Fqs Fqsn]
      have hpos : 0 < Module.finrank Fq R := by
        apply Module.finrank_pos_iff.2
        exact ⟨⟨1, hne⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩
      have hdvd_n : n ∣ Module.finrank Fq R := by
        have h := Module.finrank_mul_finrank Fq Fqn (LinearMap.range Φ)
        rw [hdn] at h
        exact ⟨Module.finrank Fqn (LinearMap.range Φ), h.symm⟩
      have hdvd_s : s ∣ Module.finrank Fq R := by
        have h := Module.finrank_mul_finrank Fq Fqs R_Fqs
        rw [hds] at h
        exact ⟨Module.finrank Fqs R_Fqs, h.symm⟩
      have hdvd_sn : s * n ∣ Module.finrank Fq R := by
        rw [mul_comm]
        exact hcop.mul_dvd_of_dvd_of_dvd hdvd_n hdvd_s
      have hle : Module.finrank Fq R ≤ s * n := by
        rw [← hdsn]
        exact Submodule.finrank_le R
      have heq_dim : Module.finrank Fq R = Module.finrank Fq Fqsn := by
        have hge : s * n ≤ Module.finrank Fq R := Nat.le_of_dvd hpos hdvd_sn
        omega
      have htop_R : R = ⊤ := Submodule.eq_top_of_finrank_eq heq_dim
      ext x
      simp only [Submodule.mem_top, iff_true]
      have hx : x ∈ R := by rw [htop_R]; trivial
      exact hx
    have hker_dim := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hfin_dom, hfin_cod] at hker_dim
    have hker0 : Module.finrank Fqn (LinearMap.ker Φ) = 0 := by omega
    exact Submodule.finrank_eq_zero.1 hker0
  -- Now show any Fq-basis of W is Fqs-linearly independent in U
  let bW := Module.finBasis Fq W
  let uFam : Fin (Module.finrank Fq W) → U := fun i => ⟨(bW i : Fqsn), (bW i).2.1⟩
  have hli : LinearIndependent Fqs uFam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hzero : ∑ i, c i • (bW i : Fqsn) = 0 := by
      have h1 := congrArg Subtype.val hc
      simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using h1
    have hex : ∀ i, ∃ a : Fqn, algebraMap Fqn Fqsn a = (bW i : Fqsn) := fun i => (bW i).2.2
    choose a ha using hex
    let v : Fin (Module.finrank Fq Fqs) → Fqn := fun j =>
      ∑ i, (bE.repr (c i) j) • a i
    have hΦv : Φ v = 0 := by
      change ∑ j, (∑ i, (bE.repr (c i) j) • a i) • algebraMap Fqs Fqsn (bE j) = 0
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      rw [← hzero]
      apply Finset.sum_congr rfl
      intro i _
      have hci : c i = ∑ j, bE.repr (c i) j • bE j := (bE.sum_repr (c i)).symm
      have hmap : algebraMap Fqs Fqsn (c i) =
          ∑ j, algebraMap Fq Fqsn (bE.repr (c i) j) * algebraMap Fqs Fqsn (bE j) := by
        conv_lhs => rw [hci]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply Fq Fqs Fqsn]
      calc ∑ j, (bE.repr (c i) j • a i) • algebraMap Fqs Fqsn (bE j)
          = ∑ j, algebraMap Fqn Fqsn (algebraMap Fq Fqn (bE.repr (c i) j) * a i) *
              algebraMap Fqs Fqsn (bE j) := by
            apply Finset.sum_congr rfl; intro j _
            rw [Algebra.smul_def, Algebra.smul_def]
        _ = (∑ j, algebraMap Fq Fqsn (bE.repr (c i) j) * algebraMap Fqs Fqsn (bE j)) *
              algebraMap Fqn Fqsn (a i) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro j _
            rw [map_mul, ← IsScalarTower.algebraMap_apply Fq Fqn Fqsn]
            ring
        _ = algebraMap Fqs Fqsn (c i) * (bW i : Fqsn) := by rw [← hmap, ha i]
        _ = c i • (bW i : Fqsn) := (Algebra.smul_def (c i) (bW i : Fqsn)).symm
    have hv0 : v = 0 := hΦ_inj (by rw [hΦv, map_zero])
    intro i
    have hcoeff0 : ∀ j, bE.repr (c i) j = 0 := by
      intro j
      have hvj : ∑ k, (bE.repr (c k) j) • a k = 0 := congrFun hv0 j
      have hW0 : ∑ k, (bE.repr (c k) j) • bW k = 0 := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
        have hm := congrArg (algebraMap Fqn Fqsn) hvj
        rw [map_zero, map_sum] at hm
        rw [← hm]
        apply Finset.sum_congr rfl
        intro k _
        rw [← ha k, Algebra.smul_def, Algebra.smul_def, map_mul,
          ← IsScalarTower.algebraMap_apply Fq Fqn Fqsn]
      exact (Fintype.linearIndependent_iff.1 bW.linearIndependent _ hW0) i
    rw [← bE.sum_repr (c i)]
    simp [hcoeff0]
  have hle := hli.fintype_card_le_finrank
  simpa [hU] using hle

-- ============================================================================
-- Helper: Skew-polynomial kernel dimension and MRD proof for Theorem 3.3
-- ============================================================================

lemma fixed_by_frob_pow_coprime (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {n s : ℕ} [NeZero n] (hn : Module.finrank K L = n) (hcop : Nat.Coprime n s)
    {x : L} (hx : frobPow (Fintype.card K) n (s : ℤ) x = x) :
    ∃ c : K, algebraMap K L c = x := by
  classical
  -- First show x ^ q = x using Bezout s * u ≡ 1 [MOD n]
  let u : ℕ := (ZMod.unitOfCoprime s hcop.symm)⁻¹.val.val
  have hsu : ((s * u : ℕ) : ZMod n) = 1 := by
    push_cast
    simp only [u, ZMod.natCast_zmod_val]
    have h1 : (s : ZMod n) = (ZMod.unitOfCoprime s hcop.symm : (ZMod n)ˣ).val := rfl
    rw [h1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hiter : ∀ m : ℕ, frobPow (Fintype.card K) n ((s * m : ℕ) : ℤ) x = x := by
    intro m
    induction m with
    | zero => simp [frobPow_zero]
    | succ m ih =>
      have hcast : ((s * (m + 1) : ℕ) : ℤ) = (s : ℤ) + ((s * m : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, frobPow_add K L hn, ih, hx]
  have hxq : x ^ (Fintype.card K) = x := by
    have h1 := hiter u
    have h2 : frobPow (Fintype.card K) n ((s * u : ℕ) : ℤ) x =
        frobPow (Fintype.card K) n ((1 : ℕ) : ℤ) x := by
      apply frobPow_zmod_eq; simpa using hsu
    rw [h2, ← pow_q_pow_eq_frobPow K L hn 1] at h1
    simpa using h1
  -- Roots of X^q - X in L are precisely the image of algebraMap K L
  let P : Polynomial L := Polynomial.X ^ (Fintype.card K) - Polynomial.X
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hPne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun Q : Polynomial L => Q.coeff (Fintype.card K)) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_zero, ↓reduceIte] at hc
    have hne1 : (Fintype.card K) ≠ 1 := by omega
    simp [hne1.symm] at hc
  have hdeg : P.natDegree = Fintype.card K := by
    simp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp [hq]
  have himg_sub : Finset.univ.image (algebraMap K L) ⊆ P.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨c, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
    simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero]
    rw [← map_pow, FiniteField.pow_card]
  have hcard_eq : (Finset.univ.image (algebraMap K L)).card = P.roots.toFinset.card := by
    apply le_antisymm (Finset.card_le_card himg_sub)
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = Fintype.card K := hdeg
      _ = (Finset.univ.image (algebraMap K L)).card := by
          rw [Finset.card_image_of_injective _ (FaithfulSMul.algebraMap_injective K L), Finset.card_univ]
  have heq_set : Finset.univ.image (algebraMap K L) = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le himg_sub (le_of_eq hcard_eq.symm)
  have hxmem : x ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
    simp [P, hxq]
  rw [← heq_set, Finset.mem_image] at hxmem
  rcases hxmem with ⟨c, _, hc⟩
  exact ⟨c, hc⟩

lemma sigma_poly_ker_le (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n s : ℕ} [NeZero n] (hn : Module.finrank K L = n) (hcop : Nat.Coprime n s) :
    ∀ (d : ℕ) (c : ℕ → L), d < n → (∃ i ≤ d, c i ≠ 0) →
      Module.finrank K (LinearMap.ker (evalLinPoly K L (n := n)
        (fun j => ∑ i ∈ Finset.range (d + 1), if j = ((s * i : ℕ) : ZMod n) then c i else 0))) ≤ d := by
  intro d
  induction d with
  | zero =>
    intro c _ hne
    rcases hne with ⟨i, hi, hci⟩
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    have hker : LinearMap.ker (evalLinPoly K L (n := n)
        (fun j => ∑ i ∈ Finset.range 1, if j = ((s * i : ℕ) : ZMod n) then c i else 0)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      simp only [evalLinPoly, LinearMap.coe_mk, AddHom.coe_mk, Finset.range_one,
        Finset.sum_singleton, Nat.mul_zero, Nat.cast_zero] at hx
      rw [Finset.sum_eq_single (0 : ZMod n)] at hx
      · simp only [↓reduceIte, ZMod.val_zero, pow_zero, pow_one, mul_eq_zero] at hx
        exact hx.resolve_left hci
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hker, finrank_bot]
  | succ d ih =>
    intro c hdlt hne
    let σ : L → L := frobPow (Fintype.card K) n (s : ℤ)
    let f : ZMod n → L := fun j => ∑ i ∈ Finset.range (d + 2),
      if j = ((s * i : ℕ) : ZMod n) then c i else 0
    have heval_f : ∀ x : L, evalLinPoly K L f x =
        ∑ i ∈ Finset.range (d + 2), c i * frobPow (Fintype.card K) n ((s * i : ℕ) : ℤ) x := by
      intro x
      simp only [evalLinPoly, LinearMap.coe_mk, AddHom.coe_mk, f, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single ((s * i : ℕ) : ZMod n)]
      · rw [if_pos rfl, pow_q_pow_eq_frobPow K L hn]
        congr 1
        apply frobPow_zmod_eq
        simp
      · intro j _ hj; rw [if_neg hj, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    -- If ker f = ⊥, trivial; else pick v ≠ 0 in ker f and divide on the right by (σ x - (σ v / v) x)
    by_cases hbot : LinearMap.ker (evalLinPoly K L f) = ⊥
    · rw [hbot, finrank_bot]; exact Nat.zero_le _
    · obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      let lam : L := σ v * v⁻¹
      let ψ : L →ₗ[K] L :=
        { toFun := fun x => σ x - lam * x
          map_add' := fun x y => by simp [σ, frobPow_map_add K L hn, mul_add]; ring
          map_smul' := fun a x => by
            simp only [σ, frobPow_map_smul K L hn, RingHom.id_apply, smul_sub, mul_smul_comm] }
      have hker_ψ : Module.finrank K (LinearMap.ker ψ) ≤ 1 := by
        have hsub : LinearMap.ker ψ ≤ K ∙ v := by
          intro x hx
          rw [LinearMap.mem_ker] at hx
          change σ x - lam * x = 0 at hx
          have h1 : σ x = σ v * v⁻¹ * x := sub_eq_zero.1 hx
          have h2 : σ (x * v⁻¹) = x * v⁻¹ := by
            simp only [σ, frobPow_map_mul, frobPow_map_inv K L hn]
            change σ x * (σ v)⁻¹ = x * v⁻¹
            have hσv : σ v ≠ 0 := by
              intro h0
              have := (frobPow_bijective K L hn (s : ℤ)).1 (h0.trans (frobPow_map_zero K L hn (s : ℤ)).symm)
              exact hv0 this
            rw [h1]
            calc σ v * v⁻¹ * x * (σ v)⁻¹ = (σ v * (σ v)⁻¹) * (x * v⁻¹) := by ring
              _ = x * v⁻¹ := by rw [mul_inv_cancel₀ hσv, one_mul]
          obtain ⟨a, ha⟩ := fixed_by_frob_pow_coprime K L hn hcop h2
          rw [Submodule.mem_span_singleton]
          refine ⟨a, ?_⟩
          rw [Algebra.smul_def, ha]
          field_simp [hv0]
        calc Module.finrank K (LinearMap.ker ψ) ≤ Module.finrank K (K ∙ v) := Submodule.finrank_mono hsub
          _ = 1 := finrank_span_singleton hv0
          _ ≤ 1 := le_rfl
      -- Build quotient coefficients b : ℕ → L of degree ≤ d such that f(x) = g(ψ(x))
      -- Specifically: b m = ∑ j ∈ Ico (m+1) (d+2), c j * (∏_{t=m+1}^{j-1} σ^t(lam))?
      -- Even simpler: define b recursively from top down: b (d+1) = 0, b m = c (m+1) + σ^m(lam) * ...
      -- Wait: check g(σ(x) - lam * x) = ∑_{m=0}^{d} b m * σ^m(σ(x) - lam * x)
      --   = ∑_{m=0}^{d} b m * σ^{m+1}(x) - ∑_{m=0}^{d} b m * σ^m(lam) * σ^m(x)
      --   = b d * σ^{d+1}(x) + ∑_{m=1}^{d} (b (m-1) - b m * σ^m(lam)) * σ^m(x) - b 0 * lam * x!
      -- So set recursively from m = d down to 0:
      --   b d = c (d+1)
      --   b (m-1) = c m + b m * σ^m(lam)
      -- Then f(x) - g(ψ(x)) = (c 0 + b 0 * lam) * x!
      -- Evaluating at x = v gives 0 = f(v) - g(0) = (c 0 + b 0 * lam) * v, so c 0 + b 0 * lam = 0!
      let bRev : ℕ → L := Nat.rec (c (d + 1)) (fun t prev =>
        c (d - t) + prev * frobPow (Fintype.card K) n ((s * (d - t) : ℕ) : ℤ) lam)
      let b : ℕ → L := fun m => if m ≤ d then bRev (d - m) else 0
      have hbd : b d = c (d + 1) := by simp [b, bRev]
      have hbstep : ∀ m < d, b m = c (m + 1) + b (m + 1) *
          frobPow (Fintype.card K) n ((s * (m + 1) : ℕ) : ℤ) lam := by
        intro m hm
        have h1 : d - m = (d - (m + 1)) + 1 := by omega
        have h2 : d - (d - (m + 1)) = m + 1 := by omega
        simp only [b, Nat.le_of_lt hm, ↓reduceIte, Nat.succ_le_of_lt hm, h1, bRev, h2]
      let g : ZMod n → L := fun j => ∑ m ∈ Finset.range (d + 1),
        if j = ((s * m : ℕ) : ZMod n) then b m else 0
      have heval_g : ∀ y : L, evalLinPoly K L g y =
          ∑ m ∈ Finset.range (d + 1), b m * frobPow (Fintype.card K) n ((s * m : ℕ) : ℤ) y := by
        intro y
        simp only [evalLinPoly, LinearMap.coe_mk, AddHom.coe_mk, g, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.sum_eq_single ((s * m : ℕ) : ZMod n)]
        · rw [if_pos rfl, pow_q_pow_eq_frobPow K L hn]
          congr 1
          apply frobPow_zmod_eq
          simp
        · intro j _ hj; rw [if_neg hj, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hcomp_fg : ∀ x : L, evalLinPoly K L f x - evalLinPoly K L g (ψ x) = (c 0 + b 0 * lam) * x := by
        intro x
        rw [heval_f, heval_g]
        have hψexpand : ∀ m ∈ Finset.range (d + 1),
            b m * frobPow (Fintype.card K) n ((s * m : ℕ) : ℤ) (ψ x) =
              b m * frobPow (Fintype.card K) n ((s * (m + 1) : ℕ) : ℤ) x -
              b m * frobPow (Fintype.card K) n ((s * m : ℕ) : ℤ) lam *
                frobPow (Fintype.card K) n ((s * m : ℕ) : ℤ) x := by
          intro m _
          change b m * frobPow (Fintype.card K) n ((s * m : ℕ) : ℤ) (σ x - lam * x) = _
          rw [sub_eq_add_neg, frobPow_map_add K L hn, frobPow_map_neg K L hn, frobPow_map_mul,
            ← sub_eq_add_neg, mul_sub]
          have hadd : frobPow (Fintype.card K) n ((s * m : ℕ) : ℤ) (σ x) =
              frobPow (Fintype.card K) n ((s * (m + 1) : ℕ) : ℤ) x := by
            simp only [σ, ← frobPow_add K L hn]
            have hexp : ((s * m : ℕ) : ℤ) + (s : ℤ) = ((s * (m + 1) : ℕ) : ℤ) := by push_cast; ring
            rw [hexp]
          rw [hadd, mul_assoc]
        rw [Finset.sum_congr rfl hψexpand, Finset.sum_sub_distrib]
        -- Reindex ∑_{m=0}^d b_m σ^{m+1}(x) as ∑_{i=1}^{d+1} b_{i-1} σ^i(x)
        have hshift : (∑ m ∈ Finset.range (d + 1),
            b m * frobPow (Fintype.card K) n ((s * (m + 1) : ℕ) : ℤ) x) =
            (∑ m ∈ Finset.range d, b m * frobPow (Fintype.card K) n ((s * (m + 1) : ℕ) : ℤ) x) +
            c (d + 1) * frobPow (Fintype.card K) n ((s * (d + 1) : ℕ) : ℤ) x := by
          rw [Finset.sum_range_succ, hbd]
        have hf_split : (∑ i ∈ Finset.range (d + 2),
            c i * frobPow (Fintype.card K) n ((s * i : ℕ) : ℤ) x) =
            c 0 * x +
            (∑ m ∈ Finset.range d, c (m + 1) * frobPow (Fintype.card K) n ((s * (m + 1) : ℕ) : ℤ) x) +
            c (d + 1) * frobPow (Fintype.card K) n ((s * (d + 1) : ℕ) : ℤ) x := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ']
          simp [frobPow_zero, add_comm]
        have hlam_split : (∑ m ∈ Finset.range (d + 1),
            b m * frobPow (Fintype.card K) n ((s * m : ℕ) : ℤ) lam *
              frobPow (Fintype.card K) n ((s * m : ℕ) : ℤ) x) =
            b 0 * lam * x +
            ∑ m ∈ Finset.range d, b (m + 1) * frobPow (Fintype.card K) n ((s * (m + 1) : ℕ) : ℤ) lam *
              frobPow (Fintype.card K) n ((s * (m + 1) : ℕ) : ℤ) x := by
          rw [Finset.sum_range_succ']
          simp [frobPow_zero, add_comm]
        rw [hf_split, hshift, hlam_split]
        have hmid : (∑ m ∈ Finset.range d,
            b m * frobPow (Fintype.card K) n ((s * (m + 1) : ℕ) : ℤ) x) -
            (∑ m ∈ Finset.range d,
              b (m + 1) * frobPow (Fintype.card K) n ((s * (m + 1) : ℕ) : ℤ) lam *
                frobPow (Fintype.card K) n ((s * (m + 1) : ℕ) : ℤ) x) =
            ∑ m ∈ Finset.range d,
              c (m + 1) * frobPow (Fintype.card K) n ((s * (m + 1) : ℕ) : ℤ) x := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro m hm
          rw [hbstep m (Finset.mem_range.1 hm)]
          ring
        linear_combination -hmid
      have hrem0 : c 0 + b 0 * lam = 0 := by
        have hvψ : ψ v = 0 := by
          change σ v - σ v * v⁻¹ * v = 0
          rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one, sub_self]
        have hfv : evalLinPoly K L f v = 0 := hv_mem
        have h0 := hcomp_fg v
        rw [hfv, hvψ, map_zero, sub_self] at h0
        exact (mul_eq_zero.1 h0.symm).resolve_right hv0
      have hfactor : ∀ x : L, evalLinPoly K L f x = evalLinPoly K L g (ψ x) := by
        intro x
        have h0 := hcomp_fg x
        rw [hrem0, zero_mul] at h0
        exact sub_eq_zero.1 h0
      have hb_ne : ∃ m ≤ d, b m ≠ 0 := by
        by_contra hall
        push_neg at hall
        have hc0 : ∀ i ≤ d + 1, c i = 0 := by
          intro i hi
          cases i with
          | zero =>
            have hb0 := hall 0 (Nat.zero_le d)
            rw [hb0, zero_mul, add_zero] at hrem0
            exact hrem0
          | succ m =>
            by_cases hmd : m = d
            · rw [hmd, ← hbd]; exact hall d le_rfl
            · have hlt : m < d := by omega
              have hstep := hbstep m hlt
              rw [hall m (Nat.le_of_lt hlt), hall (m + 1) (by omega), zero_mul, add_zero] at hstep
              exact hstep.symm
        rcases hne with ⟨i, hi, hci⟩
        exact hci (hc0 i hi)
      have hker_g : Module.finrank K (LinearMap.ker (evalLinPoly K L g)) ≤ d :=
        ih b (by omega) hb_ne
      -- Restrict ψ to ker f → ker g
      let ψRes : LinearMap.ker (evalLinPoly K L f) →ₗ[K] LinearMap.ker (evalLinPoly K L g) :=
        { toFun := fun x => ⟨ψ x.1, by rw [LinearMap.mem_ker, ← hfactor]; exact x.2⟩
          map_add' := fun x y => by ext; exact map_add ψ x.1 y.1
          map_smul' := fun a x => by ext; exact map_smul ψ a x.1 }
      have hrn := LinearMap.finrank_range_add_finrank_ker ψRes
      have hr1 : Module.finrank K (LinearMap.range ψRes) ≤
          Module.finrank K (LinearMap.ker (evalLinPoly K L g)) :=
        Submodule.finrank_le _
      have hr2 : Module.finrank K (LinearMap.ker ψRes) ≤ Module.finrank K (LinearMap.ker ψ) := by
        let incl : LinearMap.ker ψRes →ₗ[K] LinearMap.ker ψ :=
          { toFun := fun x => ⟨x.1.1, by
              have h1 := x.2
              rw [LinearMap.mem_ker] at h1 ⊢
              exact congrArg Subtype.val h1⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hincl : Function.Injective incl := fun x y h => by
          apply Subtype.ext; apply Subtype.ext; exact congrArg (fun z : LinearMap.ker ψ => z.1) h
        exact LinearMap.finrank_le_finrank_of_injective hincl
      change Module.finrank K (LinearMap.ker (evalLinPoly K L f)) ≤ d + 1
      omega

lemma exists_monic_vanishing_sigma_poly (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {n s : ℕ} [NeZero n] (hn : Module.finrank K L = n) (hcop : Nat.Coprime n s) :
    ∀ (m : ℕ) (v : Fin m → L), m < n → LinearIndependent K v →
      ∃ (c : ℕ → L) (W : L), W ≠ 0 ∧ c m = 1 ∧
        c 0 = (-1 : L) ^ m * (frobPow (Fintype.card K) n (s : ℤ) W * W⁻¹) ∧
        ∀ i : Fin m,
          ∑ j ∈ Finset.range (m + 1),
            c j * frobPow (Fintype.card K) n ((s * j : ℕ) : ℤ) (v i) = 0 := by
  intro m
  induction m with
  | zero =>
    intro v _ _
    refine ⟨fun j => if j = 0 then 1 else 0, 1, one_ne_zero, by simp, ?_, fun i => Fin.elim0 i⟩
    simp [frobPow_map_one]
  | succ m ih =>
    intro v hm hli
    let σ : L → L := frobPow (Fintype.card K) n (s : ℤ)
    let v' : Fin m → L := fun i => v i.castSucc
    have hli' : LinearIndependent K v' := hli.comp Fin.castSucc (Fin.castSucc_injective m)
    obtain ⟨c', W', hW'0, hc'm, hc'0, hvan'⟩ := ih v' (by omega) hli'
    -- Evaluate P'(x) = ∑_{j=0}^m c'_j σ^j(x) at v_m
    let P' : ZMod n → L := fun l => ∑ j ∈ Finset.range (m + 1),
      if l = ((s * j : ℕ) : ZMod n) then c' j else 0
    have hevalP' : ∀ x : L, evalLinPoly K L P' x =
        ∑ j ∈ Finset.range (m + 1), c' j * frobPow (Fintype.card K) n ((s * j : ℕ) : ℤ) x := by
      intro x
      simp only [evalLinPoly, LinearMap.coe_mk, AddHom.coe_mk, P', Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single ((s * j : ℕ) : ZMod n)]
      · rw [if_pos rfl, pow_q_pow_eq_frobPow K L hn]
        congr 1
        apply frobPow_zmod_eq
        simp
      · intro l _ hl; rw [if_neg hl, zero_mul]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    let w : L := evalLinPoly K L P' (v (Fin.last m))
    have hw0 : w ≠ 0 := by
      intro hwz
      have hsub : Submodule.span K (Set.range v) ≤ LinearMap.ker (evalLinPoly K L P') := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        refine Fin.lastCases ?_ ?_ i
        · exact hwz
        · intro j; rw [hevalP']; exact hvan' j
      have hdim_span : Module.finrank K (Submodule.span K (Set.range v)) = m + 1 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hle_ker : m + 1 ≤ Module.finrank K (LinearMap.ker (evalLinPoly K L P')) := by
        rw [← hdim_span]; exact Submodule.finrank_mono hsub
      have hker_le : Module.finrank K (LinearMap.ker (evalLinPoly K L P')) ≤ m :=
        sigma_poly_ker_le K L hn hcop m c' (by omega) ⟨m, le_rfl, by rw [hc'm]; exact one_ne_zero⟩
      omega
    let lam : L := σ w * w⁻¹
    -- P(x) = σ(P'(x)) - lam * P'(x) = ∑_{j=0}^{m+1} c_j σ^j(x)
    -- where c_0 = -lam * c'_0, c_j = σ(c'_{j-1}) - lam * c'_j (1 ≤ j ≤ m), c_{m+1} = σ(c'_m) = 1
    let c : ℕ → L := fun j =>
      if j = 0 then -lam * c' 0
      else if j ≤ m then σ (c' (j - 1)) - lam * c' j
      else if j = m + 1 then σ (c' m)
      else 0
    refine ⟨c, w * W', mul_ne_zero hw0 hW'0, ?_, ?_, ?_⟩
    · have h1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have h2 : ¬ m + 1 ≤ m := by omega
      simp [c, h1, h2, hc'm, σ, frobPow_map_one]
    · simp only [c, ↓reduceIte, hc'0, lam, σ, frobPow_map_mul, mul_inv, pow_succ]
      ring
    · intro i
      have hexpand : ∑ j ∈ Finset.range (m + 2),
          c j * frobPow (Fintype.card K) n ((s * j : ℕ) : ℤ) (v i) =
          σ (evalLinPoly K L P' (v i)) - lam * evalLinPoly K L P' (v i) := by
        rw [hevalP']
        have hσsum : σ (∑ j ∈ Finset.range (m + 1),
            c' j * frobPow (Fintype.card K) n ((s * j : ℕ) : ℤ) (v i)) =
            ∑ j ∈ Finset.range (m + 1),
              σ (c' j) * frobPow (Fintype.card K) n ((s * (j + 1) : ℕ) : ℤ) (v i) := by
          have hm1 : ∀ (S : Finset ℕ) (F : ℕ → L), σ (∑ j ∈ S, F j) = ∑ j ∈ S, σ (F j) := by
            intro S F
            induction S using Finset.cons_induction with
            | empty => simp [σ, frobPow_map_zero K L hn]
            | cons a s ha ihS =>
              rw [Finset.sum_cons, Finset.sum_cons]
              dsimp only [σ] at ihS ⊢
              rw [frobPow_map_add K L hn, ihS]
          rw [hm1]
          apply Finset.sum_congr rfl
          intro j _
          simp only [σ, frobPow_map_mul, ← frobPow_add K L hn]
          congr 2; push_cast; ring
        rw [hσsum, Finset.mul_sum]
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hmid_c : ∑ j ∈ Finset.range m,
            c (j + 1) * frobPow (Fintype.card K) n ((s * (j + 1) : ℕ) : ℤ) (v i) =
            (∑ j ∈ Finset.range m,
              σ (c' j) * frobPow (Fintype.card K) n ((s * (j + 1) : ℕ) : ℤ) (v i)) -
            (∑ j ∈ Finset.range m,
              lam * (c' (j + 1) * frobPow (Fintype.card K) n ((s * (j + 1) : ℕ) : ℤ) (v i))) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          have hjm : j + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
          have hne0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
          simp only [c, hne0, ↓reduceIte, hjm, Nat.add_sub_cancel]
          ring
        have htop_c : c (m + 1) = σ (c' m) := by
          have h1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
          have h2 : ¬ m + 1 ≤ m := by omega
          simp [c, h1, h2]
        have hbot_c : c 0 = -lam * c' 0 := by simp [c]
        rw [hmid_c, htop_c, hbot_c]
        conv_rhs =>
          rw [Finset.sum_range_succ (f := fun j => σ (c' j) * frobPow (Fintype.card K) n ((s * (j + 1) : ℕ) : ℤ) (v i))]
          rw [Finset.sum_range_succ' (f := fun j => lam * (c' j * frobPow (Fintype.card K) n ((s * j : ℕ) : ℤ) (v i)))]
        simp only [Nat.mul_zero, Nat.cast_zero, frobPow_zero]
        ring
      rw [hexpand]
      refine Fin.lastCases ?_ ?_ i
      · change σ w - (σ w * w⁻¹) * w = 0
        rw [mul_assoc, inv_mul_cancel₀ hw0, mul_one, sub_self]
      · intro j
        have h0 : evalLinPoly K L P' (v j.castSucc) = 0 := by rw [hevalP']; exact hvan' j
        rw [h0, mul_zero, sub_zero]
        exact frobPow_map_zero K L hn (s : ℤ)

lemma normPow_eq_of_coprime (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n s : ℕ} [NeZero n] (hn : Module.finrank K L = n) (hcop : Nat.Coprime n s) (η : L) :
    normPow (Fintype.card K) s n η = normPow (Fintype.card K) 1 n η := by
  unfold normPow
  simp_rw [pow_q_pow_eq_frobPow K L hn, one_mul]
  refine Finset.prod_bij (fun j _ => ((s * j : ℕ) : ZMod n).val)
    (fun j _ => Finset.mem_range.2 (ZMod.val_lt _))
    (fun a ha b hb hab => ?_)
    (fun k hk => ?_)
    (fun j _ => ?_)
  · have hcast : ((s * a : ℕ) : ZMod n) = ((s * b : ℕ) : ZMod n) := ZMod.val_injective n hab
    push_cast at hcast
    let u := ZMod.unitOfCoprime s hcop.symm
    have hmul : (u : ZMod n) * (a : ZMod n) = (u : ZMod n) * (b : ZMod n) := hcast
    have hab' : (a : ZMod n) = (b : ZMod n) := by
      have := congrArg (fun z : ZMod n => (u⁻¹ : (ZMod n)ˣ).val * z) hmul
      simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using this
    have hval := congrArg ZMod.val hab'
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.1 ha),
      ZMod.val_natCast_of_lt (Finset.mem_range.1 hb)] at hval
  · let u := ZMod.unitOfCoprime s hcop.symm
    let j : ℕ := ((u⁻¹ : (ZMod n)ˣ).val * (k : ZMod n)).val
    refine ⟨j, Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
    have h1 : ((s * j : ℕ) : ZMod n) = (k : ZMod n) := by
      push_cast
      change (u : ZMod n) * ((u⁻¹ : (ZMod n)ˣ).val * (k : ZMod n)).val = (k : ZMod n)
      rw [ZMod.natCast_zmod_val, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    rw [h1, ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)]
  · apply frobPow_zmod_eq
    simp [ZMod.natCast_zmod_val]

lemma normPow_one_mul (q n : ℕ) {L : Type*} [CommMonoid L] (x y : L) :
    normPow q 1 n (x * y) = normPow q 1 n x * normPow q 1 n y := by
  unfold normPow
  simp_rw [mul_pow, Finset.prod_mul_distrib]

lemma normPow_one_frobPow (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (m : ℤ) (x : L) :
    normPow (Fintype.card K) 1 n (frobPow (Fintype.card K) n m x) =
      normPow (Fintype.card K) 1 n x := by
  unfold normPow
  simp_rw [one_mul, pow_q_pow_eq_frobPow K L hn, ← frobPow_add K L hn]
  refine Finset.prod_bij (fun r _ => ((r : ZMod n) + (m : ZMod n)).val)
    (fun r _ => Finset.mem_range.2 (ZMod.val_lt _))
    (fun a ha b hb hab => ?_)
    (fun k hk => ⟨(((k : ZMod n) - (m : ZMod n)).val), Finset.mem_range.2 (ZMod.val_lt _), ?_⟩)
    (fun r _ => ?_)
  · have hcast : (a : ZMod n) + (m : ZMod n) = (b : ZMod n) + (m : ZMod n) := ZMod.val_injective n hab
    have hab' : (a : ZMod n) = (b : ZMod n) := add_right_cancel hcast
    have hval := congrArg ZMod.val hab'
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.1 ha),
      ZMod.val_natCast_of_lt (Finset.mem_range.1 hb)] at hval
  · simp [ZMod.natCast_zmod_val, ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)]
  · apply frobPow_zmod_eq
    push_cast
    rw [ZMod.natCast_zmod_val]

lemma normPow_one_neg_one (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (k : ℕ) :
    normPow (Fintype.card K) 1 n ((-1 : L) ^ k) = (-1 : L) ^ (n * k) := by
  unfold normPow
  by_cases hchar : (-1 : L) = 1
  · simp [hchar]
  · -- q = Fintype.card K is odd since -1 ≠ 1 (char ≠ 2)
    have hodd : Odd (Fintype.card K) := by
      have h2ne : (2 : L) ≠ 0 := by
        intro h2
        apply hchar
        have : (1 : L) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
        exact eq_of_sub_eq_zero (by linear_combination -this)
      have h2K : (2 : K) ≠ 0 := fun h => h2ne (by rw [← map_ofNat (algebraMap K L) 2, h, map_zero])
      obtain ⟨p, hcharp, e, hp, hq⟩ := FiniteField.card' K
      have hp2 : p ≠ 2 := by
        intro hp2
        subst hp2
        have hchar2 : CharP K 2 := hcharp
        exact h2K (CharP.cast_eq_zero K 2)
      have hpodd : Odd p := hp.odd_of_ne_two hp2
      rw [hq]
      exact hpodd.pow
    have hterm : ∀ j ∈ Finset.range n, ((-1 : L) ^ k) ^ ((Fintype.card K) ^ (1 * j)) = (-1 : L) ^ k := by
      intro j _
      rw [← pow_mul, mul_comm, pow_mul]
      have hoddj : Odd ((Fintype.card K) ^ (1 * j)) := hodd.pow
      rw [hoddj.neg_one_pow]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]

lemma gtgPoly_apply_of_lt (q n k s : ℕ) [NeZero n] (h : ℤ) {L : Type*} [Field L] (η : L)
    (a : Fin k → L) (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime n s) :
    (∀ i : Fin k, gtgPoly q n k s h η a ((s * i.1 : ℕ) : ZMod n) = a i) ∧
    gtgPoly q n k s h η a ((s * k : ℕ) : ZMod n) = η * frobPow q n h (a ⟨0, hk⟩) ∧
    (∀ j : ZMod n, (∀ i : Fin k, j ≠ ((s * i.1 : ℕ) : ZMod n)) → j ≠ ((s * k : ℕ) : ZMod n) →
      gtgPoly q n k s h η a j = 0) := by
  let u := ZMod.unitOfCoprime s hcop.symm
  have hinj_si : ∀ i₁ i₂ : ℕ, i₁ < n → i₂ < n →
      ((s * i₁ : ℕ) : ZMod n) = ((s * i₂ : ℕ) : ZMod n) → i₁ = i₂ := by
    intro i₁ i₂ h1 h2 heq
    push_cast at heq
    have heq' : (i₁ : ZMod n) = (i₂ : ZMod n) := by
      have hmul : (u : ZMod n) * (i₁ : ZMod n) = (u : ZMod n) * (i₂ : ZMod n) := heq
      have h1 := congrArg (fun z : ZMod n => (u⁻¹ : (ZMod n)ˣ).val * z) hmul
      rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, one_mul] at h1
      exact h1
    have hv := congrArg ZMod.val heq'
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold gtgPoly
    have hne : ((s * i.1 : ℕ) : ZMod n) ≠ ((s * k : ℕ) : ZMod n) := fun heq =>
      (Nat.ne_of_lt i.2) (hinj_si i.1 k (lt_trans i.2 hkn) hkn heq)
    rw [if_neg hne, add_zero, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne' : ((s * i.1 : ℕ) : ZMod n) ≠ ((s * j.1 : ℕ) : ZMod n) := fun heq =>
        hji (Fin.ext (hinj_si i.1 j.1 (lt_trans i.2 hkn) (lt_trans j.2 hkn) heq).symm)
      rw [if_neg hne']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · unfold gtgPoly
    have hsum0 : (∑ i : Fin k, if ((s * k : ℕ) : ZMod n) = ((s * i.1 : ℕ) : ZMod n) then a i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hne : ((s * k : ℕ) : ZMod n) ≠ ((s * i.1 : ℕ) : ZMod n) := fun heq =>
        (Nat.ne_of_gt i.2) (hinj_si k i.1 hkn (lt_trans i.2 hkn) heq)
      rw [if_neg hne]
    rw [hsum0, zero_add, if_pos rfl, dif_pos hk]
  · intro j hj1 hj2
    unfold gtgPoly
    rw [if_neg hj2, add_zero]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (hj1 i)]

lemma gtgCode_isMRD (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n k s : ℕ} [NeZero n] (hn : Module.finrank K L = n) (hk : 0 < k) (hkn : k < n)
    (hcop : Nat.Coprime n s) (h : ℤ) (η : L)
    (hnorm : normPow (Fintype.card K) s n η ≠ (-1 : L) ^ (n * k)) :
    IsKLinearCode K L (gtgCode (Fintype.card K) n k s h η) ∧
    HasMinDist K L (gtgCode (Fintype.card K) n k s h η) (n - k + 1) ∧
    Nat.card (gtgCode (Fintype.card K) n k s h η) = (Fintype.card K) ^ (n * k) ∧
    IsMRDCode K L (gtgCode (Fintype.card K) n k s h η) := by
  classical
  let q := Fintype.card K
  let C := gtgCode q n k s h η
  -- K-linearity
  have hlin : IsKLinearCode K L C := by
    refine ⟨{
      carrier := C
      zero_mem' := ⟨0, by
        funext j; unfold gtgPoly; dsimp only [q]
        simp only [Pi.zero_apply, ite_self, Finset.sum_const_zero, zero_add]
        by_cases hj : j = ((s * k : ℕ) : ZMod n)
        · rw [if_pos hj, dif_pos hk, frobPow_map_zero K L hn, mul_zero]
        · rw [if_neg hj]⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        refine ⟨a + b, ?_⟩
        funext j
        dsimp only [q]
        simp only [gtgPoly, Pi.add_apply, frobPow_map_add K L hn, mul_add]
        have hsum : (∑ i : Fin k, if j = ((s * i.1 : ℕ) : ZMod n) then a i + b i else 0) =
            (∑ i : Fin k, if j = ((s * i.1 : ℕ) : ZMod n) then a i else 0) +
            (∑ i : Fin k, if j = ((s * i.1 : ℕ) : ZMod n) then b i else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
        rw [hsum]
        split_ifs <;> ring
      smul_mem' := by
        rintro c _ ⟨a, rfl⟩
        refine ⟨c • a, ?_⟩
        funext j
        dsimp only [q]
        simp only [gtgPoly, Pi.smul_apply, frobPow_map_smul K L hn, mul_smul_comm, smul_add,
          Finset.smul_sum]
        congr 1
        · apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp [smul_zero]
        · split_ifs <;> simp only [smul_zero, mul_smul_comm] }, rfl⟩
  -- Injectivity of gtgPoly => cardinality = q^(n*k)
  have hinj_gtg : Function.Injective (gtgPoly q n k s h η) := by
    intro a b hab
    funext i
    have h1 := congrFun hab ((s * i.1 : ℕ) : ZMod n)
    rw [(gtgPoly_apply_of_lt q n k s h η a hk hkn hcop).1 i,
      (gtgPoly_apply_of_lt q n k s h η b hk hkn hcop).1 i] at h1
    exact h1
  have hcard : Nat.card C = q ^ (n * k) := by
    rw [Nat.card_eq_fintype_card]
    have h1 : Nat.card C = Nat.card (Fin k → L) :=
      Nat.card_congr (Equiv.ofInjective (gtgPoly q n k s h η) hinj_gtg).symm
    rw [← Nat.card_eq_fintype_card, h1, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin, card_L_eq_pow K L, hn, ← pow_mul]
  -- Every nonzero element of C has ker dim ≤ k - 1 (hence rank ≥ n - k + 1)
  have hker_lt : ∀ a : Fin k → L, a ≠ 0 →
      Module.finrank K (LinearMap.ker (evalLinPoly K L (gtgPoly q n k s h η a))) < k := by
    intro a ha
    let f := gtgPoly q n k s h η a
    let coeff_f : ℕ → L := fun j =>
      if hj : j < k then a ⟨j, hj⟩
      else if j = k then η * frobPow q n h (a ⟨0, hk⟩)
      else 0
    have hf_eq : f = fun l => ∑ j ∈ Finset.range (k + 1),
        if l = ((s * j : ℕ) : ZMod n) then coeff_f j else 0 := by
      funext l
      unfold f gtgPoly
      rw [Finset.sum_range_succ, Finset.sum_range]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        simp [coeff_f, i.2]
      · simp [coeff_f, hk]
    by_cases ha0 : a ⟨0, hk⟩ = 0 ∨ η = 0
    · -- Top term at j = k is 0, so f has σ-degree ≤ k - 1!
      have htop0 : coeff_f k = 0 := by
        simp only [coeff_f, lt_irrefl, ↓reduceDIte, ↓reduceIte]
        rcases ha0 with h0 | h0
        · rw [h0, frobPow_map_zero K L hn, mul_zero]
        · rw [h0, zero_mul]
      have hf_eq' : f = fun l => ∑ j ∈ Finset.range ((k - 1) + 1),
          if l = ((s * j : ℕ) : ZMod n) then coeff_f j else 0 := by
        rw [hf_eq]
        funext l
        have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel hk
        rw [Finset.sum_range_succ, htop0, ite_self, add_zero, hk1]
      have hne_c : ∃ j ≤ k - 1, coeff_f j ≠ 0 := by
        have hex : ∃ i : Fin k, a i ≠ 0 := by
          by_contra hall; push_neg at hall; exact ha (funext hall)
        rcases hex with ⟨i, hi⟩
        exact ⟨i.1, Nat.le_sub_one_of_lt i.2, by simp [coeff_f, i.2, hi]⟩
      have hle := sigma_poly_ker_le K L hn hcop (k - 1) coeff_f (by omega) hne_c
      change Module.finrank K (LinearMap.ker (evalLinPoly K L f)) < k
      rw [← hf_eq'] at hle
      omega
    · push_neg at ha0
      rcases ha0 with ⟨ha0_ne, hη_ne⟩
      -- Suppose dim ker f ≥ k; then ker f contains k linearly independent elements
      by_contra hge
      push_neg at hge
      let bKer := Module.finBasis K (LinearMap.ker (evalLinPoly K L f))
      let v : Fin k → L := fun i => (bKer ⟨i.1, lt_of_lt_of_le i.2 hge⟩ : L)
      have hli_v : LinearIndependent K v := by
        have h1 : LinearIndependent K (fun i : Fin k => bKer ⟨i.1, lt_of_lt_of_le i.2 hge⟩) :=
          bKer.linearIndependent.comp _ (fun x y h => Fin.ext (by simpa using congrArg Fin.val h))
        exact h1.map' (LinearMap.ker (evalLinPoly K L f)).subtype (Submodule.ker_subtype _)
      obtain ⟨c, W, hW0, hcm, hc0, hvan⟩ := exists_monic_vanishing_sigma_poly K L hn hcop k v hkn hli_v
      -- Compare f with (η * frobPow q n h (a 0)) * P_c
      let lead : L := η * frobPow q n h (a ⟨0, hk⟩)
      let diff_c : ℕ → L := fun j => coeff_f j - lead * c j
      let diff_f : ZMod n → L := fun l => ∑ j ∈ Finset.range ((k - 1) + 1),
        if l = ((s * j : ℕ) : ZMod n) then diff_c j else 0
      have hdiff_van : ∀ i : Fin k, evalLinPoly K L diff_f (v i) = 0 := by
        intro i
        have heval_d : evalLinPoly K L diff_f (v i) =
            ∑ j ∈ Finset.range k, diff_c j * frobPow q n ((s * j : ℕ) : ℤ) (v i) := by
          have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel hk
          simp only [evalLinPoly, LinearMap.coe_mk, AddHom.coe_mk, diff_f, hk1, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_eq_single ((s * j : ℕ) : ZMod n)]
          · rw [if_pos rfl, pow_q_pow_eq_frobPow K L hn]
            congr 1
            apply frobPow_zmod_eq
            simp
          · intro l _ hl; rw [if_neg hl, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have heval_f_vi : ∑ j ∈ Finset.range (k + 1),
            coeff_f j * frobPow q n ((s * j : ℕ) : ℤ) (v i) = 0 := by
          have hfv : evalLinPoly K L f (v i) = 0 := (bKer ⟨i.1, lt_of_lt_of_le i.2 hge⟩).2
          rw [hf_eq] at hfv
          simp only [evalLinPoly, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul] at hfv
          rw [Finset.sum_comm] at hfv
          rw [← hfv]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_eq_single ((s * j : ℕ) : ZMod n)]
          · rw [if_pos rfl, pow_q_pow_eq_frobPow K L hn]
            congr 1
            apply frobPow_zmod_eq
            simp
          · intro l _ hl; rw [if_neg hl, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have htop_diff : diff_c k = 0 := by
          simp [diff_c, coeff_f, hcm, lead]
        rw [heval_d]
        have hsum_eq : ∑ j ∈ Finset.range (k + 1),
            diff_c j * frobPow q n ((s * j : ℕ) : ℤ) (v i) = 0 := by
          simp only [diff_c, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          rw [heval_f_vi, hvan i, mul_zero, sub_zero]
        rw [Finset.sum_range_succ, htop_diff, zero_mul, add_zero] at hsum_eq
        exact hsum_eq
      -- Since diff_f vanishes on k linearly independent vectors and has σ-degree ≤ k - 1, diff_c j = 0 for all j < k!
      have hdiff0 : diff_c 0 = 0 := by
        by_contra hne0
        have hker_le : Module.finrank K (LinearMap.ker (evalLinPoly K L diff_f)) ≤ k - 1 :=
          sigma_poly_ker_le K L hn hcop (k - 1) diff_c (by omega) ⟨0, Nat.zero_le _, hne0⟩
        have hsub : Submodule.span K (Set.range v) ≤ LinearMap.ker (evalLinPoly K L diff_f) := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact hdiff_van i
        have hdim_span : Module.finrank K (Submodule.span K (Set.range v)) = k := by
          rw [finrank_span_eq_card hli_v, Fintype.card_fin]
        have hle := Submodule.finrank_mono hsub
        rw [hdim_span] at hle
        omega
      -- From diff_c 0 = 0: a 0 = η * frobPow q n h (a 0) * (-1)^k * (σ W / W)
      have ha0_eq : a ⟨0, hk⟩ = η * frobPow q n h (a ⟨0, hk⟩) *
          ((-1 : L) ^ k * (frobPow q n (s : ℤ) W * W⁻¹)) := by
        have h0 := sub_eq_zero.1 hdiff0
        simpa only [coeff_f, hk, ↓reduceDIte, lead, hc0] using h0
      -- Take normPow q 1 n of both sides!
      have hnorm_eq := congrArg (normPow q 1 n) ha0_eq
      rw [normPow_one_mul, normPow_one_mul, normPow_one_mul, normPow_one_mul,
        normPow_one_frobPow K L hn, normPow_one_neg_one K L k,
        normPow_one_frobPow K L hn] at hnorm_eq
      have hW_inv : normPow q 1 n W * normPow q 1 n W⁻¹ = 1 := by
        rw [← normPow_one_mul, mul_inv_cancel₀ hW0]
        unfold normPow; simp
      have ha0_norm_ne : normPow q 1 n (a ⟨0, hk⟩) ≠ 0 := by
        unfold normPow
        exact Finset.prod_ne_zero_iff.2 (fun _ _ => pow_ne_zero _ ha0_ne)
      have hprod : normPow q 1 n (a ⟨0, hk⟩) * 1 =
          normPow q 1 n (a ⟨0, hk⟩) * (normPow q 1 n η * (-1 : L) ^ (n * k)) := by
        calc normPow q 1 n (a ⟨0, hk⟩) * 1 = normPow q 1 n (a ⟨0, hk⟩) := mul_one _
          _ = normPow q 1 n η * normPow q 1 n (a ⟨0, hk⟩) *
                ((-1 : L) ^ (n * k) * (normPow q 1 n W * normPow q 1 n W⁻¹)) := hnorm_eq
          _ = normPow q 1 n (a ⟨0, hk⟩) * (normPow q 1 n η * (-1 : L) ^ (n * k)) := by
                rw [hW_inv, mul_one]; ring
      have hη_prod : normPow q 1 n η * (-1 : L) ^ (n * k) = 1 :=
        (mul_left_cancel₀ ha0_norm_ne hprod).symm
      have hη_eq : normPow q 1 n η = (-1 : L) ^ (n * k) := by
        have hsq : (-1 : L) ^ (n * k) * (-1 : L) ^ (n * k) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc normPow q 1 n η = (normPow q 1 n η * (-1 : L) ^ (n * k)) * (-1 : L) ^ (n * k) := by
              rw [mul_assoc, hsq, mul_one]
          _ = (-1 : L) ^ (n * k) := by rw [hη_prod, one_mul]
      rw [normPow_eq_of_coprime K L hn hcop] at hnorm
      exact hnorm hη_eq
  -- Every distinct pair in C has rank ≥ n - k + 1
  have hge_d : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → n - k + 1 ≤ linPolyRank K L (f - g) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    have hab : a - b ≠ 0 := fun h => hne (by rw [sub_eq_zero.1 h])
    have hsub : gtgPoly q n k s h η a - gtgPoly q n k s h η b = gtgPoly q n k s h η (a - b) := by
      rcases hlin with ⟨V, hV⟩
      have haV : gtgPoly q n k s h η a ∈ V := by rw [← SetLike.mem_coe, hV]; exact ⟨a, rfl⟩
      have hbV : gtgPoly q n k s h η b ∈ V := by rw [← SetLike.mem_coe, hV]; exact ⟨b, rfl⟩
      have hdiff : gtgPoly q n k s h η a - gtgPoly q n k s h η b ∈ C := by
        rw [← hV]; exact V.sub_mem haV hbV
      rcases hdiff with ⟨c, hc⟩
      have hcab : c = a - b := by
        funext i
        have h1 := congrFun hc ((s * i.1 : ℕ) : ZMod n)
        simp only [Pi.sub_apply] at h1 ⊢
        rw [(gtgPoly_apply_of_lt q n k s h η c hk hkn hcop).1 i,
          (gtgPoly_apply_of_lt q n k s h η a hk hkn hcop).1 i,
          (gtgPoly_apply_of_lt q n k s h η b hk hkn hcop).1 i] at h1
        exact h1
      rw [← hc, hcab]
    rw [hsub]
    have hker := hker_lt (a - b) hab
    have hsum := linPolyRank_add_ker K L hn (gtgPoly q n k s h η (a - b))
    omega
  -- Existence of distinct pair
  have hne_pair : ∃ f ∈ C, ∃ g ∈ C, f ≠ g := by
    refine ⟨gtgPoly q n k s h η 0, ⟨0, rfl⟩, gtgPoly q n k s h η (fun _ => 1), ⟨fun _ => 1, rfl⟩, ?_⟩
    intro heq
    have h01 := congrFun (hinj_gtg heq) ⟨0, hk⟩
    exact zero_ne_one h01
  -- Some pair attains rank = n - k + 1 (otherwise minimum distance ≥ n - k + 2, violating Singleton bound!)
  have hattain : ∃ f ∈ C, ∃ g ∈ C, f ≠ g ∧ linPolyRank K L (f - g) = n - k + 1 := by
    by_contra hno
    push_neg at hno
    have hge2 : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → n - k + 2 ≤ linPolyRank K L (f - g) := by
      intro f hf g hg hfg
      have h1 := hge_d f hf g hg hfg
      have h2 := hno f hf g hg hfg
      omega
    by_cases hle2 : n - k + 2 ≤ n
    · have hsb := singleton_bound_linPoly K L hn C (n - k + 2) (by omega) hle2 hge2
      rw [hcard] at hsb
      have hexp : n * (n - (n - k + 2) + 1) < n * k := by
        have h1 : n - (n - k + 2) + 1 = k - 1 := by omega
        rw [h1]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (NeZero.pos n)
      have hq : 1 < q := Fintype.one_lt_card
      have hlt := Nat.pow_lt_pow_right hq hexp
      exact absurd hsb (not_le_of_gt hlt)
    · -- n - k + 2 > n means k = 1, so n - k + 1 = n, and every rank ≤ n!
      rcases hne_pair with ⟨f, hf, g, hg, hfg⟩
      have h1 := hge_d f hf g hg hfg
      have h2 : linPolyRank K L (f - g) ≤ n := by
        have := linPolyRank_add_ker K L hn (f - g); omega
      exact hno f hf g hg hfg (by omega)
  have hmindist : HasMinDist K L C (n - k + 1) := ⟨hne_pair, hge_d, hattain⟩
  have hmrd : IsMRDCode K L C := by
    refine ⟨n - k + 1, by omega, by omega, hmindist, ?_⟩
    rw [hcard]
    have h1 : n - (n - k + 1) + 1 = k := by omega
    rw [h1]
  exact ⟨hlin, hmindist, hcard, hmrd⟩

-- ============================================================================
-- Claim 2: Theorem 3.2 (th:restriction — FALSE as printed, iff direction fails)
-- ============================================================================

def claim_2 : Prop :=
  ∀ (Fq Fqs Fqn Fqsn : Type)
    [Field Fq] [Fintype Fq] [Field Fqs] [Fintype Fqs]
    [Field Fqn] [Fintype Fqn] [Field Fqsn] [Fintype Fqsn]
    [Algebra Fq Fqs] [Algebra Fq Fqn] [Algebra Fq Fqsn]
    [Algebra Fqs Fqsn] [Algebra Fqn Fqsn]
    [IsScalarTower Fq Fqs Fqsn] [IsScalarTower Fq Fqn Fqsn]
    (s n k : ℕ) (hs : 0 < s) (hn : 0 < n) (hk : 0 < k),
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    Nat.Coprime n s → k < n →
    Module.finrank Fq Fqs = s → Module.finrank Fq Fqn = n → Module.finrank Fq Fqsn = s * n →
    ∀ (M : Set (ZMod n → Fqsn)),
      IsKLinearCode Fqs Fqsn M →
      HasMinDist Fqs Fqsn M (n - k + 1) →
      Nat.card M = (Fintype.card Fqs) ^ (n * k) →
      let Mtilde : Set (ZMod n → Fqn) := { g | embedQPolyToQsPoly s n g ∈ M }
      (IsKLinearCode Fq Fqn Mtilde ∧ IsMRDCode Fq Fqn Mtilde) ↔
        Nat.card Mtilde = (Fintype.card Fq) ^ (n * k)

theorem refute_claim_2 : ¬ claim_2 := by
  intro hclaim
  classical
  let Fq := ZMod 2
  let E := GaloisField 2 6
  haveI : Fintype E := Fintype.ofFinite E
  have hcharE : CharP E 2 := inferInstance
  have hadd2 : ∀ x y : E, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => add_pow_char x y 2
  have hadd4 : ∀ x y : E, (x + y) ^ 4 = x ^ 4 + y ^ 4 := fun x y => by
    calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
      _ = (x ^ 2 + y ^ 2) ^ 2 := by rw [hadd2]
      _ = (x ^ 2) ^ 2 + (y ^ 2) ^ 2 := hadd2 _ _
      _ = x ^ 4 + y ^ 4 := by ring
  have hadd8 : ∀ x y : E, (x + y) ^ 8 = x ^ 8 + y ^ 8 := fun x y => by
    calc (x + y) ^ 8 = ((x + y) ^ 4) ^ 2 := by ring
      _ = (x ^ 4 + y ^ 4) ^ 2 := by rw [hadd4]
      _ = (x ^ 4) ^ 2 + (y ^ 4) ^ 2 := hadd2 _ _
      _ = x ^ 8 + y ^ 8 := by ring
  have hneg : ∀ x : E, -x = x := fun x => CharTwo.neg_eq x
  -- IntermediateFields F4 = {x ∈ E | x^4 = x} and F8 = {x ∈ E | x^8 = x} over Fq = ZMod 2
  let F4 : IntermediateField Fq E :=
    { carrier := { x : E | x ^ 4 = x }
      mul_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq] at ha hb ⊢; rw [mul_pow, ha, hb]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq] at ha hb ⊢; rw [hadd4, ha, hb]
      zero_mem' := by simp
      inv_mem' := fun {a} ha => by simp only [Set.mem_setOf_eq] at ha ⊢; rw [inv_pow, ha]
      algebraMap_mem' := fun r => by
        fin_cases r
        · change (algebraMap Fq E 0) ^ 4 = algebraMap Fq E 0; simp
        · change (algebraMap Fq E 1) ^ 4 = algebraMap Fq E 1; simp }
  let F8 : IntermediateField Fq E :=
    { carrier := { x : E | x ^ 8 = x }
      mul_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq] at ha hb ⊢; rw [mul_pow, ha, hb]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq] at ha hb ⊢; rw [hadd8, ha, hb]
      zero_mem' := by simp
      inv_mem' := fun {a} ha => by simp only [Set.mem_setOf_eq] at ha ⊢; rw [inv_pow, ha]
      algebraMap_mem' := fun r => by
        fin_cases r
        · change (algebraMap Fq E 0) ^ 8 = algebraMap Fq E 0; simp
        · change (algebraMap Fq E 1) ^ 8 = algebraMap Fq E 1; simp }
  haveI : Fintype F4 := Fintype.ofFinite F4
  haveI : Fintype F8 := Fintype.ofFinite F8
  have hcardE : Fintype.card E = 64 := by
    have := GaloisField.card 2 6 (by norm_num : (6 : ℕ) ≠ 0)
    simpa [Nat.card_eq_fintype_card] using this
  have hfinE : Module.finrank Fq E = 6 := GaloisField.finrank 2 (by norm_num : (6 : ℕ) ≠ 0)
  -- Pick a generator g of the cyclic group Eˣ (of order 63)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hcardU : Fintype.card Eˣ = 63 := by
    rw [Fintype.card_units, hcardE]
  have hordg : orderOf g = 63 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardU]
  -- Count elements of F4 (= 4) and F8 (= 8)
  have hcardF4 : Fintype.card F4 = 4 := by
    have hbij : Fintype.card F4 = 1 + (Finset.univ.filter (fun u : Eˣ => u ^ 3 = 1)).card := by
      let S := (Finset.univ : Finset F4).erase 0
      have h0mem : (0 : F4) ∈ (Finset.univ : Finset F4) := Finset.mem_univ _
      have h1 : Fintype.card F4 = 1 + S.card := by
        have := Finset.card_erase_add_one h0mem
        change S.card + 1 = Fintype.card F4 at this
        omega
      rw [h1]
      congr 1
      refine Finset.card_bij (fun x hx => Units.mk0 x.1 (fun h0 => (Finset.mem_erase.1 hx).1 (Subtype.ext h0)))
        (fun x hx => ?_) (fun a _ b _ hab => ?_) (fun u hu => ?_)
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        apply Units.ext
        have hx4 : x.1 ^ 4 = x.1 := x.2
        have hx0 : x.1 ≠ 0 := fun h0 => (Finset.mem_erase.1 hx).1 (Subtype.ext h0)
        change x.1 ^ 3 = 1
        apply mul_right_cancel₀ hx0
        rw [one_mul, ← pow_succ]; exact hx4
      · apply Subtype.ext; exact congrArg Units.val hab
      · have hu3 : u ^ 3 = 1 := (Finset.mem_filter.1 hu).2
        have hu4 : (u : E) ^ 4 = (u : E) := by
          calc (u : E) ^ 4 = (u : E) ^ 3 * (u : E) := by ring
            _ = 1 * (u : E) := by rw [← Units.val_pow_eq_pow_val, hu3, Units.val_one]
            _ = (u : E) := one_mul _
        refine ⟨⟨(u : E), hu4⟩, Finset.mem_erase.2 ⟨fun h0 => u.ne_zero (congrArg Subtype.val h0), Finset.mem_univ _⟩, ?_⟩
        apply Units.ext; rfl
    have h3 : (Finset.univ.filter (fun u : Eˣ => u ^ 3 = 1)).card = 3 := by
      have hcard_eq : (Finset.univ.filter (fun u : Eˣ => u ^ 3 = 1)).card = (Finset.range 3).card := by
        symm
        refine Finset.card_bij (fun m _ => g ^ (21 * m)) (fun m hm => ?_) (fun a ha b hb hab => ?_) (fun u hu => ?_)
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← pow_mul]
          have hexp : 21 * m * 3 = 63 * m := by ring
          rw [hexp, pow_mul, ← hordg, pow_orderOf_eq_one, one_pow]
        · have hlt_a : 21 * a < orderOf g := by rw [hordg]; have := Finset.mem_range.1 ha; omega
          have hlt_b : 21 * b < orderOf g := by rw [hordg]; have := Finset.mem_range.1 hb; omega
          have heq : (21 * a) % orderOf g = (21 * b) % orderOf g := pow_eq_pow_iff_modEq.1 hab
          rw [Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at heq
          omega
        · rw [Finset.mem_filter] at hu
          obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.1 (hg u)
          have hmod : ∃ t < 63, g ^ t = u := by
            let t : ℕ := (r % (63 : ℤ)).toNat
            have ht_lt : t < 63 := by
              have h1 : 0 ≤ r % (63 : ℤ) := Int.emod_nonneg r (by norm_num)
              have h2 : r % (63 : ℤ) < 63 := Int.emod_lt_of_pos r (by norm_num)
              omega
            refine ⟨t, ht_lt, ?_⟩
            rw [← hr]
            have hdiv : r = 63 * (r / 63) + (t : ℤ) := by
              have h1 := Int.mul_ediv_add_emod r 63
              have h2 : 0 ≤ r % (63 : ℤ) := Int.emod_nonneg r (by norm_num)
              have h3' : ((t : ℤ)) = r % 63 := Int.toNat_of_nonneg h2
              omega
            rw [hdiv, zpow_add, zpow_mul, zpow_natCast]
            have hg63 : g ^ (63 : ℤ) = 1 := by
              change g ^ ((63 : ℕ) : ℤ) = 1
              rw [zpow_natCast, ← hordg, pow_orderOf_eq_one]
            rw [hg63, one_zpow, one_mul]
          rcases hmod with ⟨t, ht_lt, hgt⟩
          have hpow3 : g ^ (3 * t) = 1 := by
            rw [mul_comm, pow_mul, hgt, hu.2]
          have hdvd : 63 ∣ 3 * t := by rw [← hordg]; exact orderOf_dvd_of_pow_eq_one hpow3
          have hdvd21 : 21 ∣ t := by omega
          rcases hdvd21 with ⟨m, rfl⟩
          exact ⟨m, Finset.mem_range.2 (by omega), hgt⟩
      simpa using hcard_eq
    rw [hbij, h3]
  have hcardF8 : Fintype.card F8 = 8 := by
    have hbij : Fintype.card F8 = 1 + (Finset.univ.filter (fun u : Eˣ => u ^ 7 = 1)).card := by
      let S := (Finset.univ : Finset F8).erase 0
      have h0mem : (0 : F8) ∈ (Finset.univ : Finset F8) := Finset.mem_univ _
      have h1 : Fintype.card F8 = 1 + S.card := by
        have := Finset.card_erase_add_one h0mem
        change S.card + 1 = Fintype.card F8 at this
        omega
      rw [h1]
      congr 1
      refine Finset.card_bij (fun x hx => Units.mk0 x.1 (fun h0 => (Finset.mem_erase.1 hx).1 (Subtype.ext h0)))
        (fun x hx => ?_) (fun a _ b _ hab => ?_) (fun u hu => ?_)
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        apply Units.ext
        have hx8 : x.1 ^ 8 = x.1 := x.2
        have hx0 : x.1 ≠ 0 := fun h0 => (Finset.mem_erase.1 hx).1 (Subtype.ext h0)
        change x.1 ^ 7 = 1
        apply mul_right_cancel₀ hx0
        rw [one_mul, ← pow_succ]; exact hx8
      · apply Subtype.ext; exact congrArg Units.val hab
      · have hu7 : u ^ 7 = 1 := (Finset.mem_filter.1 hu).2
        have hu8 : (u : E) ^ 8 = (u : E) := by
          calc (u : E) ^ 8 = (u : E) ^ 7 * (u : E) := by ring
            _ = 1 * (u : E) := by rw [← Units.val_pow_eq_pow_val, hu7, Units.val_one]
            _ = (u : E) := one_mul _
        refine ⟨⟨(u : E), hu8⟩, Finset.mem_erase.2 ⟨fun h0 => u.ne_zero (congrArg Subtype.val h0), Finset.mem_univ _⟩, ?_⟩
        apply Units.ext; rfl
    have h7 : (Finset.univ.filter (fun u : Eˣ => u ^ 7 = 1)).card = 7 := by
      have hcard_eq : (Finset.univ.filter (fun u : Eˣ => u ^ 7 = 1)).card = (Finset.range 7).card := by
        symm
        refine Finset.card_bij (fun m _ => g ^ (9 * m)) (fun m hm => ?_) (fun a ha b hb hab => ?_) (fun u hu => ?_)
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← pow_mul]
          have hexp : 9 * m * 7 = 63 * m := by ring
          rw [hexp, pow_mul, ← hordg, pow_orderOf_eq_one, one_pow]
        · have hlt_a : 9 * a < orderOf g := by rw [hordg]; have := Finset.mem_range.1 ha; omega
          have hlt_b : 9 * b < orderOf g := by rw [hordg]; have := Finset.mem_range.1 hb; omega
          have heq : (9 * a) % orderOf g = (9 * b) % orderOf g := pow_eq_pow_iff_modEq.1 hab
          rw [Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at heq
          omega
        · rw [Finset.mem_filter] at hu
          obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.1 (hg u)
          have hmod : ∃ t < 63, g ^ t = u := by
            let t : ℕ := (r % (63 : ℤ)).toNat
            have ht_lt : t < 63 := by
              have h1 : 0 ≤ r % (63 : ℤ) := Int.emod_nonneg r (by norm_num)
              have h2 : r % (63 : ℤ) < 63 := Int.emod_lt_of_pos r (by norm_num)
              omega
            refine ⟨t, ht_lt, ?_⟩
            rw [← hr]
            have hdiv : r = 63 * (r / 63) + (t : ℤ) := by
              have h1 := Int.mul_ediv_add_emod r 63
              have h2 : 0 ≤ r % (63 : ℤ) := Int.emod_nonneg r (by norm_num)
              have h3' : ((t : ℤ)) = r % 63 := Int.toNat_of_nonneg h2
              omega
            rw [hdiv, zpow_add, zpow_mul, zpow_natCast]
            have hg63 : g ^ (63 : ℤ) = 1 := by
              change g ^ ((63 : ℕ) : ℤ) = 1
              rw [zpow_natCast, ← hordg, pow_orderOf_eq_one]
            rw [hg63, one_zpow, one_mul]
          rcases hmod with ⟨t, ht_lt, hgt⟩
          have hpow7 : g ^ (7 * t) = 1 := by
            rw [mul_comm, pow_mul, hgt, hu.2]
          have hdvd : 63 ∣ 7 * t := by rw [← hordg]; exact orderOf_dvd_of_pow_eq_one hpow7
          have hdvd9 : 9 ∣ t := by omega
          rcases hdvd9 with ⟨m, rfl⟩
          exact ⟨m, Finset.mem_range.2 (by omega), hgt⟩
      simpa using hcard_eq
    rw [hbij, h7]
  have hfinF4 : Module.finrank Fq F4 = 2 := by
    have hc := card_L_eq_pow Fq F4
    rw [hcardF4, ZMod.card] at hc
    exact Nat.pow_right_injective (by norm_num : 1 < 2) (by dsimp only; rw [← hc])
  have hfinF8 : Module.finrank Fq F8 = 3 := by
    have hc := card_L_eq_pow Fq F8
    rw [hcardF8, ZMod.card] at hc
    exact Nat.pow_right_injective (by norm_num : 1 < 2) (by dsimp only; rw [← hc])
  have hfinF4E : Module.finrank F4 E = 3 := by
    have hmul := Module.finrank_mul_finrank Fq F4 E
    rw [hfinF4, hfinE] at hmul
    omega
  -- Pick η = g.val ∈ E \ F8 with N_{64/4}(η) ≠ 1
  let η : E := g.val
  have hη_not_F8 : η ∉ F8 := by
    intro hmem
    have h8 : g.val ^ 8 = g.val := hmem
    have h7 : g ^ 7 = 1 := by
      apply Units.ext
      change g.val ^ 7 = 1
      apply mul_right_cancel₀ g.ne_zero
      rw [one_mul, ← pow_succ]; exact h8
    have hdvd : 63 ∣ 7 := by rw [← hordg]; exact orderOf_dvd_of_pow_eq_one h7
    omega
  have hη_norm : normPow (Fintype.card F4) 1 3 η ≠ (-1 : E) ^ (3 * 2) := by
    rw [hcardF4]
    intro heq
    have h21 : normPow 4 1 3 η = η ^ 21 := by
      unfold normPow
      simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, mul_zero,
        mul_one, pow_zero, pow_one]
      ring
    rw [h21] at heq
    have h1 : (-1 : E) ^ (3 * 2) = 1 := by norm_num
    rw [h1] at heq
    have hg21 : g ^ 21 = 1 := Units.ext (by simpa [η] using heq)
    have hdvd : 63 ∣ 21 := by rw [← hordg]; exact orderOf_dvd_of_pow_eq_one hg21
    omega
  -- Take M = gtgCode 4 3 2 1 0 η over F4 and E
  let M : Set (ZMod 3 → E) := gtgCode (Fintype.card F4) 3 2 1 0 η
  obtain ⟨hM_lin, hM_md, hM_card, _⟩ :=
    gtgCode_isMRD F4 E hfinF4E (by norm_num : 0 < 2) (by norm_num : 2 < 3)
      (by norm_num : Nat.Coprime 3 1) 0 η hη_norm
  have hiff := hclaim Fq F4 F8 E 2 3 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hfinF4 hfinF8 (by simpa using hfinE) M hM_lin hM_md hM_card
  let Mtilde : Set (ZMod 3 → F8) := { f | embedQPolyToQsPoly 2 3 f ∈ M }
  -- Characterize Mtilde: f ∈ Mtilde ↔ f 0 = 0 ∧ f 1 = 0
  have hMtilde_eq : Mtilde = { f : ZMod 3 → F8 | f 0 = 0 ∧ f 1 = 0 } := by
    ext f
    simp only [Mtilde, Set.mem_setOf_eq, M, gtgCode, Set.mem_range]
    constructor
    · rintro ⟨a, ha⟩
      have h0 := congrFun ha 0
      have h2 := congrFun ha 2
      have ha0 : gtgPoly (Fintype.card F4) 3 2 1 0 η a 0 = a ⟨0, by norm_num⟩ :=
        (gtgPoly_apply_of_lt (Fintype.card F4) 3 2 1 0 η a (by norm_num) (by norm_num) (by norm_num)).1 ⟨0, by norm_num⟩
      have ha2 : gtgPoly (Fintype.card F4) 3 2 1 0 η a 2 = η * a ⟨0, by norm_num⟩ := by
        simpa [frobPow_zero] using
          (gtgPoly_apply_of_lt (Fintype.card F4) 3 2 1 0 η a (by norm_num) (by norm_num) (by norm_num)).2.1
      rw [ha0] at h0
      rw [ha2] at h2
      simp only [embedQPolyToQsPoly] at h0 h2
      have hf0_eq : (f 0 : E) = a ⟨0, by norm_num⟩ := by simpa using h0.symm
      have hf1_eq : (f 1 : E) = η * (f 0 : E) := by
        have h22 : ((2 : ℕ) : ZMod 3) * (2 : ZMod 3) = (1 : ZMod 3) := by decide
        rw [h22] at h2
        simpa [hf0_eq] using h2.symm
      have hf0 : f 0 = 0 := by
        by_contra hf0ne
        have hf0E : (f 0 : E) ≠ 0 := fun h => hf0ne (Subtype.ext h)
        have hη_in : η ∈ F8 := by
          have hdiv : η = ((f 1 / f 0 : F8) : E) := by
            change η = (f 1 : E) / (f 0 : E)
            rw [hf1_eq, mul_div_cancel_right₀ _ hf0E]
          rw [hdiv]
          exact (f 1 / f 0).2
        exact hη_not_F8 hη_in
      have hf1 : f 1 = 0 := by
        apply Subtype.ext
        change (f 1 : E) = 0
        rw [hf1_eq, hf0]
        simp
      exact ⟨hf0, hf1⟩
    · rintro ⟨hf0, hf1⟩
      let a : Fin 2 → E := fun i => if i.1 = 0 then 0 else (f 2 : E)
      refine ⟨a, ?_⟩
      funext j
      fin_cases j
      · have h0 := (gtgPoly_apply_of_lt (Fintype.card F4) 3 2 1 0 η a
          (by norm_num) (by norm_num) (by norm_num)).1 ⟨0, by norm_num⟩
        change gtgPoly (Fintype.card F4) 3 2 1 0 η a 0 = (f ((2 : ZMod 3) * 0) : E)
        rw [mul_zero, hf0]
        simpa only [a, Nat.mul_zero, Nat.cast_zero, ↓reduceIte, ZeroMemClass.coe_zero] using h0
      · have h1 := (gtgPoly_apply_of_lt (Fintype.card F4) 3 2 1 0 η a
          (by norm_num) (by norm_num) (by norm_num)).1 ⟨1, by norm_num⟩
        change gtgPoly (Fintype.card F4) 3 2 1 0 η a 1 = (f ((2 : ZMod 3) * 1) : E)
        rw [mul_one]
        simpa only [a, mul_one, Nat.cast_one, one_ne_zero, ↓reduceIte] using h1
      · have h2 := (gtgPoly_apply_of_lt (Fintype.card F4) 3 2 1 0 η a
          (by norm_num) (by norm_num) (by norm_num)).2.1
        have h22 : (2 : ZMod 3) * (2 : ZMod 3) = (1 : ZMod 3) := by decide
        change gtgPoly (Fintype.card F4) 3 2 1 0 η a 2 = (f ((2 : ZMod 3) * 2) : E)
        rw [h22, hf1]
        simpa only [a, one_mul, Nat.cast_ofNat, ↓reduceIte, frobPow_zero, mul_zero,
          ZeroMemClass.coe_zero] using h2
  -- Show Mtilde is Fq-linear, has card 8, and is MRD (with d = 3)!
  have hMtilde_lin : IsKLinearCode Fq F8 Mtilde := by
    rw [hMtilde_eq]
    refine ⟨{
      carrier := { f : ZMod 3 → F8 | f 0 = 0 ∧ f 1 = 0 }
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      smul_mem' := fun c {a} ha => ⟨by simp [ha.1], by simp [ha.2]⟩ }, rfl⟩
  have hMtilde_card : Nat.card Mtilde = 8 := by
    rw [hMtilde_eq]
    let e : F8 ≃ { f : ZMod 3 → F8 | f 0 = 0 ∧ f 1 = 0 } :=
      { toFun := fun x => ⟨fun j => if j = 2 then x else 0,
          by change (if (0 : ZMod 3) = 2 then x else 0) = 0; rw [if_neg (by decide)],
          by change (if (1 : ZMod 3) = 2 then x else 0) = 0; rw [if_neg (by decide)]⟩
        invFun := fun f => f.1 2
        left_inv := fun x => by simp
        right_inv := fun f => by
          apply Subtype.ext
          funext j
          fin_cases j
          · change (if (0 : ZMod 3) = 2 then f.1 2 else 0) = f.1 0
            rw [if_neg (by decide), f.2.1]
          · change (if (1 : ZMod 3) = 2 then f.1 2 else 0) = f.1 1
            rw [if_neg (by decide), f.2.2]
          · change (if (2 : ZMod 3) = 2 then f.1 2 else 0) = f.1 2
            rw [if_pos rfl] }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, hcardF8]
  have hMtilde_mrd : IsMRDCode Fq F8 Mtilde := by
    refine ⟨3, by norm_num, by norm_num, ?_, ?_⟩
    · have hrank3 : ∀ f ∈ Mtilde, ∀ g ∈ Mtilde, f ≠ g → linPolyRank Fq F8 (f - g) = 3 := by
        intro f hf g hg hfg
        rw [hMtilde_eq] at hf hg
        have hne2 : (f - g) 2 ≠ 0 := by
          intro h2
          apply hfg
          funext j
          fin_cases j
          · exact hf.1.trans hg.1.symm
          · exact hf.2.trans hg.2.symm
          · exact sub_eq_zero.1 h2
        have hmono : f - g = fun j : ZMod 3 => if j = 2 then (f - g) 2 else 0 := by
          funext j
          fin_cases j
          · change f 0 - g 0 = if (0 : ZMod 3) = 2 then (f - g) 2 else 0
            rw [hf.1, hg.1, sub_self, if_neg (by decide)]
          · change f 1 - g 1 = if (1 : ZMod 3) = 2 then (f - g) 2 else 0
            rw [hf.2, hg.2, sub_self, if_neg (by decide)]
          · change (f - g) 2 = if (2 : ZMod 3) = 2 then (f - g) 2 else 0
            rw [if_pos rfl]
        have hbij : IsPermLinPoly Fq F8 (f - g) := by
          rw [hmono]
          exact isPermLinPoly_monomial Fq F8 hfinF8 2 hne2
        unfold linPolyRank
        rw [LinearMap.range_eq_top.2 hbij.2, finrank_top, hfinF8]
      have h0mem : (0 : ZMod 3 → F8) ∈ Mtilde := by rw [hMtilde_eq]; exact ⟨rfl, rfl⟩
      have h1mem : (fun j : ZMod 3 => if j = 2 then (1 : F8) else 0) ∈ Mtilde := by
        rw [hMtilde_eq]
        exact ⟨by change (if (0 : ZMod 3) = 2 then (1 : F8) else 0) = 0; rw [if_neg (by decide)],
          by change (if (1 : ZMod 3) = 2 then (1 : F8) else 0) = 0; rw [if_neg (by decide)]⟩
      have h01 : (0 : ZMod 3 → F8) ≠ fun j : ZMod 3 => if j = 2 then (1 : F8) else 0 := by
        intro heq
        have := congrFun heq 2
        simp at this
      exact ⟨⟨0, h0mem, _, h1mem, h01⟩,
        fun f hf g hg hfg => le_of_eq (hrank3 f hf g hg hfg).symm,
        ⟨0, h0mem, _, h1mem, h01, hrank3 0 h0mem _ h1mem h01⟩⟩
    · rw [hMtilde_card, ZMod.card]; norm_num
  have hcontra := hiff.1 ⟨hMtilde_lin, hMtilde_mrd⟩
  rw [hMtilde_card, ZMod.card] at hcontra
  norm_num at hcontra

-- ============================================================================
-- Claim 3: Theorem 3.3 (th:generalized_sheekey)
-- ============================================================================

def claim_3 : Prop :=
  ∀ (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    (n k s h : ℕ) (hn : 0 < n) (hk : 0 < k) (hs : 0 < s) (hh : 0 < h),
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    Nat.Coprime n s → k < n → Module.finrank K L = n →
    ∀ (η : L), normPow (Fintype.card K) s n η ≠ (-1 : L) ^ (n * k) →
      IsKLinearCode K L (gtgCode (Fintype.card K) n k s (h : ℤ) η) ∧
      IsMRDCode K L (gtgCode (Fintype.card K) n k s (h : ℤ) η) ∧
      Nat.card (gtgCode (Fintype.card K) n k s (h : ℤ) η) = (Fintype.card K) ^ (n * k)

theorem prove_claim_3 : claim_3 := by
  intro K L _ _ _ _ _ n k s h hn hk hs hh hcop hkn hdim η hnorm
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨hlin, _, hcard, hmrd⟩ := gtgCode_isMRD K L hdim hk hkn hcop (h : ℤ) η hnorm
  exact ⟨hlin, hmrd, hcard⟩

-- ============================================================================
-- Claim 4: Proposition 4.2 (prop:dual)
-- ============================================================================

lemma gtgCode_delsarteDual_equiv (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {n k s : ℕ} [NeZero n] (hn : Module.finrank K L = n) (hk : 0 < k) (hkn : k < n)
    (hcop : Nat.Coprime n s) (h : ℤ) (η : L) :
    CodeEquiv K L
      (delsarteDual K L (gtgCode (Fintype.card K) n k s h η))
      (gtgCode (Fintype.card K) n (n - k) s ((n : ℤ) - h) (-η)) := by
  let q := Fintype.card K
  let u := ZMod.unitOfCoprime s hcop.symm
  have hmem_dual : ∀ g : ZMod n → L,
      g ∈ delsarteDual K L (gtgCode q n k s h η) ↔
        (∀ i : Fin k, 0 < i.1 → g ((s * i.1 : ℕ) : ZMod n) = 0) ∧
        g 0 = -frobPow q n (-h) (g ((s * k : ℕ) : ZMod n) * η) := by
    intro g
    unfold delsarteDual delsarteBilin gtgCode
    simp only [Set.mem_setOf_eq, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    have hsum_eval : ∀ a : Fin k → L,
        Algebra.trace K L (∑ j : ZMod n, g j * gtgPoly q n k s h η a j) =
          Algebra.trace K L ((g 0 + frobPow q n (-h) (g ((s * k : ℕ) : ZMod n) * η)) * a ⟨0, hk⟩ +
            ∑ i ∈ Finset.univ.filter (fun i : Fin k => 0 < i.1),
              g ((s * i.1 : ℕ) : ZMod n) * a i) := by
      intro a
      -- Expand ∑_j g j * gtgPoly a j
      have hexp : ∑ j : ZMod n, g j * gtgPoly q n k s h η a j =
          (∑ i : Fin k, g ((s * i.1 : ℕ) : ZMod n) * a i) +
            g ((s * k : ℕ) : ZMod n) * (η * frobPow q n h (a ⟨0, hk⟩)) := by
        unfold gtgPoly
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_eq_single ((s * i.1 : ℕ) : ZMod n)]
          · simp
          · intro j _ hj; rw [if_neg hj, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Finset.sum_eq_single ((s * k : ℕ) : ZMod n)]
          · simp [hk]
          · intro j _ hj; rw [if_neg hj, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hexp, map_add, map_add]
      have hsplit : ∑ i : Fin k, g ((s * i.1 : ℕ) : ZMod n) * a i =
          g 0 * a ⟨0, hk⟩ +
            ∑ i ∈ Finset.univ.filter (fun i : Fin k => 0 < i.1),
              g ((s * i.1 : ℕ) : ZMod n) * a i := by
        have hpart := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin k)))
          (p := fun i : Fin k => 0 < i.1) (f := fun i => g ((s * i.1 : ℕ) : ZMod n) * a i)).symm
        rw [hpart, add_comm]
        congr 1
        rw [Finset.sum_eq_single ⟨0, hk⟩]
        · simp
        · intro i hi hne
          have hnot : ¬ (0 < i.1) := (Finset.mem_filter.1 hi).2
          exfalso; apply hne; apply Fin.ext; change i.1 = 0; omega
        · intro h0; exfalso; apply h0; simp
      rw [hsplit, map_add, add_mul, map_add]
      have htr : Algebra.trace K L (g ((s * k : ℕ) : ZMod n) * (η * frobPow q n h (a ⟨0, hk⟩))) =
          Algebra.trace K L (frobPow q n (-h) (g ((s * k : ℕ) : ZMod n) * η) * a ⟨0, hk⟩) := by
        rw [← trace_frobPow K L hn (-h)]
        congr 1
        rw [← mul_assoc, frobPow_map_mul, ← frobPow_add K L hn, neg_add_cancel, frobPow_zero]
      rw [htr]
      ring
    constructor
    · intro hall
      have hpos : ∀ i : Fin k, 0 < i.1 → g ((s * i.1 : ℕ) : ZMod n) = 0 := by
        intro i hi
        apply trace_nondegenerate K L
        intro y
        have h1 := hall (fun j => if j = i then y else 0)
        rw [hsum_eval] at h1
        have hi0 : ⟨0, hk⟩ ≠ i := fun heq => by have := congrArg Fin.val heq; simp at this; omega
        have hsum_single : (∑ j ∈ Finset.univ.filter (fun j : Fin k => 0 < j.1),
            g ((s * j.1 : ℕ) : ZMod n) * (if j = i then y else 0)) =
            g ((s * i.1 : ℕ) : ZMod n) * y := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · intro hni; exfalso; apply hni; simp [hi]
        simp only [hi0, ↓reduceIte, mul_zero, zero_add, hsum_single] at h1
        exact h1
      have hzero : g 0 + frobPow q n (-h) (g ((s * k : ℕ) : ZMod n) * η) = 0 := by
        apply trace_nondegenerate K L
        intro y
        have h1 := hall (fun j => if j = ⟨0, hk⟩ then y else 0)
        rw [hsum_eval] at h1
        have hsum0 : (∑ j ∈ Finset.univ.filter (fun j : Fin k => 0 < j.1),
            g ((s * j.1 : ℕ) : ZMod n) * (if j = ⟨0, hk⟩ then y else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hjpos := (Finset.mem_filter.1 hj).2
          have hjne : j ≠ ⟨0, hk⟩ := fun heq => by have := congrArg Fin.val heq; simp at this; omega
          simp [hjne]
        simp only [↓reduceIte, hsum0, add_zero] at h1
        exact h1
      exact ⟨hpos, eq_neg_of_add_eq_zero_left hzero⟩
    · rintro ⟨hpos, hzero⟩ a
      rw [hsum_eval, hzero, neg_add_cancel, zero_mul, zero_add]
      have hsum0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => 0 < i.1),
          g ((s * i.1 : ℕ) : ZMod n) * a i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hpos i (Finset.mem_filter.1 hi).2, zero_mul]
      rw [hsum0, map_zero]
  -- Define L₁(x) = x^{q^h}, L₂(x) = x^{q^{(n-k)s - h}}
  let r₁ : ZMod n := (h : ZMod n)
  let r₂ : ZMod n := -((s * k : ℕ) : ZMod n) - (h : ZMod n)
  let L₁ : ZMod n → L := fun i => if i = r₁ then 1 else 0
  let L₂ : ZMod n → L := fun i => if i = r₂ then 1 else 0
  refine ⟨L₁, L₂, RingEquiv.refl L,
    isPermLinPoly_monomial K L hn r₁ one_ne_zero,
    isPermLinPoly_monomial K L hn r₂ one_ne_zero, ?_⟩
  have happly : ∀ (g : ZMod n → L) (l : ZMod n),
      applyEquiv q n L₁ L₂ (RingEquiv.refl L) g l =
        frobPow q n h (g (l + ((s * k : ℕ) : ZMod n))) := by
    intro g l
    unfold applyEquiv compLinPoly mapLinPoly
    simp only [RingEquiv.refl_apply, L₁, L₂]
    rw [Finset.sum_eq_single r₁]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (l - r₁ - r₂)]
      · have hsub : l - r₁ - (l - r₁ - r₂) = r₂ := by ring
        have hidx : l - r₁ - r₂ = l + ((s * k : ℕ) : ZMod n) := by simp [r₁, r₂]
        rw [hsub, if_pos rfl, one_pow, mul_one, hidx, pow_q_pow_eq_frobPow K L hn]
        apply frobPow_zmod_eq
        simp [r₁]
      · intro m _ hm
        have hne : l - r₁ - m ≠ r₂ := fun heq => hm (by linear_combination -heq)
        have hqpos : 0 < q ^ m.val := pow_pos Fintype.card_pos _
        rw [if_neg hne, zero_pow (Nat.ne_of_gt hqpos), mul_zero]
      · intro hni; exact absurd (Finset.mem_univ _) hni
    · intro j _ hj; simp [hj]
    · intro hni; exact absurd (Finset.mem_univ _) hni
  ext f
  have hnk_pos : 0 < n - k := by omega
  have hnk_lt : n - k < n := by omega
  change f ∈ gtgCode q n (n - k) s ((n : ℤ) - h) (-η) ↔
    f ∈ applyEquiv q n L₁ L₂ (RingEquiv.refl L) '' delsarteDual K L (gtgCode q n k s h η)
  rw [Set.mem_image]
  constructor
  · rintro ⟨a, rfl⟩
    -- Build g ∈ delsarteDual whose image under (L₁, L₂, id) is gtgPoly q n (n-k) s (n-h) (-η) a
    let g : ZMod n → L := fun m =>
      frobPow q n (-h) (gtgPoly q n (n - k) s ((n : ℤ) - h) (-η) a (m - ((s * k : ℕ) : ZMod n)))
    refine ⟨g, ?_, ?_⟩
    · rw [hmem_dual]
      constructor
      · intro i hi
        change frobPow q n (-h) (gtgPoly q n (n - k) s ((n : ℤ) - h) (-η) a
          (((s * i.1 : ℕ) : ZMod n) - ((s * k : ℕ) : ZMod n))) = 0
        have h0 : gtgPoly q n (n - k) s ((n : ℤ) - h) (-η) a
            (((s * i.1 : ℕ) : ZMod n) - ((s * k : ℕ) : ZMod n)) = 0 := by
          apply (gtgPoly_apply_of_lt q n (n - k) s ((n : ℤ) - h) (-η) a hnk_pos hnk_lt hcop).2.2
          · intro j heq
            have hcast : ((s * (k + j.1) : ℕ) : ZMod n) = ((s * i.1 : ℕ) : ZMod n) := by
              push_cast at heq ⊢; linear_combination -heq
            have hmul : (u : ZMod n) * ((k + j.1 : ℕ) : ZMod n) = (u : ZMod n) * (i.1 : ZMod n) := by
              simpa [u] using hcast
            have hkj : ((k + j.1 : ℕ) : ZMod n) = (i.1 : ZMod n) := by
              have := congrArg (fun z : ZMod n => (u⁻¹ : (ZMod n)ˣ).val * z) hmul
              simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using this
            have hv := congrArg ZMod.val hkj
            rw [ZMod.val_natCast_of_lt (by omega : k + j.1 < n),
              ZMod.val_natCast_of_lt (lt_trans i.2 hkn)] at hv
            omega
          · intro heq
            have hcast : ((s * n : ℕ) : ZMod n) = ((s * i.1 : ℕ) : ZMod n) := by
              have hnk : (k : ZMod n) + ((n - k : ℕ) : ZMod n) = (n : ZMod n) := by
                rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hkn)]
              push_cast at heq ⊢
              rw [← hnk]
              linear_combination -heq
            have hmul : (u : ZMod n) * (0 : ZMod n) = (u : ZMod n) * (i.1 : ZMod n) := by
              simpa [u] using hcast
            have hi0 : (0 : ZMod n) = (i.1 : ZMod n) := by
              have := congrArg (fun z : ZMod n => (u⁻¹ : (ZMod n)ˣ).val * z) hmul
              simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using this
            have hv := congrArg ZMod.val hi0
            rw [ZMod.val_zero, ZMod.val_natCast_of_lt (lt_trans i.2 hkn)] at hv
            omega
        rw [h0, frobPow_map_zero K L hn]
      · -- g 0 = - frobPow (-h) (g (s * k) * η)
        have hidx0 : (0 : ZMod n) - ((s * k : ℕ) : ZMod n) = ((s * (n - k) : ℕ) : ZMod n) := by
          have h1 : ((s * (n - k) : ℕ) : ZMod n) + ((s * k : ℕ) : ZMod n) = ((s * n : ℕ) : ZMod n) := by
            rw [← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hkn)]
          have h2 : ((s * n : ℕ) : ZMod n) = 0 := by simp
          linear_combination -(h1.trans h2)
        have hg0 : g 0 = frobPow q n (-h) ((-η) * frobPow q n ((n : ℤ) - h) (a ⟨0, hnk_pos⟩)) := by
          simp only [g, hidx0]
          rw [(gtgPoly_apply_of_lt q n (n - k) s ((n : ℤ) - h) (-η) a hnk_pos hnk_lt hcop).2.1]
        have hgsk : g ((s * k : ℕ) : ZMod n) = frobPow q n (-h) (a ⟨0, hnk_pos⟩) := by
          simp only [g, sub_self]
          have h00 := (gtgPoly_apply_of_lt q n (n - k) s ((n : ℤ) - h) (-η) a hnk_pos hnk_lt hcop).1 ⟨0, hnk_pos⟩
          simpa using congrArg (frobPow q n (-h)) h00
        rw [hg0, hgsk, frobPow_map_mul, frobPow_map_mul, frobPow_map_neg K L hn,
          ← frobPow_add K L hn, ← frobPow_add K L hn]
        have heq_exp : (-h : ℤ) + ((n : ℤ) - h) = (-h : ℤ) + (-h : ℤ) ∨
            ((((-h : ℤ) + ((n : ℤ) - h) : ℤ) : ZMod n) = (((-h : ℤ) + (-h : ℤ) : ℤ) : ZMod n)) := by
          right; push_cast; simp
        have hcast : (((-h : ℤ) + ((n : ℤ) - h) : ℤ) : ZMod n) = (((-h : ℤ) + (-h : ℤ) : ℤ) : ZMod n) := by
          push_cast; simp
        rw [frobPow_zmod_eq _ _ hcast]
        ring
    · funext l
      rw [happly]
      dsimp only [g, q]
      rw [add_sub_cancel_right, ← frobPow_add K L hn, add_neg_cancel, frobPow_zero]
  · rintro ⟨g, hg, rfl⟩
    rw [hmem_dual] at hg
    rcases hg with ⟨hpos, hzero⟩
    let a : Fin (n - k) → L := fun j =>
      frobPow q n h (g ((s * (k + j.1) : ℕ) : ZMod n))
    refine ⟨a, ?_⟩
    funext l
    rw [happly]
    -- Write l = s * m for unique m < n
    let m : ℕ := ((u⁻¹ : (ZMod n)ˣ).val * l).val
    have hm_lt : m < n := ZMod.val_lt _
    have hl_eq : l = ((s * m : ℕ) : ZMod n) := by
      push_cast
      change l = (u : ZMod n) * ((u⁻¹ : (ZMod n)ˣ).val * l).val
      rw [ZMod.natCast_zmod_val, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    rw [hl_eq]
    by_cases hm1 : m < n - k
    · rw [(gtgPoly_apply_of_lt q n (n - k) s ((n : ℤ) - h) (-η) a hnk_pos hnk_lt hcop).1 ⟨m, hm1⟩]
      simp only [a]
      congr 2
      push_cast; ring
    · by_cases hm2 : m = n - k
      · rw [hm2]
        rw [(gtgPoly_apply_of_lt q n (n - k) s ((n : ℤ) - h) (-η) a hnk_pos hnk_lt hcop).2.1]
        have hsum0 : ((s * (n - k) : ℕ) : ZMod n) + ((s * k : ℕ) : ZMod n) = 0 := by
          rw [← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hkn)]
          simp
        dsimp only [q, a] at hzero ⊢
        rw [hsum0, hzero, frobPow_map_neg K L hn]
        rw [← frobPow_add K L hn (m₁ := h) (m₂ := -h), add_neg_cancel, frobPow_zero]
        rw [← frobPow_add K L hn, add_zero]
        have hcast : (((((n : ℤ) - h) + h : ℤ) : ZMod n)) = ((0 : ℤ) : ZMod n) := by
          push_cast; simp
        rw [frobPow_zmod_eq _ _ hcast, frobPow_zero]
        ring
      · have hm_gt : n - k < m := by omega
        have hgtg0 : gtgPoly q n (n - k) s ((n : ℤ) - h) (-η) a ((s * m : ℕ) : ZMod n) = 0 := by
          apply (gtgPoly_apply_of_lt q n (n - k) s ((n : ℤ) - h) (-η) a hnk_pos hnk_lt hcop).2.2
          · intro j heq
            have hmul : (u : ZMod n) * (m : ZMod n) = (u : ZMod n) * (j.1 : ZMod n) := by
              simpa [u] using heq
            have hmj : (m : ZMod n) = (j.1 : ZMod n) := by
              have := congrArg (fun z : ZMod n => (u⁻¹ : (ZMod n)ˣ).val * z) hmul
              simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using this
            have hv := congrArg ZMod.val hmj
            rw [ZMod.val_natCast_of_lt hm_lt, ZMod.val_natCast_of_lt (lt_trans j.2 hnk_lt)] at hv
            omega
          · intro heq
            have hmul : (u : ZMod n) * (m : ZMod n) = (u : ZMod n) * ((n - k : ℕ) : ZMod n) := by
              simpa [u] using heq
            have hmj : (m : ZMod n) = ((n - k : ℕ) : ZMod n) := by
              have := congrArg (fun z : ZMod n => (u⁻¹ : (ZMod n)ˣ).val * z) hmul
              simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using this
            have hv := congrArg ZMod.val hmj
            rw [ZMod.val_natCast_of_lt hm_lt, ZMod.val_natCast_of_lt hnk_lt] at hv
            omega
        rw [hgtg0]
        let r : ℕ := m + k - n
        have hr_pos : 0 < r := by omega
        have hr_lt : r < k := by omega
        have hidx : ((s * m : ℕ) : ZMod n) + ((s * k : ℕ) : ZMod n) = ((s * r : ℕ) : ZMod n) := by
          have h1 : m + k = r + n := by omega
          rw [← Nat.cast_add, ← Nat.mul_add, h1, Nat.mul_add]
          simp
        rw [hidx, hpos ⟨r, hr_lt⟩ hr_pos, frobPow_map_zero K L hn]

def claim_4 : Prop :=
  ∀ (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    (n k s h : ℕ) (hn : 0 < n) (hk : 0 < k) (hs : 0 < s) (hh : 0 < h),
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    Nat.Coprime n s → k < n → Module.finrank K L = n →
    ∀ (η : L), normPow (Fintype.card K) s n η ≠ (-1 : L) ^ (n * k) →
      CodeEquiv K L
        (delsarteDual K L (gtgCode (Fintype.card K) n k s (h : ℤ) η))
        (gtgCode (Fintype.card K) n (n - k) s ((n : ℤ) - (h : ℤ)) (-η))

theorem prove_claim_4 : claim_4 := by
  intro K L _ _ _ _ _ n k s h hn hk hs hh hcop hkn hdim η _
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact gtgCode_delsarteDual_equiv K L hdim hk hkn hcop (h : ℤ) η

-- ============================================================================
-- Claim 5: Theorem 4.4 (th:equivalence_all — FALSE as printed, η = θ = 0 case)
-- ============================================================================

def claim_5 : Prop :=
  ∀ (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    (n k s t g h : ℕ) (hn : 0 < n) (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) (hg : 0 < g) (hh : 0 < h),
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    Nat.Coprime n s → Nat.Coprime n t → 2 ≤ k → k + 2 ≤ n → Module.finrank K L = n →
    ∀ (η θ : L),
      normPow (Fintype.card K) s n η ≠ (-1 : L) ^ (n * k) →
      normPow (Fintype.card K) t n θ ≠ (-1 : L) ^ (n * k) →
      (CodeEquiv K L
          (gtgCode (Fintype.card K) n k s (g : ℤ) η)
          (gtgCode (Fintype.card K) n k t (h : ℤ) θ) ↔
        (((s : ZMod n) = (t : ZMod n) ∧ (g : ZMod n) = (h : ZMod n) ∧
          ∃ (c d : L) (ρ : L ≃+* L) (r : ℤ), c ≠ 0 ∧ d ≠ 0 ∧
            θ * (frobPow (Fintype.card K) n (h : ℤ) c * c⁻¹) *
              (frobPow (Fintype.card K) n (r + (h : ℤ)) d *
                (frobPow (Fintype.card K) n (r + ((s * k : ℕ) : ℤ)) d)⁻¹) =
              frobPow (Fintype.card K) n r (ρ η)) ∨
         ((s : ZMod n) = -(t : ZMod n) ∧ (g : ZMod n) = -(h : ZMod n) ∧
          ∃ (c d : L) (ρ : L ≃+* L) (r : ℤ), c ≠ 0 ∧ d ≠ 0 ∧
            (frobPow (Fintype.card K) n (g : ℤ) c * c⁻¹) *
              (frobPow (Fintype.card K) n (r + (g : ℤ)) d *
                (frobPow (Fintype.card K) n (r + ((s * k : ℕ) : ℤ)) d)⁻¹) =
              frobPow (Fintype.card K) n r (ρ η) *
                frobPow (Fintype.card K) n ((s * k : ℕ) : ℤ) θ)))

theorem refute_claim_5 : ¬ claim_5 := by
  intro hclaim
  let K := ZMod 2
  let L := GaloisField 2 4
  haveI : Fintype L := Fintype.ofFinite L
  have hfin : Module.finrank K L = 4 := GaloisField.finrank 2 (by norm_num : (4 : ℕ) ≠ 0)
  have hnorm0 : normPow (Fintype.card K) 1 4 (0 : L) ≠ (-1 : L) ^ (4 * 2) := by
    have h0 : normPow (Fintype.card K) 1 4 (0 : L) = 0 := by
      unfold normPow
      apply Finset.prod_eq_zero (i := 0) (Finset.mem_range.2 (by norm_num))
      simp
    rw [h0]
    norm_num
  have hiff := hclaim K L 4 2 1 1 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hfin 0 0 hnorm0 hnorm0
  have heq_codes : gtgCode (Fintype.card K) 4 2 1 (1 : ℤ) (0 : L) =
      gtgCode (Fintype.card K) 4 2 1 (2 : ℤ) (0 : L) := by
    unfold gtgCode gtgPoly
    simp
  have hequiv : CodeEquiv K L
      (gtgCode (Fintype.card K) 4 2 1 (1 : ℤ) (0 : L))
      (gtgCode (Fintype.card K) 4 2 1 (2 : ℤ) (0 : L)) := by
    rw [heq_codes]
    exact codeEquiv_refl K L hfin _
  rcases hiff.1 hequiv with ⟨_, hgh, _⟩ | ⟨hst, _, _⟩
  · exact absurd hgh (by decide)
  · exact absurd hst (by decide)

-- ============================================================================
-- Claim 6: Lemma 4.5 (le:independent_support)
-- ============================================================================

lemma applyEquiv_monomial_coeff_ne_zero_iff (K L : Type*) [Field K] [Fintype K]
    [Field L] [Fintype L] [Algebra K L] {n : ℕ} [NeZero n] (hn : Module.finrank K L = n)
    (L₁ L₂ : ZMod n → L) (ρ : L ≃+* L) (k l : ZMod n) :
    (∃ a : L, applyEquiv (Fintype.card K) n L₁ L₂ ρ (fun i => if i = k then a else 0) l ≠ 0) ↔
      ∃ j : ZMod n, L₁ j ≠ 0 ∧ L₂ (l - j - k) ≠ 0 := by
  let q := Fintype.card K
  have hcoeff : ∀ a : L,
      applyEquiv q n L₁ L₂ ρ (fun i => if i = k then a else 0) l =
        evalLinPoly K L (fun j => L₁ j * L₂ (l - j - k) ^ (q ^ (j + k).val)) (ρ a) := by
    intro a
    unfold applyEquiv compLinPoly mapLinPoly evalLinPoly
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single k]
    · dsimp only [q]
      simp only [↓reduceIte, mul_pow, pow_q_pow_sum_zmod K L hn, add_comm k j]
      ring
    · intro m _ hm
      rw [if_neg hm, map_zero, zero_mul]
    · intro hni; exact absurd (Finset.mem_univ k) hni
  constructor
  · rintro ⟨a, ha⟩
    rw [hcoeff] at ha
    by_contra hno
    push_neg at hno
    apply ha
    have hzero : (fun j : ZMod n => L₁ j * L₂ (l - j - k) ^ (q ^ (j + k).val)) = 0 := by
      funext j
      by_cases h1 : L₁ j = 0
      · simp [h1]
      · have h2 := hno j h1
        have hqpos : 0 < q ^ (j + k).val := pow_pos Fintype.card_pos _
        simp [h2, zero_pow (Nat.ne_of_gt hqpos)]
    rw [hzero, evalLinPoly_zero, LinearMap.zero_apply]
  · rintro ⟨j, hj1, hj2⟩
    by_contra hall
    push_neg at hall
    have h0 : evalLinPoly K L (fun m : ZMod n => L₁ m * L₂ (l - m - k) ^ (q ^ (m + k).val)) = 0 := by
      ext y
      have hy := hall (ρ.symm y)
      rw [hcoeff, ρ.apply_symm_apply] at hy
      exact hy
    have hfun0 := evalLinPoly_injective K L hn (h0.trans (evalLinPoly_zero K L).symm)
    have hj0 := congrFun hfun0 j
    have hqne : q ^ (j + k).val ≠ 0 := Nat.ne_of_gt (pow_pos Fintype.card_pos _)
    simp only [Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff hqne] at hj0
    exact hj0.elim hj1 hj2

def claim_6 : Prop :=
  ∀ (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    (n : ℕ) (hn : 0 < n),
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    Module.finrank K L = n →
    ∀ (L₁ L₂ : ZMod n → L) (ρ : L ≃+* L) (k kbar : ZMod n),
      let I : ZMod n → Set (ZMod n) := fun m =>
        { i | ∃ a : L, applyEquiv (Fintype.card K) n L₁ L₂ ρ (fun r => if r = m then a else 0) i ≠ 0 }
      I kbar = (fun i => i + kbar - k) '' I k

theorem prove_claim_6 : claim_6 := by
  intro K L _ _ _ _ _ n hn hdim L₁ L₂ ρ k kbar
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  ext l
  simp only [Set.mem_setOf_eq, Set.mem_image]
  rw [applyEquiv_monomial_coeff_ne_zero_iff K L hdim]
  constructor
  · rintro ⟨j, hj1, hj2⟩
    refine ⟨l - kbar + k, ?_, by ring⟩
    rw [applyEquiv_monomial_coeff_ne_zero_iff K L hdim]
    refine ⟨j, hj1, ?_⟩
    have hidx : l - kbar + k - j - k = l - j - kbar := by ring
    rwa [hidx]
  · rintro ⟨i, hi, rfl⟩
    rw [applyEquiv_monomial_coeff_ne_zero_iff K L hdim] at hi
    rcases hi with ⟨j, hj1, hj2⟩
    refine ⟨j, hj1, ?_⟩
    have hidx : i + kbar - k - j - kbar = i - j - k := by ring
    rwa [hidx]

-- ============================================================================
-- Claim 7: Lemma 4.6 (le:equivalence)
-- ============================================================================

def claim_7 : Prop :=
  ∀ (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    (n : ℕ) (hn : 0 < n),
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    Module.finrank K L = n →
    ∀ (C₁ C₂ : Set (ZMod n → L)) (L₁ L₂ : ZMod n → L) (ρ : L ≃+* L),
      IsPermLinPoly K L L₁ → IsPermLinPoly K L L₂ →
      C₂ = applyEquiv (Fintype.card K) n L₁ L₂ ρ '' C₁ →
      let A : Set (ZMod n) :=
        univSupp (applyEquiv (Fintype.card K) n L₁ L₂ ρ ''
          { f | ∃ a : L, f = fun i => if i = 0 then a else 0 })
      ∀ (B : Set (ZMod n)), IsIndepSupp C₁ B → uniqueSumSet A B ⊆ univSupp C₂

lemma applyEquiv_sum (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (L₁ L₂ : ZMod n → L) (ρ : L ≃+* L)
    {ι : Type*} (s : Finset ι) (F : ι → ZMod n → L) :
    applyEquiv (Fintype.card K) n L₁ L₂ ρ (∑ i ∈ s, F i) =
      ∑ i ∈ s, applyEquiv (Fintype.card K) n L₁ L₂ ρ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold applyEquiv compLinPoly mapLinPoly
    funext l
    simp [Finset.sum_const_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    unfold applyEquiv
    rw [mapLinPoly_add, compLinPoly_add_left K L hn, compLinPoly_add_right K L hn]

theorem prove_claim_7 : claim_7 := by
  classical
  intro K L _ _ _ _ _ n hn hdim C₁ C₂ L₁ L₂ ρ hL₁ hL₂ hC₂
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  intro A B hB l hl
  rcases hl with ⟨⟨r, i₀⟩, ⟨hrA, hi₀B, hri₀⟩, huniq⟩
  rcases hB with ⟨h, hbij, hsub⟩
  -- Unpack r ∈ A
  have hrA' : ∃ j : ZMod n, L₁ j ≠ 0 ∧ L₂ (r - j - 0) ≠ 0 := by
    rcases hrA with ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha⟩
    exact (applyEquiv_monomial_coeff_ne_zero_iff K L hdim L₁ L₂ ρ 0 r).1 ⟨a, ha⟩
  -- Hence l = r + i₀ ∈ I_{i₀}, so there exists b : L with τ(b x^{q^{i₀}}) l ≠ 0
  have hlI : ∃ b : L, applyEquiv (Fintype.card K) n L₁ L₂ ρ (fun m => if m = i₀ then b else 0) l ≠ 0 := by
    rw [applyEquiv_monomial_coeff_ne_zero_iff K L hdim]
    rcases hrA' with ⟨j, hj1, hj2⟩
    refine ⟨j, hj1, ?_⟩
    have hidx : l - j - i₀ = r - j - 0 := by rw [← hri₀]; ring
    rwa [hidx]
  rcases hlI with ⟨b, hb⟩
  obtain ⟨a, ha⟩ := (hbij i₀ hi₀B).2 b
  obtain ⟨g, hgC₁, hgin, hgout⟩ := hsub a
  refine ⟨applyEquiv (Fintype.card K) n L₁ L₂ ρ g, by rw [hC₂]; exact ⟨g, hgC₁, rfl⟩, ?_⟩
  -- Decompose g = ∑ i : ZMod n, (fun m => if m = i then g i else 0)
  have hg_sum : g = ∑ i : ZMod n, (fun m => if m = i then g i else 0) := by
    funext m
    simp
  rw [hg_sum, applyEquiv_sum K L hdim, Finset.sum_apply]
  rw [Finset.sum_eq_single i₀]
  · rw [hgin i₀ hi₀B, ha]
    exact hb
  · intro i _ hii₀
    by_cases hiB : i ∈ B
    · by_contra hne
      have hex : ∃ c : L, applyEquiv (Fintype.card K) n L₁ L₂ ρ (fun m => if m = i then c else 0) l ≠ 0 :=
        ⟨g i, hne⟩
      rw [applyEquiv_monomial_coeff_ne_zero_iff K L hdim] at hex
      rcases hex with ⟨j, hj1, hj2⟩
      have hlmi_A : l - i ∈ univSupp (applyEquiv (Fintype.card K) n L₁ L₂ ρ ''
          { f | ∃ c : L, f = fun m => if m = 0 then c else 0 }) := by
        have h1 : ∃ c : L, applyEquiv (Fintype.card K) n L₁ L₂ ρ (fun m => if m = 0 then c else 0) (l - i) ≠ 0 := by
          rw [applyEquiv_monomial_coeff_ne_zero_iff K L hdim]
          refine ⟨j, hj1, ?_⟩
          have hidx : l - i - j - 0 = l - j - i := by ring
          rwa [hidx]
        rcases h1 with ⟨c, hc⟩
        exact ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, hc⟩
      have hpeq := huniq (l - i, i) ⟨hlmi_A, hiB, sub_add_cancel l i⟩
      exact hii₀ (congrArg Prod.snd hpeq)
    · have hgi0 : g i = 0 := hgout i hiB
      have hf0 : (fun m : ZMod n => if m = i then g i else 0) = 0 := by
        funext m; simp [hgi0]
      rw [hf0]
      unfold applyEquiv compLinPoly mapLinPoly
      simp [Finset.sum_const_zero]
  · intro hni; exact absurd (Finset.mem_univ i₀) hni

-- ============================================================================
-- Claim 8: Lemma 4.7 (le:monomial_equivalence)
-- ============================================================================

def claim_8 : Prop :=
  ∀ (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    (n : ℕ) (hn : 0 < n),
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    Module.finrank K L = n →
    ∀ (L₁ L₂ : ZMod n → L) (ρ : L ≃+* L),
      IsPermLinPoly K L L₁ → IsPermLinPoly K L L₂ →
      { f : ZMod n → L | ∃ b : L, f = fun i => if i = 0 then b else 0 } =
        applyEquiv (Fintype.card K) n L₁ L₂ ρ ''
          { f : ZMod n → L | ∃ a : L, f = fun i => if i = 0 then a else 0 } →
      ∃ (r : ZMod n) (c d : L), c ≠ 0 ∧ d ≠ 0 ∧
        L₁ = (fun i => if i = r then c else 0) ∧
        L₂ = (fun i => if i = -r then d else 0)

theorem prove_claim_8 : claim_8 := by
  intro K L _ _ _ _ _ n hn hdim L₁ L₂ ρ hL₁ hL₂ heq
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  -- Both L₁ and L₂ are nonzero (since they are permutation polynomials)
  have hL₁_ne : ∃ r : ZMod n, L₁ r ≠ 0 := by
    by_contra hall
    push_neg at hall
    have h0 : L₁ = 0 := funext hall
    have h1 := hL₁.1 (a₁ := (0 : L)) (a₂ := (1 : L)) (by rw [h0, evalLinPoly_zero]; simp)
    exact zero_ne_one h1
  have hL₂_ne : ∃ m : ZMod n, L₂ m ≠ 0 := by
    by_contra hall
    push_neg at hall
    have h0 : L₂ = 0 := funext hall
    have h1 := hL₂.1 (a₁ := (0 : L)) (a₂ := (1 : L)) (by rw [h0, evalLinPoly_zero]; simp)
    exact zero_ne_one h1
  rcases hL₁_ne with ⟨r, hr⟩
  rcases hL₂_ne with ⟨m, hm⟩
  -- For any j, k with L₁ j ≠ 0 and L₂ k ≠ 0, we must have j + k = 0!
  have hsum0 : ∀ j k : ZMod n, L₁ j ≠ 0 → L₂ k ≠ 0 → j + k = 0 := by
    intro j k hj hk
    have hl : ∃ a : L, applyEquiv (Fintype.card K) n L₁ L₂ ρ (fun i => if i = 0 then a else 0) (j + k) ≠ 0 := by
      rw [applyEquiv_monomial_coeff_ne_zero_iff K L hdim]
      refine ⟨j, hj, ?_⟩
      have hidx : j + k - j - 0 = k := by ring
      rwa [hidx]
    rcases hl with ⟨a, ha⟩
    have hmem : applyEquiv (Fintype.card K) n L₁ L₂ ρ (fun i => if i = 0 then a else 0) ∈
        { f : ZMod n → L | ∃ b : L, f = fun i => if i = 0 then b else 0 } := by
      rw [heq]; exact ⟨_, ⟨a, rfl⟩, rfl⟩
    rcases hmem with ⟨b, hb⟩
    rw [hb] at ha
    by_contra hne
    simp [hne] at ha
  have hm_eq : m = -r := eq_neg_of_add_eq_zero_right (hsum0 r m hr hm)
  subst hm_eq
  refine ⟨r, L₁ r, L₂ (-r), hr, hm, ?_, ?_⟩
  · funext i
    by_cases hir : i = r
    · subst hir; simp
    · simp only [hir, ↓reduceIte]
      by_contra hi0
      have h0 := hsum0 i (-r) hi0 hm
      exact hir (sub_eq_zero.1 (by simpa [sub_eq_add_neg] using h0))
  · funext i
    by_cases hir : i = -r
    · subst hir; simp
    · simp only [hir, ↓reduceIte]
      by_contra hi0
      have h0 := hsum0 r i hr hi0
      exact hir (eq_neg_of_add_eq_zero_right h0)



-- ============================================================================
-- Helpers for Theorems 4.8, 4.9, and 4.10
-- ============================================================================

lemma gtgCode_indepSupp_singleton (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {n k s : ℕ} [NeZero n] (hn : Module.finrank K L = n) (h : ℤ)
    (η : L) (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime n s)
    (i : Fin k) (hi : 0 < i.1 ∨ η = 0) :
    IsIndepSupp (gtgCode (Fintype.card K) n k s h η) {((s * i.1 : ℕ) : ZMod n)} := by
  let q := Fintype.card K
  refine ⟨fun _ a => a, fun _ _ => Function.bijective_id, fun a => ?_⟩
  let v : Fin k → L := fun j => if j = i then a else 0
  refine ⟨gtgPoly q n k s h η v, ⟨v, rfl⟩, ?_, ?_⟩
  · intro m hm
    rw [Set.mem_singleton_iff] at hm
    subst hm
    rw [(gtgPoly_apply_of_lt q n k s h η v hk hkn hcop).1 i]
    simp [v]
  · intro m hm
    rw [Set.mem_singleton_iff] at hm
    by_cases hmk : m = ((s * k : ℕ) : ZMod n)
    · subst hmk
      rw [(gtgPoly_apply_of_lt q n k s h η v hk hkn hcop).2.1]
      rcases hi with hipos | rfl
      · have hne : (⟨0, hk⟩ : Fin k) ≠ i := fun heq => by
          have := congrArg Fin.val heq; simp at this; omega
        simp only [v, hne, ↓reduceIte, q, frobPow_map_zero K L hn, mul_zero]
      · simp
    · by_cases hmi : ∃ j : Fin k, m = ((s * j.1 : ℕ) : ZMod n)
      · rcases hmi with ⟨j, rfl⟩
        rw [(gtgPoly_apply_of_lt q n k s h η v hk hkn hcop).1 j]
        have hji : j ≠ i := fun heq => hm (by rw [heq])
        simp [v, hji]
      · push_neg at hmi
        exact (gtgPoly_apply_of_lt q n k s h η v hk hkn hcop).2.2 m hmi hmk

lemma gtgCode_indepSupp_pair (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {n k s : ℕ} [NeZero n] (hn : Module.finrank K L = n) (h : ℤ)
    {η : L} (hη : η ≠ 0) (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime n s) :
    IsIndepSupp (gtgCode (Fintype.card K) n k s h η) {0, ((s * k : ℕ) : ZMod n)} := by
  let q := Fintype.card K
  have hsk_ne0 : ((s * k : ℕ) : ZMod n) ≠ 0 := by
    intro h0
    let u := ZMod.unitOfCoprime s hcop.symm
    have hmul : (u : ZMod n) * (k : ZMod n) = 0 := by simpa [u] using h0
    have hk0 : (k : ZMod n) = 0 := by
      have := congrArg (fun z : ZMod n => (u⁻¹ : (ZMod n)ˣ).val * z) hmul
      simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_zero] using this
    have hv := congrArg ZMod.val hk0
    rw [ZMod.val_natCast_of_lt hkn, ZMod.val_zero] at hv
    omega
  refine ⟨fun m a => if m = 0 then a else η * frobPow q n h a, ?_, fun a => ?_⟩
  · intro m hm
    rcases Set.mem_insert_iff.1 hm with rfl | hm'
    · simp only [↓reduceIte]; exact Function.bijective_id
    · rw [Set.mem_singleton_iff] at hm'
      subst hm'
      simp only [hsk_ne0, ↓reduceIte]
      have hmul : Function.Bijective (fun y : L => η * y) :=
        ⟨mul_right_injective₀ hη, fun y => ⟨η⁻¹ * y, by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hη, one_mul]⟩⟩
      exact hmul.comp (frobPow_bijective K L hn h)
  · let v : Fin k → L := fun j => if j = ⟨0, hk⟩ then a else 0
    refine ⟨gtgPoly q n k s h η v, ⟨v, rfl⟩, ?_, ?_⟩
    · intro m hm
      rcases Set.mem_insert_iff.1 hm with rfl | hm'
      · simp only [↓reduceIte]
        have h0 := (gtgPoly_apply_of_lt q n k s h η v hk hkn hcop).1 ⟨0, hk⟩
        simpa [v] using h0
      · rw [Set.mem_singleton_iff] at hm'
        subst hm'
        simp only [hsk_ne0, ↓reduceIte]
        have h1 := (gtgPoly_apply_of_lt q n k s h η v hk hkn hcop).2.1
        simpa [v] using h1
    · intro m hm
      have hm0 : m ≠ 0 := fun h0 => hm (by rw [h0]; exact Set.mem_insert _ _)
      have hmk : m ≠ ((s * k : ℕ) : ZMod n) := fun h1 => hm (by rw [h1]; exact Set.mem_insert_of_mem _ rfl)
      by_cases hmi : ∃ j : Fin k, m = ((s * j.1 : ℕ) : ZMod n)
      · rcases hmi with ⟨j, rfl⟩
        rw [(gtgPoly_apply_of_lt q n k s h η v hk hkn hcop).1 j]
        have hj0 : j ≠ ⟨0, hk⟩ := fun heq => hm0 (by rw [heq]; simp)
        simp [v, hj0]
      · push_neg at hmi
        exact (gtgPoly_apply_of_lt q n k s h η v hk hkn hcop).2.2 m hmi hmk

lemma gtgCode_univSupp_sub_zero (q n k t : ℕ) [NeZero n] (h : ℤ) {L : Type*} [Field L]
    (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime n t) :
    univSupp (gtgCode q n k t h (0 : L)) ⊆ { m | ∃ i : Fin k, m = ((t * i.1 : ℕ) : ZMod n) } := by
  intro m hm
  rcases hm with ⟨_, ⟨a, rfl⟩, hne⟩
  by_contra hnot
  simp only [Set.mem_setOf_eq, not_exists] at hnot
  apply hne
  by_cases hmk : m = ((t * k : ℕ) : ZMod n)
  · subst hmk
    rw [(gtgPoly_apply_of_lt q n k t h (0 : L) a hk hkn hcop).2.1, zero_mul]
  · exact (gtgPoly_apply_of_lt q n k t h (0 : L) a hk hkn hcop).2.2 m hnot hmk

lemma gtgCode_univSupp_sub_general (q n k t : ℕ) [NeZero n] (h : ℤ) {L : Type*} [Field L]
    (θ : L) (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime n t) :
    univSupp (gtgCode q n k t h θ) ⊆ { m | ∃ i : Fin (k + 1), m = ((t * i.1 : ℕ) : ZMod n) } := by
  intro m hm
  rcases hm with ⟨_, ⟨a, rfl⟩, hne⟩
  by_contra hnot
  simp only [Set.mem_setOf_eq, not_exists] at hnot
  apply hne
  have h1 : ∀ i : Fin k, m ≠ ((t * i.1 : ℕ) : ZMod n) := fun i => hnot ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  have h2 : m ≠ ((t * k : ℕ) : ZMod n) := hnot ⟨k, Nat.lt_succ_self k⟩
  exact (gtgPoly_apply_of_lt q n k t h θ a hk hkn hcop).2.2 m h1 h2

lemma applyEquiv_A_nonempty (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {n : ℕ} [NeZero n] (hn : Module.finrank K L = n)
    {L₁ L₂ : ZMod n → L} (ρ : L ≃+* L) (hL₁ : IsPermLinPoly K L L₁) (hL₂ : IsPermLinPoly K L L₂) :
    ∃ j : ZMod n, j ∈ univSupp (applyEquiv (Fintype.card K) n L₁ L₂ ρ ''
      { f | ∃ a : L, f = fun i => if i = 0 then a else 0 }) := by
  have h1 : ∃ r : ZMod n, L₁ r ≠ 0 := by
    by_contra hall; push_neg at hall
    have h0 : L₁ = 0 := funext hall
    exact zero_ne_one (hL₁.1 (a₁ := (0 : L)) (a₂ := (1 : L)) (by rw [h0, evalLinPoly_zero]; simp))
  have h2 : ∃ m : ZMod n, L₂ m ≠ 0 := by
    by_contra hall; push_neg at hall
    have h0 : L₂ = 0 := funext hall
    exact zero_ne_one (hL₂.1 (a₁ := (0 : L)) (a₂ := (1 : L)) (by rw [h0, evalLinPoly_zero]; simp))
  rcases h1 with ⟨r, hr⟩
  rcases h2 with ⟨m, hm⟩
  have hex : ∃ a : L, applyEquiv (Fintype.card K) n L₁ L₂ ρ (fun i => if i = 0 then a else 0) (r + m) ≠ 0 := by
    rw [applyEquiv_monomial_coeff_ne_zero_iff K L hn]
    refine ⟨r, hr, ?_⟩
    have hidx : r + m - r - 0 = m := by ring
    rwa [hidx]
  rcases hex with ⟨a, ha⟩
  exact ⟨r + m, _, ⟨_, ⟨a, rfl⟩, rfl⟩, ha⟩

lemma uniqueSumSet_singleton {n : ℕ} (A : Set (ZMod n)) (b : ZMod n) :
    uniqueSumSet A {b} = (fun a => a + b) '' A := by
  ext k
  simp only [uniqueSumSet, Set.mem_setOf_eq, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨a, b'⟩, ⟨ha, rfl, rfl⟩, _⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(a, b), ⟨ha, rfl, rfl⟩, ?_⟩
    rintro ⟨a', b'⟩ ⟨_, rfl, heq⟩
    exact Prod.ext (add_right_cancel heq) rfl

lemma gtgCode_equiv_dual_reduce (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {n k s t : ℕ} [NeZero n] (hn : Module.finrank K L = n)
    (hk : 0 < k) (hkn : k < n) (hs : Nat.Coprime n s) (ht : Nat.Coprime n t)
    (g h : ℤ) (η θ : L)
    (heq : CodeEquiv K L (gtgCode (Fintype.card K) n k s g η) (gtgCode (Fintype.card K) n k t h θ)) :
    CodeEquiv K L
      (gtgCode (Fintype.card K) n (n - k) s ((n : ℤ) - g) (-η))
      (gtgCode (Fintype.card K) n (n - k) t ((n : ℤ) - h) (-θ)) := by
  have h1 := gtgCode_delsarteDual_equiv K L hn hk hkn hs g η
  have h2 := codeEquiv_delsarteDual K L hn heq
  have h3 := gtgCode_delsarteDual_equiv K L hn hk hkn ht h θ
  exact codeEquiv_trans K L hn (codeEquiv_symm K L hn h1) (codeEquiv_trans K L hn h2 h3)

-- Combinatorial modular arithmetic helpers for Theorems 4.8 and 4.9

lemma coprime_ne_pm_implies_ge_five {n s t : ℕ} [NeZero n]
    (hs : Nat.Coprime n s) (ht : Nat.Coprime n t)
    (hne1 : (s : ZMod n) ≠ (t : ZMod n)) (hne2 : (s : ZMod n) ≠ -(t : ZMod n)) : 5 ≤ n := by
  by_contra hlt
  push_neg at hlt
  have hpos := NeZero.pos n
  interval_cases n
  · exact hne1 (Subsingleton.elim _ _)
  · have hs1 : (s : ZMod 2) = 1 := by
      have : s % 2 = 1 := Nat.odd_iff.1 (Nat.coprime_two_left.1 hs)
      have hval : ((s : ZMod 2)).val = 1 := by rw [ZMod.val_natCast, this]
      exact ZMod.val_injective 2 hval
    have ht1 : (t : ZMod 2) = 1 := by
      have : t % 2 = 1 := Nat.odd_iff.1 (Nat.coprime_two_left.1 ht)
      have hval : ((t : ZMod 2)).val = 1 := by rw [ZMod.val_natCast, this]
      exact ZMod.val_injective 2 hval
    exact hne1 (hs1.trans ht1.symm)
  · haveI : Nontrivial (ZMod 3) := ⟨⟨0, 1, by decide⟩⟩
    have hsu : IsUnit (s : ZMod 3) := (ZMod.isUnit_iff_coprime s 3).2 hs.symm
    have htu : IsUnit (t : ZMod 3) := (ZMod.isUnit_iff_coprime t 3).2 ht.symm
    have hfin : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → False := by decide
    exact hfin (s : ZMod 3) (t : ZMod 3) hsu.ne_zero htu.ne_zero hne1 hne2
  · have hsodd : s % 2 = 1 := by
      have h2 : Nat.Coprime 2 s := Nat.Coprime.coprime_dvd_left (by norm_num : 2 ∣ 4) hs
      exact Nat.odd_iff.1 (Nat.coprime_two_left.1 h2)
    have htodd : t % 2 = 1 := by
      have h2 : Nat.Coprime 2 t := Nat.Coprime.coprime_dvd_left (by norm_num : 2 ∣ 4) ht
      exact Nat.odd_iff.1 (Nat.coprime_two_left.1 h2)
    have hs13 : (s : ZMod 4) = 1 ∨ (s : ZMod 4) = 3 := by
      have hmod : s % 4 = 1 ∨ s % 4 = 3 := by omega
      rcases hmod with h | h
      · left; apply ZMod.val_injective 4; rw [ZMod.val_natCast, h]; rfl
      · right; apply ZMod.val_injective 4; rw [ZMod.val_natCast, h]; rfl
    have ht13 : (t : ZMod 4) = 1 ∨ (t : ZMod 4) = 3 := by
      have hmod : t % 4 = 1 ∨ t % 4 = 3 := by omega
      rcases hmod with h | h
      · left; apply ZMod.val_injective 4; rw [ZMod.val_natCast, h]; rfl
      · right; apply ZMod.val_injective 4; rw [ZMod.val_natCast, h]; rfl
    rcases hs13 with hs1 | hs3 <;> rcases ht13 with ht1 | ht3
    · exact hne1 (hs1.trans ht1.symm)
    · exact hne2 (by rw [hs1, ht3]; decide)
    · exact hne2 (by rw [hs3, ht1]; decide)
    · exact hne1 (hs3.trans ht3.symm)

lemma zmod_step_induction {n : ℕ} [NeZero n] (k bound : ℕ) (u l : ZMod n)
    (hu : u.val ≤ bound) (hl_bound : bound + l.val < n)
    (hstep : ∀ i < k, (u + l * (i : ZMod n)).val ≤ bound) :
    ∀ i < k, (u + l * (i : ZMod n)).val = u.val + l.val * i ∧ u.val + l.val * i ≤ bound := by
  intro i
  induction i with
  | zero =>
    intro hi
    simp [hu]
  | succ i ih =>
    intro hi
    obtain ⟨hval_i, hle_i⟩ := ih (Nat.lt_of_succ_lt hi)
    have hlt_n : (u + l * (i : ZMod n)).val + l.val < n := by omega
    have hcast_eq : u + l * ((i + 1 : ℕ) : ZMod n) = (((u + l * (i : ZMod n)).val + l.val : ℕ) : ZMod n) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    have hval_succ : (u + l * ((i + 1 : ℕ) : ZMod n)).val = u.val + l.val * (i + 1) := by
      rw [hcast_eq, ZMod.val_natCast_of_lt hlt_n, hval_i]
      ring
    have hle_succ : u.val + l.val * (i + 1) ≤ bound := by
      rw [← hval_succ]; exact hstep (i + 1) hi
    exact ⟨hval_succ, hle_succ⟩

lemma thm48_a_comb {n k : ℕ} [NeZero n] (hk2 : 2 ≤ k) (hkn : 2 * k ≤ n)
    (l u : ZMod n) (hl_unit : IsUnit l) (hl1 : l ≠ 1) (hlm1 : l ≠ -1)
    (hsub : ∀ i < k, (u + l * (i : ZMod n)).val < k) : False := by
  haveI : Fact (1 < n) := ⟨by omega⟩
  have hl_ne0 : l ≠ 0 := hl_unit.ne_zero
  have hl_val_pos : 0 < l.val := Nat.pos_of_ne_zero (fun h => hl_ne0 (by
    have := congrArg (Nat.cast : ℕ → ZMod n) h; simpa using this))
  have hl_val_ne1 : l.val ≠ 1 := fun h => hl1 (by
    have := congrArg (Nat.cast : ℕ → ZMod n) h; simpa using this)
  have hl_val_nem1 : l.val ≠ n - 1 := by
    intro h
    apply hlm1
    have h1 : (l.val : ZMod n) + ((1 : ℕ) : ZMod n) = 0 := by
      rw [h, ← Nat.cast_add, Nat.sub_add_cancel (NeZero.pos n), ZMod.natCast_self]
    simp only [Nat.cast_one, ZMod.natCast_zmod_val] at h1
    exact eq_neg_of_add_eq_zero_left h1
  -- Reduce to l.val ≤ n / 2 by replacing (l, u) with (-l, u + l * (k - 1)) if l.val > n / 2
  suffices hmain : ∀ (l' u' : ZMod n), 2 ≤ l'.val → l'.val ≤ n / 2 →
      (∀ i < k, (u' + l' * (i : ZMod n)).val < k) → False by
    by_cases hle : l.val ≤ n / 2
    · exact hmain l u (by omega) hle hsub
    · have hlt_l := l.val_lt
      have hml_val : (-l).val = n - l.val := by
        have hsum : ((-l).val : ZMod n) + (l.val : ZMod n) = 0 := by simp
        have hsum2 : ((n - l.val : ℕ) : ZMod n) + (l.val : ZMod n) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hlt_l), ZMod.natCast_self]
        have heq : ((-l).val : ZMod n) = ((n - l.val : ℕ) : ZMod n) := by linear_combination hsum - hsum2
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt ((-l).val_lt), ZMod.val_natCast_of_lt (by omega)] at hv
        exact hv
      have hsub' : ∀ i < k, ((u + l * ((k - 1 : ℕ) : ZMod n)) + (-l) * (i : ZMod n)).val < k := by
        intro i hi
        have hidx : (u + l * ((k - 1 : ℕ) : ZMod n)) + (-l) * (i : ZMod n) =
            u + l * ((k - 1 - i : ℕ) : ZMod n) := by
          have h1 : ((k - 1 - i : ℕ) : ZMod n) + (i : ZMod n) = ((k - 1 : ℕ) : ZMod n) := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
          linear_combination -l * h1
        rw [hidx]
        exact hsub (k - 1 - i) (by omega)
      exact hmain (-l) (u + l * ((k - 1 : ℕ) : ZMod n)) (by omega) (by omega) hsub'
  intro l' u' hl2 hlhalf hsub'
  have hu0 : u'.val ≤ k - 1 := Nat.le_sub_one_of_lt (by simpa using hsub' 0 (by omega))
  have hstep : ∀ i < k, (u' + l' * (i : ZMod n)).val ≤ k - 1 := fun i hi =>
    Nat.le_sub_one_of_lt (hsub' i hi)
  have hres := zmod_step_induction k (k - 1) u' l' hu0 (by omega) hstep (k - 1) (by omega)
  have h1 : 2 * (k - 1) ≤ l'.val * (k - 1) := Nat.mul_le_mul_right _ hl2
  omega

lemma thm48_b_comb {n k : ℕ} [NeZero n] (hk3 : 3 ≤ k) (hkn : 2 * k ≤ n)
    (l u : ZMod n) (hl_unit : IsUnit l) (hl1 : l ≠ 1) (hlm1 : l ≠ -1)
    (hsub : ∀ i < k, (u + l * (i : ZMod n)).val ≤ k) : False := by
  have hn6 : 6 ≤ n := by omega
  haveI : Fact (1 < n) := ⟨by omega⟩
  have hl_ne0 : l ≠ 0 := hl_unit.ne_zero
  have hl_val_pos : 0 < l.val := Nat.pos_of_ne_zero (fun h => hl_ne0 (by
    have := congrArg (Nat.cast : ℕ → ZMod n) h; simpa using this))
  have hl_val_ne1 : l.val ≠ 1 := fun h => hl1 (by
    have := congrArg (Nat.cast : ℕ → ZMod n) h; simpa using this)
  have hl_val_nem1 : l.val ≠ n - 1 := by
    intro h; apply hlm1
    have h1 : (l.val : ZMod n) + ((1 : ℕ) : ZMod n) = 0 := by
      rw [h, ← Nat.cast_add, Nat.sub_add_cancel (NeZero.pos n), ZMod.natCast_self]
    simp only [Nat.cast_one, ZMod.natCast_zmod_val] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hcop_l : Nat.Coprime l.val n := by
    rw [← ZMod.isUnit_iff_coprime]
    simpa using hl_unit
  -- Note l.val ≠ n / 2 when n is even since n / 2 ≥ 3 would divide gcd(l.val, n) = 1
  have hl_ne_half : 2 * l.val ≠ n := by
    intro h
    have hdvd1 : l.val ∣ n := ⟨2, by omega⟩
    have hdvd2 : l.val ∣ Nat.gcd l.val n := Nat.dvd_gcd dvd_rfl hdvd1
    rw [hcop_l.gcd_eq_one] at hdvd2
    have hle1 := Nat.le_of_dvd Nat.zero_lt_one hdvd2
    omega
  suffices hmain : ∀ (l' u' : ZMod n), 2 ≤ l'.val → 2 * l'.val < n →
      (∀ i < k, (u' + l' * (i : ZMod n)).val ≤ k) → False by
    by_cases hlt : 2 * l.val < n
    · exact hmain l u (by omega) hlt hsub
    · have hlt' := l.val_lt
      have hml_val : (-l).val = n - l.val := by
        have hsum : ((-l).val : ZMod n) + (l.val : ZMod n) = 0 := by simp
        have hsum2 : ((n - l.val : ℕ) : ZMod n) + (l.val : ZMod n) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hlt'), ZMod.natCast_self]
        have heq : ((-l).val : ZMod n) = ((n - l.val : ℕ) : ZMod n) := by linear_combination hsum - hsum2
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt ((-l).val_lt), ZMod.val_natCast_of_lt (by omega)] at hv
        exact hv
      have hsub' : ∀ i < k, ((u + l * ((k - 1 : ℕ) : ZMod n)) + (-l) * (i : ZMod n)).val ≤ k := by
        intro i hi
        have hidx : (u + l * ((k - 1 : ℕ) : ZMod n)) + (-l) * (i : ZMod n) =
            u + l * ((k - 1 - i : ℕ) : ZMod n) := by
          have h1 : ((k - 1 - i : ℕ) : ZMod n) + (i : ZMod n) = ((k - 1 : ℕ) : ZMod n) := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
          linear_combination -l * h1
        rw [hidx]
        exact hsub (k - 1 - i) (by omega)
      exact hmain (-l) (u + l * ((k - 1 : ℕ) : ZMod n)) (by omega) (by omega) hsub'
  intro l' u' hl2 hlhalf hsub'
  have hu0 : u'.val ≤ k := by simpa using hsub' 0 (by omega)
  have hres := zmod_step_induction k k u' l' hu0 (by omega) hsub' (k - 1) (by omega)
  have h1 : 2 * (k - 1) ≤ l'.val * (k - 1) := Nat.mul_le_mul_right _ hl2
  omega

lemma thm48_c_comb {n k : ℕ} [NeZero n] (hk3 : 3 ≤ k) (hkn : 2 * k ≤ n)
    (l : ZMod n) (hl_unit : IsUnit l) (hl1 : l ≠ 1) (hlm1 : l ≠ -1)
    (A : Set (ZMod n)) (hAne : A.Nonempty)
    (hsingle : ∀ a ∈ A, ∀ i : ℕ, 1 ≤ i → i < k → (a + l * (i : ZMod n)).val ≤ k)
    (hpair : ∀ m ∈ uniqueSumSet A {0, l * (k : ZMod n)}, m.val ≤ k) : False := by
  have hn6 : 6 ≤ n := by omega
  haveI : Fact (1 < n) := ⟨by omega⟩
  have hl_ne0 : l ≠ 0 := hl_unit.ne_zero
  have hl_val_pos : 0 < l.val := Nat.pos_of_ne_zero (fun h => hl_ne0 (by
    have := congrArg (Nat.cast : ℕ → ZMod n) h; simpa using this))
  have hl_val_ne1 : l.val ≠ 1 := fun h => hl1 (by
    have := congrArg (Nat.cast : ℕ → ZMod n) h; simpa using this)
  have hl_val_nem1 : l.val ≠ n - 1 := by
    intro h; apply hlm1
    have h1 : (l.val : ZMod n) + ((1 : ℕ) : ZMod n) = 0 := by
      rw [h, ← Nat.cast_add, Nat.sub_add_cancel (NeZero.pos n), ZMod.natCast_self]
    simp only [Nat.cast_one, ZMod.natCast_zmod_val] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hcop_l : Nat.Coprime l.val n := by
    rw [← ZMod.isUnit_iff_coprime]
    simpa using hl_unit
  have hl_ne_half : 2 * l.val ≠ n := by
    intro h
    have hdvd1 : l.val ∣ n := ⟨2, by omega⟩
    have hdvd2 : l.val ∣ Nat.gcd l.val n := Nat.dvd_gcd dvd_rfl hdvd1
    rw [hcop_l.gcd_eq_one] at hdvd2
    have hle1 := Nat.le_of_dvd Nat.zero_lt_one hdvd2
    omega
  suffices hmain : ∀ (l' : ZMod n) (A' : Set (ZMod n)),
      IsUnit l' → 2 ≤ l'.val → 2 * l'.val < n → A'.Nonempty →
      (∀ a ∈ A', ∀ i : ℕ, 1 ≤ i → i < k → (a + l' * (i : ZMod n)).val ≤ k) →
      (∀ m ∈ uniqueSumSet A' {0, l' * (k : ZMod n)}, m.val ≤ k) → False by
    by_cases hlt : 2 * l.val < n
    · exact hmain l A hl_unit (by omega) hlt hAne hsingle hpair
    · have hlt' := l.val_lt
      have hml_val : (-l).val = n - l.val := by
        have hsum : ((-l).val : ZMod n) + (l.val : ZMod n) = 0 := by simp
        have hsum2 : ((n - l.val : ℕ) : ZMod n) + (l.val : ZMod n) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hlt'), ZMod.natCast_self]
        have heq : ((-l).val : ZMod n) = ((n - l.val : ℕ) : ZMod n) := by linear_combination hsum - hsum2
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt ((-l).val_lt), ZMod.val_natCast_of_lt (by omega)] at hv
        exact hv
      let A' : Set (ZMod n) := (fun a => a + l * (k : ZMod n)) '' A
      have hA'ne : A'.Nonempty := hAne.image _
      have hsingle' : ∀ a' ∈ A', ∀ i : ℕ, 1 ≤ i → i < k → (a' + (-l) * (i : ZMod n)).val ≤ k := by
        rintro _ ⟨a, ha, rfl⟩ i hi1 hik
        have hidx : (a + l * (k : ZMod n)) + (-l) * (i : ZMod n) = a + l * ((k - i : ℕ) : ZMod n) := by
          have h1 : ((k - i : ℕ) : ZMod n) + (i : ZMod n) = (k : ZMod n) := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hik)]
          linear_combination -l * h1
        rw [hidx]
        exact hsingle a ha (k - i) (by omega) (by omega)
      have hpair' : ∀ m ∈ uniqueSumSet A' {0, (-l) * (k : ZMod n)}, m.val ≤ k := by
        intro m hm
        apply hpair m
        rcases hm with ⟨⟨a', b'⟩, ⟨⟨a, ha, rfl⟩, hb', hsum⟩, huniq⟩
        have hmap : ∀ x y : ZMod n,
            (x ∈ A ∧ y ∈ ({0, l * (k : ZMod n)} : Set (ZMod n)) ∧ x + y = m) ↔
            ((x + l * (k : ZMod n)) ∈ A' ∧ (y - l * (k : ZMod n)) ∈ ({0, (-l) * (k : ZMod n)} : Set (ZMod n)) ∧
              (x + l * (k : ZMod n)) + (y - l * (k : ZMod n)) = m) := by
          intro x y
          constructor
          · rintro ⟨hx, hy, hxy⟩
            refine ⟨⟨x, hx, rfl⟩, ?_, by linear_combination hxy⟩
            rcases Set.mem_insert_iff.1 hy with rfl | hy'
            · right; simp
            · rw [Set.mem_singleton_iff] at hy'; subst hy'; left; simp
          · rintro ⟨⟨x', hx', hxx'⟩, hy', hxy'⟩
            have hxeq : x' = x := add_right_cancel hxx'
            subst hxeq
            refine ⟨hx', ?_, by linear_combination hxy'⟩
            rcases Set.mem_insert_iff.1 hy' with h0 | h1
            · right; rw [Set.mem_singleton_iff]; linear_combination h0
            · rw [Set.mem_singleton_iff] at h1; left; linear_combination h1
        refine ⟨(a, b' + l * (k : ZMod n)), ?_, ?_⟩
        · dsimp only
          rw [hmap, add_sub_cancel_right]
          exact ⟨⟨a, ha, rfl⟩, hb', hsum⟩
        · rintro ⟨x, y⟩ hxy
          dsimp only at hxy
          rw [hmap] at hxy
          have hpeq := huniq (x + l * (k : ZMod n), y - l * (k : ZMod n)) hxy
          have h1 := congrArg Prod.fst hpeq
          have h2 := congrArg Prod.snd hpeq
          exact Prod.ext (add_right_cancel h1) (by linear_combination h2)
      exact hmain (-l) A' hl_unit.neg (by omega) (by omega) hA'ne hsingle' hpair'
  intro l' A' hl'u hl'2 hl'half hA'ne hsingle' hpair'
  have hcop_l' : Nat.Coprime l'.val n := by
    rw [← ZMod.isUnit_iff_coprime]
    simpa using hl'u
  -- For EVERY a ∈ A', (a + l').val + l'.val * (k - 2) ≤ k!
  have hbound_all : ∀ a ∈ A', (a + l').val + l'.val * (k - 2) ≤ k := by
    intro a ha
    have hv0 : (a + l').val ≤ k := by simpa using hsingle' a ha 1 le_rfl (by omega)
    have hstep : ∀ i < k - 1, ((a + l') + l' * (i : ZMod n)).val ≤ k := by
      intro i hi
      have hidx : (a + l') + l' * (i : ZMod n) = a + l' * ((i + 1 : ℕ) : ZMod n) := by push_cast; ring
      rw [hidx]
      exact hsingle' a ha (i + 1) (by omega) (by omega)
    exact (zmod_step_induction (k - 1) k (a + l') l' hv0 (by omega) hstep (k - 2) (by omega)).2
  rcases hA'ne with ⟨a₀, ha₀⟩
  have hb₀ := hbound_all a₀ ha₀
  have h2k : 2 * (k - 2) ≤ l'.val * (k - 2) := Nat.mul_le_mul_right _ hl'2
  have hk_le4 : k ≤ 4 := by omega
  have hval_neg : ∀ m : ℕ, 0 < m → m < n → (-(m : ZMod n)).val = n - m := by
    intro m hm hmn
    have hsum : ((-(m : ZMod n)).val : ZMod n) + (m : ZMod n) = 0 := by simp
    have hsum2 : ((n - m : ℕ) : ZMod n) + (m : ZMod n) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hmn), ZMod.natCast_self]
    have heq : ((-(m : ZMod n)).val : ZMod n) = ((n - m : ℕ) : ZMod n) := by linear_combination hsum - hsum2
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt ((-(m : ZMod n)).val_lt), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  have hk_cases : k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl
  · -- k = 3: (a + l').val + l'.val ≤ 3, so l'.val = 2 or l'.val = 3
    have hl'le3 : l'.val ≤ 3 := by omega
    have hl'cases : l'.val = 2 ∨ l'.val = 3 := by omega
    rcases hl'cases with hl'eq2 | hl'eq3
    · -- l'.val = 2, gcd(2, n) = 1 and n ≥ 6 => n ≥ 7
      have hn7 : 7 ≤ n := by
        by_contra hlt
        have hn6' : n = 6 := by omega
        subst hn6'
        rw [hl'eq2] at hcop_l'
        norm_num at hcop_l'
      have hl'z : l' = 2 := by
        have := congrArg (Nat.cast : ℕ → ZMod n) hl'eq2; simpa using this
      -- Every a ∈ A' has (a + 2).val ≤ 1, so a ∈ {-2, -1}
      have hA'sub : ∀ a ∈ A', a = -2 ∨ a = -1 := by
        intro a ha
        have hb := hbound_all a ha
        rw [hl'eq2] at hb
        have hval1 : (a + l').val = 0 ∨ (a + l').val = 1 := by omega
        rcases hval1 with h0 | h1
        · left
          have hz : a + l' = 0 := by have := congrArg (Nat.cast : ℕ → ZMod n) h0; simpa using this
          rw [hl'z] at hz; linear_combination hz
        · right
          have hz : a + l' = 1 := by have := congrArg (Nat.cast : ℕ → ZMod n) h1; simpa using this
          rw [hl'z] at hz; linear_combination hz
      have h6ne0 : (6 : ZMod n) ≠ 0 := by
        intro h0
        have hv := congrArg ZMod.val (show ((6 : ℕ) : ZMod n) = 0 from h0)
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
        omega
      have h5ne0 : (5 : ZMod n) ≠ 0 := by
        intro h0
        have hv := congrArg ZMod.val (show ((5 : ℕ) : ZMod n) = 0 from h0)
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
        omega
      by_cases hm1 : (-1 : ZMod n) ∈ A'
      · have hm1_in : (-1 : ZMod n) ∈ uniqueSumSet A' {0, l' * (3 : ZMod n)} := by
          refine ⟨(-1, 0), ⟨hm1, Set.mem_insert _ _, by ring⟩, ?_⟩
          rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
          rcases Set.mem_insert_iff.1 hy with rfl | hy'
          · exact Prod.ext (by linear_combination hxy) rfl
          · rw [Set.mem_singleton_iff] at hy'; subst hy'
            rw [hl'z] at hxy
            rcases hA'sub x hx with rfl | rfl
            · exfalso; apply h5ne0; linear_combination hxy
            · exfalso; apply h6ne0; linear_combination hxy
        have hle := hpair' (-1) hm1_in
        have hv := hval_neg 1 (by norm_num) (by omega)
        simp only [Nat.cast_one] at hv
        omega
      · have hm2 : (-2 : ZMod n) ∈ A' := ((hA'sub a₀ ha₀).resolve_right (fun h => hm1 (h ▸ ha₀))) ▸ ha₀
        have hm2_in : (-2 : ZMod n) ∈ uniqueSumSet A' {0, l' * (3 : ZMod n)} := by
          refine ⟨(-2, 0), ⟨hm2, Set.mem_insert _ _, by ring⟩, ?_⟩
          rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
          rcases Set.mem_insert_iff.1 hy with rfl | hy'
          · exact Prod.ext (by linear_combination hxy) rfl
          · rw [Set.mem_singleton_iff] at hy'; subst hy'
            rw [hl'z] at hxy
            have hx2 : x = -2 := (hA'sub x hx).resolve_right (fun h => hm1 (h ▸ hx))
            subst hx2
            exfalso; apply h6ne0; linear_combination hxy
        have hle := hpair' (-2) hm2_in
        have hv := hval_neg 2 (by norm_num) (by omega)
        simp only [Nat.cast_ofNat] at hv
        omega
    · -- l'.val = 3, gcd(3, n) = 1 and n ≥ 6 => n ≥ 7
      have hn7 : 7 ≤ n := by
        by_contra hlt
        have hn6' : n = 6 := by omega
        subst hn6'
        rw [hl'eq3] at hcop_l'
        norm_num at hcop_l'
      have hl'z : l' = 3 := by
        have := congrArg (Nat.cast : ℕ → ZMod n) hl'eq3; simpa using this
      have hA'eq : ∀ a ∈ A', a = -3 := by
        intro a ha
        have hb := hbound_all a ha
        rw [hl'eq3] at hb
        have h0 : (a + l').val = 0 := by omega
        have hz : a + l' = 0 := by have := congrArg (Nat.cast : ℕ → ZMod n) h0; simpa using this
        rw [hl'z] at hz; linear_combination hz
      have hm3 : (-3 : ZMod n) ∈ A' := hA'eq a₀ ha₀ ▸ ha₀
      have h9ne0 : (9 : ZMod n) ≠ 0 := by
        intro h0
        have hdvd : n ∣ 9 := (ZMod.natCast_eq_zero_iff 9 n).1 h0
        have h3n : 3 ∣ n := by
          rcases hdvd with ⟨q, hq⟩
          have hq1 : q = 1 := by nlinarith
          have hn9 : n = 9 := by nlinarith
          rw [hn9]; norm_num
        have hd : 3 ∣ Nat.gcd 3 n := Nat.dvd_gcd dvd_rfl h3n
        rw [← hl'eq3, hcop_l'.gcd_eq_one] at hd
        have hle1 := Nat.le_of_dvd Nat.zero_lt_one hd
        omega
      have hm3_in : (-3 : ZMod n) ∈ uniqueSumSet A' {0, l' * (3 : ZMod n)} := by
        refine ⟨(-3, 0), ⟨hm3, Set.mem_insert _ _, by ring⟩, ?_⟩
        rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
        rcases Set.mem_insert_iff.1 hy with rfl | hy'
        · exact Prod.ext (by linear_combination hxy) rfl
        · rw [Set.mem_singleton_iff] at hy'; subst hy'
          rw [hl'z, hA'eq x hx] at hxy
          exfalso; apply h9ne0; linear_combination hxy
      have hle := hpair' (-3) hm3_in
      have hv := hval_neg 3 (by norm_num) (by omega)
      simp only [Nat.cast_ofNat] at hv
      omega
  · -- k = 4: (a + l').val + 2 * l'.val ≤ 4 => l'.val = 2, (a + l').val = 0, n ≥ 8 and gcd(2, n) = 1 => n ≥ 9
    have hl'eq2 : l'.val = 2 := by omega
    have hn9 : 9 ≤ n := by
      by_contra hlt
      have hn8 : n = 8 := by omega
      subst hn8
      rw [hl'eq2] at hcop_l'
      norm_num at hcop_l'
    have hl'z : l' = 2 := by
      have := congrArg (Nat.cast : ℕ → ZMod n) hl'eq2; simpa using this
    have hA'eq : ∀ a ∈ A', a = -2 := by
      intro a ha
      have hb := hbound_all a ha
      rw [hl'eq2] at hb
      have h0 : (a + l').val = 0 := by omega
      have hz : a + l' = 0 := by have := congrArg (Nat.cast : ℕ → ZMod n) h0; simpa using this
      rw [hl'z] at hz; linear_combination hz
    have hm2 : (-2 : ZMod n) ∈ A' := hA'eq a₀ ha₀ ▸ ha₀
    have h8ne0 : (8 : ZMod n) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val (show ((8 : ℕ) : ZMod n) = 0 from h0)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      omega
    have hm2_in : (-2 : ZMod n) ∈ uniqueSumSet A' {0, l' * (4 : ZMod n)} := by
      refine ⟨(-2, 0), ⟨hm2, Set.mem_insert _ _, by ring⟩, ?_⟩
      rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
      rcases Set.mem_insert_iff.1 hy with rfl | hy'
      · exact Prod.ext (by linear_combination hxy) rfl
      · rw [Set.mem_singleton_iff] at hy'; subst hy'
        rw [hl'z, hA'eq x hx] at hxy
        exfalso; apply h8ne0; linear_combination hxy
    have hle := hpair' (-2) hm2_in
    have hv := hval_neg 2 (by norm_num) (by omega)
    simp only [Nat.cast_ofNat] at hv
    omega

-- ============================================================================
-- Claim 9: Theorem 4.8 (th:main_inequivalence_1)
-- ============================================================================

def claim_9 : Prop :=
  ∀ (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    (n k s t g h : ℕ) (hn : 0 < n) (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) (hg : 0 < g) (hh : 0 < h),
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    Nat.Coprime n s → Nat.Coprime n t → Module.finrank K L = n →
    ∀ (η θ : L),
      normPow (Fintype.card K) s n η ≠ (-1 : L) ^ (n * k) →
      normPow (Fintype.card K) t n θ ≠ (-1 : L) ^ (n * k) →
      (s : ZMod n) ≠ (t : ZMod n) → (s : ZMod n) ≠ -(t : ZMod n) →
      ((η = 0 → θ = 0 → 1 < k → k + 1 < n →
          ¬ CodeEquiv K L
            (gtgCode (Fintype.card K) n k s (g : ℤ) η)
            (gtgCode (Fintype.card K) n k t (h : ℤ) θ)) ∧
       (η = 0 → θ ≠ 0 → 2 < k → k + 2 < n →
          ¬ CodeEquiv K L
            (gtgCode (Fintype.card K) n k s (g : ℤ) η)
            (gtgCode (Fintype.card K) n k t (h : ℤ) θ)) ∧
       (η ≠ 0 → θ ≠ 0 → 2 < k → k + 2 < n →
          ¬ CodeEquiv K L
            (gtgCode (Fintype.card K) n k s (g : ℤ) η)
            (gtgCode (Fintype.card K) n k t (h : ℤ) θ)))

lemma thm48_a_of_le_half (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n k s t : ℕ} [NeZero n] (hn : Module.finrank K L = n)
    (hs : Nat.Coprime n s) (ht : Nat.Coprime n t)
    (hne1 : (s : ZMod n) ≠ (t : ZMod n)) (hne2 : (s : ZMod n) ≠ -(t : ZMod n))
    (hk2 : 2 ≤ k) (h2k : 2 * k ≤ n) (g h : ℤ)
    (heq : CodeEquiv K L (gtgCode (Fintype.card K) n k s g (0 : L))
      (gtgCode (Fintype.card K) n k t h (0 : L))) : False := by
  rcases heq with ⟨L₁, L₂, ρ, hL₁, hL₂, hC₂⟩
  obtain ⟨j, hjA⟩ := applyEquiv_A_nonempty K L hn ρ hL₁ hL₂
  let ut := ZMod.unitOfCoprime t ht.symm
  let us := ZMod.unitOfCoprime s hs.symm
  let l : ZMod n := (ut⁻¹ : (ZMod n)ˣ).val * (s : ZMod n)
  let u : ZMod n := (ut⁻¹ : (ZMod n)ˣ).val * j
  have hl_unit : IsUnit l := by
    have : l = ((ut⁻¹ * us : (ZMod n)ˣ) : ZMod n) := by rfl
    rw [this]; exact Units.isUnit _
  have hl1 : l ≠ 1 := by
    intro h1
    apply hne1
    have hmul := congrArg (fun z : ZMod n => (ut : ZMod n) * z) h1
    dsimp only [l] at hmul
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one] at hmul
    exact hmul
  have hlm1 : l ≠ -1 := by
    intro h1
    apply hne2
    have hmul := congrArg (fun z : ZMod n => (ut : ZMod n) * z) h1
    dsimp only [l] at hmul
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_neg_one] at hmul
    exact hmul
  have hsub : ∀ i < k, (u + l * (i : ZMod n)).val < k := by
    intro i hi
    have hB := gtgCode_indepSupp_singleton K L hn g (0 : L) (by omega) (by omega) hs ⟨i, hi⟩ (Or.inr rfl)
    have hlem := prove_claim_7 K L n (NeZero.pos n) hn _ _ L₁ L₂ ρ hL₁ hL₂ hC₂ _ hB
    have hmem : j + ((s * i : ℕ) : ZMod n) ∈
        uniqueSumSet (univSupp (applyEquiv (Fintype.card K) n L₁ L₂ ρ ''
          { f | ∃ a : L, f = fun r => if r = 0 then a else 0 })) {((s * i : ℕ) : ZMod n)} := by
      rw [uniqueSumSet_singleton]
      exact ⟨j, hjA, rfl⟩
    have hsupp := gtgCode_univSupp_sub_zero (Fintype.card K) n k t h (by omega) (by omega) ht (hlem hmem)
    rcases hsupp with ⟨m, hm⟩
    have heq_m : u + l * (i : ZMod n) = (m.1 : ZMod n) := by
      have h1 := congrArg (fun z : ZMod n => (ut⁻¹ : (ZMod n)ˣ).val * z) hm
      have hL : (ut⁻¹ : (ZMod n)ˣ).val * (j + ((s * i : ℕ) : ZMod n)) = u + l * (i : ZMod n) := by
        simp only [u, l, Nat.cast_mul, mul_add, mul_assoc]
      have hR : (ut⁻¹ : (ZMod n)ˣ).val * ((t * m.1 : ℕ) : ZMod n) = (m.1 : ZMod n) := by
        push_cast
        change (ut⁻¹ : (ZMod n)ˣ).val * ((ut : ZMod n) * (m.1 : ZMod n)) = (m.1 : ZMod n)
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rw [← hL, ← hR, h1]
    rw [heq_m, ZMod.val_natCast_of_lt (lt_of_lt_of_le m.2 (by omega))]
    exact m.2
  exact thm48_a_comb hk2 h2k l u hl_unit hl1 hlm1 hsub

lemma thm48_b_of_le_half (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n k s t : ℕ} [NeZero n] (hn : Module.finrank K L = n)
    (hs : Nat.Coprime n s) (ht : Nat.Coprime n t)
    (hne1 : (s : ZMod n) ≠ (t : ZMod n)) (hne2 : (s : ZMod n) ≠ -(t : ZMod n))
    (hk3 : 3 ≤ k) (h2k : 2 * k ≤ n) (g h : ℤ) (θ : L)
    (heq : CodeEquiv K L (gtgCode (Fintype.card K) n k s g (0 : L))
      (gtgCode (Fintype.card K) n k t h θ)) : False := by
  rcases heq with ⟨L₁, L₂, ρ, hL₁, hL₂, hC₂⟩
  obtain ⟨j, hjA⟩ := applyEquiv_A_nonempty K L hn ρ hL₁ hL₂
  let ut := ZMod.unitOfCoprime t ht.symm
  let us := ZMod.unitOfCoprime s hs.symm
  let l : ZMod n := (ut⁻¹ : (ZMod n)ˣ).val * (s : ZMod n)
  let u : ZMod n := (ut⁻¹ : (ZMod n)ˣ).val * j
  have hl_unit : IsUnit l := by
    have : l = ((ut⁻¹ * us : (ZMod n)ˣ) : ZMod n) := by rfl
    rw [this]; exact Units.isUnit _
  have hl1 : l ≠ 1 := by
    intro h1; apply hne1
    have hmul := congrArg (fun z : ZMod n => (ut : ZMod n) * z) h1
    dsimp only [l] at hmul
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one] at hmul
    exact hmul
  have hlm1 : l ≠ -1 := by
    intro h1; apply hne2
    have hmul := congrArg (fun z : ZMod n => (ut : ZMod n) * z) h1
    dsimp only [l] at hmul
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_neg_one] at hmul
    exact hmul
  have hsub : ∀ i < k, (u + l * (i : ZMod n)).val ≤ k := by
    intro i hi
    have hB := gtgCode_indepSupp_singleton K L hn g (0 : L) (by omega) (by omega) hs ⟨i, hi⟩ (Or.inr rfl)
    have hlem := prove_claim_7 K L n (NeZero.pos n) hn _ _ L₁ L₂ ρ hL₁ hL₂ hC₂ _ hB
    have hmem : j + ((s * i : ℕ) : ZMod n) ∈
        uniqueSumSet (univSupp (applyEquiv (Fintype.card K) n L₁ L₂ ρ ''
          { f | ∃ a : L, f = fun r => if r = 0 then a else 0 })) {((s * i : ℕ) : ZMod n)} := by
      rw [uniqueSumSet_singleton]; exact ⟨j, hjA, rfl⟩
    have hsupp := gtgCode_univSupp_sub_general (Fintype.card K) n k t h θ (by omega) (by omega) ht (hlem hmem)
    rcases hsupp with ⟨m, hm⟩
    have heq_m : u + l * (i : ZMod n) = (m.1 : ZMod n) := by
      have h1 := congrArg (fun z : ZMod n => (ut⁻¹ : (ZMod n)ˣ).val * z) hm
      have hL : (ut⁻¹ : (ZMod n)ˣ).val * (j + ((s * i : ℕ) : ZMod n)) = u + l * (i : ZMod n) := by
        simp only [u, l, Nat.cast_mul, mul_add, mul_assoc]
      have hR : (ut⁻¹ : (ZMod n)ˣ).val * ((t * m.1 : ℕ) : ZMod n) = (m.1 : ZMod n) := by
        push_cast
        change (ut⁻¹ : (ZMod n)ˣ).val * ((ut : ZMod n) * (m.1 : ZMod n)) = (m.1 : ZMod n)
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rw [← hL, ← hR, h1]
    have hmlt : m.1 < n := by have := m.2; omega
    rw [heq_m, ZMod.val_natCast_of_lt hmlt]
    exact Nat.le_of_lt_succ m.2
  exact thm48_b_comb hk3 h2k l u hl_unit hl1 hlm1 hsub

lemma thm48_c_of_le_half (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n k s t : ℕ} [NeZero n] (hn : Module.finrank K L = n)
    (hs : Nat.Coprime n s) (ht : Nat.Coprime n t)
    (hne1 : (s : ZMod n) ≠ (t : ZMod n)) (hne2 : (s : ZMod n) ≠ -(t : ZMod n))
    (hk3 : 3 ≤ k) (h2k : 2 * k ≤ n) (g h : ℤ) {η : L} (hη : η ≠ 0) (θ : L)
    (heq : CodeEquiv K L (gtgCode (Fintype.card K) n k s g η)
      (gtgCode (Fintype.card K) n k t h θ)) : False := by
  rcases heq with ⟨L₁, L₂, ρ, hL₁, hL₂, hC₂⟩
  let A0 : Set (ZMod n) := univSupp (applyEquiv (Fintype.card K) n L₁ L₂ ρ ''
    { f | ∃ a : L, f = fun r => if r = 0 then a else 0 })
  obtain ⟨j₀, hj₀⟩ := applyEquiv_A_nonempty K L hn ρ hL₁ hL₂
  let ut := ZMod.unitOfCoprime t ht.symm
  let us := ZMod.unitOfCoprime s hs.symm
  let l : ZMod n := (ut⁻¹ : (ZMod n)ˣ).val * (s : ZMod n)
  let A : Set (ZMod n) := (fun j => (ut⁻¹ : (ZMod n)ˣ).val * j) '' A0
  have hl_unit : IsUnit l := by
    have : l = ((ut⁻¹ * us : (ZMod n)ˣ) : ZMod n) := by rfl
    rw [this]; exact Units.isUnit _
  have hl1 : l ≠ 1 := by
    intro h1; apply hne1
    have hmul := congrArg (fun z : ZMod n => (ut : ZMod n) * z) h1
    dsimp only [l] at hmul
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one] at hmul
    exact hmul
  have hlm1 : l ≠ -1 := by
    intro h1; apply hne2
    have hmul := congrArg (fun z : ZMod n => (ut : ZMod n) * z) h1
    dsimp only [l] at hmul
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_neg_one] at hmul
    exact hmul
  have hAne : A.Nonempty := ⟨_, j₀, hj₀, rfl⟩
  have hsingle : ∀ a ∈ A, ∀ i : ℕ, 1 ≤ i → i < k → (a + l * (i : ZMod n)).val ≤ k := by
    rintro _ ⟨j, hjA, rfl⟩ i hi1 hik
    have hB := gtgCode_indepSupp_singleton K L hn (k := k) g η (by omega) (by omega) hs ⟨i, hik⟩ (Or.inl (by dsimp; omega))
    have hlem := prove_claim_7 K L n (NeZero.pos n) hn _ _ L₁ L₂ ρ hL₁ hL₂ hC₂ _ hB
    have hmem : j + ((s * i : ℕ) : ZMod n) ∈ uniqueSumSet A0 {((s * i : ℕ) : ZMod n)} := by
      rw [uniqueSumSet_singleton]; exact ⟨j, hjA, rfl⟩
    have hsupp := gtgCode_univSupp_sub_general (Fintype.card K) n k t h θ (by omega) (by omega) ht (hlem hmem)
    rcases hsupp with ⟨m, hm⟩
    have heq_m : (ut⁻¹ : (ZMod n)ˣ).val * j + l * (i : ZMod n) = (m.1 : ZMod n) := by
      have h1 := congrArg (fun z : ZMod n => (ut⁻¹ : (ZMod n)ˣ).val * z) hm
      have hL : (ut⁻¹ : (ZMod n)ˣ).val * (j + ((s * i : ℕ) : ZMod n)) =
          (ut⁻¹ : (ZMod n)ˣ).val * j + l * (i : ZMod n) := by
        simp only [l, Nat.cast_mul, mul_add, mul_assoc]
      have hR : (ut⁻¹ : (ZMod n)ˣ).val * ((t * m.1 : ℕ) : ZMod n) = (m.1 : ZMod n) := by
        push_cast
        change (ut⁻¹ : (ZMod n)ˣ).val * ((ut : ZMod n) * (m.1 : ZMod n)) = (m.1 : ZMod n)
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rw [← hL, ← hR, h1]
    have hmlt : m.1 < n := by have := m.2; omega
    rw [heq_m, ZMod.val_natCast_of_lt hmlt]
    exact Nat.le_of_lt_succ m.2
  have hpair : ∀ m ∈ uniqueSumSet A {0, l * (k : ZMod n)}, m.val ≤ k := by
    intro m hm
    have hB := gtgCode_indepSupp_pair K L hn (k := k) g hη (by omega) (by omega) hs
    have hlem := prove_claim_7 K L n (NeZero.pos n) hn _ _ L₁ L₂ ρ hL₁ hL₂ hC₂ _ hB
    have htm_in : (ut : ZMod n) * m ∈ uniqueSumSet A0 {0, ((s * k : ℕ) : ZMod n)} := by
      rcases hm with ⟨⟨a, b⟩, ⟨⟨j, hjA, rfl⟩, hb, hab⟩, huniq⟩
      have hmul_b : (ut : ZMod n) * b ∈ ({0, ((s * k : ℕ) : ZMod n)} : Set (ZMod n)) := by
        rcases Set.mem_insert_iff.1 hb with rfl | hb'
        · left; simp
        · rw [Set.mem_singleton_iff] at hb'; subst hb'; right
          rw [Set.mem_singleton_iff]
          simp only [l, Nat.cast_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      have hsum_tm : j + (ut : ZMod n) * b = (ut : ZMod n) * m := by
        have := congrArg (fun z : ZMod n => (ut : ZMod n) * z) hab
        simpa only [mul_add, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] using this
      refine ⟨(j, (ut : ZMod n) * b), ⟨hjA, hmul_b, hsum_tm⟩, ?_⟩
      rintro ⟨j', b'⟩ ⟨hj'A, hb', hjb'⟩
      have hb'_sc : (ut⁻¹ : (ZMod n)ˣ).val * b' ∈ ({0, l * (k : ZMod n)} : Set (ZMod n)) := by
        rcases Set.mem_insert_iff.1 hb' with rfl | hb''
        · left; simp
        · rw [Set.mem_singleton_iff] at hb''; subst hb''; right; simp [l, mul_assoc]
      have hsum' : (ut⁻¹ : (ZMod n)ˣ).val * j' + (ut⁻¹ : (ZMod n)ˣ).val * b' = m := by
        have := congrArg (fun z : ZMod n => (ut⁻¹ : (ZMod n)ˣ).val * z) hjb'
        simpa only [mul_add, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using this
      have hpeq := huniq ((ut⁻¹ : (ZMod n)ˣ).val * j', (ut⁻¹ : (ZMod n)ˣ).val * b')
        ⟨⟨j', hj'A, rfl⟩, hb'_sc, hsum'⟩
      have h1 : (ut⁻¹ : (ZMod n)ˣ).val * j' = (ut⁻¹ : (ZMod n)ˣ).val * j := congrArg Prod.fst hpeq
      have h2 : (ut⁻¹ : (ZMod n)ˣ).val * b' = b := congrArg Prod.snd hpeq
      refine Prod.ext ?_ ?_
      · have := congrArg (fun z : ZMod n => (ut : ZMod n) * z) h1
        simpa only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] using this
      · have := congrArg (fun z : ZMod n => (ut : ZMod n) * z) h2
        simpa only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] using this
    have hsupp := gtgCode_univSupp_sub_general (Fintype.card K) n k t h θ (by omega) (by omega) ht (hlem htm_in)
    rcases hsupp with ⟨r, hr⟩
    have hm_eq : m = (r.1 : ZMod n) := by
      have := congrArg (fun z : ZMod n => (ut⁻¹ : (ZMod n)ˣ).val * z) hr
      have hL : (ut⁻¹ : (ZMod n)ˣ).val * ((ut : ZMod n) * m) = m := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      have hR : (ut⁻¹ : (ZMod n)ˣ).val * ((t * r.1 : ℕ) : ZMod n) = (r.1 : ZMod n) := by
        push_cast
        change (ut⁻¹ : (ZMod n)ˣ).val * ((ut : ZMod n) * (r.1 : ZMod n)) = (r.1 : ZMod n)
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rw [← hL, ← hR, this]
    have hrlt : r.1 < n := by have := r.2; omega
    rw [hm_eq, ZMod.val_natCast_of_lt hrlt]
    exact Nat.le_of_lt_succ r.2
  exact thm48_c_comb hk3 h2k l hl_unit hl1 hlm1 A hAne hsingle hpair

theorem prove_claim_9 : claim_9 := by
  intro K L _ _ _ _ _ n k s t g h hn hk hs ht hg hh hcop_s hcop_t hdim η θ _ _ hne1 hne2
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hη hθ hk1 hkn heq
    subst hη; subst hθ
    by_cases h2k : 2 * k ≤ n
    · exact thm48_a_of_le_half K L hdim hcop_s hcop_t hne1 hne2 (by omega) h2k (g : ℤ) (h : ℤ) heq
    · have hdual := gtgCode_equiv_dual_reduce K L hdim hk (by omega) hcop_s hcop_t (g : ℤ) (h : ℤ) 0 0 heq
      rw [neg_zero] at hdual
      exact thm48_a_of_le_half K L hdim hcop_s hcop_t hne1 hne2 (by omega) (by omega)
        ((n : ℤ) - (g : ℤ)) ((n : ℤ) - (h : ℤ)) hdual
  · intro hη hθ hk2 hkn heq
    subst hη
    by_cases h2k : 2 * k ≤ n
    · exact thm48_b_of_le_half K L hdim hcop_s hcop_t hne1 hne2 (by omega) h2k (g : ℤ) (h : ℤ) θ heq
    · have hdual := gtgCode_equiv_dual_reduce K L hdim hk (by omega) hcop_s hcop_t (g : ℤ) (h : ℤ) 0 θ heq
      rw [neg_zero] at hdual
      exact thm48_b_of_le_half K L hdim hcop_s hcop_t hne1 hne2 (by omega) (by omega)
        ((n : ℤ) - (g : ℤ)) ((n : ℤ) - (h : ℤ)) (-θ) hdual
  · intro hη hθ hk2 hkn heq
    by_cases h2k : 2 * k ≤ n
    · exact thm48_c_of_le_half K L hdim hcop_s hcop_t hne1 hne2 (by omega) h2k (g : ℤ) (h : ℤ) hη θ heq
    · have hdual := gtgCode_equiv_dual_reduce K L hdim hk (by omega) hcop_s hcop_t (g : ℤ) (h : ℤ) η θ heq
      exact thm48_c_of_le_half K L hdim hcop_s hcop_t hne1 hne2 (by omega) (by omega)
        ((n : ℤ) - (g : ℤ)) ((n : ℤ) - (h : ℤ)) (neg_ne_zero.2 hη) (-θ) hdual

-- ============================================================================
-- Claim 10: Theorem 4.9 (th:main_inequivalence_2)
-- ============================================================================

lemma thm49_case3_comb {n : ℕ} [NeZero n] (hn5 : 5 ≤ n)
    (l : ZMod n) (hl_unit : IsUnit l) (hl1 : l ≠ 1) (hlm1 : l ≠ -1)
    (A : Set (ZMod n)) (hAne : A.Nonempty)
    (hAsub : ∀ a ∈ A, a = -l ∨ a = 1 - l)
    (hpair : ∀ m ∈ uniqueSumSet A {0, 2 * l}, m = 0 ∨ m = 1) : False := by
  haveI : Fact (1 < n) := ⟨by omega⟩
  have hl0 : l ≠ 0 := hl_unit.ne_zero
  have h2l0 : 2 * l ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by
      rcases hl_unit with ⟨u, rfl⟩
      have := congrArg (fun z : ZMod n => z * (u⁻¹ : (ZMod n)ˣ).val) h
      simpa only [Nat.cast_ofNat, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, zero_mul] using this
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have h4l0 : 4 * l ≠ 0 := by
    intro h
    have h4 : ((4 : ℕ) : ZMod n) = 0 := by
      rcases hl_unit with ⟨u, rfl⟩
      have := congrArg (fun z : ZMod n => z * (u⁻¹ : (ZMod n)ˣ).val) h
      simpa only [Nat.cast_ofNat, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, zero_mul] using this
    have hv := congrArg ZMod.val h4
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hnot01 : ∀ m : ZMod n, (m = -l ∨ m = 1 - l ∨ m = l ∨ m = 1 + l) → m ≠ 0 ∧ m ≠ 1 := by
    intro m hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨fun h => hl0 (by linear_combination -h), fun h => hlm1 (by linear_combination -h)⟩
    · exact ⟨fun h => hl1 (by linear_combination -h), fun h => hl0 (by linear_combination -h)⟩
    · exact ⟨hl0, hl1⟩
    · exact ⟨fun h => hlm1 (by linear_combination h), fun h => hl0 (by linear_combination h)⟩
  -- Hence uniqueSumSet A {0, 2 * l} is empty!
  have hempty : ∀ m, m ∉ uniqueSumSet A {0, 2 * l} := by
    intro m hm
    have hm01 := hpair m hm
    rcases hm with ⟨⟨a, b⟩, ⟨ha, hb, rfl⟩, _⟩
    rcases hAsub a ha with rfl | rfl <;> rcases Set.mem_insert_iff.1 hb with rfl | hb'
    · have := hnot01 (-l) (Or.inl rfl)
      rw [add_zero] at hm01; rcases hm01 with h | h <;> [exact this.1 h; exact this.2 h]
    · rw [Set.mem_singleton_iff] at hb'; subst hb'
      have := hnot01 l (Or.inr (Or.inr (Or.inl rfl)))
      have hsum : -l + 2 * l = l := by ring
      rw [hsum] at hm01; rcases hm01 with h | h <;> [exact this.1 h; exact this.2 h]
    · have := hnot01 (1 - l) (Or.inr (Or.inl rfl))
      rw [add_zero] at hm01; rcases hm01 with h | h <;> [exact this.1 h; exact this.2 h]
    · rw [Set.mem_singleton_iff] at hb'; subst hb'
      have := hnot01 (1 + l) (Or.inr (Or.inr (Or.inr rfl)))
      have hsum : 1 - l + 2 * l = 1 + l := by ring
      rw [hsum] at hm01; rcases hm01 with h | h <;> [exact this.1 h; exact this.2 h]
  rcases hAne with ⟨a, ha⟩
  have hnot_a : a ∉ uniqueSumSet A {0, 2 * l} := hempty a
  -- Since (a, 0) is a representation of a, there must exist another representation (b, 2*l) with b ∈ A
  have hex_b : ∃ b ∈ A, b + 2 * l = a := by
    by_contra hno; push_neg at hno
    apply hnot_a
    refine ⟨(a, 0), ⟨ha, Set.mem_insert _ _, add_zero a⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    rcases Set.mem_insert_iff.1 hy with rfl | hy'
    · exact Prod.ext (by linear_combination hxy) rfl
    · rw [Set.mem_singleton_iff] at hy'; subst hy'
      exact absurd hxy (hno x hx)
  rcases hex_b with ⟨b, hb, hba⟩
  have hnot_b : b ∉ uniqueSumSet A {0, 2 * l} := hempty b
  have hex_c : ∃ c ∈ A, c + 2 * l = b := by
    by_contra hno; push_neg at hno
    apply hnot_b
    refine ⟨(b, 0), ⟨hb, Set.mem_insert _ _, add_zero b⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    rcases Set.mem_insert_iff.1 hy with rfl | hy'
    · exact Prod.ext (by linear_combination hxy) rfl
    · rw [Set.mem_singleton_iff] at hy'; subst hy'
      exact absurd hxy (hno x hx)
  rcases hex_c with ⟨c, hc, hcb⟩
  -- Since |A| ≤ 2 and a ≠ b (since 2*l ≠ 0), c ∈ {a, b}. c ≠ b (since 2*l ≠ 0), so c = a => 4*l = 0!
  have hab : a ≠ b := fun h => h2l0 (by linear_combination hba + h)
  have hcb_ne : c ≠ b := fun h => h2l0 (by linear_combination hcb - h)
  have hca : c = a := by
    rcases hAsub a ha with ha' | ha' <;> rcases hAsub b hb with hb' | hb' <;> rcases hAsub c hc with hc' | hc'
    all_goals first | (exfalso; exact hab (ha'.trans hb'.symm))
                    | (exfalso; exact hcb_ne (hc'.trans hb'.symm))
                    | exact hc'.trans ha'.symm
  subst hca
  exact h4l0 (by linear_combination hba + hcb)

lemma thm49_case2_comb {n : ℕ} [NeZero n] (hn6 : 6 ≤ n)
    (l : ZMod n) (hl_unit : IsUnit l) (hl1 : l ≠ 1) (hlm1 : l ≠ -1)
    (A : Set (ZMod n)) (hAne : A.Nonempty)
    (hAsub : ∀ a ∈ A, a = -l ∨ a = 1 - l ∨ a = 2 - l)
    (hpair : ∀ m ∈ uniqueSumSet A {0, 2 * l}, m = 0 ∨ m = 1 ∨ m = 2) : False := by
  haveI : Fact (1 < n) := ⟨by omega⟩
  have hl0 : l ≠ 0 := hl_unit.ne_zero
  have h_small_ne0 : ∀ m : ℕ, 0 < m → m ≤ 5 → (m : ZMod n) ≠ 0 := by
    intro m hm1 hm5 h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have h_ml_ne0 : ∀ m : ℕ, 0 < m → m ≤ 5 → (m : ZMod n) * l ≠ 0 := by
    intro m hm1 hm5 h0
    apply h_small_ne0 m hm1 hm5
    rcases hl_unit with ⟨u, rfl⟩
    have := congrArg (fun z : ZMod n => z * (u⁻¹ : (ZMod n)ˣ).val) h0
    simpa only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, zero_mul] using this
  have h2l0 : 2 * l ≠ 0 := by simpa using h_ml_ne0 2 (by norm_num) (by norm_num)
  have h3l0 : 3 * l ≠ 0 := by simpa using h_ml_ne0 3 (by norm_num) (by norm_num)
  have h4l0 : 4 * l ≠ 0 := by simpa using h_ml_ne0 4 (by norm_num) (by norm_num)
  have h5l0 : 5 * l ≠ 0 := by simpa using h_ml_ne0 5 (by norm_num) (by norm_num)
  have h3ne0 : (3 : ZMod n) ≠ 0 := h_small_ne0 3 (by norm_num) (by norm_num)
  have h4ne0 : (4 : ZMod n) ≠ 0 := h_small_ne0 4 (by norm_num) (by norm_num)
  have h5ne0 : (5 : ZMod n) ≠ 0 := h_small_ne0 5 (by norm_num) (by norm_num)
  -- Helper: if m = a + 0 with a ∈ A and no b ∈ A satisfies b + 2*l = a, then a ∈ {0, 1, 2}
  have hcheck0 : ∀ a ∈ A, (∀ b ∈ A, b + 2 * l ≠ a) → a = 0 ∨ a = 1 ∨ a = 2 := by
    intro a ha hno
    apply hpair a
    refine ⟨(a, 0), ⟨ha, Set.mem_insert _ _, add_zero a⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    rcases Set.mem_insert_iff.1 hy with rfl | hy'
    · exact Prod.ext (by linear_combination hxy) rfl
    · rw [Set.mem_singleton_iff] at hy'; subst hy'; exact absurd hxy (hno x hx)
  have hcheck2 : ∀ a ∈ A, (∀ b ∈ A, b ≠ a + 2 * l) → a + 2 * l = 0 ∨ a + 2 * l = 1 ∨ a + 2 * l = 2 := by
    intro a ha hno
    apply hpair (a + 2 * l)
    refine ⟨(a, 2 * l), ⟨ha, Set.mem_insert_of_mem _ rfl, rfl⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    rcases Set.mem_insert_iff.1 hy with rfl | hy'
    · rw [add_zero] at hxy; exact absurd hxy (hno x hx)
    · rw [Set.mem_singleton_iff] at hy'; subst hy'
      exact Prod.ext (by linear_combination hxy) rfl
  -- Note 1 - l ∉ {0, 1, 2} and 1 + l ∉ {0, 1, 2}!
  have h1ml_out : ¬ ((1 - l : ZMod n) = 0 ∨ (1 - l : ZMod n) = 1 ∨ (1 - l : ZMod n) = 2) := by
    rintro (h | h | h)
    · exact hl1 (by linear_combination -h)
    · exact hl0 (by linear_combination -h)
    · exact hlm1 (by linear_combination -h)
  have h1pl_out : ¬ ((1 + l : ZMod n) = 0 ∨ (1 + l : ZMod n) = 1 ∨ (1 + l : ZMod n) = 2) := by
    rintro (h | h | h)
    · exact hlm1 (by linear_combination h)
    · exact hl0 (by linear_combination h)
    · exact hl1 (by linear_combination h)
  -- Check membership of the 3 possible elements a0 = -l, a1 = 1 - l, a2 = 2 - l
  by_cases ha1 : (1 - l : ZMod n) ∈ A
  · -- Since 1 - l ∉ {0, 1, 2}, there exists b ∈ A with b + 2*l = 1 - l (so b = 1 - 3*l)
    -- AND since 1 + l = (1 - l) + 2*l ∉ {0, 1, 2}, there exists c ∈ A with c = 1 + l!
    have hex_b : ∃ b ∈ A, b + 2 * l = 1 - l := by
      by_contra hno; push_neg at hno; exact h1ml_out (hcheck0 (1 - l) ha1 hno)
    have hex_c : ∃ c ∈ A, c = 1 + l := by
      by_contra hno; push_neg at hno
      have h := hcheck2 (1 - l) ha1 (fun b hb heq => hno b hb (by linear_combination heq))
      have hsum : 1 - l + 2 * l = 1 + l := by ring
      rw [hsum] at h; exact h1pl_out h
    rcases hex_b with ⟨b, hb, hbeq⟩
    rcases hex_c with ⟨c, hc, hceq⟩
    -- c ∈ A ⊆ {-l, 1-l, 2-l} and c = 1 + l => either 2*l = -1 (i.e. c = -l) or 2*l = 1 (i.e. c = 2-l)
    have hc_cases : 2 * l = -1 ∨ 2 * l = 1 := by
      rcases hAsub c hc with h | h | h
      · left; linear_combination h - hceq
      · exfalso; exact h2l0 (by linear_combination h - hceq)
      · right; linear_combination h - hceq
    rcases hc_cases with h2lm1 | h2l1
    · -- 2*l = -1 (so t ≡ -2s, -l = 1 + l, 2 - l = 1 - 3*l)
      have hno_l : ∀ x ∈ A, x ≠ -l + 2 * l := by
        intro x hx hxl
        rcases hAsub x hx with rfl | rfl | rfl
        · exact h2l0 (by linear_combination -hxl)
        · exact h_small_ne0 2 (by norm_num) (by norm_num) (by linear_combination h2lm1 + hxl)
        · exact h3ne0 (by linear_combination h2lm1 + hxl)
      have ha0 : (-l : ZMod n) ∈ A := by
        have : (-l : ZMod n) = c := by linear_combination -hceq - h2lm1
        rwa [this]
      have hl_in := hcheck2 (-l) ha0 hno_l
      have hsum : -l + 2 * l = l := by ring
      rw [hsum] at hl_in
      rcases hl_in with h | h | h
      · exact hl0 h
      · exact hl1 h
      · exact h5ne0 (by linear_combination h2lm1 - 2 * h)
    · -- 2*l = 1 (so t ≡ 2s): check a0 = -l ∈ A (from b + 2*l = 1 - l => b = -l)
      have ha0 : (-l : ZMod n) ∈ A := by
        have : (-l : ZMod n) = b := by linear_combination -hbeq + h2l1
        rwa [this]
      have hno_m3l : ∀ x ∈ A, x + 2 * l ≠ -l := by
        intro x hx hxm
        rcases hAsub x hx with rfl | rfl | rfl
        · exact h2l0 (by linear_combination hxm)
        · exact h_small_ne0 2 (by norm_num) (by norm_num) (by linear_combination hxm - h2l1)
        · exact h3ne0 (by linear_combination hxm - h2l1)
      have hm_in := hcheck0 (-l) ha0 hno_m3l
      rcases hm_in with h | h | h
      · exact hl0 (by linear_combination -h)
      · exact hlm1 (by linear_combination -h)
      · exact h5ne0 (by linear_combination -2 * h - h2l1)
  · -- 1 - l ∉ A, so A ⊆ {-l, 2 - l}
    have hAsub2 : ∀ a ∈ A, a = -l ∨ a = 2 - l := fun a ha =>
      (hAsub a ha).elim Or.inl (fun h => h.elim (fun h1 => absurd (h1 ▸ ha) ha1) Or.inr)
    by_cases ha0 : (-l : ZMod n) ∈ A
    · by_cases ha2 : (2 - l : ZMod n) ∈ A
      · -- A = {-l, 2 - l}
        -- Check whether -l + 2*l = l collides with 2 - l (i.e. 2*l = 2)
        by_cases h2l2 : 2 * l = 2
        · -- 2*l = 2: then -l + 2*l = 2 - l, while no x ∈ A satisfies x + 2*l = -l
          have hno : ∀ x ∈ A, x + 2 * l ≠ -l := by
            intro x hx hxm
            rcases hAsub2 x hx with rfl | rfl
            · exact h2l0 (by linear_combination hxm)
            · exact h4ne0 (by linear_combination hxm - h2l2)
          have hm := hcheck0 (-l) ha0 hno
          rcases hm with h | h | h
          · exact hl0 (by linear_combination -h)
          · exact hlm1 (by linear_combination -h)
          · have h6 : (6 : ZMod n) = 0 := by linear_combination -2 * h - h2l2
            have hdvd : n ∣ 6 := (ZMod.natCast_eq_zero_iff 6 n).1 h6
            have hn6' : n = 6 := by have := Nat.le_of_dvd (by norm_num) hdvd; omega
            subst hn6'
            have hl4 : l = 4 := by
              have h6' : (6 : ZMod 6) = 0 := by decide
              linear_combination -h - h6'
            have hcop : Nat.Coprime 4 6 := by
              rw [← ZMod.isUnit_iff_coprime]
              simpa [hl4] using hl_unit
            norm_num at hcop
        · -- 2*l ≠ 2, so l = -l + 2*l ≠ 2 - l and ≠ -l, hence l ∈ {0, 1, 2} => l = 2!
          have hno_l : ∀ x ∈ A, x ≠ -l + 2 * l := by
            intro x hx hxl
            rcases hAsub2 x hx with rfl | rfl
            · exact h2l0 (by linear_combination -hxl)
            · exact h2l2 (by linear_combination -hxl)
          have hl_in := hcheck2 (-l) ha0 hno_l
          have hsum : -l + 2 * l = l := by ring
          rw [hsum] at hl_in
          have hl2 : l = 2 := by
            rcases hl_in with h | h | h
            · exact absurd h hl0
            · exact absurd h hl1
            · exact h
          -- Now l = 2, A = {-2, 0}, A + 2l = {2, 4}! So 4 = (2-l) + 2*l ≠ -2 (6≠0? wait n=6 has gcd(2,6)=2!)
          have hno4 : ∀ x ∈ A, x ≠ (2 - l) + 2 * l := by
            intro x hx hx4
            rcases hAsub2 x hx with rfl | rfl
            · -- -l = 2 + l => 2*l = -2 => 6 = 0 => n = 6, contradicting gcd(2, 6) = 2!
              have h6 : (6 : ZMod n) = 0 := by linear_combination -hx4 - 2 * hl2
              have hdvd : n ∣ 6 := (ZMod.natCast_eq_zero_iff 6 n).1 h6
              have hn6' : n = 6 := by have := Nat.le_of_dvd (by norm_num) hdvd; omega
              subst hn6'
              have hcop : Nat.Coprime 2 6 := by
                rw [← ZMod.isUnit_iff_coprime]
                simpa [hl2] using hl_unit
              norm_num at hcop
            · exact h2l0 (by linear_combination -hx4)
          have h4_in := hcheck2 (2 - l) ha2 hno4
          have hsum4 : 2 - l + 2 * l = 4 := by linear_combination hl2
          rw [hsum4] at h4_in
          rcases h4_in with h | h | h
          · exact h4ne0 h
          · exact h3ne0 (by linear_combination h)
          · exact h_small_ne0 2 (by norm_num) (by norm_num) (by linear_combination h)
      · -- A = {-l}: both -l and l are in uniqueSumSet A {0, 2l} ⊆ {0, 1, 2}!
        have hAeq : ∀ x ∈ A, x = -l := fun x hx => (hAsub2 x hx).resolve_right (fun h => ha2 (h ▸ hx))
        have h1 := hcheck0 (-l) ha0 (fun x hx h => h2l0 (by rw [hAeq x hx] at h; linear_combination h))
        have h2 := hcheck2 (-l) ha0 (fun x hx h => h2l0 (by rw [hAeq x hx] at h; linear_combination -h))
        have hsum : -l + 2 * l = l := by ring
        rw [hsum] at h2
        have hlm2 : -l = 2 := by
          rcases h1 with h | h | h
          · exact absurd (by linear_combination -h) hl0
          · exact absurd (by linear_combination -h) hlm1
          · exact h
        have hl2 : l = 2 := by
          rcases h2 with h | h | h
          · exact absurd h hl0
          · exact absurd h hl1
          · exact h
        exact h4ne0 (by linear_combination -hlm2 - hl2)
    · -- A = {2 - l}: both 2 - l and 2 + l are in uniqueSumSet A {0, 2l} ⊆ {0, 1, 2}!
      rcases hAne with ⟨a₀, ha₀⟩
      have ha2 : (2 - l : ZMod n) ∈ A := (hAsub2 a₀ ha₀).resolve_left (fun h => ha0 (h ▸ ha₀)) ▸ ha₀
      have hAeq : ∀ x ∈ A, x = 2 - l := fun x hx => (hAsub2 x hx).resolve_left (fun h => ha0 (h ▸ hx))
      have h1 := hcheck0 (2 - l) ha2 (fun x hx h => h2l0 (by rw [hAeq x hx] at h; linear_combination h))
      have h2 := hcheck2 (2 - l) ha2 (fun x hx h => h2l0 (by rw [hAeq x hx] at h; linear_combination -h))
      have hsum : 2 - l + 2 * l = 2 + l := by ring
      rw [hsum] at h2
      have hl2 : l = 2 := by
        rcases h1 with h | h | h
        · linear_combination -h
        · exact absurd (by linear_combination -h) hl1
        · exact absurd (by linear_combination -h) hl0
      rcases h2 with h | h | h
      · exact h4ne0 (by linear_combination h - hl2)
      · exact h3ne0 (by linear_combination h - hl2)
      · exact hl0 (by linear_combination h)

def claim_10 : Prop :=
  ∀ (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    (n k s t g h : ℕ) (hn : 0 < n) (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) (hg : 0 < g) (hh : 0 < h),
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    Nat.Coprime n s → Nat.Coprime n t → (k = 2 ∨ k + 2 = n) → Module.finrank K L = n →
    ∀ (η θ : L),
      normPow (Fintype.card K) s n η ≠ (-1 : L) ^ (n * k) →
      normPow (Fintype.card K) t n θ ≠ (-1 : L) ^ (n * k) →
      (s : ZMod n) ≠ (t : ZMod n) → (s : ZMod n) ≠ -(t : ZMod n) →
      ((η = 0 ∨ θ = 0) ∨ (n ≠ 5 ∧ η ≠ 0 ∧ θ ≠ 0)) →
      ¬ CodeEquiv K L
        (gtgCode (Fintype.card K) n k s (g : ℤ) η)
        (gtgCode (Fintype.card K) n k t (h : ℤ) θ)

lemma thm49_k2 (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {n s t : ℕ} [NeZero n] (hn : Module.finrank K L = n)
    (hs : Nat.Coprime n s) (ht : Nat.Coprime n t)
    (hne1 : (s : ZMod n) ≠ (t : ZMod n)) (hne2 : (s : ZMod n) ≠ -(t : ZMod n))
    (g h : ℤ) (η θ : L)
    (hcond : (η = 0 ∨ θ = 0) ∨ (n ≠ 5 ∧ η ≠ 0 ∧ θ ≠ 0))
    (heq : CodeEquiv K L (gtgCode (Fintype.card K) n 2 s g η)
      (gtgCode (Fintype.card K) n 2 t h θ)) : False := by
  have hn5 : 5 ≤ n := coprime_ne_pm_implies_ge_five hs ht hne1 hne2
  -- Helper to extract scaled set A and apply Lemma 4.6 for η ≠ 0
  have hcase_η_ne0 : ∀ (s' t' : ℕ) (hs' : Nat.Coprime n s') (ht' : Nat.Coprime n t')
      (hne1' : (s' : ZMod n) ≠ (t' : ZMod n)) (hne2' : (s' : ZMod n) ≠ -(t' : ZMod n))
      (g' h' : ℤ) (η' θ' : L), η' ≠ 0 →
      (θ' = 0 ∨ n ≠ 5) →
      CodeEquiv K L (gtgCode (Fintype.card K) n 2 s' g' η')
        (gtgCode (Fintype.card K) n 2 t' h' θ') → False := by
    intro s' t' hs' ht' hne1' hne2' g' h' η' θ' hη' hθn heq'
    rcases heq' with ⟨L₁, L₂, ρ, hL₁, hL₂, hC₂⟩
    let A0 : Set (ZMod n) := univSupp (applyEquiv (Fintype.card K) n L₁ L₂ ρ ''
      { f | ∃ a : L, f = fun r => if r = 0 then a else 0 })
    obtain ⟨j₀, hj₀⟩ := applyEquiv_A_nonempty K L hn ρ hL₁ hL₂
    let ut' := ZMod.unitOfCoprime t' ht'.symm
    let us' := ZMod.unitOfCoprime s' hs'.symm
    let l' : ZMod n := (ut'⁻¹ : (ZMod n)ˣ).val * (s' : ZMod n)
    let A : Set (ZMod n) := (fun j => (ut'⁻¹ : (ZMod n)ˣ).val * j) '' A0
    have hl'u : IsUnit l' := by
      have : l' = ((ut'⁻¹ * us' : (ZMod n)ˣ) : ZMod n) := by rfl
      rw [this]; exact Units.isUnit _
    have hl'1 : l' ≠ 1 := by
      intro h1; apply hne1'
      have hmul := congrArg (fun z : ZMod n => (ut' : ZMod n) * z) h1
      dsimp only [l'] at hmul
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one] at hmul
      exact hmul
    have hl'm1 : l' ≠ -1 := by
      intro h1; apply hne2'
      have hmul := congrArg (fun z : ZMod n => (ut' : ZMod n) * z) h1
      dsimp only [l'] at hmul
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_neg_one] at hmul
      exact hmul
    have hAne : A.Nonempty := ⟨_, j₀, hj₀, rfl⟩
    have hBs := gtgCode_indepSupp_singleton K L hn (k := 2) g' η' (by norm_num) (by omega) hs' ⟨1, by norm_num⟩ (Or.inl (by dsimp; norm_num))
    have hlem_s := prove_claim_7 K L n (NeZero.pos n) hn _ _ L₁ L₂ ρ hL₁ hL₂ hC₂ _ hBs
    have hBp := gtgCode_indepSupp_pair K L hn (k := 2) g' hη' (by norm_num) (by omega) hs'
    have hlem_p := prove_claim_7 K L n (NeZero.pos n) hn _ _ L₁ L₂ ρ hL₁ hL₂ hC₂ _ hBp
    have hscale_pair : ∀ m ∈ uniqueSumSet A {0, 2 * l'},
        (ut' : ZMod n) * m ∈ univSupp (gtgCode (Fintype.card K) n 2 t' h' θ') := by
      intro m hm
      apply hlem_p
      rcases hm with ⟨⟨a, b⟩, ⟨⟨j, hjA, rfl⟩, hb, hab⟩, huniq⟩
      have hmul_b : (ut' : ZMod n) * b ∈ ({0, ((s' * 2 : ℕ) : ZMod n)} : Set (ZMod n)) := by
        rcases Set.mem_insert_iff.1 hb with rfl | hb'
        · left; simp
        · rw [Set.mem_singleton_iff] at hb'; subst hb'; right
          rw [Set.mem_singleton_iff]
          have h1 : (ut' : ZMod n) * (2 * l') = 2 * ((ut' : ZMod n) * l') := by ring
          have h2 : (ut' : ZMod n) * l' = (s' : ZMod n) := by
            simp only [l', ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
          rw [h1, h2]; push_cast; ring
      have hsum_tm : j + (ut' : ZMod n) * b = (ut' : ZMod n) * m := by
        have := congrArg (fun z : ZMod n => (ut' : ZMod n) * z) hab
        simpa only [mul_add, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] using this
      refine ⟨(j, (ut' : ZMod n) * b), ⟨hjA, hmul_b, hsum_tm⟩, ?_⟩
      rintro ⟨j', b'⟩ ⟨hj'A, hb', hjb'⟩
      have hb'_sc : (ut'⁻¹ : (ZMod n)ˣ).val * b' ∈ ({0, 2 * l'} : Set (ZMod n)) := by
        rcases Set.mem_insert_iff.1 hb' with rfl | hb''
        · left; simp
        · rw [Set.mem_singleton_iff] at hb''; subst hb''; right
          rw [Set.mem_singleton_iff]; simp only [l', Nat.cast_mul]; ring
      have hsum' : (ut'⁻¹ : (ZMod n)ˣ).val * j' + (ut'⁻¹ : (ZMod n)ˣ).val * b' = m := by
        have := congrArg (fun z : ZMod n => (ut'⁻¹ : (ZMod n)ˣ).val * z) hjb'
        simpa only [mul_add, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using this
      have hpeq := huniq ((ut'⁻¹ : (ZMod n)ˣ).val * j', (ut'⁻¹ : (ZMod n)ˣ).val * b')
        ⟨⟨j', hj'A, rfl⟩, hb'_sc, hsum'⟩
      have h1 := congrArg (fun z : ZMod n => (ut' : ZMod n) * z) (congrArg Prod.fst hpeq)
      have h2 := congrArg (fun z : ZMod n => (ut' : ZMod n) * z) (congrArg Prod.snd hpeq)
      refine Prod.ext ?_ ?_
      · simpa only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] using h1
      · simpa only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] using h2
    rcases hθn with rfl | hn5'
    · -- θ' = 0: Case 3!
      have hAsub : ∀ a ∈ A, a = -l' ∨ a = 1 - l' := by
        rintro _ ⟨j, hjA, rfl⟩
        have hmem : j + ((s' * 1 : ℕ) : ZMod n) ∈ uniqueSumSet A0 {((s' * 1 : ℕ) : ZMod n)} := by
          rw [uniqueSumSet_singleton]; exact ⟨j, hjA, rfl⟩
        have hsupp := gtgCode_univSupp_sub_zero (Fintype.card K) n 2 t' h' (by norm_num) (by omega) ht' (hlem_s hmem)
        rcases hsupp with ⟨m, hm⟩
        have heq_m : (ut'⁻¹ : (ZMod n)ˣ).val * j + l' = (m.1 : ZMod n) := by
          have h1 := congrArg (fun z : ZMod n => (ut'⁻¹ : (ZMod n)ˣ).val * z) hm
          have hL : (ut'⁻¹ : (ZMod n)ˣ).val * (j + ((s' * 1 : ℕ) : ZMod n)) = (ut'⁻¹ : (ZMod n)ˣ).val * j + l' := by
            simp [l', mul_add]
          have hR : (ut'⁻¹ : (ZMod n)ˣ).val * ((t' * m.1 : ℕ) : ZMod n) = (m.1 : ZMod n) := by
            push_cast; change (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * (m.1 : ZMod n)) = (m.1 : ZMod n)
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          rw [← hL, ← hR, h1]
        fin_cases m
        · left; simp only [Nat.cast_zero] at heq_m; linear_combination heq_m
        · right; simp only [Nat.cast_one] at heq_m; linear_combination heq_m
      have hpair : ∀ m ∈ uniqueSumSet A {0, 2 * l'}, m = 0 ∨ m = 1 := by
        intro m hm
        have hsupp := gtgCode_univSupp_sub_zero (Fintype.card K) n 2 t' h' (by norm_num) (by omega) ht' (hscale_pair m hm)
        rcases hsupp with ⟨r, hr⟩
        have hm_eq : m = (r.1 : ZMod n) := by
          have := congrArg (fun z : ZMod n => (ut'⁻¹ : (ZMod n)ˣ).val * z) hr
          have hL : (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * m) = m := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          have hR : (ut'⁻¹ : (ZMod n)ˣ).val * ((t' * r.1 : ℕ) : ZMod n) = (r.1 : ZMod n) := by
            push_cast; change (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * (r.1 : ZMod n)) = (r.1 : ZMod n)
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          rw [← hL, ← hR, this]
        fin_cases r
        · left; simpa using hm_eq
        · right; simpa using hm_eq
      exact thm49_case3_comb hn5 l' hl'u hl'1 hl'm1 A hAne hAsub hpair
    · -- n ≠ 5 (so n ≥ 6): Case 2!
      have hn6 : 6 ≤ n := by omega
      have hAsub : ∀ a ∈ A, a = -l' ∨ a = 1 - l' ∨ a = 2 - l' := by
        rintro _ ⟨j, hjA, rfl⟩
        have hmem : j + ((s' * 1 : ℕ) : ZMod n) ∈ uniqueSumSet A0 {((s' * 1 : ℕ) : ZMod n)} := by
          rw [uniqueSumSet_singleton]; exact ⟨j, hjA, rfl⟩
        have hsupp := gtgCode_univSupp_sub_general (Fintype.card K) n 2 t' h' θ' (by norm_num) (by omega) ht' (hlem_s hmem)
        rcases hsupp with ⟨m, hm⟩
        have heq_m : (ut'⁻¹ : (ZMod n)ˣ).val * j + l' = (m.1 : ZMod n) := by
          have h1 := congrArg (fun z : ZMod n => (ut'⁻¹ : (ZMod n)ˣ).val * z) hm
          have hL : (ut'⁻¹ : (ZMod n)ˣ).val * (j + ((s' * 1 : ℕ) : ZMod n)) = (ut'⁻¹ : (ZMod n)ˣ).val * j + l' := by
            simp [l', mul_add]
          have hR : (ut'⁻¹ : (ZMod n)ˣ).val * ((t' * m.1 : ℕ) : ZMod n) = (m.1 : ZMod n) := by
            push_cast; change (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * (m.1 : ZMod n)) = (m.1 : ZMod n)
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          rw [← hL, ← hR, h1]
        fin_cases m
        · left; simp only [Nat.cast_zero] at heq_m; linear_combination heq_m
        · right; left; simp only [Nat.cast_one] at heq_m; linear_combination heq_m
        · right; right; simp only [Nat.cast_ofNat] at heq_m; linear_combination heq_m
      have hpair : ∀ m ∈ uniqueSumSet A {0, 2 * l'}, m = 0 ∨ m = 1 ∨ m = 2 := by
        intro m hm
        have hsupp := gtgCode_univSupp_sub_general (Fintype.card K) n 2 t' h' θ' (by norm_num) (by omega) ht' (hscale_pair m hm)
        rcases hsupp with ⟨r, hr⟩
        have hm_eq : m = (r.1 : ZMod n) := by
          have := congrArg (fun z : ZMod n => (ut'⁻¹ : (ZMod n)ˣ).val * z) hr
          have hL : (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * m) = m := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          have hR : (ut'⁻¹ : (ZMod n)ˣ).val * ((t' * r.1 : ℕ) : ZMod n) = (r.1 : ZMod n) := by
            push_cast; change (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * (r.1 : ZMod n)) = (r.1 : ZMod n)
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          rw [← hL, ← hR, this]
        fin_cases r
        · left; simpa using hm_eq
        · right; left; simpa using hm_eq
        · right; right; simpa using hm_eq
      exact thm49_case2_comb hn6 l' hl'u hl'1 hl'm1 A hAne hAsub hpair
  rcases hcond with (rfl | rfl) | ⟨hn5', hη, hθ⟩
  · by_cases hθ0 : θ = 0
    · subst hθ0
      exact thm48_a_of_le_half K L hn hs ht hne1 hne2 le_rfl (by omega) g h heq
    · exact hcase_η_ne0 t s ht hs hne1.symm (fun h => hne2 (by linear_combination h))
        h g θ 0 hθ0 (Or.inl rfl) (codeEquiv_symm K L hn heq)
  · by_cases hη0 : η = 0
    · subst hη0
      exact thm48_a_of_le_half K L hn hs ht hne1 hne2 le_rfl (by omega) g h heq
    · exact hcase_η_ne0 s t hs ht hne1 hne2 g h η 0 hη0 (Or.inl rfl) heq
  · exact hcase_η_ne0 s t hs ht hne1 hne2 g h η θ hη (Or.inr hn5') heq

theorem prove_claim_10 : claim_10 := by
  intro K L _ _ _ _ _ n k s t g h hn hk hs ht hg hh hcop_s hcop_t hk2 hdim η θ _ _ hne1 hne2 hcond heq
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rcases hk2 with rfl | hkn2
  · exact thm49_k2 K L hdim hcop_s hcop_t hne1 hne2 (g : ℤ) (h : ℤ) η θ hcond heq
  · have hdual := gtgCode_equiv_dual_reduce K L hdim hk (by omega) hcop_s hcop_t (g : ℤ) (h : ℤ) η θ heq
    have hnk : n - k = 2 := by omega
    rw [hnk] at hdual
    have hcond' : (-η = 0 ∨ -θ = 0) ∨ (n ≠ 5 ∧ -η ≠ 0 ∧ -θ ≠ 0) := by
      rcases hcond with (h1 | h2) | ⟨h1, h2, h3⟩
      · exact Or.inl (Or.inl (by simp [h1]))
      · exact Or.inl (Or.inr (by simp [h2]))
      · exact Or.inr ⟨h1, neg_ne_zero.2 h2, neg_ne_zero.2 h3⟩
    exact thm49_k2 K L hdim hcop_s hcop_t hne1 hne2
      ((n : ℤ) - (g : ℤ)) ((n : ℤ) - (h : ℤ)) (-η) (-θ) hcond' hdual

-- ============================================================================
-- Claim 11: Theorem 4.10 (th:main_inequivalence_3)
-- ============================================================================

lemma gtgCode_equiv_neg_param (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {n k t t' : ℕ} [NeZero n] (hn : Module.finrank K L = n)
    (hk : 0 < k) (hkn : k < n) (ht : Nat.Coprime n t) (ht' : Nat.Coprime n t')
    (htneg : (t' : ZMod n) = -(t : ZMod n)) (h : ℤ) {θ : L} (hθ : θ ≠ 0) :
    CodeEquiv K L
      (gtgCode (Fintype.card K) n k t h θ)
      (gtgCode (Fintype.card K) n k t' (-h) θ⁻¹) := by
  let q := Fintype.card K
  let r₁ : ZMod n := (h : ZMod n)
  let r₂ : ZMod n := -((t * k : ℕ) : ZMod n) - (h : ZMod n)
  let L₁ : ZMod n → L := fun i => if i = r₁ then 1 else 0
  let L₂ : ZMod n → L := fun i => if i = r₂ then 1 else 0
  refine ⟨L₁, L₂, RingEquiv.refl L,
    isPermLinPoly_monomial K L hn r₁ one_ne_zero,
    isPermLinPoly_monomial K L hn r₂ one_ne_zero, ?_⟩
  have happly : ∀ (f : ZMod n → L) (l : ZMod n),
      applyEquiv q n L₁ L₂ (RingEquiv.refl L) f l =
        frobPow q n h (f (l + ((t * k : ℕ) : ZMod n))) := by
    intro f l
    unfold applyEquiv compLinPoly mapLinPoly
    simp only [RingEquiv.refl_apply, L₁, L₂]
    rw [Finset.sum_eq_single r₁]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (l - r₁ - r₂)]
      · have hsub : l - r₁ - (l - r₁ - r₂) = r₂ := by ring
        have hidx : l - r₁ - r₂ = l + ((t * k : ℕ) : ZMod n) := by simp [r₁, r₂]
        rw [hsub, if_pos rfl, one_pow, mul_one, hidx, pow_q_pow_eq_frobPow K L hn]
        apply frobPow_zmod_eq; simp [r₁]
      · intro m _ hm
        have hne : l - r₁ - m ≠ r₂ := fun heq => hm (by linear_combination -heq)
        have hqpos : 0 < q ^ m.val := pow_pos Fintype.card_pos _
        rw [if_neg hne, zero_pow (Nat.ne_of_gt hqpos), mul_zero]
      · intro hni; exact absurd (Finset.mem_univ _) hni
    · intro j _ hj; simp [hj]
    · intro hni; exact absurd (Finset.mem_univ _) hni
  -- Note: for any i ≤ k, t' * i + t * k = t * (k - i) in ZMod n!
  have hidx_rel : ∀ i : ℕ, i ≤ k →
      ((t' * i : ℕ) : ZMod n) + ((t * k : ℕ) : ZMod n) = ((t * (k - i) : ℕ) : ZMod n) := by
    intro i hi
    have hki : ((k - i : ℕ) : ZMod n) + (i : ZMod n) = (k : ZMod n) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hi]
    push_cast
    rw [htneg]
    linear_combination -(t : ZMod n) * hki
  let ut' := ZMod.unitOfCoprime t' ht'.symm
  ext g
  change g ∈ gtgCode q n k t' (-h) θ⁻¹ ↔
    g ∈ applyEquiv q n L₁ L₂ (RingEquiv.refl L) '' gtgCode q n k t h θ
  rw [Set.mem_image]
  constructor
  · rintro ⟨b, rfl⟩
    let a : Fin k → L := fun i =>
      if hi0 : i.1 = 0 then
        frobPow q n (-h) (θ⁻¹ * frobPow q n (-h) (b ⟨0, hk⟩))
      else
        frobPow q n (-h) (b ⟨k - i.1, by omega⟩)
    refine ⟨gtgPoly q n k t h θ a, ⟨a, rfl⟩, ?_⟩
    funext l
    rw [happly]
    let m : ℕ := ((ut'⁻¹ : (ZMod n)ˣ).val * l).val
    have hm_lt : m < n := ZMod.val_lt _
    have hl_eq : l = ((t' * m : ℕ) : ZMod n) := by
      push_cast; change l = (ut' : ZMod n) * ((ut'⁻¹ : (ZMod n)ˣ).val * l).val
      rw [ZMod.natCast_zmod_val, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    rw [hl_eq]
    by_cases hm0 : m = 0
    · rw [hm0, (gtgPoly_apply_of_lt q n k t' (-h) θ⁻¹ b hk hkn ht').1 ⟨0, hk⟩]
      have h0 : ((t' * 0 : ℕ) : ZMod n) + ((t * k : ℕ) : ZMod n) = ((t * k : ℕ) : ZMod n) := by simp
      rw [h0, (gtgPoly_apply_of_lt q n k t h θ a hk hkn ht).2.1]
      dsimp only [a, q]
      simp only [↓reduceDIte]
      rw [← frobPow_add K L hn, add_neg_cancel, frobPow_zero, ← mul_assoc, mul_inv_cancel₀ hθ, one_mul,
        ← frobPow_add K L hn, add_neg_cancel, frobPow_zero]
    · by_cases hmk : m < k
      · rw [(gtgPoly_apply_of_lt q n k t' (-h) θ⁻¹ b hk hkn ht').1 ⟨m, hmk⟩]
        rw [hidx_rel m (le_of_lt hmk), (gtgPoly_apply_of_lt q n k t h θ a hk hkn ht).1 ⟨k - m, by omega⟩]
        dsimp only [a, q]
        have hkm0 : k - m ≠ 0 := by omega
        have hkk : k - (k - m) = m := by omega
        simp only [hkm0, ↓reduceDIte, hkk, ← frobPow_add K L hn, add_neg_cancel, frobPow_zero]
      · by_cases hmeq : m = k
        · rw [hmeq, (gtgPoly_apply_of_lt q n k t' (-h) θ⁻¹ b hk hkn ht').2.1]
          have h0 : ((t' * k : ℕ) : ZMod n) + ((t * k : ℕ) : ZMod n) = ((t * 0 : ℕ) : ZMod n) := by
            simpa using hidx_rel k le_rfl
          rw [h0, (gtgPoly_apply_of_lt q n k t h θ a hk hkn ht).1 ⟨0, hk⟩]
          dsimp only [a, q]
          simp only [↓reduceDIte, ← frobPow_add K L hn, add_neg_cancel, frobPow_zero]
        · have hmgt : k < m := by omega
          have hL0 : gtgPoly q n k t' (-h) θ⁻¹ b ((t' * m : ℕ) : ZMod n) = 0 := by
            apply (gtgPoly_apply_of_lt q n k t' (-h) θ⁻¹ b hk hkn ht').2.2
            · intro i heq
              have h1 := congrArg (fun z : ZMod n => (ut'⁻¹ : (ZMod n)ˣ).val * z) heq
              have hmi : (m : ZMod n) = (i.1 : ZMod n) := by
                push_cast at h1; change (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * (m : ZMod n)) =
                  (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * (i.1 : ZMod n)) at h1
                simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using h1
              have hv := congrArg ZMod.val hmi
              rw [ZMod.val_natCast_of_lt hm_lt, ZMod.val_natCast_of_lt (lt_trans i.2 hkn)] at hv; omega
            · intro heq
              have h1 := congrArg (fun z : ZMod n => (ut'⁻¹ : (ZMod n)ˣ).val * z) heq
              have hmi : (m : ZMod n) = (k : ZMod n) := by
                push_cast at h1; change (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * (m : ZMod n)) =
                  (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * (k : ZMod n)) at h1
                simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using h1
              have hv := congrArg ZMod.val hmi
              rw [ZMod.val_natCast_of_lt hm_lt, ZMod.val_natCast_of_lt hkn] at hv; omega
          have hR0 : gtgPoly q n k t h θ a (((t' * m : ℕ) : ZMod n) + ((t * k : ℕ) : ZMod n)) = 0 := by
            apply (gtgPoly_apply_of_lt q n k t h θ a hk hkn ht).2.2
            · intro i heq
              have h1 : ((t' * m : ℕ) : ZMod n) = ((t' * (k - i.1) : ℕ) : ZMod n) := by
                have hr := hidx_rel (k - i.1) (by omega)
                have hkk : k - (k - i.1) = i.1 := by omega
                rw [hkk] at hr; linear_combination heq - hr
              have h2 := congrArg (fun z : ZMod n => (ut'⁻¹ : (ZMod n)ˣ).val * z) h1
              have hmi : (m : ZMod n) = ((k - i.1 : ℕ) : ZMod n) := by
                push_cast at h2; change (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * (m : ZMod n)) =
                  (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * ((k - i.1 : ℕ) : ZMod n)) at h2
                simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using h2
              have hv := congrArg ZMod.val hmi
              rw [ZMod.val_natCast_of_lt hm_lt, ZMod.val_natCast_of_lt (by omega)] at hv; omega
            · intro heq
              have h1 : ((t' * m : ℕ) : ZMod n) = 0 := by linear_combination heq
              have h2 := congrArg (fun z : ZMod n => (ut'⁻¹ : (ZMod n)ˣ).val * z) h1
              have hm0' : (m : ZMod n) = 0 := by
                push_cast at h2; rw [mul_zero] at h2
                change (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * (m : ZMod n)) = 0 at h2
                simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using h2
              have hv := congrArg ZMod.val hm0'
              rw [ZMod.val_natCast_of_lt hm_lt, ZMod.val_zero] at hv; omega
          rw [hL0, hR0, frobPow_map_zero K L hn]
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    let b : Fin k → L := fun i =>
      if hi0 : i.1 = 0 then
        frobPow q n h (θ * frobPow q n h (a ⟨0, hk⟩))
      else
        frobPow q n h (a ⟨k - i.1, by omega⟩)
    refine ⟨b, ?_⟩
    funext l
    rw [happly]
    let m : ℕ := ((ut'⁻¹ : (ZMod n)ˣ).val * l).val
    have hm_lt : m < n := ZMod.val_lt _
    have hl_eq : l = ((t' * m : ℕ) : ZMod n) := by
      push_cast; change l = (ut' : ZMod n) * ((ut'⁻¹ : (ZMod n)ˣ).val * l).val
      rw [ZMod.natCast_zmod_val, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    rw [hl_eq]
    by_cases hm0 : m = 0
    · rw [hm0, (gtgPoly_apply_of_lt q n k t' (-h) θ⁻¹ b hk hkn ht').1 ⟨0, hk⟩]
      have h0 : ((t' * 0 : ℕ) : ZMod n) + ((t * k : ℕ) : ZMod n) = ((t * k : ℕ) : ZMod n) := by simp
      rw [h0, (gtgPoly_apply_of_lt q n k t h θ a hk hkn ht).2.1]
      dsimp only [b, q]
      simp only [↓reduceDIte]
    · by_cases hmk : m < k
      · rw [(gtgPoly_apply_of_lt q n k t' (-h) θ⁻¹ b hk hkn ht').1 ⟨m, hmk⟩]
        rw [hidx_rel m (le_of_lt hmk), (gtgPoly_apply_of_lt q n k t h θ a hk hkn ht).1 ⟨k - m, by omega⟩]
        simp [b, hm0]
      · by_cases hmeq : m = k
        · rw [hmeq, (gtgPoly_apply_of_lt q n k t' (-h) θ⁻¹ b hk hkn ht').2.1]
          have h0 : ((t' * k : ℕ) : ZMod n) + ((t * k : ℕ) : ZMod n) = ((t * 0 : ℕ) : ZMod n) := by
            simpa using hidx_rel k le_rfl
          rw [h0, (gtgPoly_apply_of_lt q n k t h θ a hk hkn ht).1 ⟨0, hk⟩]
          dsimp only [b, q]
          simp only [↓reduceDIte, ← frobPow_add K L hn, neg_add_cancel, frobPow_zero,
            ← mul_assoc, inv_mul_cancel₀ hθ, one_mul]
        · have hmgt : k < m := by omega
          have hL0 : gtgPoly q n k t' (-h) θ⁻¹ b ((t' * m : ℕ) : ZMod n) = 0 := by
            apply (gtgPoly_apply_of_lt q n k t' (-h) θ⁻¹ b hk hkn ht').2.2
            · intro i heq
              have h1 := congrArg (fun z : ZMod n => (ut'⁻¹ : (ZMod n)ˣ).val * z) heq
              have hmi : (m : ZMod n) = (i.1 : ZMod n) := by
                push_cast at h1; change (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * (m : ZMod n)) =
                  (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * (i.1 : ZMod n)) at h1
                simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using h1
              have hv := congrArg ZMod.val hmi
              rw [ZMod.val_natCast_of_lt hm_lt, ZMod.val_natCast_of_lt (lt_trans i.2 hkn)] at hv; omega
            · intro heq
              have h1 := congrArg (fun z : ZMod n => (ut'⁻¹ : (ZMod n)ˣ).val * z) heq
              have hmi : (m : ZMod n) = (k : ZMod n) := by
                push_cast at h1; change (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * (m : ZMod n)) =
                  (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * (k : ZMod n)) at h1
                simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using h1
              have hv := congrArg ZMod.val hmi
              rw [ZMod.val_natCast_of_lt hm_lt, ZMod.val_natCast_of_lt hkn] at hv; omega
          have hR0 : gtgPoly q n k t h θ a (((t' * m : ℕ) : ZMod n) + ((t * k : ℕ) : ZMod n)) = 0 := by
            apply (gtgPoly_apply_of_lt q n k t h θ a hk hkn ht).2.2
            · intro i heq
              have h1 : ((t' * m : ℕ) : ZMod n) = ((t' * (k - i.1) : ℕ) : ZMod n) := by
                have hr := hidx_rel (k - i.1) (by omega)
                have hkk : k - (k - i.1) = i.1 := by omega
                rw [hkk] at hr; linear_combination heq - hr
              have h2 := congrArg (fun z : ZMod n => (ut'⁻¹ : (ZMod n)ˣ).val * z) h1
              have hmi : (m : ZMod n) = ((k - i.1 : ℕ) : ZMod n) := by
                push_cast at h2; change (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * (m : ZMod n)) =
                  (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * ((k - i.1 : ℕ) : ZMod n)) at h2
                simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using h2
              have hv := congrArg ZMod.val hmi
              rw [ZMod.val_natCast_of_lt hm_lt, ZMod.val_natCast_of_lt (by omega)] at hv; omega
            · intro heq
              have h1 : ((t' * m : ℕ) : ZMod n) = 0 := by linear_combination heq
              have h2 := congrArg (fun z : ZMod n => (ut'⁻¹ : (ZMod n)ˣ).val * z) h1
              have hm0' : (m : ZMod n) = 0 := by
                push_cast at h2; rw [mul_zero] at h2
                change (ut'⁻¹ : (ZMod n)ˣ).val * ((ut' : ZMod n) * (m : ZMod n)) = 0 at h2
                simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using h2
              have hv := congrArg ZMod.val hm0'
              rw [ZMod.val_natCast_of_lt hm_lt, ZMod.val_zero] at hv; omega
          rw [hL0, hR0, frobPow_map_zero K L hn]

lemma gtgCode_param_mod (q n k t₁ t₂ : ℕ) [NeZero n] (h : ℤ) {L : Type*} [Monoid L] [AddCommMonoid L]
    (θ : L) (ht : (t₁ : ZMod n) = (t₂ : ZMod n)) :
    gtgCode q n k t₁ h θ = gtgCode q n k t₂ h θ := by
  have hpoly : gtgPoly q n k t₁ h θ = gtgPoly q n k t₂ h θ := by
    funext a j
    unfold gtgPoly
    simp only [Nat.cast_mul, ht]
  unfold gtgCode
  rw [hpoly]

lemma frobPow_eq_zero_iff (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (m : ℤ) (x : L) :
    frobPow (Fintype.card K) n m x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← frobPow_map_zero K L hn m] at h
    exact (frobPow_bijective K L hn m).1 h
  · rintro rfl; exact frobPow_map_zero K L hn m

lemma frobPow_ringEquiv (q n : ℕ) [NeZero n] {L : Type*} [Semiring L]
    (ρ : L ≃+* L) (m : ℤ) (x : L) :
    ρ (frobPow q n m x) = frobPow q n m (ρ x) := by
  unfold frobPow
  exact map_pow ρ x _

lemma normPow_map_ringEquiv (q s n : ℕ) {L : Type*} [CommSemiring L]
    (ρ : L ≃+* L) (x : L) :
    ρ (normPow q s n x) = normPow q s n (ρ x) := by
  unfold normPow
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact map_pow ρ x _

lemma normPow_five_neg (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] (hn : Module.finrank K L = 5) (s : ℕ) (x : L) :
    normPow (Fintype.card K) s 5 (-x) = -normPow (Fintype.card K) s 5 x := by
  unfold normPow
  have hterm : ∀ j : ℕ, (-x) ^ ((Fintype.card K) ^ (s * j)) = -(x ^ ((Fintype.card K) ^ (s * j))) := by
    intro j
    rw [pow_q_pow_eq_frobPow K L hn, frobPow_map_neg K L hn, ← pow_q_pow_eq_frobPow K L hn]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hterm]
  ring

lemma applyEquiv_monomial_eval (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {n : ℕ} [NeZero n] (hn : Module.finrank K L = n)
    (L₁ L₂ : ZMod n → L) (ρ : L ≃+* L) (r l : ZMod n) (a : L) :
    applyEquiv (Fintype.card K) n L₁ L₂ ρ (fun i => if i = r then a else 0) l =
      ∑ j : ZMod n, L₁ j *
        frobPow (Fintype.card K) n ((j.val : ℤ) + (r.val : ℤ)) (L₂ (l - j - r)) *
        frobPow (Fintype.card K) n (j.val : ℤ) (ρ a) := by
  unfold applyEquiv compLinPoly mapLinPoly
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte, mul_pow]
    rw [pow_q_pow_eq_frobPow K L hn j.val (ρ a),
      pow_q_pow_eq_frobPow K L hn r.val (L₂ (l - j - r)),
      pow_q_pow_eq_frobPow K L hn j.val,
      ← frobPow_add K L hn]
    ring
  · intro i _ hir
    simp [hir]
  · intro hni; exact absurd (Finset.mem_univ r) hni

lemma coeff_eq_zero_of_sum_frobPow_eq_zero (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (ρ : L ≃+* L)
    (f : ZMod n → L)
    (h0 : ∀ a : L, ∑ j : ZMod n, f j * frobPow (Fintype.card K) n (j.val : ℤ) (ρ a) = 0) :
    ∀ j : ZMod n, f j = 0 := by
  have heval : evalLinPoly K L f = evalLinPoly K L (0 : ZMod n → L) := by
    ext x
    rw [evalLinPoly_zero, LinearMap.zero_apply]
    have hx := h0 (ρ.symm x)
    simp only [RingEquiv.apply_symm_apply] at hx
    simpa only [evalLinPoly, LinearMap.coe_mk, AddHom.coe_mk, pow_q_pow_zmod_val K L hn] using hx
  have hf := evalLinPoly_injective K L hn heval
  intro j
  exact congrFun hf j

lemma coeff_eq_of_sum_frobPow_eq (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {n : ℕ} [NeZero n] (hn : Module.finrank K L = n) (ρ : L ≃+* L)
    (f g : ZMod n → L)
    (heq : ∀ a : L, ∑ j : ZMod n, f j * frobPow (Fintype.card K) n (j.val : ℤ) (ρ a) =
      ∑ j : ZMod n, g j * frobPow (Fintype.card K) n (j.val : ℤ) (ρ a)) :
    ∀ j : ZMod n, f j = g j := by
  have h0 : ∀ a : L, ∑ j : ZMod n, (f j - g j) * frobPow (Fintype.card K) n (j.val : ℤ) (ρ a) = 0 := by
    intro a
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (heq a)
  intro j
  exact sub_eq_zero.1 (coeff_eq_zero_of_sum_frobPow_eq_zero K L hn ρ _ h0 j)

lemma thm410_core (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {s : ℕ} (hn : Module.finrank K L = 5) (hs : Nat.Coprime 5 s)
    (g h : ℤ) {η θ : L} (hη : η ≠ 0) (hθ : θ ≠ 0)
    (hnorm : normPow (Fintype.card K) s 5 η ≠ 1)
    (heq : CodeEquiv K L
      (gtgCode (Fintype.card K) 5 2 s g η)
      (gtgCode (Fintype.card K) 5 2 (2 * s) h θ)) : False := by
  classical
  let q := Fintype.card K
  have hcop2s : Nat.Coprime 5 (2 * s) := Nat.Coprime.mul_right (by norm_num) hs
  rcases heq with ⟨c, d, ρ, hL₁, hL₂, hC₂⟩
  let su : ZMod 5 := (s : ZMod 5)
  let gu : ZMod 5 := (g : ZMod 5)
  let hu : ZMod 5 := (h : ZMod 5)
  let α : L := ρ η
  have hα : α ≠ 0 := by
    intro h0
    apply hη
    exact ρ.injective (by simpa [α] using h0)
  haveI : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  have h5 : (5 : ZMod 5) = 0 := by decide
  have hsu_unit : IsUnit su := (ZMod.isUnit_iff_coprime s 5).2 hs.symm
  have hsu_ne0 : su ≠ 0 := hsu_unit.ne_zero
  have h2su_ne0 : 2 * su ≠ 0 := by
    intro h0; exact hsu_ne0 (by linear_combination 3 * h0 - su * h5)
  have h3su_ne0 : 3 * su ≠ 0 := by
    intro h0; exact hsu_ne0 (by linear_combination 2 * h0 - su * h5)
  have h4su_ne0 : 4 * su ≠ 0 := by
    intro h0; exact hsu_ne0 (by linear_combination -h0 + su * h5)
  -- Local ZMod 5-indexed Frobenius φ
  let φ : ZMod 5 → L → L := fun e x => frobPow q 5 (e.val : ℤ) x
  have hφ_int : ∀ (m : ℤ) (x : L), frobPow q 5 m x = φ (m : ZMod 5) x := fun m x =>
    frobPow_zmod_eq q 5 (by rw [Int.cast_natCast, ZMod.natCast_zmod_val]) x
  have hφ_add : ∀ (e₁ e₂ : ZMod 5) (x : L), φ (e₁ + e₂) x = φ e₁ (φ e₂ x) := by
    intro e₁ e₂ x
    dsimp only [φ, q]
    rw [← frobPow_add K L hn]
    exact frobPow_zmod_eq (Fintype.card K) 5
      (by simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]) x
  have hφ_mul : ∀ (e : ZMod 5) (x y : L), φ e (x * y) = φ e x * φ e y := fun e x y =>
    frobPow_map_mul q 5 (e.val : ℤ) x y
  have hφ_add_val : ∀ (e : ZMod 5) (x y : L), φ e (x + y) = φ e x + φ e y := fun e x y =>
    frobPow_map_add K L hn (e.val : ℤ) x y
  have hφ_neg : ∀ (e : ZMod 5) (x : L), φ e (-x) = -φ e x := fun e x =>
    frobPow_map_neg K L hn (e.val : ℤ) x
  have hφ_zero_exp : ∀ (x : L), φ 0 x = x := fun x => by
    dsimp only [φ]; rw [ZMod.val_zero, Nat.cast_zero, frobPow_zero]
  have hφ_zero : ∀ (e : ZMod 5), φ e 0 = 0 := fun e => frobPow_map_zero K L hn (e.val : ℤ)
  have hφ_one : ∀ (e : ZMod 5), φ e 1 = 1 := fun e => frobPow_map_one q 5 (e.val : ℤ)
  have hφ_eq_zero : ∀ (e : ZMod 5) (x : L), φ e x = 0 ↔ x = 0 := fun e x =>
    frobPow_eq_zero_iff K L hn (e.val : ℤ) x
  have hφ_inj : ∀ (e : ZMod 5), Function.Injective (φ e) := fun e =>
    (frobPow_bijective K L hn (e.val : ℤ)).1
  have hφ_sum : ∀ (e : ZMod 5) (F : ZMod 5 → L),
      φ e (∑ j : ZMod 5, F j) = ∑ j : ZMod 5, φ e (F j) := by
    intro e F
    dsimp only [φ, q]
    simp_rw [frobPow_eq_algEquiv K L hn]
    exact map_sum _ _ _
  have hnorm_α : φ 0 α * φ su α * φ (2 * su) α * φ (3 * su) α * φ (4 * su) α ≠ 1 := by
    intro hprod
    apply hnorm
    apply ρ.injective
    rw [map_one, normPow_map_ringEquiv]
    change normPow q s 5 α = 1
    unfold normPow
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    have hpow : ∀ m : ℕ, α ^ (q ^ (s * m)) = φ ((m : ZMod 5) * su) α := by
      intro m
      dsimp only [q]
      rw [pow_q_pow_eq_frobPow K L hn (s * m) α, hφ_int]
      congr 1
      push_cast; ring
    rw [hpow 0, hpow 1, hpow 2, hpow 3, hpow 4]
    simpa [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul] using hprod
  -- Step 1: Membership conditions for gtgCode q 5 2 (2 * s) h θ
  have hmem_gtg : ∀ f ∈ gtgCode q 5 2 (2 * s) h θ,
      f su = 0 ∧ f (3 * su) = 0 ∧ f (4 * su) = θ * φ hu (f 0) := by
    rintro _ ⟨b, rfl⟩
    have hgtg := gtgPoly_apply_of_lt q 5 2 (2 * s) h θ b (by norm_num) (by norm_num) hcop2s
    refine ⟨?_, ?_, ?_⟩
    · apply hgtg.2.2
      · intro i hi
        fin_cases i
        · simp only [Nat.mul_zero, Nat.cast_zero] at hi; exact hsu_ne0 hi
        · push_cast at hi; exact hsu_ne0 (by linear_combination -hi)
      · intro hi
        push_cast at hi; exact h3su_ne0 (by linear_combination -hi)
    · apply hgtg.2.2
      · intro i hi
        fin_cases i
        · simp only [Nat.mul_zero, Nat.cast_zero] at hi; exact h3su_ne0 hi
        · push_cast at hi; exact hsu_ne0 (by linear_combination hi)
      · intro hi
        push_cast at hi; exact hsu_ne0 (by linear_combination -hi)
    · have h0 : gtgPoly q 5 2 (2 * s) h θ b 0 = b ⟨0, by norm_num⟩ := by
        simpa using hgtg.1 ⟨0, by norm_num⟩
      have h4 : gtgPoly q 5 2 (2 * s) h θ b (4 * su) = θ * frobPow q 5 h (b ⟨0, by norm_num⟩) := by
        have hidx : (4 * su : ZMod 5) = (((2 * s) * 2 : ℕ) : ZMod 5) := by
          push_cast; simp only [su]; ring
        rw [hidx]; exact hgtg.2.1
      rw [h4, h0, hφ_int]
  -- Step 2: Show {su, 3*su, 4*su} ⊆ A0 (via Lemma 4.6)
  let A0 : Set (ZMod 5) := univSupp (applyEquiv q 5 c d ρ ''
    { f | ∃ a : L, f = fun r => if r = 0 then a else 0 })
  obtain ⟨j₀, hj₀⟩ := applyEquiv_A_nonempty K L hn ρ hL₁ hL₂
  let us := ZMod.unitOfCoprime s hs.symm
  let A : Set (ZMod 5) := (fun j => (us⁻¹ : (ZMod 5)ˣ).val * j) '' A0
  have hAne : A.Nonempty := ⟨_, j₀, hj₀, rfl⟩
  have hBs := gtgCode_indepSupp_singleton K L hn (k := 2) g η (by norm_num) (by norm_num) hs ⟨1, by norm_num⟩ (Or.inl (by dsimp; norm_num))
  have hlem_s := prove_claim_7 K L 5 (by norm_num) hn _ _ c d ρ hL₁ hL₂ hC₂ _ hBs
  have hBp := gtgCode_indepSupp_pair K L hn (k := 2) g hη (by norm_num) (by norm_num) hs
  have hlem_p := prove_claim_7 K L 5 (by norm_num) hn _ _ c d ρ hL₁ hL₂ hC₂ _ hBp
  have hAsub : ∀ a ∈ A, a = 1 ∨ a = 3 ∨ a = 4 := by
    rintro _ ⟨j, hjA, rfl⟩
    have hmem : j + ((s * 1 : ℕ) : ZMod 5) ∈ uniqueSumSet A0 {((s * 1 : ℕ) : ZMod 5)} := by
      rw [uniqueSumSet_singleton]; exact ⟨j, hjA, rfl⟩
    have hsupp := gtgCode_univSupp_sub_general q 5 2 (2 * s) h θ (by norm_num) (by norm_num) hcop2s (hlem_s hmem)
    rcases hsupp with ⟨m, hm⟩
    have h1 := congrArg (fun z : ZMod 5 => (us⁻¹ : (ZMod 5)ˣ).val * z) hm
    have hL : (us⁻¹ : (ZMod 5)ˣ).val * (j + ((s * 1 : ℕ) : ZMod 5)) =
        (us⁻¹ : (ZMod 5)ˣ).val * j + 1 := by
      rw [mul_add]; congr 1
      push_cast
      change (us⁻¹ : (ZMod 5)ˣ).val * ((us : ZMod 5) * 1) = 1
      rw [mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hR : (us⁻¹ : (ZMod 5)ˣ).val * (((2 * s) * m.1 : ℕ) : ZMod 5) = 2 * (m.1 : ZMod 5) := by
      push_cast
      have hcomm : (us⁻¹ : (ZMod 5)ˣ).val * (2 * (s : ZMod 5) * (m.1 : ZMod 5)) =
          2 * ((us⁻¹ : (ZMod 5)ˣ).val * (us : ZMod 5)) * (m.1 : ZMod 5) := by
        change (us⁻¹ : (ZMod 5)ˣ).val * (2 * (us : ZMod 5) * (m.1 : ZMod 5)) = _
        ring
      rw [hcomm, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    rw [hL, hR] at h1
    fin_cases m
    · right; right; simp only [Nat.cast_zero, mul_zero] at h1; linear_combination h1 - h5
    · left; simp only [Nat.cast_one, mul_one] at h1; linear_combination h1
    · right; left; simp only [Nat.cast_ofNat] at h1; linear_combination h1
  have hpair : ∀ m ∈ uniqueSumSet A {0, 2}, m = 0 ∨ m = 2 ∨ m = 4 := by
    intro m hm
    have hmem : (us : ZMod 5) * m ∈ uniqueSumSet A0 {0, ((s * 2 : ℕ) : ZMod 5)} := by
      rcases hm with ⟨⟨a, b⟩, ⟨⟨j, hjA, rfl⟩, hb, hab⟩, huniq⟩
      have hmb : (us : ZMod 5) * b ∈ ({0, ((s * 2 : ℕ) : ZMod 5)} : Set (ZMod 5)) := by
        rcases Set.mem_insert_iff.1 hb with rfl | hb'
        · left; simp
        · rw [Set.mem_singleton_iff] at hb'; subst hb'; right; push_cast; rfl
      have hsum : j + (us : ZMod 5) * b = (us : ZMod 5) * m := by
        have := congrArg (fun z : ZMod 5 => (us : ZMod 5) * z) hab
        simpa only [mul_add, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] using this
      refine ⟨(j, (us : ZMod 5) * b), ⟨hjA, hmb, hsum⟩, ?_⟩
      rintro ⟨j', b'⟩ ⟨hj'A, hb', hjb'⟩
      have hb's : (us⁻¹ : (ZMod 5)ˣ).val * b' ∈ ({0, 2} : Set (ZMod 5)) := by
        rcases Set.mem_insert_iff.1 hb' with rfl | hb''
        · left; simp
        · rw [Set.mem_singleton_iff] at hb''; subst hb''; right
          push_cast
          change (us⁻¹ : (ZMod 5)ˣ).val * ((us : ZMod 5) * 2) = 2
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      have hsum' : (us⁻¹ : (ZMod 5)ˣ).val * j' + (us⁻¹ : (ZMod 5)ˣ).val * b' = m := by
        have := congrArg (fun z : ZMod 5 => (us⁻¹ : (ZMod 5)ˣ).val * z) hjb'
        simpa only [mul_add, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using this
      have hpeq := huniq ((us⁻¹ : (ZMod 5)ˣ).val * j', (us⁻¹ : (ZMod 5)ˣ).val * b')
        ⟨⟨j', hj'A, rfl⟩, hb's, hsum'⟩
      refine Prod.ext ?_ ?_
      · have h1 := congrArg (fun z : ZMod 5 => (us : ZMod 5) * z) (congrArg Prod.fst hpeq)
        simpa only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] using h1
      · have h2 := congrArg (fun z : ZMod 5 => (us : ZMod 5) * z) (congrArg Prod.snd hpeq)
        simpa only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] using h2
    have hsupp := gtgCode_univSupp_sub_general q 5 2 (2 * s) h θ (by norm_num) (by norm_num) hcop2s (hlem_p hmem)
    rcases hsupp with ⟨r, hr⟩
    have hm_eq : m = 2 * (r.1 : ZMod 5) := by
      have h1 := congrArg (fun z : ZMod 5 => (us⁻¹ : (ZMod 5)ˣ).val * z) hr
      have hL : (us⁻¹ : (ZMod 5)ˣ).val * ((us : ZMod 5) * m) = m := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      have hR : (us⁻¹ : (ZMod 5)ˣ).val * (((2 * s) * r.1 : ℕ) : ZMod 5) = 2 * (r.1 : ZMod 5) := by
        push_cast
        have hcomm : (us⁻¹ : (ZMod 5)ˣ).val * (2 * (s : ZMod 5) * (r.1 : ZMod 5)) =
            2 * ((us⁻¹ : (ZMod 5)ˣ).val * (us : ZMod 5)) * (r.1 : ZMod 5) := by
          change (us⁻¹ : (ZMod 5)ˣ).val * (2 * (us : ZMod 5) * (r.1 : ZMod 5)) = _
          ring
        rw [hcomm, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      rw [← hL, ← hR, h1]
    fin_cases r
    · left; simpa using hm_eq
    · right; left; simpa using hm_eq
    · right; right; exact hm_eq.trans (by decide)
  have h1_of_3 : (3 : ZMod 5) ∈ A → (1 : ZMod 5) ∈ A := by
    intro h3; by_contra h1
    have huniq : (3 : ZMod 5) ∈ uniqueSumSet A {0, 2} := by
      refine ⟨(3, 0), ⟨h3, Or.inl rfl, by decide⟩, ?_⟩
      rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
      rcases Set.mem_insert_iff.1 hy with rfl | hy'
      · rw [add_zero] at hxy; exact Prod.ext hxy rfl
      · rw [Set.mem_singleton_iff] at hy'; subst hy'
        have hx1 : x = 1 := by linear_combination hxy
        exact absurd (hx1 ▸ hx) h1
    rcases hpair 3 huniq with h | h | h <;> exact absurd h (by decide)
  have h1_of_4 : (4 : ZMod 5) ∈ A → (1 : ZMod 5) ∈ A := by
    intro h4; by_contra h1
    have huniq : (1 : ZMod 5) ∈ uniqueSumSet A {0, 2} := by
      refine ⟨(4, 2), ⟨h4, Or.inr rfl, by decide⟩, ?_⟩
      rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
      rcases Set.mem_insert_iff.1 hy with rfl | hy'
      · rw [add_zero] at hxy; exact absurd (hxy ▸ hx) h1
      · rw [Set.mem_singleton_iff] at hy'; subst hy'
        have hx4 : x = 4 := by linear_combination hxy - h5
        exact Prod.ext hx4 rfl
    rcases hpair 1 huniq with h | h | h <;> exact absurd h (by decide)
  have hA1 : (1 : ZMod 5) ∈ A := by
    rcases hAne with ⟨a, ha⟩
    rcases hAsub a ha with rfl | rfl | rfl
    · exact ha
    · exact h1_of_3 ha
    · exact h1_of_4 ha
  have hA4 : (4 : ZMod 5) ∈ A := by
    by_contra h4
    have huniq : (1 : ZMod 5) ∈ uniqueSumSet A {0, 2} := by
      refine ⟨(1, 0), ⟨hA1, Or.inl rfl, by decide⟩, ?_⟩
      rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
      rcases Set.mem_insert_iff.1 hy with rfl | hy'
      · rw [add_zero] at hxy; exact Prod.ext hxy rfl
      · rw [Set.mem_singleton_iff] at hy'; subst hy'
        have hx4 : x = 4 := by linear_combination hxy - h5
        exact absurd (hx4 ▸ hx) h4
    rcases hpair 1 huniq with h | h | h <;> exact absurd h (by decide)
  have hA3 : (3 : ZMod 5) ∈ A := by
    by_contra h3
    have huniq : (3 : ZMod 5) ∈ uniqueSumSet A {0, 2} := by
      refine ⟨(1, 2), ⟨hA1, Or.inr rfl, by decide⟩, ?_⟩
      rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
      rcases Set.mem_insert_iff.1 hy with rfl | hy'
      · rw [add_zero] at hxy; exact absurd (hxy ▸ hx) h3
      · rw [Set.mem_singleton_iff] at hy'; subst hy'
        have hx1 : x = 1 := by linear_combination hxy
        exact Prod.ext hx1 rfl
    rcases hpair 3 huniq with h | h | h <;> exact absurd h (by decide)
  have hA0_mem : ∀ r : ZMod 5, r ∈ A → ∃ j : ZMod 5, c j ≠ 0 ∧ d (r * su - j) ≠ 0 := by
    rintro r ⟨j, hjA0, rfl⟩
    have hj_eq : ((us⁻¹ : (ZMod 5)ˣ).val * j) * su = j := by
      change (us⁻¹ : (ZMod 5)ˣ).val * j * (us : ZMod 5) = j
      rw [mul_comm _ j, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    rw [hj_eq]
    rcases hjA0 with ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha⟩
    have hne := (applyEquiv_monomial_coeff_ne_zero_iff K L hn c d ρ 0 j).1 ⟨a, ha⟩
    rcases hne with ⟨k, hk1, hk2⟩
    exact ⟨k, hk1, by simpa using hk2⟩
  have hA0_su : ∃ j : ZMod 5, c j ≠ 0 ∧ d (su - j) ≠ 0 := by
    simpa using hA0_mem 1 hA1
  have hA0_3su : ∃ j : ZMod 5, c j ≠ 0 ∧ d (3 * su - j) ≠ 0 := hA0_mem 3 hA3
  have hA0_4su : ∃ j : ZMod 5, c j ≠ 0 ∧ d (4 * su - j) ≠ 0 := hA0_mem 4 hA4
  -- Step 3: Derive the 6 coefficient equations on c and d
  -- First, from τ(a₁ x^{q^s}) ∈ gtgCode q 5 2 (2*s) h θ
  have hmon_s_mem : ∀ a₁ : L, applyEquiv q 5 c d ρ (fun i => if i = su then a₁ else 0) ∈
      gtgCode q 5 2 (2 * s) h θ := by
    intro a₁
    rw [hC₂]
    refine ⟨gtgPoly q 5 2 s g η (fun i => if i = ⟨1, by norm_num⟩ then a₁ else 0), ⟨_, rfl⟩, ?_⟩
    congr 1
    funext i
    have hgtg := gtgPoly_apply_of_lt q 5 2 s g η (fun i => if i = ⟨1, by norm_num⟩ then a₁ else 0)
      (by norm_num) (by norm_num) hs
    by_cases hi : i = su
    · subst hi
      have h1 := hgtg.1 ⟨1, by norm_num⟩
      simpa [su] using h1
    · rw [if_neg hi]
      by_cases hi0 : i = 0
      · subst hi0
        have h0 := hgtg.1 ⟨0, by norm_num⟩
        simpa using h0
      · by_cases hi2 : i = 2 * su
        · subst hi2
          have h2 := hgtg.2.1
          have hidx : (2 * su : ZMod 5) = ((s * 2 : ℕ) : ZMod 5) := by push_cast; simp [su]; ring
          rw [hidx, h2]; dsimp only [q]; simp [frobPow_map_zero K L hn]
        · apply hgtg.2.2
          · intro j hj
            fin_cases j
            · simp only [Nat.mul_zero, Nat.cast_zero] at hj; exact hi0 hj
            · simp only [Nat.mul_one] at hj; exact hi hj
          · intro hj
            exact hi2 (by simpa [Nat.cast_mul, su, mul_comm] using hj)
  have heq1 : ∀ j : ZMod 5, c j * d (-j) = 0 := by
    have hsum0 : ∀ a₁ : L, ∑ j : ZMod 5,
        (c j * φ (j + su) (d (-j))) * frobPow q 5 (j.val : ℤ) (ρ a₁) = 0 := by
      intro a₁
      have h := (hmem_gtg _ (hmon_s_mem a₁)).1
      rw [applyEquiv_monomial_eval K L hn] at h
      convert h using 1
      apply Finset.sum_congr rfl
      intro j _
      have hidx1 : su - j - su = -j := by ring
      rw [hidx1]
      congr 2
      change φ (j + su) (d (-j)) = frobPow q 5 ((j.val : ℤ) + (su.val : ℤ)) (d (-j))
      rw [hφ_int]; congr 1
    have hcoeff := coeff_eq_zero_of_sum_frobPow_eq_zero K L hn ρ _ hsum0
    intro j
    rcases mul_eq_zero.1 (hcoeff j) with hcj | hdj
    · rw [hcj, zero_mul]
    · rw [(hφ_eq_zero _ _).1 hdj, mul_zero]
  have heq2 : ∀ j : ZMod 5, c j * d (2 * su - j) = 0 := by
    have hsum0 : ∀ a₁ : L, ∑ j : ZMod 5,
        (c j * φ (j + su) (d (2 * su - j))) * frobPow q 5 (j.val : ℤ) (ρ a₁) = 0 := by
      intro a₁
      have h := (hmem_gtg _ (hmon_s_mem a₁)).2.1
      rw [applyEquiv_monomial_eval K L hn] at h
      convert h using 1
      apply Finset.sum_congr rfl
      intro j _
      have hidx1 : 3 * su - j - su = 2 * su - j := by ring
      rw [hidx1]
      congr 2
      change φ (j + su) (d (2 * su - j)) = frobPow q 5 ((j.val : ℤ) + (su.val : ℤ)) (d (2 * su - j))
      rw [hφ_int]; congr 1
    have hcoeff := coeff_eq_zero_of_sum_frobPow_eq_zero K L hn ρ _ hsum0
    intro j
    rcases mul_eq_zero.1 (hcoeff j) with hcj | hdj
    · rw [hcj, zero_mul]
    · rw [(hφ_eq_zero _ _).1 hdj, mul_zero]
  have heq3 : ∀ j : ZMod 5,
      θ * φ hu (c (j - hu)) * φ (j + su) (d (hu - j - su)) =
        c j * φ (j + su) (d (3 * su - j)) := by
    have hsum_eq : ∀ a₁ : L,
        ∑ j : ZMod 5, (θ * φ hu (c (j - hu)) * φ (j + su) (d (hu - j - su))) *
          frobPow q 5 (j.val : ℤ) (ρ a₁) =
        ∑ j : ZMod 5, (c j * φ (j + su) (d (3 * su - j))) *
          frobPow q 5 (j.val : ℤ) (ρ a₁) := by
      intro a₁
      have h := (hmem_gtg _ (hmon_s_mem a₁)).2.2
      rw [applyEquiv_monomial_eval K L hn, applyEquiv_monomial_eval K L hn] at h
      symm
      calc ∑ j : ZMod 5, (c j * φ (j + su) (d (3 * su - j))) * frobPow q 5 (j.val : ℤ) (ρ a₁)
          = ∑ j : ZMod 5, c j * frobPow q 5 ((j.val : ℤ) + (su.val : ℤ)) (d (4 * su - j - su)) *
              frobPow q 5 (j.val : ℤ) (ρ a₁) := by
            apply Finset.sum_congr rfl; intro j _
            have hidx : 4 * su - j - su = 3 * su - j := by ring
            rw [hidx]
            congr 2
            change φ (j + su) (d (3 * su - j)) = frobPow q 5 ((j.val : ℤ) + (su.val : ℤ)) (d (3 * su - j))
            rw [hφ_int]; congr 1
        _ = θ * φ hu (∑ j : ZMod 5, c j * frobPow q 5 ((j.val : ℤ) + (su.val : ℤ)) (d (0 - j - su)) *
              frobPow q 5 (j.val : ℤ) (ρ a₁)) := h
        _ = ∑ j : ZMod 5, θ * φ hu (c j) * φ (hu + j + su) (d (-j - su)) *
              φ (hu + j) (ρ a₁) := by
            rw [hφ_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            rw [hφ_mul, hφ_mul, hφ_int, hφ_int, ← hφ_add, ← hφ_add]
            have hidx1 : (0 : ZMod 5) - j - su = -j - su := by ring
            have he1 : hu + (((j.val : ℤ) + (su.val : ℤ) : ℤ) : ZMod 5) = hu + j + su := by
              push_cast; simp [add_assoc]
            have he2 : hu + ((j.val : ℤ) : ZMod 5) = hu + j := by push_cast; simp
            rw [hidx1, he1, he2]; ring
        _ = ∑ j : ZMod 5, (θ * φ hu (c (j - hu)) * φ (j + su) (d (hu - j - su))) *
              frobPow q 5 (j.val : ℤ) (ρ a₁) := by
            refine Fintype.sum_equiv (Equiv.addRight hu) _ _ ?_
            intro j
            simp only [Equiv.coe_addRight, add_sub_cancel_right]
            have h1 : hu + j + su = j + hu + su := by ring
            have h2 : hu - (j + hu) - su = -j - su := by ring
            have h3 : frobPow q 5 ((j + hu).val : ℤ) (ρ a₁) = φ (hu + j) (ρ a₁) := by
              rw [hφ_int]; congr 1; push_cast; simp [add_comm]
            rw [h1, h2, h3]
    exact coeff_eq_of_sum_frobPow_eq K L hn ρ _ _ hsum_eq
  -- Next, from τ(a₀ x + η a₀^{q^g} x^{q^{2s}}) ∈ gtgCode q 5 2 (2*s) h θ
  have hpair_eval : ∀ (a₀ : L) (l : ZMod 5),
      applyEquiv q 5 c d ρ
        (gtgPoly q 5 2 s g η (fun i => if i = ⟨0, by norm_num⟩ then a₀ else 0)) l =
        (∑ j : ZMod 5, c j * φ j (d (l - j)) * φ j (ρ a₀)) +
        (∑ j : ZMod 5, c j * φ (j + 2 * su) (d (l - j - 2 * su)) * φ j α * φ (j + gu) (ρ a₀)) := by
    intro a₀ l
    have hsplit : gtgPoly q 5 2 s g η (fun i => if i = ⟨0, by norm_num⟩ then a₀ else 0) =
        (fun i => if i = 0 then a₀ else 0) +
        (fun i => if i = 2 * su then η * frobPow q 5 g a₀ else 0) := by
      funext i
      simp only [Pi.add_apply]
      have hgtg := gtgPoly_apply_of_lt q 5 2 s g η (fun i => if i = ⟨0, by norm_num⟩ then a₀ else 0)
        (by norm_num) (by norm_num) hs
      by_cases hi0 : i = 0
      · subst hi0
        have h0 := hgtg.1 ⟨0, by norm_num⟩
        have hne : (0 : ZMod 5) ≠ 2 * su := Ne.symm h2su_ne0
        simpa [hne] using h0
      · by_cases hi2 : i = 2 * su
        · subst hi2
          have h2 := hgtg.2.1
          have hidx : (2 * su : ZMod 5) = ((s * 2 : ℕ) : ZMod 5) := by push_cast; simp [su]; ring
          rw [if_neg hi0, if_pos rfl, zero_add, hidx, h2]; simp
        · rw [if_neg hi0, if_neg hi2, add_zero]
          by_cases his : i = su
          · subst his
            have h1 := hgtg.1 ⟨1, by norm_num⟩
            simpa [su] using h1
          · apply hgtg.2.2
            · intro j hj
              fin_cases j
              · simp only [Nat.mul_zero, Nat.cast_zero] at hj; exact hi0 hj
              · simp only [Nat.mul_one] at hj; exact his hj
            · intro hj
              exact hi2 (by simpa [Nat.cast_mul, su, mul_comm] using hj)
    rw [hsplit]
    unfold applyEquiv
    rw [mapLinPoly_add, compLinPoly_add_left K L hn, compLinPoly_add_right K L hn]
    change applyEquiv q 5 c d ρ (fun i => if i = 0 then a₀ else 0) l +
        applyEquiv q 5 c d ρ (fun i => if i = 2 * su then η * frobPow q 5 g a₀ else 0) l = _
    rw [applyEquiv_monomial_eval K L hn, applyEquiv_monomial_eval K L hn]
    congr 1
    · apply Finset.sum_congr rfl; intro j _
      rw [hφ_int, hφ_int]
      have h1 : (((j.val : ℤ) + ((0 : ZMod 5).val : ℤ) : ℤ) : ZMod 5) = j := by push_cast; simp
      have h2 : ((j.val : ℤ) : ZMod 5) = j := by push_cast; simp
      rw [h1, h2, sub_zero]
    · apply Finset.sum_congr rfl; intro j _
      rw [map_mul, frobPow_ringEquiv, frobPow_map_mul, hφ_int, hφ_int, hφ_int, hφ_int, ← hφ_add]
      have h1 : (((j.val : ℤ) + ((2 * su : ZMod 5).val : ℤ) : ℤ) : ZMod 5) = j + 2 * su := by
        push_cast; simp
      have h2 : ((j.val : ℤ) : ZMod 5) = j := by push_cast; simp
      rw [h1, h2]
      dsimp only [α, gu]; ring
  have hpair_mem : ∀ a₀ : L,
      applyEquiv q 5 c d ρ
        (gtgPoly q 5 2 s g η (fun i => if i = ⟨0, by norm_num⟩ then a₀ else 0)) ∈
        gtgCode q 5 2 (2 * s) h θ := by
    intro a₀; rw [hC₂]; exact ⟨_, ⟨_, rfl⟩, rfl⟩
  have hpair_zero_coeff : ∀ (l : ZMod 5),
      (∀ a₀ : L, applyEquiv q 5 c d ρ
        (gtgPoly q 5 2 s g η (fun i => if i = ⟨0, by norm_num⟩ then a₀ else 0)) l = 0) →
      ∀ j : ZMod 5,
        c j * φ j (d (l - j)) +
        c (j - gu) * φ (j - gu) α * φ (j - gu + 2 * su) (d (l - j + gu - 2 * su)) = 0 := by
    intro l hl0
    apply coeff_eq_zero_of_sum_frobPow_eq_zero K L hn ρ
    intro a₀
    have h0 := hl0 a₀
    rw [hpair_eval] at h0
    have hreindex :
        (∑ j : ZMod 5, c j * φ (j + 2 * su) (d (l - j - 2 * su)) * φ j α * φ (j + gu) (ρ a₀)) =
        ∑ j : ZMod 5, (c (j - gu) * φ (j - gu) α * φ (j - gu + 2 * su) (d (l - j + gu - 2 * su))) *
          φ j (ρ a₀) := by
      refine Fintype.sum_equiv (Equiv.addRight gu) _ _ ?_
      intro j
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
      have hidx : l - (j + gu) + gu - 2 * su = l - j - 2 * su := by ring
      rw [hidx]; ring
    rw [hreindex, ← Finset.sum_add_distrib] at h0
    convert h0 using 1
    apply Finset.sum_congr rfl; intro j _
    have hj : frobPow q 5 (j.val : ℤ) (ρ a₀) = φ j (ρ a₀) := by
      rw [hφ_int]; congr 1; push_cast; simp
    rw [hj]; ring
  have heq4 : ∀ j : ZMod 5,
      c j * φ j (d (su - j)) +
      c (j - gu) * φ (j - gu) α * φ (j - gu + 2 * su) (d (gu - j - su)) = 0 := by
    have h := hpair_zero_coeff su (fun a₀ => (hmem_gtg _ (hpair_mem a₀)).1)
    intro j
    have hidx : su - j + gu - 2 * su = gu - j - su := by ring
    simpa only [hidx] using h j
  have heq5 : ∀ j : ZMod 5,
      c j * φ j (d (3 * su - j)) +
      c (j - gu) * φ (j - gu) α * φ (j - gu + 2 * su) (d (su + gu - j)) = 0 := by
    have h := hpair_zero_coeff (3 * su) (fun a₀ => (hmem_gtg _ (hpair_mem a₀)).2.1)
    intro j
    have hidx : 3 * su - j + gu - 2 * su = su + gu - j := by ring
    simpa only [hidx] using h j
  have heq6 :
      (∑ j : ZMod 5, c j * φ j (d (4 * su - j))) =
      θ * φ hu (∑ j : ZMod 5, c j * φ (j + 2 * su) (d (3 * su - j)) * φ j α) := by
    have h := (hmem_gtg _ (hpair_mem 1)).2.2
    rw [hpair_eval, hpair_eval, map_one] at h
    simp only [hφ_one, mul_one] at h
    have hsum_zero1 : (∑ j : ZMod 5, c j * φ (j + 2 * su) (d (4 * su - j - 2 * su)) * φ j α) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      have hidx : 4 * su - j - 2 * su = 2 * su - j := by ring
      rw [hidx]
      rcases mul_eq_zero.1 (heq2 j) with hcj | hdj
      · rw [hcj, zero_mul, zero_mul]
      · rw [hdj, hφ_zero, mul_zero, zero_mul]
    have hsum_zero2 : (∑ j : ZMod 5, c j * φ j (d (0 - j))) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      rw [zero_sub]
      rcases mul_eq_zero.1 (heq1 j) with hcj | hdj
      · rw [hcj, zero_mul]
      · rw [hdj, hφ_zero, mul_zero]
    rw [hsum_zero1, add_zero, hsum_zero2, zero_add] at h
    convert h using 3
    apply Finset.sum_congr rfl; intro j _
    have hidx : (0 : ZMod 5) - j - 2 * su = 3 * su - j := by linear_combination -su * h5
    rw [hidx]
  -- Step 4: Support classification of S_c and S_d
  let Sc : Finset (ZMod 5) := Finset.univ.filter (fun j => c j ≠ 0)
  let Sd : Finset (ZMod 5) := Finset.univ.filter (fun m => d m ≠ 0)
  have hSc_ne : Sc.Nonempty := by
    rcases hA0_su with ⟨j, hj, _⟩
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  have hSd_ne : Sd.Nonempty := by
    rcases hA0_su with ⟨j, _, hdj⟩
    exact ⟨su - j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hdj⟩⟩
  have hdisj : ∀ j ∈ Sc, ∀ m ∈ Sd, j + m ≠ 0 ∧ j + m ≠ 2 * su := by
    intro j hj m hm
    have hcj : c j ≠ 0 := (Finset.mem_filter.1 hj).2
    have hdm : d m ≠ 0 := (Finset.mem_filter.1 hm).2
    constructor
    · intro h0
      have hm_eq : m = -j := eq_neg_of_add_eq_zero_right h0
      rw [hm_eq] at hdm
      exact mul_ne_zero hcj hdm (heq1 j)
    · intro h2
      have hm_eq : m = 2 * su - j := by linear_combination h2
      rw [hm_eq] at hdm
      exact mul_ne_zero hcj hdm (heq2 j)
  have hSc_sub_compl : ∀ m ∈ Sd, Sc ⊆ Finset.univ \ {-m, 2 * su - m} := by
    intro m hm j hj
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    have ⟨h1, h2⟩ := hdisj j hj m hm
    exact ⟨fun h => h1 (by linear_combination h), fun h => h2 (by linear_combination h)⟩
  have hSd_sub_compl : ∀ j ∈ Sc, Sd ⊆ Finset.univ \ {-j, 2 * su - j} := by
    intro j hj m hm
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    have ⟨h1, h2⟩ := hdisj j hj m hm
    exact ⟨fun h => h1 (by linear_combination h), fun h => h2 (by linear_combination h)⟩
  have hpair_card : ∀ x : ZMod 5, ({-x, 2 * su - x} : Finset (ZMod 5)).card = 2 := by
    intro x
    rw [Finset.card_pair]
    intro heq_x
    exact h2su_ne0 (by linear_combination -heq_x)
  have hcompl_card : ∀ x : ZMod 5, (Finset.univ \ {-x, 2 * su - x} : Finset (ZMod 5)).card = 3 := by
    intro x
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, hpair_card]
  have hSc_le3 : Sc.card ≤ 3 := by
    rcases hSd_ne with ⟨m, hm⟩
    exact (Finset.card_le_card (hSc_sub_compl m hm)).trans_eq (hcompl_card m)
  have hSd_le3 : Sd.card ≤ 3 := by
    rcases hSc_ne with ⟨j, hj⟩
    exact (Finset.card_le_card (hSd_sub_compl j hj)).trans_eq (hcompl_card j)
  have hSc_pos : 1 ≤ Sc.card := Finset.card_pos.2 hSc_ne
  -- Case split on Sc.card ∈ {1, 2, 3}
  interval_cases hSc_card : Sc.card
  · -- Case (c): Sc.card = 1
    obtain ⟨u, huSc⟩ := Finset.card_eq_one.1 hSc_card
    have hcu : c u ≠ 0 := by
      have hu_m : u ∈ Sc := by rw [huSc]; simp
      exact (Finset.mem_filter.1 hu_m).2
    have hc_other : ∀ j : ZMod 5, j ≠ u → c j = 0 := by
      intro j hju
      by_contra hcj
      have hj : j ∈ Sc := Finset.mem_filter.2 ⟨Finset.mem_univ _, hcj⟩
      rw [huSc, Finset.mem_singleton] at hj
      exact hju hj
    have hd_su : d (su - u) ≠ 0 := by
      rcases hA0_su with ⟨j, hcj, hdj⟩
      have hj : j = u := by
        by_contra hne; exact hcj (hc_other j hne)
      rwa [← hj]
    have hd_3su : d (3 * su - u) ≠ 0 := by
      rcases hA0_3su with ⟨j, hcj, hdj⟩
      have hj : j = u := by
        by_contra hne; exact hcj (hc_other j hne)
      rwa [← hj]
    have hd_4su : d (4 * su - u) ≠ 0 := by
      rcases hA0_4su with ⟨j, hcj, hdj⟩
      have hj : j = u := by
        by_contra hne; exact hcj (hc_other j hne)
      rwa [← hj]
    -- From heq4 at j = u: g = 0
    have hgu0 : gu = 0 := by
      have h4u := heq4 u
      by_contra hgu
      have hcu_g : c (u - gu) = 0 := hc_other (u - gu) (fun heq_u => hgu (by linear_combination -heq_u))
      rw [hcu_g, zero_mul, zero_mul, add_zero] at h4u
      exact mul_ne_zero hcu (mt (hφ_eq_zero _ _).1 hd_su) h4u
    -- From heq3 at j = u: h = 0
    have hhu0 : hu = 0 := by
      have h3u := heq3 u
      by_contra hhu
      have hcu_h : c (u - hu) = 0 := hc_other (u - hu) (fun heq_u => hhu (by linear_combination -heq_u))
      rw [hcu_h, hφ_zero, mul_zero, zero_mul] at h3u
      exact mul_ne_zero hcu (mt (hφ_eq_zero _ _).1 hd_3su) h3u.symm
    -- Substitute g = 0 into heq4 and heq5 at j = u
    have hrel1 : d (su - u) = -(α * φ (2 * su) (d (4 * su - u))) := by
      have h4u := heq4 u
      rw [hgu0, sub_zero, zero_sub] at h4u
      have hidx : -u - su = 4 * su - u := by linear_combination -su * h5
      rw [hidx] at h4u
      have hmul0 : c u * (φ u (d (su - u)) + φ u α * φ (u + 2 * su) (d (4 * su - u))) = 0 := by
        linear_combination h4u
      have hsum0 : φ u (d (su - u)) + φ u α * φ (u + 2 * su) (d (4 * su - u)) = 0 :=
        (mul_eq_zero.1 hmul0).resolve_left hcu
      apply hφ_inj u
      rw [hφ_neg, hφ_mul, ← hφ_add]
      exact eq_neg_of_add_eq_zero_left hsum0
    have hrel2 : d (3 * su - u) = -(α * φ (2 * su) (d (su - u))) := by
      have h5u := heq5 u
      rw [hgu0, sub_zero, add_zero] at h5u
      have hmul0 : c u * (φ u (d (3 * su - u)) + φ u α * φ (u + 2 * su) (d (su - u))) = 0 := by
        linear_combination h5u
      have hsum0 : φ u (d (3 * su - u)) + φ u α * φ (u + 2 * su) (d (su - u)) = 0 :=
        (mul_eq_zero.1 hmul0).resolve_left hcu
      apply hφ_inj u
      rw [hφ_neg, hφ_mul, ← hφ_add]
      exact eq_neg_of_add_eq_zero_left hsum0
    have hy_eq : d (3 * su - u) = α * φ (2 * su) α * φ (4 * su) (d (4 * su - u)) := by
      rw [hrel2, hrel1, hφ_neg, hφ_mul, ← hφ_add]
      have h4 : 2 * su + 2 * su = 4 * su := by ring
      rw [h4]; ring
    -- From heq3 at j = u with hu = 0
    have hrel3 : θ * φ (u + su) (d (4 * su - u)) = φ (u + su) (d (3 * su - u)) := by
      have h3u := heq3 u
      rw [hhu0, sub_zero, zero_sub, hφ_zero_exp] at h3u
      have hidx : -u - su = 4 * su - u := by linear_combination -su * h5
      rw [hidx] at h3u
      have hmul0 : c u * (θ * φ (u + su) (d (4 * su - u)) - φ (u + su) (d (3 * su - u))) = 0 := by
        linear_combination h3u
      exact sub_eq_zero.1 ((mul_eq_zero.1 hmul0).resolve_left hcu)
    -- From heq6 with hu = 0 and only j = u nonzero
    have hrel4 : φ u (d (4 * su - u)) = θ * φ (u + 2 * su) (d (3 * su - u)) * φ u α := by
      have h6 := heq6
      rw [hhu0, hφ_zero_exp] at h6
      rw [Finset.sum_eq_single u, Finset.sum_eq_single u] at h6
      · have hmul0 : c u * (φ u (d (4 * su - u)) - θ * φ (u + 2 * su) (d (3 * su - u)) * φ u α) = 0 := by
          linear_combination h6
        exact sub_eq_zero.1 ((mul_eq_zero.1 hmul0).resolve_left hcu)
      · intro j _ hju; rw [hc_other j hju, zero_mul, zero_mul]
      · intro hni; exact absurd (Finset.mem_univ u) hni
      · intro j _ hju; rw [hc_other j hju, zero_mul]
      · intro hni; exact absurd (Finset.mem_univ u) hni
    -- Eliminate θ between hrel3 and hrel4
    have helim : φ u α * φ (u + su) (d (3 * su - u)) * φ (u + 2 * su) (d (3 * su - u)) =
        φ u (d (4 * su - u)) * φ (u + su) (d (4 * su - u)) := by
      have h1 : θ * (φ u α * φ (u + su) (d (3 * su - u)) * φ (u + 2 * su) (d (3 * su - u))) =
          θ * (φ u (d (4 * su - u)) * φ (u + su) (d (4 * su - u))) := by
        calc θ * (φ u α * φ (u + su) (d (3 * su - u)) * φ (u + 2 * su) (d (3 * su - u)))
            = (θ * φ (u + 2 * su) (d (3 * su - u)) * φ u α) * φ (u + su) (d (3 * su - u)) := by ring
          _ = φ u (d (4 * su - u)) * (θ * φ (u + su) (d (4 * su - u))) := by rw [← hrel4, ← hrel3]
          _ = θ * (φ u (d (4 * su - u)) * φ (u + su) (d (4 * su - u))) := by ring
      exact mul_left_cancel₀ hθ h1
    have helim0 : α * φ su (d (3 * su - u)) * φ (2 * su) (d (3 * su - u)) =
        d (4 * su - u) * φ su (d (4 * su - u)) := by
      apply hφ_inj u
      simp only [hφ_mul, ← hφ_add]
      exact helim
    -- Plug hy_eq into helim0
    rw [hy_eq] at helim0
    simp only [hφ_mul, ← hφ_add] at helim0
    have he1 : su + 2 * su = 3 * su := by ring
    have he2 : su + 4 * su = 0 := by linear_combination su * h5
    have he3 : 2 * su + 2 * su = 4 * su := by ring
    have he4 : 2 * su + 4 * su = su := by linear_combination su * h5
    rw [he1, he2, he3, he4, hφ_zero_exp] at helim0
    have hxx_ne : d (4 * su - u) * φ su (d (4 * su - u)) ≠ 0 :=
      mul_ne_zero hd_4su (mt (hφ_eq_zero _ _).1 hd_4su)
    apply hnorm_α
    rw [hφ_zero_exp]
    apply mul_right_cancel₀ hxx_ne
    rw [one_mul]
    linear_combination helim0
  · -- Case (a): Sc.card = 2
    obtain ⟨u, v, huv, hSc_eq⟩ := Finset.card_eq_two.1 hSc_card
    have huSc : u ∈ Sc := by rw [hSc_eq]; simp
    have hvSc : v ∈ Sc := by rw [hSc_eq]; simp
    have hSd_ge2 : 2 ≤ Sd.card := by
      by_contra hlt
      have hSd1 : Sd.card = 1 := by
        have := Finset.card_pos.2 hSd_ne; omega
      obtain ⟨m, hmSd⟩ := Finset.card_eq_one.1 hSd1
      have hsub3 : ({su, 3 * su, 4 * su} : Finset (ZMod 5)) ⊆ {u + m, v + m} := by
        have hmem_pair : ∀ l : ZMod 5, (∃ j : ZMod 5, c j ≠ 0 ∧ d (l - j) ≠ 0) →
            l ∈ ({u + m, v + m} : Finset (ZMod 5)) := by
          rintro l ⟨j, hcj, hdj⟩
          have hjSc : j ∈ Sc := Finset.mem_filter.2 ⟨Finset.mem_univ _, hcj⟩
          have hljSd : l - j ∈ Sd := Finset.mem_filter.2 ⟨Finset.mem_univ _, hdj⟩
          rw [hmSd, Finset.mem_singleton] at hljSd
          have hl_eq : l = j + m := by linear_combination hljSd
          rw [hSc_eq, Finset.mem_insert, Finset.mem_singleton] at hjSc
          rcases hjSc with rfl | rfl <;> simp [hl_eq]
        intro l hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl
        · exact hmem_pair _ hA0_su
        · exact hmem_pair _ hA0_3su
        · exact hmem_pair _ hA0_4su
      have hcard3 : ({su, 3 * su, 4 * su} : Finset (ZMod 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h; exact hsu_ne0 (by linear_combination -h)
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => h2su_ne0 (by linear_combination -h), fun h => h3su_ne0 (by linear_combination -h)⟩
      have hcard2 : ({u + m, v + m} : Finset (ZMod 5)).card ≤ 2 := Finset.card_le_two
      have hle := Finset.card_le_card hsub3
      omega
    have hSd_ne3 : Sd.card ≠ 3 := by
      intro hSd3
      have h1 : Sd = Finset.univ \ {-u, 2 * su - u} :=
        Finset.eq_of_subset_of_card_le (hSd_sub_compl u huSc) (by rw [hcompl_card, hSd3])
      have h2 : Sd = Finset.univ \ {-v, 2 * su - v} :=
        Finset.eq_of_subset_of_card_le (hSd_sub_compl v hvSc) (by rw [hcompl_card, hSd3])
      have heq_sdiff : Finset.univ \ ({-u, 2 * su - u} : Finset (ZMod 5)) =
          Finset.univ \ {-v, 2 * su - v} := h1.symm.trans h2
      have hmem_pair : ∀ x : ZMod 5, x ∈ ({-u, 2 * su - u} : Finset (ZMod 5)) ↔
          x ∈ ({-v, 2 * su - v} : Finset (ZMod 5)) := by
        intro x
        have hnot : x ∉ Finset.univ \ ({-u, 2 * su - u} : Finset (ZMod 5)) ↔
            x ∉ Finset.univ \ ({-v, 2 * su - v} : Finset (ZMod 5)) := by rw [heq_sdiff]
        simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] using hnot
      have h_mu : (-u : ZMod 5) ∈ ({-v, 2 * su - v} : Finset (ZMod 5)) :=
        (hmem_pair (-u)).1 (Finset.mem_insert_self _ _)
      have h_2u : (2 * su - u : ZMod 5) ∈ ({-v, 2 * su - v} : Finset (ZMod 5)) :=
        (hmem_pair (2 * su - u)).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [Finset.mem_insert, Finset.mem_singleton] at h_mu h_2u
      rcases h_mu with h_mu | h_mu
      · exact huv (by linear_combination -h_mu)
      · rcases h_2u with h_2u | h_2u
        · exact h4su_ne0 (by linear_combination h_2u - h_mu)
        · exact huv (by linear_combination -h_2u)
    have hSd2 : Sd.card = 2 := by omega
    -- Show v = u - 2*su or u = v - 2*su
    have hrel_uv : v = u - 2 * su ∨ u = v - 2 * su := by
      by_contra hneither
      push_neg at hneither
      rcases hneither with ⟨h1, h2⟩
      let Z : Finset (ZMod 5) := {-u, -v, 2 * su - u, 2 * su - v}
      have hZ_sub : Sd ⊆ Finset.univ \ Z := by
        intro m hm
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Z, Finset.mem_insert, Finset.mem_singleton, not_or]
        have ⟨hu1, hu2⟩ := hdisj u huSc m hm
        have ⟨hv1, hv2⟩ := hdisj v hvSc m hm
        exact ⟨fun h => hu1 (by linear_combination h), fun h => hv1 (by linear_combination h),
          fun h => hu2 (by linear_combination h), fun h => hv2 (by linear_combination h)⟩
      have hZ_card : Z.card = 4 := by
        dsimp only [Z]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h; exact huv (by linear_combination -h)
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => h1 (by linear_combination -h), fun h => h2su_ne0 (by linear_combination -h)⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => huv (by linear_combination -h),
            fun h => h2su_ne0 (by linear_combination -h),
            fun h => h2 (by linear_combination -h)⟩
      have hle := Finset.card_le_card hZ_sub
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, hZ_card, hSd2] at hle
      omega
    -- WLOG choose w such that Sc = {w, w - 2*su}
    have hWLOG : ∃ w : ZMod 5, Sc = {w, w - 2 * su} := by
      rcases hrel_uv with rfl | rfl
      · exact ⟨u, hSc_eq⟩
      · exact ⟨v, by rw [hSc_eq, Finset.pair_comm]⟩
    rcases hWLOG with ⟨w, hSc_w⟩
    have hcw : c w ≠ 0 := by
      have hm : w ∈ Sc := by rw [hSc_w]; simp
      exact (Finset.mem_filter.1 hm).2
    have hcw2 : c (w - 2 * su) ≠ 0 := by
      have hm : w - 2 * su ∈ Sc := by rw [hSc_w]; simp
      exact (Finset.mem_filter.1 hm).2
    have hc_other : ∀ j : ZMod 5, j ≠ w → j ≠ w - 2 * su → c j = 0 := by
      intro j h1 h2
      by_contra hcj
      have hj : j ∈ Sc := Finset.mem_filter.2 ⟨Finset.mem_univ _, hcj⟩
      rw [hSc_w, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
    have hSd_w : Sd = {su - w, 3 * su - w} := by
      have hsub : Sd ⊆ {su - w, 3 * su - w} := by
        intro m hm
        have ⟨hw1, hw2⟩ := hdisj w (by rw [hSc_w]; simp) m hm
        have ⟨hw3, hw4⟩ := hdisj (w - 2 * su) (by rw [hSc_w]; simp) m hm
        have hsum_cases : m + w = 0 ∨ m + w = su ∨ m + w = 2 * su ∨ m + w = 3 * su ∨ m + w = 4 * su := by
          let r : ZMod 5 := (us⁻¹ : (ZMod 5)ˣ).val * (m + w)
          have hr : m + w = r * su := by
            change m + w = (us⁻¹ : (ZMod 5)ˣ).val * (m + w) * (us : ZMod 5)
            rw [mul_comm _ (m + w), mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
          have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
            have hall : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
            exact hall r
          rcases hr_cases with h | h | h | h | h <;> rw [h] at hr <;> simp [hr]
        rcases hsum_cases with h | h | h | h | h
        · exact absurd (by linear_combination h) hw1
        · simp [show m = su - w by linear_combination h]
        · exact absurd (by linear_combination h) hw2
        · simp [show m = 3 * su - w by linear_combination h]
        · exact absurd (by linear_combination h) hw4
      have hcard2 : ({su - w, 3 * su - w} : Finset (ZMod 5)).card = 2 := by
        rw [Finset.card_pair]
        intro h; exact h2su_ne0 (by linear_combination -h)
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, hSd2])
    have hd_sw : d (su - w) ≠ 0 := by
      have hm : su - w ∈ Sd := by rw [hSd_w]; simp
      exact (Finset.mem_filter.1 hm).2
    have hd_3sw : d (3 * su - w) ≠ 0 := by
      have hm : 3 * su - w ∈ Sd := by rw [hSd_w]; simp
      exact (Finset.mem_filter.1 hm).2
    have hd_other : ∀ m : ZMod 5, m ≠ su - w → m ≠ 3 * su - w → d m = 0 := by
      intro m h1 h2
      by_contra hdm
      have hm : m ∈ Sd := Finset.mem_filter.2 ⟨Finset.mem_univ _, hdm⟩
      rw [hSd_w, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
    -- From heq4 at j = w: gu = 2 * su
    have hgu_2s : gu = 2 * su := by
      have h4w := heq4 w
      have hfirst : c w * φ w (d (su - w)) ≠ 0 := mul_ne_zero hcw (mt (hφ_eq_zero _ _).1 hd_sw)
      have hsec : c (w - gu) * φ (w - gu) α * φ (w - gu + 2 * su) (d (gu - w - su)) ≠ 0 := by
        intro h0; rw [h0, add_zero] at h4w; exact hfirst h4w
      have hc_ne : c (w - gu) ≠ 0 := fun h0 => hsec (by rw [h0, zero_mul, zero_mul])
      have hd_ne : d (gu - w - su) ≠ 0 := fun h0 => hsec (by rw [h0, hφ_zero, mul_zero])
      have hwg : w - gu ∈ Sc := Finset.mem_filter.2 ⟨Finset.mem_univ _, hc_ne⟩
      rw [hSc_w, Finset.mem_insert, Finset.mem_singleton] at hwg
      rcases hwg with hwg | hwg
      · have hgu0 : gu = 0 := by linear_combination -hwg
        rw [hgu0, zero_sub] at hd_ne
        exact absurd (hd_other (-w - su)
          (fun h => h2su_ne0 (by linear_combination -h))
          (fun h => h4su_ne0 (by linear_combination -h))) hd_ne
      · linear_combination -hwg
    -- Now set j = w - 2*su in heq4: contradiction!
    have h4w2 := heq4 (w - 2 * su)
    rw [hgu_2s] at h4w2
    have hc4s : c (w - 2 * su - 2 * su) = 0 := hc_other (w - 2 * su - 2 * su)
      (fun h => h4su_ne0 (by linear_combination -h))
      (fun h => h2su_ne0 (by linear_combination -h))
    rw [hc4s, zero_mul, zero_mul, add_zero] at h4w2
    have hidx : su - (w - 2 * su) = 3 * su - w := by ring
    rw [hidx] at h4w2
    exact mul_ne_zero hcw2 (mt (hφ_eq_zero _ _).1 hd_3sw) h4w2
  · -- Case (b): Sc.card = 3
    rcases hSd_ne with ⟨m, hmSd⟩
    have hSc_eq : Sc = Finset.univ \ {-m, 2 * su - m} :=
      Finset.eq_of_subset_of_card_le (hSc_sub_compl m hmSd) (by rw [hcompl_card, hSc_card])
    -- Sd = {m}
    have hSd_eq : Sd = {m} := by
      ext m'
      rw [Finset.mem_singleton]
      constructor
      · intro hm'
        have hSc_eq' : Sc = Finset.univ \ {-m', 2 * su - m'} :=
          Finset.eq_of_subset_of_card_le (hSc_sub_compl m' hm') (by rw [hcompl_card, hSc_card])
        have heq_sdiff : Finset.univ \ ({-m, 2 * su - m} : Finset (ZMod 5)) =
            Finset.univ \ {-m', 2 * su - m'} := hSc_eq.symm.trans hSc_eq'
        have hmem_pair : ∀ x : ZMod 5, x ∈ ({-m, 2 * su - m} : Finset (ZMod 5)) ↔
            x ∈ ({-m', 2 * su - m'} : Finset (ZMod 5)) := by
          intro x
          have hnot : x ∉ Finset.univ \ ({-m, 2 * su - m} : Finset (ZMod 5)) ↔
              x ∉ Finset.univ \ ({-m', 2 * su - m'} : Finset (ZMod 5)) := by rw [heq_sdiff]
          simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] using hnot
        have h1 : (-m : ZMod 5) ∈ ({-m', 2 * su - m'} : Finset (ZMod 5)) :=
          (hmem_pair (-m)).1 (Finset.mem_insert_self _ _)
        have h2 : (2 * su - m : ZMod 5) ∈ ({-m', 2 * su - m'} : Finset (ZMod 5)) :=
          (hmem_pair (2 * su - m)).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1
        · linear_combination h1
        · rcases h2 with h2 | h2
          · exact absurd (by linear_combination h2 - h1) h4su_ne0
          · linear_combination h2
      · rintro rfl; exact hmSd
    -- Set u := 3*su - m so m = 3*su - u and Sc = {u, u - 2*su, u - 4*su}
    let u : ZMod 5 := 3 * su - m
    have hm_u : m = 3 * su - u := by dsimp only [u]; ring
    have hd_u : d (3 * su - u) ≠ 0 := by
      rw [← hm_u]; exact (Finset.mem_filter.1 hmSd).2
    have hd_other : ∀ x : ZMod 5, x ≠ 3 * su - u → d x = 0 := by
      intro x hx
      by_contra hdx
      have hxSd : x ∈ Sd := Finset.mem_filter.2 ⟨Finset.mem_univ _, hdx⟩
      rw [hSd_eq, Finset.mem_singleton, hm_u] at hxSd
      exact hx hxSd
    have hu_in_Sc : ∀ x : ZMod 5, x ∈ Sc ↔ x ≠ u - 3 * su ∧ x ≠ u - su := by
      intro x
      rw [hSc_eq, Finset.mem_sdiff]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
      have h1 : -m = u - 3 * su := by dsimp only [u]; ring
      have h2 : 2 * su - m = u - su := by dsimp only [u]; ring
      rw [h1, h2]
    have hcu : c u ≠ 0 := by
      have : u ∈ Sc := (hu_in_Sc u).2
        ⟨fun h => h3su_ne0 (by linear_combination h), fun h => hsu_ne0 (by linear_combination h)⟩
      exact (Finset.mem_filter.1 this).2
    have hcu2 : c (u - 2 * su) ≠ 0 := by
      have : u - 2 * su ∈ Sc := (hu_in_Sc (u - 2 * su)).2
        ⟨fun h => hsu_ne0 (by linear_combination h), fun h => hsu_ne0 (by linear_combination -h)⟩
      exact (Finset.mem_filter.1 this).2
    have hcu4 : c (u - 4 * su) ≠ 0 := by
      have : u - 4 * su ∈ Sc := (hu_in_Sc (u - 4 * su)).2
        ⟨fun h => hsu_ne0 (by linear_combination -h), fun h => h3su_ne0 (by linear_combination -h)⟩
      exact (Finset.mem_filter.1 this).2
    -- From heq5 at j = u: gu = 2 * su
    have hgu_2s : gu = 2 * su := by
      have h5u := heq5 u
      have hfirst : c u * φ u (d (3 * su - u)) ≠ 0 := mul_ne_zero hcu (mt (hφ_eq_zero _ _).1 hd_u)
      by_contra hgu
      have hd0 : d (su + gu - u) = 0 := hd_other (su + gu - u) (fun h => hgu (by linear_combination h))
      rw [hd0, hφ_zero, mul_zero, add_zero] at h5u
      exact hfirst h5u
    -- From heq3 at j = u: hu = 4 * su
    have hhu_4s : hu = 4 * su := by
      have h3u := heq3 u
      have hrhs : c u * φ (u + su) (d (3 * su - u)) ≠ 0 := mul_ne_zero hcu (mt (hφ_eq_zero _ _).1 hd_u)
      by_contra hhu
      have hd0 : d (hu - u - su) = 0 := hd_other (hu - u - su) (fun h => hhu (by linear_combination h))
      rw [hd0, hφ_zero, mul_zero] at h3u
      exact hrhs h3u.symm
    -- Eq (603): c u = -(c (u - 2*su) * φ (u - 2*su) α)
    have hrel_c1 : c u = -(c (u - 2 * su) * φ (u - 2 * su) α) := by
      have h5u := heq5 u
      rw [hgu_2s] at h5u
      have he1 : u - 2 * su + 2 * su = u := by ring
      have he2 : su + 2 * su - u = 3 * su - u := by ring
      rw [he1, he2] at h5u
      have hmul0 : (c u + c (u - 2 * su) * φ (u - 2 * su) α) * φ u (d (3 * su - u)) = 0 := by
        linear_combination h5u
      have hsum0 := (mul_eq_zero.1 hmul0).resolve_right (mt (hφ_eq_zero _ _).1 hd_u)
      exact eq_neg_of_add_eq_zero_left hsum0
    -- Eq (607): c (u - 2*su) = -(c (u - 4*su) * φ (u - 4*su) α)
    have hrel_c2 : c (u - 2 * su) = -(c (u - 4 * su) * φ (u - 4 * su) α) := by
      have h4u2 := heq4 (u - 2 * su)
      rw [hgu_2s] at h4u2
      have he1 : su - (u - 2 * su) = 3 * su - u := by ring
      have he2 : u - 2 * su - 2 * su = u - 4 * su := by ring
      have he3 : u - 4 * su + 2 * su = u - 2 * su := by ring
      have he4 : 2 * su - (u - 2 * su) - su = 3 * su - u := by ring
      rw [he1, he2, he3, he4] at h4u2
      have hmul0 : (c (u - 2 * su) + c (u - 4 * su) * φ (u - 4 * su) α) *
          φ (u - 2 * su) (d (3 * su - u)) = 0 := by
        linear_combination h4u2
      have hsum0 := (mul_eq_zero.1 hmul0).resolve_right (mt (hφ_eq_zero _ _).1 hd_u)
      exact eq_neg_of_add_eq_zero_left hsum0
    -- Combine: c u = c (u - 4*su) * φ (u - 4*su) α * φ (u - 2*su) α
    have hcu_comb : c u = c (u - 4 * su) * φ (u - 4 * su) α * φ (u - 2 * su) α := by
      rw [hrel_c1, hrel_c2]; ring
    -- Eq (611): θ * φ (4*su) (c (u - 4*su)) = c u
    have hrel_c3 : θ * φ (4 * su) (c (u - 4 * su)) = c u := by
      have h3u := heq3 u
      rw [hhu_4s] at h3u
      have he1 : 4 * su - u - su = 3 * su - u := by ring
      rw [he1] at h3u
      have hmul0 : (θ * φ (4 * su) (c (u - 4 * su)) - c u) * φ (u + su) (d (3 * su - u)) = 0 := by
        linear_combination h3u
      exact sub_eq_zero.1 ((mul_eq_zero.1 hmul0).resolve_right (mt (hφ_eq_zero _ _).1 hd_u))
    -- Eq (617): c (u - 4*su) = θ * φ (4*su) (c u) * φ (u + 4*su) α
    have hrel_c4 : c (u - 4 * su) = θ * φ (4 * su) (c u) * φ (u + 4 * su) α := by
      have h6 := heq6
      rw [hhu_4s] at h6
      rw [Finset.sum_eq_single (u - 4 * su), Finset.sum_eq_single u] at h6
      · have he1 : 4 * su - (u - 4 * su) = 3 * su - u := by linear_combination su * h5
        rw [he1, hφ_mul, hφ_mul, ← hφ_add, ← hφ_add] at h6
        have he2 : 4 * su + (u + 2 * su) = u - 4 * su := by linear_combination 2 * su * h5
        have he3 : 4 * su + u = u + 4 * su := by ring
        rw [he2, he3] at h6
        have hmul0 : (c (u - 4 * su) - θ * φ (4 * su) (c u) * φ (u + 4 * su) α) *
            φ (u - 4 * su) (d (3 * su - u)) = 0 := by
          linear_combination h6
        exact sub_eq_zero.1 ((mul_eq_zero.1 hmul0).resolve_right (mt (hφ_eq_zero _ _).1 hd_u))
      · intro j _ hju
        rw [hd_other (3 * su - j) (fun h => hju (by linear_combination -h)), hφ_zero, mul_zero, zero_mul]
      · intro hni; exact absurd (Finset.mem_univ u) hni
      · intro j _ hj4
        rw [hd_other (4 * su - j) (fun h => hj4 (by linear_combination -h + su * h5)), hφ_zero, mul_zero]
      · intro hni; exact absurd (Finset.mem_univ _) hni
    -- Final elimination: derive normPow α = 1
    have hθ_cu : θ * φ (4 * su) (c u) = c u * φ u α * φ (u + 2 * su) α := by
      calc θ * φ (4 * su) (c u)
          = θ * φ (4 * su) (c (u - 4 * su) * φ (u - 4 * su) α * φ (u - 2 * su) α) := by rw [hcu_comb]
        _ = (θ * φ (4 * su) (c (u - 4 * su))) * φ (4 * su + (u - 4 * su)) α *
              φ (4 * su + (u - 2 * su)) α := by
            simp only [hφ_mul, ← hφ_add]; ring
        _ = c u * φ u α * φ (u + 2 * su) α := by
            rw [hrel_c3]
            have he1 : 4 * su + (u - 4 * su) = u := by ring
            have he2 : 4 * su + (u - 2 * su) = u + 2 * su := by ring
            rw [he1, he2]
    have hprod_u : c u = c u * (φ u α * φ (u + su) α * φ (u + 2 * su) α *
        φ (u + 3 * su) α * φ (u + 4 * su) α) := by
      have he1 : u - 4 * su = u + su := by linear_combination -su * h5
      have he2 : u - 2 * su = u + 3 * su := by linear_combination -su * h5
      calc c u
          = c (u - 4 * su) * φ (u - 4 * su) α * φ (u - 2 * su) α := hcu_comb
        _ = (θ * φ (4 * su) (c u)) * φ (u + 4 * su) α * φ (u - 4 * su) α * φ (u - 2 * su) α := by
            rw [hrel_c4]
        _ = (c u * φ u α * φ (u + 2 * su) α) * φ (u + 4 * su) α * φ (u + su) α * φ (u + 3 * su) α := by
            rw [hθ_cu, he1, he2]
        _ = c u * (φ u α * φ (u + su) α * φ (u + 2 * su) α *
              φ (u + 3 * su) α * φ (u + 4 * su) α) := by ring
    have hnorm1_u : φ u α * φ (u + su) α * φ (u + 2 * su) α *
        φ (u + 3 * su) α * φ (u + 4 * su) α = 1 := by
      apply mul_left_cancel₀ hcu
      rw [mul_one]
      exact hprod_u.symm
    apply hnorm_α
    apply hφ_inj u
    rw [hφ_one]
    simp only [hφ_mul, ← hφ_add, add_zero]
    exact hnorm1_u

def claim_11 : Prop :=
  ∀ (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    (k s t g h : ℕ) (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) (hg : 0 < g) (hh : 0 < h),
    Nat.Coprime 5 s → Nat.Coprime 5 t → (k = 2 ∨ k = 3) → Module.finrank K L = 5 →
    ∀ (η θ : L), η ≠ 0 → θ ≠ 0 →
      normPow (Fintype.card K) s 5 η ≠ (-1 : L) ^ (5 * k) →
      normPow (Fintype.card K) t 5 θ ≠ (-1 : L) ^ (5 * k) →
      (s : ZMod 5) ≠ (t : ZMod 5) → (s : ZMod 5) ≠ -(t : ZMod 5) →
      ¬ CodeEquiv K L
        (gtgCode (Fintype.card K) 5 k s (g : ℤ) η)
        (gtgCode (Fintype.card K) 5 k t (h : ℤ) θ)

theorem prove_claim_11 : claim_11 := by
  intro K L _ _ _ _ _ k s t g h hk hs ht hg hh hcop_s hcop_t hk23 hdim η θ hη hθ hnorm_η hnorm_θ hne1 hne2 heq
  -- Helper for k = 2 with general integer twists
  have hk2_case : ∀ (g' h' : ℤ) (η' θ' : L), η' ≠ 0 → θ' ≠ 0 →
      normPow (Fintype.card K) s 5 η' ≠ 1 →
      CodeEquiv K L
        (gtgCode (Fintype.card K) 5 2 s g' η')
        (gtgCode (Fintype.card K) 5 2 t h' θ') → False := by
    intro g' h' η' θ' hη' hθ' hnorm' heq'
    haveI : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
    have hsu : IsUnit (s : ZMod 5) := (ZMod.isUnit_iff_coprime s 5).2 hcop_s.symm
    have htu : IsUnit (t : ZMod 5) := (ZMod.isUnit_iff_coprime t 5).2 hcop_t.symm
    have hsne0 : (s : ZMod 5) ≠ 0 := hsu.ne_zero
    have htne0 : (t : ZMod 5) ≠ 0 := htu.ne_zero
    have ht_cases : (t : ZMod 5) = 2 * (s : ZMod 5) ∨ (t : ZMod 5) = -(2 * (s : ZMod 5)) := by
      have hfin : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → b = 2 * a ∨ b = -(2 * a) := by decide
      exact hfin (s : ZMod 5) (t : ZMod 5) hsne0 htne0 hne1 hne2
    have hcop2s : Nat.Coprime 5 (2 * s) := Nat.Coprime.mul_right (by norm_num) hcop_s
    rcases ht_cases with ht2s | htm2s
    · have hmod : gtgCode (Fintype.card K) 5 2 t h' θ' =
          gtgCode (Fintype.card K) 5 2 (2 * s) h' θ' :=
        gtgCode_param_mod _ 5 2 t (2 * s) h' θ' (by push_cast; exact ht2s)
      rw [hmod] at heq'
      exact thm410_core K L hdim hcop_s g' h' hη' hθ' hnorm' heq'
    · have hneg := gtgCode_equiv_neg_param K L hdim (k := 2) (t := t) (t' := 2 * s)
        (by norm_num) (by norm_num) hcop_t hcop2s (by push_cast; linear_combination htm2s) h' hθ'
      exact thm410_core K L hdim hcop_s g' (-h') hη' (inv_ne_zero hθ') hnorm'
        (codeEquiv_trans K L hdim heq' hneg)
  rcases hk23 with rfl | rfl
  · have hpow1 : (-1 : L) ^ (5 * 2) = 1 := by norm_num
    rw [hpow1] at hnorm_η
    exact hk2_case (g : ℤ) (h : ℤ) η θ hη hθ hnorm_η heq
  · have hpowm1 : (-1 : L) ^ (5 * 3) = -1 := by norm_num
    rw [hpowm1] at hnorm_η
    have hdual := gtgCode_equiv_dual_reduce K L hdim (by norm_num) (by norm_num) hcop_s hcop_t (g : ℤ) (h : ℤ) η θ heq
    have h53 : 5 - 3 = 2 := by norm_num
    rw [h53] at hdual
    have hnorm_neg : normPow (Fintype.card K) s 5 (-η) ≠ 1 := by
      rw [normPow_five_neg K L hdim]
      intro h1
      exact hnorm_η (by linear_combination -h1)
    exact hk2_case ((5 : ℤ) - (g : ℤ)) ((5 : ℤ) - (h : ℤ)) (-η) (-θ)
      (neg_ne_zero.2 hη) (neg_ne_zero.2 hθ) hnorm_neg hdual

end Audit.A3075
