import Mathlib

set_option autoImplicit false

namespace Audit.A3038

open scoped BigOperators

-- ============================================================================
-- Part 1: Theorem 1.4 (2^infinity-class groups of imaginary quadratic fields)
-- ============================================================================

noncomputable def quadPoly (d : ℕ) : Polynomial ℚ :=
  Polynomial.X ^ 2 + Polynomial.C (d : ℚ)

lemma quadPoly_monic (d : ℕ) : (quadPoly d).Monic := by
  unfold quadPoly
  exact Polynomial.monic_X_pow_add_C (d : ℚ) (by norm_num)

lemma quadPoly_natDegree (d : ℕ) : (quadPoly d).natDegree = 2 := by
  unfold quadPoly
  exact Polynomial.natDegree_X_pow_add_C

lemma quadPoly_no_root {d : ℕ} (hd : 1 ≤ d) (x : ℚ) : (quadPoly d).eval x ≠ 0 := by
  simp only [quadPoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  have hdpos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : 0 < d)
  have hx : (0 : ℚ) ≤ x ^ 2 := sq_nonneg x
  linarith

lemma quadPoly_irreducible {d : ℕ} (hd : 1 ≤ d) : Irreducible (quadPoly d) := by
  have hdeg : (quadPoly d).natDegree = 2 := quadPoly_natDegree d
  have hne0 : quadPoly d ≠ 0 := (quadPoly_monic d).ne_zero
  have hnu : ¬ IsUnit (quadPoly d) := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnu, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := fun h => hne0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hne0 (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha : a.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
    have hc : a.coeff 0 ≠ 0 := by
      intro h0
      apply ha0
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h0, map_zero]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  · by_cases hb : b.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
      have hc : b.coeff 0 ≠ 0 := by
        intro h0
        apply hb0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h0, map_zero]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    · exfalso
      have ha1 : a.natDegree = 1 := by omega
      let r : ℚ := -(a.coeff 0) / a.coeff 1
      have ha_lead : a.coeff 1 ≠ 0 := by
        have h := Polynomial.leadingCoeff_ne_zero.mpr ha0
        rwa [Polynomial.leadingCoeff, ha1] at h
      have haroot : a.eval r = 0 := by
        have ha_eq : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) :=
          Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_natDegree.trans (by rw [ha1]; simp))
        rw [ha_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
        field_simp [ha_lead]
        ring
      have hroot : (quadPoly d).eval r = 0 := by
        rw [hab, Polynomial.eval_mul, haroot, zero_mul]
      exact quadPoly_no_root hd r hroot

noncomputable def quadNumberField {d : ℕ} (hd : 1 ≤ d) :
    letI : Fact (Irreducible (quadPoly d)) := ⟨quadPoly_irreducible hd⟩
    NumberField (AdjoinRoot (quadPoly d)) := by
  letI : Fact (Irreducible (quadPoly d)) := ⟨quadPoly_irreducible hd⟩
  have hfin : FiniteDimensional ℚ (AdjoinRoot (quadPoly d)) :=
    (AdjoinRoot.powerBasis (quadPoly_monic d).ne_zero).finite
  have hcz : CharZero (AdjoinRoot (quadPoly d)) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot (quadPoly d))).injective
  exact { to_charZero := hcz, to_finiteDimensional := hfin }

noncomputable def PMat (j n : ℕ) : ℝ :=
  ((Finset.univ.filter (fun M : Matrix (Fin n) (Fin n) (ZMod 2) =>
    Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = j)).card : ℝ) / ((2 : ℝ) ^ (n * n))

def inRIm (k n d : ℕ) : Prop :=
  Squarefree d ∧ ∃ hd : 1 ≤ d,
    letI : Fact (Irreducible (quadPoly d)) := ⟨quadPoly_irreducible hd⟩
    letI : NumberField (AdjoinRoot (quadPoly d)) := quadNumberField hd
    let Cl := ClassGroup (NumberField.RingOfIntegers (AdjoinRoot (quadPoly d)))
    Nat.card {y : Cl | ∃ x : Cl, x ^ (2 ^ k) = 1 ∧ x ^ (2 ^ (k - 1)) = y} = 2 ^ n

/-- Theorem 1.4 (Distribution of 2^infty-class groups of imaginary quadratic fields). -/
def claim_1 : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (nseq : Fin m → ℕ),
    (∀ i j : Fin m, i ≤ j → nseq j ≤ nseq i) →
    let P₁ : ℕ → Prop := fun d => ∀ i : Fin m, inRIm (i.1 + 2) (nseq i) d
    let P₂ : ℕ → Prop := fun d => ∀ i : Fin (m - 1), inRIm (i.1 + 2) (nseq ⟨i.1, by omega⟩) d
    letI := Classical.decPred P₁
    letI := Classical.decPred P₂
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter P₁).card : ℝ) /
        (((Finset.Icc 1 N).filter P₂).card : ℝ))
      Filter.atTop
      (nhds (PMat (nseq ⟨m - 1, by omega⟩) (nseq ⟨m - 2, by omega⟩)))

-- ============================================================================
-- Part 2: Cube spaces XBar, xHat, Additive-Restrictive Systems (Prop 3.2)
-- ============================================================================

def XBar {d : ℕ} (X : Fin d → Type) (S : Finset (Fin d)) : Type :=
  {p : (∀ i, X i) × (∀ i, X i) // ∀ i, i ∉ S → p.1 i = p.2 i}

instance instFintypeXBar {d : ℕ} (X : Fin d → Type) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (S : Finset (Fin d)) : Fintype (XBar X S) := by
  unfold XBar
  infer_instance

instance instDecidableEqXBar {d : ℕ} (X : Fin d → Type) [∀ i, DecidableEq (X i)]
    (S : Finset (Fin d)) : DecidableEq (XBar X S) := by
  unfold XBar
  infer_instance

def toXBarEmpty {d : ℕ} {X : Fin d → Type} (x : ∀ i, X i) : XBar X ∅ :=
  ⟨(x, x), fun _ _ => rfl⟩

def xHat {d : ℕ} {X : Fin d → Type} {S : Finset (Fin d)}
    (T : Finset (Fin d)) (xb : XBar X S) : Set (XBar X T) :=
  {yb | (∀ i, i ∈ T → yb.1.1 i = xb.1.1 i ∧ yb.1.2 i = xb.1.2 i) ∧
        (∀ i, i ∉ T → yb.1.1 i = xb.1.1 i ∨ yb.1.1 i = xb.1.2 i)}

def faceOf {d : ℕ} {X : Fin d → Type} {S : Finset (Fin d)}
    (xb : XBar X S) (T : Finset (Fin d)) (b : Fin d → Bool) : XBar X T :=
  ⟨(fun i => if i ∈ T then xb.1.1 i else if b i then xb.1.2 i else xb.1.1 i,
    fun i => if i ∈ T then xb.1.2 i else if b i then xb.1.2 i else xb.1.1 i),
   fun i hi => by simp [hi]⟩

lemma faceOf_mem_xHat {d : ℕ} {X : Fin d → Type} {S : Finset (Fin d)}
    (xb : XBar X S) (T : Finset (Fin d)) (b : Fin d → Bool) :
    faceOf xb T b ∈ xHat T xb := by
  constructor
  · intro i hi; simp [faceOf, hi]
  · intro i hi
    simp only [faceOf, if_neg hi]
    cases b i <;> simp

lemma mem_xHat_iff_exists_faceOf {d : ℕ} {X : Fin d → Type} [∀ i, DecidableEq (X i)]
    {S : Finset (Fin d)} (xb : XBar X S) (T : Finset (Fin d)) (yb : XBar X T) :
    yb ∈ xHat T xb ↔ ∃ b : Fin d → Bool, yb = faceOf xb T b := by
  constructor
  · intro hy
    refine ⟨fun i => decide (yb.1.1 i ≠ xb.1.1 i), ?_⟩
    apply Subtype.ext
    apply Prod.ext <;> funext i
    · by_cases hi : i ∈ T
      · simp [faceOf, hi, (hy.1 i hi).1]
      · simp only [faceOf, if_neg hi]
        rcases hy.2 i hi with h1 | h2
        · simp [h1]
        · by_cases hne : yb.1.1 i = xb.1.1 i
          · simp [hne]
          · simp [hne, h2]
    · by_cases hi : i ∈ T
      · simp [faceOf, hi, (hy.1 i hi).2]
      · simp only [faceOf, if_neg hi, ← yb.2 i hi]
        rcases hy.2 i hi with h1 | h2
        · simp [h1]
        · by_cases hne : yb.1.1 i = xb.1.1 i
          · simp [hne]
          · simp [hne, h2]
  · rintro ⟨b, rfl⟩
    exact faceOf_mem_xHat xb T b

lemma xHat_trans {d : ℕ} {X : Fin d → Type} {S T U : Finset (Fin d)}
    (hUT : U ⊆ T) {xb : XBar X S} {yb : XBar X T} {zb : XBar X U}
    (hy : yb ∈ xHat T xb) (hz : zb ∈ xHat U yb) : zb ∈ xHat U xb := by
  constructor
  · intro i hi
    have hiT : i ∈ T := hUT hi
    exact ⟨(hz.1 i hi).1.trans (hy.1 i hiT).1, (hz.1 i hi).2.trans (hy.1 i hiT).2⟩
  · intro i hi
    rcases hz.2 i hi with h1 | h2
    · by_cases hiT : i ∈ T
      · left; exact h1.trans (hy.1 i hiT).1
      · rcases hy.2 i hiT with hy1 | hy2
        · left; exact h1.trans hy1
        · right; exact h1.trans hy2
    · by_cases hiT : i ∈ T
      · right; exact h2.trans (hy.1 i hiT).2
      · rw [← yb.2 i hiT] at h2
        rcases hy.2 i hiT with hy1 | hy2
        · left; exact h2.trans hy1
        · right; exact h2.trans hy2

structure AddResSystem {d : ℕ} (X : Fin d → Type) where
  A : Finset (Fin d) → Type
  instGrp : ∀ S, AddCommGroup (A S)
  instFin : ∀ S, Fintype (A S)
  Y : ∀ S : Finset (Fin d), Set (XBar X S)
  Ycirc : ∀ S : Finset (Fin d), Set (XBar X S)
  F : ∀ S : Finset (Fin d), Y S → A S
  hsub : ∀ S, Ycirc S ⊆ Y S
  hker : ∀ S (x : Y S), x.1 ∈ Ycirc S ↔ F S x = 0
  hY : ∀ S, S.Nonempty → Y S = {xb | ∀ T ⊂ S, xHat T xb ⊆ Ycirc T}
  hadd : ∀ (S : Finset (Fin d)) (s : Fin d), s ∈ S →
    ∀ (x₁ x₂ x₃ : Y S) (p₁ p₂ p₃ : X s),
      (∀ i, i ≠ s →
        x₁.1.1.1 i = x₂.1.1.1 i ∧ x₁.1.1.2 i = x₂.1.1.2 i ∧
        x₂.1.1.1 i = x₃.1.1.1 i ∧ x₂.1.1.2 i = x₃.1.1.2 i) →
      x₁.1.1.1 s = p₁ → x₁.1.1.2 s = p₂ →
      x₂.1.1.1 s = p₂ → x₂.1.1.2 s = p₃ →
      x₃.1.1.1 s = p₁ → x₃.1.1.2 s = p₃ →
      @HAdd.hAdd (A S) (A S) (A S) (@instHAdd (A S) (instGrp S).toAdd) (F S x₁) (F S x₂) = F S x₃

/-- Proposition 3.2 (Density lower bound for additive-restrictive systems). -/
def claim_2 : Prop :=
  ∀ (d : ℕ) (X : Fin d → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    [∀ i, DecidableEq (X i)] (ars : AddResSystem X),
    letI := ars.instFin
    let maxA : ℕ := Finset.univ.sup (fun S : Finset (Fin d) => Fintype.card (ars.A S))
    let δ : ℝ := (Nat.card (ars.Ycirc ∅) : ℝ) / (Fintype.card (XBar X ∅) : ℝ)
    ∀ S : Finset (Fin d),
      δ ^ (2 ^ S.card) * (maxA : ℝ) ^ (-(3 ^ S.card : ℤ)) ≤
        (Nat.card (ars.Ycirc S) : ℝ) / (Fintype.card (XBar X S) : ℝ)

lemma card_xbar_pos {d : ℕ} (X : Fin d → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    [∀ i, DecidableEq (X i)] (S : Finset (Fin d)) : 0 < Fintype.card (XBar X S) := by
  haveI : Nonempty (XBar X S) := ⟨⟨(fun i => Classical.arbitrary (X i),
    fun i => Classical.arbitrary (X i)), fun _ _ => rfl⟩⟩
  exact Fintype.card_pos

lemma nat_card_set_eq_finset_card {α : Type*} [Fintype α] (s : Set α) [DecidablePred (· ∈ s)] :
    Nat.card s = (Finset.univ.filter (fun x : α => x ∈ s)).card := by
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
  · intro a _ b _ hab; exact Subtype.ext hab
  · intro y hy; exact ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩

def glueAt {d : ℕ} {X : Fin d → Type} [∀ i, DecidableEq (X i)]
    {S : Finset (Fin d)} {s : Fin d} (hs : s ∈ S)
    (b : XBar X (S.erase s)) (p q : X s) : XBar X S :=
  ⟨(Function.update b.1.1 s p, Function.update b.1.2 s q), fun i hi => by
    have hne : i ≠ s := fun h => hi (h ▸ hs)
    have hi' : i ∉ S.erase s := fun h => hi (Finset.mem_of_mem_erase h)
    simp [Function.update_of_ne hne, b.2 i hi']⟩

def updateAt {d : ℕ} {X : Fin d → Type} [∀ i, DecidableEq (X i)]
    {S : Finset (Fin d)} (s : Fin d) (b : XBar X (S.erase s)) (p : X s) : XBar X (S.erase s) :=
  ⟨(Function.update b.1.1 s p, Function.update b.1.2 s p), fun i hi => by
    by_cases hne : i = s
    · subst hne; simp
    · simp [Function.update_of_ne hne, b.2 i hi]⟩

lemma glueAt_face_mem_of_notMem {d : ℕ} {X : Fin d → Type} [∀ i, DecidableEq (X i)]
    {S T : Finset (Fin d)} {s : Fin d} (hs : s ∈ S) (hTS : T ⊆ S) (hsT : s ∉ T)
    (b : XBar X (S.erase s)) (p q : X s) (yb : XBar X T)
    (hy : yb ∈ xHat T (glueAt hs b p q)) :
    yb ∈ xHat T (updateAt s b p) ∨ yb ∈ xHat T (updateAt s b q) := by
  have hys := hy.2 s hsT
  simp only [glueAt, Function.update_self] at hys
  rcases hys with hp | hq
  · left
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hne : i ≠ s := fun h => hsT (h ▸ hi)
      have h1 := hy.1 i hi
      simpa [glueAt, updateAt, Function.update_of_ne hne] using h1
    · by_cases his : i = s
      · subst his; left; simp [updateAt, hp]
      · have h1 := hy.2 i hi
        simpa [glueAt, updateAt, Function.update_of_ne his] using h1
  · right
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hne : i ≠ s := fun h => hsT (h ▸ hi)
      have h1 := hy.1 i hi
      simpa [glueAt, updateAt, Function.update_of_ne hne] using h1
    · by_cases his : i = s
      · subst his; left; simp [updateAt, hq]
      · have h1 := hy.2 i hi
        simpa [glueAt, updateAt, Function.update_of_ne his] using h1

-- Cauchy-Schwarz helper sq_sum_le_card_mul_sum_sq is provided by Mathlib.

lemma ars_step_density {d : ℕ} (X : Fin d → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    [∀ i, DecidableEq (X i)] (ars : AddResSystem X)
    (S : Finset (Fin d)) (s : Fin d) (hs : s ∈ S) :
    letI := ars.instFin
    let maxA : ℕ := Finset.univ.sup (fun T : Finset (Fin d) => Fintype.card (ars.A T))
    let S' := S.erase s
    (((Nat.card (ars.Ycirc S') : ℝ) / (Fintype.card (XBar X S') : ℝ)) ^ 2) ≤
      ((maxA : ℝ) ^ (3 ^ S'.card)) *
        ((Nat.card (ars.Ycirc S) : ℝ) / (Fintype.card (XBar X S) : ℝ)) := by
  letI := ars.instGrp
  letI := ars.instFin
  letI := Classical.decPred (fun x => x ∈ ars.Ycirc S)
  letI := Classical.decPred (fun x => x ∈ ars.Ycirc (S.erase s))
  dsimp only
  set S' := S.erase s
  set maxA : ℕ := Finset.univ.sup (fun T : Finset (Fin d) => Fintype.card (ars.A T))
  let x₀ : X s := Classical.arbitrary (X s)
  let Fiber := {b : XBar X S' // b.1.1 s = x₀}
  have hcardS' : Fintype.card (XBar X S') = Fintype.card Fiber * Fintype.card (X s) := by
    rw [← Fintype.card_prod]
    refine Fintype.card_congr
      { toFun := fun y => (⟨updateAt s y x₀, by simp [updateAt]⟩, y.1.1 s)
        invFun := fun bp => updateAt s bp.1.1 bp.2
        left_inv := fun y => by
          apply Subtype.ext; apply Prod.ext <;> funext i
          · by_cases hi : i = s
            · subst hi; simp [updateAt]
            · simp [updateAt, Function.update_of_ne hi]
          · by_cases hi : i = s
            · subst hi; simp [updateAt, y.2 i (Finset.notMem_erase i S)]
            · simp [updateAt, Function.update_of_ne hi]
        right_inv := fun ⟨⟨b, hb⟩, p⟩ => by
          apply Prod.ext
          · apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> funext i
            · by_cases hi : i = s
              · subst hi; simp [updateAt, hb]
              · simp [updateAt, Function.update_of_ne hi]
            · by_cases hi : i = s
              · subst hi; simp [updateAt, ← b.2 i (Finset.notMem_erase i S), hb]
              · simp [updateAt, Function.update_of_ne hi]
          · simp [updateAt] }
  have hcardS : Fintype.card (XBar X S) =
      Fintype.card Fiber * Fintype.card (X s) * Fintype.card (X s) := by
    rw [mul_assoc, ← Fintype.card_prod, ← Fintype.card_prod]
    refine Fintype.card_congr
      { toFun := fun y =>
          (⟨⟨(Function.update y.1.1 s x₀, Function.update y.1.2 s x₀), fun i hi => by
              by_cases his : i = s
              · subst his; simp
              · have hiS : i ∉ S := fun h => hi (Finset.mem_erase.mpr ⟨his, h⟩)
                simp [Function.update_of_ne his, y.2 i hiS]⟩, by simp⟩,
           (y.1.1 s, y.1.2 s))
        invFun := fun bp => glueAt hs bp.1.1 bp.2.1 bp.2.2
        left_inv := fun y => by
          apply Subtype.ext; apply Prod.ext <;> funext i
          · by_cases hi : i = s
            · subst hi; simp [glueAt]
            · simp [glueAt, Function.update_of_ne hi]
          · by_cases hi : i = s
            · subst hi; simp [glueAt]
            · simp [glueAt, Function.update_of_ne hi]
        right_inv := fun ⟨⟨b, hb⟩, ⟨p, q⟩⟩ => by
          apply Prod.ext
          · apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> funext i
            · by_cases hi : i = s
              · subst hi; simp [glueAt, hb]
              · simp [glueAt, Function.update_of_ne hi]
            · by_cases hi : i = s
              · subst hi; simp [glueAt, ← b.2 i (Finset.notMem_erase i S), hb]
              · simp [glueAt, Function.update_of_ne hi]
          · simp [glueAt] }
  let V : Fiber → Finset (X s) := fun b =>
    Finset.univ.filter (fun p : X s => updateAt s b.1 p ∈ ars.Ycirc S')
  let W : Fiber → Finset (X s × X s) := fun b =>
    Finset.univ.filter (fun pq : X s × X s => glueAt hs b.1 pq.1 pq.2 ∈ ars.Ycirc S)
  have hY'card : Nat.card (ars.Ycirc S') = ∑ b : Fiber, (V b).card := by
    rw [nat_card_set_eq_finset_card, ← Finset.card_sigma]
    refine Finset.card_bij
      (fun y _ => ⟨⟨updateAt s y x₀, by simp [updateAt]⟩, y.1.1 s⟩) ?_ ?_ ?_
    · intro y hy
      have hy' : y ∈ ars.Ycirc S' := (Finset.mem_filter.mp hy).2
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hEq : updateAt s (updateAt s y x₀) (y.1.1 s) = y := by
        apply Subtype.ext; apply Prod.ext <;> funext i
        · by_cases hi : i = s
          · subst hi; simp [updateAt]
          · simp [updateAt, Function.update_of_ne hi]
        · by_cases hi : i = s
          · subst hi; simp [updateAt, y.2 i (Finset.notMem_erase i S)]
          · simp [updateAt, Function.update_of_ne hi]
      rwa [hEq]
    · intro y₁ _ y₂ _ hEq
      have hfst := congrArg (fun z : Sigma (fun _ : Fiber => X s) => z.1.1) hEq
      have hsnd := congrArg Sigma.snd hEq
      apply Subtype.ext; apply Prod.ext <;> funext i
      · by_cases hi : i = s
        · subst hi; exact hsnd
        · have := congrFun (congrArg (fun z : XBar X S' => z.1.1) hfst) i
          simpa [updateAt, Function.update_of_ne hi] using this
      · by_cases hi : i = s
        · subst hi
          rw [← y₁.2 i (Finset.notMem_erase i S), ← y₂.2 i (Finset.notMem_erase i S)]
          exact hsnd
        · have := congrFun (congrArg (fun z : XBar X S' => z.1.2) hfst) i
          simpa [updateAt, Function.update_of_ne hi] using this
    · rintro ⟨⟨b, hb⟩, p⟩ hbp
      rw [Finset.mem_sigma] at hbp
      have hp : updateAt s b p ∈ ars.Ycirc S' := (Finset.mem_filter.mp hbp.2).2
      refine ⟨updateAt s b p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, ?_⟩
      refine Sigma.ext ?_ (by simp [updateAt])
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> funext i
      · by_cases hi : i = s
        · subst hi; simp [updateAt, hb]
        · simp [updateAt, Function.update_of_ne hi]
      · by_cases hi : i = s
        · subst hi; simp [updateAt, ← b.2 i (Finset.notMem_erase i S), hb]
        · simp [updateAt, Function.update_of_ne hi]
  have hYcard : Nat.card (ars.Ycirc S) = ∑ b : Fiber, (W b).card := by
    rw [nat_card_set_eq_finset_card, ← Finset.card_sigma]
    refine Finset.card_bij
      (fun y _ => ⟨⟨⟨(Function.update y.1.1 s x₀, Function.update y.1.2 s x₀), fun i hi => by
        by_cases his : i = s
        · subst his; simp
        · have hiS : i ∉ S := fun h => hi (Finset.mem_erase.mpr ⟨his, h⟩)
          simp [Function.update_of_ne his, y.2 i hiS]⟩, by simp⟩, (y.1.1 s, y.1.2 s)⟩) ?_ ?_ ?_
    · intro y hy
      have hy' : y ∈ ars.Ycirc S := (Finset.mem_filter.mp hy).2
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      let b0 : XBar X S' := ⟨(Function.update y.1.1 s x₀, Function.update y.1.2 s x₀), fun i hi => by
        by_cases his : i = s
        · subst his; simp
        · have hiS : i ∉ S := fun h => hi (Finset.mem_erase.mpr ⟨his, h⟩)
          simp [Function.update_of_ne his, y.2 i hiS]⟩
      have hEq : glueAt hs b0 (y.1.1 s) (y.1.2 s) = y := by
        apply Subtype.ext; apply Prod.ext <;> funext i
        · by_cases hi : i = s
          · subst hi; simp [glueAt, b0]
          · simp [glueAt, b0, Function.update_of_ne hi]
        · by_cases hi : i = s
          · subst hi; simp [glueAt, b0]
          · simp [glueAt, b0, Function.update_of_ne hi]
      exact hEq.symm ▸ hy'
    · intro y₁ _ y₂ _ hEq
      have hfst := congrArg (fun z : Sigma (fun _ : Fiber => X s × X s) => z.1.1) hEq
      have hsnd := congrArg Sigma.snd hEq
      apply Subtype.ext; apply Prod.ext <;> funext i
      · by_cases hi : i = s
        · subst hi; exact congrArg Prod.fst hsnd
        · have := congrFun (congrArg (fun z : XBar X S' => z.1.1) hfst) i
          simpa [Function.update_of_ne hi] using this
      · by_cases hi : i = s
        · subst hi; exact congrArg Prod.snd hsnd
        · have := congrFun (congrArg (fun z : XBar X S' => z.1.2) hfst) i
          simpa [Function.update_of_ne hi] using this
    · rintro ⟨⟨b, hb⟩, ⟨p, q⟩⟩ hbp
      rw [Finset.mem_sigma] at hbp
      have hpq : glueAt hs b p q ∈ ars.Ycirc S := (Finset.mem_filter.mp hbp.2).2
      refine ⟨glueAt hs b p q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩, ?_⟩
      refine Sigma.ext ?_ (by simp [glueAt])
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> funext i
      · by_cases hi : i = s
        · subst hi; simp [glueAt, hb]
        · simp [glueAt, Function.update_of_ne hi]
      · by_cases hi : i = s
        · subst hi; simp [glueAt, ← b.2 i (Finset.notMem_erase i S), hb]
        · simp [glueAt, Function.update_of_ne hi]
  -- For each fiber b, prove (V b).card ^ 2 ≤ maxA ^ (3 ^ S'.card) * (W b).card
  have hfiber : ∀ b : Fiber, (V b).card ^ 2 ≤ maxA ^ (3 ^ S'.card) * (W b).card := by
    intro b
    let subFam : Finset (Finset (Fin d)) := S'.powerset.image (fun U => insert s U)
    have hsubFam_mem : ∀ T : Finset (Fin d), T ∈ subFam ↔ s ∈ T ∧ T ⊆ S := by
      intro T
      simp only [subFam, Finset.mem_image, Finset.mem_powerset]
      constructor
      · rintro ⟨U, hU, rfl⟩
        exact ⟨Finset.mem_insert_self s U, Finset.insert_subset hs (hU.trans (Finset.erase_subset s S))⟩
      · rintro ⟨hsT, hTS⟩
        refine ⟨T.erase s, ?_, Finset.insert_erase hsT⟩
        exact Finset.erase_subset_erase s hTS
    -- For any downward-closed (w.r.t. s ∈ T) family ℱ ⊆ subFam, define equivalence relation on V b
    let rel (ℱ : Finset (Finset (Fin d))) (p q : X s) : Prop :=
      ∀ T ∈ ℱ, xHat T (glueAt hs b.1 p q) ⊆ ars.Ycirc T
    have hstep_fam : ∀ (ℱ : Finset (Finset (Fin d))),
        ℱ ⊆ subFam →
        (∀ T ∈ ℱ, ∀ U : Finset (Fin d), s ∈ U → U ⊂ T → U ∈ ℱ) →
        ∃ (K : ℕ) (f : {p // p ∈ V b} → Fin K),
          K ≤ ∏ T ∈ ℱ, maxA ^ (2 ^ (S \ T).card) ∧
          ∀ p q : {p // p ∈ V b}, rel ℱ p.1 q.1 ↔ f p = f q := by
      intro ℱ
      induction ℱ using Finset.strongInduction with
      | H ℱ ih =>
        intro hℱsub hdown
        by_cases hne : ℱ = ∅
        · subst hne
          refine ⟨1, fun _ => 0, by simp, fun p q => ?_⟩
          simp [rel]
        · have hℱne : ℱ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
          obtain ⟨T, hTℱ, hTmax⟩ := Finset.exists_max_image ℱ Finset.card hℱne
          let ℱ' := ℱ.erase T
          have hℱ'ss : ℱ' ⊂ ℱ := Finset.erase_ssubset hTℱ
          have hℱ'sub : ℱ' ⊆ subFam := (Finset.erase_subset T ℱ).trans hℱsub
          have hdown' : ∀ T' ∈ ℱ', ∀ U : Finset (Fin d), s ∈ U → U ⊂ T' → U ∈ ℱ' := by
            intro T' hT' U hsU hUT'
            have hT'ℱ : T' ∈ ℱ := Finset.mem_of_mem_erase hT'
            have hUℱ : U ∈ ℱ := hdown T' hT'ℱ U hsU hUT'
            refine Finset.mem_erase.mpr ⟨?_, hUℱ⟩
            intro hUT
            subst hUT
            have hlt : U.card < T'.card := Finset.card_lt_card hUT'
            have hle : T'.card ≤ U.card := hTmax T' hT'ℱ
            omega
          obtain ⟨K', f', hK'le, hf'⟩ := ih ℱ' hℱ'ss hℱ'sub hdown'
          have hTprop : s ∈ T ∧ T ⊆ S := (hsubFam_mem T).mp (hℱsub hTℱ)
          have hTne : T.Nonempty := ⟨s, hTprop.1⟩
          -- For any p, q ∈ V b with f' p = f' q, every yb ∈ xHat T (glueAt hs b.1 p q) lies in Y T
          have hmemYT : ∀ (p q : {p // p ∈ V b}), f' p = f' q →
              ∀ yb ∈ xHat T (glueAt hs b.1 p.1 q.1), yb ∈ ars.Y T := by
            intro p q hfpq yb hyb
            rw [ars.hY T hTne]
            intro U hUT zb hzb
            have hzb_glue : zb ∈ xHat U (glueAt hs b.1 p.1 q.1) :=
              xHat_trans hUT.le hyb hzb
            by_cases hsU : s ∈ U
            · have hUℱ' : U ∈ ℱ' := Finset.mem_erase.mpr ⟨hUT.ne, hdown T hTℱ U hsU hUT⟩
              exact ((hf' p q).mpr hfpq) U hUℱ' hzb_glue
            · have hUS : U ⊆ S := hUT.le.trans hTprop.2
              rcases glueAt_face_mem_of_notMem hs hUS hsU b.1 p.1 q.1 zb hzb_glue with hpz | hqz
              · by_cases hUS' : U = S'
                · subst hUS'
                  have hEq : zb = updateAt s b.1 p.1 := by
                    apply Subtype.ext; apply Prod.ext <;> funext i
                    · by_cases hi : i ∈ S'
                      · exact (hpz.1 i hi).1
                      · rcases hpz.2 i hi with h1 | h2
                        · exact h1
                        · rw [h2, (updateAt s b.1 p.1).2 i hi]
                    · by_cases hi : i ∈ S'
                      · exact (hpz.1 i hi).2
                      · rw [← zb.2 i hi]
                        rcases hpz.2 i hi with h1 | h2
                        · rw [h1, (updateAt s b.1 p.1).2 i hi]
                        · exact h2
                  rw [hEq]
                  exact (Finset.mem_filter.mp p.2).2
                · have hUS'ss : U ⊂ S' :=
                    Finset.ssubset_iff_subset_ne.mpr
                      ⟨fun i hi => Finset.mem_erase.mpr ⟨fun h => hsU (h ▸ hi), hUS hi⟩, hUS'⟩
                  have hpY : updateAt s b.1 p.1 ∈ ars.Y S' :=
                    ars.hsub S' (Finset.mem_filter.mp p.2).2
                  have hS'ne : S'.Nonempty := by
                    by_contra hEmp
                    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
                    have := hUS'ss.1
                    rw [hEmp, Finset.subset_empty] at this
                    exact hUS' (this.trans hEmp.symm)
                  rw [ars.hY S' hS'ne] at hpY
                  exact hpY U hUS'ss hpz
              · by_cases hUS' : U = S'
                · subst hUS'
                  have hEq : zb = updateAt s b.1 q.1 := by
                    apply Subtype.ext; apply Prod.ext <;> funext i
                    · by_cases hi : i ∈ S'
                      · exact (hqz.1 i hi).1
                      · rcases hqz.2 i hi with h1 | h2
                        · exact h1
                        · rw [h2, (updateAt s b.1 q.1).2 i hi]
                    · by_cases hi : i ∈ S'
                      · exact (hqz.1 i hi).2
                      · rw [← zb.2 i hi]
                        rcases hqz.2 i hi with h1 | h2
                        · rw [h1, (updateAt s b.1 q.1).2 i hi]
                        · exact h2
                  rw [hEq]
                  exact (Finset.mem_filter.mp q.2).2
                · have hUS'ss : U ⊂ S' :=
                    Finset.ssubset_iff_subset_ne.mpr
                      ⟨fun i hi => Finset.mem_erase.mpr ⟨fun h => hsU (h ▸ hi), hUS hi⟩, hUS'⟩
                  have hqY : updateAt s b.1 q.1 ∈ ars.Y S' :=
                    ars.hsub S' (Finset.mem_filter.mp q.2).2
                  have hS'ne : S'.Nonempty := by
                    by_contra hEmp
                    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
                    have := hUS'ss.1
                    rw [hEmp, Finset.subset_empty] at this
                    exact hUS' (this.trans hEmp.symm)
                  rw [ars.hY S' hS'ne] at hqY
                  exact hqY U hUS'ss hqz
          -- Pick a basepoint in each nonempty fiber of f'
          let basePt : Fin K' → Option {p // p ∈ V b} := fun c =>
            if h : ∃ p : {p // p ∈ V b}, f' p = c then some (Classical.choose h) else none
          let IdxT := ({i : Fin d // i ∈ S \ T} → Bool)
          let extB (c : IdxT) : Fin d → Bool := fun i =>
            if hi : i ∈ S \ T then c ⟨i, hi⟩ else false
          -- Map each p ∈ V b to (f' p, fun c : IdxT => F T (faceOf (glueAt p₀ p) T (extB c)))
          let eAT : (IdxT → ars.A T) ≃ Fin (Fintype.card (IdxT → ars.A T)) :=
            Fintype.equivFin (IdxT → ars.A T)
          let gVal (p : {p // p ∈ V b}) : IdxT → ars.A T := fun c =>
            have hex : ∃ q : {p // p ∈ V b}, f' q = f' p := ⟨p, rfl⟩
            let p₀ := Classical.choose hex
            have hp₀ : f' p₀ = f' p := Classical.choose_spec hex
            ars.F T ⟨faceOf (glueAt hs b.1 p₀.1 p.1) T (extB c),
              hmemYT p₀ p hp₀ _ (faceOf_mem_xHat _ T _)⟩
          let ePair : Fin K' × Fin (Fintype.card (IdxT → ars.A T)) ≃
              Fin (K' * Fintype.card (IdxT → ars.A T)) := finProdFinEquiv
          refine ⟨K' * Fintype.card (IdxT → ars.A T),
            fun p => ePair (f' p, eAT (gVal p)), ?_, ?_⟩
          · have hATle : Fintype.card (IdxT → ars.A T) ≤ maxA ^ (2 ^ (S \ T).card) := by
              rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
              exact Nat.pow_le_pow_left
                (Finset.le_sup (f := fun U : Finset (Fin d) => Fintype.card (ars.A U))
                  (Finset.mem_univ T)) _
            have hprod : ∏ U ∈ ℱ, maxA ^ (2 ^ (S \ U).card) =
                (∏ U ∈ ℱ', maxA ^ (2 ^ (S \ U).card)) * maxA ^ (2 ^ (S \ T).card) := by
              rw [mul_comm, ← Finset.mul_prod_erase ℱ _ hTℱ]
            rw [hprod]
            exact Nat.mul_le_mul hK'le hATle
          · intro p q
            constructor
            · intro hrel
              have hrel' : rel ℱ' p.1 q.1 := fun U hU => hrel U (Finset.mem_of_mem_erase hU)
              have hfpq : f' p = f' q := (hf' p q).mp hrel'
              apply congrArg ePair
              refine Prod.ext hfpq ?_
              apply congrArg eAT
              funext c
              dsimp only [gVal]
              have hexp : ∃ r : {r // r ∈ V b}, f' r = f' p := ⟨p, rfl⟩
              have hexq : ∃ r : {r // r ∈ V b}, f' r = f' q := ⟨q, rfl⟩
              let p₀ := Classical.choose hexp
              let q₀ := Classical.choose hexq
              have hp₀ : f' p₀ = f' p := Classical.choose_spec hexp
              have hp₀q₀ : p₀ = q₀ := by
                have hEq : (fun r : {r // r ∈ V b} => f' r = f' p) =
                    (fun r : {r // r ∈ V b} => f' r = f' q) := by rw [hfpq]
                dsimp only [p₀, q₀]
                congr 1
              have hadd_eq :
                  ars.F T ⟨faceOf (glueAt hs b.1 p₀.1 p.1) T (extB c),
                    hmemYT p₀ p hp₀ _ (faceOf_mem_xHat _ T _)⟩ +
                  ars.F T ⟨faceOf (glueAt hs b.1 p.1 q.1) T (extB c),
                    hmemYT p q hfpq _ (faceOf_mem_xHat _ T _)⟩ =
                  ars.F T ⟨faceOf (glueAt hs b.1 p₀.1 q.1) T (extB c),
                    hmemYT p₀ q (hp₀.trans hfpq) _ (faceOf_mem_xHat _ T _)⟩ := by
                apply ars.hadd T s hTprop.1 _ _ _ p₀.1 p.1 q.1
                · intro i hi
                  simp [faceOf, glueAt, Function.update_of_ne hi]
                · simp [faceOf, glueAt, hTprop.1]
                · simp [faceOf, glueAt, hTprop.1]
                · simp [faceOf, glueAt, hTprop.1]
                · simp [faceOf, glueAt, hTprop.1]
                · simp [faceOf, glueAt, hTprop.1]
                · simp [faceOf, glueAt, hTprop.1]
              have hpq0 : ars.F T ⟨faceOf (glueAt hs b.1 p.1 q.1) T (extB c),
                  hmemYT p q hfpq _ (faceOf_mem_xHat _ T _)⟩ = 0 :=
                (ars.hker T _).mp (hrel T hTℱ (faceOf_mem_xHat _ T _))
              rw [hpq0, add_zero] at hadd_eq
              rw [hadd_eq]
              apply congrArg (ars.F T)
              apply Subtype.ext
              exact congrArg (fun r : {p // p ∈ V b} => faceOf (glueAt hs b.1 r.1 q.1) T (extB c)) hp₀q₀
            · intro heq
              have hpair := ePair.injective heq
              have hfpq : f' p = f' q := congrArg Prod.fst hpair
              have hgEq : gVal p = gVal q := eAT.injective (congrArg Prod.snd hpair)
              intro U hU
              by_cases hUT : U = T
              · subst hUT
                intro yb hyb
                obtain ⟨b0, rfl⟩ := (mem_xHat_iff_exists_faceOf _ U yb).mp hyb
                let c : IdxT := fun i => b0 i.1
                have hface_eq : faceOf (glueAt hs b.1 p.1 q.1) U b0 =
                    faceOf (glueAt hs b.1 p.1 q.1) U (extB c) := by
                  apply Subtype.ext; apply Prod.ext <;> funext i
                  · by_cases hiU : i ∈ U
                    · simp [faceOf, hiU]
                    · by_cases hiS : i ∈ S
                      · have hiST : i ∈ S \ U := Finset.mem_sdiff.mpr ⟨hiS, hiU⟩
                        simp [faceOf, hiU, hiS, extB, c]
                      · have hne : i ≠ s := fun h => hiS (h ▸ hs)
                        have hiS' : i ∉ S' := fun h => hiS (Finset.mem_of_mem_erase h)
                        cases b0 i <;> simp [faceOf, hiU, glueAt, Function.update_of_ne hne, b.1.2 i hiS']
                  · by_cases hiU : i ∈ U
                    · simp [faceOf, hiU]
                    · by_cases hiS : i ∈ S
                      · have hiST : i ∈ S \ U := Finset.mem_sdiff.mpr ⟨hiS, hiU⟩
                        simp [faceOf, hiU, hiS, extB, c]
                      · have hne : i ≠ s := fun h => hiS (h ▸ hs)
                        have hiS' : i ∉ S' := fun h => hiS (Finset.mem_of_mem_erase h)
                        cases b0 i <;> simp [faceOf, hiU, glueAt, Function.update_of_ne hne, b.1.2 i hiS']
                rw [hface_eq]
                have hmem := hmemYT p q hfpq _ (faceOf_mem_xHat _ U (extB c))
                rw [ars.hker U ⟨_, hmem⟩]
                have hexp : ∃ r : {r // r ∈ V b}, f' r = f' p := ⟨p, rfl⟩
                let p₀ := Classical.choose hexp
                have hp₀ : f' p₀ = f' p := Classical.choose_spec hexp
                have hadd_eq :
                    ars.F U ⟨faceOf (glueAt hs b.1 p₀.1 p.1) U (extB c),
                      hmemYT p₀ p hp₀ _ (faceOf_mem_xHat _ U _)⟩ +
                    ars.F U ⟨faceOf (glueAt hs b.1 p.1 q.1) U (extB c), hmem⟩ =
                    ars.F U ⟨faceOf (glueAt hs b.1 p₀.1 q.1) U (extB c),
                      hmemYT p₀ q (hp₀.trans hfpq) _ (faceOf_mem_xHat _ U _)⟩ := by
                  apply ars.hadd U s hTprop.1 _ _ _ p₀.1 p.1 q.1
                  · intro i hi
                    simp [faceOf, glueAt, Function.update_of_ne hi]
                  · simp [faceOf, glueAt, hTprop.1]
                  · simp [faceOf, glueAt, hTprop.1]
                  · simp [faceOf, glueAt, hTprop.1]
                  · simp [faceOf, glueAt, hTprop.1]
                  · simp [faceOf, glueAt, hTprop.1]
                  · simp [faceOf, glueAt, hTprop.1]
                have hgc := congrFun hgEq c
                have hgsame :
                    ars.F U ⟨faceOf (glueAt hs b.1 p₀.1 p.1) U (extB c),
                      hmemYT p₀ p hp₀ _ (faceOf_mem_xHat _ U _)⟩ =
                    ars.F U ⟨faceOf (glueAt hs b.1 p₀.1 q.1) U (extB c),
                      hmemYT p₀ q (hp₀.trans hfpq) _ (faceOf_mem_xHat _ U _)⟩ := by
                  dsimp only [gVal] at hgc
                  have hexq : ∃ r : {r // r ∈ V b}, f' r = f' q := ⟨q, rfl⟩
                  have hp₀q₀ : p₀ = Classical.choose hexq := by
                    dsimp only [p₀]; congr 1; ext r; rw [hfpq]
                  refine hgc.trans ?_
                  apply congrArg (ars.F U)
                  apply Subtype.ext
                  exact congrArg (fun r : {p // p ∈ V b} => faceOf (glueAt hs b.1 r.1 q.1) U (extB c)) hp₀q₀.symm
                rw [hgsame] at hadd_eq
                exact add_left_cancel (by rw [add_zero]; exact hadd_eq)
              · exact ((hf' p q).mpr hfpq) U (Finset.mem_erase.mpr ⟨hUT, hU⟩)
    obtain ⟨K, f, hKle, hf⟩ := hstep_fam subFam (Finset.Subset.refl _) (fun T hT U hsU hUT =>
      (hsubFam_mem U).mpr ⟨hsU, hUT.le.trans ((hsubFam_mem T).mp hT).2⟩)
    have hprod_eq : ∏ T ∈ subFam, maxA ^ (2 ^ (S \ T).card) = maxA ^ (3 ^ S'.card) := by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      have hsum : ∑ T ∈ subFam, 2 ^ (S \ T).card = ∑ U ∈ S'.powerset, 2 ^ (S' \ U).card := by
        refine Finset.sum_bij (fun T _ => T.erase s) ?_ ?_ ?_ ?_
        · intro T hT
          rw [Finset.mem_powerset]
          exact Finset.erase_subset_erase s ((hsubFam_mem T).mp hT).2
        · intro T₁ hT₁ T₂ hT₂ hEq
          rw [← Finset.insert_erase ((hsubFam_mem T₁).mp hT₁).1,
              ← Finset.insert_erase ((hsubFam_mem T₂).mp hT₂).1, hEq]
        · intro U hU
          rw [Finset.mem_powerset] at hU
          refine ⟨insert s U, (hsubFam_mem _).mpr ⟨Finset.mem_insert_self _ _,
            Finset.insert_subset hs (hU.trans (Finset.erase_subset s S))⟩, ?_⟩
          have hsU : s ∉ U := fun h => (Finset.notMem_erase s S) (hU h)
          exact Finset.erase_insert hsU
        · intro T hT
          have hsT : s ∈ T := ((hsubFam_mem T).mp hT).1
          congr 1
          have hEq : S \ T = S' \ T.erase s := by
            ext i
            simp only [S', Finset.mem_sdiff, Finset.mem_erase]
            by_cases his : i = s
            · subst his; simp [hsT]
            · simp [his]
          rw [hEq]
      rw [hsum]
      have hcomp : ∑ U ∈ S'.powerset, 2 ^ (S' \ U).card = ∑ U ∈ S'.powerset, 2 ^ U.card := by
        refine Finset.sum_bij (fun U _ => S' \ U) ?_ ?_ ?_ ?_
        · intro U _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
        · intro U₁ hU₁ U₂ hU₂ hEq
          have h1 := Finset.mem_powerset.mp hU₁
          have h2 := Finset.mem_powerset.mp hU₂
          rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, hEq]
        · intro U hU
          exact ⟨S' \ U, Finset.mem_powerset.mpr Finset.sdiff_subset,
            Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU)⟩
        · intro U _; rfl
      rw [hcomp]
      clear hsum hcomp
      induction S' using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, Finset.card_insert_of_notMem ha]
        · have h2 : ∑ U ∈ s.powerset, 2 ^ (insert a U).card = 2 * ∑ U ∈ s.powerset, 2 ^ U.card := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro U hU
            have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
            rw [Finset.card_insert_of_notMem haU, pow_succ']
          rw [h2, ih, pow_succ']
          ring
        · intro U₁ hU₁ U₂ hU₂ hEq
          have h1 : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp hU₁ h)
          have h2 : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp hU₂ h)
          rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, hEq]
        · rw [Finset.disjoint_left]
          intro U hU hUimg
          obtain ⟨U', _, rfl⟩ := Finset.mem_image.mp hUimg
          exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a U'))
    rw [hprod_eq] at hKle
    -- Now Cauchy-Schwarz over fibers of f : {p // p ∈ V b} → Fin K
    let cls (c : Fin K) : Finset {p // p ∈ V b} := Finset.univ.filter (fun p => f p = c)
    have hVsum : ∑ c : Fin K, (cls c).card = (V b).card := by
      have h1 : (Finset.univ : Finset {p // p ∈ V b}).card = (V b).card := by
        rw [Finset.card_univ, Fintype.card_coe]
      rw [← h1, ← Finset.card_biUnion]
      · congr 1; ext p; simp [cls]
      · intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have hWge : ∑ c : Fin K, (cls c).card ^ 2 ≤ (W b).card := by
      have hsq : ∑ c : Fin K, (cls c).card ^ 2 =
          (Finset.univ.biUnion (fun c : Fin K => cls c ×ˢ cls c)).card := by
        rw [Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro c _; rw [Finset.card_product, sq]
        · intro c₁ _ c₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          rintro ⟨p, _⟩ h1 h2
          have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
          have hp2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
          exact hne (hp1.symm.trans hp2)
      rw [hsq]
      refine Finset.card_le_card_of_injOn (fun pq => (pq.1.1, pq.2.1)) ?_ ?_
      · rintro ⟨p, q⟩ hpq
        rw [Finset.mem_coe, Finset.mem_biUnion] at hpq
        obtain ⟨c, _, hmem⟩ := hpq
        have hfp : f p = c := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
        have hfq : f q = c := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2
        have hrel := (hf p q).mpr (hfp.trans hfq.symm)
        have hSmem : S ∈ subFam := (hsubFam_mem S).mpr ⟨hs, Finset.Subset.refl S⟩
        have hself : glueAt hs b.1 p.1 q.1 ∈ xHat S (glueAt hs b.1 p.1 q.1) :=
          ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => Or.inl rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel S hSmem hself⟩)
      · rintro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ hEq
        exact Prod.ext (Subtype.ext (congrArg Prod.fst hEq)) (Subtype.ext (congrArg Prod.snd hEq))
    have hcs : (∑ c ∈ (Finset.univ : Finset (Fin K)), ((cls c).card : ℝ)) ^ 2 ≤
        ((Finset.univ : Finset (Fin K)).card : ℝ) *
          ∑ c ∈ (Finset.univ : Finset (Fin K)), ((cls c).card : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hcs_nat : (V b).card ^ 2 ≤ K * ∑ c : Fin K, (cls c).card ^ 2 := by
      have h1 : (∑ c : Fin K, ((cls c).card : ℝ)) = ((V b).card : ℝ) := by
        exact_mod_cast hVsum
      rw [h1] at hcs
      have h2 : (((V b).card ^ 2 : ℕ) : ℝ) ≤ ((K * ∑ c : Fin K, (cls c).card ^ 2 : ℕ) : ℝ) := by
        push_cast; exact hcs
      exact_mod_cast h2
    calc (V b).card ^ 2 ≤ K * ∑ c : Fin K, (cls c).card ^ 2 := hcs_nat
      _ ≤ maxA ^ (3 ^ S'.card) * (W b).card := Nat.mul_le_mul hKle hWge
  -- Sum hfiber over all b : Fiber with Cauchy-Schwarz
  have hcs2 : (∑ b ∈ (Finset.univ : Finset Fiber), ((V b).card : ℝ)) ^ 2 ≤
      ((Finset.univ : Finset Fiber).card : ℝ) *
        ∑ b ∈ (Finset.univ : Finset Fiber), ((V b).card : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  simp only [Finset.card_univ] at hcs2
  have hsum_V : (∑ b : Fiber, ((V b).card : ℝ)) = (Nat.card (ars.Ycirc S') : ℝ) := by
    exact_mod_cast hY'card.symm
  have hsum_W : (∑ b : Fiber, ((W b).card : ℝ)) = (Nat.card (ars.Ycirc S) : ℝ) := by
    exact_mod_cast hYcard.symm
  rw [hsum_V] at hcs2
  have hsum_sq : ∑ b : Fiber, ((V b).card : ℝ) ^ 2 ≤
      (maxA : ℝ) ^ (3 ^ S'.card) * (Nat.card (ars.Ycirc S) : ℝ) := by
    rw [← hsum_W, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    exact_mod_cast hfiber b
  have htot : (Nat.card (ars.Ycirc S') : ℝ) ^ 2 ≤
      (Fintype.card Fiber : ℝ) * ((maxA : ℝ) ^ (3 ^ S'.card) * (Nat.card (ars.Ycirc S) : ℝ)) :=
    hcs2.trans (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _))
  have hposS' : (0 : ℝ) < (Fintype.card (XBar X S') : ℝ) := by
    exact_mod_cast card_xbar_pos X S'
  have hposS : (0 : ℝ) < (Fintype.card (XBar X S) : ℝ) := by
    exact_mod_cast card_xbar_pos X S
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hposS'), mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hposS]
  have hcard_rel : (Fintype.card (XBar X S') : ℝ) ^ 2 =
      (Fintype.card Fiber : ℝ) * (Fintype.card (XBar X S) : ℝ) := by
    have : Fintype.card (XBar X S') ^ 2 = Fintype.card Fiber * Fintype.card (XBar X S) := by
      rw [hcardS', hcardS]; ring
    exact_mod_cast this
  calc (Nat.card (ars.Ycirc S') : ℝ) ^ 2 * (Fintype.card (XBar X S) : ℝ)
      ≤ ((Fintype.card Fiber : ℝ) * ((maxA : ℝ) ^ (3 ^ S'.card) * (Nat.card (ars.Ycirc S) : ℝ))) *
          (Fintype.card (XBar X S) : ℝ) := mul_le_mul_of_nonneg_right htot hposS.le
    _ = (maxA : ℝ) ^ (3 ^ S'.card) * (Nat.card (ars.Ycirc S) : ℝ) *
          ((Fintype.card Fiber : ℝ) * (Fintype.card (XBar X S) : ℝ)) := by ring
    _ = (maxA : ℝ) ^ (3 ^ S'.card) * (Nat.card (ars.Ycirc S) : ℝ) *
          (Fintype.card (XBar X S') : ℝ) ^ 2 := by rw [hcard_rel]

theorem prove_claim_2 : claim_2 := by
  intro d X _ _ _ ars
  letI := ars.instGrp
  letI := ars.instFin
  dsimp only
  intro S
  set maxA : ℕ := Finset.univ.sup (fun T : Finset (Fin d) => Fintype.card (ars.A T))
  set δ : ℝ := (Nat.card (ars.Ycirc ∅) : ℝ) / (Fintype.card (XBar X ∅) : ℝ)
  have hmaxA_pos : 1 ≤ maxA := by
    have h0 : 1 ≤ Fintype.card (ars.A ∅) := by
      haveI : Nonempty (ars.A ∅) := ⟨0⟩
      exact Fintype.card_pos
    exact h0.trans (Finset.le_sup (f := fun T : Finset (Fin d) => Fintype.card (ars.A T))
      (Finset.mem_univ ∅))
  have hmaxA_Rpos : (0 : ℝ) < (maxA : ℝ) := by exact_mod_cast (by omega : 0 < maxA)
  have hmaxA_ge1 : (1 : ℝ) ≤ (maxA : ℝ) := by exact_mod_cast hmaxA_pos
  have hδ_nn : 0 ≤ δ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, pow_one, zpow_neg_one]
    have hinv : (maxA : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hmaxA_ge1
    calc δ * (maxA : ℝ)⁻¹ ≤ δ * 1 := mul_le_mul_of_nonneg_left hinv hδ_nn
      _ = δ := mul_one δ
  | insert s S' hs ih =>
    have hcard : (insert s S').card = S'.card + 1 := Finset.card_insert_of_notMem hs
    have hstep := ars_step_density X ars (insert s S') s (Finset.mem_insert_self s S')
    have herase : (insert s S').erase s = S' := Finset.erase_insert hs
    rw [herase] at hstep
    have hpow_pos : (0 : ℝ) < (maxA : ℝ) ^ (3 ^ S'.card) := pow_pos hmaxA_Rpos _
    have h1 : (δ ^ (2 ^ S'.card) * (maxA : ℝ) ^ (-(3 ^ S'.card : ℤ))) ^ 2 ≤
        ((Nat.card (ars.Ycirc S') : ℝ) / (Fintype.card (XBar X S') : ℝ)) ^ 2 := by
      have hnn : 0 ≤ δ ^ (2 ^ S'.card) * (maxA : ℝ) ^ (-(3 ^ S'.card : ℤ)) :=
        mul_nonneg (pow_nonneg hδ_nn _) (zpow_nonneg hmaxA_Rpos.le _)
      nlinarith
    have h2 : (δ ^ (2 ^ S'.card) * (maxA : ℝ) ^ (-(3 ^ S'.card : ℤ))) ^ 2 ≤
        (maxA : ℝ) ^ (3 ^ S'.card) *
          ((Nat.card (ars.Ycirc (insert s S')) : ℝ) / (Fintype.card (XBar X (insert s S')) : ℝ)) :=
      h1.trans hstep
    rw [hcard]
    have hLHS : δ ^ (2 ^ (S'.card + 1)) * (maxA : ℝ) ^ (-(3 ^ (S'.card + 1) : ℤ)) =
        ((δ ^ (2 ^ S'.card) * (maxA : ℝ) ^ (-(3 ^ S'.card : ℤ))) ^ 2) /
          (maxA : ℝ) ^ (3 ^ S'.card) := by
      have h3a : -(3 ^ (S'.card + 1) : ℤ) = -((3 ^ (S'.card + 1) : ℕ) : ℤ) := by push_cast; rfl
      have h3b : -(3 ^ S'.card : ℤ) = -((3 ^ S'.card : ℕ) : ℤ) := by push_cast; rfl
      rw [h3a, h3b, mul_pow, ← pow_mul, ← pow_succ, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
        div_eq_mul_inv, mul_assoc, inv_pow, ← mul_inv, ← pow_mul, ← pow_add]
      congr 2
    rw [hLHS]
    exact (div_le_iff₀ hpow_pos).mpr (by linarith [h2])

-- ============================================================================
-- Part 3: Proposition 4.1 (Ramsey / Zarankiewicz subgrid proposition)
-- ============================================================================

/-- Proposition 4.1 (Dense subsets of finite products contain large subgrids). -/
def claim_3 : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (δ : ℝ), 0 < δ → δ < (2 : ℝ) ^ (-(d + 1 : ℤ)) →
    ∀ (n : ℕ), 0 < n →
    ∀ (X : Fin d → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)],
      (∀ i, n ≤ Fintype.card (X i)) →
    ∀ (Y : Finset (∀ i, X i)),
      δ * (Fintype.card (∀ i, X i) : ℝ) ≤ (Y.card : ℝ) →
    ∀ (r : ℕ), 0 < r →
      (r : ℝ) ≤ (Real.log (n : ℝ) / (5 * Real.log δ⁻¹)) ^ ((1 : ℝ) / ((d : ℝ) - 1)) →
      ∃ Z : ∀ i, Finset (X i),
        (∀ i, (Z i).card = r) ∧ ∀ x : ∀ i, X i, (∀ i, x i ∈ Z i) → x ∈ Y

lemma choose_ge_pow_sub (m r : ℕ) :
    (m : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ)) - (r : ℝ) ^ r / (r.factorial : ℝ) ≤
      (Nat.choose m r : ℝ) := by
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  by_cases hm : 2 * r ≤ m
  · have hdesc : ((m - r : ℕ) : ℝ) ^ r ≤ (Nat.descFactorial m r : ℝ) := by
      have hnat : (m - r) ^ r ≤ Nat.descFactorial m r := by
        rw [Nat.descFactorial_eq_prod_range]
        calc (m - r) ^ r = ∏ _i ∈ Finset.range r, (m - r) := by simp
          _ ≤ ∏ i ∈ Finset.range r, (m - i) := Finset.prod_le_prod' (fun i hi => by
              rw [Finset.mem_range] at hi; omega)
      exact_mod_cast hnat
    have hch : (Nat.choose m r : ℝ) = (Nat.descFactorial m r : ℝ) / (r.factorial : ℝ) := by
      rw [eq_div_iff hfac_pos.ne']
      have h1 : Nat.choose m r * r.factorial = Nat.descFactorial m r := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast h1
    have hhalf : (m : ℝ) / 2 ≤ ((m - r : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : r ≤ m)]
      have : (2 * r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hpow : ((m : ℝ) / 2) ^ r ≤ ((m - r : ℕ) : ℝ) ^ r :=
      pow_le_pow_left₀ (by positivity) hhalf r
    rw [div_pow] at hpow
    rw [hch]
    have h1 : (m : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ)) ≤
        (Nat.descFactorial m r : ℝ) / (r.factorial : ℝ) := by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right (hpow.trans hdesc) hfac_pos.le
    have hnn : (0 : ℝ) ≤ (r : ℝ) ^ r / (r.factorial : ℝ) := by positivity
    linarith
  · push_neg at hm
    have hm_lt : (m : ℝ) / 2 ≤ (r : ℝ) := by
      have : (m : ℝ) ≤ (2 * r : ℝ) := by exact_mod_cast hm.le
      linarith
    have hpow : ((m : ℝ) / 2) ^ r ≤ (r : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hm_lt r
    rw [div_pow] at hpow
    have hle0 : (m : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ)) -
        (r : ℝ) ^ r / (r.factorial : ℝ) ≤ 0 := by
      rw [div_mul_eq_div_div, ← sub_div]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpow) hfac_pos.le
    exact hle0.trans (Nat.cast_nonneg _)

lemma pow_sum_div_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℕ) (hr : 1 ≤ r) :
    (∑ i ∈ s, f i) ^ r / (s.card : ℝ) ^ (r - 1) ≤ ∑ i ∈ s, (f i) ^ r := by
  have hscard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ r) := convexOn_pow r
  have hw_nn : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hscard_pos.le
  have hw_sum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hscard_pos.ne']
  have hmem : ∀ i ∈ s, f i ∈ Set.Ici (0 : ℝ) := fun i hi => hf i hi
  have hj := hconv.map_sum_le hw_nn hw_sum hmem
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rw [mul_pow, inv_pow, ← div_eq_inv_mul] at hj
  have hpow_eq : (s.card : ℝ) ^ r = (s.card : ℝ) * (s.card : ℝ) ^ (r - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  rw [hpow_eq, ← div_div] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hscard_pos.le
  rw [div_div, mul_comm (s.card : ℝ) ((s.card : ℝ) ^ (r - 1)), ← div_div,
    mul_div_cancel₀ _ hscard_pos.ne', ← mul_assoc, mul_inv_cancel₀ hscard_pos.ne', one_mul] at hmul
  exact hmul

def subgridSet {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (r : ℕ) (Y : Finset (∀ i, X i)) : Finset (∀ i, Finset (X i)) :=
  Finset.univ.filter (fun Z => (∀ i, (Z i).card = r) ∧ ∀ x : ∀ i, X i, (∀ i, x i ∈ Z i) → x ∈ Y)

lemma geom_sum_le_two_mul_pow (d r : ℕ) (hr : 2 ≤ r) :
    (∑ k ∈ Finset.range d, r ^ (k + 1)) ≤ 2 * r ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h2 : 2 * r ^ d ≤ r ^ d * r := by
      calc 2 * r ^ d ≤ r * r ^ d := Nat.mul_le_mul_right _ hr
        _ = r ^ d * r := mul_comm _ _
    have h3 : r ^ (d + 1) = r ^ d * r := pow_succ r d
    omega

lemma subgrid_count_ind :
    ∀ (d : ℕ), 1 ≤ d →
      ∀ (δ : ℝ), 0 < δ →
      ∀ (n r : ℕ), 2 ≤ r → r ≤ n →
        1 ≤ ((2 : ℝ) ^ (-(d + 1 : ℤ)) * δ) ^ (2 * r ^ (d - 1)) * (n : ℝ) / (r : ℝ) →
      ∀ (X : Fin d → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)],
        (∀ i, Fintype.card (X i) = n) →
      ∀ (Y : Finset (∀ i, X i)),
        δ * (n : ℝ) ^ d ≤ (Y.card : ℝ) →
        ((2 : ℝ) ^ (-(d + 1 : ℤ)) * δ) ^ (∑ k ∈ Finset.range d, r ^ (k + 1)) *
          ((n : ℝ) ^ (r * d) / ((r.factorial : ℝ) ^ d)) ≤
          ((subgridSet r Y).card : ℝ) := by
  intro d
  induction d with
  | zero => intro h0; omega
  | succ d ih =>
    intro _ δ hδ n r hr hrn hcond X _ _ hXcard Y hYcard
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    set α : ℝ := (2 : ℝ) ^ (-(d + 1 + 1 : ℤ)) * δ
    have hα_pos : 0 < α := by positivity
    by_cases hd0 : d = 0
    · subst hd0
      simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, mul_one, Finset.range_one,
        Finset.sum_singleton, pow_one, mul_one, pow_one] at hcond ⊢
      -- Base case d = 1
      let mk1 (a : X 0) : ∀ i : Fin 1, X i := fun i => Fin.cases a (fun j => Fin.elim0 j) i
      have hmk1_0 : ∀ a : X 0, mk1 a 0 = a := fun _ => rfl
      have hmk1_eq : ∀ x : ∀ i : Fin 1, X i, mk1 (x 0) = x := fun x => by
        funext i; fin_cases i; rfl
      have hcard_eq : (subgridSet r Y).card = Nat.choose Y.card r := by
        rw [← Finset.card_powersetCard r Y]
        refine Finset.card_bij (fun Z _ => Y.filter (fun x => x 0 ∈ Z 0)) ?_ ?_ ?_
        · intro Z hZ
          have hZp := (Finset.mem_filter.mp hZ).2
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.filter_subset _ Y, ?_⟩
          have heq : (Y.filter (fun x => x 0 ∈ Z 0)).image (fun x => x 0) = Z 0 := by
            ext a
            simp only [Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨x, ⟨_, hxa⟩, rfl⟩; exact hxa
            · intro ha
              refine ⟨mk1 a, ⟨hZp.2 (mk1 a) (fun i => by fin_cases i; exact ha), ha⟩, rfl⟩
          have h1 := Finset.card_image_of_injective (s := Y.filter (fun x => x 0 ∈ Z 0))
            (f := fun x : ∀ i : Fin 1, X i => x 0)
            (fun x₁ x₂ hEq => by dsimp only at hEq; rw [← hmk1_eq x₁, ← hmk1_eq x₂, hEq])
          rw [heq, hZp.1 0] at h1
          exact h1.symm
        · intro Z₁ hZ₁ Z₂ hZ₂ hEq
          funext i; fin_cases i
          ext a
          have h1 := (Finset.mem_filter.mp hZ₁).2.2
          have h2 := (Finset.mem_filter.mp hZ₂).2.2
          have hm := congrArg (fun S : Finset (∀ i : Fin 1, X i) => mk1 a ∈ S) hEq
          simp only [Finset.mem_filter, hmk1_0] at hm
          constructor
          · intro ha
            have : mk1 a ∈ Y ∧ a ∈ Z₁ 0 := ⟨h1 (mk1 a) (fun j => by fin_cases j; exact ha), ha⟩
            exact (hm.mp this).2
          · intro ha
            have : mk1 a ∈ Y ∧ a ∈ Z₂ 0 := ⟨h2 (mk1 a) (fun j => by fin_cases j; exact ha), ha⟩
            exact (hm.mpr this).2
        · intro S hS
          rw [Finset.mem_powersetCard] at hS
          let Z : ∀ i : Fin 1, Finset (X i) := fun i => S.image (fun x => x i)
          have hZ0 : (Z 0).card = r := by
            rw [← hS.2]
            exact Finset.card_image_of_injective (f := fun x : ∀ i : Fin 1, X i => x 0) _
              (fun x₁ x₂ hEq => by dsimp only at hEq; rw [← hmk1_eq x₁, ← hmk1_eq x₂, hEq])
          refine ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨fun i => by fin_cases i; exact hZ0, fun x hx => ?_⟩⟩, ?_⟩
          · obtain ⟨y, hyS, hyx⟩ := Finset.mem_image.mp (hx 0)
            have hxy : x = y := by rw [← hmk1_eq x, ← hmk1_eq y, hyx]
            rw [hxy]; exact hS.1 hyS
          · ext x
            simp only [Finset.mem_filter, Z, Finset.mem_image]
            constructor
            · rintro ⟨_, y, hyS, hyx⟩
              have hxy : x = y := by rw [← hmk1_eq x, ← hmk1_eq y, hyx]
              rwa [hxy]
            · intro hxS; exact ⟨hS.1 hxS, x, hxS, rfl⟩
      rw [hcard_eq]
      have hα_le_half : α ≤ δ / 2 := by
        dsimp only [α]
        have h2 : (2 : ℝ) ^ (-((0 : ℕ) + 1 + 1 : ℤ)) = 1 / 4 := by norm_num
        rw [h2]; linarith
      have hr_le_halfY : (r : ℝ) ≤ (Y.card : ℝ) / 2 := by
        have hYge : δ * (n : ℝ) ≤ (Y.card : ℝ) := by simpa using hYcard
        have h1 : (r : ℝ) ≤ α ^ 2 * (n : ℝ) := (one_le_div hr_pos).mp hcond
        have hδ_le1 : δ ≤ 1 := by
          have hle : Y.card ≤ Fintype.card (∀ i : Fin 1, X i) := Finset.card_le_univ Y
          have hfc : Fintype.card (∀ i : Fin 1, X i) = n := by
            rw [Fintype.card_pi, Fin.prod_univ_one, hXcard 0]
          have hYle : (Y.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hle.trans_eq hfc)
          nlinarith
        have hα_sq : α ^ 2 ≤ δ / 2 := by nlinarith [hα_le_half]
        have : α ^ 2 * (n : ℝ) ≤ (δ / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hα_sq hn_pos.le
        linarith
      have hdesc : ((Y.card : ℝ) / 2) ^ r ≤ (Nat.descFactorial Y.card r : ℝ) := by
        have hY_ge_2r : 2 * r ≤ Y.card := by
          have : (2 * r : ℝ) ≤ (Y.card : ℝ) := by linarith
          exact_mod_cast this
        have hnat : (Y.card - r) ^ r ≤ Nat.descFactorial Y.card r := by
          rw [Nat.descFactorial_eq_prod_range]
          calc (Y.card - r) ^ r = ∏ _i ∈ Finset.range r, (Y.card - r) := by simp
            _ ≤ ∏ i ∈ Finset.range r, (Y.card - i) := Finset.prod_le_prod' (fun i hi => by
                rw [Finset.mem_range] at hi; omega)
        have hsub : (Y.card : ℝ) / 2 ≤ ((Y.card - r : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : r ≤ Y.card)]
          linarith
        exact (pow_le_pow_left₀ (by positivity) hsub r).trans (by exact_mod_cast hnat)
      have hch : (Nat.choose Y.card r : ℝ) = (Nat.descFactorial Y.card r : ℝ) / (r.factorial : ℝ) := by
        rw [eq_div_iff hfac_pos.ne']
        have h1 : Nat.choose Y.card r * r.factorial = Nat.descFactorial Y.card r := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact_mod_cast h1
      rw [hch]
      have hYge : α * (n : ℝ) ≤ (Y.card : ℝ) / 2 := by
        have hY1 : δ * (n : ℝ) ≤ (Y.card : ℝ) := by simpa using hYcard
        nlinarith [hα_le_half]
      have hpow : (α * (n : ℝ)) ^ r ≤ ((Y.card : ℝ) / 2) ^ r :=
        pow_le_pow_left₀ (by positivity) hYge r
      rw [mul_pow] at hpow
      calc α ^ r * ((n : ℝ) ^ r / (r.factorial : ℝ))
          = (α ^ r * (n : ℝ) ^ r) / (r.factorial : ℝ) := by ring
        _ ≤ (Nat.descFactorial Y.card r : ℝ) / (r.factorial : ℝ) :=
            div_le_div_of_nonneg_right (hpow.trans hdesc) hfac_pos.le
    · -- Inductive step d ≥ 1 (total dimension d + 1 ≥ 2)
      have hd1 : 1 ≤ d := by omega
      -- Split coordinates into Fin 1 (coord 0) and Fin d (coords 1..d)
      let X' : Fin d → Type := fun i => X i.succ
      let sliceOf (a : X 0) : Finset (∀ i : Fin d, X' i) :=
        Finset.univ.filter (fun y => Fin.cons a y ∈ Y)
      let Xthick : Finset (X 0) :=
        Finset.univ.filter (fun a => (δ / 2) * (n : ℝ) ^ d ≤ ((sliceOf a).card : ℝ))
      have hYsum : (Y.card : ℝ) = ∑ a : X 0, ((sliceOf a).card : ℝ) := by
        have hnat : Y.card = ∑ a : X 0, (sliceOf a).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun x _ => ⟨x 0, fun i => x i.succ⟩) ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_sigma]
            refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            have hEq : Fin.cons (x 0) (fun i : Fin d => x i.succ) = x := by
              funext i; refine Fin.cases ?_ ?_ i <;> simp
            rwa [hEq]
          · intro x₁ _ x₂ _ hEq
            have h0 : x₁ 0 = x₂ 0 := congrArg Sigma.fst hEq
            have hs : (fun i : Fin d => x₁ i.succ) = (fun i : Fin d => x₂ i.succ) := by
              simpa using (Sigma.mk.inj_iff.mp hEq).2
            funext i
            refine Fin.cases h0 (fun j => congrFun hs j) i
          · rintro ⟨a, y⟩ hay
            rw [Finset.mem_sigma] at hay
            exact ⟨Fin.cons a y, (Finset.mem_filter.mp hay.2).2,
              Sigma.ext (by simp) (by simp)⟩
        exact_mod_cast hnat
      have hthick_card : (δ / 2) * (n : ℝ) ≤ (Xthick.card : ℝ) := by
        have hsplit : ∑ a : X 0, ((sliceOf a).card : ℝ) =
            (∑ a ∈ Xthick, ((sliceOf a).card : ℝ)) +
            (∑ a ∈ Finset.univ \ Xthick, ((sliceOf a).card : ℝ)) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ Xthick), add_comm]
        have h1 : ∑ a ∈ Xthick, ((sliceOf a).card : ℝ) ≤ (Xthick.card : ℝ) * (n : ℝ) ^ d := by
          calc ∑ a ∈ Xthick, ((sliceOf a).card : ℝ)
              ≤ ∑ _a ∈ Xthick, (n : ℝ) ^ d := Finset.sum_le_sum (fun a _ => by
                  have hle : (sliceOf a).card ≤ Fintype.card (∀ i : Fin d, X' i) :=
                    Finset.card_le_univ _
                  have hfc : Fintype.card (∀ i : Fin d, X' i) = n ^ d := by
                    rw [Fintype.card_pi]
                    simp [X', hXcard]
                  exact_mod_cast (hle.trans_eq hfc))
            _ = (Xthick.card : ℝ) * (n : ℝ) ^ d := by simp
        have h2 : ∑ a ∈ Finset.univ \ Xthick, ((sliceOf a).card : ℝ) ≤
            (n : ℝ) * ((δ / 2) * (n : ℝ) ^ d) := by
          calc ∑ a ∈ Finset.univ \ Xthick, ((sliceOf a).card : ℝ)
              ≤ ∑ _a ∈ Finset.univ \ Xthick, ((δ / 2) * (n : ℝ) ^ d) :=
                Finset.sum_le_sum (fun a ha => by
                  have hnot : a ∉ Xthick := (Finset.mem_sdiff.mp ha).2
                  simp only [Xthick, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
                  exact hnot.le)
            _ = ((Finset.univ \ Xthick).card : ℝ) * ((δ / 2) * (n : ℝ) ^ d) := by simp
            _ ≤ (n : ℝ) * ((δ / 2) * (n : ℝ) ^ d) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                have hle : (Finset.univ \ Xthick).card ≤ Fintype.card (X 0) :=
                  Finset.card_le_univ _
                rw [hXcard 0] at hle
                exact_mod_cast hle
        rw [hYsum, hsplit] at hYcard
        have hnd : (0 : ℝ) < (n : ℝ) ^ d := pow_pos hn_pos d
        have h3 : δ * (n : ℝ) ^ (d + 1) ≤ (Xthick.card : ℝ) * (n : ℝ) ^ d +
            (n : ℝ) * ((δ / 2) * (n : ℝ) ^ d) := by linarith
        rw [pow_succ'] at h3
        nlinarith
      -- Check α ≤ 1 (else Y.card ≤ n^(d+1) forces δ ≤ 1, so α = 2^(-(d+2)) δ < 1)
      have hδ_le1 : δ ≤ 1 := by
        have hle : Y.card ≤ Fintype.card (∀ i, X i) := Finset.card_le_univ Y
        have hfc : Fintype.card (∀ i, X i) = n ^ (d + 1) := by
          rw [Fintype.card_pi]; simp [hXcard]
        have hYle : (Y.card : ℝ) ≤ (n : ℝ) ^ (d + 1) := by exact_mod_cast (hle.trans_eq hfc)
        have hnd1 : (0 : ℝ) < (n : ℝ) ^ (d + 1) := pow_pos hn_pos _
        nlinarith
      have hα_le1 : α ≤ 1 := by
        dsimp only [α]
        have h2le : (2 : ℝ) ^ (-(d + 1 + 1 : ℤ)) ≤ 1 := by
          rw [zpow_neg, show ((d : ℤ) + 1 + 1) = ((d + 2 : ℕ) : ℤ) by omega, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        nlinarith
      -- Apply IH to each a ∈ Xthick with (d, δ/2)
      have hα_eq : (2 : ℝ) ^ (-(d + 1 : ℤ)) * (δ / 2) = α := by
        dsimp only [α]
        rw [zpow_neg, zpow_neg,
          show ((d : ℤ) + 1 + 1) = ((d + 2 : ℕ) : ℤ) by omega,
          show ((d : ℤ) + 1) = ((d + 1 : ℕ) : ℤ) by omega,
          zpow_natCast, zpow_natCast, pow_succ, mul_inv]
        ring
      have hcond' : 1 ≤ ((2 : ℝ) ^ (-(d + 1 : ℤ)) * (δ / 2)) ^ (2 * r ^ (d - 1)) *
          (n : ℝ) / (r : ℝ) := by
        rw [hα_eq]
        have hexp : 2 * r ^ (d - 1) ≤ 2 * r ^ d := by
          apply Nat.mul_le_mul_left 2
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have hpow_ge : α ^ (2 * r ^ d) ≤ α ^ (2 * r ^ (d - 1)) :=
          pow_le_pow_of_le_one hα_pos.le hα_le1 hexp
        have hcond_d : 1 ≤ α ^ (2 * r ^ d) * (n : ℝ) / (r : ℝ) := by
          simpa [α] using hcond
        calc 1 ≤ α ^ (2 * r ^ d) * (n : ℝ) / (r : ℝ) := hcond_d
          _ ≤ α ^ (2 * r ^ (d - 1)) * (n : ℝ) / (r : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_ge hn_pos.le) hr_pos.le
      let Zall : Finset (∀ i : Fin d, Finset (X' i)) :=
        Finset.univ.filter (fun z => ∀ i, (z i).card = r)
      let nz (z : ∀ i : Fin d, Finset (X' i)) : Finset (X 0) :=
        Xthick.filter (fun a => z ∈ subgridSet r (sliceOf a))
      have hZall_card : (Zall.card : ℝ) ≤ (n : ℝ) ^ (r * d) / ((r.factorial : ℝ) ^ d) := by
        have hcard_eq : Zall.card = (Nat.choose n r) ^ d := by
          have h1 : Zall.card = Fintype.card (∀ i : Fin d, {S : Finset (X' i) // S.card = r}) := by
            rw [← Finset.card_univ]
            refine Finset.card_bij (fun z hz => fun i => ⟨z i, (Finset.mem_filter.mp hz).2 i⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro z₁ _ z₂ _ hEq; funext i; exact congrArg Subtype.val (congrFun hEq i)
            · intro f _
              exact ⟨fun i => (f i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (f i).2⟩, rfl⟩
          rw [h1, Fintype.card_pi]
          have hch : ∀ i : Fin d, Fintype.card {S : Finset (X' i) // S.card = r} = Nat.choose n r := by
            intro i
            rw [← Finset.card_univ]
            have hbi : (Finset.univ : Finset {S : Finset (X' i) // S.card = r}).card =
                ((Finset.univ : Finset (X' i)).powersetCard r).card := by
              refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
              · intro s _; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩
              · intro a _ b _ hab; exact Subtype.ext hab
              · intro s hs; exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩
            rw [hbi, Finset.card_powersetCard, Finset.card_univ, hXcard i.succ]
          simp [hch]
        rw [hcard_eq]
        have hch_le : (Nat.choose n r : ℝ) ≤ (n : ℝ) ^ r / (r.factorial : ℝ) := by
          rw [le_div_iff₀ hfac_pos]
          have hnat : Nat.choose n r * r.factorial ≤ n ^ r := by
            rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow n r
          exact_mod_cast hnat
        calc ((Nat.choose n r ^ d : ℕ) : ℝ) = (Nat.choose n r : ℝ) ^ d := by push_cast; rfl
          _ ≤ ((n : ℝ) ^ r / (r.factorial : ℝ)) ^ d :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hch_le d
          _ = (n : ℝ) ^ (r * d) / ((r.factorial : ℝ) ^ d) := by rw [div_pow, ← pow_mul]
      have hZall_ne : Zall.Nonempty := by
        have h1 : ∀ i : Fin d, ∃ S : Finset (X' i), S.card = r := fun i => by
          obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (n := r) (s := (Finset.univ : Finset (X' i)))
            (by rw [Finset.card_univ, hXcard i.succ]; exact hrn)
          exact ⟨S, hS⟩
        choose z hz using h1
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
      -- Lower bound subgridSet r Y by ∑ z ∈ Zall, choose (nz z).card r
      have hsub_ge : ∑ z ∈ Zall, Nat.choose (nz z).card r ≤ (subgridSet r Y).card := by
        have hsum_eq : ∑ z ∈ Zall, Nat.choose (nz z).card r =
            (Zall.sigma (fun z => (nz z).powersetCard r)).card := by
          rw [Finset.card_sigma]
          apply Finset.sum_congr rfl
          intro z _; rw [Finset.card_powersetCard]
        rw [hsum_eq]
        refine Finset.card_le_card_of_injOn (fun p => Fin.cons p.2 p.1) ?_ ?_
        · rintro ⟨z, Z₀⟩ hp
          rw [Finset.mem_coe, Finset.mem_sigma] at hp
          have hz := (Finset.mem_filter.mp hp.1).2
          have hZ₀ := Finset.mem_powersetCard.mp hp.2
          rw [Finset.mem_coe, subgridSet, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun i => ?_, fun x hx => ?_⟩
          · refine Fin.cases hZ₀.2 hz i
          · have hx0 : x 0 ∈ nz z := hZ₀.1 (by simpa using hx 0)
            have ha := (Finset.mem_filter.mp hx0).2
            have hsub := (Finset.mem_filter.mp ha).2.2 (fun i => x i.succ) (fun i => by simpa using hx i.succ)
            have hmem := (Finset.mem_filter.mp hsub).2
            have hEq : Fin.cons (x 0) (fun i : Fin d => x i.succ) = x := by
              funext i; refine Fin.cases ?_ ?_ i <;> simp
            rwa [hEq] at hmem
        · rintro ⟨z₁, Z₁⟩ _ ⟨z₂, Z₂⟩ _ hEq
          have h0 : Z₁ = Z₂ := by simpa using congrFun hEq 0
          have hs : z₁ = z₂ := by funext i; simpa using congrFun hEq i.succ
          exact Sigma.ext hs (by subst hs; exact heq_of_eq h0)
      -- Lower bound ∑ z ∈ Zall, (nz z).card
      have hsum_nz_eq : ∑ z ∈ Zall, (nz z).card =
          ∑ a ∈ Xthick, (subgridSet r (sliceOf a)).card := by
        simp only [nz, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_filter]
        congr 1
        ext z
        simp only [Finset.mem_filter, Zall, subgridSet, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      set M₀ : ℝ := (n : ℝ) ^ (r * d) / ((r.factorial : ℝ) ^ d)
      have hM₀_pos : 0 < M₀ := by positivity
      have hsum_nz_ge : (δ / 2) * (n : ℝ) *
          (α ^ (∑ k ∈ Finset.range d, r ^ (k + 1)) * M₀) ≤
          ∑ z ∈ Zall, ((nz z).card : ℝ) := by
        have hsum_eqR : ∑ z ∈ Zall, ((nz z).card : ℝ) =
            ∑ a ∈ Xthick, ((subgridSet r (sliceOf a)).card : ℝ) := by
          exact_mod_cast hsum_nz_eq
        rw [hsum_eqR]
        calc (δ / 2) * (n : ℝ) * (α ^ (∑ k ∈ Finset.range d, r ^ (k + 1)) * M₀)
            ≤ (Xthick.card : ℝ) * (α ^ (∑ k ∈ Finset.range d, r ^ (k + 1)) * M₀) :=
              mul_le_mul_of_nonneg_right hthick_card (by positivity)
          _ = ∑ _a ∈ Xthick, (α ^ (∑ k ∈ Finset.range d, r ^ (k + 1)) * M₀) := by simp
          _ ≤ ∑ a ∈ Xthick, ((subgridSet r (sliceOf a)).card : ℝ) := by
              apply Finset.sum_le_sum
              intro a ha
              have hslice := (Finset.mem_filter.mp ha).2
              have hih := ih hd1 (δ / 2) (by linarith) n r hr hrn hcond' X'
                (fun i => hXcard i.succ) (sliceOf a) hslice
              rwa [hα_eq] at hih
      -- Combine choose_ge_pow_sub and Jensen
      have hjen := pow_sum_div_le Zall hZall_ne (fun z => ((nz z).card : ℝ))
        (fun _ _ => Nat.cast_nonneg _) r (by omega)
      have hZall_pos : (0 : ℝ) < (Zall.card : ℝ) := by exact_mod_cast hZall_ne.card_pos
      have hstep1 : (∑ z ∈ Zall, ((nz z).card : ℝ)) ^ r / (M₀ ^ (r - 1) * (2 : ℝ) ^ r * (r.factorial : ℝ)) -
          M₀ * ((r : ℝ) ^ r / (r.factorial : ℝ)) ≤ ((subgridSet r Y).card : ℝ) := by
        have h1 : ∑ z ∈ Zall, (((nz z).card : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ)) -
            (r : ℝ) ^ r / (r.factorial : ℝ)) ≤ ((subgridSet r Y).card : ℝ) := by
          calc ∑ z ∈ Zall, (((nz z).card : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ)) -
                  (r : ℝ) ^ r / (r.factorial : ℝ))
              ≤ ∑ z ∈ Zall, (Nat.choose (nz z).card r : ℝ) :=
                Finset.sum_le_sum (fun z _ => choose_ge_pow_sub _ r)
            _ ≤ ((subgridSet r Y).card : ℝ) := by exact_mod_cast hsub_ge
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul] at h1
        have hpow_le : (Zall.card : ℝ) ^ (r - 1) ≤ M₀ ^ (r - 1) :=
          pow_le_pow_left₀ hZall_pos.le hZall_card (r - 1)
        have hterm1 : (∑ z ∈ Zall, ((nz z).card : ℝ)) ^ r / (M₀ ^ (r - 1) * (2 : ℝ) ^ r * (r.factorial : ℝ)) ≤
            (∑ z ∈ Zall, ((nz z).card : ℝ) ^ r) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) := by
          have hdiv1 : (∑ z ∈ Zall, ((nz z).card : ℝ)) ^ r / M₀ ^ (r - 1) ≤
              (∑ z ∈ Zall, ((nz z).card : ℝ)) ^ r / (Zall.card : ℝ) ^ (r - 1) :=
            div_le_div_of_nonneg_left (pow_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) _)
              (pow_pos hZall_pos _) hpow_le
          have hdiv2 := hdiv1.trans hjen
          have h := div_le_div_of_nonneg_right hdiv2 (show (0 : ℝ) ≤ (2 : ℝ) ^ r * (r.factorial : ℝ) by positivity)
          rwa [div_div, ← mul_assoc] at h
        have hterm2 : (Zall.card : ℝ) * ((r : ℝ) ^ r / (r.factorial : ℝ)) ≤
            M₀ * ((r : ℝ) ^ r / (r.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hZall_card (by positivity)
        linarith
      -- Lower bound the first term using hsum_nz_ge
      have hδ2_eq : δ / 2 = (2 : ℝ) ^ (d + 1) * α := by
        dsimp only [α]
        rw [zpow_neg, show ((d : ℤ) + 1 + 1) = ((d + 2 : ℕ) : ℤ) by omega, zpow_natCast, pow_succ]
        field_simp
        ring
      have h2d_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
        have : 4 ≤ 2 ^ (d + 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast this
      have hS_ge : (4 : ℝ) * (n : ℝ) * α ^ ((∑ k ∈ Finset.range d, r ^ (k + 1)) + 1) * M₀ ≤
          ∑ z ∈ Zall, ((nz z).card : ℝ) := by
        calc (4 : ℝ) * (n : ℝ) * α ^ ((∑ k ∈ Finset.range d, r ^ (k + 1)) + 1) * M₀
            ≤ (2 : ℝ) ^ (d + 1) * (n : ℝ) * α ^ ((∑ k ∈ Finset.range d, r ^ (k + 1)) + 1) * M₀ := by
              have hnn : 0 ≤ (n : ℝ) * α ^ ((∑ k ∈ Finset.range d, r ^ (k + 1)) + 1) * M₀ := by positivity
              nlinarith
          _ = (δ / 2) * (n : ℝ) * (α ^ (∑ k ∈ Finset.range d, r ^ (k + 1)) * M₀) := by
              rw [hδ2_eq, pow_succ]; ring
          _ ≤ ∑ z ∈ Zall, ((nz z).card : ℝ) := hsum_nz_ge
      have hsum_exp : ((∑ k ∈ Finset.range d, r ^ (k + 1)) + 1) * r =
          ∑ k ∈ Finset.range (d + 1), r ^ (k + 1) := by
        rw [add_mul, one_mul, Finset.sum_mul, Finset.sum_range_succ']
        simp only [zero_add, pow_one]
        congr 1
      have hfirst_ge : (2 : ℝ) ^ r * α ^ (∑ k ∈ Finset.range (d + 1), r ^ (k + 1)) *
          ((n : ℝ) ^ (r * (d + 1)) / ((r.factorial : ℝ) ^ (d + 1))) ≤
          (∑ z ∈ Zall, ((nz z).card : ℝ)) ^ r / (M₀ ^ (r - 1) * (2 : ℝ) ^ r * (r.factorial : ℝ)) := by
        have hpow_S := pow_le_pow_left₀ (by positivity) hS_ge r
        have hdiv := div_le_div_of_nonneg_right hpow_S
          (show (0 : ℝ) ≤ M₀ ^ (r - 1) * (2 : ℝ) ^ r * (r.factorial : ℝ) by positivity)
        refine le_trans ?_ hdiv
        have hMpow : M₀ ^ r / M₀ ^ (r - 1) = M₀ := by
          have : M₀ ^ r = M₀ * M₀ ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
          rw [this, mul_div_cancel_right₀ _ (pow_ne_zero _ hM₀_pos.ne')]
        have h4div2 : (4 : ℝ) ^ r / (2 : ℝ) ^ r = (2 : ℝ) ^ r := by
          rw [← div_pow]; norm_num
        have hLHS_eq : ((4 : ℝ) * (n : ℝ) * α ^ ((∑ k ∈ Finset.range d, r ^ (k + 1)) + 1) * M₀) ^ r /
            (M₀ ^ (r - 1) * (2 : ℝ) ^ r * (r.factorial : ℝ)) =
            (2 : ℝ) ^ r * α ^ (∑ k ∈ Finset.range (d + 1), r ^ (k + 1)) *
              ((n : ℝ) ^ (r * (d + 1)) / ((r.factorial : ℝ) ^ (d + 1))) := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, hsum_exp]
          have h1 : (4 : ℝ) ^ r * (n : ℝ) ^ r * α ^ (∑ k ∈ Finset.range (d + 1), r ^ (k + 1)) * M₀ ^ r /
              (M₀ ^ (r - 1) * (2 : ℝ) ^ r * (r.factorial : ℝ)) =
              ((4 : ℝ) ^ r / (2 : ℝ) ^ r) * α ^ (∑ k ∈ Finset.range (d + 1), r ^ (k + 1)) *
                ((M₀ ^ r / M₀ ^ (r - 1)) * ((n : ℝ) ^ r / (r.factorial : ℝ))) := by ring
          rw [h1, h4div2, hMpow]
          dsimp only [M₀]
          rw [mul_add, mul_one, pow_add, pow_succ]
          ring
        rw [hLHS_eq]
      -- Compare M₀ * (r^r / r!) with α^(∑ ...) * (n^(r*(d+1)) / (r!)^(d+1))
      have hsecond_le : M₀ * ((r : ℝ) ^ r / (r.factorial : ℝ)) ≤
          α ^ (∑ k ∈ Finset.range (d + 1), r ^ (k + 1)) *
            ((n : ℝ) ^ (r * (d + 1)) / ((r.factorial : ℝ) ^ (d + 1))) := by
        have hrn_le : (r : ℝ) / (n : ℝ) ≤ α ^ (2 * r ^ d) := by
          have hcond_d : 1 ≤ α ^ (2 * r ^ d) * (n : ℝ) / (r : ℝ) := by simpa [α] using hcond
          rw [div_le_iff₀ hn_pos]
          have := (one_le_div hr_pos).mp hcond_d
          linarith
        have hrn_pow : ((r : ℝ) / (n : ℝ)) ^ r ≤ α ^ (2 * r ^ (d + 1)) := by
          calc ((r : ℝ) / (n : ℝ)) ^ r ≤ (α ^ (2 * r ^ d)) ^ r :=
                pow_le_pow_left₀ (by positivity) hrn_le r
            _ = α ^ (2 * r ^ (d + 1)) := by rw [← pow_mul, pow_succ]; ring_nf
        have hgeom : α ^ (2 * r ^ (d + 1)) ≤ α ^ (∑ k ∈ Finset.range (d + 1), r ^ (k + 1)) :=
          pow_le_pow_of_le_one hα_pos.le hα_le1 (geom_sum_le_two_mul_pow (d + 1) r hr)
        have hmul := mul_le_mul_of_nonneg_right (hrn_pow.trans hgeom)
          (show (0 : ℝ) ≤ (n : ℝ) ^ (r * (d + 1)) / ((r.factorial : ℝ) ^ (d + 1)) by positivity)
        have hEqL : ((r : ℝ) / (n : ℝ)) ^ r * ((n : ℝ) ^ (r * (d + 1)) / ((r.factorial : ℝ) ^ (d + 1))) =
            M₀ * ((r : ℝ) ^ r / (r.factorial : ℝ)) := by
          dsimp only [M₀]
          rw [div_pow, mul_add, mul_one, pow_add, pow_succ]
          field_simp [hn_pos.ne', hfac_pos.ne']
        rwa [hEqL] at hmul
      have h2r_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
        have : 2 ≤ 2 ^ r := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast this
      have hmain_nn : 0 ≤ α ^ (∑ k ∈ Finset.range (d + 1), r ^ (k + 1)) *
          ((n : ℝ) ^ (r * (d + 1)) / ((r.factorial : ℝ) ^ (d + 1))) := by positivity
      have hα_goal : (2 : ℝ) ^ (-((d + 1 : ℕ) + 1 : ℤ)) * δ = α := by
        dsimp only [α]; push_cast; rfl
      rw [hα_goal]
      nlinarith [h2r_ge2, hmain_nn, hfirst_ge, hsecond_le, hstep1]

lemma exists_subbox_of_density {d : ℕ} (n : ℕ) (hn : 0 < n)
    (X : Fin d → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (hX : ∀ i, n ≤ Fintype.card (X i))
    (Y : Finset (∀ i, X i)) (δ : ℝ)
    (hY : δ * (Fintype.card (∀ i, X i) : ℝ) ≤ (Y.card : ℝ)) :
    ∃ (X' : ∀ i, Finset (X i)), (∀ i, (X' i).card = n) ∧
      δ * (n : ℝ) ^ d ≤ ((Y.filter (fun x => ∀ i, x i ∈ X' i)).card : ℝ) := by
  let Boxes : Finset (∀ i, Finset (X i)) := Finset.univ.filter (fun B => ∀ i, (B i).card = n)
  have hBoxes_ne : Boxes.Nonempty := by
    have hex : ∀ i, ∃ B : Finset (X i), B.card = n := fun i => by
      obtain ⟨B, _, hB⟩ := Finset.exists_subset_card_eq (n := n) (s := (Finset.univ : Finset (X i)))
        (by rw [Finset.card_univ]; exact hX i)
      exact ⟨B, hB⟩
    choose B hB using hex
    exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩⟩
  have hBoxes_card : Boxes.card = ∏ i : Fin d, Nat.choose (Fintype.card (X i)) n := by
    have h1 : Boxes.card = Fintype.card (∀ i : Fin d, {S : Finset (X i) // S.card = n}) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun B hB => fun i => ⟨B i, (Finset.mem_filter.mp hB).2 i⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; funext i; exact congrArg Subtype.val (congrFun hab i)
      · intro f _; exact ⟨fun i => (f i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (f i).2⟩, rfl⟩
    rw [h1, Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.card_univ]
    have hbi : (Finset.univ : Finset {S : Finset (X i) // S.card = n}).card =
        ((Finset.univ : Finset (X i)).powersetCard n).card := by
      refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
      · intro s _; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro s hs; exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩
    rw [hbi, Finset.card_powersetCard, Finset.card_univ]
  -- Count boxes containing a fixed x
  have hcount_x : ∀ x : ∀ i, X i,
      (Boxes.filter (fun B => ∀ i, x i ∈ B i)).card =
        ∏ i : Fin d, Nat.choose (Fintype.card (X i) - 1) (n - 1) := by
    intro x
    have h1 : (Boxes.filter (fun B => ∀ i, x i ∈ B i)).card =
        Fintype.card (∀ i : Fin d, {S : Finset (X i) // S.card = n ∧ x i ∈ S}) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun B hB => fun i => ⟨B i, (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2 i,
          (Finset.mem_filter.mp hB).2 i⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; funext i; exact congrArg Subtype.val (congrFun hab i)
      · intro f _
        exact ⟨fun i => (f i).1,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (f i).2.1⟩,
            fun i => (f i).2.2⟩, rfl⟩
    rw [h1, Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.card_univ]
    have hbi : (Finset.univ : Finset {S : Finset (X i) // S.card = n ∧ x i ∈ S}).card =
        (((Finset.univ : Finset (X i)).erase (x i)).powersetCard (n - 1)).card := by
      refine Finset.card_bij (fun s _ => s.1.erase (x i)) ?_ ?_ ?_
      · intro s _
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.erase_subset_erase _ (Finset.subset_univ _),
          by rw [Finset.card_erase_of_mem s.2.2, s.2.1]⟩
      · intro a _ b _ hab
        apply Subtype.ext
        rw [← Finset.insert_erase a.2.2, ← Finset.insert_erase b.2.2, hab]
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        have hnot : x i ∉ s := fun h => Finset.notMem_erase _ _ (hs.1 h)
        refine ⟨⟨insert (x i) s, by rw [Finset.card_insert_of_notMem hnot, hs.2]; omega,
          Finset.mem_insert_self _ _⟩, Finset.mem_univ _, Finset.erase_insert hnot⟩
    rw [hbi, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hdouble : ∑ B ∈ Boxes, (Y.filter (fun x => ∀ i, x i ∈ B i)).card =
      Y.card * ∏ i : Fin d, Nat.choose (Fintype.card (X i) - 1) (n - 1) := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    trans ∑ x ∈ Y, (Boxes.filter (fun B => ∀ i, x i ∈ B i)).card
    · apply Finset.sum_congr rfl
      intro x _; simp [Finset.sum_filter]
    · simp [hcount_x]
  have hchoose_id : (∏ i : Fin d, Fintype.card (X i)) *
      (∏ i : Fin d, Nat.choose (Fintype.card (X i) - 1) (n - 1)) =
      n ^ d * Boxes.card := by
    rw [hBoxes_card, ← Finset.prod_mul_distrib]
    have hn_prod : n ^ d = ∏ _i : Fin d, n := by simp
    rw [hn_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hi : 1 ≤ Fintype.card (X i) := by have := hX i; omega
    have h1 : Fintype.card (X i) * Nat.choose (Fintype.card (X i) - 1) (n - 1) =
        n * Nat.choose (Fintype.card (X i)) n := by
      have hfac := Nat.factorial_pos (n - 1)
      apply Nat.mul_left_cancel hfac
      have hL : (n - 1).factorial * (Fintype.card (X i) * Nat.choose (Fintype.card (X i) - 1) (n - 1)) =
          Fintype.card (X i) * (Fintype.card (X i) - 1).descFactorial (n - 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      have hR : (n - 1).factorial * (n * Nat.choose (Fintype.card (X i)) n) =
          (Fintype.card (X i)).descFactorial n := by
        have hfn : n * (n - 1).factorial = n.factorial := by
          conv_rhs => rw [← Nat.sub_add_cancel hn, Nat.factorial_succ, Nat.sub_add_cancel hn]
        calc (n - 1).factorial * (n * Nat.choose (Fintype.card (X i)) n)
            = (n * (n - 1).factorial) * Nat.choose (Fintype.card (X i)) n := by ring
          _ = n.factorial * Nat.choose (Fintype.card (X i)) n := by rw [hfn]
          _ = (Fintype.card (X i)).descFactorial n := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
      rw [hL, hR]
      conv_rhs => rw [← Nat.sub_add_cancel hi, ← Nat.sub_add_cancel hn, Nat.succ_descFactorial_succ,
        Nat.sub_add_cancel hi]
    exact h1
  have hsum_ge : (Boxes.card : ℝ) * (δ * (n : ℝ) ^ d) ≤
      ∑ B ∈ Boxes, ((Y.filter (fun x => ∀ i, x i ∈ B i)).card : ℝ) := by
    have hXpos : (0 : ℝ) < (Fintype.card (∀ i, X i) : ℝ) := by
      rw [Fintype.card_pi]
      exact_mod_cast Finset.prod_pos (fun i _ => lt_of_lt_of_le hn (hX i))
    have hEqR : (∑ B ∈ Boxes, ((Y.filter (fun x => ∀ i, x i ∈ B i)).card : ℝ)) =
        (Y.card : ℝ) * (∏ i : Fin d, (Nat.choose (Fintype.card (X i) - 1) (n - 1) : ℝ)) := by
      exact_mod_cast hdouble
    rw [hEqR]
    have hidR : (Fintype.card (∀ i, X i) : ℝ) *
        (∏ i : Fin d, (Nat.choose (Fintype.card (X i) - 1) (n - 1) : ℝ)) =
        (n : ℝ) ^ d * (Boxes.card : ℝ) := by
      have : Fintype.card (∀ i, X i) = ∏ i : Fin d, Fintype.card (X i) := Fintype.card_pi
      rw [this]
      exact_mod_cast hchoose_id
    have hmul := mul_le_mul_of_nonneg_right hY
      (show (0 : ℝ) ≤ ∏ i : Fin d, (Nat.choose (Fintype.card (X i) - 1) (n - 1) : ℝ) by positivity)
    calc (Boxes.card : ℝ) * (δ * (n : ℝ) ^ d)
        = δ * ((n : ℝ) ^ d * (Boxes.card : ℝ)) := by ring
      _ = δ * ((Fintype.card (∀ i, X i) : ℝ) *
            (∏ i : Fin d, (Nat.choose (Fintype.card (X i) - 1) (n - 1) : ℝ))) := by rw [← hidR]
      _ = δ * (Fintype.card (∀ i, X i) : ℝ) *
            (∏ i : Fin d, (Nat.choose (Fintype.card (X i) - 1) (n - 1) : ℝ)) := by ring
      _ ≤ (Y.card : ℝ) *
            (∏ i : Fin d, (Nat.choose (Fintype.card (X i) - 1) (n - 1) : ℝ)) := hmul
  by_contra hnone
  push_neg at hnone
  have hlt : ∑ B ∈ Boxes, ((Y.filter (fun x => ∀ i, x i ∈ B i)).card : ℝ) <
      ∑ _B ∈ Boxes, (δ * (n : ℝ) ^ d) :=
    Finset.sum_lt_sum_of_nonempty hBoxes_ne (fun B hB => hnone B (Finset.mem_filter.mp hB).2)
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith

theorem prove_claim_3 : claim_3 := by
  intro d hd δ hδ hδlt n hn X _ _ hX Y hY r hr hrle
  have hδlt1 : δ < 1 := by
    have h2 : (2 : ℝ) ^ (-(d + 1 : ℤ)) ≤ 1 := by
      rw [zpow_neg, show ((d : ℤ) + 1) = ((d + 1 : ℕ) : ℤ) by omega, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  have hinv_gt1 : 1 < δ⁻¹ := one_lt_inv_iff₀.mpr ⟨hδ, hδlt1⟩
  have hlogδ_pos : 0 < Real.log δ⁻¹ := Real.log_pos hinv_gt1
  by_cases hr1 : r = 1
  · subst hr1
    have hXpos : (0 : ℝ) < (Fintype.card (∀ i, X i) : ℝ) := by
      rw [Fintype.card_pi]
      exact_mod_cast Finset.prod_pos (fun i _ => lt_of_lt_of_le hn (hX i))
    have hYpos : 0 < Y.card := by
      have : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (mul_pos hδ hXpos) hY
      exact_mod_cast this
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hYpos
    refine ⟨fun i => {y i}, fun i => Finset.card_singleton _, fun x hx => ?_⟩
    have hxy : x = y := by funext i; exact Finset.mem_singleton.mp (hx i)
    rwa [hxy]
  · have hr2 : 2 ≤ r := by omega
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hn_ge2 : 2 ≤ n := by
      by_contra hlt2
      have hn1 : n = 1 := by omega
      subst hn1
      simp only [Nat.cast_one, Real.log_one, zero_div] at hrle
      rw [Real.zero_rpow (div_ne_zero one_ne_zero hd1.ne')] at hrle
      have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      linarith
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) / (5 * Real.log δ⁻¹) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
    have hrpow : (r : ℝ) ^ (d - 1) ≤ Real.log (n : ℝ) / (5 * Real.log δ⁻¹) := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg r) hrle hd1.le
      rw [← Real.rpow_mul hlogn_nn, one_div_mul_cancel hd1.ne', Real.rpow_one] at h1
      have hnat : ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hnat, Real.rpow_natCast] at h1
      exact h1
    have h5log : 5 * (r : ℝ) ^ (d - 1) * Real.log δ⁻¹ ≤ Real.log (n : ℝ) := by
      have := (le_div_iff₀ (show 0 < 5 * Real.log δ⁻¹ by positivity)).mp hrpow
      linarith
    have hpow_le_n : δ⁻¹ ^ (5 * r ^ (d - 1)) ≤ (n : ℝ) := by
      have h1 : Real.log (δ⁻¹ ^ (5 * r ^ (d - 1))) ≤ Real.log (n : ℝ) := by
        rw [Real.log_pow]; push_cast; linarith
      exact (Real.log_le_log_iff (pow_pos (inv_pos.mpr hδ) _) (by positivity)).mp h1
    -- Show (2^(-(d+1)) * δ)^(2 * r^(d-1)) * n / r ≥ 1
    have h2_lt_inv : (2 : ℝ) ^ (d + 1) < δ⁻¹ := by
      rw [zpow_neg, show ((d : ℤ) + 1) = ((d + 1 : ℕ) : ℤ) by omega, zpow_natCast] at hδlt
      exact (lt_inv_comm₀ hδ (by positivity)).mp hδlt
    have hinv_gt8 : (8 : ℝ) < δ⁻¹ := by
      have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
        have : 8 ≤ 2 ^ (d + 1) := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast this
      linarith
    have hr_le_invpow : (r : ℝ) ≤ δ⁻¹ ^ (r ^ (d - 1)) := by
      have h1 : r ≤ 8 ^ (r ^ (d - 1)) := by
        calc r ≤ r ^ (d - 1) := Nat.le_self_pow (by omega) r
          _ ≤ 2 ^ (r ^ (d - 1)) := (Nat.lt_two_pow_self).le
          _ ≤ 8 ^ (r ^ (d - 1)) := Nat.pow_le_pow_left (by norm_num) _
      calc (r : ℝ) ≤ (8 : ℝ) ^ (r ^ (d - 1)) := by exact_mod_cast h1
        _ ≤ δ⁻¹ ^ (r ^ (d - 1)) := pow_le_pow_left₀ (by norm_num) hinv_gt8.le _
    have hcond : 1 ≤ ((2 : ℝ) ^ (-(d + 1 : ℤ)) * δ) ^ (2 * r ^ (d - 1)) * (n : ℝ) / (r : ℝ) := by
      have hinv_bound : ((2 : ℝ) ^ (-(d + 1 : ℤ)) * δ)⁻¹ ^ (2 * r ^ (d - 1)) * (r : ℝ) ≤ (n : ℝ) := by
        have hstep : ((2 : ℝ) ^ (-(d + 1 : ℤ)) * δ)⁻¹ ≤ δ⁻¹ ^ 2 := by
          rw [mul_inv, zpow_neg, show ((d : ℤ) + 1) = ((d + 1 : ℕ) : ℤ) by omega, zpow_natCast,
            inv_inv, sq]
          exact mul_le_mul_of_nonneg_right h2_lt_inv.le (inv_nonneg.mpr hδ.le)
        calc ((2 : ℝ) ^ (-(d + 1 : ℤ)) * δ)⁻¹ ^ (2 * r ^ (d - 1)) * (r : ℝ)
            ≤ (δ⁻¹ ^ 2) ^ (2 * r ^ (d - 1)) * δ⁻¹ ^ (r ^ (d - 1)) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hstep _) hr_le_invpow
                (Nat.cast_nonneg r) (by positivity)
          _ = δ⁻¹ ^ (5 * r ^ (d - 1)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
          _ ≤ (n : ℝ) := hpow_le_n
      have hαpos : 0 < ((2 : ℝ) ^ (-(d + 1 : ℤ)) * δ) ^ (2 * r ^ (d - 1)) := by positivity
      rw [inv_pow] at hinv_bound
      rw [one_le_div (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hinv_bound hαpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hαpos.ne', one_mul] at hmul
      linarith
    have hrn : r ≤ n := by
      have h1 : (r : ℝ) ≤ (n : ℝ) :=
        hr_le_invpow.trans ((pow_le_pow_right₀ hinv_gt1.le (by omega : r ^ (d - 1) ≤ 5 * r ^ (d - 1))).trans hpow_le_n)
      exact_mod_cast h1
    -- Reduce to exact cardinality n
    obtain ⟨X', hX'card, hY'card⟩ := exists_subbox_of_density n hn X hX Y δ hY
    let Y' : Finset (∀ i : Fin d, {x : X i // x ∈ X' i}) :=
      Finset.univ.filter (fun y => (fun i => (y i).1) ∈ Y)
    have hY'eq : Y'.card = (Y.filter (fun x => ∀ i, x i ∈ X' i)).card := by
      refine Finset.card_bij (fun y _ => fun i => (y i).1) ?_ ?_ ?_
      · intro y hy
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, fun i => (y i).2⟩
      · intro y₁ _ y₂ _ hEq; funext i; exact Subtype.ext (congrFun hEq i)
      · intro x hx
        have hxf := Finset.mem_filter.mp hx
        exact ⟨fun i => ⟨x i, hxf.2 i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxf.1⟩, rfl⟩
    rw [← hY'eq] at hY'card
    have hcount := subgrid_count_ind d (by omega) δ hδ n r hr2 hrn hcond
      (fun i => {x : X i // x ∈ X' i}) (fun i => by rw [Fintype.card_coe, hX'card i]) Y' hY'card
    have hpos : (0 : ℝ) < ((subgridSet r Y').card : ℝ) :=
      lt_of_lt_of_le (by positivity) hcount
    have hne : (subgridSet r Y').Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
    obtain ⟨Z', hZ'⟩ := hne
    have hZ'p := (Finset.mem_filter.mp hZ').2
    refine ⟨fun i => (Z' i).map ⟨Subtype.val, Subtype.val_injective⟩, fun i => ?_, fun x hx => ?_⟩
    · rw [Finset.card_map, hZ'p.1 i]
    · have hx' : ∀ i, x i ∈ X' i := fun i => by
        obtain ⟨u, _, hu⟩ := Finset.mem_map.mp (hx i)
        rw [← hu]; exact u.2
      let y : ∀ i, {v : X i // v ∈ X' i} := fun i => ⟨x i, hx' i⟩
      have hy : ∀ i, y i ∈ Z' i := fun i => by
        obtain ⟨u, huZ, hu⟩ := Finset.mem_map.mp (hx i)
        have : u = y i := Subtype.ext hu
        rwa [← this]
      have hyY' := hZ'p.2 y hy
      exact (Finset.mem_filter.mp hyY').2

-- ============================================================================
-- Part 4: Propositions 4.3 and 4.4 (Differential image density bounds)
-- ============================================================================

def xHatEmpty {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {S : Finset (Fin d)} (xb : XBar X S) : Finset (∀ i, X i) :=
  Finset.univ.filter (fun x => ∀ i, x i = xb.1.1 i ∨ x i = xb.1.2 i)

def extZero {d : ℕ} {X : Fin d → Type} [∀ i, DecidableEq (X i)]
    {Z : Finset (∀ i, X i)} (F : {x // x ∈ Z} → ZMod 2) (x : ∀ i, X i) : ZMod 2 :=
  if hx : x ∈ Z then F ⟨x, hx⟩ else 0

def diffMap {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset (Fin d)) (Z : Finset (∀ i, X i))
    (F : {x // x ∈ Z} → ZMod 2) : {xb : XBar X S // xHatEmpty xb ⊆ Z} → ZMod 2 :=
  fun xb => if (xHatEmpty xb.1).card = 2 ^ S.card then
    ∑ x ∈ xHatEmpty xb.1, extZero F x else 0

def GSImage {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset (Fin d)) (Z : Finset (∀ i, X i)) :
    Finset ({xb : XBar X S // xHatEmpty xb ⊆ Z} → ZMod 2) :=
  Finset.univ.image (diffMap S Z)

noncomputable def GSBiased {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset (Fin d)) (ε : ℝ) (Z : Finset (∀ i, X i)) :
    Finset ({xb : XBar X S // xHatEmpty xb ⊆ Z} → ZMod 2) :=
  letI := Classical.decPred (fun F : {x // x ∈ Z} → ZMod 2 =>
    ((0.5 : ℝ) + ε) * (Z.card : ℝ) < ((Finset.univ.filter (fun x => F x = 1)).card : ℝ) ∨
    ((Finset.univ.filter (fun x => F x = 1)).card : ℝ) < ((0.5 : ℝ) - ε) * (Z.card : ℝ))
  (Finset.univ.filter (fun F : {x // x ∈ Z} → ZMod 2 =>
    ((0.5 : ℝ) + ε) * (Z.card : ℝ) < ((Finset.univ.filter (fun x => F x = 1)).card : ℝ) ∨
    ((Finset.univ.filter (fun x => F x = 1)).card : ℝ) < ((0.5 : ℝ) - ε) * (Z.card : ℝ))).image
      (diffMap S Z)

lemma mem_GSBiased_iff {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset (Fin d)) (ε : ℝ) (Z : Finset (∀ i, X i))
    (g : {xb : XBar X S // xHatEmpty xb ⊆ Z} → ZMod 2) :
    g ∈ GSBiased S ε Z ↔
      ∃ F : {x // x ∈ Z} → ZMod 2,
        (((0.5 : ℝ) + ε) * (Z.card : ℝ) < ((Finset.univ.filter (fun x => F x = 1)).card : ℝ) ∨
         ((Finset.univ.filter (fun x => F x = 1)).card : ℝ) < ((0.5 : ℝ) - ε) * (Z.card : ℝ)) ∧
        diffMap S Z F = g := by
  unfold GSBiased
  letI := Classical.decPred (fun F : {x // x ∈ Z} → ZMod 2 =>
    ((0.5 : ℝ) + ε) * (Z.card : ℝ) < ((Finset.univ.filter (fun x => F x = 1)).card : ℝ) ∨
    ((Finset.univ.filter (fun x => F x = 1)).card : ℝ) < ((0.5 : ℝ) - ε) * (Z.card : ℝ))
  rw [Finset.mem_image]
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact ⟨F, (Finset.mem_filter.mp hF).2, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩, rfl⟩

/-- Proposition 4.3 (Density of biased differential images on a dense slice subset Z). -/
def claim_4 : Prop :=
  ∀ (d : ℕ) (X : Fin d → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    [∀ i, DecidableEq (X i)] (S : Finset (Fin d)),
    2 ≤ S.card →
    ∀ (Z : Finset (∀ i, X i)),
      (∃ pt : (∀ i : {i // i ∉ S}, X i.1), Z.Nonempty ∧
        ∀ z ∈ Z, ∀ i : {i // i ∉ S}, z i.1 = pt i) →
    ∀ (δ : ℝ), 0 < δ →
      δ * (Fintype.card (∀ i : {i // i ∈ S}, X i.1) : ℝ) ≤ (Z.card : ℝ) →
    ∀ (n : ℕ), 0 < n → (∀ i ∈ S, n ≤ Fintype.card (X i)) →
    ∀ (ε : ℝ), 0 < ε →
      ((GSBiased S ε Z).card : ℝ) / ((GSImage S Z).card : ℝ) ≤
        Real.exp ((Fintype.card (∀ i : {i // i ∈ S}, X i.1) : ℝ) *
          (-δ * ε ^ 2 + (2 : ℝ) ^ (S.card + 2) * (n : ℝ) ^ (-(1 : ℝ) / (2 : ℝ) ^ S.card)))

lemma cosh_le_exp_half_sq (t : ℝ) (ht : 0 ≤ t) :
    Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  have hsinh : ∀ x : ℝ, 0 ≤ x → Real.sinh x ≤ x * Real.cosh x := by
    intro x hx
    let h : ℝ → ℝ := fun u => u * Real.cosh u - Real.sinh u
    have hderiv : ∀ u : ℝ, HasDerivAt h (u * Real.sinh u) u := by
      intro u
      have h1 : HasDerivAt (fun u : ℝ => u * Real.cosh u) (1 * Real.cosh u + u * Real.sinh u) u :=
        (hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)
      have h2 := h1.sub (Real.hasDerivAt_sinh u)
      convert h2 using 1; ring
    have hmono : MonotoneOn h (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun u _ => (hderiv u).continuousAt.continuousWithinAt
      · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [(hderiv u).deriv]
        have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
        exact mul_nonneg hu0 (Real.sinh_nonneg_iff.mpr hu0)
    have h0 : h 0 ≤ h x := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
    simp only [h, zero_mul, Real.sinh_zero, sub_self] at h0
    linarith
  let f : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 / 2)) * Real.cosh u
  have hfderiv : ∀ u : ℝ, HasDerivAt f (Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u)) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2 / 2)) (-u) u := by
      have := ((hasDerivAt_pow 2 u).div_const 2).neg
      convert this using 1; ring
    have h2 := (h1.exp).mul (Real.hasDerivAt_cosh u)
    convert h2 using 1; ring
  have hanti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun u _ => (hfderiv u).continuousAt.continuousWithinAt
    · exact fun u _ => (hfderiv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hfderiv u).deriv]
      have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hsinh u hu0))
  have hle : f t ≤ f 0 := hanti (Set.mem_Ici.mpr (le_refl 0)) ht ht
  simp only [f, sq, zero_mul, zero_div, neg_zero, Real.exp_zero, Real.cosh_zero, mul_one] at hle
  rw [← sq] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (t ^ 2 / 2)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

lemma hoeffding_zmod2 {α : Type*} [Fintype α] [DecidableEq α] (ε : ℝ) (hε : 0 ≤ ε) :
    ((Finset.univ.filter (fun F : α → ZMod 2 =>
      ((0.5 : ℝ) + ε) * (Fintype.card α : ℝ) <
        ((Finset.univ.filter (fun x : α => F x = 1)).card : ℝ))).card : ℝ) ≤
      (2 : ℝ) ^ (Fintype.card α) * Real.exp (-2 * ε ^ 2 * (Fintype.card α : ℝ)) := by
  let t : ℝ := 2 * ε
  have ht : 0 ≤ t := by positivity
  let S := Finset.univ.filter (fun F : α → ZMod 2 =>
    ((0.5 : ℝ) + ε) * (Fintype.card α : ℝ) <
      ((Finset.univ.filter (fun x : α => F x = 1)).card : ℝ))
  let w (F : α → ZMod 2) : ℝ :=
    ∏ x : α, Real.exp (if F x = 1 then t else -t)
  have hw_eq : ∀ F : α → ZMod 2,
      w F = Real.exp (t * (2 * ((Finset.univ.filter (fun x : α => F x = 1)).card : ℝ) -
        (Fintype.card α : ℝ))) := by
    intro F
    unfold w
    rw [← Real.exp_sum]
    congr 1
    have hsum : ∑ x : α, (if F x = 1 then t else -t) =
        ∑ x ∈ Finset.univ.filter (fun x : α => F x = 1), t +
        ∑ x ∈ Finset.univ.filter (fun x : α => ¬ F x = 1), (-t) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : α => F x = 1)]
      congr 1
      · apply Finset.sum_congr rfl; intro x hx; simp [(Finset.mem_filter.mp hx).2]
      · apply Finset.sum_congr rfl; intro x hx; simp [(Finset.mem_filter.mp hx).2]
    rw [hsum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcomp : (Finset.univ.filter (fun x : α => ¬ F x = 1)).card +
        (Finset.univ.filter (fun x : α => F x = 1)).card = Fintype.card α := by
      have h1 := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset α))
        (p := fun x : α => F x = 1) (f := fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h1
      omega
    have hcompR : ((Finset.univ.filter (fun x : α => ¬ F x = 1)).card : ℝ) =
        (Fintype.card α : ℝ) - ((Finset.univ.filter (fun x : α => F x = 1)).card : ℝ) := by
      have : ((Finset.univ.filter (fun x : α => ¬ F x = 1)).card : ℝ) +
          ((Finset.univ.filter (fun x : α => F x = 1)).card : ℝ) = (Fintype.card α : ℝ) := by
        exact_mod_cast hcomp
      linarith
    rw [hcompR]
    ring
  have hsum_w : ∑ F : α → ZMod 2, w F = (2 * Real.cosh t) ^ (Fintype.card α) := by
    have hpi : ∑ F : α → ZMod 2, ∏ x : α, Real.exp (if F x = 1 then t else -t) =
        ∏ _x : α, ∑ c : ZMod 2, Real.exp (if c = 1 then t else -t) :=
      (Fintype.prod_sum (fun (_ : α) (c : ZMod 2) => Real.exp (if c = 1 then t else -t))).symm
    dsimp only [w]
    rw [hpi]
    have htwo : ∑ c : ZMod 2, Real.exp (if c = 1 then t else -t) = 2 * Real.cosh t := by
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      have hsum2 : ∑ c : ZMod 2, Real.exp (if c = 1 then t else -t) =
          Real.exp (if (0 : ZMod 2) = 1 then t else -t) +
          Real.exp (if (1 : ZMod 2) = 1 then t else -t) := by
        rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
      rw [hsum2, if_neg (by decide : (0 : ZMod 2) ≠ 1), if_pos rfl, Real.cosh_eq]
      ring
    simp [htwo]
  have hmarkov : (S.card : ℝ) * Real.exp (4 * ε ^ 2 * (Fintype.card α : ℝ)) ≤
      ∑ F : α → ZMod 2, w F := by
    calc (S.card : ℝ) * Real.exp (4 * ε ^ 2 * (Fintype.card α : ℝ))
        = ∑ _F ∈ S, Real.exp (4 * ε ^ 2 * (Fintype.card α : ℝ)) := by simp
      _ ≤ ∑ F ∈ S, w F := by
          apply Finset.sum_le_sum
          intro F hF
          rw [hw_eq F]
          apply Real.exp_le_exp.mpr
          have hgt := (Finset.mem_filter.mp hF).2
          dsimp only [t]
          nlinarith
      _ ≤ ∑ F : α → ZMod 2, w F :=
          Finset.sum_le_univ_sum_of_nonneg (fun F => Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))
  have hbound : (2 * Real.cosh t) ^ (Fintype.card α) ≤
      (2 : ℝ) ^ (Fintype.card α) * Real.exp (2 * ε ^ 2 * (Fintype.card α : ℝ)) := by
    calc (2 * Real.cosh t) ^ (Fintype.card α)
        ≤ (2 * Real.exp (t ^ 2 / 2)) ^ (Fintype.card α) :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq t ht) (by norm_num)) _
      _ = (2 : ℝ) ^ (Fintype.card α) * (Real.exp (t ^ 2 / 2)) ^ (Fintype.card α) := mul_pow _ _ _
      _ = (2 : ℝ) ^ (Fintype.card α) * Real.exp (2 * ε ^ 2 * (Fintype.card α : ℝ)) := by
          rw [← Real.exp_nat_mul]
          congr 2; dsimp only [t]; ring
  rw [hsum_w] at hmarkov
  have hcomb := hmarkov.trans hbound
  have hexp_pos : 0 < Real.exp (4 * ε ^ 2 * (Fintype.card α : ℝ)) := Real.exp_pos _
  have hdiv := (le_div_iff₀ hexp_pos).mpr hcomb
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 2
  ring

lemma card_xHatEmpty_eq {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {S : Finset (Fin d)} (xb : XBar X S) :
    (xHatEmpty xb).card = ∏ i ∈ S, (if xb.1.1 i = xb.1.2 i then 1 else 2) := by
  have hprod : xHatEmpty xb = Fintype.piFinset (fun i : Fin d => ({xb.1.1 i, xb.1.2 i} : Finset (X i))) := by
    ext x
    simp [xHatEmpty, Fintype.mem_piFinset]
  rw [hprod, Fintype.card_piFinset]
  have h1 : ∀ i : Fin d, ({xb.1.1 i, xb.1.2 i} : Finset (X i)).card =
      if xb.1.1 i = xb.1.2 i then 1 else 2 := by
    intro i
    by_cases h : xb.1.1 i = xb.1.2 i
    · rw [if_pos h, h]; simp
    · rw [if_neg h, Finset.card_pair h]
  simp_rw [h1]
  symm
  rw [← Finset.prod_subset (Finset.subset_univ S)]
  intro i _ hiS
  rw [if_pos (xb.2 i hiS)]

lemma card_xHatEmpty_eq_two_pow_iff {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {S : Finset (Fin d)} (xb : XBar X S) :
    (xHatEmpty xb).card = 2 ^ S.card ↔ ∀ i ∈ S, xb.1.1 i ≠ xb.1.2 i := by
  rw [card_xHatEmpty_eq]
  constructor
  · intro h i hi heq
    have hle : (∏ j ∈ S, if xb.1.1 j = xb.1.2 j then 1 else 2) < 2 ^ S.card := by
      rw [← Finset.mul_prod_erase S _ hi, if_pos heq, one_mul]
      have hsub : (∏ j ∈ S.erase i, if xb.1.1 j = xb.1.2 j then 1 else 2) ≤ ∏ _j ∈ S.erase i, 2 :=
        Finset.prod_le_prod' (fun j _ => by split_ifs <;> omega)
      rw [Finset.prod_const, Finset.card_erase_of_mem hi] at hsub
      have hlt : 2 ^ (S.card - 1) < 2 ^ S.card :=
        Nat.pow_lt_pow_right (by norm_num) (by have := Finset.card_pos.mpr ⟨i, hi⟩; omega)
      exact lt_of_le_of_lt hsub hlt
    omega
  · intro h
    trans ∏ _i ∈ S, 2
    · apply Finset.prod_congr rfl; intro i hi; rw [if_neg (h i hi)]
    · simp

lemma diffMap_linear {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset (Fin d)) (Z : Finset (∀ i, X i)) (F G : {x // x ∈ Z} → ZMod 2) :
    diffMap S Z (F + G) = diffMap S Z F + diffMap S Z G := by
  funext xb
  simp only [diffMap, Pi.add_apply]
  split_ifs with h
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ Z <;> simp [extZero, hx]
  · simp

lemma diffMap_add_const_one {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset (Fin d)) (hS : 1 ≤ S.card) (Z : Finset (∀ i, X i)) (F : {x // x ∈ Z} → ZMod 2) :
    diffMap S Z (fun x => F x + 1) = diffMap S Z F := by
  funext xb
  simp only [diffMap]
  split_ifs with h
  · have hsum : ∑ x ∈ xHatEmpty xb.1, extZero (fun y => F y + 1) x =
        (∑ x ∈ xHatEmpty xb.1, extZero F x) + ∑ _x ∈ xHatEmpty xb.1, (1 : ZMod 2) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      have hxZ : x ∈ Z := xb.2 hx
      simp [extZero, hxZ]
    rw [hsum, Finset.sum_const, h, nsmul_eq_mul, mul_one]
    have heven : ((2 ^ S.card : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      have : (2 : ZMod 2) = 0 := by decide
      rw [this, zero_pow (by omega)]
    rw [heven, add_zero]
  · rfl

lemma cube_free_card_le {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    [∀ i, DecidableEq (X i)] (S : Finset (Fin d)) (hS : 2 ≤ S.card)
    (n : ℕ) (hn : 0 < n) (hX : ∀ i ∈ S, n ≤ Fintype.card (X i))
    (pt : ∀ i : {i // i ∉ S}, X i.1)
    (Z' : Finset (∀ i, X i))
    (hZ'pt : ∀ z ∈ Z', ∀ i : {i // i ∉ S}, z i.1 = pt i)
    (hfree : ∀ xb : XBar X S, (xHatEmpty xb).card = 2 ^ S.card → ¬ xHatEmpty xb ⊆ Z') :
    (Z'.card : ℝ) ≤ (Fintype.card (∀ i : {i // i ∈ S}, X i.1) : ℝ) *
      (2 : ℝ) ^ (S.card + 2) * (n : ℝ) ^ (-(1 : ℝ) / (2 : ℝ) ^ S.card) := by
  set δ' : ℝ := (2 : ℝ) ^ (S.card + 2) * (n : ℝ) ^ (-(1 : ℝ) / (2 : ℝ) ^ S.card)
  set M : ℝ := (Fintype.card (∀ i : {i // i ∈ S}, X i.1) : ℝ)
  have hM_ge : (Z'.card : ℝ) ≤ M := by
    have hnat : Z'.card ≤ Fintype.card (∀ i : {i // i ∈ S}, X i.1) := by
      rw [← Finset.card_univ]
      refine Finset.card_le_card_of_injOn (fun z => fun i : {i // i ∈ S} => z i.1)
        (fun _ _ => Finset.mem_univ _) ?_
      intro z₁ hz₁ z₂ hz₂ hEq
      funext i
      by_cases hi : i ∈ S
      · exact congrFun hEq ⟨i, hi⟩
      · exact (hZ'pt z₁ hz₁ ⟨i, hi⟩).trans (hZ'pt z₂ hz₂ ⟨i, hi⟩).symm
    dsimp only [M]
    exact_mod_cast hnat
  by_cases hδ1 : 1 ≤ δ'
  · calc (Z'.card : ℝ) ≤ M := hM_ge
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * δ' := mul_le_mul_of_nonneg_left hδ1 (Nat.cast_nonneg _)
      _ = M * (2 : ℝ) ^ (S.card + 2) * (n : ℝ) ^ (-(1 : ℝ) / (2 : ℝ) ^ S.card) := by
          dsimp only [δ']; ring
  · push_neg at hδ1
    by_contra hgt
    push_neg at hgt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hδ'_pos : 0 < δ' := by positivity
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S.card := by positivity
    have hn_ge2 : 2 ≤ n := by
      by_contra hlt2
      have hn1 : n = 1 := by omega
      subst hn1
      simp only [δ', Nat.cast_one, Real.one_rpow, mul_one] at hδ1
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (S.card + 2) := one_le_pow₀ (by norm_num)
      linarith
    -- Check subgrid_count_ind condition for d' = S.card, r = 2, δ = δ'
    let eS : Fin S.card ≃ {i // i ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let XS : Fin S.card → Type := fun k => X (eS k).1
    let castXS : ∀ (i : Fin d) (hi : i ∈ S), XS (eS.symm ⟨i, hi⟩) → X i :=
      fun i hi v => cast (congrArg X (congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi⟩))) v
    have hcastXS_heq : ∀ (i : Fin d) (hi : i ∈ S) (v : XS (eS.symm ⟨i, hi⟩)),
        HEq (castXS i hi v) v := fun i hi v => cast_heq _ v
    have hcastXS_apply : ∀ (y : ∀ k, XS k) (k : Fin S.card),
        castXS (eS k).1 (eS k).2 (y (eS.symm ⟨(eS k).1, (eS k).2⟩)) = y k := by
      intro y k
      apply eq_of_heq
      refine (hcastXS_heq _ _ _).trans ?_
      have hk : eS.symm ⟨(eS k).1, (eS k).2⟩ = k := eS.symm_apply_apply k
      rw [hk]
    have hcastXS_z : ∀ (z : ∀ i, X i) (i : Fin d) (hi : i ∈ S),
        castXS i hi (z (eS (eS.symm ⟨i, hi⟩)).1) = z i := by
      intro z i hi
      apply eq_of_heq
      refine (hcastXS_heq _ _ _).trans ?_
      have h1 : (eS (eS.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi⟩)
      have h2 : ∀ (j : Fin d), j = i → HEq (z j) (z i) := fun j hj => by subst hj; exact HEq.rfl
      exact h2 _ h1
    have hcastXS_inj : ∀ (i : Fin d) (hi : i ∈ S) (v₁ v₂ : XS (eS.symm ⟨i, hi⟩)),
        castXS i hi v₁ = castXS i hi v₂ → v₁ = v₂ := by
      intro i hi v₁ v₂ hEq
      apply eq_of_heq
      exact (hcastXS_heq i hi v₁).symm.trans ((heq_of_eq hEq).trans (hcastXS_heq i hi v₂))
    let YS : Finset (∀ k : Fin S.card, XS k) :=
      Finset.univ.filter (fun y =>
        (fun i : Fin d => if hi : i ∈ S then castXS i hi (y (eS.symm ⟨i, hi⟩)) else pt ⟨i, hi⟩) ∈ Z')
    have hYS_card : YS.card = Z'.card := by
      refine Finset.card_bij
        (fun y _ => fun i : Fin d => if hi : i ∈ S then castXS i hi (y (eS.symm ⟨i, hi⟩)) else pt ⟨i, hi⟩) ?_ ?_ ?_
      · intro y hy; exact (Finset.mem_filter.mp hy).2
      · intro y₁ _ y₂ _ hEq
        funext k
        have h := congrFun hEq (eS k).1
        simp only [(eS k).2, dif_pos] at h
        rwa [hcastXS_apply y₁ k, hcastXS_apply y₂ k] at h
      · intro z hz
        refine ⟨fun k => z (eS k).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · convert hz using 1
          funext i
          by_cases hi : i ∈ S
          · simp only [dif_pos hi]; exact hcastXS_z z i hi
          · simp [hi, hZ'pt z hz ⟨i, hi⟩]
        · funext i
          by_cases hi : i ∈ S
          · simp only [dif_pos hi]; exact hcastXS_z z i hi
          · simp [hi, hZ'pt z hz ⟨i, hi⟩]
    have hXS_card_eq : Fintype.card (∀ k : Fin S.card, XS k) =
        Fintype.card (∀ i : {i // i ∈ S}, X i.1) :=
      Fintype.card_congr (Equiv.piCongrLeft' (fun i : {i // i ∈ S} => X i.1) eS.symm).symm
    have hYS_dens : δ' * (Fintype.card (∀ k : Fin S.card, XS k) : ℝ) ≤ (YS.card : ℝ) := by
      rw [hYS_card, hXS_card_eq]
      dsimp only [δ', M] at hgt ⊢
      linarith
    obtain ⟨X', hX'card, hY'dens⟩ := exists_subbox_of_density n hn XS
      (fun k => hX (eS k).1 (eS k).2) YS δ' hYS_dens
    let Y' : Finset (∀ k : Fin S.card, {v : XS k // v ∈ X' k}) :=
      Finset.univ.filter (fun y => (fun k => (y k).1) ∈ YS)
    have hY'eq : Y'.card = (YS.filter (fun y => ∀ k, y k ∈ X' k)).card := by
      refine Finset.card_bij (fun y _ => fun k => (y k).1) ?_ ?_ ?_
      · intro y hy; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, fun k => (y k).2⟩
      · intro y₁ _ y₂ _ hEq; funext k; exact Subtype.ext (congrFun hEq k)
      · intro y hy
        have hf := Finset.mem_filter.mp hy
        exact ⟨fun k => ⟨y k, hf.2 k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1⟩, rfl⟩
    rw [← hY'eq] at hY'dens
    have hcond : 1 ≤ ((2 : ℝ) ^ (-(S.card + 1 : ℤ)) * δ') ^ (2 * 2 ^ (S.card - 1)) *
        (n : ℝ) / (2 : ℝ) := by
      have hsimp : (2 : ℝ) ^ (-(S.card + 1 : ℤ)) * δ' =
          2 * (n : ℝ) ^ (-(1 : ℝ) / (2 : ℝ) ^ S.card) := by
        dsimp only [δ']
        have hS1 : -(S.card + 1 : ℤ) = -((S.card + 1 : ℕ) : ℤ) := by push_cast; rfl
        rw [hS1, zpow_neg, zpow_natCast, ← mul_assoc, pow_succ]
        field_simp
        rw [pow_add]
      rw [hsimp]
      have hexp : 2 * 2 ^ (S.card - 1) = 2 ^ S.card := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ S.card)]
      rw [hexp, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
      have hprod1 : -(1 : ℝ) / (2 : ℝ) ^ S.card * ((2 ^ S.card : ℕ) : ℝ) = -1 := by
        push_cast
        field_simp [h2S_pos.ne']
      rw [hprod1, Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one]
      have h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ S.card) := by
        have : 2 ≤ 2 ^ (2 ^ S.card) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (2 ^ S.card) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)
        exact_mod_cast this
      linarith
    have hcount := subgrid_count_ind S.card (by omega) δ' hδ'_pos n 2 (le_refl 2) hn_ge2 hcond
      (fun k => {v : XS k // v ∈ X' k}) (fun k => by rw [Fintype.card_coe, hX'card k]) Y' hY'dens
    have hpos : (0 : ℝ) < ((subgridSet 2 Y').card : ℝ) := lt_of_lt_of_le (by positivity) hcount
    obtain ⟨Zsub, hZsub⟩ := Finset.card_pos.mp (by exact_mod_cast hpos : 0 < (subgridSet 2 Y').card)
    have hZsubp := (Finset.mem_filter.mp hZsub).2
    -- Each Zsub k has cardinality 2, so extract two distinct elements
    have hpair : ∀ k : Fin S.card, ∃ u v : XS k, u ≠ v ∧
        ∀ w : XS k, (w = u ∨ w = v) → ∃ hw : w ∈ X' k, (⟨w, hw⟩ : {v : XS k // v ∈ X' k}) ∈ Zsub k := by
      intro k
      obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp (hZsubp.1 k)
      refine ⟨a.1, b.1, fun h => hab (Subtype.ext h), fun w hw => ?_⟩
      rcases hw with rfl | rfl
      · exact ⟨a.2, by rw [hEq]; exact Finset.mem_insert_self a {b}⟩
      · exact ⟨b.2, by rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
    choose u v huv hmem using hpair
    let xb : XBar X S :=
      ⟨(fun i => if hi : i ∈ S then castXS i hi (u (eS.symm ⟨i, hi⟩)) else pt ⟨i, hi⟩,
        fun i => if hi : i ∈ S then castXS i hi (v (eS.symm ⟨i, hi⟩)) else pt ⟨i, hi⟩),
       fun i hi => by simp [hi]⟩
    have hcard_xb : (xHatEmpty xb).card = 2 ^ S.card := by
      rw [card_xHatEmpty_eq_two_pow_iff]
      intro i hi hEq
      simp only [xb, dif_pos hi] at hEq
      exact huv (eS.symm ⟨i, hi⟩) (hcastXS_inj i hi _ _ hEq)
    apply hfree xb hcard_xb
    intro x hx
    have hxp := (Finset.mem_filter.mp hx).2
    have hmem_k : ∀ k : Fin S.card, ∃ hw : x (eS k).1 ∈ X' k,
        (⟨x (eS k).1, hw⟩ : {v : XS k // v ∈ X' k}) ∈ Zsub k := fun k => by
      have hk := hxp (eS k).1
      simp only [xb, (eS k).2, dif_pos] at hk
      rw [hcastXS_apply u k, hcastXS_apply v k] at hk
      exact hmem k (x (eS k).1) hk
    choose hwx hZmem using hmem_k
    have hyY' := hZsubp.2 (fun k => ⟨x (eS k).1, hwx k⟩) hZmem
    have hyYS := (Finset.mem_filter.mp hyY').2
    have hzZ' := (Finset.mem_filter.mp hyYS).2
    convert hzZ' using 1
    funext i
    by_cases hi : i ∈ S
    · simp only [dif_pos hi]; exact (hcastXS_z x i hi).symm
    · simp only [dif_neg hi]
      have h1 := hxp i
      simp only [xb, dif_neg hi, or_self] at h1
      exact h1

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem prove_claim_4 : claim_4 := by
  intro d X _ _ _ S hS Z ⟨pt, hZne, hZpt⟩ δ hδ hZdens n hn hX ε hε
  -- Step 1: Upper bound on |GSBiased S ε Z| via Hoeffding + symmetry F ↦ F + 1
  have hbiased_le : ((GSBiased S ε Z).card : ℝ) ≤
      (2 : ℝ) ^ Z.card * Real.exp (-2 * ε ^ 2 * (Z.card : ℝ)) := by
    let Upper : Finset ({x // x ∈ Z} → ZMod 2) :=
      Finset.univ.filter (fun F =>
        ((0.5 : ℝ) + ε) * (Z.card : ℝ) < ((Finset.univ.filter (fun x => F x = 1)).card : ℝ))
    have hsub : GSBiased S ε Z ⊆ Upper.image (diffMap S Z) := by
      intro g hg
      rw [mem_GSBiased_iff] at hg
      obtain ⟨F, hF, rfl⟩ := hg
      rcases hF with hgt | hlt
      · exact Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, rfl⟩
      · refine Finset.mem_image.mpr ⟨fun x => F x + 1, ?_, diffMap_add_const_one S (by omega) Z F⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hcomp : (Finset.univ.filter (fun x : {x // x ∈ Z} => F x + 1 = 1)).card +
            (Finset.univ.filter (fun x : {x // x ∈ Z} => F x = 1)).card = Z.card := by
          have h1 : Finset.univ.filter (fun x : {x // x ∈ Z} => F x + 1 = 1) =
              Finset.univ.filter (fun x : {x // x ∈ Z} => ¬ F x = 1) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases zmod2_cases (F x) with hv | hv <;> rw [hv] <;> decide
          rw [h1]
          have h2 := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset {x // x ∈ Z}))
            (p := fun x => F x = 1) (f := fun _ => (1 : ℕ))
          simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_coe] at h2
          omega
        have hcompR : ((Finset.univ.filter (fun x : {x // x ∈ Z} => F x + 1 = 1)).card : ℝ) +
            ((Finset.univ.filter (fun x : {x // x ∈ Z} => F x = 1)).card : ℝ) = (Z.card : ℝ) := by
          exact_mod_cast hcomp
        linarith
    have hcard_le : (GSBiased S ε Z).card ≤ Upper.card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    have hhoef := hoeffding_zmod2 (α := {x // x ∈ Z}) ε hε.le
    rw [Fintype.card_coe] at hhoef
    exact (by exact_mod_cast hcard_le : ((GSBiased S ε Z).card : ℝ) ≤ (Upper.card : ℝ)).trans hhoef
  -- Step 2: Lower bound on |GSImage S Z| via maximal cube-free subset Z' ⊆ Z
  let freeFams : Finset (Finset (∀ i, X i)) :=
    Z.powerset.filter (fun Z' => ∀ xb : XBar X S, (xHatEmpty xb).card = 2 ^ S.card → ¬ xHatEmpty xb ⊆ Z')
  have hfree_ne : freeFams.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro xb hcard hsub
    rw [Finset.subset_empty] at hsub
    rw [hsub, Finset.card_empty] at hcard
    have : 0 < 2 ^ S.card := Nat.two_pow_pos _
    omega
  obtain ⟨Z', hZ'mem, hZ'max⟩ := Finset.exists_max_image freeFams Finset.card hfree_ne
  have hZ'sub : Z' ⊆ Z := Finset.mem_powerset.mp (Finset.mem_filter.mp hZ'mem).1
  have hZ'free := (Finset.mem_filter.mp hZ'mem).2
  -- Kernel of diffMap S Z has size at most 2 ^ Z'.card
  let kerD : Finset ({x // x ∈ Z} → ZMod 2) :=
    Finset.univ.filter (fun F => diffMap S Z F = 0)
  have hker_le : kerD.card ≤ 2 ^ Z'.card := by
    have hres_inj : Set.InjOn (fun (F : {x // x ∈ Z} → ZMod 2) (x : {x // x ∈ Z'}) => F ⟨x.1, hZ'sub x.2⟩)
        (kerD : Set ({x // x ∈ Z} → ZMod 2)) := by
      intro F₁ hF₁ F₂ hF₂ hEq
      have hdiff_ker : diffMap S Z (F₁ - F₂) = 0 := by
        have hsub_eq : F₁ - F₂ = F₁ + F₂ := by
          funext x; change F₁ x - F₂ x = F₁ x + F₂ x
          rcases zmod2_cases (F₁ x) with h1 | h1 <;> rcases zmod2_cases (F₂ x) with h2 | h2 <;>
            rw [h1, h2] <;> decide
        rw [hsub_eq, diffMap_linear, (Finset.mem_filter.mp hF₁).2, (Finset.mem_filter.mp hF₂).2, add_zero]
      have hzero : ∀ x : {x // x ∈ Z}, (F₁ - F₂) x = 0 := by
        intro x
        by_cases hxZ' : x.1 ∈ Z'
        · have h := congrFun hEq ⟨x.1, hxZ'⟩
          dsimp only at h
          change F₁ x - F₂ x = 0
          rw [h, sub_self]
        · have hnotfree : insert x.1 Z' ∉ freeFams := by
            intro hmem
            have hle := hZ'max (insert x.1 Z') hmem
            rw [Finset.card_insert_of_notMem hxZ'] at hle
            omega
          have hsub_ins : insert x.1 Z' ⊆ Z := Finset.insert_subset x.2 hZ'sub
          simp only [freeFams, Finset.mem_filter, Finset.mem_powerset, hsub_ins, true_and,
            not_forall, Classical.not_not] at hnotfree
          obtain ⟨xb, hcard_xb, hxb_sub⟩ := hnotfree
          have hx_in : x.1 ∈ xHatEmpty xb := by
            by_contra hnot
            apply hZ'free xb hcard_xb
            intro y hy
            rcases Finset.mem_insert.mp (hxb_sub hy) with rfl | hyZ'
            · exact absurd hy hnot
            · exact hyZ'
          have hxb_Z : xHatEmpty xb ⊆ Z := hxb_sub.trans hsub_ins
          have hsum0 := congrFun hdiff_ker ⟨xb, hxb_Z⟩
          simp only [diffMap, if_pos hcard_xb, Pi.zero_apply] at hsum0
          rw [← Finset.add_sum_erase _ _ hx_in] at hsum0
          have hrest0 : ∑ y ∈ (xHatEmpty xb).erase x.1, extZero (F₁ - F₂) y = 0 := by
            apply Finset.sum_eq_zero
            intro y hy
            have hyne : y ≠ x.1 := (Finset.mem_erase.mp hy).1
            have hyZ' : y ∈ Z' := by
              rcases Finset.mem_insert.mp (hxb_sub (Finset.mem_of_mem_erase hy)) with rfl | hyZ'
              · exact absurd rfl hyne
              · exact hyZ'
            have hyZ : y ∈ Z := hZ'sub hyZ'
            have h := congrFun hEq ⟨y, hyZ'⟩
            simp only [extZero, dif_pos hyZ, Pi.sub_apply]
            exact sub_eq_zero.mpr h
          rw [hrest0, add_zero] at hsum0
          simpa [extZero, dif_pos x.2] using hsum0
      funext x
      exact sub_eq_zero.mp (hzero x)
    have hle := Finset.card_le_card_of_injOn
      (fun (F : {x // x ∈ Z} → ZMod 2) (x : {x // x ∈ Z'}) => F ⟨x.1, hZ'sub x.2⟩)
      (fun _ _ => Finset.mem_univ _) hres_inj
    simpa [Fintype.card_fun, ZMod.card, Fintype.card_coe] using hle
  -- Size of image * size of kernel = 2 ^ Z.card
  have himg_mul_ker : (GSImage S Z).card * kerD.card = 2 ^ Z.card := by
    have htot : (Finset.univ : Finset ({x // x ∈ Z} → ZMod 2)).card = 2 ^ Z.card := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe]
    have hpart : (Finset.univ : Finset ({x // x ∈ Z} → ZMod 2)) =
        (GSImage S Z).biUnion (fun g => Finset.univ.filter (fun F => diffMap S Z F = g)) := by
      ext F
      simp [GSImage]
    symm
    rw [← htot, hpart, Finset.card_biUnion]
    · rw [← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro g hg
      obtain ⟨F₀, _, rfl⟩ := Finset.mem_image.mp hg
      refine Finset.card_bij (fun F _ => F + F₀) ?_ ?_ ?_
      · intro F hF
        rw [Finset.mem_filter] at hF ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [diffMap_linear, hF.2]
        funext xb; change diffMap S Z F₀ xb + diffMap S Z F₀ xb = 0
        rcases zmod2_cases (diffMap S Z F₀ xb) with hv | hv <;> rw [hv] <;> decide
      · intro F₁ _ F₂ _ hEq
        have h := congrArg (· + F₀) hEq
        have hadd2 : ∀ G : {x // x ∈ Z} → ZMod 2, G + F₀ + F₀ = G := fun G => by
          funext x; change G x + F₀ x + F₀ x = G x
          rcases zmod2_cases (G x) with h1 | h1 <;> rcases zmod2_cases (F₀ x) with h2 | h2 <;>
            rw [h1, h2] <;> decide
        simpa [hadd2] using h
      · intro H hH
        refine ⟨H + F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [diffMap_linear, (Finset.mem_filter.mp hH).2, zero_add]
        · funext x; change H x + F₀ x + F₀ x = H x
          rcases zmod2_cases (H x) with h1 | h1 <;> rcases zmod2_cases (F₀ x) with h2 | h2 <;>
            rw [h1, h2] <;> decide
    · intro g₁ _ g₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro F h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Actually simpler: prove himg_mul_ker without nested card_biUnion
  have himg_ge : (2 : ℝ) ^ Z.card / (2 : ℝ) ^ Z'.card ≤ ((GSImage S Z).card : ℝ) := by
    have hker_pos : 0 < kerD.card := Finset.card_pos.mpr
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by funext xb; simp [diffMap, extZero]⟩⟩
    have h1 : (2 : ℝ) ^ Z.card = ((GSImage S Z).card : ℝ) * (kerD.card : ℝ) := by
      exact_mod_cast himg_mul_ker.symm
    have h2 : (kerD.card : ℝ) ≤ (2 : ℝ) ^ Z'.card := by exact_mod_cast hker_le
    rw [div_le_iff₀ (by positivity), h1]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have himg_pos : (0 : ℝ) < ((GSImage S Z).card : ℝ) :=
    lt_of_lt_of_le (by positivity) himg_ge
  have hZ'card_le := cube_free_card_le S hS n hn hX pt Z'
    (fun z hz => hZpt z (hZ'sub hz)) hZ'free
  -- Combine Step 1 and Step 2
  have hratio : ((GSBiased S ε Z).card : ℝ) / ((GSImage S Z).card : ℝ) ≤
      (2 : ℝ) ^ Z'.card * Real.exp (-2 * ε ^ 2 * (Z.card : ℝ)) := by
    rw [div_le_iff₀ himg_pos]
    calc ((GSBiased S ε Z).card : ℝ)
        ≤ (2 : ℝ) ^ Z.card * Real.exp (-2 * ε ^ 2 * (Z.card : ℝ)) := hbiased_le
      _ = ((2 : ℝ) ^ Z'.card * Real.exp (-2 * ε ^ 2 * (Z.card : ℝ))) *
            ((2 : ℝ) ^ Z.card / (2 : ℝ) ^ Z'.card) := by
          field_simp
      _ ≤ ((2 : ℝ) ^ Z'.card * Real.exp (-2 * ε ^ 2 * (Z.card : ℝ))) *
            ((GSImage S Z).card : ℝ) :=
          mul_le_mul_of_nonneg_left himg_ge (by positivity)
  refine hratio.trans ?_
  have h2pow_eq : (2 : ℝ) ^ Z'.card = Real.exp ((Z'.card : ℝ) * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  rw [h2pow_eq, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h1 : (Z'.card : ℝ) * Real.log 2 ≤ (Z'.card : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) Z'.card]
  have h2 : -2 * ε ^ 2 * (Z.card : ℝ) ≤
      -(Fintype.card (∀ i : {i // i ∈ S}, X i.1) : ℝ) * (δ * ε ^ 2) := by
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    have hmul := mul_le_mul_of_nonneg_left hZdens hε2
    nlinarith
  linarith

-- Definitions for Proposition 4.4 (prop:staff)

def projS {d : ℕ} {X : Fin d → Type} {S : Finset (Fin d)}
    (xb : XBar X S) : ∀ i : {i // i ∈ S}, X i.1 × X i.1 :=
  fun i => (xb.1.1 i.1, xb.1.2 i.1)

def diffMapFull {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset (Fin d))
    (H : (∀ i : {i // i ∈ S}, X i.1) → ZMod 2)
    (xb : ∀ i : {i // i ∈ S}, X i.1 × X i.1) : ZMod 2 :=
  if ∀ i : {i // i ∈ S}, (xb i).1 ≠ (xb i).2 then
    ∑ b : {i // i ∈ S} → Bool, H (fun i => if b i then (xb i).2 else (xb i).1)
  else 0

def GSFull {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset (Fin d)) :
    Finset ((∀ i : {i // i ∈ S}, X i.1 × X i.1) → ZMod 2) :=
  Finset.univ.image (diffMapFull S)

def IsStaffBad {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset (Fin d)) (a : ℕ) (ε : ℝ)
    (g : (∀ i : {i // i ∈ S}, X i.1 × X i.1) → ZMod 2) : Prop :=
  g ∈ GSFull S ∧
  ∃ (Z : Finset (∀ i, X i)) (F : {x // x ∈ Z} → ZMod 2) (ars : AddResSystem X)
    (ZbarS : Finset (XBar X S)),
    (∃ pt : (∀ i : {i // i ∉ S}, X i.1), Z.Nonempty ∧
      ∀ z ∈ Z, ∀ i : {i // i ∉ S}, z i.1 = pt i) ∧
    (∀ T : Finset (Fin d), T ⊆ S →
      letI := ars.instFin; Fintype.card (ars.A T) ≤ a) ∧
    (∀ xb ∈ ZbarS, ∃ hsub : xHatEmpty xb ⊆ Z, diffMap S Z F ⟨xb, hsub⟩ = g (projS xb)) ∧
    ((ZbarS : Set (XBar X S)) =
      {xb | ∀ T ⊂ S, (xHat T xb ∩ ars.Ycirc T).Nonempty}) ∧
    ((Z : Set (∀ i, X i)) = {x | toXBarEmpty x ∈ ars.Ycirc ∅}) ∧
    (((0.5 : ℝ) * (Z.card : ℝ) + ε * (Fintype.card (∀ i : {i // i ∈ S}, X i.1) : ℝ) <
      ((Finset.univ.filter (fun x : {x // x ∈ Z} => F x = 1)).card : ℝ)) ∨
     (((Finset.univ.filter (fun x : {x // x ∈ Z} => F x = 1)).card : ℝ) <
      (0.5 : ℝ) * (Z.card : ℝ) - ε * (Fintype.card (∀ i : {i // i ∈ S}, X i.1) : ℝ)))

noncomputable def GStaff {d : ℕ} (X : Fin d → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset (Fin d)) (a : ℕ) (ε : ℝ) :
    Finset ((∀ i : {i // i ∈ S}, X i.1 × X i.1) → ZMod 2) :=
  letI := Classical.decPred (IsStaffBad (X := X) S a ε)
  (GSFull S).filter (IsStaffBad S a ε)

/-- Proposition 4.4 (Uniform bound on biased functions over additive-restrictive systems). -/
def claim_5 : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ (d : ℕ) (X : Fin d → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
      [∀ i, DecidableEq (X i)] (S : Finset (Fin d)) (hS : 2 ≤ S.card)
      (a : ℕ) (ε : ℝ),
      2 ≤ a → 0 < ε → ε < (a : ℝ)⁻¹ →
      ∀ (n : ℕ), (∀ i ∈ S, n ≤ Fintype.card (X i)) →
        (∃ i ∈ S, Fintype.card (X i) = n) →
        A * (6 : ℝ) ^ S.card * Real.log ε⁻¹ ≤ Real.log (n : ℝ) →
        ((GStaff X S a ε).card : ℝ) / ((GSFull (X := X) S).card : ℝ) ≤
          Real.exp (-((Fintype.card (∀ i : {i // i ∈ S}, X i.1) : ℝ) *
            (n : ℝ) ^ (-(1 : ℝ) / 2)))

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma diffMapFull_eq_sum {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset (Fin d))
    (H : (∀ i : {i // i ∈ S}, X i.1) → ZMod 2)
    (xb : ∀ i : {i // i ∈ S}, X i.1 × X i.1) :
    diffMapFull S H xb =
      ∑ b : {i // i ∈ S} → Bool, H (fun i => if b i then (xb i).2 else (xb i).1) := by
  unfold diffMapFull
  split_ifs with hne
  · rfl
  · push_neg at hne
    obtain ⟨i₀, hi₀⟩ := hne
    symm
    let B0 : Finset ({i // i ∈ S} → Bool) := Finset.univ.filter (fun b => b i₀ = false)
    let B1 : Finset ({i // i ∈ S} → Bool) := Finset.univ.filter (fun b => b i₀ = true)
    have hsplit : (∑ b : {i // i ∈ S} → Bool, H (fun i => if b i then (xb i).2 else (xb i).1)) =
        (∑ b ∈ B0, H (fun i => if b i then (xb i).2 else (xb i).1)) +
        (∑ b ∈ B1, H (fun i => if b i then (xb i).2 else (xb i).1)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : {i // i ∈ S} → Bool => b i₀ = false)]
      congr 1
      apply Finset.sum_congr
      · ext b; simp [B1]
      · intro _ _; rfl
    have hbij : ∑ b ∈ B1, H (fun i => if b i then (xb i).2 else (xb i).1) =
        ∑ b ∈ B0, H (fun i => if b i then (xb i).2 else (xb i).1) := by
      refine Finset.sum_bij (fun b _ => Function.update b i₀ false) ?_ ?_ ?_ ?_
      · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · intro b₁ hb₁ b₂ hb₂ hEq
        funext i
        by_cases hi : i = i₀
        · subst hi; exact (Finset.mem_filter.mp hb₁).2.trans (Finset.mem_filter.mp hb₂).2.symm
        · have := congrFun hEq i; simpa [Function.update_of_ne hi] using this
      · intro b hb
        refine ⟨Function.update b i₀ true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [(Finset.mem_filter.mp hb).2]
        · simp [Function.update_of_ne hi]
      · intro b _
        congr 1
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [hi₀]
        · simp [Function.update_of_ne hi]
    rw [hsplit, hbij, zmod2_add_self]

lemma diffMapFull_cube_sum {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset (Fin d))
    (H : (∀ i : {i // i ∈ S}, X i.1) → ZMod 2)
    (y₀ : ∀ i : {i // i ∈ S}, X i.1)
    (xb : ∀ i : {i // i ∈ S}, X i.1 × X i.1) :
    ∑ b : {i // i ∈ S} → Bool,
      diffMapFull S H (fun i => (y₀ i, if b i then (xb i).2 else (xb i).1)) =
      diffMapFull S H xb := by
  simp_rw [diffMapFull_eq_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (fun _ : {i // i ∈ S} => true)]
  · apply Finset.sum_congr rfl; intro b _; simp
  · intro c _ hc
    have hex : ∃ i₀ : {i // i ∈ S}, c i₀ = false := by
      by_contra hall
      push_neg at hall
      apply hc
      funext i
      cases hci : c i
      · exact absurd hci (hall i)
      · rfl
    obtain ⟨i₀, hi₀⟩ := hex
    let B0 : Finset ({i // i ∈ S} → Bool) := Finset.univ.filter (fun b => b i₀ = false)
    let B1 : Finset ({i // i ∈ S} → Bool) := Finset.univ.filter (fun b => b i₀ = true)
    have hsplit : (∑ b : {i // i ∈ S} → Bool,
          H (fun i => if c i then (if b i then (xb i).2 else (xb i).1) else y₀ i)) =
        (∑ b ∈ B0, H (fun i => if c i then (if b i then (xb i).2 else (xb i).1) else y₀ i)) +
        (∑ b ∈ B1, H (fun i => if c i then (if b i then (xb i).2 else (xb i).1) else y₀ i)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : {i // i ∈ S} → Bool => b i₀ = false)]
      congr 1
      apply Finset.sum_congr
      · ext b; simp [B1]
      · intro _ _; rfl
    have hbij : ∑ b ∈ B1, H (fun i => if c i then (if b i then (xb i).2 else (xb i).1) else y₀ i) =
        ∑ b ∈ B0, H (fun i => if c i then (if b i then (xb i).2 else (xb i).1) else y₀ i) := by
      refine Finset.sum_bij (fun b _ => Function.update b i₀ false) ?_ ?_ ?_ ?_
      · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · intro b₁ hb₁ b₂ hb₂ hEq
        funext i
        by_cases hi : i = i₀
        · subst hi; exact (Finset.mem_filter.mp hb₁).2.trans (Finset.mem_filter.mp hb₂).2.symm
        · have := congrFun hEq i; simpa [Function.update_of_ne hi] using this
      · intro b hb
        refine ⟨Function.update b i₀ true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [(Finset.mem_filter.mp hb).2]
        · simp [Function.update_of_ne hi]
      · intro b _
        congr 1
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [hi₀]
        · simp [Function.update_of_ne hi]
    rw [hsplit, hbij, zmod2_add_self]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma diffMap_eq_diffMapFull {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset (Fin d)) (Z : Finset (∀ i, X i))
    (pt : ∀ i : {i // i ∉ S}, X i.1)
    (hZpt : ∀ z ∈ Z, ∀ i : {i // i ∉ S}, z i.1 = pt i)
    (F : {x // x ∈ Z} → ZMod 2)
    (xb : {xb : XBar X S // xHatEmpty xb ⊆ Z}) :
    diffMap S Z F xb =
      diffMapFull S (fun y => extZero F (fun i => if hi : i ∈ S then y ⟨i, hi⟩ else pt ⟨i, hi⟩))
        (projS xb.1) := by
  unfold diffMap diffMapFull
  have hiff : (xHatEmpty xb.1).card = 2 ^ S.card ↔
      ∀ i : {i // i ∈ S}, (projS xb.1 i).1 ≠ (projS xb.1 i).2 := by
    rw [card_xHatEmpty_eq_two_pow_iff]
    exact ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩
  by_cases h : (xHatEmpty xb.1).card = 2 ^ S.card
  · rw [if_pos h, if_pos (hiff.mp h)]
    have hpt_xb : ∀ i : {i // i ∉ S}, xb.1.1.1 i.1 = pt i := by
      intro i
      have hx0 : xb.1.1.1 ∈ xHatEmpty xb.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => Or.inl rfl⟩
      exact hZpt xb.1.1.1 (xb.2 hx0) i
    refine Finset.sum_bij (fun x _ => fun i : {i // i ∈ S} => decide (x i.1 = xb.1.1.2 i.1)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ hEq
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      funext i
      by_cases hi : i ∈ S
      · have hne := (card_xHatEmpty_eq_two_pow_iff xb.1).mp h i hi
        have hb := congrFun hEq ⟨i, hi⟩
        rcases h1 i with ha | ha <;> rcases h2 i with hb' | hb'
        · exact ha.trans hb'.symm
        · simp [ha, hb', hne] at hb
        · simp [ha, hb', hne] at hb
        · exact ha.trans hb'.symm
      · have h1' : x₁ i = pt ⟨i, hi⟩ := hZpt x₁ (xb.2 hx₁) ⟨i, hi⟩
        have h2' : x₂ i = pt ⟨i, hi⟩ := hZpt x₂ (xb.2 hx₂) ⟨i, hi⟩
        exact h1'.trans h2'.symm
    · intro b _
      let x : ∀ i, X i := fun i =>
        if hi : i ∈ S then (if b ⟨i, hi⟩ then xb.1.1.2 i else xb.1.1.1 i) else xb.1.1.1 i
      have hx : x ∈ xHatEmpty xb.1 := by
        rw [xHatEmpty, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => ?_⟩
        by_cases hi : i ∈ S
        · simp only [x, dif_pos hi]; cases b ⟨i, hi⟩ <;> simp
        · simp [x, hi]
      refine ⟨x, hx, ?_⟩
      funext i
      have hne := (card_xHatEmpty_eq_two_pow_iff xb.1).mp h i.1 i.2
      simp only [x, dif_pos i.2]
      cases b i <;> simp [hne]
    · intro x hx
      congr 1
      funext i
      by_cases hi : i ∈ S
      · have hne := (card_xHatEmpty_eq_two_pow_iff xb.1).mp h i hi
        have hx1 := (Finset.mem_filter.mp hx).2 i
        simp only [dif_pos hi, projS]
        rcases hx1 with ha | ha
        · simp [ha, hne]
        · simp [ha]
      · simp only [dif_neg hi]
        exact hZpt x (xb.2 hx) ⟨i, hi⟩
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

lemma gsfull_res_fiber_card {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset (Fin d)) (Z₀ : Finset (∀ i, X i))
    (pt : ∀ i : {i // i ∉ S}, X i.1)
    (hZ₀pt : ∀ z ∈ Z₀, ∀ i : {i // i ∉ S}, z i.1 = pt i)
    (B : Finset ({xb : XBar X S // xHatEmpty xb ⊆ Z₀} → ZMod 2))
    (hB : B ⊆ GSImage S Z₀) :
    let res : ((∀ i : {i // i ∈ S}, X i.1 × X i.1) → ZMod 2) →
        ({xb : XBar X S // xHatEmpty xb ⊆ Z₀} → ZMod 2) :=
      fun g xb => g (projS xb.1)
    ((GSFull (X := X) S).filter (fun g => res g ∈ B)).card * (GSImage S Z₀).card =
      B.card * (GSFull (X := X) S).card := by
  intro res
  have hres_add : ∀ g₁ g₂, res (g₁ + g₂) = res g₁ + res g₂ := fun _ _ => rfl
  have hfull_add : ∀ g₁ ∈ GSFull (X := X) S, ∀ g₂ ∈ GSFull (X := X) S, g₁ + g₂ ∈ GSFull (X := X) S := by
    intro g₁ hg₁ g₂ hg₂
    obtain ⟨H₁, _, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨H₂, _, rfl⟩ := Finset.mem_image.mp hg₂
    refine Finset.mem_image.mpr ⟨H₁ + H₂, Finset.mem_univ _, ?_⟩
    funext xb
    simp only [diffMapFull_eq_sum, Pi.add_apply, Finset.sum_add_distrib]
  have hres_mem : ∀ g ∈ GSFull (X := X) S, res g ∈ GSImage S Z₀ := by
    intro g hg
    obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp hg
    refine Finset.mem_image.mpr ⟨fun x => H (fun i => x.1 i.1), Finset.mem_univ _, ?_⟩
    funext xb
    rw [diffMap_eq_diffMapFull S Z₀ pt hZ₀pt]
    dsimp only [res]
    have hEqH : ∀ y : ∀ i : {i // i ∈ S}, X i.1,
        (fun i => if hi : i ∈ S then y ⟨i, hi⟩ else pt ⟨i, hi⟩) ∈ Z₀ →
        extZero (fun x : {x // x ∈ Z₀} => H (fun i => x.1 i.1))
          (fun i => if hi : i ∈ S then y ⟨i, hi⟩ else pt ⟨i, hi⟩) = H y := by
      intro y hy
      simp only [extZero, dif_pos hy]
      congr 1; funext i; simp [i.2]
    unfold diffMapFull
    split_ifs with hne
    · apply Finset.sum_congr rfl
      intro b _
      refine hEqH (fun i => if b i then (projS xb.1 i).2 else (projS xb.1 i).1) ?_
      apply xb.2
      rw [xHatEmpty, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i => ?_⟩
      by_cases hi : i ∈ S
      · simp only [dif_pos hi, projS]; cases b ⟨i, hi⟩ <;> simp
      · simp only [dif_neg hi]
        have hx0 : xb.1.1.1 ∈ xHatEmpty xb.1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => Or.inl rfl⟩
        left; exact (hZ₀pt _ (xb.2 hx0) ⟨i, hi⟩).symm
    · rfl
  have hres_surj : ∀ h ∈ GSImage S Z₀, ∃ g ∈ GSFull S, res g = h := by
    intro h hh
    obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hh
    let H : (∀ i : {i // i ∈ S}, X i.1) → ZMod 2 := fun y =>
      extZero F (fun i => if hi : i ∈ S then y ⟨i, hi⟩ else pt ⟨i, hi⟩)
    refine ⟨diffMapFull S H, Finset.mem_image_of_mem _ (Finset.mem_univ H), ?_⟩
    funext xb
    exact (diffMap_eq_diffMapFull S Z₀ pt hZ₀pt F xb).symm
  let K : Finset ((∀ i : {i // i ∈ S}, X i.1 × X i.1) → ZMod 2) :=
    (GSFull S).filter (fun g => res g = 0)
  have hfiber_eq : ∀ h ∈ GSImage S Z₀,
      ((GSFull S).filter (fun g => res g = h)).card = K.card := by
    intro h hh
    obtain ⟨g₀, hg₀, hg₀res⟩ := hres_surj h hh
    refine Finset.card_bij (fun g _ => g + g₀) ?_ ?_ ?_
    · intro g hg
      have hgp := Finset.mem_filter.mp hg
      refine Finset.mem_filter.mpr ⟨hfull_add g hgp.1 g₀ hg₀, ?_⟩
      rw [hres_add, hgp.2, hg₀res]
      funext xb; exact zmod2_add_self (h xb)
    · intro g₁ _ g₂ _ hEq
      have h1 := congrArg (· + g₀) hEq
      have h2 : ∀ g : (∀ i : {i // i ∈ S}, X i.1 × X i.1) → ZMod 2, g + g₀ + g₀ = g := fun g => by
        funext xb; change g xb + g₀ xb + g₀ xb = g xb
        rw [add_assoc, zmod2_add_self, add_zero]
      simpa [h2] using h1
    · intro k hk
      have hkp := Finset.mem_filter.mp hk
      refine ⟨k + g₀, Finset.mem_filter.mpr ⟨hfull_add k hkp.1 g₀ hg₀, ?_⟩, ?_⟩
      · rw [hres_add, hkp.2, hg₀res, zero_add]
      · funext xb; change k xb + g₀ xb + g₀ xb = k xb
        rw [add_assoc, zmod2_add_self, add_zero]
  have hsum_set : ∀ T : Finset ({xb : XBar X S // xHatEmpty xb ⊆ Z₀} → ZMod 2),
      T ⊆ GSImage S Z₀ →
      ((GSFull S).filter (fun g => res g ∈ T)).card = T.card * K.card := by
    intro T hT
    have hpart : (GSFull S).filter (fun g => res g ∈ T) =
        T.biUnion (fun h => (GSFull S).filter (fun g => res g = h)) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro ⟨hg, hres⟩; exact ⟨res g, hres, hg, rfl⟩
      · rintro ⟨h, hh, hg, rfl⟩; exact ⟨hg, hh⟩
    rw [hpart, Finset.card_biUnion]
    · trans ∑ _h ∈ T, K.card
      · apply Finset.sum_congr rfl; intro h hh; exact hfiber_eq h (hT hh)
      · simp
    · intro h₁ _ h₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g hg₁ hg₂
      exact hne ((Finset.mem_filter.mp hg₁).2.symm.trans (Finset.mem_filter.mp hg₂).2)
  have hBcard := hsum_set B hB
  have hFullcard := hsum_set (GSImage S Z₀) (Finset.Subset.refl _)
  have hFull_eq : (GSFull S).filter (fun g => res g ∈ GSImage S Z₀) = GSFull S := by
    ext g
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact hres_mem g
  rw [hFull_eq] at hFullcard
  rw [hBcard, hFullcard]
  ring

abbrev selectType (b0 b1 : Bool) (α : Type) : Type :=
  match b0, b1 with
  | true, _ => ZMod 2
  | false, true => α
  | false, false => ZMod 1

abbrev selectGrp (b0 b1 : Bool) (α : Type) [AddCommGroup α] : AddCommGroup (selectType b0 b1 α) :=
  match b0, b1 with
  | true, _ => inferInstance
  | false, true => inferInstance
  | false, false => inferInstance

abbrev selectFin (b0 b1 : Bool) (α : Type) [Fintype α] : Fintype (selectType b0 b1 α) :=
  match b0, b1 with
  | true, _ => inferInstance
  | false, true => inferInstance
  | false, false => inferInstance

lemma restrictARS_density {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    [∀ i, DecidableEq (X i)] (S : Finset (Fin d)) (hS : 2 ≤ S.card)
    (pt : ∀ i : {i // i ∉ S}, X i.1)
    (ars : AddResSystem X)
    (a : ℕ) (ha : 2 ≤ a)
    (hATle : ∀ T : Finset (Fin d), T ⊆ S → letI := ars.instFin; Fintype.card (ars.A T) ≤ a)
    (W : Finset (∀ i : {i // i ∈ S}, X i.1))
    (hW_Y0 : ∀ y ∈ W, toXBarEmpty (fun i => if hi : i ∈ S then y ⟨i, hi⟩ else pt ⟨i, hi⟩) ∈ ars.Ycirc ∅) :
    let XS := ∀ i : {i // i ∈ S}, X i.1
    let M : ℕ := Fintype.card XS
    let faceErase (i : {i // i ∈ S}) (y₀ : XS) (w : ∀ j : {j // j ∈ S.erase i.1}, X j.1) :
        XBar X (S.erase i.1) :=
      ⟨(fun k => if hk : k ∈ S then y₀ ⟨k, hk⟩ else pt ⟨k, hk⟩,
        fun k => if hk : k ∈ S.erase i.1 then w ⟨k, hk⟩ else
          if hkS : k ∈ S then y₀ ⟨k, hkS⟩ else pt ⟨k, hkS⟩),
       fun k hk => by simp [hk]⟩
    let cylOf (y₀ : XS) : ∀ i : {i // i ∈ S}, Finset (∀ j : {j // j ∈ S.erase i.1}, X j.1) :=
      fun i =>
        letI := Classical.decPred (fun w => faceErase i y₀ w ∈ ars.Ycirc (S.erase i.1))
        Finset.univ.filter (fun w => faceErase i y₀ w ∈ ars.Ycirc (S.erase i.1))
    let cylSet (C : ∀ i : {i // i ∈ S}, Finset (∀ j : {j // j ∈ S.erase i.1}, X j.1)) : Finset XS :=
      Finset.univ.filter (fun y : XS =>
        ∀ i : {i // i ∈ S}, (fun j : {j // j ∈ S.erase i.1} => y ⟨j.1, Finset.mem_of_mem_erase j.2⟩) ∈ C i)
    ((W.card : ℝ) / (M : ℝ)) ^ (2 ^ S.card) * (a : ℝ) ^ (-(3 ^ S.card : ℤ)) ≤
      (∑ y₀ ∈ W, ((cylSet (cylOf y₀) ∩ W).card : ℝ)) / ((M * M : ℕ) : ℝ) := by
  intro XS M faceErase cylOf cylSet
  letI := ars.instGrp
  letI := ars.instFin
  let Xsub (i : Fin d) : Type := {v : X i // ∀ hi : i ∉ S, v = pt ⟨i, hi⟩}
  haveI : ∀ i, Nonempty (Xsub i) := fun i => by
    by_cases hi : i ∈ S
    · exact ⟨⟨Classical.arbitrary (X i), fun h => absurd hi h⟩⟩
    · exact ⟨⟨pt ⟨i, hi⟩, fun _ => rfl⟩⟩
  let emb {U : Finset (Fin d)} (xb : XBar Xsub U) : XBar X U :=
    ⟨(fun i => (xb.1.1 i).1, fun i => (xb.1.2 i).1), fun i hi => congrArg Subtype.val (xb.2 i hi)⟩
  have hlift_xHat : ∀ {T U : Finset (Fin d)} (xb : XBar Xsub U) (zb : XBar X T),
      zb ∈ xHat T (emb xb) → ∃ yb : XBar Xsub T, emb yb = zb ∧ yb ∈ xHat T xb := by
    intro T U xb zb hzb
    have h1pt : ∀ i (hi : i ∉ S), zb.1.1 i = pt ⟨i, hi⟩ := by
      intro i hi
      by_cases hiT : i ∈ T
      · have h := (hzb.1 i hiT).1
        exact h.trans ((xb.1.1 i).2 hi)
      · rcases hzb.2 i hiT with h | h
        · exact h.trans ((xb.1.1 i).2 hi)
        · exact h.trans ((xb.1.2 i).2 hi)
    have h2pt : ∀ i (hi : i ∉ S), zb.1.2 i = pt ⟨i, hi⟩ := by
      intro i hi
      by_cases hiT : i ∈ T
      · have h := (hzb.1 i hiT).2
        exact h.trans ((xb.1.2 i).2 hi)
      · exact (zb.2 i hiT).symm.trans (h1pt i hi)
    let yb : XBar Xsub T :=
      ⟨(fun i => ⟨zb.1.1 i, h1pt i⟩, fun i => ⟨zb.1.2 i, h2pt i⟩),
       fun i hi => Subtype.ext (zb.2 i hi)⟩
    refine ⟨yb, Subtype.ext (Prod.ext rfl rfl), ?_⟩
    constructor
    · intro i hi
      exact ⟨Subtype.ext (hzb.1 i hi).1, Subtype.ext (hzb.1 i hi).2⟩
    · intro i hi
      rcases hzb.2 i hi with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
  let eXsub : (∀ i : Fin d, Xsub i) ≃ XS :=
    { toFun := fun x i => (x i.1).1
      invFun := fun y i =>
        if hi : i ∈ S then ⟨y ⟨i, hi⟩, fun h => absurd hi h⟩ else ⟨pt ⟨i, hi⟩, fun _ => rfl⟩
      left_inv := fun x => by
        funext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp only [dif_neg hi]; exact Subtype.ext ((x i).2 hi).symm
      right_inv := fun y => by funext i; simp [i.2] }
  let Ysub (U : Finset (Fin d)) : Set (XBar Xsub U) :=
    if U = ∅ then Set.univ
    else {xb | (U ⊆ S → emb xb ∈ ars.Y U) ∧
      (∀ yb ∈ xHat ∅ xb, eXsub yb.1.1 ∈ W) ∧
      (∀ T ⊂ U, T ≠ ∅ → T ⊆ S → ∀ yb ∈ xHat T xb, emb yb ∈ ars.Ycirc T)}
  let YcSub (U : Finset (Fin d)) : Set (XBar Xsub U) :=
    if U = ∅ then {xb | eXsub xb.1.1 ∈ W}
    else {xb | xb ∈ Ysub U ∧ (U ⊆ S → emb xb ∈ ars.Ycirc U)}
  have hY_eq : ∀ U : Finset (Fin d), U.Nonempty →
      Ysub U = {xb | ∀ T ⊂ U, xHat T xb ⊆ YcSub T} := by
    intro U hUne
    have hU0 : U ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hUne
    ext xb
    simp only [Ysub, if_neg hU0, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, hinW, hfaces⟩ T hTU yb hyb
      by_cases hT0 : T = ∅
      · subst hT0
        simp only [YcSub, ite_true, Set.mem_setOf_eq]
        exact hinW yb hyb
      · simp only [YcSub, if_neg hT0, Set.mem_setOf_eq]
        have hTcirc : T ⊆ S → emb yb ∈ ars.Ycirc T := fun hTS => hfaces T hTU hT0 hTS yb hyb
        refine ⟨?_, hTcirc⟩
        simp only [Ysub, if_neg hT0, Set.mem_setOf_eq]
        refine ⟨fun hTS => ars.hsub T (hTcirc hTS),
          fun zb hzb => hinW zb (xHat_trans (Finset.empty_subset T) hyb hzb),
          fun T' hT'T hT'0 hT'S zb hzb => hfaces T' (hT'T.trans hTU) hT'0 hT'S zb (xHat_trans hT'T.le hyb hzb)⟩
    · intro hall
      refine ⟨?_, ?_, ?_⟩
      · intro hUS
        rw [ars.hY U hUne]
        intro T hTU zb hzb
        obtain ⟨yb, rfl, hyb⟩ := hlift_xHat xb zb hzb
        have hmemT := hall T hTU hyb
        by_cases hT0 : T = ∅
        · subst hT0
          simp only [YcSub, ite_true, Set.mem_setOf_eq] at hmemT
          have hEq : emb yb = toXBarEmpty (fun i => if hi : i ∈ S then eXsub yb.1.1 ⟨i, hi⟩ else pt ⟨i, hi⟩) := by
            apply Subtype.ext; apply Prod.ext <;> funext i
            · by_cases hi : i ∈ S
              · simp [emb, toXBarEmpty, eXsub, hi]
              · simp only [emb, toXBarEmpty, dif_neg hi]; exact (yb.1.1 i).2 hi
            · by_cases hi : i ∈ S
              · simp only [emb, toXBarEmpty, eXsub, dif_pos hi]
                exact congrArg Subtype.val (yb.2 i (by simp)).symm
              · simp only [emb, toXBarEmpty, dif_neg hi]; exact (yb.1.2 i).2 hi
          rw [hEq]
          exact hW_Y0 (eXsub yb.1.1) hmemT
        · simp only [YcSub, if_neg hT0, Set.mem_setOf_eq] at hmemT
          exact hmemT.2 (hTU.1.trans hUS)
      · intro yb hyb
        have hmem0 := hall ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _, hU0.symm⟩) hyb
        simpa [YcSub] using hmem0
      · intro T hTU hT0 hTS yb hyb
        have hmemT := hall T hTU hyb
        simp only [YcSub, if_neg hT0, Set.mem_setOf_eq] at hmemT
        exact hmemT.2 hTS
  let selectF (U : Finset (Fin d)) (b0 b1 : Bool) (hb0 : decide (U = ∅) = b0) (hb1 : decide (U ⊆ S) = b1)
      (x : {xb // xb ∈ Ysub U}) : selectType b0 b1 (ars.A U) :=
    match b0, b1, hb0, hb1 with
    | true, _, _, _ =>
      letI := Classical.dec (eXsub x.1.1.1 ∈ W)
      if eXsub x.1.1.1 ∈ W then (0 : ZMod 2) else 1
    | false, true, hb0, hb1 =>
      have hU0 : U ≠ ∅ := of_decide_eq_false hb0
      have hUS : U ⊆ S := of_decide_eq_true hb1
      have hxY : emb x.1 ∈ ars.Y U := by
        have hx := x.2
        simp only [Ysub, if_neg hU0, Set.mem_setOf_eq] at hx
        exact hx.1 hUS
      ars.F U ⟨emb x.1, hxY⟩
    | false, false, _, _ => (0 : ZMod 1)
  have hker_sel : ∀ (U : Finset (Fin d)) (b0 b1 : Bool) (hb0 : decide (U = ∅) = b0)
      (hb1 : decide (U ⊆ S) = b1) (x : {xb // xb ∈ Ysub U}),
      (letI := selectGrp b0 b1 (ars.A U); x.1 ∈ YcSub U ↔ selectF U b0 b1 hb0 hb1 x = 0) := by
    intro U b0 b1 hb0 hb1 x
    cases b0 <;> cases b1
    · have hU0 : U ≠ ∅ := of_decide_eq_false hb0
      have hUS : ¬ U ⊆ S := of_decide_eq_false hb1
      dsimp only [selectF, selectGrp]
      simp only [YcSub, if_neg hU0, Set.mem_setOf_eq]
      exact ⟨fun _ => trivial, fun _ => ⟨x.2, fun h => absurd h hUS⟩⟩
    · have hU0 : U ≠ ∅ := of_decide_eq_false hb0
      have hUS : U ⊆ S := of_decide_eq_true hb1
      dsimp only [selectF, selectGrp]
      simp only [YcSub, if_neg hU0, Set.mem_setOf_eq]
      have hxY : emb x.1 ∈ ars.Y U := by
        have hx := x.2
        simp only [Ysub, if_neg hU0, Set.mem_setOf_eq] at hx
        exact hx.1 hUS
      rw [and_iff_right x.2, imp_iff_right hUS]
      exact ars.hker U ⟨emb x.1, hxY⟩
    · have hU0 : U = ∅ := of_decide_eq_true hb0
      dsimp only [selectF, selectGrp]
      simp only [YcSub, if_pos hU0, Set.mem_setOf_eq]
      split_ifs with hW
      · exact ⟨fun _ => rfl, fun _ => hW⟩
      · exact ⟨fun h => absurd h hW, fun h => absurd h (show (1 : ZMod 2) ≠ 0 by decide)⟩
    · have hU0 : U = ∅ := of_decide_eq_true hb0
      dsimp only [selectF, selectGrp]
      simp only [YcSub, if_pos hU0, Set.mem_setOf_eq]
      split_ifs with hW
      · exact ⟨fun _ => rfl, fun _ => hW⟩
      · exact ⟨fun h => absurd h hW, fun h => absurd h (show (1 : ZMod 2) ≠ 0 by decide)⟩
  have hadd_sel : ∀ (U : Finset (Fin d)) (k : Fin d) (hk : k ∈ U) (b0 b1 : Bool)
      (hb0 : decide (U = ∅) = b0) (hb1 : decide (U ⊆ S) = b1)
      (x₁ x₂ x₃ : {xb // xb ∈ Ysub U}) (p₁ p₂ p₃ : Xsub k),
      (∀ i, i ≠ k → x₁.1.1.1 i = x₂.1.1.1 i ∧ x₁.1.1.2 i = x₂.1.1.2 i ∧
                    x₂.1.1.1 i = x₃.1.1.1 i ∧ x₂.1.1.2 i = x₃.1.1.2 i) →
      x₁.1.1.1 k = p₁ → x₁.1.1.2 k = p₂ →
      x₂.1.1.1 k = p₂ → x₂.1.1.2 k = p₃ →
      x₃.1.1.1 k = p₁ → x₃.1.1.2 k = p₃ →
      (letI := selectGrp b0 b1 (ars.A U);
        selectF U b0 b1 hb0 hb1 x₁ + selectF U b0 b1 hb0 hb1 x₂ = selectF U b0 b1 hb0 hb1 x₃) := by
    intro U k hk b0 b1 hb0 hb1 x₁ x₂ x₃ p₁ p₂ p₃ hrest h11 h12 h21 h22 h31 h32
    cases b0 <;> cases b1
    · dsimp only [selectF, selectGrp]; exact add_zero 0
    · have hU0 : U ≠ ∅ := of_decide_eq_false hb0
      have hUS : U ⊆ S := of_decide_eq_true hb1
      dsimp only [selectF, selectGrp]
      have h1Y : emb x₁.1 ∈ ars.Y U := by
        have h := x₁.2; simp only [Ysub, if_neg hU0, Set.mem_setOf_eq] at h; exact h.1 hUS
      have h2Y : emb x₂.1 ∈ ars.Y U := by
        have h := x₂.2; simp only [Ysub, if_neg hU0, Set.mem_setOf_eq] at h; exact h.1 hUS
      have h3Y : emb x₃.1 ∈ ars.Y U := by
        have h := x₃.2; simp only [Ysub, if_neg hU0, Set.mem_setOf_eq] at h; exact h.1 hUS
      exact ars.hadd U k hk ⟨emb x₁.1, h1Y⟩ ⟨emb x₂.1, h2Y⟩ ⟨emb x₃.1, h3Y⟩ p₁.1 p₂.1 p₃.1
        (fun i hi => by
          rcases hrest i hi with ⟨a1, a2, a3, a4⟩
          exact ⟨congrArg Subtype.val a1, congrArg Subtype.val a2,
                 congrArg Subtype.val a3, congrArg Subtype.val a4⟩)
        (congrArg Subtype.val h11) (congrArg Subtype.val h12)
        (congrArg Subtype.val h21) (congrArg Subtype.val h22)
        (congrArg Subtype.val h31) (congrArg Subtype.val h32)
    · have hU0 : U = ∅ := of_decide_eq_true hb0
      subst hU0; exact absurd hk (Finset.notMem_empty k)
    · have hU0 : U = ∅ := of_decide_eq_true hb0
      subst hU0; exact absurd hk (Finset.notMem_empty k)
  let arsSub : AddResSystem Xsub :=
    { A := fun U => selectType (decide (U = ∅)) (decide (U ⊆ S)) (ars.A U)
      instGrp := fun U => selectGrp (decide (U = ∅)) (decide (U ⊆ S)) (ars.A U)
      instFin := fun U => selectFin (decide (U = ∅)) (decide (U ⊆ S)) (ars.A U)
      Y := Ysub
      Ycirc := YcSub
      F := fun U x => selectF U (decide (U = ∅)) (decide (U ⊆ S)) rfl rfl x
      hsub := fun U xb hxb => by
        by_cases hU : U = ∅
        · subst hU; simp [Ysub]
        · simp only [YcSub, if_neg hU, Set.mem_setOf_eq] at hxb; exact hxb.1
      hker := fun U x => hker_sel U (decide (U = ∅)) (decide (U ⊆ S)) rfl rfl x
      hY := hY_eq
      hadd := fun U k hk x₁ x₂ x₃ p₁ p₂ p₃ hrest h11 h12 h21 h22 h31 h32 =>
        hadd_sel U k hk (decide (U = ∅)) (decide (U ⊆ S)) rfl rfl x₁ x₂ x₃ p₁ p₂ p₃
          hrest h11 h12 h21 h22 h31 h32 }
  have hdens_all := prove_claim_2 d Xsub arsSub S
  letI := arsSub.instFin
  set maxAsub := Finset.univ.sup (fun U : Finset (Fin d) => Fintype.card (arsSub.A U))
  have hcard_sel : ∀ (U : Finset (Fin d)) (b0 b1 : Bool) (hb0 : decide (U = ∅) = b0)
      (hb1 : decide (U ⊆ S) = b1),
      (letI := selectFin b0 b1 (ars.A U); Fintype.card (selectType b0 b1 (ars.A U)) ≤ a) := by
    intro U b0 b1 hb0 hb1
    cases b0 <;> cases b1
    · change Fintype.card (ZMod 1) ≤ a; rw [ZMod.card]; omega
    · have hUS : U ⊆ S := of_decide_eq_true hb1
      exact hATle U hUS
    · change Fintype.card (ZMod 2) ≤ a; rw [ZMod.card]; exact ha
    · change Fintype.card (ZMod 2) ≤ a; rw [ZMod.card]; exact ha
  have hmaxA_le_a : maxAsub ≤ a := by
    apply Finset.sup_le
    intro U _
    exact hcard_sel U (decide (U = ∅)) (decide (U ⊆ S)) rfl rfl
  have hmaxA_pos : (0 : ℝ) < (maxAsub : ℝ) := by
    have h1 : 1 ≤ Fintype.card (arsSub.A ∅) := by
      have hb0 : decide ((∅ : Finset (Fin d)) = ∅) = true := rfl
      change 1 ≤ @Fintype.card (selectType true (decide (∅ ⊆ S)) (ars.A ∅))
        (selectFin true (decide (∅ ⊆ S)) (ars.A ∅))
      change 1 ≤ Fintype.card (ZMod 2)
      rw [ZMod.card]; omega
    have h2 : 1 ≤ maxAsub := h1.trans (Finset.le_sup (f := fun U : Finset (Fin d) =>
      Fintype.card (arsSub.A U)) (Finset.mem_univ ∅))
    exact_mod_cast (by omega : 0 < maxAsub)
  let eXBar0 : XBar Xsub ∅ ≃ XS :=
    { toFun := fun xb => eXsub xb.1.1
      invFun := fun y => ⟨(eXsub.symm y, eXsub.symm y), fun _ _ => rfl⟩
      left_inv := fun xb => by
        apply Subtype.ext; apply Prod.ext
        · exact eXsub.left_inv xb.1.1
        · funext i
          rw [← xb.2 i (by simp)]
          exact congrFun (eXsub.left_inv xb.1.1) i
      right_inv := fun y => eXsub.right_inv y }
  let eXBarS : XBar Xsub S ≃ XS × XS :=
    { toFun := fun xb => (eXsub xb.1.1, eXsub xb.1.2)
      invFun := fun p => ⟨(eXsub.symm p.1, eXsub.symm p.2), fun i hi => by simp [eXsub, hi]⟩
      left_inv := fun xb => Subtype.ext (Prod.ext (eXsub.left_inv xb.1.1) (eXsub.left_inv xb.1.2))
      right_inv := fun p => Prod.ext (eXsub.right_inv p.1) (eXsub.right_inv p.2) }
  have hXBar0_card : Fintype.card (XBar Xsub ∅) = M := Fintype.card_congr eXBar0
  have hXBarS_card : Fintype.card (XBar Xsub S) = M * M :=
    (Fintype.card_congr eXBarS).trans (Fintype.card_prod XS XS)
  have hY0_card : Nat.card (arsSub.Ycirc ∅) = W.card := by
    letI := Classical.decPred (fun xb : XBar Xsub ∅ => xb ∈ arsSub.Ycirc ∅)
    rw [nat_card_set_eq_finset_card]
    refine Finset.card_bij (fun xb _ => eXBar0 xb) ?_ ?_ ?_
    · intro xb hxb
      have h := (Finset.mem_filter.mp hxb).2
      dsimp only [arsSub, YcSub] at h
      simp only [ite_true, Set.mem_setOf_eq] at h
      exact h
    · intro xb₁ _ xb₂ _ hEq; exact eXBar0.injective hEq
    · intro y hy
      refine ⟨eXBar0.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eXBar0.apply_symm_apply y⟩
      change eXsub (eXBar0.symm y).1.1 ∈ W
      have hEq : eXsub (eXBar0.symm y).1.1 = y := eXBar0.apply_symm_apply y
      rwa [hEq]
  let pairs : Finset (XS × XS) := W.biUnion (fun y₀ => (cylSet (cylOf y₀) ∩ W).image (fun y => (y₀, y)))
  have hYS_le : Nat.card (arsSub.Ycirc S) ≤ pairs.card := by
    letI := Classical.decPred (fun xb : XBar Xsub S => xb ∈ arsSub.Ycirc S)
    rw [nat_card_set_eq_finset_card]
    refine Finset.card_le_card_of_injOn (fun xb => eXBarS xb) ?_ (fun _ _ _ _ h => eXBarS.injective h)
    intro xb hxb
    have hmem := (Finset.mem_filter.mp hxb).2
    have hS0 : S ≠ ∅ := by intro h; rw [h] at hS; simp at hS
    simp only [arsSub, YcSub, Ysub, if_neg hS0, Set.mem_setOf_eq] at hmem
    have hy₀W : eXsub xb.1.1 ∈ W := by
      have h := hmem.1.2.1 (faceOf xb ∅ (fun _ => false)) (faceOf_mem_xHat xb ∅ _)
      simpa [faceOf] using h
    have hyW : eXsub xb.1.2 ∈ W := by
      have h := hmem.1.2.1 (faceOf xb ∅ (fun _ => true)) (faceOf_mem_xHat xb ∅ _)
      simpa [faceOf] using h
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨eXsub xb.1.1, hy₀W, Finset.mem_image.mpr
      ⟨eXsub xb.1.2, Finset.mem_inter.mpr ⟨?_, hyW⟩, rfl⟩⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    dsimp only [cylOf]
    letI := Classical.decPred (fun w => faceErase i (eXsub xb.1.1) w ∈ ars.Ycirc (S.erase i.1))
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hTss : S.erase i.1 ⊂ S := Finset.erase_ssubset i.2
    have hT0 : S.erase i.1 ≠ ∅ := by
      intro h; have := congrArg Finset.card h
      rw [Finset.card_erase_of_mem i.2, Finset.card_empty] at this; omega
    have hface := hmem.1.2.2 (S.erase i.1) hTss hT0 (Finset.erase_subset _ _)
      (faceOf xb (S.erase i.1) (fun _ => false)) (faceOf_mem_xHat xb (S.erase i.1) _)
    have hfaceEq : faceErase i (eXsub xb.1.1)
        (fun j => eXsub xb.1.2 ⟨j.1, Finset.mem_of_mem_erase j.2⟩) =
        emb (faceOf xb (S.erase i.1) (fun _ => false)) := by
      apply Subtype.ext; apply Prod.ext <;> funext k
      · by_cases hkS : k ∈ S
        · simp [faceErase, emb, faceOf, eXsub, hkS]
        · simp only [faceErase, emb, faceOf, dif_neg hkS]
          have hkE : k ∉ S.erase i.1 := fun hm => hkS (Finset.mem_of_mem_erase hm)
          simp only [if_neg hkE]
          exact ((xb.1.1 k).2 hkS).symm
      · by_cases hkE : k ∈ S.erase i.1
        · have hkS : k ∈ S := Finset.mem_of_mem_erase hkE
          have hkne : k ≠ i.1 := (Finset.mem_erase.mp hkE).1
          simp [faceErase, emb, faceOf, eXsub, hkE, hkS, hkne]
        · by_cases hkS : k ∈ S
          · have hkeq : k = i.1 := by
              by_contra hne; exact hkE (Finset.mem_erase.mpr ⟨hne, hkS⟩)
            simp [faceErase, emb, faceOf, eXsub, hkE, hkS, hkeq]
          · simp only [faceErase, emb, faceOf, dif_neg hkE, dif_neg hkS, if_neg hkE]
            exact ((xb.1.1 k).2 hkS).symm
    rwa [hfaceEq]
  have hpairs_le : pairs.card ≤ ∑ y₀ ∈ W, (cylSet (cylOf y₀) ∩ W).card := by
    calc pairs.card ≤ ∑ y₀ ∈ W, ((cylSet (cylOf y₀) ∩ W).image (fun y => (y₀, y))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ y₀ ∈ W, (cylSet (cylOf y₀) ∩ W).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
  rw [hXBar0_card, hXBarS_card, hY0_card] at hdens_all
  have hhexpZ : -(3 ^ S.card : ℤ) = -((3 ^ S.card : ℕ) : ℤ) := by push_cast; rfl
  have hA_le : (a : ℝ) ^ (-(3 ^ S.card : ℤ)) ≤ (maxAsub : ℝ) ^ (-(3 ^ S.card : ℤ)) := by
    rw [hhexpZ, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hmaxA_pos _) (pow_le_pow_left₀ hmaxA_pos.le (by exact_mod_cast hmaxA_le_a) _)
  have h1 : ((W.card : ℝ) / (M : ℝ)) ^ (2 ^ S.card) * (a : ℝ) ^ (-(3 ^ S.card : ℤ)) ≤
      (Nat.card (arsSub.Ycirc S) : ℝ) / ((M * M : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hA_le (by positivity)).trans hdens_all
  have h2 : (Nat.card (arsSub.Ycirc S) : ℝ) ≤ ∑ y₀ ∈ W, ((cylSet (cylOf y₀) ∩ W).card : ℝ) := by
    exact_mod_cast (hYS_le.trans hpairs_le)
  exact h1.trans (div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _))

lemma staff_exp_bound (k n rmax : ℕ) (hk2 : 2 ≤ k) (hn_Rpos : (0 : ℝ) < (n : ℝ))
    (ε : ℝ) (hε : 0 < ε) (hεinv_gt2 : (2 : ℝ) < ε⁻¹)
    (hrmax_le : (rmax : ℝ) ≤ 2 * ε⁻¹ ^ (3 ^ (k + 1)))
    (hlogn : (200 : ℝ) * (6 : ℝ) ^ k * Real.log ε⁻¹ ≤ Real.log (n : ℝ)) :
    (2 : ℝ) * (rmax : ℝ) * (k : ℝ) / (n : ℝ) +
      (-(ε ^ (3 ^ (k + 1)) * (ε / 2) ^ 2) +
        (2 : ℝ) ^ (k + 2) * (n : ℝ) ^ (-(1 : ℝ) / (2 : ℝ) ^ k)) ≤
      -((n : ℝ) ^ (-(1 : ℝ) / 2)) := by
  set L : ℝ := Real.log ε⁻¹
  have hlog2_leL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hεinv_gt2.le
  have hL_pos : 0.69 < L := lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) hlog2_leL
  have hε_eq : ε = Real.exp (-L) := by
    dsimp only [L]; rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hε), inv_inv]
  have hmain_eq : ε ^ (3 ^ (k + 1)) * (ε / 2) ^ 2 = (1 / 4) * Real.exp (-((3 ^ (k + 1) + 2 : ℕ) : ℝ) * L) := by
    rw [hε_eq, div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4, div_eq_mul_inv, mul_comm (Real.exp _) ((4 : ℝ)⁻¹), ← mul_assoc,
      mul_comm (Real.exp _) ((4 : ℝ)⁻¹), mul_assoc, ← Real.exp_add]
    have hinv4 : (4 : ℝ)⁻¹ = 1 / 4 := by norm_num
    rw [hinv4]; congr 2; push_cast; ring
  have h3k_ge9 : (9 : ℝ) ≤ (3 : ℝ) ^ k := by
    have : 9 ≤ 3 ^ k := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
    exact_mod_cast this
  have hk_le_3k : (k : ℝ) ≤ (3 : ℝ) ^ k := by
    have : k ≤ 3 ^ k := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by norm_num) k)
    exact_mod_cast this
  have h6k_eq : (6 : ℝ) ^ k = (2 : ℝ) ^ k * (3 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have h2k_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
    exact_mod_cast this
  have h16_exp : (1 / 16 : ℝ) * Real.exp (-((3 ^ (k + 1) + 2 : ℕ) : ℝ) * L) =
      Real.exp (-4 * Real.log 2 - ((3 ^ (k + 1) + 2 : ℕ) : ℝ) * L) := by
    have h1 : (1 / 16 : ℝ) = Real.exp (-4 * Real.log 2) := by
      rw [neg_mul, Real.exp_neg, mul_comm (4 : ℝ), Real.exp_mul, Real.exp_log (by norm_num)]
      norm_num
    rw [h1, ← Real.exp_add]; congr 1; ring
  have h8_exp : (1 / 8 : ℝ) * Real.exp (-((3 ^ (k + 1) + 2 : ℕ) : ℝ) * L) =
      Real.exp (-3 * Real.log 2 - ((3 ^ (k + 1) + 2 : ℕ) : ℝ) * L) := by
    have h1 : (1 / 8 : ℝ) = Real.exp (-3 * Real.log 2) := by
      rw [neg_mul, Real.exp_neg, mul_comm (3 : ℝ), Real.exp_mul, Real.exp_log (by norm_num)]
      norm_num
    rw [h1, ← Real.exp_add]; congr 1; ring
  have hTermA : (2 : ℝ) ^ (k + 2) * (n : ℝ) ^ (-(1 : ℝ) / (2 : ℝ) ^ k) ≤
      (1 / 16) * Real.exp (-((3 ^ (k + 1) + 2 : ℕ) : ℝ) * L) := by
    have hLHS_exp : (2 : ℝ) ^ (k + 2) * (n : ℝ) ^ (-(1 : ℝ) / (2 : ℝ) ^ k) =
        Real.exp (((k + 2 : ℕ) : ℝ) * Real.log 2 - Real.log (n : ℝ) / (2 : ℝ) ^ k) := by
      have h1 : (2 : ℝ) ^ (k + 2) = Real.exp (((k + 2 : ℕ) : ℝ) * Real.log 2) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      rw [h1, Real.rpow_def_of_pos hn_Rpos, ← Real.exp_add]
      congr 1; ring
    rw [hLHS_exp, h16_exp]
    apply Real.exp_le_exp.mpr
    have hdiv : 200 * (3 : ℝ) ^ k * L ≤ Real.log (n : ℝ) / (2 : ℝ) ^ k := by
      rw [le_div_iff₀ (by positivity)]
      have : 200 * (3 : ℝ) ^ k * L * (2 : ℝ) ^ k = 200 * (6 : ℝ) ^ k * L := by rw [h6k_eq]; ring
      rw [this]; exact hlogn
    push_cast
    have h3succ : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by rw [pow_succ]; ring
    rw [h3succ]
    nlinarith [hlog2_leL, hL_pos, h3k_ge9, hk_le_3k]
  have hTermB : (2 : ℝ) * (rmax : ℝ) * (k : ℝ) / (n : ℝ) ≤
      (1 / 16) * Real.exp (-((3 ^ (k + 1) + 2 : ℕ) : ℝ) * L) := by
    have hrk_le : (2 : ℝ) * (rmax : ℝ) * (k : ℝ) ≤
        (4 : ℝ) * (k : ℝ) * Real.exp (((3 ^ (k + 1) : ℕ) : ℝ) * L) := by
      have hεinv : ε⁻¹ ^ (3 ^ (k + 1)) = Real.exp (((3 ^ (k + 1) : ℕ) : ℝ) * L) := by
        dsimp only [L]; rw [mul_comm, Real.exp_mul, Real.exp_log (inv_pos.mpr hε), Real.rpow_natCast]
      rw [← hεinv]
      have : (2 : ℝ) * (rmax : ℝ) ≤ 4 * ε⁻¹ ^ (3 ^ (k + 1)) := by linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hk_exp : (4 : ℝ) * (k : ℝ) ≤ Real.exp (((k + 2 : ℕ) : ℝ) * L) := by
      have h1 : (4 : ℝ) * (k : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
        have : 4 * k ≤ 2 ^ (k + 2) := by
          rw [pow_add, pow_two]; have := Nat.lt_two_pow_self (n := k); omega
        exact_mod_cast this
      have h2 : (2 : ℝ) ^ (k + 2) = Real.exp (((k + 2 : ℕ) : ℝ) * Real.log 2) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      rw [h2] at h1
      exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog2_leL (by positivity)))
    have hnum_le : (2 : ℝ) * (rmax : ℝ) * (k : ℝ) / (n : ℝ) ≤
        Real.exp (((k + 2 : ℕ) : ℝ) * L + ((3 ^ (k + 1) : ℕ) : ℝ) * L - Real.log (n : ℝ)) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log hn_Rpos]
      apply div_le_div_of_nonneg_right _ hn_Rpos.le
      exact hrk_le.trans (mul_le_mul_of_nonneg_right hk_exp (by positivity))
    refine hnum_le.trans ?_
    rw [h16_exp]
    apply Real.exp_le_exp.mpr
    push_cast
    have h3succ : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by rw [pow_succ]; ring
    have h6ge : 4 * (3 : ℝ) ^ k ≤ (6 : ℝ) ^ k := by rw [h6k_eq]; nlinarith
    rw [h3succ]
    nlinarith [hlogn, hlog2_leL, hL_pos, h3k_ge9, hk_le_3k, h6ge]
  have hTermC : (n : ℝ) ^ (-(1 : ℝ) / 2) ≤
      (1 / 8) * Real.exp (-((3 ^ (k + 1) + 2 : ℕ) : ℝ) * L) := by
    rw [Real.rpow_def_of_pos hn_Rpos, h8_exp]
    apply Real.exp_le_exp.mpr
    push_cast
    have h3succ : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by rw [pow_succ]; ring
    have h6ge : 4 * (3 : ℝ) ^ k ≤ (6 : ℝ) ^ k := by rw [h6k_eq]; nlinarith
    rw [h3succ]
    nlinarith [hlogn, hlog2_leL, hL_pos, h3k_ge9, h6ge]
  rw [hmain_eq]
  linarith

abbrev staffCylFam {d : ℕ} (X : Fin d → Type) (S : Finset (Fin d)) : Type :=
  ∀ i : {i // i ∈ S}, Finset (∀ j : {j // j ∈ S.erase i.1}, X j.1)

abbrev staffCylSet {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset (Fin d)) (C : staffCylFam X S) : Finset (∀ i : {i // i ∈ S}, X i.1) :=
  Finset.univ.filter (fun y =>
    ∀ i : {i // i ∈ S}, (fun j : {j // j ∈ S.erase i.1} => y ⟨j.1, Finset.mem_of_mem_erase j.2⟩) ∈ C i)

abbrev staffResidOf {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset (Fin d)) (j : ℕ) (Cs : Fin (j + 1) → staffCylFam X S) :
    Finset (∀ i : {i // i ∈ S}, X i.1) :=
  staffCylSet S (Cs (Fin.last j)) \
    ((Finset.univ.filter (fun t : Fin (j + 1) => t.1 < j)).biUnion (fun t => staffCylSet S (Cs t)))

abbrev staffLiftXS {d : ℕ} {X : Fin d → Type} (S : Finset (Fin d))
    (pt₀ : ∀ i : {i // i ∉ S}, X i.1) (y : ∀ i : {i // i ∈ S}, X i.1) : ∀ i : Fin d, X i :=
  fun i => if hi : i ∈ S then y ⟨i, hi⟩ else pt₀ ⟨i, hi⟩

abbrev staffLiftSet {d : ℕ} {X : Fin d → Type} [∀ i, DecidableEq (X i)] (S : Finset (Fin d))
    (pt₀ : ∀ i : {i // i ∉ S}, X i.1) (U : Finset (∀ i : {i // i ∈ S}, X i.1)) :
    Finset (∀ i : Fin d, X i) :=
  U.image (staffLiftXS S pt₀)

lemma staff_cover_lemma {d : ℕ} (X : Fin d → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    [∀ i, DecidableEq (X i)] (S : Finset (Fin d)) (hS : 2 ≤ S.card)
    (a : ℕ) (ε : ℝ) (ha : 2 ≤ a) (hε : 0 < ε) (hεa : ε < (a : ℝ)⁻¹)
    (pt₀ : ∀ i : {i // i ∉ S}, X i.1) :
    let M : ℕ := Fintype.card (∀ i : {i // i ∈ S}, X i.1)
    let rmax : ℕ := Nat.ceil (ε⁻¹ ^ (3 ^ (S.card + 1)))
    ∀ g ∈ GStaff X S a ε,
      ∃ (j : Fin rmax) (Cs : Fin (j.1 + 1) → staffCylFam X S),
        ε ^ (3 ^ (S.card + 1)) * (M : ℝ) ≤ ((staffResidOf S j.1 Cs).card : ℝ) ∧
        (fun xb : {xb : XBar X S // xHatEmpty xb ⊆ staffLiftSet S pt₀ (staffResidOf S j.1 Cs)} =>
          g (projS xb.1)) ∈ GSBiased S (ε / 2) (staffLiftSet S pt₀ (staffResidOf S j.1 Cs)) := by
  intro M rmax g hg
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hε_lt_half : ε < 1 / 2 := by
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hinv : (a : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) ha2
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Fintype.card_pos (α := ∀ i : {i // i ∈ S}, X i.1))
  let XS := ∀ i : {i // i ∈ S}, X i.1
  let CylFam := staffCylFam X S
  let cylSet := staffCylSet (X := X) S
  let residOf := staffResidOf (X := X) S
  let liftXS := staffLiftXS S pt₀
  let liftSet := staffLiftSet S pt₀
  have hlift_inj : Function.Injective liftXS := by
    intro y₁ y₂ hEq
    funext i
    have h := congrFun hEq i.1
    simpa [liftXS, staffLiftXS, i.2] using h
  have hlift_card : ∀ U : Finset XS, (liftSet U).card = U.card :=
    fun U => Finset.card_image_of_injective U hlift_inj
  have hlift_pt : ∀ U : Finset XS, ∀ z ∈ liftSet U, ∀ i : {i // i ∉ S}, z i.1 = pt₀ i := by
    intro U z hz i
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
    simp [liftXS, staffLiftXS, i.2]
  let resOf (U : Finset XS) (g : (∀ i : {i // i ∈ S}, X i.1 × X i.1) → ZMod 2) :
      {xb : XBar X S // xHatEmpty xb ⊆ liftSet U} → ZMod 2 :=
    fun xb => g (projS xb.1)
  show ∃ (j : Fin rmax) (Cs : Fin (j.1 + 1) → CylFam),
    ε ^ (3 ^ (S.card + 1)) * (M : ℝ) ≤ ((residOf j.1 Cs).card : ℝ) ∧
    resOf (residOf j.1 Cs) g ∈ GSBiased S (ε / 2) (liftSet (residOf j.1 Cs))
  exact (by
    have hbad : IsStaffBad S a ε g := by
      unfold GStaff at hg
      letI := Classical.decPred (IsStaffBad (X := X) S a ε)
      exact (Finset.mem_filter.mp hg).2
    rcases hbad with ⟨hgFull, Z, F, ars, ZbarS, ⟨pt, hZne, hZpt⟩, hATle, hdg, hZbarEq, hZEq, hFbias⟩
    letI := ars.instGrp
    letI := ars.instFin
    -- Project Z to XS
    let projPt (x : ∀ i : Fin d, X i) : XS := fun i => x i.1
    let unprojPt (y : XS) : ∀ i : Fin d, X i := fun i =>
      if hi : i ∈ S then y ⟨i, hi⟩ else pt ⟨i, hi⟩
    have hunproj_proj : ∀ x ∈ Z, unprojPt (projPt x) = x := by
      intro x hx; funext i
      by_cases hi : i ∈ S
      · simp [unprojPt, projPt, hi]
      · simp [unprojPt, hi, hZpt x hx ⟨i, hi⟩]
    have hproj_unproj : ∀ y : XS, projPt (unprojPt y) = y := by
      intro y; funext i; simp [projPt, unprojPt, i.2]
    let Z_S : Finset XS := Z.image projPt
    have hZS_card : Z_S.card = Z.card := by
      refine Finset.card_image_of_injOn ?_
      intro x₁ hx₁ x₂ hx₂ hEq
      rw [← hunproj_proj x₁ hx₁, ← hunproj_proj x₂ hx₂, hEq]
    -- For any y₀ ∈ Z_S, define the cylinder family C(y₀) coming from ars.Ycirc (S.erase i)
    let faceErase (i : {i // i ∈ S}) (y₀ : XS) (w : ∀ j : {j // j ∈ S.erase i.1}, X j.1) :
        XBar X (S.erase i.1) :=
      ⟨(fun k => if hk : k ∈ S then y₀ ⟨k, hk⟩ else pt ⟨k, hk⟩,
        fun k => if hk : k ∈ S.erase i.1 then w ⟨k, hk⟩ else
          if hkS : k ∈ S then y₀ ⟨k, hkS⟩ else pt ⟨k, hkS⟩),
       fun k hk => by simp [hk]⟩
    let cylOf (y₀ : XS) : CylFam := fun i =>
      letI := Classical.decPred (fun w => faceErase i y₀ w ∈ ars.Ycirc (S.erase i.1))
      Finset.univ.filter (fun w => faceErase i y₀ w ∈ ars.Ycirc (S.erase i.1))
    -- Key property 1: for any y₀ ∈ Z_S and y ∈ cylSet (cylOf y₀), the cube (y₀, y) lies in ZbarS!
    have hcyl_in_ZbarS : ∀ y₀ ∈ Z_S, ∀ y ∈ cylSet (cylOf y₀),
        (⟨(unprojPt y₀, unprojPt y), fun k hk => by simp [unprojPt, hk]⟩ : XBar X S) ∈ ZbarS := by
      intro y₀ hy₀ y hy
      have hx₀Z : unprojPt y₀ ∈ Z := by
        obtain ⟨x, hxZ, rfl⟩ := Finset.mem_image.mp hy₀
        rwa [hunproj_proj x hxZ]
      have hx₀Y0 : toXBarEmpty (unprojPt y₀) ∈ ars.Ycirc ∅ := by
        have hmem : unprojPt y₀ ∈ (Z : Set (∀ i, X i)) := hx₀Z
        rw [hZEq] at hmem
        exact hmem
      let xb : XBar X S := ⟨(unprojPt y₀, unprojPt y), fun k hk => by simp [unprojPt, hk]⟩
      change xb ∈ (ZbarS : Set (XBar X S))
      rw [hZbarEq]
      intro T hTS
      obtain ⟨i₀, hi₀S, hi₀T⟩ : ∃ i₀ ∈ S, i₀ ∉ T := Finset.exists_of_ssubset hTS
      let i : {i // i ∈ S} := ⟨i₀, hi₀S⟩
      have hyC : (fun j : {j // j ∈ S.erase i.1} => y ⟨j.1, Finset.mem_of_mem_erase j.2⟩) ∈ cylOf y₀ i :=
        (Finset.mem_filter.mp hy).2 i
      have hface_Ycirc : faceErase i y₀ (fun j => y ⟨j.1, Finset.mem_of_mem_erase j.2⟩) ∈
          ars.Ycirc (S.erase i.1) := by
        dsimp only [cylOf] at hyC
        letI := Classical.decPred (fun w => faceErase i y₀ w ∈ ars.Ycirc (S.erase i.1))
        exact (Finset.mem_filter.mp hyC).2
      have hface_xHat : faceErase i y₀ (fun j => y ⟨j.1, Finset.mem_of_mem_erase j.2⟩) ∈
          xHat (S.erase i.1) xb := by
        constructor
        · intro k hk
          have hkS : k ∈ S := Finset.mem_of_mem_erase hk
          simp [faceErase, xb, unprojPt, hk, hkS]
        · intro k hk
          left
          simp [faceErase, xb, unprojPt]
      by_cases hTeq : T = S.erase i.1
      · subst hTeq
        exact ⟨_, hface_xHat, hface_Ycirc⟩
      · have hTss : T ⊂ S.erase i.1 :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨fun k hk => Finset.mem_erase.mpr ⟨fun h => hi₀T (by change k = i₀ at h; rwa [← h]), hTS.1 hk⟩, hTeq⟩
        have hYmem : faceErase i y₀ (fun j => y ⟨j.1, Finset.mem_of_mem_erase j.2⟩) ∈
            ars.Y (S.erase i.1) := ars.hsub _ hface_Ycirc
        have hSerase_ne : (S.erase i.1).Nonempty := by
          have : 1 ≤ (S.erase i.1).card := by rw [Finset.card_erase_of_mem i.2]; omega
          exact Finset.card_pos.mp this
        rw [ars.hY (S.erase i.1) hSerase_ne] at hYmem
        let yb : XBar X T := faceOf (faceErase i y₀ (fun j => y ⟨j.1, Finset.mem_of_mem_erase j.2⟩)) T
          (fun _ => false)
        exact ⟨yb, xHat_trans hTss.le hface_xHat (faceOf_mem_xHat _ T _),
          hYmem T hTss (faceOf_mem_xHat _ T _)⟩
    -- Hence cylSet (cylOf y₀) ⊆ Z_S!
    have hcyl_sub_ZS : ∀ y₀ ∈ Z_S, cylSet (cylOf y₀) ⊆ Z_S := by
      intro y₀ hy₀ y hy
      have hzb := hcyl_in_ZbarS y₀ hy₀ y hy
      obtain ⟨hsub, _⟩ := hdg _ hzb
      have hy_mem : unprojPt y ∈ xHatEmpty
          (⟨(unprojPt y₀, unprojPt y), fun k hk => by simp [unprojPt, hk]⟩ : XBar X S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => Or.inr rfl⟩
      have hyZ : unprojPt y ∈ Z := hsub hy_mem
      rw [← hproj_unproj y]
      exact Finset.mem_image_of_mem projPt hyZ
    -- Key property 2: for any W ⊆ Z_S with (ε/2) * M < W.card, there exists y₀ ∈ W with
    -- (cylSet (cylOf y₀) ∩ W).card ≥ ε^(3^(|S|+1)) * M
    have hgreedy_step : ∀ W : Finset XS, W ⊆ Z_S → (ε / 2) * (M : ℝ) < (W.card : ℝ) →
        ∃ y₀ ∈ W, ε ^ (3 ^ (S.card + 1)) * (M : ℝ) ≤ ((cylSet (cylOf y₀) ∩ W).card : ℝ) := by
      intro W hWsub hWdens
      have hW_Y0 : ∀ y ∈ W, toXBarEmpty (fun i => if hi : i ∈ S then y ⟨i, hi⟩ else pt ⟨i, hi⟩) ∈ ars.Ycirc ∅ := by
        intro y hy
        obtain ⟨x, hxZ, hxEq⟩ := Finset.mem_image.mp (hWsub hy)
        have hxEq2 : (fun i => if hi : i ∈ S then y ⟨i, hi⟩ else pt ⟨i, hi⟩) = x := by
          funext i
          by_cases hi : i ∈ S
          · simp only [dif_pos hi]; exact (congrFun hxEq ⟨i, hi⟩).symm
          · simp only [dif_neg hi]; exact (hZpt x hxZ ⟨i, hi⟩).symm
        rw [hxEq2]
        have hxSet : x ∈ (Z : Set (∀ i, X i)) := hxZ
        rw [hZEq] at hxSet
        exact hxSet
      have hdens_res := restrictARS_density S hS pt ars a ha hATle W hW_Y0
      have hdens_bound : ε ^ (3 ^ (S.card + 1)) ≤
          ((W.card : ℝ) / (M : ℝ)) ^ (2 ^ S.card) * (a : ℝ) ^ (-(3 ^ S.card : ℤ)) := by
        have hWdiv : ε / 2 ≤ (W.card : ℝ) / (M : ℝ) := (le_div_iff₀ hM_pos).mpr hWdens.le
        have h1 : (ε / 2) ^ (2 ^ S.card) ≤ ((W.card : ℝ) / (M : ℝ)) ^ (2 ^ S.card) :=
          pow_le_pow_left₀ (by positivity) hWdiv _
        have hε3_le : ε ^ 3 ≤ (ε / 2) * (a : ℝ)⁻¹ := by
          have : ε < 1 / 2 := hε_lt_half
          have h1' : ε ^ 2 ≤ ε / 2 := by nlinarith
          have h2' : ε ≤ (a : ℝ)⁻¹ := hεa.le
          calc ε ^ 3 = ε ^ 2 * ε := by ring
            _ ≤ (ε / 2) * (a : ℝ)⁻¹ := mul_le_mul h1' h2' hε.le (by positivity)
        have hpow1 : (ε ^ 3) ^ (3 ^ S.card) ≤ ((ε / 2) * (a : ℝ)⁻¹) ^ (3 ^ S.card) :=
          pow_le_pow_left₀ (by positivity) hε3_le _
        rw [← pow_mul, mul_comm 3, ← pow_succ, mul_pow, inv_pow] at hpow1
        have hε2_le1 : ε / 2 ≤ 1 := by linarith
        have hpow2 : (ε / 2) ^ (3 ^ S.card) ≤ (ε / 2) ^ (2 ^ S.card) :=
          pow_le_pow_of_le_one (by positivity) hε2_le1 (Nat.pow_le_pow_left (by norm_num) S.card)
        have hexpZ : -(3 ^ S.card : ℤ) = -((3 ^ S.card : ℕ) : ℤ) := by push_cast; rfl
        rw [hexpZ, zpow_neg, zpow_natCast]
        exact hpow1.trans (mul_le_mul_of_nonneg_right (hpow2.trans h1) (by positivity))
      have hsum_ge : ε ^ (3 ^ (S.card + 1)) * (M : ℝ) * (M : ℝ) ≤
          ∑ y₀ ∈ W, ((cylSet (cylOf y₀) ∩ W).card : ℝ) := by
        have h1 := hdens_bound.trans hdens_res
        have hM2_pos : (0 : ℝ) < ((M * M : ℕ) : ℝ) := by push_cast; positivity
        have h2 := (le_div_iff₀ hM2_pos).mp h1
        push_cast at h2
        linarith
      have hW_ne : W.Nonempty := Finset.card_pos.mp (by
        have : (0 : ℝ) < (W.card : ℝ) := lt_of_le_of_lt (by positivity) hWdens
        exact_mod_cast this)
      have hW_leM : (W.card : ℝ) ≤ (M : ℝ) := by
        have : W.card ≤ M := Finset.card_le_univ W
        exact_mod_cast this
      by_contra hnone
      push_neg at hnone
      have hlt : ∑ y₀ ∈ W, ((cylSet (cylOf y₀) ∩ W).card : ℝ) <
          ∑ _y₀ ∈ W, (ε ^ (3 ^ (S.card + 1)) * (M : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hW_ne hnone
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have hle2 : (W.card : ℝ) * (ε ^ (3 ^ (S.card + 1)) * (M : ℝ)) ≤
          (M : ℝ) * (ε ^ (3 ^ (S.card + 1)) * (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hW_leM (by positivity)
      linarith
    -- Greedy extraction loop: build disjoint pieces Z'_0, ..., Z'_{r-1} until remainder ≤ (ε/2)*M
    have hbuild : ∀ (k : ℕ), ∃ (r : ℕ) (ys : Fin r → XS),
        r ≤ k ∧
        (∀ t : Fin r, ys t ∈ Z_S) ∧
        (∀ t : Fin r, ε ^ (3 ^ (S.card + 1)) * (M : ℝ) ≤
          ((cylSet (cylOf (ys t)) \
            ((Finset.univ.filter (fun u : Fin r => u.1 < t.1)).biUnion
              (fun u => cylSet (cylOf (ys u))))).card : ℝ)) ∧
        (r = k ∨ ((Z_S \ (Finset.univ.biUnion (fun t : Fin r => cylSet (cylOf (ys t))))).card : ℝ) ≤
          (ε / 2) * (M : ℝ)) := by
      intro k
      induction k with
      | zero =>
        exact ⟨0, Fin.elim0, le_refl 0, fun t => Fin.elim0 t, fun t => Fin.elim0 t, Or.inl rfl⟩
      | succ k ih =>
        obtain ⟨r, ys, hrk, hysZ, hysCard, hstop⟩ := ih
        rcases hstop with hr_eq | hdone
        · subst r
          set W := Z_S \ (Finset.univ.biUnion (fun t : Fin k => cylSet (cylOf (ys t))))
          by_cases hWle : (W.card : ℝ) ≤ (ε / 2) * (M : ℝ)
          · exact ⟨k, ys, Nat.le_succ k, hysZ, hysCard, Or.inr hWle⟩
          · push_neg at hWle
            obtain ⟨y_new, hy_newW, hy_newCard⟩ := hgreedy_step W Finset.sdiff_subset hWle
            let ys' : Fin (k + 1) → XS := Fin.snoc ys y_new
            refine ⟨k + 1, ys', le_refl _, ?_, ?_, Or.inl rfl⟩
            · intro t
              refine Fin.lastCases ?_ ?_ t
              · simpa [ys'] using (Finset.mem_sdiff.mp hy_newW).1
              · intro i; simpa [ys'] using hysZ i
            · intro t
              refine Fin.lastCases ?_ ?_ t
              · have hsub : cylSet (cylOf y_new) ∩ W ⊆
                    cylSet (cylOf (ys' (Fin.last k))) \
                      ((Finset.univ.filter (fun u : Fin (k + 1) => u.1 < (Fin.last k).1)).biUnion
                        (fun u => cylSet (cylOf (ys' u)))) := by
                  intro y hy
                  have h1 := Finset.mem_inter.mp hy
                  have hWmem := Finset.mem_sdiff.mp h1.2
                  rw [Finset.mem_sdiff]
                  refine ⟨by simpa [ys'] using h1.1, ?_⟩
                  intro hbi
                  obtain ⟨u, huF, hyu⟩ := Finset.mem_biUnion.mp hbi
                  have hult : u.1 < k := (Finset.mem_filter.mp huF).2
                  apply hWmem.2
                  rw [Finset.mem_biUnion]
                  refine ⟨⟨u.1, hult⟩, Finset.mem_univ _, ?_⟩
                  have hEq : ys' u = ys ⟨u.1, hult⟩ := by
                    have hsnoc : ys' (Fin.castSucc ⟨u.1, hult⟩) = ys ⟨u.1, hult⟩ := by
                      dsimp only [ys']; exact Fin.snoc_castSucc _ _ _
                    have hu : u = Fin.castSucc ⟨u.1, hult⟩ := Fin.ext rfl
                    rw [← hsnoc]; exact congrArg ys' hu
                  rwa [← hEq]
                exact hy_newCard.trans (by exact_mod_cast Finset.card_le_card hsub)
              · intro i
                have hEqSet : cylSet (cylOf (ys' i.castSucc)) \
                    ((Finset.univ.filter (fun u : Fin (k + 1) => u.1 < i.castSucc.1)).biUnion
                      (fun u => cylSet (cylOf (ys' u)))) =
                    cylSet (cylOf (ys i)) \
                    ((Finset.univ.filter (fun u : Fin k => u.1 < i.1)).biUnion
                      (fun u => cylSet (cylOf (ys u)))) := by
                  rw [show ys' i.castSucc = ys i by simp [ys']]
                  congr 1
                  ext y
                  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨u, hult, hyu⟩
                    have huk : u.1 < k := lt_trans hult i.2
                    refine ⟨⟨u.1, huk⟩, hult, ?_⟩
                    have : ys' u = ys ⟨u.1, huk⟩ := by
                      have hsnoc : ys' (Fin.castSucc ⟨u.1, huk⟩) = ys ⟨u.1, huk⟩ := by
                        dsimp only [ys']; exact Fin.snoc_castSucc _ _ _
                      have hu : u = Fin.castSucc ⟨u.1, huk⟩ := Fin.ext rfl
                      rw [← hsnoc]; exact congrArg ys' hu
                    rwa [← this]
                  · rintro ⟨u, hult, hyu⟩
                    exact ⟨u.castSucc, hult, by simpa [ys'] using hyu⟩
                rw [hEqSet]
                exact hysCard i
        · exact ⟨r, ys, hrk.trans (Nat.le_succ k), hysZ, hysCard, Or.inr hdone⟩
    obtain ⟨r, ys, hrle, hysZ, hysCard, hstop⟩ := hbuild rmax
    -- Disjoint pieces inside Z_S
    let piece (t : Fin r) : Finset XS :=
      cylSet (cylOf (ys t)) \
        ((Finset.univ.filter (fun u : Fin r => u.1 < t.1)).biUnion (fun u => cylSet (cylOf (ys u))))
    have hpiece_sub : ∀ t : Fin r, piece t ⊆ Z_S := fun t =>
      Finset.sdiff_subset.trans (hcyl_sub_ZS (ys t) (hysZ t))
    have hpiece_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) piece := by
      intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact (Finset.mem_sdiff.mp hy₂).2 (Finset.mem_biUnion.mpr
          ⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, (Finset.mem_sdiff.mp hy₁).1⟩)
      · exact (Finset.mem_sdiff.mp hy₁).2 (Finset.mem_biUnion.mpr
          ⟨t₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, (Finset.mem_sdiff.mp hy₂).1⟩)
    have hbiU_eq : Finset.univ.biUnion piece = Finset.univ.biUnion (fun t : Fin r => cylSet (cylOf (ys t))) := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht⟩; exact ⟨t, (Finset.mem_sdiff.mp ht).1⟩
      · rintro ⟨t, ht⟩
        have hex : ∃ n : ℕ, ∃ h : n < r, y ∈ cylSet (cylOf (ys ⟨n, h⟩)) := ⟨t.1, t.2, ht⟩
        let m := Nat.find hex
        obtain ⟨hm, hym⟩ := Nat.find_spec hex
        refine ⟨⟨m, hm⟩, Finset.mem_sdiff.mpr ⟨hym, ?_⟩⟩
        intro hbi
        obtain ⟨u, huF, hyu⟩ := Finset.mem_biUnion.mp hbi
        exact Nat.find_min hex (Finset.mem_filter.mp huF).2 ⟨u.2, hyu⟩
    -- Prove remainder has size ≤ (ε/2) * M (if r = rmax, disjoint sum already > M if remainder > 0!)
    let Rset := Z_S \ Finset.univ.biUnion piece
    have hRle : (Rset.card : ℝ) ≤ (ε / 2) * (M : ℝ) := by
      rcases hstop with rfl | hdone
      · have hsum_ge : (rmax : ℝ) * (ε ^ (3 ^ (S.card + 1)) * (M : ℝ)) ≤
            ((Finset.univ.biUnion piece).card : ℝ) := by
          rw [Finset.card_biUnion hpiece_disj, Nat.cast_sum]
          calc (rmax : ℝ) * (ε ^ (3 ^ (S.card + 1)) * (M : ℝ))
              = ∑ _t : Fin rmax, (ε ^ (3 ^ (S.card + 1)) * (M : ℝ)) := by simp
            _ ≤ ∑ t : Fin rmax, ((piece t).card : ℝ) := Finset.sum_le_sum (fun t _ => hysCard t)
        have hrmax_ge : ε⁻¹ ^ (3 ^ (S.card + 1)) ≤ (rmax : ℝ) := Nat.le_ceil _
        have hgeM : (M : ℝ) ≤ ((Finset.univ.biUnion piece).card : ℝ) := by
          have h1 : (M : ℝ) = ε⁻¹ ^ (3 ^ (S.card + 1)) * (ε ^ (3 ^ (S.card + 1)) * (M : ℝ)) := by
            rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hε.ne'), one_mul]
          rw [h1]
          exact (mul_le_mul_of_nonneg_right hrmax_ge (by positivity)).trans hsum_ge
        have hleM : ((Finset.univ.biUnion piece).card : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (Finset.card_le_univ (Finset.univ.biUnion piece))
        have hEqM : (Finset.univ.biUnion piece).card = M := by exact_mod_cast le_antisymm hleM hgeM
        have hU_univ : Finset.univ.biUnion piece = Finset.univ :=
          Finset.eq_univ_of_card _ hEqM
        have hR0 : Rset = ∅ := by
          dsimp only [Rset]; rw [hU_univ]; ext x; simp
        rw [hR0, Finset.card_empty, Nat.cast_zero]
        positivity
      · rwa [← hbiU_eq] at hdone
    -- Define F_S : XS → ZMod 2 agreeing with F on Z_S
    let F_S (y : XS) : ZMod 2 := extZero F (unprojPt y)
    let onesIn (U : Finset XS) : ℕ := (U.filter (fun y => F_S y = 1)).card
    have hones_ZS : onesIn Z_S = (Finset.univ.filter (fun x : {x // x ∈ Z} => F x = 1)).card := by
      refine Finset.card_bij (fun y hy => ⟨unprojPt y, by
        obtain ⟨x, hxZ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
        rwa [hunproj_proj x hxZ]⟩) ?_ ?_ ?_
      · intro y hy
        have hf := Finset.mem_filter.mp hy
        have hxZ : unprojPt y ∈ Z := by
          obtain ⟨x, hxZ, rfl⟩ := Finset.mem_image.mp hf.1; rwa [hunproj_proj x hxZ]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [F_S, extZero, dif_pos hxZ] using hf.2
      · intro y₁ _ y₂ _ hEq
        have h := congrArg Subtype.val hEq
        dsimp only at h
        rw [← hproj_unproj y₁, ← hproj_unproj y₂, h]
      · intro x hx
        have hfx := (Finset.mem_filter.mp hx).2
        refine ⟨projPt x.1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ x.2, ?_⟩, ?_⟩
        · simp [F_S, extZero, hunproj_proj x.1 x.2, x.2, hfx]
        · exact Subtype.ext (hunproj_proj x.1 x.2)
    have hZ_part_card : (Z_S.card : ℝ) = (∑ t : Fin r, ((piece t).card : ℝ)) + (Rset.card : ℝ) := by
      have hsub : Finset.univ.biUnion piece ⊆ Z_S := by
        intro y hy; obtain ⟨t, _, hyt⟩ := Finset.mem_biUnion.mp hy; exact hpiece_sub t hyt
      have h1 : Z_S.card = (Finset.univ.biUnion piece).card + Rset.card := by
        have := Finset.card_sdiff_add_card_eq_card hsub
        dsimp only [Rset]; omega
      rw [h1, Finset.card_biUnion hpiece_disj]
      push_cast; rfl
    have hZ_part_ones : (onesIn Z_S : ℝ) =
        (∑ t : Fin r, (onesIn (piece t) : ℝ)) + (onesIn Rset : ℝ) := by
      have hsub : Finset.univ.biUnion piece ⊆ Z_S := by
        intro y hy; obtain ⟨t, _, hyt⟩ := Finset.mem_biUnion.mp hy; exact hpiece_sub t hyt
      have hdisj : Disjoint (Finset.univ.biUnion piece) Rset := disjoint_sdiff_self_right
      have hunion : (Finset.univ.biUnion piece) ∪ Rset = Z_S := Finset.union_sdiff_of_subset hsub
      have h1 : onesIn Z_S = onesIn (Finset.univ.biUnion piece) + onesIn Rset := by
        dsimp only [onesIn]
        rw [← hunion, Finset.filter_union, Finset.card_union_of_disjoint
          (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
      have h2 : onesIn (Finset.univ.biUnion piece) = ∑ t : Fin r, onesIn (piece t) := by
        dsimp only [onesIn]
        rw [Finset.filter_biUnion, Finset.card_biUnion]
        intro t₁ _ t₂ _ hne
        exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (hpiece_disj (Finset.mem_univ t₁) (Finset.mem_univ t₂) hne)
      rw [h1, h2]; push_cast; rfl
    -- Pigeonhole: some piece t₀ has F_S biased by more than ε/2 on piece t₀
    have hex_biased_piece : ∃ t₀ : Fin r,
        ((0.5 : ℝ) + ε / 2) * ((piece t₀).card : ℝ) < (onesIn (piece t₀) : ℝ) ∨
        (onesIn (piece t₀) : ℝ) < ((0.5 : ℝ) - ε / 2) * ((piece t₀).card : ℝ) := by
      have hRones_le : (onesIn Rset : ℝ) ≤ (Rset.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ Rset))
      have hsum_le_M : (∑ t : Fin r, ((piece t).card : ℝ)) ≤ (M : ℝ) := by
        have hnat : ∑ t : Fin r, (piece t).card ≤ M := by
          rw [← Finset.card_biUnion hpiece_disj]
          exact Finset.card_le_univ _
        exact_mod_cast hnat
      rw [← hZS_card, ← hones_ZS] at hFbias
      change (0.5 : ℝ) * (Z_S.card : ℝ) + ε * (M : ℝ) < (onesIn Z_S : ℝ) ∨
        (onesIn Z_S : ℝ) < (0.5 : ℝ) * (Z_S.card : ℝ) - ε * (M : ℝ) at hFbias
      by_contra hnone
      push_neg at hnone
      rcases hFbias with hgt | hlt
      · have hsum_le : ∑ t : Fin r, (onesIn (piece t) : ℝ) ≤
            ((0.5 : ℝ) + ε / 2) * ∑ t : Fin r, ((piece t).card : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun t _ => (hnone t).1)
        nlinarith
      · have hsum_ge : ((0.5 : ℝ) - ε / 2) * ∑ t : Fin r, ((piece t).card : ℝ) ≤
            ∑ t : Fin r, (onesIn (piece t) : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun t _ => (hnone t).2)
        have hRones_nn : (0 : ℝ) ≤ (onesIn Rset : ℝ) := Nat.cast_nonneg _
        nlinarith
    obtain ⟨t₀, ht₀_bias⟩ := hex_biased_piece
    -- Package (j = t₀, Cs = fun u => cylOf (ys u))
    let jIdx : Fin rmax := ⟨t₀.1, lt_of_lt_of_le t₀.2 hrle⟩
    have hjIdx_val : jIdx.1 = t₀.1 := rfl
    have ht₀_lt : t₀.1 < r := t₀.2
    let Cs : Fin (jIdx.1 + 1) → CylFam := fun u => cylOf (ys ⟨u.1, by have := u.2; omega⟩)
    have hresid_eq : residOf jIdx.1 Cs = piece t₀ := by
      ext y
      simp only [residOf, staffResidOf, piece, Cs, cylSet, Finset.mem_sdiff, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
      have hlast : (⟨jIdx.1, by omega⟩ : Fin r) = t₀ := Fin.ext hjIdx_val
      rw [hlast]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rintro ⟨u, hult, hyu⟩
        exact h2 ⟨⟨u.1, by have := u.2; omega⟩, by omega, hyu⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rintro ⟨u, hult, hyu⟩
        exact h2 ⟨⟨u.1, by have := u.2; omega⟩, by omega, hyu⟩
    refine ⟨jIdx, Cs, ?_, ?_⟩
    · rw [hresid_eq]; exact hysCard t₀
    · set U := residOf jIdx.1 Cs
      let FU : {x // x ∈ liftSet U} → ZMod 2 := fun x =>
        F_S (fun i : {i // i ∈ S} => x.1 i.1)
      have hres_eq : resOf U g = diffMap S (liftSet U) FU := by
        obtain ⟨H, _, hgH⟩ := Finset.mem_image.mp hgFull
        funext xb
        rw [diffMap_eq_diffMapFull S (liftSet U) pt₀ (hlift_pt U) FU xb]
        dsimp only [resOf]
        let F_U_S : XS → ZMod 2 := fun y =>
          extZero FU (fun i => if hi : i ∈ S then y ⟨i, hi⟩ else pt₀ ⟨i, hi⟩)
        have hFUS_eq : ∀ y ∈ U, F_U_S y = F_S y := by
          intro y hy
          have hmem : liftXS y ∈ liftSet U := Finset.mem_image_of_mem liftXS hy
          simp only [F_U_S, extZero, liftXS, staffLiftXS] at *
          rw [dif_pos hmem]
          dsimp only [FU]
          have harg : (fun i : {i // i ∈ S} => if hi : i.1 ∈ S then y ⟨i.1, hi⟩ else pt₀ ⟨i.1, hi⟩) = y := by
            funext i; simp [i.2]
          exact congrArg F_S harg
        have hxb_in_U : ∀ b : {i // i ∈ S} → Bool,
            (fun i : {i // i ∈ S} => if b i then (projS xb.1 i).2 else (projS xb.1 i).1) ∈ U := by
          intro b
          let x : ∀ i, X i := fun i =>
            if hi : i ∈ S then (if b ⟨i, hi⟩ then xb.1.1.2 i else xb.1.1.1 i) else xb.1.1.1 i
          have hx_hat : x ∈ xHatEmpty xb.1 := by
            rw [xHatEmpty, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun i => ?_⟩
            by_cases hi : i ∈ S
            · simp only [x, dif_pos hi]; cases b ⟨i, hi⟩ <;> simp
            · simp [x, hi]
          obtain ⟨y, hyU, hyEq⟩ := Finset.mem_image.mp (xb.2 hx_hat)
          have hyeq2 : y = fun i : {i // i ∈ S} => if b i then (projS xb.1 i).2 else (projS xb.1 i).1 := by
            funext i
            have := congrFun hyEq i.1
            simpa [liftXS, staffLiftXS, x, projS, i.2] using this
          rwa [← hyeq2]
        have hcube_agree : ∀ y ∈ U,
            diffMapFull S F_S (fun i => (ys t₀ i, y i)) = g (fun i => (ys t₀ i, y i)) := by
          intro y hyU
          have hy_cyl : y ∈ cylSet (cylOf (ys t₀)) := by
            rw [hresid_eq] at hyU
            exact (Finset.mem_sdiff.mp hyU).1
          let cb : XBar X S := ⟨(unprojPt (ys t₀), unprojPt y), fun k hk => by simp [unprojPt, hk]⟩
          have hcb_Zbar : cb ∈ ZbarS := hcyl_in_ZbarS (ys t₀) (hysZ t₀) y hy_cyl
          obtain ⟨hsub, hEqg⟩ := hdg cb hcb_Zbar
          have hproj_cb : projS cb = fun i => (ys t₀ i, y i) := by
            funext i; simp [projS, cb, unprojPt, i.2]
          rw [← hproj_cb, ← hEqg, diffMap_eq_diffMapFull S Z pt hZpt F ⟨cb, hsub⟩]
        rw [← hgH, ← diffMapFull_cube_sum S H (ys t₀) (projS xb.1)]
        have hLHS : diffMapFull S F_U_S (projS xb.1) = diffMapFull S F_S (projS xb.1) := by
          rw [diffMapFull_eq_sum, diffMapFull_eq_sum]
          apply Finset.sum_congr rfl
          intro b _
          exact hFUS_eq _ (hxb_in_U b)
        rw [hLHS, ← diffMapFull_cube_sum S F_S (ys t₀) (projS xb.1)]
        apply Finset.sum_congr rfl
        intro b _
        rw [hgH]
        exact (hcube_agree _ (hxb_in_U b)).symm
      rw [hres_eq, mem_GSBiased_iff]
      refine ⟨FU, ?_, rfl⟩
      have hones_FU : (Finset.univ.filter (fun x : {x // x ∈ liftSet U} => FU x = 1)).card =
          onesIn U := by
        refine Finset.card_bij (fun x _ => fun i : {i // i ∈ S} => x.1 i.1) ?_ ?_ ?_
        · intro x hx
          obtain ⟨y, hyU, hyEq⟩ := Finset.mem_image.mp x.2
          have hproj : (fun i : {i // i ∈ S} => x.1 i.1) = y := by
            funext i; rw [← hyEq]; simp [liftXS, staffLiftXS, i.2]
          rw [hproj]
          refine Finset.mem_filter.mpr ⟨hyU, ?_⟩
          have hf := (Finset.mem_filter.mp hx).2
          simpa [FU, hproj] using hf
        · intro x₁ _ x₂ _ hEq
          apply Subtype.ext
          funext i
          by_cases hi : i ∈ S
          · exact congrFun hEq ⟨i, hi⟩
          · exact (hlift_pt U x₁.1 x₁.2 ⟨i, hi⟩).trans (hlift_pt U x₂.1 x₂.2 ⟨i, hi⟩).symm
        · intro y hy
          have hf := Finset.mem_filter.mp hy
          refine ⟨⟨liftXS y, Finset.mem_image_of_mem liftXS hf.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · dsimp only [FU]
            have h1 : (fun i : {i // i ∈ S} => liftXS y i.1) = y := by
              funext i; simp [liftXS, staffLiftXS, i.2]
            rw [h1]; exact hf.2
          · funext i; simp [liftXS, staffLiftXS, i.2]
      rw [hones_FU, hlift_card U, hresid_eq]
      exact ht₀_bias)

theorem prove_claim_5 : claim_5 := by
  refine ⟨200, by norm_num, ?_⟩
  intro d X _ _ _ S hS a ε ha hε hεa n hXge ⟨iMin, hiMinS, hiMin_eq⟩ hlogn
  have hn_pos : 0 < n := by
    rw [← hiMin_eq]; exact Fintype.card_pos
  have hε_lt_half : ε < 1 / 2 := by
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hinv : (a : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) ha2
    linarith
  have hεinv_gt2 : (2 : ℝ) < ε⁻¹ := by
    have h2 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    have h3 : (1 / 2 : ℝ)⁻¹ < ε⁻¹ := inv_strictAnti₀ hε hε_lt_half
    linarith
  set M : ℕ := Fintype.card (∀ i : {i // i ∈ S}, X i.1)
  have hM_ge_n2 : n ^ 2 ≤ M := by
    have h1 : n ^ S.card ≤ M := by
      dsimp only [M]
      rw [Fintype.card_pi]
      calc n ^ S.card = ∏ _i : {i // i ∈ S}, n := by simp
        _ ≤ ∏ i : {i // i ∈ S}, Fintype.card (X i.1) :=
            Finset.prod_le_prod' (fun i _ => hXge i.1 i.2)
    exact (Nat.pow_le_pow_right hn_pos hS).trans h1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := lt_of_lt_of_le (pow_pos hn_pos 2) hM_ge_n2
    exact_mod_cast this
  have hn_Rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  let XS := ∀ i : {i // i ∈ S}, X i.1
  let CylFam := staffCylFam X S
  set rmax : ℕ := Nat.ceil (ε⁻¹ ^ (3 ^ (S.card + 1)))
  have hrmax_le : (rmax : ℝ) ≤ 2 * ε⁻¹ ^ (3 ^ (S.card + 1)) := by
    have h1 : (1 : ℝ) ≤ ε⁻¹ ^ (3 ^ (S.card + 1)) := one_le_pow₀ (by linarith)
    have h2 : (rmax : ℝ) < ε⁻¹ ^ (3 ^ (S.card + 1)) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  let residOf := staffResidOf (X := X) S
  let pt₀ : ∀ i : {i // i ∉ S}, X i.1 := fun i => Classical.arbitrary (X i.1)
  let liftXS := staffLiftXS S pt₀
  let liftSet := staffLiftSet S pt₀
  have hlift_inj : Function.Injective liftXS := by
    intro y₁ y₂ hEq
    funext i
    have h := congrFun hEq i.1
    simpa [liftXS, staffLiftXS, i.2] using h
  have hlift_card : ∀ U : Finset XS, (liftSet U).card = U.card :=
    fun U => Finset.card_image_of_injective U hlift_inj
  have hlift_pt : ∀ U : Finset XS, ∀ z ∈ liftSet U, ∀ i : {i // i ∉ S}, z i.1 = pt₀ i := by
    intro U z hz i
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
    simp [liftXS, staffLiftXS, i.2]
  let resOf (U : Finset XS) (g : (∀ i : {i // i ∈ S}, X i.1 × X i.1) → ZMod 2) :
      {xb : XBar X S // xHatEmpty xb ⊆ liftSet U} → ZMod 2 :=
    fun xb => g (projS xb.1)
  have hcover_g : ∀ g ∈ GStaff X S a ε,
      ∃ (j : Fin rmax) (Cs : Fin (j.1 + 1) → CylFam),
        ε ^ (3 ^ (S.card + 1)) * (M : ℝ) ≤ ((residOf j.1 Cs).card : ℝ) ∧
        resOf (residOf j.1 Cs) g ∈ GSBiased S (ε / 2) (liftSet (residOf j.1 Cs)) :=
    staff_cover_lemma X S hS a ε ha hε hεa pt₀
  -- Step 3: Union bound over all (j < rmax, Cs : Fin (j+1) → CylFam)
  have hGSFull_pos : (0 : ℝ) < ((GSFull (X := X) S).card : ℝ) := by
    have hne : (GSFull (X := X) S).Nonempty := ⟨diffMapFull S 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    exact_mod_cast hne.card_pos
  have hCylFam_card : (Fintype.card CylFam : ℝ) ≤
      Real.exp ((M : ℝ) * (S.card : ℝ) / (n : ℝ)) := by
    have hcard_eq : Fintype.card CylFam = ∏ i : {i // i ∈ S}, 2 ^ (M / Fintype.card (X i.1)) := by
      dsimp only [CylFam]
      rw [Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro i _
      rw [Fintype.card_finset]
      congr 1
      have hM_split : M = Fintype.card (X i.1) *
          Fintype.card (∀ j : {j // j ∈ S.erase i.1}, X j.1) := by
        dsimp only [M]
        rw [Fintype.card_pi, Fintype.card_pi]
        rw [← Finset.mul_prod_erase (Finset.univ : Finset {k // k ∈ S})
          (fun k => Fintype.card (X k.1)) (Finset.mem_univ i)]
        congr 1
        symm
        refine Finset.prod_bij (fun (j : {j // j ∈ S.erase i.1}) _ => (⟨j.1, Finset.mem_of_mem_erase j.2⟩ : {k // k ∈ S})) ?_ ?_ ?_ ?_
        · intro j _
          rw [Finset.mem_erase]
          exact ⟨fun h => (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩
        · intro j₁ _ j₂ _ hEq; exact Subtype.ext (congrArg (fun x : {k // k ∈ S} => x.1) hEq)
        · intro k hk
          have hne : k.1 ≠ i.1 := fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext h)
          exact ⟨⟨k.1, Finset.mem_erase.mpr ⟨hne, k.2⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
        · intro _ _; rfl
      rw [hM_split, Nat.mul_div_cancel_left _ Fintype.card_pos]
    rw [hcard_eq, Finset.prod_pow_eq_pow_sum]
    have hsum_le : (∑ i : {i // i ∈ S}, ((M / Fintype.card (X i.1) : ℕ) : ℝ)) ≤
        (M : ℝ) * (S.card : ℝ) / (n : ℝ) := by
      calc (∑ i : {i // i ∈ S}, ((M / Fintype.card (X i.1) : ℕ) : ℝ))
          ≤ ∑ i : {i // i ∈ S}, ((M : ℝ) / (Fintype.card (X i.1) : ℝ)) :=
            Finset.sum_le_sum (fun i _ => Nat.cast_div_le)
        _ ≤ ∑ _i : {i // i ∈ S}, ((M : ℝ) / (n : ℝ)) :=
            Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_left hM_pos.le hn_Rpos
              (by exact_mod_cast hXge i.1 i.2))
        _ = (S.card : ℝ) * ((M : ℝ) / (n : ℝ)) := by simp
        _ = (M : ℝ) * (S.card : ℝ) / (n : ℝ) := by ring
    have h2pow : ((2 ^ (∑ i : {i // i ∈ S}, M / Fintype.card (X i.1)) : ℕ) : ℝ) =
        Real.exp ((∑ i : {i // i ∈ S}, ((M / Fintype.card (X i.1) : ℕ) : ℝ)) * Real.log 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), ← Nat.cast_sum, Real.rpow_natCast]
      push_cast; rfl
    rw [h2pow]
    apply Real.exp_le_exp.mpr
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hsum_nn : 0 ≤ ∑ i : {i // i ∈ S}, ((M / Fintype.card (X i.1) : ℕ) : ℝ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    nlinarith
  let GoodParam (p : Σ j : Fin rmax, Fin (j.1 + 1) → CylFam) : Prop :=
    ε ^ (3 ^ (S.card + 1)) * (M : ℝ) ≤ ((residOf p.1.1 p.2).card : ℝ)
  letI := Classical.decPred GoodParam
  let ParamSet := (Finset.univ : Finset (Σ j : Fin rmax, Fin (j.1 + 1) → CylFam)).filter GoodParam
  have hStaff_sub : GStaff X S a ε ⊆
      ParamSet.biUnion (fun p =>
        (GSFull S).filter (fun g => resOf (residOf p.1.1 p.2) g ∈
          GSBiased S (ε / 2) (liftSet (residOf p.1.1 p.2)))) := by
    intro g hg
    obtain ⟨j, Cs, hdens, hbias⟩ := hcover_g g hg
    have hgF : g ∈ GSFull (X := X) S := by
      unfold GStaff at hg
      letI := Classical.decPred (IsStaffBad (X := X) S a ε)
      exact (Finset.mem_filter.mp hg).1
    rw [Finset.mem_biUnion]
    exact ⟨⟨j, Cs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdens⟩,
      Finset.mem_filter.mpr ⟨hgF, hbias⟩⟩
  have hsingle_bound : ∀ p ∈ ParamSet,
      (((GSFull S).filter (fun g => resOf (residOf p.1.1 p.2) g ∈
        GSBiased S (ε / 2) (liftSet (residOf p.1.1 p.2)))).card : ℝ) /
      ((GSFull (X := X) S).card : ℝ) ≤
      Real.exp ((M : ℝ) * (-(ε ^ (3 ^ (S.card + 1)) * (ε / 2) ^ 2) +
        (2 : ℝ) ^ (S.card + 2) * (n : ℝ) ^ (-(1 : ℝ) / (2 : ℝ) ^ S.card))) := by
    intro p hp
    set U := residOf p.1.1 p.2
    have hUdens : ε ^ (3 ^ (S.card + 1)) * (M : ℝ) ≤ (U.card : ℝ) := (Finset.mem_filter.mp hp).2
    have hUne : (liftSet U).Nonempty := by
      have hpos : (0 : ℝ) < (U.card : ℝ) := lt_of_lt_of_le (by positivity) hUdens
      have h1 : 0 < (liftSet U).card := by rw [hlift_card]; exact_mod_cast hpos
      exact Finset.card_pos.mp h1
    have hBsub : GSBiased S (ε / 2) (liftSet U) ⊆ GSImage S (liftSet U) := by
      intro g hg
      rw [mem_GSBiased_iff] at hg
      obtain ⟨F, _, rfl⟩ := hg
      exact Finset.mem_image_of_mem _ (Finset.mem_univ F)
    have hfiber := gsfull_res_fiber_card S (liftSet U) pt₀ (hlift_pt U)
      (GSBiased S (ε / 2) (liftSet U)) hBsub
    have himg_pos : (0 : ℝ) < ((GSImage S (liftSet U)).card : ℝ) := by
      have hne : (GSImage S (liftSet U)).Nonempty :=
        ⟨diffMap S (liftSet U) 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      exact_mod_cast hne.card_pos
    have hratio_eq : (((GSFull S).filter (fun g => resOf U g ∈
        GSBiased S (ε / 2) (liftSet U))).card : ℝ) / ((GSFull (X := X) S).card : ℝ) =
        ((GSBiased S (ε / 2) (liftSet U)).card : ℝ) / ((GSImage S (liftSet U)).card : ℝ) := by
      rw [div_eq_div_iff hGSFull_pos.ne' himg_pos.ne']
      exact_mod_cast hfiber
    rw [hratio_eq]
    have h4 := prove_claim_4 d X S hS (liftSet U) ⟨pt₀, hUne, hlift_pt U⟩
      (ε ^ (3 ^ (S.card + 1))) (by positivity)
      (by rw [hlift_card]; exact hUdens) n hn_pos hXge (ε / 2) (by linarith)
    exact h4.trans_eq (by dsimp only [M]; congr 1; ring)
  have hunion_bound : ((GStaff X S a ε).card : ℝ) / ((GSFull (X := X) S).card : ℝ) ≤
      (ParamSet.card : ℝ) * Real.exp ((M : ℝ) * (-(ε ^ (3 ^ (S.card + 1)) * (ε / 2) ^ 2) +
        (2 : ℝ) ^ (S.card + 2) * (n : ℝ) ^ (-(1 : ℝ) / (2 : ℝ) ^ S.card))) := by
    have hle1 : ((GStaff X S a ε).card : ℝ) ≤
        ∑ p ∈ ParamSet, (((GSFull S).filter (fun g => resOf (residOf p.1.1 p.2) g ∈
          GSBiased S (ε / 2) (liftSet (residOf p.1.1 p.2)))).card : ℝ) := by
      exact_mod_cast ((Finset.card_le_card hStaff_sub).trans Finset.card_biUnion_le)
    rw [div_le_iff₀ hGSFull_pos]
    calc ((GStaff X S a ε).card : ℝ)
        ≤ ∑ p ∈ ParamSet, (((GSFull S).filter (fun g => resOf (residOf p.1.1 p.2) g ∈
            GSBiased S (ε / 2) (liftSet (residOf p.1.1 p.2)))).card : ℝ) := hle1
      _ ≤ ∑ _p ∈ ParamSet, (Real.exp ((M : ℝ) * (-(ε ^ (3 ^ (S.card + 1)) * (ε / 2) ^ 2) +
            (2 : ℝ) ^ (S.card + 2) * (n : ℝ) ^ (-(1 : ℝ) / (2 : ℝ) ^ S.card))) *
            ((GSFull (X := X) S).card : ℝ)) :=
          Finset.sum_le_sum (fun p hp => (div_le_iff₀ hGSFull_pos).mp (hsingle_bound p hp))
      _ = (ParamSet.card : ℝ) * Real.exp ((M : ℝ) * (-(ε ^ (3 ^ (S.card + 1)) * (ε / 2) ^ 2) +
            (2 : ℝ) ^ (S.card + 2) * (n : ℝ) ^ (-(1 : ℝ) / (2 : ℝ) ^ S.card))) *
            ((GSFull (X := X) S).card : ℝ) := by simp [mul_assoc]
  have hParam_le : (ParamSet.card : ℝ) ≤
      Real.exp ((M : ℝ) * ((2 : ℝ) * (rmax : ℝ) * (S.card : ℝ) / (n : ℝ))) := by
    have h1 : ParamSet.card ≤ ∑ j : Fin rmax, (Fintype.card CylFam) ^ (j.1 + 1) := by
      calc ParamSet.card ≤ Fintype.card (Σ j : Fin rmax, Fin (j.1 + 1) → CylFam) :=
            Finset.card_le_univ _
        _ = ∑ j : Fin rmax, (Fintype.card CylFam) ^ (j.1 + 1) := by
            rw [Fintype.card_sigma]
            apply Finset.sum_congr rfl
            intro j _; rw [Fintype.card_fun, Fintype.card_fin]
    have hCyl_pos : 1 ≤ Fintype.card CylFam := Fintype.card_pos
    have h2 : (ParamSet.card : ℝ) ≤ (rmax : ℝ) * (Fintype.card CylFam : ℝ) ^ rmax := by
      have hnat : ParamSet.card ≤ rmax * (Fintype.card CylFam) ^ rmax := by
        calc ParamSet.card ≤ ∑ j : Fin rmax, (Fintype.card CylFam) ^ (j.1 + 1) := h1
          _ ≤ ∑ _j : Fin rmax, (Fintype.card CylFam) ^ rmax :=
              Finset.sum_le_sum (fun j _ => Nat.pow_le_pow_right hCyl_pos (by omega))
          _ = rmax * (Fintype.card CylFam) ^ rmax := by simp
      exact_mod_cast hnat
    have hrmax_exp : (rmax : ℝ) ≤ Real.exp ((M : ℝ) * ((rmax : ℝ) * (S.card : ℝ) / (n : ℝ))) := by
      have h1' : (rmax : ℝ) ≤ (M : ℝ) * ((rmax : ℝ) * (S.card : ℝ) / (n : ℝ)) := by
        have hMn : (n : ℝ) ≤ (M : ℝ) := by
          have : n ≤ M := (Nat.le_self_pow (by norm_num) n).trans hM_ge_n2
          exact_mod_cast this
        have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ S.card)
        have hMdivn : (1 : ℝ) ≤ (M : ℝ) / (n : ℝ) := (one_le_div hn_Rpos).mpr hMn
        have hprod1 : (1 : ℝ) ≤ ((M : ℝ) / (n : ℝ)) * (S.card : ℝ) :=
          one_le_mul_of_one_le_of_one_le hMdivn hS1
        calc (rmax : ℝ) = (rmax : ℝ) * 1 := (mul_one _).symm
          _ ≤ (rmax : ℝ) * (((M : ℝ) / (n : ℝ)) * (S.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hprod1 (Nat.cast_nonneg _)
          _ = (M : ℝ) * ((rmax : ℝ) * (S.card : ℝ) / (n : ℝ)) := by ring
      exact h1'.trans (le_trans (by linarith) (Real.add_one_le_exp _))
    have hpow_exp : (Fintype.card CylFam : ℝ) ^ rmax ≤
        Real.exp ((M : ℝ) * ((rmax : ℝ) * (S.card : ℝ) / (n : ℝ))) := by
      calc (Fintype.card CylFam : ℝ) ^ rmax
          ≤ (Real.exp ((M : ℝ) * (S.card : ℝ) / (n : ℝ))) ^ rmax :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hCylFam_card rmax
        _ = Real.exp ((M : ℝ) * ((rmax : ℝ) * (S.card : ℝ) / (n : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    calc (ParamSet.card : ℝ)
        ≤ (rmax : ℝ) * (Fintype.card CylFam : ℝ) ^ rmax := h2
      _ ≤ Real.exp ((M : ℝ) * ((rmax : ℝ) * (S.card : ℝ) / (n : ℝ))) *
            Real.exp ((M : ℝ) * ((rmax : ℝ) * (S.card : ℝ) / (n : ℝ))) :=
          mul_le_mul hrmax_exp hpow_exp (by positivity) (by positivity)
      _ = Real.exp ((M : ℝ) * ((2 : ℝ) * (rmax : ℝ) * (S.card : ℝ) / (n : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
  -- Step 4: Numerical exponent comparison (with A = 200)
  refine hunion_bound.trans ?_
  refine (mul_le_mul_of_nonneg_right hParam_le (by positivity)).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [← mul_add]
  have hkey := staff_exp_bound S.card n rmax hS hn_Rpos ε hε hεinv_gt2 hrmax_le hlogn
  have hmul := mul_le_mul_of_nonneg_left hkey hM_pos.le
  linarith

-- ============================================================================
-- Part 5: Proposition 5.2 (1) (Comfortable spacing of uniform samples)
-- ============================================================================

def IsComfortablySpaced {n : ℕ} (δ L₀ : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)), Monotone (x ∘ σ) →
    ∀ (i : Fin n) (hi : i.1 + 1 < n),
      L₀ ≤ x (σ i) → δ * Real.exp (-x (σ i)) ≤ x (σ ⟨i.1 + 1, hi⟩) - x (σ i)

/-- Proposition 5.2 (1) (Probability that uniform sample on [0, L]^n fails comfortable spacing). -/
def claim_6 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℝ) (n : ℕ), 2 < L → 0 < n → |L - (n : ℝ)| < L ^ ((3 : ℝ) / 4) →
      ∀ (δ L₀ : ℝ), 0 < δ → 0 ≤ L₀ → L₀ < L →
        (MeasureTheory.volume
          {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 L) ∧ ¬ IsComfortablySpaced δ L₀ x}).toReal /
          L ^ n ≤ C * δ * Real.exp (-L₀)

lemma pair_bad_volume_le {n : ℕ} (L δ L₀ : ℝ) (hL : 0 < L) (hδ : 0 < δ)
    (hL₀ : 0 ≤ L₀) (hL₀L : L₀ < L) (a b : Fin n) (hab : a ≠ b) :
    MeasureTheory.volume
      {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 L) ∧ L₀ ≤ x a ∧ x a ≤ x b ∧
        x b < x a + δ * Real.exp (-x a)} ≤
      ENNReal.ofReal (δ * Real.exp (-L₀) * L ^ (n - 2)) := by
  let Rest := {i : Fin n // i ≠ a ∧ i ≠ b}
  let eIdx : Fin n ≃ Bool ⊕ Rest :=
    { toFun := fun i =>
        if hia : i = a then Sum.inl false
        else if hib : i = b then Sum.inl true
        else Sum.inr ⟨i, hia, hib⟩
      invFun := fun s => match s with
        | Sum.inl false => a
        | Sum.inl true => b
        | Sum.inr r => r.1
      left_inv := fun i => by
        by_cases hia : i = a
        · simp [hia]
        · by_cases hib : i = b
          · subst hib; simp [hia]
          · simp [hia, hib]
      right_inv := fun s => by
        rcases s with (_ | _) | ⟨i, hia, hib⟩
        · simp
        · simp [hab.symm]
        · simp [hia, hib] }
  have hmp1 : MeasureTheory.MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Bool ⊕ Rest => ℝ) eIdx)
      MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Bool ⊕ Rest => ℝ) eIdx
  have hmp2 : MeasureTheory.MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Bool ⊕ Rest => ℝ))
      MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ : Bool ⊕ Rest => ℝ)
  let eBool : (Bool → ℝ) ≃ᵐ ℝ × ℝ :=
    { toFun := fun f => (f false, f true)
      invFun := fun p c => if c then p.2 else p.1
      left_inv := fun f => by funext c; cases c <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl
      measurable_toFun := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
      measurable_invFun := measurable_pi_iff.mpr (fun c => by
        cases c
        · exact measurable_fst
        · exact measurable_snd) }
  let eBF : Bool ≃ Fin 2 :=
    { toFun := fun c => if c then 1 else 0
      invFun := fun i => decide (i = 1)
      left_inv := fun c => by cases c <;> decide
      right_inv := fun i => by fin_cases i <;> decide }
  have hmpBool : MeasureTheory.MeasurePreserving eBool MeasureTheory.volume MeasureTheory.volume := by
    have h1 := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => ℝ) eBF
    have h2 := MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)
    have hcomp := h2.comp h1
    convert hcomp using 1
    funext f
    change (f false, f true) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) eBF f 0,
       MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) eBF f 1)
    have h0 : MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) eBF f (eBF false) = f false :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 => ℝ) eBF f false
    have h1' : MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) eBF f (eBF true) = f true :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 => ℝ) eBF f true
    exact Prod.ext h0.symm h1'.symm
  have hmp3 : MeasureTheory.MeasurePreserving
      (MeasurableEquiv.prodCongr eBool (MeasurableEquiv.refl (Rest → ℝ)))
      MeasureTheory.volume MeasureTheory.volume :=
    hmpBool.prod (MeasureTheory.MeasurePreserving.id _)
  let eFull : (Fin n → ℝ) ≃ᵐ ((ℝ × ℝ) × (Rest → ℝ)) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Bool ⊕ Rest => ℝ) eIdx).trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Bool ⊕ Rest => ℝ)).trans
        (MeasurableEquiv.prodCongr eBool (MeasurableEquiv.refl (Rest → ℝ))))
  have hmpFull : MeasureTheory.MeasurePreserving eFull MeasureTheory.volume MeasureTheory.volume :=
    (hmp3.comp hmp2).comp hmp1
  let Bad2 : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc L₀ L ∧ p.2 ∈ Set.Ico p.1 (p.1 + δ * Real.exp (-p.1))}
  let BoxRest : Set (Rest → ℝ) := Set.univ.pi (fun _ => Set.Icc 0 L)
  have hsub : {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 L) ∧ L₀ ≤ x a ∧ x a ≤ x b ∧
      x b < x a + δ * Real.exp (-x a)} ⊆ eFull ⁻¹' (Bad2 ×ˢ BoxRest) := by
    intro x hx
    rcases hx with ⟨hbox, hxaL0, hxab, hxb_lt⟩
    have hpa : MeasurableEquiv.piCongrLeft (fun _ : Bool ⊕ Rest => ℝ) eIdx x (Sum.inl false) = x a := by
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Bool ⊕ Rest => ℝ) eIdx x a
      have hea : eIdx a = Sum.inl false := by simp [eIdx]
      rwa [hea] at h
    have hpb : MeasurableEquiv.piCongrLeft (fun _ : Bool ⊕ Rest => ℝ) eIdx x (Sum.inl true) = x b := by
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Bool ⊕ Rest => ℝ) eIdx x b
      have heb : eIdx b = Sum.inl true := by simp [eIdx, hab.symm]
      rwa [heb] at h
    have hpr : ∀ r : Rest,
        MeasurableEquiv.piCongrLeft (fun _ : Bool ⊕ Rest => ℝ) eIdx x (Sum.inr r) = x r.1 := by
      intro r
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Bool ⊕ Rest => ℝ) eIdx x r.1
      have her : eIdx r.1 = Sum.inr r := by simp [eIdx, r.2.1, r.2.2]
      rwa [her] at h
    have h1 : (eFull x).1 = (x a, x b) := Prod.ext hpa hpb
    have h2 : (eFull x).2 = fun r : Rest => x r.1 := funext hpr
    rw [Set.mem_preimage, Set.mem_prod, h1, h2]
    exact ⟨⟨⟨hxaL0, (hbox a).2⟩, hxab, hxb_lt⟩, fun r _ => hbox r.1⟩
  have hBad2_meas : MeasurableSet Bad2 := by
    have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Icc L₀ L} :=
      measurableSet_Icc.preimage measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
      measurableSet_le measurable_fst measurable_snd
    have h3 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1 + δ * Real.exp (-p.1)} :=
      measurableSet_lt measurable_snd
        (measurable_fst.add (measurable_const.mul (Real.measurable_exp.comp measurable_fst.neg)))
    exact h1.inter (h2.inter h3)
  have hvol_eq : MeasureTheory.volume (eFull ⁻¹' (Bad2 ×ˢ BoxRest)) =
      MeasureTheory.volume Bad2 * MeasureTheory.volume BoxRest := by
    rw [hmpFull.measure_preimage (hBad2_meas.prod (MeasurableSet.univ_pi (fun _ => measurableSet_Icc))).nullMeasurableSet,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
  have hRest_vol : MeasureTheory.volume BoxRest = ENNReal.ofReal (L ^ (n - 2)) := by
    rw [MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, sub_zero]
    rw [Finset.prod_const, Finset.card_univ]
    have hRest_card : Fintype.card Rest = n - 2 := by
      have hbi := Fintype.card_congr eIdx
      rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_bool] at hbi
      omega
    rw [hRest_card, ← ENNReal.ofReal_pow hL.le]
  have hBad2_vol : MeasureTheory.volume Bad2 ≤ ENNReal.ofReal (δ * Real.exp (-L₀)) := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hBad2_meas]
    have hsec : ∀ x : ℝ, MeasureTheory.volume (Prod.mk x ⁻¹' Bad2) =
        if x ∈ Set.Icc L₀ L then ENNReal.ofReal (δ * Real.exp (-x)) else 0 := by
      intro x
      by_cases hx : x ∈ Set.Icc L₀ L
      · rw [if_pos hx]
        have hEq : Prod.mk x ⁻¹' Bad2 = Set.Ico x (x + δ * Real.exp (-x)) := by
          ext y
          simp only [Bad2, Set.mem_preimage, Set.mem_setOf_eq, hx, true_and]
        rw [hEq, Real.volume_Ico, add_sub_cancel_left]
      · rw [if_neg hx]
        have hEq : Prod.mk x ⁻¹' Bad2 = ∅ := by
          ext y
          simp only [Bad2, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro h; exact absurd h hx
        rw [hEq, MeasureTheory.measure_empty]
    simp_rw [hsec]
    have hlint : ∫⁻ x : ℝ, (if x ∈ Set.Icc L₀ L then ENNReal.ofReal (δ * Real.exp (-x)) else 0) =
        ∫⁻ x in Set.Icc L₀ L, ENNReal.ofReal (δ * Real.exp (-x)) := by
      rw [← MeasureTheory.lintegral_indicator measurableSet_Icc]
      congr 1; funext x; by_cases hx : x ∈ Set.Icc L₀ L <;> simp [Set.indicator, hx]
    rw [hlint]
    have hint : MeasureTheory.IntegrableOn (fun x : ℝ => δ * Real.exp (-x)) (Set.Icc L₀ L) MeasureTheory.volume :=
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn.integrableOn_Icc
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (MeasureTheory.ae_of_all _ (fun x => by positivity))]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL₀L.le]
    have hFTC : ∫ x in L₀..L, δ * Real.exp (-x) = δ * (Real.exp (-L₀) - Real.exp (-L)) := by
      have hderiv : ∀ x ∈ Set.uIcc L₀ L,
          HasDerivAt (fun t : ℝ => -(δ * Real.exp (-t))) (δ * Real.exp (-x)) x := fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
        have h2 := ((h1.exp).const_mul δ).neg
        convert h2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable L₀ L)]
      ring
    rw [hFTC]
    apply ENNReal.ofReal_le_ofReal
    have : 0 < δ * Real.exp (-L) := by positivity
    linarith
  calc MeasureTheory.volume {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 L) ∧ L₀ ≤ x a ∧ x a ≤ x b ∧
          x b < x a + δ * Real.exp (-x a)}
      ≤ MeasureTheory.volume (eFull ⁻¹' (Bad2 ×ˢ BoxRest)) := MeasureTheory.measure_mono hsub
    _ = MeasureTheory.volume Bad2 * MeasureTheory.volume BoxRest := hvol_eq
    _ ≤ ENNReal.ofReal (δ * Real.exp (-L₀)) * ENNReal.ofReal (L ^ (n - 2)) := by
        rw [hRest_vol]; exact mul_le_mul' hBad2_vol le_rfl
    _ = ENNReal.ofReal (δ * Real.exp (-L₀) * L ^ (n - 2)) :=
        (ENNReal.ofReal_mul (by positivity)).symm

theorem prove_claim_6 : claim_6 := by
  refine ⟨4, by norm_num, ?_⟩
  intro L n hL hn hLn δ L₀ hδ hL₀ hL₀L
  have hL_pos : 0 < L := by linarith
  by_cases hn1 : n ≤ 1
  · have hEmp : {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 L) ∧ ¬ IsComfortablySpaced δ L₀ x} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, Classical.not_not]
      intro _ σ _ i hi
      omega
    rw [hEmp, MeasureTheory.measure_empty, ENNReal.toReal_zero, zero_div]
    positivity
  · have hn2 : 2 ≤ n := by omega
    let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    have hsub : {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 L) ∧ ¬ IsComfortablySpaced δ L₀ x} ⊆
        ⋃ p ∈ (pairs : Set (Fin n × Fin n)),
          {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 L) ∧ L₀ ≤ x p.1 ∧ x p.1 ≤ x p.2 ∧
            x p.2 < x p.1 + δ * Real.exp (-x p.1)} := by
      intro x hx
      rcases hx with ⟨hbox, hnot⟩
      simp only [IsComfortablySpaced, not_forall, not_le] at hnot
      obtain ⟨σ, hmono, i, hi, hL0i, hlt⟩ := hnot
      let j : Fin n := ⟨i.1 + 1, hi⟩
      have hne : σ i ≠ σ j := fun h => by
        have := σ.injective h
        have := congrArg Fin.val this
        dsimp only [j] at this; omega
      have hle : x (σ i) ≤ x (σ j) := hmono (show i ≤ j by exact Nat.le_succ i.1)
      rw [Set.mem_iUnion₂]
      exact ⟨(σ i, σ j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
        hbox, hL0i, hle, by linarith⟩
    have hvol_le : MeasureTheory.volume
        {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 L) ∧ ¬ IsComfortablySpaced δ L₀ x} ≤
        ENNReal.ofReal ((pairs.card : ℝ) * (δ * Real.exp (-L₀) * L ^ (n - 2))) := by
      calc MeasureTheory.volume
            {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 L) ∧ ¬ IsComfortablySpaced δ L₀ x}
          ≤ MeasureTheory.volume (⋃ p ∈ pairs,
              {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 L) ∧ L₀ ≤ x p.1 ∧ x p.1 ≤ x p.2 ∧
                x p.2 < x p.1 + δ * Real.exp (-x p.1)}) := MeasureTheory.measure_mono hsub
        _ ≤ ∑ p ∈ pairs, MeasureTheory.volume
              {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 L) ∧ L₀ ≤ x p.1 ∧ x p.1 ≤ x p.2 ∧
                x p.2 < x p.1 + δ * Real.exp (-x p.1)} := MeasureTheory.measure_biUnion_finset_le _ _
        _ ≤ ∑ _p ∈ pairs, ENNReal.ofReal (δ * Real.exp (-L₀) * L ^ (n - 2)) :=
            Finset.sum_le_sum (fun p hp => pair_bad_volume_le L δ L₀ hL_pos hδ hL₀ hL₀L p.1 p.2
              (Finset.mem_filter.mp hp).2)
        _ = (pairs.card : ENNReal) * ENNReal.ofReal (δ * Real.exp (-L₀) * L ^ (n - 2)) := by simp
        _ = ENNReal.ofReal ((pairs.card : ℝ) * (δ * Real.exp (-L₀) * L ^ (n - 2))) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have htoReal : (MeasureTheory.volume
        {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 L) ∧ ¬ IsComfortablySpaced δ L₀ x}).toReal ≤
        (pairs.card : ℝ) * (δ * Real.exp (-L₀) * L ^ (n - 2)) := by
      have hfin : ENNReal.ofReal ((pairs.card : ℝ) * (δ * Real.exp (-L₀) * L ^ (n - 2))) ≠ ⊤ :=
        ENNReal.ofReal_ne_top
      have h1 := ENNReal.toReal_mono hfin hvol_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have hpairs_le : (pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnat : pairs.card ≤ n * n := by
        calc pairs.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
          _ = n * n := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      rw [sq]; exact_mod_cast hnat
    have hn_lt_2L : (n : ℝ) < 2 * L := by
      have hL34 : L ^ ((3 : ℝ) / 4) ≤ L := by
        calc L ^ ((3 : ℝ) / 4) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = L := Real.rpow_one L
      have habs : (n : ℝ) - L < L ^ ((3 : ℝ) / 4) := by
        have := (abs_lt.mp hLn).1; linarith
      linarith
    have hn2_le : (n : ℝ) ^ 2 ≤ 4 * L ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hLn_eq : L ^ n = L ^ 2 * L ^ (n - 2) := by
      rw [← pow_add, Nat.add_sub_cancel' hn2]
    rw [div_le_iff₀ (pow_pos hL_pos n), hLn_eq]
    calc (MeasureTheory.volume
          {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 L) ∧ ¬ IsComfortablySpaced δ L₀ x}).toReal
        ≤ (pairs.card : ℝ) * (δ * Real.exp (-L₀) * L ^ (n - 2)) := htoReal
      _ ≤ (4 * L ^ 2) * (δ * Real.exp (-L₀) * L ^ (n - 2)) :=
          mul_le_mul_of_nonneg_right (hpairs_le.trans hn2_le) (by positivity)
      _ = 4 * δ * Real.exp (-L₀) * (L ^ 2 * L ^ (n - 2)) := by ring

-- ============================================================================
-- Part 6: Proposition 5.6 (part 1) (Refutation of printed |r - 0.5k| > r^(2/3))
-- ============================================================================

noncomputable def primeRecipSum (D : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (Nat.floor D + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

noncomputable def mertensConst : ℝ :=
  Filter.limUnder Filter.atTop
    (fun m : ℕ =>
      (∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log (m : ℝ)))

noncomputable def SrND (r : ℕ) (N D : ℝ) : Finset ℕ :=
  letI := Classical.decPred (fun m : ℕ =>
    1 ≤ m ∧ (m : ℝ) < N ∧ Squarefree m ∧ m.primeFactors.card = r ∧
      ∀ p ∈ m.primeFactors, D ≤ (p : ℝ))
  (Finset.range (Nat.ceil N + 1)).filter (fun m =>
    1 ≤ m ∧ (m : ℝ) < N ∧ Squarefree m ∧ m.primeFactors.card = r ∧
      ∀ p ∈ m.primeFactors, D ≤ (p : ℝ))

lemma mem_SrND (r : ℕ) (N D : ℝ) (m : ℕ) :
    m ∈ SrND r N D ↔
      m < Nat.ceil N + 1 ∧ 1 ≤ m ∧ (m : ℝ) < N ∧ Squarefree m ∧ m.primeFactors.card = r ∧
        ∀ p ∈ m.primeFactors, D ≤ (p : ℝ) := by
  unfold SrND
  letI := Classical.decPred (fun m : ℕ =>
    1 ≤ m ∧ (m : ℝ) < N ∧ Squarefree m ∧ m.primeFactors.card = r ∧
      ∀ p ∈ m.primeFactors, D ≤ (p : ℝ))
  rw [Finset.mem_filter, Finset.mem_range]

noncomputable def SrkND (r k : ℕ) (N D : ℝ) : Finset ℕ :=
  let N₁ : ℝ := Real.exp (Real.sqrt (Real.log N * Real.exp (primeRecipSum D - mertensConst)))
  letI := Classical.decPred (fun m : ℕ =>
    (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < N₁)).card = k)
  (SrND r N D).filter (fun m => (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < N₁)).card = k)

lemma mem_SrkND (r k : ℕ) (N D : ℝ) (m : ℕ) :
    m ∈ SrkND r k N D ↔
      m ∈ SrND r N D ∧
        (m.primeFactors.filter (fun p : ℕ =>
          (p : ℝ) < Real.exp (Real.sqrt (Real.log N * Real.exp (primeRecipSum D - mertensConst))))).card = k := by
  unfold SrkND
  let N₁ : ℝ := Real.exp (Real.sqrt (Real.log N * Real.exp (primeRecipSum D - mertensConst)))
  letI := Classical.decPred (fun m : ℕ =>
    (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < N₁)).card = k)
  rw [Finset.mem_filter]

/-- Proposition 5.6 (part 1, as printed with |r - 0.5 k| > r^(2/3)). -/
def claim_7 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 1 →
    ∃ (c C N₀ : ℝ), 0 < c ∧ 0 < C ∧
      ∀ (N D : ℝ) (r : ℕ), N₀ ≤ N →
        0 < Real.log (Real.log D) →
        (1 + ε) * Real.log (Real.log D) < Real.log (Real.log N) →
        0 < r →
        let u := Real.log N / Real.exp (primeRecipSum D - mertensConst)
        1 ≤ ε * (r : ℝ) →
        ε * (r : ℝ) ≤ Real.log u →
        Real.log u ≤ ε⁻¹ * (r : ℝ) →
        let bad : Finset ℕ :=
          (Finset.range (r + 1)).biUnion (fun k =>
            if (r : ℝ) ^ ((2 : ℝ) / 3) < |(r : ℝ) - (0.5 : ℝ) * (k : ℝ)| then SrkND r k N D else ∅)
        ((bad.card : ℝ) / ((SrND r N D).card : ℝ)) ≤
          C * Real.exp (-c * (Real.log (Real.log N)) ^ ((1 : ℝ) / 3))

lemma exists_increasing_primes_gt3 :
    ∀ r : ℕ, ∃ ps : Fin r → ℕ,
      (∀ i, Nat.Prime (ps i)) ∧
      (∀ i, 3 < ps i) ∧
      (∀ i j, i < j → ps i < ps j) ∧
      (∀ i, ps i ≤ 5 * 2 ^ i.1) := by
  intro r
  induction r with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨fun _ => 5, fun _ => by norm_num, fun _ => by norm_num, ?_, fun i => by fin_cases i; norm_num⟩
      intro i j hij; fin_cases i; fin_cases j; omega
    | succ m =>
      obtain ⟨ps, hpr, hgt, hmono, hle⟩ := ih
      have hne0 : ps (Fin.last m) ≠ 0 := by have := hgt (Fin.last m); omega
      obtain ⟨q, hqpr, hqgt, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul (ps (Fin.last m)) hne0
      let ps' : Fin (m + 2) → ℕ := Fin.snoc ps q
      refine ⟨ps', ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.lastCases ?_ ?_ i
        · simpa [ps'] using hqpr
        · intro j; simpa [ps'] using hpr j
      · intro i; refine Fin.lastCases ?_ ?_ i
        · have := hgt (Fin.last m); simp only [ps', Fin.snoc_last]; omega
        · intro j; simpa [ps'] using hgt j
      · intro i j
        refine Fin.lastCases ?_ ?_ j
        · refine Fin.lastCases ?_ ?_ i
          · intro hij; exact absurd hij (lt_irrefl _)
          · intro i' _
            simp only [ps', Fin.snoc_last, Fin.snoc_castSucc]
            have hle_last : ps i' ≤ ps (Fin.last m) := by
              by_cases hEq : i' = Fin.last m
              · rw [hEq]
              · exact (hmono i' (Fin.last m) (lt_of_le_of_ne (Fin.le_last i') hEq)).le
            exact lt_of_le_of_lt hle_last hqgt
        · intro j'
          refine Fin.lastCases ?_ ?_ i
          · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last _))
          · intro i' hij
            simp only [ps', Fin.snoc_castSucc]
            exact hmono i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
      · intro i; refine Fin.lastCases ?_ ?_ i
        · simp only [ps', Fin.snoc_last, Fin.val_last]
          have h1 := hle (Fin.last m)
          simp only [Fin.val_last] at h1
          calc q ≤ 2 * ps (Fin.last m) := hqle
            _ ≤ 2 * (5 * 2 ^ m) := Nat.mul_le_mul_left 2 h1
            _ = 5 * 2 ^ (m + 1) := by rw [pow_succ]; ring
        · intro j; simpa [ps'] using hle j

lemma squarefree_prod_distinct_primes {r : ℕ} (ps : Fin r → ℕ)
    (hpr : ∀ i, Nat.Prime (ps i)) (hinj : Function.Injective ps) :
    Squarefree (∏ i : Fin r, ps i) ∧
    (∏ i : Fin r, ps i).primeFactors = Finset.univ.image ps := by
  have hgen : ∀ s : Finset (Fin r),
      Squarefree (∏ i ∈ s, ps i) ∧ (∏ i ∈ s, ps i).primeFactors = s.image ps := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.image_insert]
      have hcop : Nat.Coprime (ps a) (∏ i ∈ s, ps i) := by
        apply Nat.Coprime.prod_right
        intro i hi
        exact (Nat.coprime_primes (hpr a) (hpr i)).mpr (fun h => ha (hinj h ▸ hi))
      have hsq : Squarefree (ps a * ∏ i ∈ s, ps i) :=
        (Nat.squarefree_mul hcop).mpr ⟨(hpr a).squarefree, ih.1⟩
      have hne1 : ps a ≠ 0 := (hpr a).ne_zero
      have hne2 : (∏ i ∈ s, ps i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (hpr i).ne_zero)
      have hpf : (ps a * ∏ i ∈ s, ps i).primeFactors = insert (ps a) (s.image ps) := by
        rw [Nat.primeFactors_mul hne1 hne2, (hpr a).primeFactors, ih.2, Finset.singleton_union]
      exact ⟨hsq, hpf⟩
  exact hgen Finset.univ

theorem refute_claim_7 : ¬ claim_7 := by
  intro hclaim
  obtain ⟨c, C, N₀, hc, hC, hspec⟩ := hclaim (1 / 2) (by norm_num) (by norm_num)
  set E₃ : ℝ := Real.exp (primeRecipSum 3 - mertensConst)
  have hE₃_pos : 0 < E₃ := Real.exp_pos _
  -- Check 0 < log (log 3) < 1
  have hlog3_gt1 : 1 < Real.log 3 := by
    have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_lt_log (Real.exp_pos 1) he_lt3
    rwa [Real.log_exp] at h
  have hloglog3_pos : 0 < Real.log (Real.log 3) := Real.log_pos hlog3_gt1
  have hloglog3_lt1 : Real.log (Real.log 3) < 1 := by
    have hlog3_lt2 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h := Real.log_lt_log (by linarith) (lt_of_le_of_lt hlog3_lt2 h2_lt_e)
    rwa [Real.log_exp] at h
  -- Pick r large enough
  let B₁ : ℝ := 1 + |N₀| / E₃
  let B₂ : ℝ := 2 * |Real.log E₃| + 10
  let B₃ : ℝ := (Real.log (max C 1) / c + 1) ^ 3 + |Real.log E₃| + 2
  let B₄ : ℝ := 18 / E₃ + 2
  let r : ℕ := max 10 (Nat.ceil (max B₁ (max B₂ (max B₃ B₄))))
  have hr10 : 10 ≤ r := le_max_left _ _
  have hr_ge_B : max B₁ (max B₂ (max B₃ B₄)) ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 10 _)
  have hrB1 : B₁ ≤ (r : ℝ) := (le_max_left _ _).trans hr_ge_B
  have hrB2 : B₂ ≤ (r : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hr_ge_B
  have hrB3 : B₃ ≤ (r : ℝ) := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hr_ge_B
  have hrB4 : B₄ ≤ (r : ℝ) := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hr_ge_B
  set N : ℝ := Real.exp (E₃ * Real.exp (r : ℝ))
  have hlogN : Real.log N = E₃ * Real.exp (r : ℝ) := Real.log_exp _
  have hloglogN : Real.log (Real.log N) = Real.log E₃ + (r : ℝ) := by
    rw [hlogN, Real.log_mul hE₃_pos.ne' (Real.exp_pos _).ne', Real.log_exp (r : ℝ)]
  have hN0_le : N₀ ≤ N := by
    have h1 : |N₀| ≤ E₃ * Real.exp (r : ℝ) := by
      have h2 : |N₀| / E₃ < Real.exp (r : ℝ) := by
        have hr_lt_exp : (r : ℝ) < Real.exp (r : ℝ) := by linarith [Real.add_one_le_exp (r : ℝ)]
        have : |N₀| / E₃ < (r : ℝ) := by dsimp only [B₁] at hrB1; linarith
        linarith
      linarith [(div_lt_iff₀ hE₃_pos).mp h2]
    have h2 : E₃ * Real.exp (r : ℝ) ≤ N := by
      dsimp only [N]; linarith [Real.add_one_le_exp (E₃ * Real.exp (r : ℝ))]
    linarith [le_abs_self N₀]
  have hllN_gt : (1 + (1 : ℝ) / 2) * Real.log (Real.log 3) < Real.log (Real.log N) := by
    rw [hloglogN]
    have habs : -|Real.log E₃| ≤ Real.log E₃ := neg_abs_le _
    dsimp only [B₂] at hrB2
    linarith
  have hu_eq : Real.log N / Real.exp (primeRecipSum 3 - mertensConst) = Real.exp (r : ℝ) := by
    rw [hlogN]; dsimp only [E₃]; exact mul_div_cancel_left₀ _ hE₃_pos.ne'
  have hlogu_eq : Real.log (Real.log N / Real.exp (primeRecipSum 3 - mertensConst)) = (r : ℝ) := by
    rw [hu_eq, Real.log_exp]
  have hspec_r := hspec N 3 r hN0_le hloglog3_pos hllN_gt (by omega)
    (by have : (10 : ℝ) ≤ (r : ℝ) := (by exact_mod_cast hr10); linarith)
    (by rw [hlogu_eq]; have : (10 : ℝ) ≤ (r : ℝ) := (by exact_mod_cast hr10); linarith)
    (by rw [hlogu_eq]; norm_num; have : (10 : ℝ) ≤ (r : ℝ) := (by exact_mod_cast hr10); linarith)
  dsimp only at hspec_r
  -- Show SrND r N 3 is nonempty via Bertrand primes
  obtain ⟨ps, hpr, hgt3, hmono, hle5⟩ := exists_increasing_primes_gt3 r
  have hinj : Function.Injective ps := StrictMono.injective (fun i j hij => hmono i j hij)
  obtain ⟨hsq, hpf⟩ := squarefree_prod_distinct_primes ps hpr hinj
  let m : ℕ := ∏ i : Fin r, ps i
  have hm_pos : 1 ≤ m := Finset.one_le_prod' (fun i _ => by have := hgt3 i; omega)
  have hm_lt_N : (m : ℝ) < N := by
    have hm_le : (m : ℝ) ≤ (5 : ℝ) ^ r * (2 : ℝ) ^ (r * r) := by
      have hnat : m ≤ 5 ^ r * 2 ^ (r * r) := by
        calc m = ∏ i : Fin r, ps i := rfl
          _ ≤ ∏ i : Fin r, (5 * 2 ^ i.1) := Finset.prod_le_prod' (fun i _ => hle5 i)
          _ = (∏ _i : Fin r, 5) * (∏ i : Fin r, 2 ^ i.1) := Finset.prod_mul_distrib
          _ = 5 ^ r * 2 ^ (∑ i : Fin r, i.1) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
          _ ≤ 5 ^ r * 2 ^ (r * r) := by
              apply Nat.mul_le_mul_left
              apply Nat.pow_le_pow_right (by norm_num)
              calc ∑ i : Fin r, i.1 ≤ ∑ _i : Fin r, r := Finset.sum_le_sum (fun i _ => i.2.le)
                _ = r * r := by simp
      exact_mod_cast hnat
    have hlog_le : Real.log ((5 : ℝ) ^ r * (2 : ℝ) ^ (r * r)) < E₃ * Real.exp (r : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have hlog5 : Real.log 5 ≤ 4 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num); linarith
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hr_R : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
      have hLHS : (r : ℝ) * Real.log 5 + ((r * r : ℕ) : ℝ) * Real.log 2 ≤ 3 * (r : ℝ) ^ 2 := by
        push_cast; nlinarith
      have htaylor : (r : ℝ) ^ 3 / 6 ≤ Real.exp (r : ℝ) := by
        have h := Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) 3
        simpa [Nat.factorial] using h
      have hRHS : 3 * (r : ℝ) ^ 2 < E₃ * ((r : ℝ) ^ 3 / 6) := by
        have h1 : 18 / E₃ < (r : ℝ) := by dsimp only [B₄] at hrB4; linarith
        have h2 : 18 < E₃ * (r : ℝ) := by linarith [(div_lt_iff₀ hE₃_pos).mp h1]
        have hr2_pos : 0 < (r : ℝ) ^ 2 := by positivity
        nlinarith
      nlinarith
    have h52_lt : (5 : ℝ) ^ r * (2 : ℝ) ^ (r * r) < N := by
      dsimp only [N]
      rw [← Real.exp_log (show (0 : ℝ) < (5 : ℝ) ^ r * (2 : ℝ) ^ (r * r) by positivity)]
      exact Real.exp_lt_exp.mpr hlog_le
    exact lt_of_le_of_lt hm_le h52_lt
  have hm_mem : m ∈ SrND r N 3 := by
    rw [mem_SrND]
    refine ⟨?_, hm_pos, hm_lt_N, hsq, ?_, ?_⟩
    · have : (m : ℝ) < (Nat.ceil N + 1 : ℕ) := by
        push_cast; linarith [Nat.le_ceil N]
      exact_mod_cast this
    · rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro p hp
      rw [hpf] at hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      have := hgt3 i
      exact_mod_cast (by omega : 3 ≤ ps i)
  have hSr_pos : 0 < (SrND r N 3).card := Finset.card_pos.mpr ⟨m, hm_mem⟩
  -- Show every k ≤ r satisfies r^(2/3) < |r - 0.5 * k|, hence bad = SrND r N 3
  have hall_bad : ∀ k ∈ Finset.range (r + 1),
      (r : ℝ) ^ ((2 : ℝ) / 3) < |(r : ℝ) - (0.5 : ℝ) * (k : ℝ)| := by
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkrR : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
    have hrR : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
    have hge_half : (0.5 : ℝ) * (r : ℝ) ≤ |(r : ℝ) - (0.5 : ℝ) * (k : ℝ)| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have hpow_lt : (r : ℝ) ^ ((2 : ℝ) / 3) < (0.5 : ℝ) * (r : ℝ) := by
      have hcube : ((r : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) < ((0.5 : ℝ) * (r : ℝ)) ^ (3 : ℝ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg r)]
        norm_num
        nlinarith
      by_contra hle
      push_neg at hle
      have hge := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 3)
      linarith
    exact lt_of_lt_of_le hpow_lt hge_half
  have hbad_eq : ((Finset.range (r + 1)).biUnion (fun k =>
      if (r : ℝ) ^ ((2 : ℝ) / 3) < |(r : ℝ) - (0.5 : ℝ) * (k : ℝ)| then SrkND r k N 3 else ∅)) =
      SrND r N 3 := by
    ext x
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨k, hk, hxk⟩
      rw [if_pos (hall_bad k hk), mem_SrkND] at hxk
      exact hxk.1
    · intro hx
      let N₁ : ℝ := Real.exp (Real.sqrt (Real.log N * Real.exp (primeRecipSum 3 - mertensConst)))
      let k := (x.primeFactors.filter (fun p : ℕ => (p : ℝ) < N₁)).card
      have hkr : k ≤ r := by
        have hpf_card : x.primeFactors.card = r := ((mem_SrND r N 3 x).mp hx).2.2.2.2.1
        calc k ≤ x.primeFactors.card := Finset.card_filter_le _ _
          _ = r := hpf_card
      refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkr), ?_⟩
      rw [if_pos (hall_bad k (Finset.mem_range.mpr (Nat.lt_succ_of_le hkr))), mem_SrkND]
      exact ⟨hx, rfl⟩
  rw [hbad_eq, div_self (by exact_mod_cast hSr_pos.ne' : ((SrND r N 3).card : ℝ) ≠ 0)] at hspec_r
  -- Show RHS < 1, contradiction!
  have hRHS_lt1 : C * Real.exp (-c * (Real.log (Real.log N)) ^ ((1 : ℝ) / 3)) < 1 := by
    have hllN_gt_cube : (Real.log (max C 1) / c + 1) ^ 3 < Real.log (Real.log N) := by
      rw [hloglogN]
      have habs : -|Real.log E₃| ≤ Real.log E₃ := neg_abs_le _
      dsimp only [B₃] at hrB3
      linarith
    have hbase_pos : 0 < Real.log (max C 1) / c + 1 := by
      have h1 : 0 ≤ Real.log (max C 1) := Real.log_nonneg (le_max_right C 1)
      positivity
    have hrt : Real.log (max C 1) / c + 1 < (Real.log (Real.log N)) ^ ((1 : ℝ) / 3) := by
      have h1 : ((Real.log (max C 1) / c + 1) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) <
          (Real.log (Real.log N)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow (pow_nonneg hbase_pos.le 3) hllN_gt_cube (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le] at h1
      norm_num at h1
      exact h1
    have hmul : Real.log (max C 1) + c < c * (Real.log (Real.log N)) ^ ((1 : ℝ) / 3) := by
      have := mul_lt_mul_of_pos_left hrt hc
      field_simp [hc.ne'] at this
      linarith
    have hexp : Real.exp (Real.log (max C 1) - c * (Real.log (Real.log N)) ^ ((1 : ℝ) / 3)) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    rw [Real.exp_sub, Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_right C 1)),
      div_eq_mul_inv, ← Real.exp_neg] at hexp
    have hCle : C ≤ max C 1 := le_max_left C 1
    have h2 : C * Real.exp (-c * (Real.log (Real.log N)) ^ ((1 : ℝ) / 3)) ≤
        max C 1 * Real.exp (-c * (Real.log (Real.log N)) ^ ((1 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_right hCle (Real.exp_pos _).le
    rw [← neg_mul] at hexp
    linarith
  linarith

end Audit.A3038
