import Mathlib

set_option autoImplicit false

namespace Audit.A2807

open Finset
open scoped Pointwise

-- ============================================================================
-- Definitions for claim_1 (Lemma 1.5: Lyndon words)
-- ============================================================================

def isLyndon {θ : ℕ} (u : List (Fin θ)) : Prop :=
  u ≠ [] ∧ ∀ v w : List (Fin θ), v ≠ [] → w ≠ [] → u = v ++ w → u < w

-- ============================================================================
-- Definitions for claim_2 (Remark 1.18: Cartan schemes, Weyl groupoids, roots)
-- ============================================================================

def isGenCartanMatrix {I : Type} [Fintype I] [DecidableEq I] (A : I → I → ℤ) : Prop :=
  (∀ i, A i i = 2) ∧
  (∀ i j, i ≠ j → A i j ≤ 0) ∧
  (∀ i j, A i j = 0 ↔ A j i = 0)

def isCartanScheme {I Xf : Type} [Fintype I] [DecidableEq I] [Nonempty Xf]
    (r : I → Xf → Xf) (A : Xf → I → I → ℤ) : Prop :=
  (∀ X, isGenCartanMatrix (A X)) ∧
  (∀ i X, r i (r i X) = X) ∧
  (∀ X i j, A (r i X) i j = A X i j)

def cartanRefl {I : Type} [Fintype I] [DecidableEq I]
    (A : I → I → ℤ) (i : I) (v : I → ℤ) : I → ℤ :=
  fun k => v k - if k = i then ∑ j : I, A i j * v j else 0

def weylSrc {I Xf : Type} (r : I → Xf → Xf) : Xf → List I → Xf
  | X, [] => X
  | X, i :: l => weylSrc r (r i X) l

def weylAct {I Xf : Type} [Fintype I] [DecidableEq I]
    (r : I → Xf → Xf) (A : Xf → I → I → ℤ) : Xf → List I → (I → ℤ) → (I → ℤ)
  | _, [], v => v
  | X, i :: l, v => cartanRefl (A (r i X)) i (weylAct r A (r i X) l v)

def isRootSystem {I Xf : Type} [Fintype I] [DecidableEq I] [Nonempty Xf]
    (r : I → Xf → Xf) (A : Xf → I → I → ℤ) (Δ : Xf → Set (I → ℤ)) : Prop :=
  isCartanScheme r A ∧
  (∀ X, Δ X = {v ∈ Δ X | ∀ k, 0 ≤ v k} ∪ {v | -v ∈ Δ X ∧ ∀ k, 0 ≤ (-v) k}) ∧
  (∀ i X, {v ∈ Δ X | ∃ c : ℤ, v = c • Pi.single i (1 : ℤ)} =
    {Pi.single i (1 : ℤ), -Pi.single i (1 : ℤ)}) ∧
  (∀ i X, cartanRefl (A X) i '' Δ X = Δ (r i X)) ∧
  (∀ i j, i ≠ j → ∀ X,
    let S := {v ∈ Δ X | ∃ a b : ℕ, v = (a : ℤ) • Pi.single i (1 : ℤ) + (b : ℤ) • Pi.single j (1 : ℤ)}
    S.Finite → ((fun Y => r i (r j Y))^[S.ncard] X = X))

def realRoots {I Xf : Type} [Fintype I] [DecidableEq I]
    (r : I → Xf → Xf) (A : Xf → I → I → ℤ) (X : Xf) : Set (I → ℤ) :=
  {v | ∃ (l : List I) (i : I), v = weylAct r A X l (Pi.single i (1 : ℤ))}

-- ============================================================================
-- Definitions for claim_3 (Lemma 3.5) and claim_4 (Lemma 3.7)
-- ============================================================================

def wordDeg {θ : ℕ} (w : FreeMonoid (Fin θ)) : Fin θ → ℕ :=
  fun i => (FreeMonoid.toList w).count i

noncomputable def toMA {k : Type} [Field k] {θ : ℕ} :
    FreeAlgebra k (Fin θ) ≃ₐ[k] MonoidAlgebra k (FreeMonoid (Fin θ)) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid

noncomputable def projDeg {k : Type} [Field k] {θ : ℕ}
    (α : Fin θ → ℕ) (x : FreeAlgebra k (Fin θ)) : FreeAlgebra k (Fin θ) :=
  toMA.symm ((MonoidAlgebra.coeffLinearEquiv k).symm
    (Finsupp.filter (fun w => wordDeg w = α) (toMA x).coeff))

def isHomogDeg {k : Type} [Field k] {θ : ℕ}
    (α : Fin θ → ℕ) (x : FreeAlgebra k (Fin θ)) : Prop :=
  ∀ w ∈ (toMA x).coeff.support, wordDeg w = α

def isHomogIdeal {k : Type} [Field k] {θ : ℕ}
    (I : TwoSidedIdeal (FreeAlgebra k (Fin θ))) : Prop :=
  ∀ x ∈ I, ∀ α : Fin θ → ℕ, projDeg α x ∈ I

def isMinHomogGenSet {k : Type} [Field k] {θ : ℕ}
    (I : TwoSidedIdeal (FreeAlgebra k (Fin θ))) (S : Set (FreeAlgebra k (Fin θ))) : Prop :=
  (∀ s ∈ S, ∃ α : Fin θ → ℕ, isHomogDeg α s) ∧
  TwoSidedIdeal.span S = I ∧
  (∀ s ∈ S, s ∉ TwoSidedIdeal.span (S \ {s}))

def idealStrictLower {k : Type} [Field k] {θ : ℕ}
    (S : Set (FreeAlgebra k (Fin θ))) (α : Fin θ → ℕ) :
    TwoSidedIdeal (FreeAlgebra k (Fin θ)) :=
  TwoSidedIdeal.span {s ∈ S | ∃ β : Fin θ → ℕ, (∀ i : Fin θ, β i < α i) ∧ isHomogDeg β s}

def bichar {k : Type} [Field k] {θ : ℕ}
    (q : Fin θ → Fin θ → k) (α β : Fin θ → ℕ) : k :=
  ∏ i : Fin θ, ∏ j : Fin θ, (q i j) ^ (α i * β j)

def qInt {k : Type} [Field k] (n : ℕ) (a : k) : k :=
  ∑ r ∈ Finset.range n, a ^ r

noncomputable def m_ij {k : Type} [Field k] {θ : ℕ}
    (q : Fin θ → Fin θ → k) (i j : Fin θ) : ℕ :=
  sInf {n : ℕ | qInt (n + 1) (q i i) * (1 - (q i i) ^ n * q i j * q j i) = 0}

def isCartanVertex {k : Type} [Field k] {θ : ℕ}
    (q : Fin θ → Fin θ → k) (p : Fin θ) : Prop :=
  ∀ j : Fin θ, j ≠ p → (q p p) ^ (m_ij q p j) * q p j * q j p = 1

noncomputable def adIter {k : Type} [Field k] {θ : ℕ}
    (q : Fin θ → Fin θ → k) (p i : Fin θ) : ℕ → FreeAlgebra k (Fin θ)
  | 0 => FreeAlgebra.ι k i
  | m + 1 =>
      let prev := adIter q p i m
      FreeAlgebra.ι k p * prev - ((q p p) ^ m * q p i) • (prev * FreeAlgebra.ι k p)

noncomputable def I_p_plus {k : Type} [Field k] {θ : ℕ}
    (q : Fin θ → Fin θ → k) (p : Fin θ) : TwoSidedIdeal (FreeAlgebra k (Fin θ)) :=
  TwoSidedIdeal.span
    ({x | ¬ isCartanVertex q p ∧ 0 < orderOf (q p p) ∧ x = (FreeAlgebra.ι k p) ^ (orderOf (q p p))} ∪
     {x | ∃ i : Fin θ, i ≠ p ∧ (orderOf (q p p) = 0 ∨ m_ij q p i + 1 < orderOf (q p p)) ∧
       x = adIter q p i (m_ij q p i + 1)})

abbrev algQuot (k : Type) {R : Type} [CommSemiring k] [Ring R] [Algebra k R] (I : TwoSidedIdeal R) : Type :=
  RingQuot (fun x y : R => x - y ∈ I)

noncomputable abbrev U_p_plus {k : Type} [Field k] {θ : ℕ}
    (q : Fin θ → Fin θ → k) (p : Fin θ) : Type :=
  algQuot k (I_p_plus q p)

def braidedBracket {k A : Type} [Field k] [Ring A] [Algebra k A] {θ : ℕ}
    (q : Fin θ → Fin θ → k) (α β : Fin θ → ℕ) (X Y : A) : A :=
  X * Y - (bichar q α β) • (Y * X)

-- ============================================================================
-- Claim statements
-- ============================================================================

/-- Lemma 1.5 -/
def claim_1 : Prop :=
  ∀ (θ : ℕ) (u : List (Fin θ)), u.length ≠ 1 →
    (isLyndon u ↔ ∃ u₁ u₂ : List (Fin θ), isLyndon u₁ ∧ isLyndon u₂ ∧ u₁ < u₂ ∧ u = u₁ ++ u₂)

/-- Remark 1.18 -/
def claim_2 : Prop :=
  ∀ (I Xf : Type) [Fintype I] [DecidableEq I] [Nonempty Xf]
    (r : I → Xf → Xf) (A : Xf → I → I → ℤ) (Δ : Xf → Set (I → ℤ)),
    isRootSystem r A Δ → ∀ X : Xf, realRoots r A X ⊆ Δ X

/-- Lemma 3.5 as printed (with strict coordinatewise order from line 1228) -/
def claim_3 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (θ : ℕ)
    (I : TwoSidedIdeal (FreeAlgebra k (Fin θ)))
    (S T : Set (FreeAlgebra k (Fin θ))),
    isHomogIdeal I →
    isMinHomogGenSet I S →
    isMinHomogGenSet I T →
    (∀ α : Fin θ → ℕ, ∀ s₁ ∈ S, ∀ s₂ ∈ S, isHomogDeg α s₁ → isHomogDeg α s₂ → s₁ = s₂) →
    (∀ α : Fin θ → ℕ, ∀ t₁ ∈ T, ∀ t₂ ∈ T, isHomogDeg α t₁ → isHomogDeg α t₂ → t₁ = t₂) →
    ∀ s ∈ S, ∀ α : Fin θ → ℕ, isHomogDeg α s →
      (∃ t ∈ T, isHomogDeg α t ∧ ∃ c : k, c ≠ 0 ∧ s - c • t ∈ idealStrictLower S α) ∧
      idealStrictLower S α = idealStrictLower T α

/-- Lemma 3.7 -/
def claim_4 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (θ : ℕ)
    (q : Fin θ → Fin θ → k) (_hq0 : ∀ i j, q i j ≠ 0)
    (_hm : ∀ i j : Fin θ, i ≠ j →
      ∃ n : ℕ, qInt (n + 1) (q i i) * (1 - (q i i) ^ n * q i j * q j i) = 0)
    (p : Fin θ)
    (I : TwoSidedIdeal (U_p_plus q p))
    (_hI : ∀ x : FreeAlgebra k (Fin θ),
      RingQuot.mkAlgHom k (fun a b : FreeAlgebra k (Fin θ) => a - b ∈ I_p_plus q p) x ∈ I →
      ∀ α : Fin θ → ℕ,
        RingQuot.mkAlgHom k (fun a b : FreeAlgebra k (Fin θ) => a - b ∈ I_p_plus q p) (projDeg α x) ∈ I)
    (β γ : Fin θ → ℕ)
    (Y Z : algQuot k I)
    (_hY : ∃ y : FreeAlgebra k (Fin θ), isHomogDeg β y ∧
      Y = RingQuot.mkAlgHom k (fun a b : U_p_plus q p => a - b ∈ I)
        (RingQuot.mkAlgHom k (fun a b : FreeAlgebra k (Fin θ) => a - b ∈ I_p_plus q p) y))
    (_hZ : ∃ z : FreeAlgebra k (Fin θ), isHomogDeg γ z ∧
      Z = RingQuot.mkAlgHom k (fun a b : U_p_plus q p => a - b ∈ I)
        (RingQuot.mkAlgHom k (fun a b : FreeAlgebra k (Fin θ) => a - b ∈ I_p_plus q p) z)),
    let Ep : algQuot k I :=
      RingQuot.mkAlgHom k (fun a b : U_p_plus q p => a - b ∈ I)
        (RingQuot.mkAlgHom k (fun a b : FreeAlgebra k (Fin θ) => a - b ∈ I_p_plus q p) (FreeAlgebra.ι k p))
    let αp : Fin θ → ℕ := Pi.single p 1
    braidedBracket q αp β Ep Y = 0 →
    braidedBracket q (αp + γ) β (braidedBracket q αp γ Ep Z) Y =
      braidedBracket q αp (γ + β) Ep (braidedBracket q γ β Z Y) ∧
    (bichar q αp β * bichar q β αp = 1 →
      (bichar q αp β) • braidedBracket q β (αp + γ) Y (braidedBracket q αp γ Ep Z) =
        braidedBracket q αp (β + γ) Ep (braidedBracket q β γ Y Z))

-- ============================================================================
-- Proof of claim_1 (Lemma 1.5: Lyndon word factorization)
-- ============================================================================

private lemma list_lt_append_right_of_ne_nil {α : Type} [LinearOrder α]
    (u w : List α) (hw : w ≠ []) : u < u ++ w := by
  induction u with
  | nil =>
    cases w with
    | nil => exact absurd rfl hw
    | cons b bs => exact List.nil_lt_cons b bs
  | cons a as ih =>
    exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, ih⟩)

private lemma list_append_lt_append_left {α : Type} [LinearOrder α]
    (p u v : List α) : p ++ u < p ++ v ↔ u < v := by
  induction p with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append, List.cons_lt_cons_iff, lt_self_iff_false, false_or, true_and, ih]

private lemma list_lt_append_of_not_prefix {α : Type} [LinearOrder α]
    {u v : List α} (huv : u < v) (hnp : ¬ u <+: v) (w₁ w₂ : List α) :
    u ++ w₁ < v ++ w₂ := by
  induction u generalizing v with
  | nil =>
    exact absurd (List.nil_prefix) hnp
  | cons a as ih =>
    cases v with
    | nil => exact absurd huv (by simp)
    | cons b bs =>
      rw [List.cons_lt_cons_iff] at huv
      rcases huv with hab | ⟨rfl, has⟩
      · exact List.cons_lt_cons_iff.mpr (Or.inl hab)
      · have hnp' : ¬ as <+: bs := fun hp => hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
        exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, ih has hnp'⟩)

private lemma list_lt_append_of_lt_len_ge {α : Type} [LinearOrder α]
    {u v : List α} (huv : u < v) (hlen : v.length ≤ u.length) (w₁ w₂ : List α) :
    u ++ w₁ < v ++ w₂ := by
  refine list_lt_append_of_not_prefix huv ?_ w₁ w₂
  intro hpref
  rcases hpref with ⟨r, rfl⟩
  have hr0 : r = [] := by
    have : u.length + r.length ≤ u.length := by simpa [List.length_append] using hlen
    have : r.length = 0 := by omega
    exact List.length_eq_zero_iff.mp this
  subst hr0
  simp at huv

private lemma list_append_eq_append_cases {α : Type} {a b c d : List α} (h : a ++ b = c ++ d) :
    (∃ r : List α, c = a ++ r ∧ b = r ++ d) ∨ (∃ r : List α, a = c ++ r ∧ d = r ++ b) := by
  induction a generalizing c with
  | nil =>
    exact Or.inl ⟨c, by simp, by simpa using h⟩
  | cons x xs ih =>
    cases c with
    | nil =>
      exact Or.inr ⟨x :: xs, by simp, by simpa using h.symm⟩
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, htail⟩
      rcases ih htail with ⟨r, rfl, hb⟩ | ⟨r, rfl, hd⟩
      · exact Or.inl ⟨r, rfl, hb⟩
      · exact Or.inr ⟨r, rfl, hd⟩

theorem prove_claim_1 : claim_1 := by
  intro θ u hlen1
  constructor
  · -- (→) If u is Lyndon with u.length ≠ 1, choose u₂ to be the smallest nonempty proper suffix
    rintro ⟨hu0, hlyn⟩
    have hlen2 : 2 ≤ u.length := by
      have : u.length ≠ 0 := fun h0 => hu0 (List.length_eq_zero_iff.mp h0)
      omega
    let idxs : Finset ℕ := (Finset.range u.length).filter (fun k => 1 ≤ k)
    have hidxs_ne : idxs.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl⟩⟩
    obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image idxs (fun i => u.drop i) hidxs_ne
    have hk1 : 1 ≤ k := (Finset.mem_filter.mp hk_mem).2
    have hku : k < u.length := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
    let u₁ : List (Fin θ) := u.take k
    let u₂ : List (Fin θ) := u.drop k
    have hu_eq : u = u₁ ++ u₂ := (List.take_append_drop k u).symm
    have hu₁_ne : u₁ ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp only [u₁, List.length_take, List.length_nil] at this
      omega
    have hu₂_ne : u₂ ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp only [u₂, List.length_drop, List.length_nil] at this
      omega
    have hmin_suf : ∀ v w : List (Fin θ), v ≠ [] → w ≠ [] → u = v ++ w → u₂ ≤ w := by
      intro v w hv hw heq
      have hvl1 : 1 ≤ v.length := Nat.pos_of_ne_zero (fun h0 => hv (List.length_eq_zero_iff.mp h0))
      have hwl1 : 1 ≤ w.length := Nat.pos_of_ne_zero (fun h0 => hw (List.length_eq_zero_iff.mp h0))
      have hvl_lt : v.length < u.length := by
        have := congrArg List.length heq
        rw [List.length_append] at this
        omega
      have hv_mem : v.length ∈ idxs :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvl_lt, hvl1⟩
      have hdrop : u.drop v.length = w := by rw [heq, List.drop_left]
      simpa [u₂, hdrop] using hk_min v.length hv_mem
    have hu₂_lyn : isLyndon u₂ := by
      refine ⟨hu₂_ne, fun v w hv hw heq => ?_⟩
      have hdecomp : u = (u₁ ++ v) ++ w := by rw [hu_eq, heq, List.append_assoc]
      have hle : u₂ ≤ w := hmin_suf (u₁ ++ v) w (by simp [hu₁_ne]) hw hdecomp
      have hne : u₂ ≠ w := by
        intro hweq
        have hlen := congrArg List.length heq
        rw [List.length_append, hweq] at hlen
        have : v.length = 0 := by omega
        exact hv (List.length_eq_zero_iff.mp this)
      exact lt_of_le_of_ne hle hne
    have hu₁_lyn : isLyndon u₁ := by
      refine ⟨hu₁_ne, fun p v hp hv heq => ?_⟩
      have hv_len : v.length < u₁.length := by
        have := congrArg List.length heq
        rw [List.length_append] at this
        have : 0 < p.length := Nat.pos_of_ne_zero (fun h0 => hp (List.length_eq_zero_iff.mp h0))
        omega
      have hu_lt_vu₂ : u₁ ++ u₂ < v ++ u₂ := by
        rw [← hu_eq]
        exact hlyn p (v ++ u₂) hp (by simp [hv]) (by rw [hu_eq, heq, List.append_assoc])
      rcases lt_trichotomy u₁ v with hlt | rfl | hgt
      · exact hlt
      · omega
      · by_cases hpref : v <+: u₁
        · rcases hpref with ⟨r, hr⟩
          have hr_ne : r ≠ [] := by
            intro hr0
            subst hr0
            simp only [List.append_nil] at hr
            rw [hr] at hv_len
            omega
          have hvu₂_lt : v ++ (r ++ u₂) < v ++ u₂ := by
            simpa [← hr, List.append_assoc] using hu_lt_vu₂
          have hru₂_lt : r ++ u₂ < u₂ := (list_append_lt_append_left v (r ++ u₂) u₂).mp hvu₂_lt
          have hru₂_ge : u₂ ≤ r ++ u₂ :=
            hmin_suf v (r ++ u₂) hv (by simp [hr_ne]) (by rw [hu_eq, ← hr, List.append_assoc])
          exact absurd (lt_of_le_of_lt hru₂_ge hru₂_lt) (lt_irrefl _)
        · have hv_lt : v ++ u₂ < u₁ ++ u₂ := list_lt_append_of_not_prefix hgt hpref u₂ u₂
          exact absurd (lt_trans hu_lt_vu₂ hv_lt) (lt_irrefl _)
    have hu₁_lt_u₂ : u₁ < u₂ := by
      have h1 : u₁ < u₁ ++ u₂ := list_lt_append_right_of_ne_nil u₁ u₂ hu₂_ne
      have h2 : u₁ ++ u₂ < u₂ := by rw [← hu_eq]; exact hlyn u₁ u₂ hu₁_ne hu₂_ne hu_eq
      exact lt_trans h1 h2
    exact ⟨u₁, u₂, hu₁_lyn, hu₂_lyn, hu₁_lt_u₂, hu_eq⟩
  · -- (←) If u = u₁ ++ u₂ with u₁, u₂ Lyndon and u₁ < u₂, then u is Lyndon
    rintro ⟨u₁, u₂, ⟨hu₁_ne, hu₁_lyn⟩, ⟨hu₂_ne, hu₂_lyn⟩, hu₁₂, rfl⟩
    have hu_lt_u₂ : u₁ ++ u₂ < u₂ := by
      by_cases hpref : u₁ <+: u₂
      · rcases hpref with ⟨r, hr⟩
        have hr_ne : r ≠ [] := by
          intro hr0
          subst hr0
          simp at hr
          exact lt_irrefl _ (hr ▸ hu₁₂)
        have hu₂_lt_r : u₂ < r := hu₂_lyn u₁ r hu₁_ne hr_ne hr.symm
        conv_rhs => rw [← hr]
        exact (list_append_lt_append_left u₁ u₂ r).mpr hu₂_lt_r
      · simpa using list_lt_append_of_not_prefix hu₁₂ hpref u₂ []
    refine ⟨by simp [hu₁_ne], fun v w hv hw heq => ?_⟩
    rcases list_append_eq_append_cases heq with ⟨r, rfl, hwr⟩ | ⟨r, hru₁, hdu⟩
    · -- w is a suffix of u₂: u₂ = r ++ w
      by_cases hr0 : r = []
      · subst hr0
        simp at hwr
        rw [← hwr]
        exact hu_lt_u₂
      · exact lt_trans hu_lt_u₂ (hu₂_lyn r w hr0 hw hwr)
    · -- v is an initial segment of u₁: u₁ = v ++ r, w = r ++ u₂
      by_cases hr0 : r = []
      · subst hr0
        simp at hdu
        rw [hdu]
        exact hu_lt_u₂
      · have hu₁_lt_r : u₁ < r := hu₁_lyn v r hv hr0 hru₁
        have hr_len : r.length ≤ u₁.length := by
          rw [hru₁, List.length_append]
          omega
        rw [hdu]
        exact list_lt_append_of_lt_len_ge hu₁_lt_r hr_len u₂ u₂

-- ============================================================================
-- Proof of claim_2 (Remark 1.18: real roots are contained in Δ^X)
-- ============================================================================

theorem prove_claim_2 : claim_2 := by
  intro I Xf _ _ _ r A Δ hRS X v hv
  rcases hRS with ⟨⟨_, hinv, _⟩, _, h2, h3, _⟩
  rcases hv with ⟨l, i, rfl⟩
  have hmem_simple : ∀ (Y : Xf) (j : I), Pi.single j (1 : ℤ) ∈ Δ Y := by
    intro Y j
    have h := h2 j Y
    have hin : Pi.single j (1 : ℤ) ∈ ({Pi.single j (1 : ℤ), -Pi.single j (1 : ℤ)} : Set (I → ℤ)) :=
      Set.mem_insert _ _
    rw [← h] at hin
    exact hin.1
  have hind : ∀ (l : List I) (Y : Xf) (w : I → ℤ),
      w ∈ Δ (weylSrc r Y l) → weylAct r A Y l w ∈ Δ Y := by
    intro l
    induction l with
    | nil =>
      intro Y w hw
      simpa [weylSrc, weylAct] using hw
    | cons j rest ih =>
      intro Y w hw
      have hw' : weylAct r A (r j Y) rest w ∈ Δ (r j Y) := ih (r j Y) w hw
      have hstep : cartanRefl (A (r j Y)) j (weylAct r A (r j Y) rest w) ∈ Δ (r j (r j Y)) := by
        rw [← h3 j (r j Y)]
        exact ⟨weylAct r A (r j Y) rest w, hw', rfl⟩
      simpa [weylAct, hinv j Y] using hstep
  exact hind l X (Pi.single i 1) (hmem_simple (weylSrc r X l) i)

-- ============================================================================
-- Refutation of claim_3 (Lemma 3.5 as printed, with line 1228 strict order)
-- ============================================================================

private lemma wordDeg_one {θ : ℕ} : wordDeg (1 : FreeMonoid (Fin θ)) = 0 := by
  ext i
  simp [wordDeg]

private lemma wordDeg_mul {θ : ℕ} (u v : FreeMonoid (Fin θ)) :
    wordDeg (u * v) = wordDeg u + wordDeg v := by
  ext i
  simp [wordDeg, List.count_append]

private lemma toMA_iota {k : Type} [Field k] {θ : ℕ} (i : Fin θ) :
    toMA (FreeAlgebra.ι k i) = MonoidAlgebra.single (FreeMonoid.of i) (1 : k) := by
  simp [toMA, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

private lemma projDeg_add {k : Type} [Field k] {θ : ℕ}
    (α : Fin θ → ℕ) (x y : FreeAlgebra k (Fin θ)) :
    projDeg α (x + y) = projDeg α x + projDeg α y := by
  simp only [projDeg, map_add, MonoidAlgebra.coeff_add, Finsupp.filter_add]

private lemma projDeg_smul {k : Type} [Field k] {θ : ℕ}
    (α : Fin θ → ℕ) (c : k) (x : FreeAlgebra k (Fin θ)) :
    projDeg α (c • x) = c • projDeg α x := by
  simp only [projDeg, map_smul, MonoidAlgebra.coeff_smul, Finsupp.filter_smul]

private lemma projDeg_neg {k : Type} [Field k] {θ : ℕ}
    (α : Fin θ → ℕ) (x : FreeAlgebra k (Fin θ)) :
    projDeg α (-x) = -projDeg α x := by
  simp only [projDeg, map_neg, MonoidAlgebra.coeff_neg, Finsupp.filter_neg]

private lemma homog_ideal_of_homog_gen {k : Type} [Field k] {θ : ℕ}
    (S : Set (FreeAlgebra k (Fin θ))) (hS : ∀ s ∈ S, ∃ β : Fin θ → ℕ, isHomogDeg β s) :
    isHomogIdeal (TwoSidedIdeal.span S) := by
  classical
  intro x hx
  rw [TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem z hz =>
    rcases hz with ⟨_, ⟨a, -, s, hs, rfl⟩, b, -, rfl⟩
    intro α
    obtain ⟨β, hβ⟩ := hS s hs
    have ha : a = ∑ u ∈ (toMA a).coeff.support,
        ((toMA a).coeff u) • toMA.symm (MonoidAlgebra.single u 1) := by
      apply toMA.injective
      rw [map_sum]
      simp only [map_smul, AlgEquiv.apply_symm_apply]
      apply (MonoidAlgebra.coeffLinearEquiv k).injective
      change (toMA a).coeff = _
      rw [map_sum]
      conv_lhs => rw [← Finsupp.sum_single (toMA a).coeff]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      simp only [map_smul]
      change Finsupp.single u ((toMA a).coeff u) = (toMA a).coeff u • (MonoidAlgebra.single u (1 : k)).coeff
      rw [MonoidAlgebra.coeff_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hb : b = ∑ v ∈ (toMA b).coeff.support,
        ((toMA b).coeff v) • toMA.symm (MonoidAlgebra.single v 1) := by
      apply toMA.injective
      rw [map_sum]
      simp only [map_smul, AlgEquiv.apply_symm_apply]
      apply (MonoidAlgebra.coeffLinearEquiv k).injective
      change (toMA b).coeff = _
      rw [map_sum]
      conv_lhs => rw [← Finsupp.sum_single (toMA b).coeff]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      simp only [map_smul]
      change Finsupp.single v ((toMA b).coeff v) = (toMA b).coeff v • (MonoidAlgebra.single v (1 : k)).coeff
      rw [MonoidAlgebra.coeff_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hmul : a * s * b = ∑ u ∈ (toMA a).coeff.support, ∑ v ∈ (toMA b).coeff.support,
        ((toMA a).coeff u * (toMA b).coeff v) • (toMA.symm (MonoidAlgebra.single u 1) * s *
          toMA.symm (MonoidAlgebra.single v 1)) := by
      conv_lhs => rw [ha, hb]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum,
        smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
      rw [mul_comm]
    change projDeg α (a * s * b) ∈ TwoSidedIdeal.span S
    rw [hmul]
    have hproj_sum : ∀ {ι : Type} (t : Finset ι) (f : ι → FreeAlgebra k (Fin θ)),
        projDeg α (∑ i ∈ t, f i) = ∑ i ∈ t, projDeg α (f i) := by
      intro ι t f
      induction t using Finset.cons_induction with
      | empty =>
        simp [projDeg, Finsupp.filter_zero]
      | cons i t hi ih => rw [Finset.sum_cons, Finset.sum_cons, projDeg_add, ih]
    rw [hproj_sum]
    refine sum_mem (fun u _ => ?_)
    rw [hproj_sum]
    refine sum_mem (fun v _ => ?_)
    rw [projDeg_smul]
    have hterm_homog : isHomogDeg (wordDeg u + β + wordDeg v)
        (toMA.symm (MonoidAlgebra.single u (1 : k)) * s *
          toMA.symm (MonoidAlgebra.single v (1 : k))) := by
      intro w hw
      have hma : toMA (toMA.symm (MonoidAlgebra.single u (1 : k)) * s *
          toMA.symm (MonoidAlgebra.single v (1 : k))) =
          MonoidAlgebra.single u (1 : k) * toMA s * MonoidAlgebra.single v (1 : k) := by
        simp
      rw [hma] at hw
      have h1 := MonoidAlgebra.support_coeff_mul_single_subset
        (MonoidAlgebra.single u (1 : k) * toMA s) (1 : k) v hw
      rcases Finset.mem_image.mp h1 with ⟨w1, hw1, rfl⟩
      have h2 := MonoidAlgebra.support_coeff_single_mul_subset (toMA s) (1 : k) u hw1
      rcases Finset.mem_image.mp h2 with ⟨w4, hw4, rfl⟩
      rw [wordDeg_mul, wordDeg_mul, hβ w4 hw4]
    by_cases heq : wordDeg u + β + wordDeg v = α
    · have hproj_eq : projDeg α (toMA.symm (MonoidAlgebra.single u (1 : k)) * s *
          toMA.symm (MonoidAlgebra.single v (1 : k))) =
          toMA.symm (MonoidAlgebra.single u (1 : k)) * s *
            toMA.symm (MonoidAlgebra.single v (1 : k)) := by
        simp only [projDeg]
        have hf : Finsupp.filter (fun w => wordDeg w = α)
            (toMA (toMA.symm (MonoidAlgebra.single u (1 : k)) * s *
              toMA.symm (MonoidAlgebra.single v (1 : k)))).coeff =
            (toMA (toMA.symm (MonoidAlgebra.single u (1 : k)) * s *
              toMA.symm (MonoidAlgebra.single v (1 : k)))).coeff := by
          ext w
          simp only [Finsupp.filter_apply]
          by_cases hmem : w ∈ (toMA (toMA.symm (MonoidAlgebra.single u (1 : k)) * s *
              toMA.symm (MonoidAlgebra.single v (1 : k)))).coeff.support
          · rw [if_pos ((hterm_homog w hmem).trans heq)]
          · rw [Finsupp.notMem_support_iff.mp hmem]; split_ifs <;> rfl
        rw [hf]
        change toMA.symm ((MonoidAlgebra.coeffLinearEquiv k).symm
          (MonoidAlgebra.coeffLinearEquiv k (toMA _))) = _
        rw [LinearEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
      rw [hproj_eq]
      have hmemI : toMA.symm (MonoidAlgebra.single u (1 : k)) * s *
          toMA.symm (MonoidAlgebra.single v (1 : k)) ∈ TwoSidedIdeal.span S :=
        TwoSidedIdeal.mul_mem_right _ _ _
          (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span hs))
      rw [Algebra.smul_def]
      exact TwoSidedIdeal.mul_mem_left _ _ _ hmemI
    · have hproj_zero : projDeg α (toMA.symm (MonoidAlgebra.single u (1 : k)) * s *
          toMA.symm (MonoidAlgebra.single v (1 : k))) = 0 := by
        simp only [projDeg]
        have hf : Finsupp.filter (fun w => wordDeg w = α)
            (toMA (toMA.symm (MonoidAlgebra.single u (1 : k)) * s *
              toMA.symm (MonoidAlgebra.single v (1 : k)))).coeff = 0 := by
          ext w
          simp only [Finsupp.filter_apply, Finsupp.coe_zero, Pi.zero_apply]
          by_cases hmem : w ∈ (toMA (toMA.symm (MonoidAlgebra.single u (1 : k)) * s *
              toMA.symm (MonoidAlgebra.single v (1 : k)))).coeff.support
          · rw [if_neg (fun h => heq ((hterm_homog w hmem).symm.trans h))]
          · rw [Finsupp.notMem_support_iff.mp hmem]; split_ifs <;> rfl
        rw [hf, map_zero, map_zero]
      rw [hproj_zero, smul_zero]
      exact zero_mem _
  | zero =>
    intro α
    have h0 : projDeg α (0 : FreeAlgebra k (Fin θ)) = 0 := by
      simp [projDeg, Finsupp.filter_zero]
    rw [h0]
    exact zero_mem _
  | add a b _ _ iha ihb => intro α; rw [projDeg_add]; exact add_mem (iha α) (ihb α)
  | neg a _ iha => intro α; rw [projDeg_neg]; exact neg_mem (iha α)

private lemma span_single_word_coeff_zero {k : Type} [Field k] {θ : ℕ}
    (w₀ w : FreeMonoid (Fin θ)) (hninf : ¬ (FreeMonoid.toList w₀) <:+: (FreeMonoid.toList w))
    (z : FreeAlgebra k (Fin θ))
    (hz : z ∈ TwoSidedIdeal.span ({toMA.symm (MonoidAlgebra.single w₀ (1 : k))} :
      Set (FreeAlgebra k (Fin θ)))) :
    (toMA z).coeff w = 0 := by
  classical
  rw [TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure] at hz
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨_, ⟨a, -, s, hs, rfl⟩, b, -, rfl⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    change (toMA (a * toMA.symm (MonoidAlgebra.single w₀ (1 : k)) * b)).coeff w = 0
    by_contra hne
    have hmem : w ∈ (toMA (a * toMA.symm (MonoidAlgebra.single w₀ (1 : k)) * b)).coeff.support :=
      Finsupp.mem_support_iff.mpr hne
    have hma : toMA (a * toMA.symm (MonoidAlgebra.single w₀ (1 : k)) * b) =
        toMA a * MonoidAlgebra.single w₀ (1 : k) * toMA b := by simp
    rw [hma] at hmem
    have h1 := MonoidAlgebra.support_coeff_mul_subset
      (toMA a * MonoidAlgebra.single w₀ (1 : k)) (toMA b) hmem
    rcases Finset.mem_mul.mp h1 with ⟨u1, hu1, u2, _, hw_eq⟩
    have h2 := MonoidAlgebra.support_coeff_mul_single_subset (toMA a) (1 : k) w₀ hu1
    rcases Finset.mem_image.mp h2 with ⟨u3, _, hu1_eq⟩
    have hw_list : FreeMonoid.toList w =
        FreeMonoid.toList u3 ++ FreeMonoid.toList w₀ ++ FreeMonoid.toList u2 := by
      rw [← hw_eq, ← hu1_eq]
      simp [FreeMonoid.toList_mul]
    exact hninf ⟨FreeMonoid.toList u3, FreeMonoid.toList u2, hw_list.symm⟩
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | neg x _ hx => simp [hx]

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  let w1 : FreeMonoid (Fin 2) := FreeMonoid.ofList [(0 : Fin 2), 0, 1]
  let w2 : FreeMonoid (Fin 2) := FreeMonoid.ofList [(0 : Fin 2), 1, 0, 1]
  let w3 : FreeMonoid (Fin 2) := FreeMonoid.ofList [(0 : Fin 2), 0, 1, 1]
  have hw21 : w2 ≠ w1 := fun heq => by
    have := congrArg FreeMonoid.toList heq; simp [w1, w2] at this
  have hw31 : w3 ≠ w1 := fun heq => by
    have := congrArg FreeMonoid.toList heq; simp [w1, w3] at this
  have hw32 : w3 ≠ w2 := fun heq => by
    have := congrArg FreeMonoid.toList heq; simp [w2, w3] at this
  have hw23 : w2 ≠ w3 := hw32.symm
  let s1 : FreeAlgebra ℂ (Fin 2) := toMA.symm (MonoidAlgebra.single w1 (1 : ℂ))
  let s2 : FreeAlgebra ℂ (Fin 2) := toMA.symm (MonoidAlgebra.single w2 (1 : ℂ))
  let s3 : FreeAlgebra ℂ (Fin 2) := toMA.symm (MonoidAlgebra.single w3 (1 : ℂ))
  let t2 : FreeAlgebra ℂ (Fin 2) := s2 + s3
  let S : Set (FreeAlgebra ℂ (Fin 2)) := {s1, s2}
  let T : Set (FreeAlgebra ℂ (Fin 2)) := {s1, t2}
  let I : TwoSidedIdeal (FreeAlgebra ℂ (Fin 2)) := TwoSidedIdeal.span S
  let α1 : Fin 2 → ℕ := ![2, 1]
  let α2 : Fin 2 → ℕ := ![2, 2]
  have hw1_deg : wordDeg w1 = α1 := by
    ext i; fin_cases i <;> simp [wordDeg, w1, α1]
  have hw2_deg : wordDeg w2 = α2 := by
    ext i; fin_cases i <;> simp [wordDeg, w2, α2]
  have hw3_deg : wordDeg w3 = α2 := by
    ext i; fin_cases i <;> simp [wordDeg, w3, α2]
  have hs1_hom : isHomogDeg α1 s1 := by
    intro w hw
    simp only [s1, AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_single] at hw
    have hw' : w = w1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    rw [hw', hw1_deg]
  have hs2_hom : isHomogDeg α2 s2 := by
    intro w hw
    simp only [s2, AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_single] at hw
    have hw' : w = w2 := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    rw [hw', hw2_deg]
  have ht2_hom : isHomogDeg α2 t2 := by
    intro w hw
    simp only [t2, s2, s3, map_add, AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_add,
      MonoidAlgebra.coeff_single] at hw
    classical
    have hsub := Finsupp.support_add hw
    rcases Finset.mem_union.mp hsub with hw' | hw'
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hw'), hw2_deg]
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hw'), hw3_deg]
  have hS_hom : ∀ s ∈ S, ∃ α, isHomogDeg α s := by
    rintro s (rfl | rfl)
    · exact ⟨α1, hs1_hom⟩
    · exact ⟨α2, hs2_hom⟩
  have hT_hom : ∀ t ∈ T, ∃ α, isHomogDeg α t := by
    rintro t (rfl | rfl)
    · exact ⟨α1, hs1_hom⟩
    · exact ⟨α2, ht2_hom⟩
  have hI_hom : isHomogIdeal I := homog_ideal_of_homog_gen S hS_hom
  have hs3_eq : s3 = s1 * FreeAlgebra.ι ℂ (1 : Fin 2) := by
    apply toMA.injective
    simp only [s3, s1, map_mul, AlgEquiv.apply_symm_apply, toMA_iota, MonoidAlgebra.single_mul_single,
      mul_one]
    congr 1
  have hspanT : TwoSidedIdeal.span T = I := by
    apply le_antisymm
    · refine TwoSidedIdeal.span_le.mpr ?_
      rintro x (rfl | rfl)
      · exact TwoSidedIdeal.subset_span (Set.mem_insert _ _)
      · rw [show t2 = s2 + s1 * FreeAlgebra.ι ℂ 1 by rw [← hs3_eq]]
        exact add_mem (TwoSidedIdeal.subset_span (Set.mem_insert_of_mem _ rfl))
          (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span (Set.mem_insert _ _)))
    · refine TwoSidedIdeal.span_le.mpr ?_
      rintro x (rfl | rfl)
      · exact TwoSidedIdeal.subset_span (Set.mem_insert _ _)
      · have hs2_eq : s2 = t2 - s1 * FreeAlgebra.ι ℂ 1 := by
          simp only [t2, ← hs3_eq]; abel
        rw [hs2_eq]
        exact sub_mem (TwoSidedIdeal.subset_span (Set.mem_insert_of_mem _ rfl))
          (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span (Set.mem_insert _ _)))
  have hne12 : s1 ≠ s2 := by
    intro heq
    have := congrArg (fun x => (toMA x).coeff w1) heq
    simp only [s1, s2, AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hw21.symm] at this
    exact one_ne_zero this
  have hne1t2 : s1 ≠ t2 := by
    intro heq
    have := congrArg (fun x => (toMA x).coeff w1) heq
    simp only [s1, t2, s2, s3, map_add, AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hw21.symm, Finsupp.single_eq_of_ne hw31.symm, add_zero] at this
    exact one_ne_zero this
  have hs1_not_in_s2 : s1 ∉ TwoSidedIdeal.span ({s2} : Set (FreeAlgebra ℂ (Fin 2))) := by
    intro hin
    have h0 := span_single_word_coeff_zero w2 w1 (by decide) s1 hin
    simp [s1, MonoidAlgebra.coeff_single] at h0
  have hs2_not_in_s1 : s2 ∉ TwoSidedIdeal.span ({s1} : Set (FreeAlgebra ℂ (Fin 2))) := by
    intro hin
    have h0 := span_single_word_coeff_zero w1 w2 (by decide) s2 hin
    simp [s2, MonoidAlgebra.coeff_single] at h0
  have ht2_not_in_s1 : t2 ∉ TwoSidedIdeal.span ({s1} : Set (FreeAlgebra ℂ (Fin 2))) := by
    intro hin
    have h0 := span_single_word_coeff_zero w1 w2 (by decide) t2 hin
    simp only [t2, s2, s3, map_add, AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hw32.symm, add_zero] at h0
    exact one_ne_zero h0
  have hs1_not_in_t2 : s1 ∉ TwoSidedIdeal.span ({t2} : Set (FreeAlgebra ℂ (Fin 2))) := by
    classical
    intro hin
    rw [TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure] at hin
    have hlen_zero : ∀ z ∈ AddSubgroup.closure
        (Set.univ * ({t2} : Set (FreeAlgebra ℂ (Fin 2))) * Set.univ),
        (toMA z).coeff w1 = 0 := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem x hx =>
        rcases hx with ⟨_, ⟨a, -, s, hs, rfl⟩, b, -, rfl⟩
        rw [Set.mem_singleton_iff] at hs
        subst hs
        change (toMA (a * t2 * b)).coeff w1 = 0
        by_contra hne
        have hmem : w1 ∈ (toMA (a * t2 * b)).coeff.support := Finsupp.mem_support_iff.mpr hne
        have hma : toMA (a * t2 * b) = toMA a * toMA t2 * toMA b := by simp
        rw [hma] at hmem
        have h1 := MonoidAlgebra.support_coeff_mul_subset (toMA a * toMA t2) (toMA b) hmem
        rcases Finset.mem_mul.mp h1 with ⟨u1, hu1, u2, _, hw_eq⟩
        have h2 := MonoidAlgebra.support_coeff_mul_subset (toMA a) (toMA t2) hu1
        rcases Finset.mem_mul.mp h2 with ⟨u3, _, u4, hu4, hu1_eq⟩
        have hu4_deg : wordDeg u4 = α2 := ht2_hom u4 hu4
        have hdeg_eq : wordDeg w1 = wordDeg u3 + wordDeg u4 + wordDeg u2 := by
          rw [← hw_eq, ← hu1_eq, wordDeg_mul, wordDeg_mul]
        have hcoord : wordDeg w1 1 = wordDeg u3 1 + wordDeg u4 1 + wordDeg u2 1 := by
          simpa using congrFun hdeg_eq 1
        rw [hw1_deg, hu4_deg] at hcoord
        simp only [α1, α2, Matrix.cons_val_one, Matrix.cons_val_zero] at hcoord
        omega
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | neg x _ hx => simp [hx]
    have h0 := hlen_zero s1 hin
    simp [s1, MonoidAlgebra.coeff_single] at h0
  have hS_min : isMinHomogGenSet I S := by
    refine ⟨hS_hom, rfl, ?_⟩
    rintro s (rfl | rfl)
    · have hdiff : S \ {s1} = {s2} := by
        ext x; simp only [S, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, hne⟩
          · exact absurd rfl hne
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hne12.symm⟩
      rw [hdiff]; exact hs1_not_in_s2
    · have hdiff : S \ {s2} = {s1} := by
        ext x; simp only [S, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, hne⟩
          · rfl
          · exact absurd rfl hne
        · rintro rfl; exact ⟨Or.inl rfl, hne12⟩
      rw [hdiff]; exact hs2_not_in_s1
  have hT_min : isMinHomogGenSet I T := by
    refine ⟨hT_hom, hspanT, ?_⟩
    rintro t (rfl | rfl)
    · have hdiff : T \ {s1} = {t2} := by
        ext x; simp only [T, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, hne⟩
          · exact absurd rfl hne
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hne1t2.symm⟩
      rw [hdiff]; exact hs1_not_in_t2
    · have hdiff : T \ {t2} = {s1} := by
        ext x; simp only [T, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, hne⟩
          · rfl
          · exact absurd rfl hne
        · rintro rfl; exact ⟨Or.inl rfl, hne1t2⟩
      rw [hdiff]; exact ht2_not_in_s1
  have hα_ne : α1 ≠ α2 := by decide
  have hS_uniq : ∀ α : Fin 2 → ℕ, ∀ x ∈ S, ∀ y ∈ S, isHomogDeg α x → isHomogDeg α y → x = y := by
    intro α x hx y hy hαx hαy
    have hdeg_eq : ∀ (z : FreeAlgebra ℂ (Fin 2)) (β₁ β₂ : Fin 2 → ℕ),
        isHomogDeg β₁ z → isHomogDeg β₂ z →
        (toMA z).coeff.support.Nonempty → β₁ = β₂ := by
      intro z β₁ β₂ h1 h2 ⟨w, hw⟩
      rw [← h1 w hw, h2 w hw]
    have hs1_supp : (toMA s1).coeff.support.Nonempty := ⟨w1, by simp [s1, MonoidAlgebra.coeff_single]⟩
    have hs2_supp : (toMA s2).coeff.support.Nonempty := ⟨w2, by simp [s2, MonoidAlgebra.coeff_single]⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact absurd ((hdeg_eq s1 α1 α hs1_hom hαx hs1_supp).trans
        (hdeg_eq s2 α α2 hαy hs2_hom hs2_supp)) hα_ne
    · exact absurd ((hdeg_eq s1 α1 α hs1_hom hαy hs1_supp).trans
        (hdeg_eq s2 α α2 hαx hs2_hom hs2_supp)) hα_ne
    · rfl
  have hT_uniq : ∀ α : Fin 2 → ℕ, ∀ x ∈ T, ∀ y ∈ T, isHomogDeg α x → isHomogDeg α y → x = y := by
    intro α x hx y hy hαx hαy
    have hdeg_eq : ∀ (z : FreeAlgebra ℂ (Fin 2)) (β₁ β₂ : Fin 2 → ℕ),
        isHomogDeg β₁ z → isHomogDeg β₂ z →
        (toMA z).coeff.support.Nonempty → β₁ = β₂ := by
      intro z β₁ β₂ h1 h2 ⟨w, hw⟩
      rw [← h1 w hw, h2 w hw]
    have hs1_supp : (toMA s1).coeff.support.Nonempty := ⟨w1, by simp [s1, MonoidAlgebra.coeff_single]⟩
    have ht2_supp : (toMA t2).coeff.support.Nonempty := by
      refine ⟨w2, Finsupp.mem_support_iff.mpr ?_⟩
      simp only [t2, s2, s3, map_add, AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_add,
        Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hw32.symm, add_zero]
      exact one_ne_zero
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact absurd ((hdeg_eq s1 α1 α hs1_hom hαx hs1_supp).trans
        (hdeg_eq t2 α α2 hαy ht2_hom ht2_supp)) hα_ne
    · exact absurd ((hdeg_eq s1 α1 α hs1_hom hαy hs1_supp).trans
        (hdeg_eq t2 α α2 hαx ht2_hom ht2_supp)) hα_ne
    · rfl
  have hres := h ℂ 2 I S T hI_hom hS_min hT_min hS_uniq hT_uniq s2
    (Set.mem_insert_of_mem _ rfl) α2 hs2_hom
  rcases hres.1 with ⟨t, htT, htα2, c, hc0, hmem⟩
  have hbot : idealStrictLower S α2 = ⊥ := by
    unfold idealStrictLower
    have hempty : {s ∈ S | ∃ β : Fin 2 → ℕ, (∀ i : Fin 2, β i < α2 i) ∧ isHomogDeg β s} = ∅ := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      rintro (rfl | rfl) β hlt hβ
      · have hw1_in : w1 ∈ (toMA s1).coeff.support := by simp [s1, MonoidAlgebra.coeff_single]
        have hβ1 : β 0 = 2 := by
          have := hβ w1 hw1_in
          rw [hw1_deg] at this
          simpa [α1] using congrFun this.symm 0
        have hlt0 := hlt 0
        simp only [α2, Matrix.cons_val_zero] at hlt0
        omega
      · have hw2_in : w2 ∈ (toMA s2).coeff.support := by simp [s2, MonoidAlgebra.coeff_single]
        have hβ2 : β 0 = 2 := by
          have := hβ w2 hw2_in
          rw [hw2_deg] at this
          simpa [α2] using congrFun this.symm 0
        have hlt0 := hlt 0
        simp only [α2, Matrix.cons_val_zero] at hlt0
        omega
    rw [hempty]
    exact le_antisymm (TwoSidedIdeal.span_le.mpr (Set.empty_subset _)) bot_le
  rw [hbot, TwoSidedIdeal.mem_bot] at hmem
  have ht_eq : t = t2 := by
    rcases htT with rfl | rfl
    · have hw1_in : w1 ∈ (toMA s1).coeff.support := by simp [s1, MonoidAlgebra.coeff_single]
      have := htα2 w1 hw1_in
      rw [hw1_deg] at this
      exact absurd this hα_ne
    · rfl
  subst ht_eq
  have heval := congrArg (fun x => (toMA x).coeff w3) hmem
  simp only [t2, s2, s3, map_sub, map_smul, map_add, map_zero, AlgEquiv.apply_symm_apply,
    MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_zero, MonoidAlgebra.coeff_single,
    Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hw23.symm, smul_eq_mul, zero_add, mul_one,
    zero_sub, neg_eq_zero] at heval
  exact hc0 heval

-- ============================================================================
-- Proof of claim_4 (Lemma 3.7: braided bracket identities)
-- ============================================================================

private lemma bichar_add_left {k : Type} [Field k] {θ : ℕ}
    (q : Fin θ → Fin θ → k) (α₁ α₂ β : Fin θ → ℕ) :
    bichar q (α₁ + α₂) β = bichar q α₁ β * bichar q α₂ β := by
  simp only [bichar, Pi.add_apply, add_mul, pow_add, Finset.prod_mul_distrib]

private lemma bichar_add_right {k : Type} [Field k] {θ : ℕ}
    (q : Fin θ → Fin θ → k) (α β₁ β₂ : Fin θ → ℕ) :
    bichar q α (β₁ + β₂) = bichar q α β₁ * bichar q α β₂ := by
  simp only [bichar, Pi.add_apply, mul_add, pow_add, Finset.prod_mul_distrib]

theorem prove_claim_4 : claim_4 := by
  intro k _ _ _ θ q _ _ p I _ β γ Y Z _ _ Ep αp hEY
  simp only [braidedBracket] at hEY ⊢
  have hEY_eq : Ep * Y = bichar q αp β • (Y * Ep) := sub_eq_zero.mp hEY
  have h1 :
      (Ep * Z - bichar q αp γ • (Z * Ep)) * Y -
        bichar q (αp + γ) β • (Y * (Ep * Z - bichar q αp γ • (Z * Ep))) =
      Ep * (Z * Y - bichar q γ β • (Y * Z)) -
        bichar q αp (γ + β) • ((Z * Y - bichar q γ β • (Y * Z)) * Ep) := by
    rw [bichar_add_left, bichar_add_right]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_assoc]
    rw [hEY_eq]
    simp only [mul_smul_comm, smul_smul]
    have hEY_back : (bichar q αp β * bichar q γ β) • (Y * (Ep * Z)) =
        bichar q γ β • (Ep * (Y * Z)) := by
      rw [mul_comm (bichar q αp β), mul_smul, ← mul_assoc, ← smul_mul_assoc, ← hEY_eq, mul_assoc]
    have hc1 : bichar q αp γ * bichar q αp β = bichar q αp β * bichar q αp γ := mul_comm _ _
    have hc2 : bichar q αp β * (bichar q γ β * bichar q αp γ) =
        bichar q αp γ * (bichar q αp β * bichar q γ β) := by ring
    rw [hEY_back, hc1, hc2]
    abel
  refine ⟨h1, ?_⟩
  intro hinv
  rw [bichar_add_right, bichar_add_right]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_assoc]
  rw [hEY_eq]
  simp only [mul_smul_comm, smul_smul]
  have hinv1 : bichar q αp β * (bichar q β αp * bichar q β γ) = bichar q β γ := by
    calc bichar q αp β * (bichar q β αp * bichar q β γ)
        = (bichar q αp β * bichar q β αp) * bichar q β γ := by ring
      _ = 1 * bichar q β γ := by rw [hinv]
      _ = bichar q β γ := one_mul _
  have hinv2 : bichar q αp β * (bichar q β αp * (bichar q β γ * bichar q αp γ)) * bichar q αp β =
      bichar q αp β * (bichar q αp γ * bichar q β γ) := by
    calc bichar q αp β * (bichar q β αp * (bichar q β γ * bichar q αp γ)) * bichar q αp β
        = (bichar q αp β * bichar q β αp) * (bichar q αp β * (bichar q αp γ * bichar q β γ)) := by ring
      _ = 1 * (bichar q αp β * (bichar q αp γ * bichar q β γ)) := by rw [hinv]
      _ = bichar q αp β * (bichar q αp γ * bichar q β γ) := one_mul _
  rw [hinv1, hinv2]
  have hEY_back : bichar q αp β • (Y * (Ep * Z)) = Ep * (Y * Z) := by
    rw [← mul_assoc, ← smul_mul_assoc, ← hEY_eq, mul_assoc]
  rw [hEY_back]
  abel

end Audit.A2807
