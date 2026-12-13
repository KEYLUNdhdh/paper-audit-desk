import Mathlib

set_option autoImplicit false

namespace Audit.A2948

open scoped BigOperators

/-! Formalization of selected conclusions from arXiv:0910.4148v2
(A finitary version of Gromov's polynomial growth theorem, Y. Shalom and T. Tao). -/

/-! ## Core Definitions (Definitions 1.1, 1.3, 6.1, Section 15) -/

/-- A finite non-empty symmetric subset of a group `G`, representing a finitely generated
subgroup `G' = Subgroup.closure S'`. -/
def IsFinGenSubgroup {G : Type*} [Group G] (S' : Finset G) : Prop :=
  S'.Nonempty ∧ ∀ s ∈ S', s⁻¹ ∈ S'

/-- A finite non-empty symmetric generating set of `G` (Definition 1.1). -/
def IsSymmetricGenSet {G : Type*} [Group G] (S : Finset G) : Prop :=
  IsFinGenSubgroup S ∧ Subgroup.closure (S : Set G) = ⊤

/-- Natural-number radius word ball `B_S(n)` of words of length at most `n` in `S`. -/
def wordBallNat {G : Type*} [Group G] [DecidableEq G] (S : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n + 1 => wordBallNat S n ∪ (wordBallNat S n).biUnion (fun x => S.image (fun s => x * s))

/-- Real-radius word ball `B_S(R)` (Definition 1.1). -/
noncomputable def wordBall {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (R : ℝ) : Finset G :=
  if 0 ≤ R then wordBallNat S ⌊R⌋₊ else ∅

/-- Word length `‖g‖_S = inf { n : g ∈ S^n }` (Definition 1.1). -/
noncomputable def wordLen {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (g : G) : ℕ :=
  sInf {n : ℕ | g ∈ wordBallNat S n}

/-- Left-translated ball `B(x, r) = x · B_S(r)`. -/
noncomputable def ballAt {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (x : G) (r : ℝ) : Finset G :=
  (wordBall S r).image (fun g => x * g)

/-- (R_0, d)-growth group (Definition 1.1): |B_S(R_0)| ≤ R_0^d. -/
def IsRDGrowth {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (R₀ d : ℝ) : Prop :=
  IsSymmetricGenSet S ∧ ((wordBall S R₀).card : ℝ) ≤ R₀ ^ d

/-- (R_0, d)-growth condition for a finitely generated subgroup (G', S') of G. -/
def IsSubgroupRDGrowth {G : Type*} [Group G] [DecidableEq G]
    (S' : Finset G) (R₀ d : ℝ) : Prop :=
  IsFinGenSubgroup S' ∧ ((wordBall S' R₀).card : ℝ) ≤ R₀ ^ d

/-- (K, R)-subgroup (G', S') of (G, S) (Definition 1.3), where G' = Subgroup.closure S'. -/
def IsKRSubgroup {G : Type*} [Group G] [DecidableEq G]
    (S S' : Finset G) (K R : ℝ) : Prop :=
  0 < K ∧ 0 < R ∧
  IsFinGenSubgroup S' ∧
  (∀ s' ∈ S', s' ∈ wordBall S R) ∧
  (∀ g ∈ wordBall S (K + 1), ∃ x ∈ wordBall S K, ∃ y ∈ wordBall S' K, g = x * y)

/-- (∞, R)-subgroup (G', S') of (G, S) (Definition 1.3). -/
def IsInfRSubgroup {G : Type*} [Group G] [DecidableEq G]
    (S S' : Finset G) (R : ℝ) : Prop :=
  0 < R ∧ IsFinGenSubgroup S' ∧ ∀ s' ∈ S', s' ∈ wordBall S R

/-- Squared gradient norm `|∇u(x)|^2 = ∑_{s ∈ S} |u(xs) - u(x)|^2` (Definition 6.1). -/
def gradNormSq {G : Type*} [Group G] (S : Finset G) (u : G → ℝ) (x : G) : ℝ :=
  ∑ s ∈ S, (u (x * s) - u x) ^ 2

/-- Gradient norm `|∇u(x)|` (Definition 6.1). -/
noncomputable def gradNorm {G : Type*} [Group G] (S : Finset G) (u : G → ℝ) (x : G) : ℝ :=
  Real.sqrt (gradNormSq S u x)

/-- Discrete Laplacian `Δu(x) = 2|S|u(x) - 2 ∑_{s ∈ S} u(xs)` (Definition 6.1). -/
def laplacian {G : Type*} [Group G] (S : Finset G) (u : G → ℝ) (x : G) : ℝ :=
  2 * (S.card : ℝ) * u x - 2 * ∑ s ∈ S, u (x * s)

/-- ε-harmonic Lipschitz function on (G, S) (Definition 6.1). -/
def IsEpsHarmonicLip {G : Type*} [Group G] (S : Finset G) (eps : ℝ) (u : G → ℝ) : Prop :=
  (∀ x : G, gradNorm S u x ≤ 1) ∧ (∀ x : G, |laplacian S u x| ≤ eps)

/-- Discrete `ℓ^2`-norm on a finite subset `B ⊆ G`. -/
noncomputable def l2Norm {G : Type*} (B : Finset G) (f : G → ℝ) : ℝ :=
  Real.sqrt (∑ y ∈ B, (f y) ^ 2)

/-- Average value `f_B = (1/|B|) ∑_{y ∈ B} f(y)` on a finite subset `B ⊆ G`. -/
noncomputable def avgOn {G : Type*} (B : Finset G) (f : G → ℝ) : ℝ :=
  (∑ y ∈ B, f y) / (B.card : ℝ)

/-- Polycyclic group: admits a finite subnormal series with cyclic factors. -/
def IsPolycyclic (G : Type*) [Group G] : Prop :=
  ∃ (k : ℕ) (H : Fin (k + 1) → Subgroup G),
    H 0 = ⊥ ∧ H (Fin.last k) = ⊤ ∧
    ∀ (i : Fin k),
      H i.castSucc ≤ H i.succ ∧
      ∃ (_ : ((H i.castSucc).subgroupOf (H i.succ)).Normal),
        IsCyclic ((H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ))

/-- Additive word ball `B_S(n)` for an additive abelian group `G`. -/
def addWordBallNat {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) : ℕ → Finset G
  | 0 => {0}
  | n + 1 => addWordBallNat S n ∪ (addWordBallNat S n).biUnion (fun x => S.image (fun s => x + s))

/-- Real-radius additive word ball `B_S(R)`. -/
noncomputable def addWordBall {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (R : ℝ) : Finset G :=
  if 0 ≤ R then addWordBallNat S ⌊R⌋₊ else ∅

/-- Symmetric generating set `{±e_1, ..., ±e_D}` from a tuple of generators. -/
def symAddGen {G : Type*} [AddCommGroup G] [DecidableEq G] {D : ℕ}
    (e : Fin D → G) : Finset G :=
  Finset.univ.image e ∪ Finset.univ.image (fun i => -e i)

/-- Additive (K, R)-subgroup predicate (Definition 1.3 in additive form). -/
def IsAddKRSubgroup {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S S' : Finset G) (K R : ℝ) : Prop :=
  0 < K ∧ 0 < R ∧
  S'.Nonempty ∧ (∀ s ∈ S', -s ∈ S') ∧
  (∀ s' ∈ S', s' ∈ addWordBall S R) ∧
  (∀ g ∈ addWordBall S (K + 1), ∃ x ∈ addWordBall S K, ∃ y ∈ addWordBall S' K, g = x + y)

/-- `M`-torsion-freeness of an additive generating tuple `f : Fin D' → G` (Section 15.2). -/
def IsMTorsionFree {G : Type*} [AddCommGroup G] {D' : ℕ}
    (f : Fin D' → G) (M : ℝ) : Prop :=
  ∀ n₁ n₂ : Fin D' → ℤ,
    (∑ i : Fin D', |(n₁ i : ℝ)|) ≤ M →
    (∑ i : Fin D', |(n₂ i : ℝ)|) ≤ M →
    (∑ i : Fin D', n₁ i • f i) = (∑ i : Fin D', n₂ i • f i) →
    n₁ = n₂

/-! ## Formal Statements of Claims 1 through 10 -/

/-- Lemma 4.1 (Transitivity of quantitative finite index, as printed). -/
def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S S' S'' : Finset G) (K R K' R' : ℝ),
    IsSymmetricGenSet S →
    IsKRSubgroup S S' K R →
    IsKRSubgroup S' S'' K' R' →
    IsKRSubgroup S S'' (K * K' * (K + R * K' + 1)) (R * R')

/-- Lemma 4.2 (Generator reduction of (R_0, d)-growth groups). -/
def claim_2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d κ R₀ : ℝ), 1 ≤ d → 0 < κ → κ < 1 → (100 : ℝ) ^ (1 / κ) ≤ R₀ →
    ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
      IsRDGrowth S R₀ d →
      ∃ S' : Finset G,
        IsKRSubgroup S S' (R₀ ^ κ) (R₀ ^ κ) ∧
        (S'.card : ℝ) ≤ C ^ (d / κ) ∧
        IsSubgroupRDGrowth S' (R₀ ^ (1 - κ)) (d / (1 - κ)) ∧
        ∀ g : G, ∃ h ∈ Subgroup.closure (S' : Set G), ∃ b ∈ wordBall S (R₀ ^ κ), g = h * b

/-- Lemma 4.7 (Generator reduction for a commutator group, as printed). -/
def claim_3 : Prop :=
  ∃ C : ℝ,
    ∀ (d κ R₀ : ℝ), 1 ≤ d → 0 < κ → κ < 1 → C * d ^ (C / κ) ≤ R₀ →
    ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
      IsRDGrowth S R₀ d →
      ∃ S' : Finset G,
        IsFinGenSubgroup S' ∧
        Subgroup.closure (S' : Set G) = commutator G ∧
        (∀ x ∈ S', ∃ e ∈ S, ∃ e' ∈ S, ∃ g ∈ wordBall S ((1 / 2 : ℝ) * R₀ ^ κ - 4),
          x = g * (e * e' * e⁻¹ * e'⁻¹) * g⁻¹) ∧
        IsInfRSubgroup S S' (R₀ ^ κ) ∧
        IsSubgroupRDGrowth S' (R₀ ^ (1 - κ)) (d / (1 - κ))

/-- Lemma 4.8 (Qualitative finite index implies quantitative finite index). -/
def claim_4 : Prop :=
  ∀ (d I : ℝ), 1 ≤ d → 1 ≤ I →
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G) (G' : Subgroup G),
    IsSymmetricGenSet S →
    G'.FiniteIndex → (G'.index : ℝ) ≤ I →
    ∃ S' : Finset G,
      Subgroup.closure (S' : Set G) = G' ∧
      (∀ s' ∈ S', s' ∈ wordBall S (2 * I + 1)) ∧
      IsKRSubgroup S S' (2 * I + 1) (2 * I + 1)

/-- Lemma 5.1 (Sublinear growth case). -/
def claim_5 : Prop :=
  ∀ (R d : ℝ), 0 < d → d < 1 → 1 < R →
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    IsRDGrowth S R d →
    (∀ g : G, g ∈ wordBall S R) ∧
    ∃ _ : Fintype G, (Nat.card G : ℝ) ≤ R ^ d

/-- Lemma 7.2 (Poincare inequality). -/
def claim_6 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    IsSymmetricGenSet S →
    ∀ (f : G → ℝ) (x : G) (r : ℝ), 1 ≤ r →
      l2Norm (ballAt S x r) (fun y => f y - avgOn (ballAt S x r) f) ≤
        2 * r * (((wordBall S (2 * r)).card : ℝ) / ((wordBall S r).card : ℝ)) *
          l2Norm (ballAt S x (3 * r)) (gradNorm S f)

/-- Lemma 7.3 (Reverse Poincare inequality). -/
def claim_7 : Prop :=
  ∃ (C α : ℝ), 0 < C ∧ 0 < α ∧
    ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
      IsSymmetricGenSet S →
      ∀ (eps : ℝ), 0 < eps →
      ∀ (f : G → ℝ), IsEpsHarmonicLip S eps f →
      ∀ (x : G) (r : ℝ), 1 ≤ r →
        l2Norm (ballAt S x r) (gradNorm S f) ≤
          C * (S.card : ℝ) ^ α *
            ((1 / r) * l2Norm (ballAt S x (2 * r)) f +
              eps * r * Real.sqrt ((wordBall S (2 * r)).card : ℝ))

/-- Proposition 12.1 (Slow growth of iterated conjugation). -/
def claim_8 : Prop :=
  ∃ (C C₁ : ℝ), 0 < C ∧ 0 < C₁ ∧
    ∀ (R₀ d : ℝ), 1 ≤ R₀ → 1 ≤ d → C ^ d ≤ R₀ →
    ∀ (G : Type) [Group G] [DecidableEq G]
      (H : Subgroup G) [H.Normal] (S S_H : Finset G) (e : G),
      IsFinGenSubgroup S_H →
      Subgroup.closure (S_H : Set G) = H →
      S = S_H ∪ {e, e⁻¹} →
      Subgroup.zpowers (QuotientGroup.mk e : G ⧸ H) = ⊤ →
      IsRDGrowth S R₀ d →
      ∃ S_tilde : Finset G,
        IsFinGenSubgroup S_tilde ∧
        Subgroup.closure (S_tilde : Set G) = H ∧
        (∀ x ∈ S_tilde, x ∈ wordBall S (R₀ ^ ((1 : ℝ) / 10)) ∧ x ∈ H) ∧
        ∀ (n : ℤ) (h : G), h ∈ H →
          (wordLen S_tilde (e ^ n * h * e ^ (-n)) : ℝ) ≤
            C₁ * Real.exp (|(n : ℝ)| / R₀ ^ ((1 : ℝ) / 100)) * (wordLen S_tilde h : ℝ)

/-- Lemma 15.4 (Index of normal polycyclic core). -/
def claim_9 : Prop :=
  ∀ (G : Type) [Group G] (G' : Subgroup G) (I J : ℕ),
    G'.FiniteIndex → G'.index ≤ I →
    ∀ (G'' : Subgroup G'), G''.Normal → G''.FiniteIndex → G''.index ≤ J →
      IsPolycyclic G'' →
      ∃ (H : Subgroup G), H.Normal ∧ H.FiniteIndex ∧ H.index ≤ Nat.factorial (I * J) ∧ IsPolycyclic H

/-- Lemma 15.8 (Quantitative location of an M-torsion-free group, as printed). -/
def claim_10 : Prop :=
  ∃ C : (ℝ → ℝ) → ℕ → ℝ,
    ∀ (F : ℝ → ℝ), (∀ x : ℝ, 0 < x → 0 < F x) →
    ∀ (D : ℕ), 1 ≤ D →
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (e : Fin D → G),
      AddSubgroup.closure (symAddGen e : Set G) = ⊤ →
      ∃ (M : ℕ), 1 ≤ M ∧ (M : ℝ) ≤ C F D ∧
        ∃ (D' : ℕ), 1 ≤ D' ∧ D' ≤ D ∧
          ∃ (f : Fin D' → G),
            IsAddKRSubgroup (symAddGen e) (symAddGen f) (M : ℝ) 1 ∧
            IsMTorsionFree f (F (M : ℝ))

/-! ## Shared Word-Ball and Word-Length Helper Lemmas -/

private lemma one_mem_wordBallNat {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) : ∀ n : ℕ, 1 ∈ wordBallNat S n
  | 0 => by simp [wordBallNat]
  | n + 1 => Finset.mem_union_left _ (one_mem_wordBallNat S n)

private lemma wordBallNat_mono {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) {m n : ℕ} (h : m ≤ n) : wordBallNat S m ⊆ wordBallNat S n := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

private lemma mem_wordBallNat_succ_iff {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (n : ℕ) (g : G) :
    g ∈ wordBallNat S (n + 1) ↔
      g ∈ wordBallNat S n ∨ ∃ x ∈ wordBallNat S n, ∃ s ∈ S, x * s = g := by
  simp only [wordBallNat, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]

private lemma mem_wordBallNat_one_of_mem {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} {s : G} (hs : s ∈ S) : s ∈ wordBallNat S 1 := by
  rw [mem_wordBallNat_succ_iff]
  right
  exact ⟨1, one_mem_wordBallNat S 0, s, hs, one_mul s⟩

private lemma mul_mem_wordBallNat_succ {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} {x s : G} {n : ℕ} (hx : x ∈ wordBallNat S n) (hs : s ∈ S) :
    x * s ∈ wordBallNat S (n + 1) := by
  rw [mem_wordBallNat_succ_iff]
  exact Or.inr ⟨x, hx, s, hs, rfl⟩

private lemma mem_wordBallNat_iff_list {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) : ∀ (n : ℕ) (g : G),
      g ∈ wordBallNat S n ↔
        ∃ l : List G, l.length ≤ n ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g
  | 0, g => by
    constructor
    · intro hg
      simp only [wordBallNat, Finset.mem_singleton] at hg
      exact ⟨[], le_rfl, by simp, hg.symm⟩
    · rintro ⟨l, hl, _, hprod⟩
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
      subst hl0
      simp [wordBallNat, hprod.symm]
  | n + 1, g => by
    rw [mem_wordBallNat_succ_iff]
    constructor
    · rintro (hg | ⟨x, hx, s, hs, rfl⟩)
      · obtain ⟨l, hl, hmem, hprod⟩ := (mem_wordBallNat_iff_list S n g).mp hg
        exact ⟨l, hl.trans (Nat.le_succ n), hmem, hprod⟩
      · obtain ⟨l, hl, hmem, hprod⟩ := (mem_wordBallNat_iff_list S n x).mp hx
        refine ⟨l ++ [s], ?_, ?_, ?_⟩
        · simp; omega
        · intro t ht
          simp only [List.mem_append, List.mem_singleton] at ht
          rcases ht with ht | rfl
          · exact hmem t ht
          · exact hs
        · simp [hprod]
    · rintro ⟨l, hl, hmem, hprod⟩
      cases h : l.reverse with
      | nil =>
        have hl0 : l = [] := List.reverse_eq_nil_iff.mp h
        subst hl0
        left; rw [← hprod]; exact one_mem_wordBallNat S n
      | cons s r =>
        have hleq : l = r.reverse ++ [s] := by
          have := congrArg List.reverse h
          simpa using this
        have hlen : r.reverse.length ≤ n := by
          have : (r.reverse ++ [s]).length ≤ n + 1 := hleq ▸ hl
          simp only [List.length_append, List.length_singleton] at this
          omega
        right
        refine ⟨r.reverse.prod, ?_, s, ?_, ?_⟩
        · rw [mem_wordBallNat_iff_list]
          refine ⟨r.reverse, hlen, ?_, rfl⟩
          intro t ht
          apply hmem
          rw [hleq]; exact List.mem_append_left _ ht
        · apply hmem
          rw [hleq]; exact List.mem_append_right _ (by simp)
        · rw [← hprod, hleq]; simp

private lemma mul_mem_wordBallNat {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} {a b : G} {m n : ℕ}
    (ha : a ∈ wordBallNat S m) (hb : b ∈ wordBallNat S n) :
    a * b ∈ wordBallNat S (m + n) := by
  rw [mem_wordBallNat_iff_list] at ha hb ⊢
  rcases ha with ⟨l1, hl1, hm1, hp1⟩
  rcases hb with ⟨l2, hl2, hm2, hp2⟩
  refine ⟨l1 ++ l2, by simp; omega, ?_, by simp [hp1, hp2]⟩
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact hm1 s h
  · exact hm2 s h

private lemma inv_mem_wordBallNat {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {g : G} {n : ℕ}
    (hg : g ∈ wordBallNat S n) : g⁻¹ ∈ wordBallNat S n := by
  rw [mem_wordBallNat_iff_list] at hg ⊢
  rcases hg with ⟨l, hl, hm, hp⟩
  refine ⟨l.reverse.map (·⁻¹), by simp [hl], ?_, ?_⟩
  · intro s hs
    rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    exact hsym t (hm t (List.mem_reverse.mp ht))
  · rw [← hp]
    clear hl hm hp
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, List.prod_cons, mul_inv_rev, ih]

private lemma wordBallNat_split {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} {m n : ℕ} {g : G} (hg : g ∈ wordBallNat S (m + n)) :
    ∃ a ∈ wordBallNat S m, ∃ b ∈ wordBallNat S n, g = a * b := by
  rw [mem_wordBallNat_iff_list] at hg
  rcases hg with ⟨l, hl, hm, hp⟩
  refine ⟨(l.take m).prod, ?_, (l.drop m).prod, ?_, ?_⟩
  · rw [mem_wordBallNat_iff_list]
    exact ⟨l.take m, List.length_take_le m l, fun s hs => hm s (List.mem_of_mem_take hs), rfl⟩
  · rw [mem_wordBallNat_iff_list]
    refine ⟨l.drop m, ?_, fun s hs => hm s (List.mem_of_mem_drop hs), rfl⟩
    simp; omega
  · rw [← List.prod_append, List.take_append_drop, hp]

private lemma wordBallNat_sub_closure {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} {n : ℕ} {g : G} (hg : g ∈ wordBallNat S n) :
    g ∈ Subgroup.closure (S : Set G) := by
  rw [mem_wordBallNat_iff_list] at hg
  rcases hg with ⟨l, _, hm, rfl⟩
  exact Subgroup.list_prod_mem _ fun s hs => Subgroup.subset_closure (hm s hs)

private lemma mem_closure_iff_exists_wordBallNat {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (g : G) :
    g ∈ Subgroup.closure (S : Set G) ↔ ∃ n : ℕ, g ∈ wordBallNat S n := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact ⟨1, mem_wordBallNat_one_of_mem hx⟩
    | one => exact ⟨0, one_mem_wordBallNat S 0⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨m, hm⟩
      rcases ihy with ⟨n, hn⟩
      exact ⟨m + n, mul_mem_wordBallNat hm hn⟩
    | inv x _ ihx =>
      rcases ihx with ⟨m, hm⟩
      exact ⟨m, inv_mem_wordBallNat hsym hm⟩
  · rintro ⟨n, hn⟩
    exact wordBallNat_sub_closure hn

private lemma exists_wordBallNat_of_gen {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} (hgen : IsSymmetricGenSet S) (g : G) :
    ∃ n : ℕ, g ∈ wordBallNat S n := by
  have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hgen.2]; trivial
  exact (mem_closure_iff_exists_wordBallNat hgen.1.2 g).mp hg

private lemma wordBallNat_sub_of_gen_sub {G : Type*} [Group G] [DecidableEq G]
    {S S' : Finset G} {r : ℕ} (hsub : ∀ s' ∈ S', s' ∈ wordBallNat S r) :
    ∀ n : ℕ, wordBallNat S' n ⊆ wordBallNat S (n * r)
  | 0 => by
    intro g hg
    simp only [wordBallNat, Finset.mem_singleton] at hg
    subst hg
    exact one_mem_wordBallNat S (0 * r)
  | n + 1 => by
    intro g hg
    rw [mem_wordBallNat_succ_iff] at hg
    rcases hg with hg | ⟨x, hx, s', hs', rfl⟩
    · exact wordBallNat_mono S (Nat.mul_le_mul_right r (Nat.le_succ n))
        (wordBallNat_sub_of_gen_sub hsub n hg)
    · rw [Nat.succ_mul]
      exact mul_mem_wordBallNat (wordBallNat_sub_of_gen_sub hsub n hx) (hsub s' hs')

private lemma wordBall_mono {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) : wordBall S R₁ ⊆ wordBall S R₂ := by
  dsimp only [wordBall]
  split_ifs with h1 h2
  · exact wordBallNat_mono S (Nat.floor_mono h)
  · exfalso; exact h2 (h1.trans h)
  · exact Finset.empty_subset _
  · exact Finset.Subset.rfl

private lemma one_mem_wordBall {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) {R : ℝ} (hR : 0 ≤ R) : 1 ∈ wordBall S R := by
  rw [wordBall, if_pos hR]
  exact one_mem_wordBallNat S _

private lemma inv_mem_wordBall {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {R : ℝ} {g : G} (hg : g ∈ wordBall S R) :
    g⁻¹ ∈ wordBall S R := by
  dsimp only [wordBall] at hg ⊢
  split_ifs at hg ⊢ with hR
  · exact inv_mem_wordBallNat hsym hg
  · simp at hg

private lemma wordBall_card_pos {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) {R : ℝ} (hR : 0 ≤ R) : 0 < (wordBall S R).card :=
  Finset.card_pos.mpr ⟨1, one_mem_wordBall S hR⟩

private lemma wordBallNat_stabilize {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} {r : ℕ} (hstab : wordBallNat S (r + 1) = wordBallNat S r) :
    ∀ k : ℕ, r ≤ k → wordBallNat S k = wordBallNat S r := by
  intro k hk
  induction hk with
  | refl => rfl
  | @step m hm ih =>
    ext g
    rw [mem_wordBallNat_succ_iff, ih]
    constructor
    · rintro (hg | ⟨x, hx, s, hs, rfl⟩)
      · exact hg
      · rw [← hstab, mem_wordBallNat_succ_iff]
        exact Or.inr ⟨x, hx, s, hs, rfl⟩
    · intro hg
      exact Or.inl hg

private lemma wordLen_mem_wordBallNat {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} {g : G} (h : ∃ n : ℕ, g ∈ wordBallNat S n) :
    g ∈ wordBallNat S (wordLen S g) :=
  Nat.sInf_mem (s := {n : ℕ | g ∈ wordBallNat S n}) h

private lemma wordLen_le_iff {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} {g : G} {n : ℕ} (h : ∃ m : ℕ, g ∈ wordBallNat S m) :
    wordLen S g ≤ n ↔ g ∈ wordBallNat S n := by
  constructor
  · intro hle
    exact wordBallNat_mono S hle (wordLen_mem_wordBallNat h)
  · intro hg
    exact Nat.sInf_le hg

private lemma wordLen_one {G : Type*} [Group G] [DecidableEq G] (S : Finset G) :
    wordLen S 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le (one_mem_wordBallNat S 0)

private lemma wordLen_map_le {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (f : G →* G) (k : ℕ)
    (hf : ∀ s ∈ S, f s ∈ wordBallNat S k)
    {g : G} (hg : g ∈ Subgroup.closure (S : Set G)) :
    wordLen S (f g) ≤ k * wordLen S g := by
  have hex : ∃ n, g ∈ wordBallNat S n := (mem_closure_iff_exists_wordBallNat hsym g).mp hg
  have hmem := wordLen_mem_wordBallNat hex
  rw [mem_wordBallNat_iff_list] at hmem
  rcases hmem with ⟨l, hl, hm, hprod⟩
  have hfg : f g ∈ wordBallNat S (k * l.length) := by
    rw [← hprod]
    clear hl hprod
    induction l with
    | nil => simp [one_mem_wordBallNat]
    | cons s t ih =>
      rw [List.prod_cons, map_mul, List.length_cons, Nat.mul_succ, add_comm]
      exact mul_mem_wordBallNat (hf s (hm s (by simp))) (ih fun u hu => hm u (by simp [hu]))
  exact Nat.sInf_le (wordBallNat_mono S (Nat.mul_le_mul_left k hl) hfg)

private lemma prod_lt_prod_range : ∀ (m : ℕ) (a b : ℕ → ℝ), 0 < m →
    (∀ i < m, 0 ≤ a i) → (∀ i < m, a i < b i) →
    ∏ i ∈ Finset.range m, a i < ∏ i ∈ Finset.range m, b i
  | 0, _, _, hm, _, _ => absurd hm (by omega)
  | 1, a, b, _, _, hlt => by simpa using hlt 0 (by omega)
  | m + 2, a, b, _, hnn, hlt => by
    rw [Finset.prod_range_succ a (m + 1), Finset.prod_range_succ b (m + 1)]
    have hprev := prod_lt_prod_range (m + 1) a b (by omega)
      (fun i hi => hnn i (by omega)) (fun i hi => hlt i (by omega))
    have hnn_prod : 0 ≤ ∏ i ∈ Finset.range (m + 1), a i :=
      Finset.prod_nonneg fun i hi => hnn i (by have := Finset.mem_range.mp hi; omega)
    have hpos_b : 0 < b (m + 1) := lt_of_le_of_lt (hnn (m + 1) (by omega)) (hlt (m + 1) (by omega))
    have hstep1 : (∏ i ∈ Finset.range (m + 1), a i) * a (m + 1) ≤
        (∏ i ∈ Finset.range (m + 1), a i) * b (m + 1) :=
      mul_le_mul_of_nonneg_left (hlt (m + 1) (by omega)).le hnn_prod
    have hstep2 : (∏ i ∈ Finset.range (m + 1), a i) * b (m + 1) <
        (∏ i ∈ Finset.range (m + 1), b i) * b (m + 1) :=
      mul_lt_mul_of_pos_right hprev hpos_b
    exact lt_of_le_of_lt hstep1 hstep2

/-! ## Refutation of claim_1 (Lemma 4.1) -/

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  let G := Multiplicative (ZMod 2)
  let e1 : G := Multiplicative.ofAdd (1 : ZMod 2)
  let S : Finset G := {e1}
  let S' : Finset G := {1}
  have hS_gen : IsSymmetricGenSet S := by
    refine ⟨⟨⟨e1, by simp [S]⟩, ?_⟩, ?_⟩
    · intro s hs
      simp only [S, Finset.mem_singleton] at hs
      subst hs
      have hinv : e1⁻¹ = e1 := by
        change Multiplicative.ofAdd (-(1 : ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2)
        decide
      simp [S, hinv]
    · rw [eq_top_iff]
      intro g _
      have hg : g = 1 ∨ g = e1 := by
        change Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1
        generalize ht : Multiplicative.toAdd g = t
        fin_cases t
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hg with rfl | rfl
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (by simp [S])
  have hB1 : ∀ g : G, g ∈ wordBall S 1 := by
    intro g
    have hg : g = 1 ∨ g = e1 := by
      change Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1
      generalize ht : Multiplicative.toAdd g = t
      fin_cases t
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [wordBall, if_pos (by norm_num : (0 : ℝ) ≤ 1)]
    have hf : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
    rw [hf]
    rcases hg with rfl | rfl
    · exact one_mem_wordBallNat S 1
    · exact mem_wordBallNat_one_of_mem (by simp [S])
  have hKR1 : IsKRSubgroup S S' 1 1 := by
    refine ⟨by norm_num, by norm_num, ⟨⟨1, by simp [S']⟩, ?_⟩, ?_, ?_⟩
    · intro s hs; simp only [S', Finset.mem_singleton] at hs; subst hs; simp [S']
    · intro s' hs'; simp only [S', Finset.mem_singleton] at hs'; subst hs'
      exact one_mem_wordBall S (by norm_num)
    · intro g _
      exact ⟨g, hB1 g, 1, one_mem_wordBall S' (by norm_num), (mul_one g).symm⟩
  have hB_triv : ∀ (R : ℝ), 0 ≤ R → ∀ x ∈ wordBall S' R, x = 1 := by
    intro R hR x hx
    rw [wordBall, if_pos hR] at hx
    rw [mem_wordBallNat_iff_list] at hx
    rcases hx with ⟨l, _, hm, rfl⟩
    have htriv : ∀ m : List G, (∀ s ∈ m, s ∈ S') → m.prod = 1 := by
      intro m
      induction m with
      | nil => intro _; rfl
      | cons a t ih =>
        intro hm'
        have ha : a = 1 := by simpa [S'] using hm' a (by simp)
        rw [List.prod_cons, ha, one_mul]
        exact ih (fun u hu => hm' u (List.mem_cons_of_mem a hu))
    exact htriv l hm
  have hKR2 : IsKRSubgroup S' S' (1 / 10) (1 / 10) := by
    refine ⟨by norm_num, by norm_num, ⟨⟨1, by simp [S']⟩, ?_⟩, ?_, ?_⟩
    · intro s hs; simp only [S', Finset.mem_singleton] at hs; subst hs; simp [S']
    · intro s' hs'; simp only [S', Finset.mem_singleton] at hs'; subst hs'
      exact one_mem_wordBall S' (by norm_num)
    · intro g hg
      have hg1 : g = 1 := hB_triv (1 / 10 + 1) (by norm_num) g hg
      subst hg1
      exact ⟨1, one_mem_wordBall S' (by norm_num), 1, one_mem_wordBall S' (by norm_num),
        (mul_one 1).symm⟩
  have hres := h G S S' S' 1 1 (1 / 10) (1 / 10) hS_gen hKR1 hKR2
  rcases hres with ⟨_, _, _, _, hcov⟩
  have hK : (1 : ℝ) * (1 / 10) * (1 + 1 * (1 / 10) + 1) = 21 / 100 := by norm_num
  rw [hK] at hcov
  have he1_mem : e1 ∈ wordBall S (21 / 100 + 1) := by
    exact wordBall_mono S (by norm_num : (1 : ℝ) ≤ 21 / 100 + 1) (hB1 e1)
  obtain ⟨x, hx, y, hy, heq⟩ := hcov e1 he1_mem
  have hx1 : x = 1 := by
    rw [wordBall, if_pos (by norm_num : (0 : ℝ) ≤ 21 / 100)] at hx
    have hf : ⌊(21 / 100 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    rw [hf] at hx
    simpa [wordBallNat] using hx
  have hy1 : y = 1 := hB_triv (21 / 100) (by norm_num) y hy
  rw [hx1, hy1, mul_one] at heq
  have hne : e1 ≠ 1 := by
    intro hc
    have : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd hc
    revert this; decide
  exact hne heq

/-! ## Proof of claim_2 (Lemma 4.2) -/

theorem prove_claim_2 : claim_2 := by
  refine ⟨64, by norm_num, ?_⟩
  intro d κ R₀ hd hκ0 hκ1 hR0 G _ _ S hgrowth
  rcases hgrowth with ⟨hSgen, hcardR0⟩
  have hR0_pos : 0 < R₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hR0
  have hR0k_ge : (100 : ℝ) ≤ R₀ ^ κ := by
    calc (100 : ℝ) = ((100 : ℝ) ^ (1 / κ)) ^ κ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hκ0.ne', Real.rpow_one]
      _ ≤ R₀ ^ κ := Real.rpow_le_rpow (by positivity) hR0 hκ0.le
  have hR0k_pos : 0 < R₀ ^ κ := lt_of_lt_of_le (by norm_num) hR0k_ge
  have hR0_ge_one : 1 ≤ R₀ := by
    have h1 : (1 : ℝ) ≤ (100 : ℝ) ^ (1 / κ) := Real.one_le_rpow (by norm_num) (by positivity)
    exact h1.trans hR0
  have hR0k_le_R0 : R₀ ^ κ ≤ R₀ := by
    calc R₀ ^ κ ≤ R₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR0_ge_one hκ1.le
      _ = R₀ := Real.rpow_one R₀
  let k : ℕ := ⌊Real.log (R₀ ^ κ) / Real.log 10⌋₊
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hdiv_ge2 : (2 : ℝ) ≤ Real.log (R₀ ^ κ) / Real.log 10 := by
    rw [le_div_iff₀ hlog10_pos]
    have h100 : Real.log 100 = 2 * Real.log 10 := by
      rw [show (100 : ℝ) = 10 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    rw [← h100]
    exact Real.log_le_log (by norm_num) hR0k_ge
  have hk2 : 2 ≤ k := by
    exact Nat.le_floor hdiv_ge2
  have hk_pos : 0 < k := by omega
  have h10k_le : ((10 ^ k : ℕ) : ℝ) ≤ R₀ ^ κ := by
    have hk_le : (k : ℝ) ≤ Real.log (R₀ ^ κ) / Real.log 10 := Nat.floor_le (by linarith)
    have hmul : (k : ℝ) * Real.log 10 ≤ Real.log (R₀ ^ κ) := (le_div_iff₀ hlog10_pos).mp hk_le
    rw [← Real.exp_log hR0k_pos]
    calc ((10 ^ k : ℕ) : ℝ) = (10 : ℝ) ^ k := by push_cast; rfl
      _ = Real.exp ((k : ℝ) * Real.log 10) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
      _ ≤ Real.exp (Real.log (R₀ ^ κ)) := Real.exp_le_exp.mpr hmul
  have hR0k_lt : R₀ ^ κ < ((10 ^ (k + 1) : ℕ) : ℝ) := by
    have hlt : Real.log (R₀ ^ κ) / Real.log 10 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : Real.log (R₀ ^ κ) < ((k : ℝ) + 1) * Real.log 10 := (div_lt_iff₀ hlog10_pos).mp hlt
    rw [← Real.exp_log hR0k_pos]
    calc Real.exp (Real.log (R₀ ^ κ)) < Real.exp (((k : ℝ) + 1) * Real.log 10) :=
          Real.exp_lt_exp.mpr hmul
      _ = ((10 ^ (k + 1) : ℕ) : ℝ) := by
          push_cast
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Nat.cast_add_one, mul_comm]
  -- Pigeonhole on scales 10^j for 0 ≤ j < k
  have hex_j : ∃ j < k,
      ((wordBallNat S (10 ^ (j + 1))).card : ℝ) ≤
        R₀ ^ (d / (k : ℝ)) * ((wordBallNat S (10 ^ j)).card : ℝ) := by
    by_contra hno
    push_neg at hno
    have hprod_gt : (R₀ ^ (d / (k : ℝ))) ^ k <
        ∏ j ∈ Finset.range k,
          (((wordBallNat S (10 ^ (j + 1))).card : ℝ) / ((wordBallNat S (10 ^ j)).card : ℝ)) := by
      have hcard_pos : ∀ j : ℕ, (0 : ℝ) < ((wordBallNat S (10 ^ j)).card : ℝ) := fun j =>
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, one_mem_wordBallNat S _⟩)
      calc (R₀ ^ (d / (k : ℝ))) ^ k
          = ∏ _j ∈ Finset.range k, R₀ ^ (d / (k : ℝ)) := by
              rw [Finset.prod_const, Finset.card_range]
        _ < ∏ j ∈ Finset.range k,
              (((wordBallNat S (10 ^ (j + 1))).card : ℝ) / ((wordBallNat S (10 ^ j)).card : ℝ)) := by
            refine prod_lt_prod_range k _ _ hk_pos (fun _ _ => by positivity) (fun j hj => ?_)
            rw [lt_div_iff₀ (hcard_pos j)]
            exact hno j hj
    have htele : ∏ j ∈ Finset.range k,
          (((wordBallNat S (10 ^ (j + 1))).card : ℝ) / ((wordBallNat S (10 ^ j)).card : ℝ)) =
        ((wordBallNat S (10 ^ k)).card : ℝ) / ((wordBallNat S 1).card : ℝ) := by
      have hcard_ne : ∀ j : ℕ, ((wordBallNat S (10 ^ j)).card : ℝ) ≠ 0 := fun j =>
        (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, one_mem_wordBallNat S _⟩)).ne'
      clear hprod_gt hno h10k_le hR0k_lt hk2 hk_pos
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.prod_empty, pow_zero]
        exact (div_self (hcard_ne 0)).symm
      | succ m ih =>
        rw [Finset.prod_range_succ, ih]
        field_simp [hcard_ne m, hcard_ne 0]
    rw [htele] at hprod_gt
    have hpow_eq : (R₀ ^ (d / (k : ℝ))) ^ k = R₀ ^ d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0_pos.le]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      rw [div_mul_cancel₀ d hk_ne]
    rw [hpow_eq] at hprod_gt
    have hle_R0 : ((wordBallNat S (10 ^ k)).card : ℝ) ≤ R₀ ^ d := by
      have hsub : wordBallNat S (10 ^ k) ⊆ wordBall S R₀ := by
        rw [wordBall, if_pos hR0_pos.le]
        exact wordBallNat_mono S (Nat.le_floor (h10k_le.trans hR0k_le_R0))
      calc ((wordBallNat S (10 ^ k)).card : ℝ)
          ≤ ((wordBall S R₀).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ R₀ ^ d := hcardR0
    have hden_ge1 : (1 : ℝ) ≤ ((wordBallNat S 1).card : ℝ) :=
      Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨1, one_mem_wordBallNat S 1⟩)
    have hdiv_le : ((wordBallNat S (10 ^ k)).card : ℝ) / ((wordBallNat S 1).card : ℝ) ≤ R₀ ^ d :=
      (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    linarith
  rcases hex_j with ⟨j, hjk, hdoub⟩
  let r : ℕ := 10 ^ j
  have hr_pos : 1 ≤ r := Nat.one_le_pow j 10 (by norm_num)
  have h10r_le : (10 * r : ℕ) ≤ 10 ^ k := by
    calc 10 * r = 10 ^ (j + 1) := by dsimp only [r]; ring
      _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hjk
  have h10r_real : ((10 * r : ℕ) : ℝ) ≤ R₀ ^ κ :=
    (Nat.cast_le.mpr h10r_le).trans h10k_le
  have hR0dk_le : R₀ ^ (d / (k : ℝ)) ≤ (32 : ℝ) ^ (d / κ) := by
    have hk1_le : ((k : ℝ) + 1) ≤ (3 / 2 : ℝ) * (k : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
      linarith
    have hR0_bound : R₀ ^ κ ≤ (10 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) := by
      calc R₀ ^ κ ≤ ((10 ^ (k + 1) : ℕ) : ℝ) := hR0k_lt.le
        _ = (10 : ℝ) ^ ((k : ℝ) + 1) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; push_cast; rfl
        _ ≤ (10 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hk1_le
    have hexp_pos : 0 < d / (κ * (k : ℝ)) := by positivity
    have h1 := Real.rpow_le_rpow hR0k_pos.le hR0_bound hexp_pos.le
    rw [← Real.rpow_mul hR0_pos.le, ← Real.rpow_mul (by norm_num)] at h1
    have hlhs_exp : κ * (d / (κ * (k : ℝ))) = d / (k : ℝ) := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      field_simp [hκ0.ne', hk_ne]
    have hrhs_exp : (3 / 2 : ℝ) * (k : ℝ) * (d / (κ * (k : ℝ))) = (3 / 2 : ℝ) * (d / κ) := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      field_simp [hκ0.ne', hk_ne]
    rw [hlhs_exp, hrhs_exp] at h1
    refine h1.trans ?_
    rw [Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have h10_3 : ((10 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) ≤ (32 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) ((3 : ℝ) / 2)]
  -- Maximal disjoint packing X ⊆ B_S(4r)
  let valid : Finset (Finset G) :=
    (wordBallNat S (4 * r)).powerset.filter fun X =>
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
        Disjoint ((wordBallNat S r).image (fun u => x * u))
                 ((wordBallNat S r).image (fun u => y * u))
  have hempty_mem : (∅ : Finset G) ∈ valid := by
    simp [valid]
  obtain ⟨X, hXmem, hXmax⟩ := Finset.exists_max_image valid Finset.card ⟨∅, hempty_mem⟩
  have hXsub : X ⊆ wordBallNat S (4 * r) :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hXmem).1
  have hXdisj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      Disjoint ((wordBallNat S r).image (fun u => x * u))
               ((wordBallNat S r).image (fun u => y * u)) :=
    (Finset.mem_filter.mp hXmem).2
  have hXne : X.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h1mem : ({1} : Finset G) ∈ valid := by
      simp only [valid, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
      refine ⟨one_mem_wordBallNat S (4 * r), ?_⟩
      intro x hx y hy hxy
      simp only [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    have hle := hXmax {1} h1mem
    rw [hne] at hle
    norm_num at hle
  have hXcov : ∀ y ∈ wordBallNat S (4 * r),
      ∃ x ∈ X, ∃ w ∈ wordBallNat S (2 * r), y = x * w := by
    intro y hy
    by_cases hyX : y ∈ X
    · exact ⟨y, hyX, 1, one_mem_wordBallNat S (2 * r), (mul_one y).symm⟩
    · have hnot : insert y X ∉ valid := by
        intro hins
        have hle := hXmax (insert y X) hins
        rw [Finset.card_insert_of_notMem hyX] at hle
        omega
      have hsub_ins : insert y X ⊆ wordBallNat S (4 * r) :=
        Finset.insert_subset_iff.mpr ⟨hy, hXsub⟩
      have hex_overlap : ∃ x ∈ X,
          ¬ Disjoint ((wordBallNat S r).image (fun u => y * u))
                     ((wordBallNat S r).image (fun u => x * u)) := by
        by_contra hall
        push_neg at hall
        apply hnot
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨hsub_ins, ?_⟩
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haX <;>
        rcases Finset.mem_insert.mp hb with rfl | hbX
        · exact absurd rfl hab
        · exact hall b hbX
        · exact (hall a haX).symm
        · exact hXdisj a haX b hbX hab
      rcases hex_overlap with ⟨x, hxX, hnd⟩
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨z, hz1, hz2⟩
      rcases Finset.mem_image.mp hz1 with ⟨u, hu, hzu⟩
      rcases Finset.mem_image.mp hz2 with ⟨v, hv, hzv⟩
      refine ⟨x, hxX, v * u⁻¹, ?_, ?_⟩
      · rw [show 2 * r = r + r by ring]
        exact mul_mem_wordBallNat hv (inv_mem_wordBallNat hSgen.1.2 hu)
      · have heq : y * u = x * v := hzu.trans hzv.symm
        calc y = (y * u) * u⁻¹ := by group
          _ = (x * v) * u⁻¹ := by rw [heq]
          _ = x * (v * u⁻¹) := by group
  have hXcard : (X.card : ℝ) ≤ (32 : ℝ) ^ (d / κ) := by
    have hbi_sub : X.biUnion (fun x => (wordBallNat S r).image (fun u => x * u)) ⊆
        wordBallNat S (10 * r) := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨x, hxX, hz'⟩
      rcases Finset.mem_image.mp hz' with ⟨u, hu, rfl⟩
      exact wordBallNat_mono S (by omega : 4 * r + r ≤ 10 * r)
        (mul_mem_wordBallNat (hXsub hxX) hu)
    have hbi_card : (X.biUnion (fun x => (wordBallNat S r).image (fun u => x * u))).card =
        X.card * (wordBallNat S r).card := by
      rw [Finset.card_biUnion (fun x hx y hy hxy => hXdisj x hx y hy hxy)]
      have hci : ∀ x ∈ X, ((wordBallNat S r).image (fun u => x * u)).card = (wordBallNat S r).card :=
        fun x _ => Finset.card_image_of_injective _ (mul_right_injective x)
      rw [Finset.sum_congr rfl hci, Finset.sum_const, smul_eq_mul]
    have hmul_le : (X.card : ℝ) * ((wordBallNat S r).card : ℝ) ≤
        ((wordBallNat S (10 * r)).card : ℝ) := by
      exact_mod_cast (hbi_card ▸ Finset.card_le_card hbi_sub)
    have h10eq : 10 * r = 10 ^ (j + 1) := by dsimp only [r]; ring
    rw [h10eq] at hmul_le
    have hcard_r_pos : (0 : ℝ) < ((wordBallNat S r).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, one_mem_wordBallNat S r⟩)
    have h1 : (X.card : ℝ) * ((wordBallNat S r).card : ℝ) ≤
        R₀ ^ (d / (k : ℝ)) * ((wordBallNat S r).card : ℝ) := hmul_le.trans hdoub
    have h2 : (X.card : ℝ) ≤ R₀ ^ (d / (k : ℝ)) := le_of_mul_le_mul_right h1 hcard_r_pos
    exact h2.trans hR0dk_le
  let S' : Finset G := X ∪ X.image (·⁻¹)
  have hS'_fg : IsFinGenSubgroup S' := by
    refine ⟨hXne.mono Finset.subset_union_left, ?_⟩
    intro s hs
    rcases Finset.mem_union.mp hs with hsX | hsI
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hsX)
    · rcases Finset.mem_image.mp hsI with ⟨x, hxX, rfl⟩
      rw [inv_inv]
      exact Finset.mem_union_left _ hxX
  have hS'_card : (S'.card : ℝ) ≤ (64 : ℝ) ^ (d / κ) := by
    have h1 : S'.card ≤ 2 * X.card := by
      calc S'.card ≤ X.card + (X.image (·⁻¹)).card := Finset.card_union_le _ _
        _ ≤ X.card + X.card := Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * X.card := by ring
    have hdk_ge1 : (1 : ℝ) ≤ d / κ := by
      rw [le_div_iff₀ hκ0]; linarith
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (d / κ) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (d / κ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdk_ge1
    calc (S'.card : ℝ) ≤ 2 * (X.card : ℝ) := by exact_mod_cast h1
      _ ≤ (2 : ℝ) ^ (d / κ) * (32 : ℝ) ^ (d / κ) :=
          mul_le_mul h2_le hXcard (Nat.cast_nonneg _) (by positivity)
      _ = (64 : ℝ) ^ (d / κ) := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have hS'_sub : ∀ s' ∈ S', s' ∈ wordBall S (R₀ ^ κ) := by
    intro s' hs'
    have h4r : s' ∈ wordBallNat S (4 * r) := by
      rcases Finset.mem_union.mp hs' with hX | hI
      · exact hXsub hX
      · rcases Finset.mem_image.mp hI with ⟨x, hxX, rfl⟩
        exact inv_mem_wordBallNat hSgen.1.2 (hXsub hxX)
    rw [wordBall, if_pos hR0k_pos.le]
    exact wordBallNat_mono S (Nat.le_floor (by
      have : ((4 * r : ℕ) : ℝ) ≤ ((10 * r : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      exact this.trans h10r_real)) h4r
  -- Inductive covering: B_S((2n+2)r) ⊆ B_{S'}(n) · B_S(2r)
  have hiter : ∀ n : ℕ, ∀ g ∈ wordBallNat S ((2 * n + 2) * r),
      ∃ u ∈ wordBallNat S' n, ∃ w ∈ wordBallNat S (2 * r), g = u * w := by
    intro n
    induction n with
    | zero =>
      intro g hg
      exact ⟨1, one_mem_wordBallNat S' 0, g, by simpa using hg, (one_mul g).symm⟩
    | succ m ih =>
      intro g hg
      have hsplit_eq : (2 * (m + 1) + 2) * r = (2 * m + 2) * r + 2 * r := by ring
      rw [hsplit_eq] at hg
      obtain ⟨a, ha, b, hb, rfl⟩ := wordBallNat_split hg
      obtain ⟨u, hu, v, hv, rfl⟩ := ih a ha
      have hvb : v * b ∈ wordBallNat S (4 * r) := by
        rw [show 4 * r = 2 * r + 2 * r by ring]
        exact mul_mem_wordBallNat hv hb
      obtain ⟨x, hxX, w, hw, hvb_eq⟩ := hXcov (v * b) hvb
      refine ⟨u * x, mul_mem_wordBallNat_succ hu (Finset.mem_union_left _ hxX), w, hw, ?_⟩
      calc u * v * b = u * (v * b) := by group
        _ = u * (x * w) := by rw [hvb_eq]
        _ = u * x * w := by group
  refine ⟨S', ?_, hS'_card, ?_, ?_⟩
  · -- IsKRSubgroup S S' (R₀^κ) (R₀^κ)
    refine ⟨hR0k_pos, hR0k_pos, hS'_fg, hS'_sub, ?_⟩
    intro g hg
    have hginv : g⁻¹ ∈ wordBall S (R₀ ^ κ + 1) := inv_mem_wordBall hSgen.1.2 hg
    let n : ℕ := ⌊R₀ ^ κ⌋₊
    have hn_ge2 : 2 ≤ n := Nat.le_floor (by push_cast; linarith)
    have hginv_nat : g⁻¹ ∈ wordBallNat S ((2 * n + 2) * r) := by
      rw [wordBall, if_pos (by linarith)] at hginv
      refine wordBallNat_mono S ?_ hginv
      have hfl : ⌊R₀ ^ κ + 1⌋₊ = n + 1 := by
        rw [Nat.floor_add_one hR0k_pos.le]
      rw [hfl]
      nlinarith [hr_pos]
    obtain ⟨u, hu, w, hw, heq⟩ := hiter n g⁻¹ hginv_nat
    refine ⟨w⁻¹, ?_, u⁻¹, ?_, ?_⟩
    · rw [wordBall, if_pos hR0k_pos.le]
      exact wordBallNat_mono S (Nat.le_floor (by
        have : ((2 * r : ℕ) : ℝ) ≤ ((10 * r : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        exact this.trans h10r_real)) (inv_mem_wordBallNat hSgen.1.2 hw)
    · rw [wordBall, if_pos hR0k_pos.le]
      exact inv_mem_wordBallNat hS'_fg.2 hu
    · calc g = (g⁻¹)⁻¹ := (inv_inv g).symm
        _ = (u * w)⁻¹ := by rw [heq]
        _ = w⁻¹ * u⁻¹ := mul_inv_rev u w
  · -- IsSubgroupRDGrowth S' (R₀^(1-κ)) (d/(1-κ))
    refine ⟨hS'_fg, ?_⟩
    have h1k_pos : 0 < 1 - κ := sub_pos.mpr hκ1
    have hR1k_pos : 0 < R₀ ^ (1 - κ) := Real.rpow_pos_of_pos hR0_pos _
    have hsub_ball : wordBall S' (R₀ ^ (1 - κ)) ⊆ wordBall S R₀ := by
      rw [wordBall, if_pos hR1k_pos.le, wordBall, if_pos hR0_pos.le]
      have hgen_sub : ∀ s' ∈ S', s' ∈ wordBallNat S ⌊R₀ ^ κ⌋₊ := fun s' hs' => by
        have h := hS'_sub s' hs'
        rwa [wordBall, if_pos hR0k_pos.le] at h
      refine (wordBallNat_sub_of_gen_sub hgen_sub ⌊R₀ ^ (1 - κ)⌋₊).trans (wordBallNat_mono S ?_)
      refine Nat.le_floor ?_
      calc ((⌊R₀ ^ (1 - κ)⌋₊ * ⌊R₀ ^ κ⌋₊ : ℕ) : ℝ)
          = (⌊R₀ ^ (1 - κ)⌋₊ : ℝ) * (⌊R₀ ^ κ⌋₊ : ℝ) := by push_cast; rfl
        _ ≤ R₀ ^ (1 - κ) * R₀ ^ κ :=
            mul_le_mul (Nat.floor_le hR1k_pos.le) (Nat.floor_le hR0k_pos.le)
              (Nat.cast_nonneg _) hR1k_pos.le
        _ = R₀ := by rw [← Real.rpow_add hR0_pos, sub_add_cancel, Real.rpow_one]
    calc ((wordBall S' (R₀ ^ (1 - κ))).card : ℝ)
        ≤ ((wordBall S R₀).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub_ball)
      _ ≤ R₀ ^ d := hcardR0
      _ = (R₀ ^ (1 - κ)) ^ (d / (1 - κ)) := by
          rw [← Real.rpow_mul hR0_pos.le, mul_div_cancel₀ d h1k_pos.ne']
  · -- G = G' · B_S(R₀^κ)
    intro g
    obtain ⟨m, hm⟩ := exists_wordBallNat_of_gen hSgen g
    have hm' : g ∈ wordBallNat S ((2 * m + 2) * r) :=
      wordBallNat_mono S (by nlinarith [hr_pos]) hm
    obtain ⟨u, hu, w, hw, heq⟩ := hiter m g hm'
    refine ⟨u, wordBallNat_sub_closure hu, w, ?_, heq⟩
    rw [wordBall, if_pos hR0k_pos.le]
    exact wordBallNat_mono S (Nat.le_floor (by
      have : ((2 * r : ℕ) : ℝ) ≤ ((10 * r : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      exact this.trans h10r_real)) hw

/-! ## Refutation of claim_3 (Lemma 4.7) -/

private structure Wreath24 where
  vec : ZMod 4 → ZMod 2
  rot : ZMod 4
  deriving DecidableEq

private lemma wreath24_ext {x y : Wreath24} (hv : x.vec = y.vec) (hr : x.rot = y.rot) : x = y := by
  cases x; cases y; simp_all

private instance : Group Wreath24 where
  mul x y := ⟨fun i => x.vec i + y.vec (i + x.rot), x.rot + y.rot⟩
  one := ⟨0, 0⟩
  inv x := ⟨fun i => x.vec (i - x.rot), -x.rot⟩
  mul_assoc x y z := by
    apply wreath24_ext
    · funext i
      change (x.vec i + y.vec (i + x.rot)) + z.vec (i + (x.rot + y.rot)) =
        x.vec i + (y.vec (i + x.rot) + z.vec ((i + x.rot) + y.rot))
      rw [add_assoc (x.vec i), add_assoc i x.rot y.rot]
    · exact add_assoc x.rot y.rot z.rot
  one_mul x := by
    apply wreath24_ext
    · funext i
      change (0 : ZMod 2) + x.vec (i + 0) = x.vec i
      rw [zero_add, add_zero]
    · exact zero_add x.rot
  mul_one x := by
    apply wreath24_ext
    · funext i
      change x.vec i + (0 : ZMod 2) = x.vec i
      exact add_zero _
    · exact add_zero x.rot
  inv_mul_cancel x := by
    apply wreath24_ext
    · funext i
      change x.vec (i - x.rot) + x.vec (i + -x.rot) = 0
      rw [← sub_eq_add_neg]
      exact CharTwo.add_self_eq_zero _
    · exact neg_add_cancel x.rot


private def wreath24Equiv : Wreath24 ≃ (ZMod 4 → ZMod 2) × ZMod 4 where
  toFun x := (x.vec, x.rot)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

private instance : Fintype Wreath24 := Fintype.ofEquiv _ wreath24Equiv.symm

private lemma card_wreath24 : Fintype.card Wreath24 = 64 := by
  rw [Fintype.card_congr wreath24Equiv, Fintype.card_prod, Fintype.card_fun,
    ZMod.card, ZMod.card]
  norm_num

theorem refute_claim_3 : ¬ claim_3 := by
  rintro ⟨C, hC⟩
  let R₀ : ℝ := max C 100
  have hR0_ge100 : 100 ≤ R₀ := le_max_right C 100
  have hR0_geC : C ≤ R₀ := le_max_left C 100
  have hR0_pos : 0 < R₀ := by linarith
  have hlogR0_pos : 0 < Real.log R₀ := Real.log_pos (by linarith)
  let κ : ℝ := Real.log 9 / Real.log R₀
  have hκ0 : 0 < κ := div_pos (Real.log_pos (by norm_num)) hlogR0_pos
  have hκ1 : κ < 1 := by
    dsimp only [κ]
    rw [div_lt_one hlogR0_pos]
    exact Real.log_lt_log (by norm_num) (by linarith)
  have hR0_hyp : C * (1 : ℝ) ^ (C / κ) ≤ R₀ := by
    rw [Real.one_rpow, mul_one]; exact hR0_geC
  have hR0k : R₀ ^ κ = 9 := by
    rw [Real.rpow_def_of_pos hR0_pos]
    have hmul : Real.log R₀ * κ = Real.log 9 := by
      dsimp only [κ]; exact mul_div_cancel₀ _ hlogR0_pos.ne'
    rw [hmul, Real.exp_log (by norm_num)]
  let a : Wreath24 := ⟨0, 1⟩
  let b : Wreath24 := ⟨fun i => if i = 0 then 1 else 0, 0⟩
  let S : Finset Wreath24 := {a, a⁻¹, b}
  have hb_inv : b⁻¹ = b := by
    apply wreath24_ext
    · funext i
      change (if i - 0 = 0 then (1 : ZMod 2) else 0) = if i = 0 then 1 else 0
      rw [sub_zero]
    · change -(0 : ZMod 4) = 0; simp
  have hS_gen : IsSymmetricGenSet S := by
    refine ⟨⟨⟨a, by simp [S]⟩, ?_⟩, ?_⟩
    · intro s hs
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · simp [S]
      · simp [S]
      · rw [hb_inv]; simp [S]
    · rw [eq_top_iff]
      intro x _
      have ha_mem : a ∈ Subgroup.closure (S : Set Wreath24) :=
        Subgroup.subset_closure (by simp [S])
      have hb_mem : b ∈ Subgroup.closure (S : Set Wreath24) :=
        Subgroup.subset_closure (by simp [S])
      let eVec (k : ZMod 4) : Wreath24 := ⟨fun i => if i = k then 1 else 0, 0⟩
      have heVec_mem : ∀ k : ZMod 4, eVec k ∈ Subgroup.closure (S : Set Wreath24) := by
        have h0 : eVec 0 = b := rfl
        have h3 : eVec 3 = a * b * a⁻¹ := by
          apply wreath24_ext
          · funext i
            change (if i = 3 then 1 else 0) =
              ((0 : ZMod 4 → ZMod 2) i + (if i + 1 = 0 then 1 else 0)) + (0 : ZMod 4 → ZMod 2) _
            fin_cases i <;> decide
          · decide
        have h2 : eVec 2 = a * eVec 3 * a⁻¹ := by
          apply wreath24_ext
          · funext i
            change (if i = 2 then 1 else 0) =
              ((0 : ZMod 4 → ZMod 2) i + (if i + 1 = 3 then 1 else 0)) + (0 : ZMod 4 → ZMod 2) _
            fin_cases i <;> decide
          · decide
        have h1 : eVec 1 = a * eVec 2 * a⁻¹ := by
          apply wreath24_ext
          · funext i
            change (if i = 1 then 1 else 0) =
              ((0 : ZMod 4 → ZMod 2) i + (if i + 1 = 2 then 1 else 0)) + (0 : ZMod 4 → ZMod 2) _
            fin_cases i <;> decide
          · decide
        have m0 : eVec 0 ∈ Subgroup.closure (S : Set Wreath24) := h0 ▸ hb_mem
        have m3 : eVec 3 ∈ Subgroup.closure (S : Set Wreath24) :=
          h3 ▸ Subgroup.mul_mem _ (Subgroup.mul_mem _ ha_mem hb_mem) (Subgroup.inv_mem _ ha_mem)
        have m2 : eVec 2 ∈ Subgroup.closure (S : Set Wreath24) :=
          h2 ▸ Subgroup.mul_mem _ (Subgroup.mul_mem _ ha_mem m3) (Subgroup.inv_mem _ ha_mem)
        have m1 : eVec 1 ∈ Subgroup.closure (S : Set Wreath24) :=
          h1 ▸ Subgroup.mul_mem _ (Subgroup.mul_mem _ ha_mem m2) (Subgroup.inv_mem _ ha_mem)
        intro k
        fin_cases k
        · exact m0
        · exact m1
        · exact m2
        · exact m3
      let vPart : Wreath24 := ⟨x.vec, 0⟩
      let rPart : Wreath24 := ⟨0, x.rot⟩
      have hx_eq : x = vPart * rPart := by
        apply wreath24_ext
        · funext i; change x.vec i = x.vec i + (0 : ZMod 4 → ZMod 2) (i + 0); simp
        · change x.rot = 0 + x.rot; simp
      have hr_mem : rPart ∈ Subgroup.closure (S : Set Wreath24) := by
        have hrot : ∀ r : ZMod 4, (⟨0, r⟩ : Wreath24) ∈ Subgroup.closure (S : Set Wreath24) := by
          intro r
          have h0 : (⟨0, 0⟩ : Wreath24) = 1 := rfl
          have h1 : (⟨0, 1⟩ : Wreath24) = a := rfl
          have h2 : (⟨0, 2⟩ : Wreath24) = a * a := by
            apply wreath24_ext
            · funext i; change (0 : ZMod 2) = 0 + 0; simp
            · decide
          have h3 : (⟨0, 3⟩ : Wreath24) = a⁻¹ := by
            apply wreath24_ext
            · funext i; change (0 : ZMod 2) = (0 : ZMod 4 → ZMod 2) (i - 1); simp
            · decide
          fin_cases r
          · exact h0 ▸ Subgroup.one_mem _
          · exact h1 ▸ ha_mem
          · exact h2 ▸ Subgroup.mul_mem _ ha_mem ha_mem
          · exact h3 ▸ Subgroup.inv_mem _ ha_mem
        exact hrot x.rot
      have hv_mem : vPart ∈ Subgroup.closure (S : Set Wreath24) := by
        have hmul_zero : ∀ u v : ZMod 4 → ZMod 2,
            (⟨u, 0⟩ : Wreath24) * ⟨v, 0⟩ = ⟨u + v, 0⟩ := fun u v => by
          apply wreath24_ext
          · funext i; change u i + v (i + 0) = u i + v i; simp
          · change (0 : ZMod 4) + 0 = 0; simp
        have hterm : ∀ k : ZMod 4,
            (if x.vec k = 1 then eVec k else 1) ∈ Subgroup.closure (S : Set Wreath24) := fun k => by
          split_ifs
          · exact heVec_mem k
          · exact Subgroup.one_mem _
        have hterm_eq : ∀ k : ZMod 4,
            (if x.vec k = 1 then eVec k else 1) = ⟨fun i => if i = k then x.vec k else 0, 0⟩ := by
          intro k
          generalize hv : x.vec k = v
          fin_cases v
          · apply wreath24_ext
            · funext i; change (0 : ZMod 2) = if i = k then 0 else 0; simp
            · rfl
          · apply wreath24_ext
            · funext i; change (if i = k then (1 : ZMod 2) else 0) = if i = k then 1 else 0; rfl
            · rfl
        have hprod_eq : vPart =
            (if x.vec 0 = 1 then eVec 0 else 1) *
            ((if x.vec 1 = 1 then eVec 1 else 1) *
            ((if x.vec 2 = 1 then eVec 2 else 1) *
             (if x.vec 3 = 1 then eVec 3 else 1))) := by
          rw [hterm_eq 0, hterm_eq 1, hterm_eq 2, hterm_eq 3,
            hmul_zero, hmul_zero, hmul_zero]
          apply wreath24_ext
          · funext i
            change x.vec i = (if i = 0 then x.vec 0 else 0) +
              ((if i = 1 then x.vec 1 else 0) +
              ((if i = 2 then x.vec 2 else 0) +
               (if i = 3 then x.vec 3 else 0)))
            have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
              fin_cases i
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
            rcases hcases with rfl | rfl | rfl | rfl <;>
            · simp only [↓reduceIte,
                show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 2 by decide,
                show (0 : ZMod 4) ≠ 3 by decide, show (1 : ZMod 4) ≠ 0 by decide,
                show (1 : ZMod 4) ≠ 2 by decide, show (1 : ZMod 4) ≠ 3 by decide,
                show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
                show (2 : ZMod 4) ≠ 3 by decide, show (3 : ZMod 4) ≠ 0 by decide,
                show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide,
                add_zero, zero_add]
          · rfl
        rw [hprod_eq]
        exact Subgroup.mul_mem _ (hterm 0) (Subgroup.mul_mem _ (hterm 1)
          (Subgroup.mul_mem _ (hterm 2) (hterm 3)))
      rw [hx_eq]
      exact Subgroup.mul_mem _ hv_mem hr_mem
  have hgrowth : IsRDGrowth S R₀ 1 := by
    refine ⟨hS_gen, ?_⟩
    rw [Real.rpow_one]
    have hle : (wordBall S R₀).card ≤ 64 := by
      calc (wordBall S R₀).card ≤ Fintype.card Wreath24 := Finset.card_le_univ _
        _ = 64 := card_wreath24
    have hleR : ((wordBall S R₀).card : ℝ) ≤ 64 := by exact_mod_cast hle
    linarith
  obtain ⟨S', _, hS'_comm, hS'_form, _, _⟩ := hC 1 κ R₀ le_rfl hκ0 hκ1 hR0_hyp Wreath24 S hgrowth
  -- Define the subgroup K = {x | x.rot = 0 ∧ x.vec 2 = 0}
  let K : Subgroup Wreath24 :=
    { carrier := {x : Wreath24 | x.rot = 0 ∧ x.vec 2 = 0}
      one_mem' := ⟨rfl, rfl⟩
      mul_mem' := fun {x y} hx hy => by
        refine ⟨?_, ?_⟩
        · change x.rot + y.rot = 0; rw [hx.1, hy.1, add_zero]
        · change x.vec 2 + y.vec (2 + x.rot) = 0; rw [hx.1, add_zero, hx.2, hy.2, add_zero]
      inv_mem' := fun {x} hx => by
        refine ⟨?_, ?_⟩
        · change -x.rot = 0; rw [hx.1, neg_zero]
        · change x.vec (2 - x.rot) = 0; rw [hx.1, sub_zero, hx.2] }
  have hS'_sub_K : (S' : Set Wreath24) ⊆ K := by
    intro x hx
    obtain ⟨e, he, e', he', g, hg, rfl⟩ := hS'_form x hx
    have hg1 : g = 1 := by
      rw [hR0k] at hg
      have hhalf : (1 / 2 : ℝ) * 9 - 4 = 1 / 2 := by norm_num
      rw [hhalf, wordBall, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hg
      have hfl : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
      rw [hfl] at hg
      simpa [wordBallNat] using hg
    rw [hg1, one_mul, inv_one, mul_one]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he he'
    rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
    · change (_ : Wreath24).rot = 0 ∧ (_ : Wreath24).vec 2 = 0
      constructor <;>
      simp [a, b, HMul.hMul, Mul.mul, Inv.inv, One.one] <;> decide
  have hcomm_le_K : commutator Wreath24 ≤ K := by
    rw [← hS'_comm, Subgroup.closure_le]
    exact hS'_sub_K
  let w0 : Wreath24 := a * (a * b * a⁻¹ * b⁻¹) * a⁻¹
  have hw0_comm : w0 ∈ commutator Wreath24 := by
    have hc : a * b * a⁻¹ * b⁻¹ ∈ commutator Wreath24 := by
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    exact (inferInstance : (commutator Wreath24).Normal).conj_mem _ hc a
  have hw0_in_K := hcomm_le_K hw0_comm
  have hw0_vec2 : w0.vec 2 = 1 := by
    simp [w0, a, b, HMul.hMul, Mul.mul, Inv.inv]
    decide
  have h01 : (1 : ZMod 2) = 0 := hw0_vec2.symm.trans hw0_in_K.2
  revert h01; decide

/-! ## Proof of claim_4 (Lemma 4.8) -/

theorem prove_claim_4 : claim_4 := by
  intro d I _ hI G _ _ S G' hSgen hfin hidx
  classical
  haveI : Finite (G ⧸ G') := Subgroup.finite_quotient_of_finiteIndex
  letI : Fintype (G ⧸ G') := Fintype.ofFinite (G ⧸ G')
  let m : ℕ := G'.index
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
  have hcard_q : Fintype.card (G ⧸ G') = m := by
    rw [← Nat.card_eq_fintype_card]; rfl
  let C : ℕ → Finset (G ⧸ G') := fun r => (wordBallNat S r).image (QuotientGroup.mk : G → G ⧸ G')
  have hC_mono : ∀ {a b : ℕ}, a ≤ b → C a ⊆ C b := fun h =>
    Finset.image_subset_image (wordBallNat_mono S h)
  have hC0 : 1 ≤ (C 0).card :=
    Finset.card_pos.mpr ⟨QuotientGroup.mk 1, Finset.mem_image_of_mem _ (one_mem_wordBallNat S 0)⟩
  have hC_le : ∀ r, (C r).card ≤ m := fun r => by
    rw [← hcard_q]; exact Finset.card_le_univ _
  have hex_r0 : ∃ r₀ < m, C (r₀ + 1) = C r₀ := by
    by_contra hno
    push_neg at hno
    have hgrow : ∀ r ≤ m, r + 1 ≤ (C r).card := by
      intro r hr
      induction r with
      | zero => exact hC0
      | succ k ih =>
        have hlt : (C k).card < (C (k + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hC_mono (Nat.le_succ k), (hno k (by omega)).symm⟩)
        have := ih (by omega)
        omega
    have := hgrow m le_rfl
    have := hC_le m
    omega
  rcases hex_r0 with ⟨r₀, hr0_lt, hC_eq⟩
  let S' : Finset G := (wordBallNat S (2 * r₀ + 1)).filter (· ∈ G')
  have hS'_fg : IsFinGenSubgroup S' := by
    refine ⟨⟨1, Finset.mem_filter.mpr ⟨one_mem_wordBallNat S _, G'.one_mem⟩⟩, ?_⟩
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hb, hg⟩
    exact Finset.mem_filter.mpr ⟨inv_mem_wordBallNat hSgen.1.2 hb, G'.inv_mem hg⟩
  have hr0_le_I : (r₀ : ℝ) ≤ I := (Nat.cast_le.mpr hr0_lt.le).trans hidx
  have hS'_sub : ∀ s' ∈ S', s' ∈ wordBall S (2 * I + 1) := by
    intro s' hs'
    rw [wordBall, if_pos (by linarith)]
    exact wordBallNat_mono S (Nat.le_floor (by push_cast; linarith))
      (Finset.mem_filter.mp hs').1
  have hstep0 : ∀ g ∈ wordBallNat S (r₀ + 1), ∃ x ∈ wordBallNat S r₀, ∃ s' ∈ S', g = x * s' := by
    intro g hg
    have hq : (QuotientGroup.mk g : G ⧸ G') ∈ C r₀ := by
      rw [← hC_eq]; exact Finset.mem_image_of_mem _ hg
    rcases Finset.mem_image.mp hq with ⟨x, hx, hxeq⟩
    have hmemG' : x⁻¹ * g ∈ G' := by
      rwa [QuotientGroup.eq] at hxeq
    refine ⟨x, hx, x⁻¹ * g, Finset.mem_filter.mpr ⟨?_, hmemG'⟩, by group⟩
    rw [show 2 * r₀ + 1 = r₀ + (r₀ + 1) by ring]
    exact mul_mem_wordBallNat (inv_mem_wordBallNat hSgen.1.2 hx) hg
  have hstep : ∀ r ≥ r₀, ∀ g ∈ wordBallNat S (r + 1),
      ∃ x ∈ wordBallNat S r, ∃ s' ∈ S', g = x * s' := by
    intro r hr g hg
    have hsplit : r + 1 = (r - r₀) + (r₀ + 1) := by omega
    rw [hsplit] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := wordBallNat_split hg
    obtain ⟨u, hu, s', hs', rfl⟩ := hstep0 b hb
    refine ⟨a * u, ?_, s', hs', by group⟩
    have hsum : r - r₀ + r₀ = r := by omega
    rw [← hsum]
    exact mul_mem_wordBallNat ha hu
  have hiter : ∀ k : ℕ, ∀ g ∈ wordBallNat S (r₀ + k),
      ∃ x ∈ wordBallNat S r₀, ∃ y ∈ wordBallNat S' k, g = x * y := by
    intro k
    induction k with
    | zero =>
      intro g hg
      exact ⟨g, hg, 1, one_mem_wordBallNat S' 0, (mul_one g).symm⟩
    | succ k ih =>
      intro g hg
      rw [show r₀ + (k + 1) = (r₀ + k) + 1 by ring] at hg
      obtain ⟨a, ha, s', hs', rfl⟩ := hstep (r₀ + k) (by omega) g hg
      obtain ⟨x, hx, y, hy, rfl⟩ := ih a ha
      exact ⟨x, hx, y * s', mul_mem_wordBallNat_succ hy hs', by group⟩
  have hclos : Subgroup.closure (S' : Set G) = G' := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro s hs; exact (Finset.mem_filter.mp hs).2
    · intro g hg
      obtain ⟨n, hn⟩ := exists_wordBallNat_of_gen hSgen g
      have hn' : g ∈ wordBallNat S (r₀ + n) := wordBallNat_mono S (by omega) hn
      obtain ⟨x, hx, y, hy, rfl⟩ := hiter n g hn'
      have hy_cl : y ∈ Subgroup.closure (S' : Set G) := wordBallNat_sub_closure hy
      have hy_G' : y ∈ G' := by
        have hsub : Subgroup.closure (S' : Set G) ≤ G' := by
          rw [Subgroup.closure_le]
          intro s hs; exact (Finset.mem_filter.mp hs).2
        exact hsub hy_cl
      have hx_G' : x ∈ G' := by
        have := G'.mul_mem hg (G'.inv_mem hy_G')
        simpa using this
      have hx_S' : x ∈ S' :=
        Finset.mem_filter.mpr ⟨wordBallNat_mono S (by omega) hx, hx_G'⟩
      exact Subgroup.mul_mem _ (Subgroup.subset_closure hx_S') hy_cl
  refine ⟨S', hclos, hS'_sub, ?_⟩
  refine ⟨by linarith, by linarith, hS'_fg, hS'_sub, ?_⟩
  intro g hg
  rw [wordBall, if_pos (by linarith)] at hg
  let R : ℕ := ⌊2 * I + 1⌋₊
  have hfl : ⌊(2 * I + 1) + 1⌋₊ = R + 1 := Nat.floor_add_one (by linarith)
  rw [hfl] at hg
  have hr0_le_R : r₀ ≤ R := Nat.le_floor (by linarith)
  obtain ⟨x, hx, s', hs', rfl⟩ := hstep R hr0_le_R g hg
  refine ⟨x, ?_, s', ?_, rfl⟩
  · rw [wordBall, if_pos (by linarith)]; exact hx
  · rw [wordBall, if_pos (by linarith)]
    have hR1 : 1 ≤ R := Nat.le_floor (by push_cast; linarith)
    exact wordBallNat_mono S' hR1 (mem_wordBallNat_one_of_mem hs')

/-! ## Proof of claim_5 (Lemma 5.1) -/

theorem prove_claim_5 : claim_5 := by
  intro R d hd0 hd1 hR1 G _ _ S hgrowth
  rcases hgrowth with ⟨hSgen, hcard⟩
  have hR_pos : 0 < R := by linarith
  let m : ℕ := ⌊R⌋₊
  have hm_ge1 : 1 ≤ m := Nat.le_floor hR1.le
  have hRd_lt_R : R ^ d < R := by
    calc R ^ d < R ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hR1 hd1
      _ = R := Real.rpow_one R
  have hR_lt_m1 : R < (m : ℝ) + 1 := Nat.lt_floor_add_one R
  have hcard_m_le : (wordBallNat S m).card ≤ m := by
    have h1 : ((wordBallNat S m).card : ℝ) < (m : ℝ) + 1 := by
      have heq : wordBall S R = wordBallNat S m := by rw [wordBall, if_pos hR_pos.le]
      rw [← heq]
      linarith
    have h2 : (wordBallNat S m).card < m + 1 := by exact_mod_cast h1
    omega
  have hex_r : ∃ r < m, wordBallNat S (r + 1) = wordBallNat S r := by
    by_contra hno
    push_neg at hno
    have hgrow : ∀ r ≤ m, r + 1 ≤ (wordBallNat S r).card := by
      intro r hr
      induction r with
      | zero => exact Finset.card_pos.mpr ⟨1, one_mem_wordBallNat S 0⟩
      | succ k ih =>
        have hlt : (wordBallNat S k).card < (wordBallNat S (k + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨wordBallNat_mono S (Nat.le_succ k), (hno k (by omega)).symm⟩)
        have := ih (by omega)
        omega
    have := hgrow m le_rfl
    omega
  rcases hex_r with ⟨r, hr_lt, hstab⟩
  have hall : ∀ g : G, g ∈ wordBall S R := by
    intro g
    obtain ⟨n, hn⟩ := exists_wordBallNat_of_gen hSgen g
    have hmax : g ∈ wordBallNat S (max n r) := wordBallNat_mono S (le_max_left n r) hn
    rw [wordBallNat_stabilize hstab (max n r) (le_max_right n r)] at hmax
    rw [wordBall, if_pos hR_pos.le]
    exact wordBallNat_mono S hr_lt.le hmax
  refine ⟨hall, ?_⟩
  let ft : Fintype G := ⟨wordBall S R, hall⟩
  refine ⟨ft, ?_⟩
  have hnc : Nat.card G = (wordBall S R).card := by
    rw [Nat.card_eq_fintype_card]
    rfl
  rw [hnc]
  exact hcard

/-! ## Proof of claim_6 (Lemma 7.2: Poincare inequality) -/

private lemma l2Norm_nonneg {G : Type*} (B : Finset G) (f : G → ℝ) :
    0 ≤ l2Norm B f := Real.sqrt_nonneg _

private lemma l2Norm_add_le {G : Type*} (B : Finset G) (f g : G → ℝ) :
    l2Norm B (fun y => f y + g y) ≤ l2Norm B f + l2Norm B g := by
  let u : EuclideanSpace ℝ B := WithLp.toLp 2 (fun y : B => f y)
  let v : EuclideanSpace ℝ B := WithLp.toLp 2 (fun y : B => g y)
  have hu : ‖u‖ = l2Norm B f := by
    rw [EuclideanSpace.norm_eq]
    dsimp only [l2Norm, u]
    congr 1
    rw [← Finset.sum_attach B]
    apply Finset.sum_congr rfl
    intro y _; simp [Real.norm_eq_abs, sq_abs]
  have hv : ‖v‖ = l2Norm B g := by
    rw [EuclideanSpace.norm_eq]
    dsimp only [l2Norm, v]
    congr 1
    rw [← Finset.sum_attach B]
    apply Finset.sum_congr rfl
    intro y _; simp [Real.norm_eq_abs, sq_abs]
  have huv : ‖u + v‖ = l2Norm B (fun y => f y + g y) := by
    rw [EuclideanSpace.norm_eq]
    dsimp only [l2Norm, u, v]
    congr 1
    rw [← Finset.sum_attach B]
    apply Finset.sum_congr rfl
    intro y _; simp [Real.norm_eq_abs, sq_abs]
  rw [← huv, ← hu, ← hv]
  exact norm_add_le u v

private lemma l2Norm_sum_le {G ι : Type*} [DecidableEq ι] (B : Finset G)
    (T : Finset ι) (F : ι → G → ℝ) :
    l2Norm B (fun y => ∑ i ∈ T, F i y) ≤ ∑ i ∈ T, l2Norm B (F i) := by
  induction T using Finset.induction with
  | empty =>
    simp [l2Norm]
  | @insert a s ha ih =>
    have hrew : (fun y : G => ∑ i ∈ insert a s, F i y) =
        (fun y : G => F a y + ∑ i ∈ s, F i y) := by
      funext y; exact Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha]
    exact (l2Norm_add_le B (F a) (fun y => ∑ i ∈ s, F i y)).trans (add_le_add le_rfl ih)

private lemma l2Norm_mono_fun {G : Type*} (B : Finset G) {f g : G → ℝ}
    (h : ∀ y ∈ B, |f y| ≤ g y) : l2Norm B f ≤ l2Norm B g := by
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun y hy => ?_
  have h1 := h y hy
  have hg : 0 ≤ g y := (abs_nonneg _).trans h1
  calc (f y) ^ 2 = |f y| ^ 2 := (sq_abs _).symm
    _ ≤ (g y) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (f y)]) h1

private lemma l2Norm_const_mul {G : Type*} (B : Finset G) {c : ℝ} (hc : 0 ≤ c) (f : G → ℝ) :
    l2Norm B (fun y => c * f y) = c * l2Norm B f := by
  dsimp only [l2Norm]
  have hrew : ∑ y ∈ B, (c * f y) ^ 2 = c ^ 2 * ∑ y ∈ B, (f y) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _; ring
  rw [hrew, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem prove_claim_6 : claim_6 := by
  intro G _ _ S hSgen f x r hr
  have hr_pos : 0 < r := by linarith
  have hstep_g : ∀ g ∈ wordBall S (2 * r),
      l2Norm (ballAt S x r) (fun y => f (y * g) - f y) ≤
        2 * r * l2Norm (ballAt S x (3 * r)) (gradNorm S f) := by
    intro g hg
    rw [wordBall, if_pos (by linarith)] at hg
    rw [mem_wordBallNat_iff_list] at hg
    rcases hg with ⟨l, hl, hmem, hprod⟩
    have hl_real : (l.length : ℝ) ≤ 2 * r :=
      (Nat.cast_le.mpr hl).trans (Nat.floor_le (by linarith))
    have htele : ∀ y : G,
        f (y * g) - f y =
          ∑ i : Fin l.length,
            (f (y * (l.take (i.val + 1)).prod) - f (y * (l.take i.val).prod)) := by
      intro y
      rw [← hprod]
      have hgen_tele : ∀ k : ℕ, k ≤ l.length →
          f (y * (l.take k).prod) - f y =
            ∑ i ∈ Finset.range k,
              (f (y * (l.take (i + 1)).prod) - f (y * (l.take i).prod)) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ← ih (by omega)]
          ring
      have htele_l := hgen_tele l.length le_rfl
      rw [List.take_length] at htele_l
      rw [htele_l]
      exact (Fin.sum_univ_eq_sum_range
        (fun i => f (y * (l.take (i + 1)).prod) - f (y * (l.take i).prod)) l.length).symm
    have hnorm_le : l2Norm (ballAt S x r) (fun y => f (y * g) - f y) ≤
        ∑ i : Fin l.length,
          l2Norm (ballAt S x r) (fun y =>
            f (y * (l.take (i.val + 1)).prod) - f (y * (l.take i.val).prod)) := by
      have hfun : (fun y => f (y * g) - f y) =
          (fun y => ∑ i : Fin l.length,
            (f (y * (l.take (i.val + 1)).prod) - f (y * (l.take i.val).prod))) :=
        funext htele
      rw [hfun]
      exact l2Norm_sum_le (ballAt S x r) Finset.univ _
    have heach : ∀ i : Fin l.length,
        l2Norm (ballAt S x r) (fun y =>
          f (y * (l.take (i.val + 1)).prod) - f (y * (l.take i.val).prod)) ≤
        l2Norm (ballAt S x (3 * r)) (gradNorm S f) := by
      intro i
      let pref : G := (l.take i.val).prod
      let si : G := l[i.val]
      have hsi : si ∈ S := hmem si (List.getElem_mem i.isLt)
      have htake_succ : (l.take (i.val + 1)).prod = pref * si := by
        rw [List.take_succ_eq_append_getElem i.isLt, List.prod_append, List.prod_singleton]
      have hpref_ball : pref ∈ wordBallNat S ⌊2 * r⌋₊ := by
        rw [mem_wordBallNat_iff_list]
        refine ⟨l.take i.val, by simp; omega,
          fun s hs => hmem s (List.mem_of_mem_take hs), rfl⟩
      dsimp only [l2Norm]
      apply Real.sqrt_le_sqrt
      have hpt : ∑ y ∈ ballAt S x r,
            (f (y * (l.take (i.val + 1)).prod) - f (y * (l.take i.val).prod)) ^ 2 ≤
          ∑ y ∈ ballAt S x r, (gradNorm S f (y * pref)) ^ 2 := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [htake_succ, ← mul_assoc]
        have hsq_eq : (gradNorm S f (y * pref)) ^ 2 = gradNormSq S f (y * pref) :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [hsq_eq, gradNormSq]
        exact Finset.single_le_sum (f := fun s => (f (y * pref * s) - f (y * pref)) ^ 2)
          (fun _ _ => sq_nonneg _) hsi
      refine hpt.trans ?_
      have hsub : (ballAt S x r).image (fun y => y * pref) ⊆ ballAt S x (3 * r) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
        rw [wordBall, if_pos hr_pos.le] at hu
        rw [ballAt]
        refine Finset.mem_image.mpr ⟨u * pref, ?_, by group⟩
        rw [wordBall, if_pos (by linarith)]
        have hfl_le : ⌊r⌋₊ + ⌊2 * r⌋₊ ≤ ⌊3 * r⌋₊ := by
          refine Nat.le_floor ?_
          have h1 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr_pos.le
          have h2 : (⌊2 * r⌋₊ : ℝ) ≤ 2 * r := Nat.floor_le (by linarith)
          push_cast; linarith
        exact wordBallNat_mono S hfl_le (mul_mem_wordBallNat hu hpref_ball)
      calc ∑ y ∈ ballAt S x r, (gradNorm S f (y * pref)) ^ 2
          = ∑ z ∈ (ballAt S x r).image (fun y => y * pref), (gradNorm S f z) ^ 2 := by
              rw [Finset.sum_image (fun a _ b _ hab => mul_left_injective pref hab)]
        _ ≤ ∑ z ∈ ballAt S x (3 * r), (gradNorm S f z) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    calc l2Norm (ballAt S x r) (fun y => f (y * g) - f y)
        ≤ ∑ _i : Fin l.length, l2Norm (ballAt S x (3 * r)) (gradNorm S f) :=
            hnorm_le.trans (Finset.sum_le_sum fun i _ => heach i)
      _ = (l.length : ℝ) * l2Norm (ballAt S x (3 * r)) (gradNorm S f) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 2 * r * l2Norm (ballAt S x (3 * r)) (gradNorm S f) :=
            mul_le_mul_of_nonneg_right hl_real (l2Norm_nonneg _ _)
  -- Pointwise bound on |f y - avgOn (ballAt S x r) f|
  have hcard_eq : (ballAt S x r).card = (wordBall S r).card :=
    Finset.card_image_of_injective _ (mul_right_injective x)
  have hcard_pos : (0 : ℝ) < ((wordBall S r).card : ℝ) :=
    Nat.cast_pos.mpr (wordBall_card_pos S hr_pos.le)
  have hpt_avg : ∀ y ∈ ballAt S x r,
      |f y - avgOn (ballAt S x r) f| ≤
        (1 / ((wordBall S r).card : ℝ)) * ∑ g ∈ wordBall S (2 * r), |f (y * g) - f y| := by
    intro y hy
    dsimp only [avgOn]
    rw [hcard_eq]
    have hrew : f y - (∑ z ∈ ballAt S x r, f z) / ((wordBall S r).card : ℝ) =
        (∑ z ∈ ballAt S x r, (f y - f z)) / ((wordBall S r).card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_eq, nsmul_eq_mul,
        sub_div, mul_div_cancel_left₀ _ hcard_pos.ne']
    rw [hrew, abs_div, abs_of_pos hcard_pos, div_eq_inv_mul, ← one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have htri : |∑ z ∈ ballAt S x r, (f y - f z)| ≤ ∑ z ∈ ballAt S x r, |f z - f y| := by
      calc |∑ z ∈ ballAt S x r, (f y - f z)|
          ≤ ∑ z ∈ ballAt S x r, |f y - f z| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ z ∈ ballAt S x r, |f z - f y| :=
            Finset.sum_congr rfl fun z _ => abs_sub_comm (f y) (f z)
    refine htri.trans ?_
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    have hsub_g : (ballAt S x r).image (fun z => (x * u)⁻¹ * z) ⊆ wordBall S (2 * r) := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨z, hz, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
      have heq : (x * u)⁻¹ * (x * v) = u⁻¹ * v := by group
      rw [heq, wordBall, if_pos (by linarith)]
      rw [wordBall, if_pos hr_pos.le] at hu hv
      have hfl : ⌊r⌋₊ + ⌊r⌋₊ ≤ ⌊2 * r⌋₊ := by
        refine Nat.le_floor ?_
        have h1 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr_pos.le
        push_cast; linarith
      exact wordBallNat_mono S hfl (mul_mem_wordBallNat (inv_mem_wordBallNat hSgen.1.2 hu) hv)
    calc ∑ z ∈ ballAt S x r, |f z - f (x * u)|
        = ∑ g ∈ (ballAt S x r).image (fun z => (x * u)⁻¹ * z), |f ((x * u) * g) - f (x * u)| := by
            rw [Finset.sum_image (fun a _ b _ hab => mul_right_injective (x * u)⁻¹ hab)]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [mul_inv_cancel_left]
      _ ≤ ∑ g ∈ wordBall S (2 * r), |f ((x * u) * g) - f (x * u)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_g fun _ _ _ => abs_nonneg _
  have h1 := l2Norm_mono_fun (ballAt S x r) hpt_avg
  rw [l2Norm_const_mul _ (by positivity)] at h1
  have h2 : l2Norm (ballAt S x r) (fun y => ∑ g ∈ wordBall S (2 * r), |f (y * g) - f y|) ≤
      ∑ g ∈ wordBall S (2 * r), l2Norm (ballAt S x r) (fun y => |f (y * g) - f y|) :=
    l2Norm_sum_le (ballAt S x r) (wordBall S (2 * r)) (fun g y => |f (y * g) - f y|)
  have h3 : ∑ g ∈ wordBall S (2 * r), l2Norm (ballAt S x r) (fun y => |f (y * g) - f y|) ≤
      ((wordBall S (2 * r)).card : ℝ) * (2 * r * l2Norm (ballAt S x (3 * r)) (gradNorm S f)) := by
    calc ∑ g ∈ wordBall S (2 * r), l2Norm (ballAt S x r) (fun y => |f (y * g) - f y|)
        = ∑ g ∈ wordBall S (2 * r), l2Norm (ballAt S x r) (fun y => f (y * g) - f y) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            dsimp only [l2Norm]; congr 1
            exact Finset.sum_congr rfl fun y _ => sq_abs _
      _ ≤ ∑ _g ∈ wordBall S (2 * r), (2 * r * l2Norm (ballAt S x (3 * r)) (gradNorm S f)) :=
            Finset.sum_le_sum fun g hg => hstep_g g hg
      _ = ((wordBall S (2 * r)).card : ℝ) * (2 * r * l2Norm (ballAt S x (3 * r)) (gradNorm S f)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  calc l2Norm (ballAt S x r) (fun y => f y - avgOn (ballAt S x r) f)
      ≤ (1 / ((wordBall S r).card : ℝ)) *
          l2Norm (ballAt S x r) (fun y => ∑ g ∈ wordBall S (2 * r), |f (y * g) - f y|) := h1
    _ ≤ (1 / ((wordBall S r).card : ℝ)) *
          (((wordBall S (2 * r)).card : ℝ) * (2 * r * l2Norm (ballAt S x (3 * r)) (gradNorm S f))) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = 2 * r * (((wordBall S (2 * r)).card : ℝ) / ((wordBall S r).card : ℝ)) *
          l2Norm (ballAt S x (3 * r)) (gradNorm S f) := by ring

/-! ## Proof of claim_7 (Lemma 7.3: Reverse Poincare inequality) -/

private lemma claim7_energy_bound {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (hSgen : IsSymmetricGenSet S)
    (eps : ℝ) (heps : 0 < eps) (f : G → ℝ) (hf : IsEpsHarmonicLip S eps f)
    (x : G) (r : ℝ) (hr : 1 ≤ r) :
    ∑ y ∈ ballAt S x r, (gradNorm S f y) ^ 2 ≤
      (16 * (S.card : ℝ) + 4) * ((1 / r ^ 2) * ∑ y ∈ ballAt S x (2 * r), (f y) ^ 2) +
      4 * eps ^ 2 * r ^ 2 * ((ballAt S x (2 * r)).card : ℝ) := by
  have hr_pos : 0 < r := by linarith
  let M : ℕ := ⌊2 * r⌋₊
  have hM_ge2 : 2 ≤ M := Nat.le_floor (by push_cast; linarith)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_ge_r : r ≤ (M : ℝ) := by
    have h1 : 2 * r < (M : ℝ) + 1 := Nat.lt_floor_add_one (2 * r)
    have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
    linarith
  let ψ : G → ℝ := fun y => max (1 - (wordLen S (x⁻¹ * y) : ℝ) / (M : ℝ)) 0
  let B : Finset G := ballAt S x (2 * r)
  have hψ_nonneg : ∀ y, 0 ≤ ψ y := fun y => le_max_right _ _
  have hψ_le1 : ∀ y, ψ y ≤ 1 := fun y => max_le (by
    have : 0 ≤ (wordLen S (x⁻¹ * y) : ℝ) / (M : ℝ) := by positivity
    linarith) (by norm_num)
  have hψ_inner : ∀ y ∈ ballAt S x r, (1 / 2 : ℝ) ≤ ψ y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rw [wordBall, if_pos hr_pos.le] at hu
    have hlen : wordLen S (x⁻¹ * (x * u)) ≤ ⌊r⌋₊ := by
      rw [inv_mul_cancel_left]
      exact Nat.sInf_le hu
    have h2fl : 2 * ⌊r⌋₊ ≤ M := by
      refine Nat.le_floor ?_
      have h1 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr_pos.le
      push_cast; linarith
    have hdiv : (wordLen S (x⁻¹ * (x * u)) : ℝ) / (M : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hM_pos]
      have hle : (wordLen S (x⁻¹ * (x * u)) : ℝ) ≤ (⌊r⌋₊ : ℝ) := Nat.cast_le.mpr hlen
      have h2le : 2 * (⌊r⌋₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2fl
      linarith
    exact le_max_of_le_left (by linarith)
  have hlen_step : ∀ y : G, ∀ s ∈ S,
      wordLen S (x⁻¹ * (y * s)) ≤ wordLen S (x⁻¹ * y) + 1 := by
    intro y s hs
    have hex := exists_wordBallNat_of_gen hSgen (x⁻¹ * y)
    have hmem := wordLen_mem_wordBallNat hex
    have hmul : x⁻¹ * (y * s) ∈ wordBallNat S (wordLen S (x⁻¹ * y) + 1) := by
      rw [← mul_assoc]; exact mul_mem_wordBallNat_succ hmem hs
    exact Nat.sInf_le hmul
  have hψ_lip : ∀ y : G, ∀ s ∈ S, |ψ (y * s) - ψ y| ≤ 1 / r := by
    intro y s hs
    have h1 : wordLen S (x⁻¹ * (y * s)) ≤ wordLen S (x⁻¹ * y) + 1 := hlen_step y s hs
    have h2 : wordLen S (x⁻¹ * y) ≤ wordLen S (x⁻¹ * (y * s)) + 1 := by
      have h := hlen_step (y * s) s⁻¹ (hSgen.1.2 s hs)
      simpa [mul_assoc] using h
    have hdiff : |(wordLen S (x⁻¹ * (y * s)) : ℝ) - (wordLen S (x⁻¹ * y) : ℝ)| ≤ 1 := by
      rw [abs_le]
      have h1' : (wordLen S (x⁻¹ * (y * s)) : ℝ) ≤ (wordLen S (x⁻¹ * y) : ℝ) + 1 := by
        exact_mod_cast h1
      have h2' : (wordLen S (x⁻¹ * y) : ℝ) ≤ (wordLen S (x⁻¹ * (y * s)) : ℝ) + 1 := by
        exact_mod_cast h2
      constructor <;> linarith
    have hdiv_diff : |(1 - (wordLen S (x⁻¹ * (y * s)) : ℝ) / (M : ℝ)) -
        (1 - (wordLen S (x⁻¹ * y) : ℝ) / (M : ℝ))| ≤ 1 / (M : ℝ) := by
      have hrew : (1 - (wordLen S (x⁻¹ * (y * s)) : ℝ) / (M : ℝ)) -
          (1 - (wordLen S (x⁻¹ * y) : ℝ) / (M : ℝ)) =
          -((wordLen S (x⁻¹ * (y * s)) : ℝ) - (wordLen S (x⁻¹ * y) : ℝ)) / (M : ℝ) := by ring
      rw [hrew, abs_div, abs_neg, abs_of_pos hM_pos]
      exact div_le_div_of_nonneg_right hdiff hM_pos.le
    have hmax_lip : |ψ (y * s) - ψ y| ≤ 1 / (M : ℝ) := by
      dsimp only [ψ]
      have hlip : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b => by
        rw [abs_le]; constructor <;>
        · cases le_total a 0 <;> cases le_total b 0 <;>
          simp_all [max_eq_left, max_eq_right] <;>
          rcases le_total 0 (a - b) with h | h <;> simp_all [abs_of_nonneg, abs_of_nonpos] <;> linarith
      exact (hlip _ _).trans hdiv_diff
    exact hmax_lip.trans (one_div_le_one_div_of_le hr_pos hM_ge_r)
  have hψ_pos_mem : ∀ y : G, 0 < ψ y → y ∈ B ∧ ∀ s ∈ S, y * s ∈ B := by
    intro y hy
    have hlt : 0 < 1 - (wordLen S (x⁻¹ * y) : ℝ) / (M : ℝ) := by
      by_contra hle; push_neg at hle
      have : ψ y = 0 := max_eq_right hle
      linarith
    have hlen_lt : wordLen S (x⁻¹ * y) < M := by
      have : (wordLen S (x⁻¹ * y) : ℝ) < (M : ℝ) := by
        have := (div_lt_one hM_pos).mp (by linarith)
        exact this
      exact_mod_cast this
    have hex := exists_wordBallNat_of_gen hSgen (x⁻¹ * y)
    have hmem_M : x⁻¹ * y ∈ wordBallNat S M :=
      wordBallNat_mono S hlen_lt.le (wordLen_mem_wordBallNat hex)
    refine ⟨?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨x⁻¹ * y, ?_, mul_inv_cancel_left x y⟩
      rw [wordBall, if_pos (by linarith)]; exact hmem_M
    · intro s hs
      have hlen_ys : wordLen S (x⁻¹ * (y * s)) ≤ M := by
        have := hlen_step y s hs; omega
      have hex_ys := exists_wordBallNat_of_gen hSgen (x⁻¹ * (y * s))
      have hmem_ys : x⁻¹ * (y * s) ∈ wordBallNat S M :=
        wordBallNat_mono S hlen_ys (wordLen_mem_wordBallNat hex_ys)
      refine Finset.mem_image.mpr ⟨x⁻¹ * (y * s), ?_, mul_inv_cancel_left x (y * s)⟩
      rw [wordBall, if_pos (by linarith)]; exact hmem_ys
  -- Define active edge set E ⊆ B × S
  let E : Finset (G × G) := (B ×ˢ S).filter fun p => 0 < ψ p.1 ∨ 0 < ψ (p.1 * p.2)
  have hE_inv : ∀ p ∈ E, (p.1 * p.2, p.2⁻¹) ∈ E := by
    intro ⟨y, s⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hor⟩
    rcases Finset.mem_product.mp hmem with ⟨hyB, hsS⟩
    have hys_B : y * s ∈ B := by
      rcases hor with h1 | h2
      · exact (hψ_pos_mem y h1).2 s hsS
      · exact (hψ_pos_mem (y * s) h2).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hys_B, hSgen.1.2 s hsS⟩, ?_⟩
    simp only [mul_inv_cancel_right]
    exact hor.symm
  -- Helper: swapping (y, s) ↔ (y * s, s⁻¹) on E
  have hE_swap : ∀ F : G × G → ℝ,
      ∑ p ∈ E, F (p.1 * p.2, p.2⁻¹) = ∑ p ∈ E, F p := by
    intro F
    refine Finset.sum_bij (fun p _ => (p.1 * p.2, p.2⁻¹)) hE_inv ?_ ?_ (fun _ _ => rfl)
    · intro ⟨y1, s1⟩ _ ⟨y2, s2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      have hs : s1 = s2 := inv_injective heq.2
      subst hs
      have hy : y1 = y2 := mul_left_injective s1 heq.1
      subst hy; rfl
    · intro ⟨y, s⟩ hp
      refine ⟨(y * s, s⁻¹), hE_inv (y, s) hp, ?_⟩
      simp
  -- Summation by parts: ∑_{y ∈ B} f y * ψ y ^ 2 * Δf y = ∑_{(y,s) ∈ E} (g(ys) - g(y))(f(ys) - f(y))
  let g : G → ℝ := fun y => f y * (ψ y) ^ 2
  have hg_zero_of_ψ : ∀ y, ψ y = 0 → g y = 0 := fun y h => by simp [g, h]
  have hsbp : ∑ y ∈ B, g y * laplacian S f y =
      ∑ p ∈ E, (g (p.1 * p.2) - g p.1) * (f (p.1 * p.2) - f p.1) := by
    have h1 : ∑ y ∈ B, g y * laplacian S f y =
        2 * ∑ p ∈ E, g p.1 * (f p.1 - f (p.1 * p.2)) := by
      have hrew : ∀ y ∈ B, g y * laplacian S f y =
          2 * ∑ s ∈ S, g y * (f y - f (y * s)) := by
        intro y _
        dsimp only [laplacian]
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, ← Finset.sum_product']
      congr 1
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro ⟨y, s⟩ hmem hnE
      have hnot : ¬(0 < ψ y ∨ 0 < ψ (y * s)) := fun hor =>
        hnE (Finset.mem_filter.mpr ⟨hmem, hor⟩)
      push_neg at hnot
      have hψ0 : ψ y = 0 := le_antisymm hnot.1 (hψ_nonneg y)
      rw [hg_zero_of_ψ y hψ0, zero_mul]
    have h2 : ∑ p ∈ E, g p.1 * (f p.1 - f (p.1 * p.2)) =
        ∑ p ∈ E, g (p.1 * p.2) * (f (p.1 * p.2) - f p.1) := by
      have hs := hE_swap (fun p => g p.1 * (f p.1 - f (p.1 * p.2)))
      rw [← hs]
      refine Finset.sum_congr rfl fun ⟨y, s⟩ _ => ?_
      simp
    rw [h1]
    have havg : 2 * ∑ p ∈ E, g p.1 * (f p.1 - f (p.1 * p.2)) =
        ∑ p ∈ E, g p.1 * (f p.1 - f (p.1 * p.2)) +
        ∑ p ∈ E, g (p.1 * p.2) * (f (p.1 * p.2) - f p.1) := by linarith
    rw [havg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  -- Symmetrized energy sum
  have henergy : ∑ p ∈ E, ((ψ (p.1 * p.2)) ^ 2 + (ψ p.1) ^ 2) * (f (p.1 * p.2) - f p.1) ^ 2 =
      2 * ∑ y ∈ B, (ψ y) ^ 2 * gradNormSq S f y := by
    have hsplit : ∑ p ∈ E, ((ψ (p.1 * p.2)) ^ 2 + (ψ p.1) ^ 2) * (f (p.1 * p.2) - f p.1) ^ 2 =
        ∑ p ∈ E, (ψ (p.1 * p.2)) ^ 2 * (f (p.1 * p.2) - f p.1) ^ 2 +
        ∑ p ∈ E, (ψ p.1) ^ 2 * (f (p.1 * p.2) - f p.1) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hswap1 : ∑ p ∈ E, (ψ (p.1 * p.2)) ^ 2 * (f (p.1 * p.2) - f p.1) ^ 2 =
        ∑ p ∈ E, (ψ p.1) ^ 2 * (f (p.1 * p.2) - f p.1) ^ 2 := by
      have hs := hE_swap (fun p => (ψ p.1) ^ 2 * (f (p.1 * p.2) - f p.1) ^ 2)
      rw [← hs]
      refine Finset.sum_congr rfl fun ⟨y, s⟩ _ => by simp only [mul_inv_cancel_right]; ring
    rw [hsplit, hswap1, ← two_mul]
    congr 1
    have hallE : ∑ p ∈ E, (ψ p.1) ^ 2 * (f (p.1 * p.2) - f p.1) ^ 2 =
        ∑ p ∈ B ×ˢ S, (ψ p.1) ^ 2 * (f (p.1 * p.2) - f p.1) ^ 2 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro ⟨y, s⟩ hmem hnE
      have hnot : ¬(0 < ψ y ∨ 0 < ψ (y * s)) := fun hor =>
        hnE (Finset.mem_filter.mpr ⟨hmem, hor⟩)
      push_neg at hnot
      have hψ0 : ψ y = 0 := le_antisymm hnot.1 (hψ_nonneg y)
      simp [hψ0]
    rw [hallE, Finset.sum_product]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [gradNormSq, Finset.mul_sum]
  -- Pointwise lower bound on each summand of E
  have hpt_lower : ∀ p ∈ E,
      (1 / 4 : ℝ) * (((ψ (p.1 * p.2)) ^ 2 + (ψ p.1) ^ 2) * (f (p.1 * p.2) - f p.1) ^ 2) -
        (1 / r ^ 2) * ((f (p.1 * p.2)) ^ 2 + (f p.1) ^ 2) ≤
      (g (p.1 * p.2) - g p.1) * (f (p.1 * p.2) - f p.1) := by
    intro ⟨y, s⟩ hp
    have hsS : s ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hδ : |ψ (y * s) - ψ y| ≤ 1 / r := hψ_lip y s hsS
    have hδ2 : (ψ (y * s) - ψ y) ^ 2 ≤ 1 / r ^ 2 := by
      calc (ψ (y * s) - ψ y) ^ 2 = |ψ (y * s) - ψ y| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / r) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (ψ (y * s) - ψ y)]) hδ
        _ = 1 / r ^ 2 := by ring
    dsimp only [g]
    set u := ψ (y * s)
    set v := ψ y
    set a := f (y * s)
    set b := f y
    have hsq1 : 0 ≤ ((1 / 2 : ℝ) * (u + v) * (a - b) + (a + b) * (u - v)) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (u - v) ^ 2 * (a - b) ^ 2 := by positivity
    have hsq3 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
    have h1 : (a + b) ^ 2 * (u - v) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) * (1 / r ^ 2) := by
      have hab : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
      exact mul_le_mul hab hδ2 (sq_nonneg _) (by positivity)
    nlinarith
  -- Sum the pointwise lower bound over E
  have hsum_lower : (1 / 2 : ℝ) * (∑ y ∈ B, (ψ y) ^ 2 * gradNormSq S f y) -
      (2 * (S.card : ℝ) / r ^ 2) * (∑ y ∈ B, (f y) ^ 2) ≤
      ∑ y ∈ B, g y * laplacian S f y := by
    rw [hsbp]
    have h1 := Finset.sum_le_sum hpt_lower
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, henergy, ← Finset.mul_sum] at h1
    have hf_sum : ∑ p ∈ E, ((f (p.1 * p.2)) ^ 2 + (f p.1) ^ 2) ≤
        2 * (S.card : ℝ) * ∑ y ∈ B, (f y) ^ 2 := by
      rw [Finset.sum_add_distrib]
      have hswap_f : ∑ p ∈ E, (f (p.1 * p.2)) ^ 2 = ∑ p ∈ E, (f p.1) ^ 2 :=
        hE_swap (fun p => (f p.1) ^ 2)
      rw [hswap_f, ← two_mul]
      have hle_prod : ∑ p ∈ E, (f p.1) ^ 2 ≤ ∑ p ∈ B ×ˢ S, (f p.1) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      rw [Finset.sum_product] at hle_prod
      have hprod_eval : ∑ y ∈ B, ∑ _s ∈ S, (f y) ^ 2 = (S.card : ℝ) * ∑ y ∈ B, (f y) ^ 2 := by
        simp_rw [Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.mul_sum]
      rw [hprod_eval] at hle_prod
      linarith only [hle_prod]
    have h2 : (1 / r ^ 2) * ∑ p ∈ E, ((f (p.1 * p.2)) ^ 2 + (f p.1) ^ 2) ≤
        (2 * (S.card : ℝ) / r ^ 2) * ∑ y ∈ B, (f y) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hf_sum (by positivity : (0 : ℝ) ≤ 1 / r ^ 2)
      have heq : (1 / r ^ 2) * (2 * (S.card : ℝ) * ∑ y ∈ B, (f y) ^ 2) =
          (2 * (S.card : ℝ) / r ^ 2) * ∑ y ∈ B, (f y) ^ 2 := by ring
      linarith only [hmul, heq]
    linarith only [h1, h2]
  -- Upper bound on ∑_{y ∈ B} g y * laplacian S f y
  have hsum_upper : ∑ y ∈ B, g y * laplacian S f y ≤
      (1 / (2 * r ^ 2)) * (∑ y ∈ B, (f y) ^ 2) + (1 / 2 : ℝ) * eps ^ 2 * r ^ 2 * (B.card : ℝ) := by
    have hpt : ∀ y ∈ B, g y * laplacian S f y ≤
        (1 / (2 * r ^ 2)) * (f y) ^ 2 + (1 / 2 : ℝ) * eps ^ 2 * r ^ 2 := by
      intro y _
      have hψ2 : (ψ y) ^ 2 ≤ 1 := by
        nlinarith [hψ_nonneg y, hψ_le1 y]
      have hlap : |laplacian S f y| ≤ eps := hf.2 y
      have hbound : g y * laplacian S f y ≤ |f y| * eps := by
        calc g y * laplacian S f y ≤ |g y * laplacian S f y| := le_abs_self _
          _ = |f y| * (ψ y) ^ 2 * |laplacian S f y| := by
              dsimp only [g]; rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ψ y))]
          _ ≤ |f y| * 1 * eps := by
              have h1 : |f y| * (ψ y) ^ 2 ≤ |f y| * 1 :=
                mul_le_mul_of_nonneg_left hψ2 (abs_nonneg _)
              exact mul_le_mul h1 hlap (abs_nonneg _) (by positivity)
          _ = |f y| * eps := by ring
      have ham : |f y| * eps ≤ (1 / (2 * r ^ 2)) * (f y) ^ 2 + (1 / 2 : ℝ) * eps ^ 2 * r ^ 2 := by
        have hsq : 0 ≤ (|f y| / r - eps * r) ^ 2 := sq_nonneg _
        have hsq2 : (|f y| / r - eps * r) ^ 2 = (f y) ^ 2 / r ^ 2 - 2 * (|f y| * eps) + eps ^ 2 * r ^ 2 := by
          rw [sub_sq, div_pow, sq_abs]
          have hmul : (|f y| / r) * (eps * r) = |f y| * eps := by field_simp [hr_pos.ne']
          linarith
        have hdiv_eq : (1 / (2 * r ^ 2)) * (f y) ^ 2 = (1 / 2 : ℝ) * ((f y) ^ 2 / r ^ 2) := by ring
        linarith
      exact hbound.trans ham
    calc ∑ y ∈ B, g y * laplacian S f y
        ≤ ∑ y ∈ B, ((1 / (2 * r ^ 2)) * (f y) ^ 2 + (1 / 2 : ℝ) * eps ^ 2 * r ^ 2) :=
          Finset.sum_le_sum hpt
      _ = (1 / (2 * r ^ 2)) * (∑ y ∈ B, (f y) ^ 2) + (1 / 2 : ℝ) * eps ^ 2 * r ^ 2 * (B.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  -- Lower bound LHS by (1/8) * ‖∇f‖_{ℓ^2(B(x, r))}^2
  have hB_sub : ballAt S x r ⊆ B :=
    Finset.image_subset_image (wordBall_mono S (by linarith))
  have hinner_le : (1 / 4 : ℝ) * ∑ y ∈ ballAt S x r, (gradNorm S f y) ^ 2 ≤
      ∑ y ∈ B, (ψ y) ^ 2 * gradNormSq S f y := by
    calc (1 / 4 : ℝ) * ∑ y ∈ ballAt S x r, (gradNorm S f y) ^ 2
        = ∑ y ∈ ballAt S x r, (1 / 4 : ℝ) * gradNormSq S f y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hgn_nn : 0 ≤ gradNormSq S f y := Finset.sum_nonneg fun _ _ => sq_nonneg _
            rw [gradNorm, Real.sq_sqrt hgn_nn]
      _ ≤ ∑ y ∈ ballAt S x r, (ψ y) ^ 2 * gradNormSq S f y := by
            refine Finset.sum_le_sum fun y hy => ?_
            have h1 : (1 / 4 : ℝ) ≤ (ψ y) ^ 2 := by nlinarith [hψ_inner y hy]
            exact mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ ∑ y ∈ B, (ψ y) ^ 2 * gradNormSq S f y :=
            Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun _ _ _ =>
              mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hfrac : (2 * (S.card : ℝ) / r ^ 2) * (∑ y ∈ B, (f y) ^ 2) +
      (1 / (2 * r ^ 2)) * (∑ y ∈ B, (f y) ^ 2) =
      ((2 * (S.card : ℝ) + 1 / 2) / r ^ 2) * ∑ y ∈ B, (f y) ^ 2 := by ring
  have hA : (1 / 8 : ℝ) * ∑ y ∈ ballAt S x r, (gradNorm S f y) ^ 2 ≤
      ((2 * (S.card : ℝ) + 1 / 2) / r ^ 2) * ∑ y ∈ B, (f y) ^ 2 +
      (1 / 2 : ℝ) * eps ^ 2 * r ^ 2 * (B.card : ℝ) := by
    linarith
  have h8 : (16 * (S.card : ℝ) + 4) * ((1 / r ^ 2) * ∑ y ∈ B, (f y) ^ 2) =
      8 * (((2 * (S.card : ℝ) + 1 / 2) / r ^ 2) * ∑ y ∈ B, (f y) ^ 2) := by ring
  linarith

theorem prove_claim_7 : claim_7 := by
  refine ⟨5, 1 / 2, by norm_num, by norm_num, ?_⟩
  intro G _ _ S hSgen eps heps f hf x r hr
  have hr_pos : 0 < r := by linarith
  let B : Finset G := ballAt S x (2 * r)
  have hScard_ge1 : (1 : ℝ) ≤ (S.card : ℝ) :=
    Nat.one_le_cast.mpr (Finset.card_pos.mpr hSgen.1.1)
  have hBcard_eq : B.card = (wordBall S (2 * r)).card :=
    Finset.card_image_of_injective _ (mul_right_injective x)
  have hcomb : ∑ y ∈ ballAt S x r, (gradNorm S f y) ^ 2 ≤
      (16 * (S.card : ℝ) + 4) * ((1 / r ^ 2) * ∑ y ∈ B, (f y) ^ 2) +
      4 * eps ^ 2 * r ^ 2 * (B.card : ℝ) :=
    claim7_energy_bound S hSgen eps heps f hf x r hr
  have hsq_bound : ∑ y ∈ ballAt S x r, (gradNorm S f y) ^ 2 ≤
      (5 * (S.card : ℝ) ^ ((1 : ℝ) / 2) *
        ((1 / r) * l2Norm B f + eps * r * Real.sqrt ((wordBall S (2 * r)).card : ℝ))) ^ 2 := by
    have hSsqrt : ((S.card : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (S.card : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hl2_sq : (l2Norm B f) ^ 2 = ∑ y ∈ B, (f y) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hcard_sq : (Real.sqrt ((wordBall S (2 * r)).card : ℝ)) ^ 2 = (B.card : ℝ) := by
      rw [hBcard_eq, Real.sq_sqrt (Nat.cast_nonneg _)]
    set X : ℝ := (1 / r ^ 2) * ∑ y ∈ B, (f y) ^ 2
    set Y : ℝ := eps ^ 2 * r ^ 2 * (B.card : ℝ)
    set Z : ℝ := 2 * ((1 / r) * l2Norm B f) * (eps * r * Real.sqrt ((wordBall S (2 * r)).card : ℝ))
    have hnnX : 0 ≤ X := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnnY : 0 ≤ Y := by positivity
    have hnnZ : 0 ≤ Z :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (l2Norm_nonneg _ _)))
        (by positivity)
    have hrhs_expand : (5 * (S.card : ℝ) ^ ((1 : ℝ) / 2) *
          ((1 / r) * l2Norm B f + eps * r * Real.sqrt ((wordBall S (2 * r)).card : ℝ))) ^ 2 =
        25 * (S.card : ℝ) * (X + Z + Y) := by
      set s : ℝ := (S.card : ℝ) ^ ((1 : ℝ) / 2)
      set u : ℝ := (1 / r) * l2Norm B f
      set v : ℝ := eps * r * Real.sqrt ((wordBall S (2 * r)).card : ℝ)
      have hpoly : (5 * s * (u + v)) ^ 2 = 25 * s ^ 2 * (u ^ 2 + 2 * u * v + v ^ 2) := by ring
      have hu2 : u ^ 2 = X := by
        dsimp only [u, X]; rw [mul_pow, hl2_sq, one_div_pow]
      have hv2 : v ^ 2 = Y := by
        dsimp only [v, Y]; rw [mul_pow, mul_pow, hcard_sq]
      have huv : 2 * u * v = Z := rfl
      rw [hpoly, hSsqrt, hu2, hv2, huv]
    rw [hrhs_expand]
    have hle1 : (16 * (S.card : ℝ) + 4) * X ≤ 25 * (S.card : ℝ) * X := by
      have hcoef : ∀ t : ℝ, 1 ≤ t → 16 * t + 4 ≤ 25 * t := fun t ht => by linarith
      exact mul_le_mul_of_nonneg_right (hcoef (S.card : ℝ) hScard_ge1) hnnX
    have hle2 : 4 * Y ≤ 25 * (S.card : ℝ) * Y := by
      have hcoef : ∀ t : ℝ, 1 ≤ t → (4 : ℝ) ≤ 25 * t := fun t ht => by linarith
      exact mul_le_mul_of_nonneg_right (hcoef (S.card : ℝ) hScard_ge1) hnnY
    have hle3 : 0 ≤ 25 * (S.card : ℝ) * Z :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hnnZ
    have hring : ∀ a x y z : ℝ, a * x + a * y + a * z = a * (x + z + y) :=
      fun a x y z => by ring
    have h4Y : 4 * eps ^ 2 * r ^ 2 * (B.card : ℝ) = 4 * Y := by dsimp only [Y]; ring
    rw [h4Y] at hcomb
    exact (hcomb.trans (add_le_add hle1 hle2)).trans
      ((le_add_of_nonneg_right hle3).trans_eq (hring _ _ _ _))
  dsimp only [l2Norm]
  have hrhs_nn : 0 ≤ 5 * (S.card : ℝ) ^ ((1 : ℝ) / 2) *
      ((1 / r) * l2Norm B f + eps * r * Real.sqrt ((wordBall S (2 * r)).card : ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (add_nonneg (mul_nonneg (one_div_nonneg.mpr hr_pos.le) (l2Norm_nonneg _ _))
        (mul_nonneg (mul_nonneg heps.le hr_pos.le) (Real.sqrt_nonneg _)))
  calc Real.sqrt (∑ y ∈ ballAt S x r, (gradNorm S f y) ^ 2)
      ≤ Real.sqrt ((5 * (S.card : ℝ) ^ ((1 : ℝ) / 2) *
          ((1 / r) * l2Norm B f + eps * r * Real.sqrt ((wordBall S (2 * r)).card : ℝ))) ^ 2) :=
        Real.sqrt_le_sqrt hsq_bound
    _ = 5 * (S.card : ℝ) ^ ((1 : ℝ) / 2) *
          ((1 / r) * l2Norm B f + eps * r * Real.sqrt ((wordBall S (2 * r)).card : ℝ)) :=
        Real.sqrt_sq hrhs_nn


/-! ## Proof of claim_8 (Proposition 12.1: Slow growth) -/

private lemma pow_mem_wordBallNat {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} {e : G} (he : e ∈ S) :
    ∀ m : ℕ, e ^ m ∈ wordBallNat S m
  | 0 => by simp [one_mem_wordBallNat]
  | m + 1 => by
    rw [pow_succ]
    exact mul_mem_wordBallNat_succ (pow_mem_wordBallNat he m) he

private lemma zpow_mem_wordBallNat {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} {e : G} (he : e ∈ S) (heinv : e⁻¹ ∈ S) :
    ∀ n : ℤ, e ^ n ∈ wordBallNat S n.natAbs := by
  intro n
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast]
    exact pow_mem_wordBallNat he k
  | negSucc k =>
    simp only [zpow_negSucc, Int.natAbs_negSucc]
    rw [← inv_pow]
    exact pow_mem_wordBallNat heinv (k + 1)

private lemma claim8_find_scale {G : Type*} [Group G] [DecidableEq G]
    (R₀ d : ℝ) (hR0_1 : 1 ≤ R₀) (hd : 1 ≤ d)
    (hR0_big : (10 : ℝ) ^ (10000 * d) ≤ R₀)
    (H : Subgroup G) [DecidablePred (· ∈ H)] (S : Finset G)
    (hcardR0 : ((wordBall S R₀).card : ℝ) ≤ R₀ ^ d) :
    ∃ R : ℕ, 1 ≤ R ∧ R₀ ^ ((1 : ℝ) / 30) ≤ (R : ℝ) ∧
      ((10 * R : ℕ) : ℝ) ≤ R₀ ^ ((1 : ℝ) / 20) ∧
      (((wordBallNat S (10 * R)).filter (· ∈ H)).card : ℝ) ≤
        (10 : ℝ) ^ (100 * d) * (((wordBallNat S R).filter (· ∈ H)).card : ℝ) := by
  have hR0_pos : 0 < R₀ := by linarith
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlogR0_ge : 10000 * d * Real.log 10 ≤ Real.log R₀ := by
    have h := Real.log_le_log (by positivity) hR0_big
    rwa [Real.log_rpow (by norm_num)] at h
  -- Step 1: Choose r0 = ⌈R0^(1/30)⌉₊ and k = ⌊log(R0^(1/20) / r0) / log 10⌋₊
  let r₀ : ℕ := ⌈R₀ ^ ((1 : ℝ) / 30)⌉₊
  have hR30_ge : (10 : ℝ) ^ (10 : ℝ) ≤ R₀ ^ ((1 : ℝ) / 30) := by
    calc (10 : ℝ) ^ (10 : ℝ)
        ≤ (10 : ℝ) ^ (10000 * d * ((1 : ℝ) / 30)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      _ = ((10 : ℝ) ^ (10000 * d)) ^ ((1 : ℝ) / 30) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      _ ≤ R₀ ^ ((1 : ℝ) / 30) := Real.rpow_le_rpow (by positivity) hR0_big (by norm_num)
  have h10_10_ge1 : (1 : ℝ) ≤ (10 : ℝ) ^ (10 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hr0_ge : R₀ ^ ((1 : ℝ) / 30) ≤ (r₀ : ℝ) := Nat.le_ceil _
  have hr0_pos : 1 ≤ r₀ := by
    have h1 : (1 : ℝ) ≤ (r₀ : ℝ) := by linarith
    exact_mod_cast h1
  have hr0_le : (r₀ : ℝ) ≤ 2 * R₀ ^ ((1 : ℝ) / 30) := by
    have h1 : (r₀ : ℝ) < R₀ ^ ((1 : ℝ) / 30) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hratio_ge : (1 / 2 : ℝ) * R₀ ^ ((1 : ℝ) / 60) ≤ R₀ ^ ((1 : ℝ) / 20) / (r₀ : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (r₀ : ℝ))]
    calc (1 / 2 : ℝ) * R₀ ^ ((1 : ℝ) / 60) * (r₀ : ℝ)
        ≤ (1 / 2 : ℝ) * R₀ ^ ((1 : ℝ) / 60) * (2 * R₀ ^ ((1 : ℝ) / 30)) :=
          mul_le_mul_of_nonneg_left hr0_le (by positivity)
      _ = R₀ ^ ((1 : ℝ) / 60) * R₀ ^ ((1 : ℝ) / 30) := by ring
      _ = R₀ ^ ((1 : ℝ) / 20) := by
          rw [← Real.rpow_add hR0_pos]; congr 1; norm_num
  have hratio_pos : 0 < R₀ ^ ((1 : ℝ) / 20) / (r₀ : ℝ) :=
    lt_of_lt_of_le (by positivity) hratio_ge
  let k : ℕ := ⌊Real.log (R₀ ^ ((1 : ℝ) / 20) / (r₀ : ℝ)) / Real.log 10⌋₊
  have hk_lower : (1 / 100 : ℝ) * (Real.log R₀ / Real.log 10) ≤ (k : ℝ) := by
    have hlog2_lt : Real.log 2 < Real.log 10 := Real.log_lt_log (by norm_num) (by norm_num)
    have hlog_ratio : (1 / 60 : ℝ) * Real.log R₀ - Real.log 2 ≤
        Real.log (R₀ ^ ((1 : ℝ) / 20) / (r₀ : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) hratio_ge
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hR0_pos,
        Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h1
      linarith
    have hdiv_ge : (1 / 60 : ℝ) * (Real.log R₀ / Real.log 10) - 1 ≤
        Real.log (R₀ ^ ((1 : ℝ) / 20) / (r₀ : ℝ)) / Real.log 10 := by
      rw [le_div_iff₀ hlog10_pos]
      have hmul : ((1 / 60 : ℝ) * (Real.log R₀ / Real.log 10) - 1) * Real.log 10 =
          (1 / 60 : ℝ) * Real.log R₀ - Real.log 10 := by
        field_simp [hlog10_pos.ne']
      linarith
    have hlt_k1 : Real.log (R₀ ^ ((1 : ℝ) / 20) / (r₀ : ℝ)) / Real.log 10 < (k : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hbig : 10000 ≤ Real.log R₀ / Real.log 10 := by
      rw [le_div_iff₀ hlog10_pos]; nlinarith
    linarith
  have hk_pos : 0 < k := by
    have hbig : 10000 ≤ Real.log R₀ / Real.log 10 := by
      rw [le_div_iff₀ hlog10_pos]; nlinarith
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast h1
  have h10k_le : ((10 ^ k * r₀ : ℕ) : ℝ) ≤ R₀ ^ ((1 : ℝ) / 20) := by
    have hlog_nonneg : 0 ≤ Real.log (R₀ ^ ((1 : ℝ) / 20) / (r₀ : ℝ)) / Real.log 10 := by
      have hbig : 10000 ≤ Real.log R₀ / Real.log 10 := by
        rw [le_div_iff₀ hlog10_pos]; nlinarith
      have hlt : (k : ℝ) ≤ Real.log (R₀ ^ ((1 : ℝ) / 20) / (r₀ : ℝ)) / Real.log 10 ∨
          Real.log (R₀ ^ ((1 : ℝ) / 20) / (r₀ : ℝ)) / Real.log 10 < 0 := by
        by_cases h0 : 0 ≤ Real.log (R₀ ^ ((1 : ℝ) / 20) / (r₀ : ℝ)) / Real.log 10
        · exact Or.inl (Nat.floor_le h0)
        · exact Or.inr (lt_of_not_ge h0)
      rcases hlt with h1 | h2
      · linarith only [h1, hk_lower, hbig]
      · exfalso
        have hk0 : k = 0 := Nat.floor_eq_zero.mpr (by linarith only [h2])
        have : (100 : ℝ) ≤ (k : ℝ) := by linarith only [hk_lower, hbig]
        rw [hk0, Nat.cast_zero] at this
        norm_num at this
    have hk_le : (k : ℝ) ≤ Real.log (R₀ ^ ((1 : ℝ) / 20) / (r₀ : ℝ)) / Real.log 10 :=
      Nat.floor_le hlog_nonneg
    have h10k : (10 : ℝ) ^ k ≤ R₀ ^ ((1 : ℝ) / 20) / (r₀ : ℝ) := by
      rw [← Real.exp_log hratio_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
      exact Real.exp_le_exp.mpr (by
        have := (le_div_iff₀ hlog10_pos).mp hk_le
        linarith)
    push_cast
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (r₀ : ℝ))).mp h10k
  have hR20_le_R0 : R₀ ^ ((1 : ℝ) / 20) ≤ R₀ := by
    calc R₀ ^ ((1 : ℝ) / 20) ≤ R₀ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hR0_1 (by norm_num)
      _ = R₀ := Real.rpow_one R₀
  -- Step 2: First pigeonhole on |B_S(10^j r₀) ∩ H|
  let BH : ℕ → Finset G := fun m => (wordBallNat S m).filter (· ∈ H)
  have hBH_pos : ∀ m, (0 : ℝ) < ((BH m).card : ℝ) := fun m =>
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨one_mem_wordBallNat S m, H.one_mem⟩⟩)
  have hex_j : ∃ j < k,
      ((BH (10 ^ (j + 1) * r₀)).card : ℝ) ≤
        R₀ ^ (d / (k : ℝ)) * ((BH (10 ^ j * r₀)).card : ℝ) := by
    by_contra hno
    push_neg at hno
    have hprod_gt : (R₀ ^ (d / (k : ℝ))) ^ k <
        ∏ j ∈ Finset.range k,
          (((BH (10 ^ (j + 1) * r₀)).card : ℝ) / ((BH (10 ^ j * r₀)).card : ℝ)) := by
      calc (R₀ ^ (d / (k : ℝ))) ^ k
          = ∏ _j ∈ Finset.range k, R₀ ^ (d / (k : ℝ)) := by
              rw [Finset.prod_const, Finset.card_range]
        _ < ∏ j ∈ Finset.range k,
              (((BH (10 ^ (j + 1) * r₀)).card : ℝ) / ((BH (10 ^ j * r₀)).card : ℝ)) := by
            refine prod_lt_prod_range k _ _ hk_pos (fun _ _ => by positivity) (fun j hj => ?_)
            rw [lt_div_iff₀ (hBH_pos _)]
            exact hno j hj
    have htele : ∏ j ∈ Finset.range k,
          (((BH (10 ^ (j + 1) * r₀)).card : ℝ) / ((BH (10 ^ j * r₀)).card : ℝ)) =
        ((BH (10 ^ k * r₀)).card : ℝ) / ((BH r₀).card : ℝ) := by
      clear hprod_gt hno h10k_le hk_lower hk_pos
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.prod_empty, pow_zero, one_mul]
        exact (div_self (hBH_pos r₀).ne').symm
      | succ m ih =>
        rw [Finset.prod_range_succ, ih]
        field_simp [(hBH_pos (10 ^ m * r₀)).ne', (hBH_pos r₀).ne']
    rw [htele] at hprod_gt
    have hpow_eq : (R₀ ^ (d / (k : ℝ))) ^ k = R₀ ^ d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0_pos.le]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      rw [div_mul_cancel₀ d hk_ne]
    rw [hpow_eq] at hprod_gt
    have hBHk_le : ((BH (10 ^ k * r₀)).card : ℝ) ≤ R₀ ^ d := by
      have hsub : BH (10 ^ k * r₀) ⊆ wordBall S R₀ := by
        intro x hx
        rw [wordBall, if_pos hR0_pos.le]
        exact wordBallNat_mono S (Nat.le_floor (h10k_le.trans hR20_le_R0))
          (Finset.mem_filter.mp hx).1
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hcardR0
    have hden_ge1 : (1 : ℝ) ≤ ((BH r₀).card : ℝ) :=
      Nat.one_le_cast.mpr (Finset.card_pos.mpr
        ⟨1, Finset.mem_filter.mpr ⟨one_mem_wordBallNat S r₀, H.one_mem⟩⟩)
    have hdiv_le : ((BH (10 ^ k * r₀)).card : ℝ) / ((BH r₀).card : ℝ) ≤ R₀ ^ d :=
      (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    linarith
  rcases hex_j with ⟨j, hjk, hdoub⟩
  let R : ℕ := 10 ^ j * r₀
  have hR_ge_r0 : r₀ ≤ R := Nat.le_mul_of_pos_left r₀ (by positivity)
  have hR_ge_R30 : R₀ ^ ((1 : ℝ) / 30) ≤ (R : ℝ) := hr0_ge.trans (Nat.cast_le.mpr hR_ge_r0)
  have h10R_le : ((10 * R : ℕ) : ℝ) ≤ R₀ ^ ((1 : ℝ) / 20) := by
    have h1 : 10 * R ≤ 10 ^ k * r₀ := by
      calc 10 * R = 10 ^ (j + 1) * r₀ := by dsimp only [R]; ring
        _ ≤ 10 ^ k * r₀ := Nat.mul_le_mul_right r₀ (Nat.pow_le_pow_right (by norm_num) hjk)
    exact (Nat.cast_le.mpr h1).trans h10k_le
  have hR0dk_le : R₀ ^ (d / (k : ℝ)) ≤ (10 : ℝ) ^ (100 * d) := by
    rw [Real.rpow_def_of_pos hR0_pos, Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have h1 : Real.log R₀ * (d / (k : ℝ)) = d * (Real.log R₀ / (k : ℝ)) := by ring
    rw [h1]
    have h2 : Real.log R₀ / (k : ℝ) ≤ 100 * Real.log 10 := by
      rw [div_le_iff₀ hk_posR]
      have := (mul_le_mul_of_nonneg_left hk_lower (by norm_num : (0 : ℝ) ≤ 100))
      have h3 := mul_le_mul_of_nonneg_right this hlog10_pos.le
      have h4 : 100 * ((1 / 100 : ℝ) * (Real.log R₀ / Real.log 10)) * Real.log 10 = Real.log R₀ := by
        field_simp [hlog10_pos.ne']
      linarith
    nlinarith
  let B₀ : Finset G := BH R
  let B10 : Finset G := BH (10 * R)
  have hB10_le : (B10.card : ℝ) ≤ (10 : ℝ) ^ (100 * d) * (B₀.card : ℝ) := by
    have h10eq : 10 * R = 10 ^ (j + 1) * r₀ := by dsimp only [R]; ring
    dsimp only [B10, B₀]
    rw [h10eq]
    exact hdoub.trans (mul_le_mul_of_nonneg_right hR0dk_le (Nat.cast_nonneg _))
  exact ⟨R, hr0_pos.trans hR_ge_r0, hR_ge_R30, h10R_le, hB10_le⟩

theorem prove_claim_8 : claim_8 := by
  refine ⟨(10 : ℝ) ^ (10000 : ℝ), 3, by positivity, by norm_num, ?_⟩
  intro R₀ d hR0_1 hd hR0_ge G _ _ H hHnorm S S_H e hSH_fg hSH_cl hS_eq _ hgrowth
  classical
  rcases hgrowth with ⟨hSgen, hcardR0⟩
  have hR0_pos : 0 < R₀ := by linarith
  have hR0_big : (10 : ℝ) ^ (10000 * d) ≤ R₀ := by
    calc (10 : ℝ) ^ (10000 * d) = ((10 : ℝ) ^ (10000 : ℝ)) ^ d := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      _ ≤ R₀ := hR0_ge
  clear hR0_ge
  obtain ⟨R, hR_pos, hR_ge_R30, h10R_le, hB10_le⟩ :=
    claim8_find_scale R₀ d hR0_1 hd hR0_big H S hcardR0
  let BH : ℕ → Finset G := fun m => (wordBallNat S m).filter (· ∈ H)
  have hBH_pos : ∀ m, (0 : ℝ) < ((BH m).card : ℝ) := fun m =>
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨one_mem_wordBallNat S m, H.one_mem⟩⟩)
  let B₀ : Finset G := BH R
  let B10 : Finset G := BH (10 * R)
  -- Step 3: Second pigeonhole on conjugated unions A_N
  let K : ℕ := ⌊(10 : ℝ) ^ (100 * d)⌋₊ + 1
  have hK_gt : (10 : ℝ) ^ (100 * d) < (K : ℝ) := by
    dsimp only [K]; push_cast; exact Nat.lt_floor_add_one _
  have hK_le : (K : ℝ) ≤ 2 * (10 : ℝ) ^ (100 * d) := by
    have h1 : (⌊(10 : ℝ) ^ (100 * d)⌋₊ : ℝ) ≤ (10 : ℝ) ^ (100 * d) := Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ (10 : ℝ) ^ (100 * d) := Real.one_le_rpow (by norm_num) (by positivity)
    dsimp only [K]; push_cast; linarith
  have hK_pos : 0 < K := Nat.succ_pos _
  let Δ : ℕ := R / (2 * K)
  have hΔ_ge : 2 * R₀ ^ ((1 : ℝ) / 100) ≤ (Δ : ℝ) := by
    have hR7 : (10 : ℝ) ^ (200 * d) ≤ R₀ ^ ((7 : ℝ) / 300) := by
      calc (10 : ℝ) ^ (200 * d)
          ≤ (10 : ℝ) ^ (10000 * d * ((7 : ℝ) / 300)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
        _ = ((10 : ℝ) ^ (10000 * d)) ^ ((7 : ℝ) / 300) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
        _ ≤ R₀ ^ ((7 : ℝ) / 300) := Real.rpow_le_rpow (by positivity) hR0_big (by norm_num)
    have h100_big : 12 * (10 : ℝ) ^ (100 * d) ≤ (10 : ℝ) ^ (200 * d) := by
      have h12 : (12 : ℝ) ≤ (10 : ℝ) ^ (100 * d) := by
        calc (12 : ℝ) ≤ (10 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (10 : ℝ) ^ (100 * d) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hd])
      have hmul : (10 : ℝ) ^ (100 * d) * (10 : ℝ) ^ (100 * d) = (10 : ℝ) ^ (200 * d) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have hpos100 : 0 < (10 : ℝ) ^ (100 * d) := Real.rpow_pos_of_pos (by norm_num) _
      calc 12 * (10 : ℝ) ^ (100 * d)
          ≤ (10 : ℝ) ^ (100 * d) * (10 : ℝ) ^ (100 * d) :=
            mul_le_mul_of_nonneg_right h12 hpos100.le
        _ = (10 : ℝ) ^ (200 * d) := hmul
    have h2K_pos : (0 : ℝ) < ((2 * K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv_ge : 3 * R₀ ^ ((1 : ℝ) / 100) ≤ (R : ℝ) / ((2 * K : ℕ) : ℝ) := by
      rw [le_div_iff₀ h2K_pos]
      have h2K : ((2 * K : ℕ) : ℝ) ≤ 4 * (10 : ℝ) ^ (100 * d) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]; linarith only [hK_le]
      have hR100_nn : 0 ≤ R₀ ^ ((1 : ℝ) / 100) := Real.rpow_nonneg hR0_pos.le _
      calc 3 * R₀ ^ ((1 : ℝ) / 100) * ((2 * K : ℕ) : ℝ)
          ≤ 3 * R₀ ^ ((1 : ℝ) / 100) * (4 * (10 : ℝ) ^ (100 * d)) :=
            mul_le_mul_of_nonneg_left h2K (mul_nonneg (by norm_num) hR100_nn)
        _ = (12 * (10 : ℝ) ^ (100 * d)) * R₀ ^ ((1 : ℝ) / 100) := by ring
        _ ≤ R₀ ^ ((7 : ℝ) / 300) * R₀ ^ ((1 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_right (h100_big.trans hR7) hR100_nn
        _ = R₀ ^ ((1 : ℝ) / 30) := by rw [← Real.rpow_add hR0_pos]; congr 1; norm_num
        _ ≤ (R : ℝ) := hR_ge_R30
    have hfloor_ge : (R : ℝ) / ((2 * K : ℕ) : ℝ) - 1 < (Δ : ℝ) := by
      have hmod : R < (Δ + 1) * (2 * K) := by
        have hlt := Nat.lt_div_mul_add (a := R) (b := 2 * K) (by omega)
        dsimp only [Δ]; linarith only [hlt]
      have hmodR : (R : ℝ) < ((Δ : ℝ) + 1) * ((2 * K : ℕ) : ℝ) := by exact_mod_cast hmod
      have hdiv_lt : (R : ℝ) / ((2 * K : ℕ) : ℝ) < (Δ : ℝ) + 1 :=
        (div_lt_iff₀ h2K_pos).mpr hmodR
      linarith only [hdiv_lt]
    have hR100_ge1 : 1 ≤ R₀ ^ ((1 : ℝ) / 100) := Real.one_le_rpow hR0_1 (by norm_num)
    linarith only [hdiv_ge, hfloor_ge, hR100_ge1]
  have hΔ_pos : 0 < Δ := by
    have hR100_ge1 : 1 ≤ R₀ ^ ((1 : ℝ) / 100) := Real.one_le_rpow hR0_1 (by norm_num)
    have : (1 : ℝ) ≤ (Δ : ℝ) := by linarith only [hΔ_ge, hR100_ge1]
    exact_mod_cast this
  have hKΔ_le : K * Δ ≤ R := by
    have h1 : Δ * (2 * K) ≤ R := Nat.div_mul_le_self R (2 * K)
    nlinarith
  let A : ℕ → Finset G := fun N =>
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).biUnion fun n => B₀.image fun h => e ^ n * h * e ^ (-n)
  let P : ℕ → Finset G := fun N => (A N).biUnion fun a => B₀.image fun b => a * b
  have hA_mono : ∀ {m n : ℕ}, m ≤ n → A m ⊆ A n := by
    intro m n hmn
    apply Finset.biUnion_subset_biUnion_of_subset_left
    intro z hz
    rw [Finset.mem_Icc] at hz ⊢
    omega
  have hP_mono : ∀ {m n : ℕ}, m ≤ n → P m ⊆ P n := fun hmn =>
    Finset.biUnion_subset_biUnion_of_subset_left _ (hA_mono hmn)
  have hB0_sub_A : ∀ N, B₀ ⊆ A N := by
    intro N h hh
    refine Finset.mem_biUnion.mpr ⟨(0 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨h, hh, by simp⟩
  have hB0_sub_P0 : B₀ ⊆ P 0 := by
    intro h hh
    refine Finset.mem_biUnion.mpr ⟨1, hB0_sub_A 0
      (Finset.mem_filter.mpr ⟨one_mem_wordBallNat S R, H.one_mem⟩), ?_⟩
    exact Finset.mem_image.mpr ⟨h, hh, one_mul h⟩
  have he_mem_S : e ∈ S := by rw [hS_eq]; simp
  have heinv_mem_S : e⁻¹ ∈ S := by rw [hS_eq]; simp
  have hA_sub_3R : ∀ N ≤ R, ∀ x ∈ A N, x ∈ wordBallNat S (3 * R) ∧ x ∈ H := by
    intro N hNR x hx
    rcases Finset.mem_biUnion.mp hx with ⟨n, hn, hx'⟩
    rcases Finset.mem_image.mp hx' with ⟨h, hh, rfl⟩
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
    have hn_abs : n.natAbs ≤ R := by omega
    have hh_ball : h ∈ wordBallNat S R := (Finset.mem_filter.mp hh).1
    have hh_H : h ∈ H := (Finset.mem_filter.mp hh).2
    refine ⟨?_, ?_⟩
    · have h1 : e ^ n ∈ wordBallNat S R :=
        wordBallNat_mono S hn_abs (zpow_mem_wordBallNat he_mem_S heinv_mem_S n)
      have h2 : e ^ (-n) ∈ wordBallNat S R :=
        wordBallNat_mono S (by simpa using hn_abs) (zpow_mem_wordBallNat he_mem_S heinv_mem_S (-n))
      rw [show 3 * R = R + R + R by ring]
      exact mul_mem_wordBallNat (mul_mem_wordBallNat h1 hh_ball) h2
    · have hconj : e ^ n * h * (e ^ n)⁻¹ ∈ H := hHnorm.conj_mem h hh_H (e ^ n)
      rwa [zpow_neg]
  have hP_sub_B10 : ∀ N ≤ R, P N ⊆ B10 := by
    intro N hNR z hz
    rcases Finset.mem_biUnion.mp hz with ⟨a, ha, hz'⟩
    rcases Finset.mem_image.mp hz' with ⟨b, hb, rfl⟩
    obtain ⟨ha_ball, ha_H⟩ := hA_sub_3R N hNR a ha
    have hb_ball : b ∈ wordBallNat S R := (Finset.mem_filter.mp hb).1
    have hb_H : b ∈ H := (Finset.mem_filter.mp hb).2
    refine Finset.mem_filter.mpr ⟨?_, H.mul_mem ha_H hb_H⟩
    exact wordBallNat_mono S (by omega : 3 * R + R ≤ 10 * R) (mul_mem_wordBallNat ha_ball hb_ball)
  have hex_t : ∃ t < K, (P ((t + 1) * Δ)).card < (P (t * Δ)).card + B₀.card := by
    by_contra hno
    push_neg at hno
    have hgrow : ∀ t ≤ K, (t + 1) * B₀.card ≤ (P (t * Δ)).card := by
      intro t ht
      induction t with
      | zero =>
        simpa using Finset.card_le_card hB0_sub_P0
      | succ m ih =>
        have h1 := hno m (by omega)
        have h2 := ih (by omega)
        have hmul : (m + 1 + 1) * B₀.card = (m + 1) * B₀.card + B₀.card := by ring
        omega
    have hbig := hgrow K le_rfl
    have hle_B10 : (P (K * Δ)).card ≤ B10.card := Finset.card_le_card (hP_sub_B10 (K * Δ) hKΔ_le)
    have h1 : ((K : ℝ) + 1) * (B₀.card : ℝ) ≤ (B10.card : ℝ) := by
      have : (K + 1) * B₀.card ≤ B10.card := hbig.trans hle_B10
      exact_mod_cast this
    have hB0_posR : (0 : ℝ) < (B₀.card : ℝ) := hBH_pos R
    have hB10_le' : (B10.card : ℝ) ≤ (10 : ℝ) ^ (100 * d) * (B₀.card : ℝ) := hB10_le
    nlinarith only [h1, hB10_le', hK_gt, hB0_posR]
  rcases hex_t with ⟨t, htK, hP_small⟩
  let N : ℕ := t * Δ
  have hN_le : N ≤ R := (Nat.mul_le_mul_right Δ htK.le).trans hKΔ_le
  let S_tilde : Finset G := A N
  have hB0_sym : ∀ b ∈ B₀, b⁻¹ ∈ B₀ := fun b hb => by
    rcases Finset.mem_filter.mp hb with ⟨hb1, hb2⟩
    exact Finset.mem_filter.mpr ⟨inv_mem_wordBallNat hSgen.1.2 hb1, H.inv_mem hb2⟩
  have hSt_fg : IsFinGenSubgroup S_tilde := by
    refine ⟨⟨1, hB0_sub_A N (Finset.mem_filter.mpr ⟨one_mem_wordBallNat S R, H.one_mem⟩)⟩, ?_⟩
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨n, hn, hx'⟩
    rcases Finset.mem_image.mp hx' with ⟨h, hh, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr ⟨h⁻¹, hB0_sym h hh, ?_⟩⟩
    group
  have hSt_sub : ∀ x ∈ S_tilde, x ∈ wordBall S (R₀ ^ ((1 : ℝ) / 10)) ∧ x ∈ H := by
    intro x hx
    obtain ⟨hx3, hxH⟩ := hA_sub_3R N hN_le x hx
    refine ⟨?_, hxH⟩
    rw [wordBall, if_pos (by positivity)]
    have h3R_le : ((3 * R : ℕ) : ℝ) ≤ R₀ ^ ((1 : ℝ) / 10) := by
      have h1 : ((3 * R : ℕ) : ℝ) ≤ ((10 * R : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have h2 : R₀ ^ ((1 : ℝ) / 20) ≤ R₀ ^ ((1 : ℝ) / 10) :=
        Real.rpow_le_rpow_of_exponent_le hR0_1 (by norm_num)
      exact (h1.trans h10R_le).trans h2
    exact wordBallNat_mono S (Nat.le_floor h3R_le) hx3
  have hSt_cl : Subgroup.closure (S_tilde : Set G) = H := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro x hx; exact (hSt_sub x hx).2
    · rw [← hSH_cl, Subgroup.closure_le]
      intro s hs
      apply Subgroup.subset_closure
      apply hB0_sub_A N
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · have hsS : s ∈ S := by rw [hS_eq]; exact Finset.mem_union_left _ hs
        exact wordBallNat_mono S (by omega : 1 ≤ R) (mem_wordBallNat_one_of_mem hsS)
      · rw [← hSH_cl]; exact Subgroup.subset_closure hs
  -- Step 4: For |n| ≤ Δ, conjugation by e^n maps S_tilde into wordBallNat S_tilde 3
  have hconj_small : ∀ n : ℤ, n.natAbs ≤ Δ → ∀ x ∈ S_tilde,
      e ^ n * x * e ^ (-n) ∈ wordBallNat S_tilde 3 := by
    intro n hn x hx
    set y : G := e ^ n * x * e ^ (-n)
    have hy_in_A : y ∈ A ((t + 1) * Δ) := by
      rcases Finset.mem_biUnion.mp hx with ⟨m, hm, hx'⟩
      rcases Finset.mem_image.mp hx' with ⟨h, hh, rfl⟩
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
      have hn_bounds : -(Δ : ℤ) ≤ n ∧ n ≤ (Δ : ℤ) := by
        have h1 : (n.natAbs : ℤ) ≤ (Δ : ℤ) := Int.ofNat_le.mpr hn
        exact abs_le.mp (by rwa [← Int.natCast_natAbs] : |n| ≤ (Δ : ℤ))
      have hm1' : -((t * Δ : ℕ) : ℤ) ≤ m := hm1
      have hm2' : m ≤ ((t * Δ : ℕ) : ℤ) := hm2
      refine Finset.mem_biUnion.mpr ⟨n + m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · have hcast : -(((t + 1) * Δ : ℕ) : ℤ) = -((t * Δ : ℕ) : ℤ) - (Δ : ℤ) := by push_cast; ring
        omega
      · have hcast : (((t + 1) * Δ : ℕ) : ℤ) = ((t * Δ : ℕ) : ℤ) + (Δ : ℤ) := by push_cast; ring
        omega
      · refine Finset.mem_image.mpr ⟨h, hh, ?_⟩
        dsimp only [y]
        rw [zpow_add, neg_add, zpow_add]
        group
    have hyB_sub : B₀.image (fun b => y * b) ⊆ P ((t + 1) * Δ) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨y, hy_in_A, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
    have hnot_disj : ¬ Disjoint (P N) (B₀.image (fun b => y * b)) := by
      intro hdisj
      have hsub_u : P N ∪ B₀.image (fun b => y * b) ⊆ P ((t + 1) * Δ) :=
        Finset.union_subset (hP_mono (Nat.mul_le_mul_right Δ (Nat.le_succ t))) hyB_sub
      have hcard_u : (P N ∪ B₀.image (fun b => y * b)).card = (P N).card + B₀.card := by
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (mul_right_injective y)]
      have hle := Finset.card_le_card hsub_u
      rw [hcard_u] at hle
      dsimp only [N] at hle
      omega
    rw [Finset.not_disjoint_iff] at hnot_disj
    rcases hnot_disj with ⟨z, hzP, hzY⟩
    rcases Finset.mem_biUnion.mp hzP with ⟨a, ha, hza⟩
    rcases Finset.mem_image.mp hza with ⟨b1, hb1, hz1⟩
    rcases Finset.mem_image.mp hzY with ⟨b2, hb2, hz2⟩
    have hy_eq : y = a * b1 * b2⁻¹ := by
      have heq : y * b2 = a * b1 := hz2.trans hz1.symm
      calc y = (y * b2) * b2⁻¹ := by group
        _ = (a * b1) * b2⁻¹ := by rw [heq]
    rw [hy_eq]
    have ha1 : a ∈ wordBallNat S_tilde 1 := mem_wordBallNat_one_of_mem ha
    have hb1' : b1 ∈ wordBallNat S_tilde 1 := mem_wordBallNat_one_of_mem (hB0_sub_A N hb1)
    have hb2' : b2⁻¹ ∈ wordBallNat S_tilde 1 := mem_wordBallNat_one_of_mem (hB0_sub_A N (hB0_sym b2 hb2))
    rw [show (3 : ℕ) = 1 + 1 + 1 by norm_num]
    exact mul_mem_wordBallNat (mul_mem_wordBallNat ha1 hb1') hb2'
  have hstep_len : ∀ n : ℤ, n.natAbs ≤ Δ → ∀ h ∈ H,
      wordLen S_tilde (e ^ n * h * e ^ (-n)) ≤ 3 * wordLen S_tilde h := by
    intro n hn h hh
    let φ : G →* G :=
      { toFun := fun g => e ^ n * g * e ^ (-n)
        map_one' := by group
        map_mul' := fun a b => by group }
    have hφ_eq : ∀ g : G, φ g = e ^ n * g * e ^ (-n) := fun _ => rfl
    rw [← hφ_eq h]
    exact wordLen_map_le hSt_fg.2 φ 3 (fun s hs => by rw [hφ_eq]; exact hconj_small n hn s hs)
      (by rwa [hSt_cl])
  -- Step 5: Iterate for arbitrary n : ℤ
  have hiter_len : ∀ (q : ℕ) (n : ℤ), n.natAbs ≤ (q + 1) * Δ → ∀ h ∈ H,
      wordLen S_tilde (e ^ n * h * e ^ (-n)) ≤ 3 ^ (q + 1) * wordLen S_tilde h := by
    intro q
    induction q with
    | zero =>
      intro n hn h hh
      have h1 : n.natAbs ≤ Δ := by simpa only [zero_add, one_mul] using hn
      have h2 := hstep_len n h1 h hh
      simpa only [zero_add, pow_one] using h2
    | succ q ih =>
      intro n hn h hh
      by_cases hle : n.natAbs ≤ Δ
      · calc wordLen S_tilde (e ^ n * h * e ^ (-n))
            ≤ 3 * wordLen S_tilde h := hstep_len n hle h hh
          _ ≤ 3 ^ (q + 1 + 1) * wordLen S_tilde h :=
              Nat.mul_le_mul_right _ (by
                have : 1 ≤ 3 ^ (q + 1) := Nat.one_le_pow _ 3 (by norm_num)
                rw [pow_succ]; nlinarith)
      · let sgn : ℤ := if 0 ≤ n then (Δ : ℤ) else -(Δ : ℤ)
        let n' : ℤ := n - sgn
        have hsgn_abs : sgn.natAbs ≤ Δ := by
          dsimp only [sgn]; split_ifs <;> simp
        have hn'_abs : n'.natAbs ≤ (q + 1) * Δ := by
          dsimp only [n', sgn]
          have hmul : (q + 1 + 1) * Δ = (q + 1) * Δ + Δ := by ring
          split_ifs with h0 <;> omega
        have heq : e ^ n * h * e ^ (-n) =
            e ^ sgn * (e ^ n' * h * e ^ (-n')) * e ^ (-sgn) := by
          have hn_eq : n = sgn + n' := by dsimp only [n']; ring
          rw [hn_eq, zpow_add, neg_add, zpow_add]
          group
        have hmid_H : e ^ n' * h * e ^ (-n') ∈ H := by
          have := hHnorm.conj_mem h hh (e ^ n')
          rwa [zpow_neg]
        rw [heq]
        calc wordLen S_tilde (e ^ sgn * (e ^ n' * h * e ^ (-n')) * e ^ (-sgn))
            ≤ 3 * wordLen S_tilde (e ^ n' * h * e ^ (-n')) := hstep_len sgn hsgn_abs _ hmid_H
          _ ≤ 3 * (3 ^ (q + 1) * wordLen S_tilde h) := Nat.mul_le_mul_left 3 (ih n' hn'_abs h hh)
          _ = 3 ^ (q + 1 + 1) * wordLen S_tilde h := by ring
  refine ⟨S_tilde, hSt_fg, hSt_cl, hSt_sub, ?_⟩
  intro n h hh
  let q : ℕ := n.natAbs / Δ
  have hn_le : n.natAbs ≤ (q + 1) * Δ := by
    have hlt := Nat.lt_div_mul_add (a := n.natAbs) (b := Δ) hΔ_pos
    dsimp only [q]; linarith
  have hnat_bound := hiter_len q n hn_le h hh
  have hreal_bound : (wordLen S_tilde (e ^ n * h * e ^ (-n)) : ℝ) ≤
      (3 : ℝ) ^ (q + 1) * (wordLen S_tilde h : ℝ) := by exact_mod_cast hnat_bound
  refine hreal_bound.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [pow_succ, mul_comm ((3 : ℝ) ^ q) 3]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hq_le : (q : ℝ) ≤ |(n : ℝ)| / (Δ : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hΔ_pos)]
    have h1 : q * Δ ≤ n.natAbs := Nat.div_mul_le_self n.natAbs Δ
    have h2 : ((q * Δ : ℕ) : ℝ) ≤ (n.natAbs : ℝ) := Nat.cast_le.mpr h1
    push_cast at h2
    have hnat : (n.natAbs : ℝ) = |(n : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rwa [hnat] at h2
  have hlog3_le : Real.log 3 ≤ 2 := by
    have he : (3 : ℝ) ≤ Real.exp 2 := by
      have h2 := Real.add_one_le_exp (1 : ℝ)
      have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq; linarith
    have h := Real.log_le_log (by norm_num) he
    rwa [Real.log_exp] at h
  have hexp_le : (q : ℝ) * Real.log 3 ≤ |(n : ℝ)| / R₀ ^ ((1 : ℝ) / 100) := by
    calc (q : ℝ) * Real.log 3
        ≤ (|(n : ℝ)| / (Δ : ℝ)) * 2 :=
          mul_le_mul hq_le hlog3_le (Real.log_nonneg (by norm_num)) (by positivity)
      _ = |(n : ℝ)| * (2 / (Δ : ℝ)) := by ring
      _ ≤ |(n : ℝ)| * (1 / R₀ ^ ((1 : ℝ) / 100)) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hΔ_pos) (by positivity)]
          linarith
      _ = |(n : ℝ)| / R₀ ^ ((1 : ℝ) / 100) := by ring
  calc (3 : ℝ) ^ q = (3 : ℝ) ^ (q : ℝ) := (Real.rpow_natCast 3 q).symm
    _ = Real.exp ((q : ℝ) * Real.log 3) := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    _ ≤ Real.exp (|(n : ℝ)| / R₀ ^ ((1 : ℝ) / 100)) := Real.exp_le_exp.mpr hexp_le

/-! ## Proof of claim_9 (Lemma 15.4: Normal polycyclic core index bound) -/

private lemma isPolycyclic_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (hG : IsPolycyclic G₁) : IsPolycyclic G₂ := by
  rcases hG with ⟨k, L, h0, hlast, hstep⟩
  refine ⟨k, fun i => (L i).map e.toMonoidHom, ?_, ?_, ?_⟩
  · simp [h0]
  · dsimp only
    rw [hlast, Subgroup.map_top_of_surjective _ e.surjective]
  · intro i
    rcases hstep i with ⟨hle, hnorm, hcyc⟩
    haveI : ((L i.castSucc).subgroupOf (L i.succ)).Normal := hnorm
    haveI : IsCyclic ((L i.succ) ⧸ (L i.castSucc).subgroupOf (L i.succ)) := hcyc
    have hnorm2 : (((L i.castSucc).map e.toMonoidHom).subgroupOf
        ((L i.succ).map e.toMonoidHom)).Normal := by
      constructor
      intro n hn g
      rcases n with ⟨y, hy⟩
      rcases g with ⟨z, hz⟩
      rcases hy with ⟨y0, hy0, rfl⟩
      rcases hz with ⟨z0, hz0, rfl⟩
      have hy0' : y0 ∈ L i.castSucc := by
        rcases hn with ⟨u, hu, hueq⟩
        have : u = y0 := e.injective hueq
        rwa [← this]
      have hconj : z0 * y0 * z0⁻¹ ∈ L i.castSucc :=
        hnorm.conj_mem ⟨y0, hle hy0'⟩ hy0' ⟨z0, hz0⟩
      refine ⟨z0 * y0 * z0⁻¹, hconj, ?_⟩
      change e (z0 * y0 * z0⁻¹) = e z0 * e y0 * (e z0)⁻¹
      simp [map_mul, map_inv]
    haveI := hnorm2
    refine ⟨Subgroup.map_mono hle, hnorm2, ?_⟩
    let hom : (L i.succ) →*
        ((L i.succ).map e.toMonoidHom) ⧸
          ((L i.castSucc).map e.toMonoidHom).subgroupOf ((L i.succ).map e.toMonoidHom) :=
      (QuotientGroup.mk' _).comp
        { toFun := fun x => ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
          map_one' := by ext; exact map_one e
          map_mul' := fun _ _ => by ext; exact map_mul e _ _ }
    have hker : (L i.castSucc).subgroupOf (L i.succ) ≤ hom.ker := by
      intro x hx
      simp only [MonoidHom.mem_ker, hom, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
      rw [QuotientGroup.eq_one_iff]
      exact ⟨x.1, hx, rfl⟩
    let ψ := QuotientGroup.lift _ hom hker
    have hsurj : Function.Surjective ψ := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H y =>
        rcases y with ⟨y, hy⟩
        rcases hy with ⟨x, hx, rfl⟩
        exact ⟨QuotientGroup.mk ⟨x, hx⟩, rfl⟩
    exact isCyclic_of_surjective ψ hsurj

private lemma isPolycyclic_of_subgroup {G : Type*} [Group G] (hG : IsPolycyclic G)
    (K : Subgroup G) : IsPolycyclic K := by
  rcases hG with ⟨k, H, h0, hlast, hstep⟩
  refine ⟨k, fun i => (H i).subgroupOf K, ?_, ?_, ?_⟩
  · ext x; simp [h0]
  · ext x; simp [hlast]
  · intro i
    rcases hstep i with ⟨hle, hnorm, hcyc⟩
    haveI : ((H i.castSucc).subgroupOf (H i.succ)).Normal := hnorm
    haveI : IsCyclic ((H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ)) := hcyc
    have hnormK : (((H i.castSucc).subgroupOf K).subgroupOf ((H i.succ).subgroupOf K)).Normal := by
      constructor
      intro n hn g
      have h1 : (⟨(g.1 : G), g.2⟩ : H i.succ) *
          (⟨(n.1 : G), n.2⟩ : H i.succ) *
          (⟨(g.1 : G), g.2⟩ : H i.succ)⁻¹ ∈ (H i.castSucc).subgroupOf (H i.succ) :=
        hnorm.conj_mem ⟨(n.1 : G), n.2⟩ hn ⟨(g.1 : G), g.2⟩
      exact h1
    haveI := hnormK
    refine ⟨fun x hx => hle hx, hnormK, ?_⟩
    let hom : ((H i.succ).subgroupOf K) →* (H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ) :=
      (QuotientGroup.mk' ((H i.castSucc).subgroupOf (H i.succ))).comp
        { toFun := fun x => ⟨(x.1 : G), x.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
    have hker : ((H i.castSucc).subgroupOf K).subgroupOf ((H i.succ).subgroupOf K) ≤ hom.ker := by
      intro x hx
      simp only [MonoidHom.mem_ker, hom, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
      rw [QuotientGroup.eq_one_iff]
      exact hx
    let ψ : ((H i.succ).subgroupOf K) ⧸
          ((H i.castSucc).subgroupOf K).subgroupOf ((H i.succ).subgroupOf K) →*
          (H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ) :=
      QuotientGroup.lift _ hom hker
    have hinj : Function.Injective ψ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro q hq
      induction q using QuotientGroup.induction_on with
      | H x =>
        rw [MonoidHom.mem_ker] at hq
        change QuotientGroup.mk (⟨(x.1 : G), x.2⟩ : H i.succ) = 1 at hq
        rw [QuotientGroup.eq_one_iff] at hq
        rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
        exact hq
    exact isCyclic_of_injective ψ hinj

theorem prove_claim_9 : claim_9 := by
  intro G _ G' I J hfinG' hidxG' G'' hnormG'' hfinG'' hidxG'' hpolyG''
  let K : Subgroup G := G''.map G'.subtype
  have hK_le : K ≤ G' := Subgroup.map_subtype_le G''
  have hrel : K.relIndex G' = G''.index := by
    rw [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective Subtype.val_injective]
  have hK_idx_eq : K.index = G''.index * G'.index := by
    rw [← hrel, Subgroup.relIndex_mul_index hK_le]
  have hK_fin : K.FiniteIndex := by
    constructor
    rw [hK_idx_eq]
    exact mul_ne_zero (Subgroup.index_ne_zero_of_finite) (Subgroup.index_ne_zero_of_finite)
  have hK_le_IJ : K.index ≤ I * J := by
    rw [hK_idx_eq, mul_comm]
    exact Nat.mul_le_mul hidxG' hidxG''
  let H : Subgroup G := K.normalCore
  have hH_norm : H.Normal := K.normalCore_normal
  have hH_dvd : H.index ∣ Nat.factorial K.index := K.index_normalCore_dvd_factorial_index
  have hH_fin : H.FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero _) hH_dvd⟩
  have hH_idx : H.index ≤ Nat.factorial (I * J) :=
    (K.index_normalCore_le_factorial_index).trans (Nat.factorial_le hK_le_IJ)
  have hpolyK : IsPolycyclic K :=
    isPolycyclic_of_mulEquiv (Subgroup.equivMapOfInjective G'' G'.subtype Subtype.val_injective) hpolyG''
  have hH_le_K : H ≤ K := K.normalCore_le
  have hpolyH : IsPolycyclic H := by
    have hsub := isPolycyclic_of_subgroup hpolyK (H.subgroupOf K)
    let eH : (H.subgroupOf K) ≃* H :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, hH_le_K x.2⟩, x.2⟩
        left_inv := fun x => by cases x; rfl
        right_inv := fun x => by cases x; rfl
        map_mul' := fun _ _ => rfl }
    exact isPolycyclic_of_mulEquiv eH hsub
  exact ⟨H, hH_norm, hH_fin, hH_idx, hpolyH⟩

/-! ## Refutation of claim_10 (Lemma 15.8) -/

theorem refute_claim_10 : ¬ claim_10 := by
  rintro ⟨C, hC⟩
  let F : ℝ → ℝ := fun _ => 2
  have hF : ∀ x : ℝ, 0 < x → 0 < F x := fun _ _ => by norm_num [F]
  let e : Fin 1 → ZMod 2 := fun _ => (1 : ZMod 2)
  have hgen : AddSubgroup.closure (symAddGen e : Set (ZMod 2)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    fin_cases x
    · exact AddSubgroup.zero_mem _
    · apply AddSubgroup.subset_closure
      change (1 : ZMod 2) ∈ symAddGen e
      simp [symAddGen, e]
  obtain ⟨M, _, _, D', hD'1, hD'le, f, _, htf⟩ :=
    hC F hF 1 le_rfl (ZMod 2) e hgen
  have hD'eq : D' = 1 := le_antisymm hD'le hD'1
  subst hD'eq
  let n₁ : Fin 1 → ℤ := fun _ => 1
  let n₂ : Fin 1 → ℤ := fun _ => -1
  have hn1 : (∑ i : Fin 1, |(n₁ i : ℝ)|) ≤ F (M : ℝ) := by
    simp [n₁, F]
  have hn2 : (∑ i : Fin 1, |(n₂ i : ℝ)|) ≤ F (M : ℝ) := by
    simp [n₂, F]
  have hsum_eq : (∑ i : Fin 1, n₁ i • f i) = ∑ i : Fin 1, n₂ i • f i := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, n₁, n₂,
      one_zsmul, neg_zsmul]
    generalize hv : f 0 = v
    fin_cases v <;> rfl
  have heq := htf n₁ n₂ hn1 hn2 hsum_eq
  have h1neg1 : (1 : ℤ) = -1 := congrFun heq 0
  omega

end Audit.A2948
