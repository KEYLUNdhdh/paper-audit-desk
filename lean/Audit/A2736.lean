import Mathlib

set_option autoImplicit false

namespace Audit.A2736

/-- Adjacency in the exponential graph. The relation R encodes a finite graph,
loops allowed, so it is a symmetric relation rather than a loopless graph. -/
def ExpAdj {V : Type*} {c : ℕ} (R : V → V → Prop) (φ ψ : V → Fin c) : Prop :=
  φ ≠ ψ ∧ ∀ x y : V, R x y → φ x ≠ ψ y

/-- A proper coloring of the exponential graph. -/
def ExpProper {V : Type*} {c : ℕ} (R : V → V → Prop) (Ψ : (V → Fin c) → Fin c) : Prop :=
  ∀ φ ψ : V → Fin c, ExpAdj R φ ψ → Ψ φ ≠ Ψ ψ

/-- A suited coloring: color i is assigned to the constant mapping with value i. -/
def Suited {V : Type*} {c : ℕ} (Ψ : (V → Fin c) → Fin c) : Prop :=
  ∀ i : Fin c, Ψ (fun _ => i) = i

/-- A color class is v-robust when every mapping in the class takes value b
somewhere on the closed neighborhood of v. -/
def Robust {V : Type*} {c : ℕ} (R : V → V → Prop) (Ψ : (V → Fin c) → Fin c)
    (v : V) (b : Fin c) : Prop :=
  ∀ φ : V → Fin c, Ψ φ = b → ∃ w : V, (w = v ∨ R w v) ∧ φ w = b

/-- The number of v-robust colors. -/
noncomputable def robustCount {V : Type*} {c : ℕ} (R : V → V → Prop)
    (Ψ : (V → Fin c) → Fin c) (v : V) : ℕ :=
  Nat.card {b : Fin c // Robust R Ψ v b}

/-- The class I(u, b): mappings of color b taking value b at u. -/
def ClassSet {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}
    (Ψ : (V → Fin c) → Fin c) (u : V) (b : Fin c) : Finset (V → Fin c) :=
  Finset.univ.filter (fun φ => Ψ φ = b ∧ φ u = b)

/-- The integer ceiling of 3.1 times q. -/
noncomputable def cval31 (q : ℕ) : ℕ := Nat.ceil (31 * (q : ℝ) / 10)

/-- Adjacency in the strong product of G with the complete graph on q vertices,
as printed: an edge in G, or the same G-vertex with distinct second coordinates. -/
def StrongAdj {V : Type*} (G : SimpleGraph V) (q : ℕ) (p r : V × Fin q) : Prop :=
  G.Adj p.1 r.1 ∨ (p.1 = r.1 ∧ p.2 ≠ r.2)

/-- The strong product as a simple graph. -/
def strongGraph {V : Type*} (G : SimpleGraph V) (q : ℕ) : SimpleGraph (V × Fin q) where
  Adj := StrongAdj G q
  symm := ⟨by
    intro p r h
    obtain ⟨u, i⟩ := p
    obtain ⟨v, j⟩ := r
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨h1.symm, Ne.symm h2⟩⟩
  loopless := ⟨by
    intro p h
    obtain ⟨u, i⟩ := p
    rcases h with h | ⟨h1, h2⟩
    · exact G.irrefl h
    · exact h2 rfl⟩

/-- Colorability of a simple graph with c colors, as an existence statement. -/
def ChiLeSimple {V : Type*} (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∃ Ψ : V → Fin c, ∀ a b : V, G.Adj a b → Ψ a ≠ Ψ b

/-- Colorability of an exponential graph with c colors. -/
def ChiLeExp {V : Type*} (R : V → V → Prop) (c : ℕ) : Prop :=
  ∃ Λ : (V → Fin c) → Fin c, ExpProper R Λ

theorem card_range_le_card {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}
    (φ : V → Fin c) :
    Fintype.card {t : Fin c // t ∈ Set.range φ} ≤ Fintype.card V := by
  classical
  rw [Fintype.card_subtype]
  have hEq : Finset.univ.filter (fun t => t ∈ Set.range φ) = Finset.univ.image φ := by
    ext t
    simp [Set.mem_range]
  rw [hEq]
  exact Finset.card_image_le.trans_eq Finset.card_univ

theorem card_subtype_ne_and_ne {V : Type*} [Fintype V] [DecidableEq V] {u x : V}
    (hux : u ≠ x) :
    Fintype.card {y : V // y ≠ u ∧ y ≠ x} = Fintype.card V - 2 := by
  rw [Fintype.card_subtype]
  have hEq : Finset.univ.filter (fun y : V => y ≠ u ∧ y ≠ x) = Finset.univ \ {u, x} := by
    ext y
    simp [Finset.mem_sdiff]
  rw [hEq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hux]

theorem expAdj_of_avoid {V : Type*} {c : ℕ} (R : V → V → Prop)
    (hsymm : ∀ x y : V, R x y → R y x) (u : V) (b : Fin c) (ψ φ : V → Fin c)
    (hψu : ψ u = b) (havoid : ∀ x : V, x ≠ u → ψ x ∉ Set.range φ)
    (hφ : ∀ w : V, (w = u ∨ R w u) → φ w ≠ b) :
    ExpAdj R ψ φ := by
  refine ⟨?_, ?_⟩
  · intro hEq
    have h1 := congrFun hEq u
    rw [hψu] at h1
    exact hφ u (Or.inl rfl) h1.symm
  · intro x y hR
    by_cases hx : x = u
    · subst hx
      intro hEq
      rw [hψu] at hEq
      exact hφ y (Or.inr (hsymm x y hR)) hEq.symm
    · intro hEq
      exact havoid x hx ⟨y, hEq.symm⟩

theorem card_filter_le_of_forall_avoid {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}
    (u : V) (b : Fin c) (φ : V → Fin c) (S : Finset (V → Fin c))
    (hS : ∀ ψ ∈ S, ψ u = b) (x : V) (hx : x ≠ u)
    (g : (V → Fin c) → V)
    (hg : ∀ ψ ∈ S, g ψ ≠ u ∧ ψ (g ψ) ∈ Set.range φ) :
    (S.filter (fun ψ => g ψ = x)).card ≤ Fintype.card V * c ^ (Fintype.card V - 2) := by
  classical
  have hmem : ∀ ψ : {ψ : V → Fin c // ψ ∈ S.filter (fun ψ => g ψ = x)},
      ψ.1 x ∈ Set.range φ := by
    intro ψ
    have hψ := Finset.mem_filter.mp ψ.2
    have h2 := (hg ψ.1 hψ.1).2
    rwa [hψ.2] at h2
  let enc : {ψ : V → Fin c // ψ ∈ S.filter (fun ψ => g ψ = x)} →
      {t : Fin c // t ∈ Set.range φ} × ({y : V // y ≠ u ∧ y ≠ x} → Fin c) :=
    fun ψ => (⟨ψ.1 x, hmem ψ⟩, fun y => ψ.1 y.1)
  have hinj : Function.Injective enc := by
    intro ψ₁ ψ₂ hEq
    apply Subtype.ext
    funext y
    by_cases hyu : y = u
    · subst hyu
      have h1 := Finset.mem_filter.mp ψ₁.2
      have h2 := Finset.mem_filter.mp ψ₂.2
      rw [hS ψ₁.1 h1.1, hS ψ₂.1 h2.1]
    · by_cases hyx : y = x
      · subst hyx
        have hcomp := congrArg Prod.fst hEq
        exact Subtype.ext_iff.mp hcomp
      · have hcomp := congrArg Prod.snd hEq
        exact congrFun hcomp ⟨y, hyu, hyx⟩
  have hRest : Fintype.card ({y : V // y ≠ u ∧ y ≠ x} → Fin c) =
      c ^ (Fintype.card V - 2) := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      card_subtype_ne_and_ne (Ne.symm hx)]
  calc (S.filter (fun ψ => g ψ = x)).card
      = Fintype.card {ψ : V → Fin c // ψ ∈ S.filter (fun ψ => g ψ = x)} :=
        (Fintype.card_coe _).symm
    _ ≤ Fintype.card ({t : Fin c // t ∈ Set.range φ} ×
          ({y : V // y ≠ u ∧ y ≠ x} → Fin c)) :=
        Fintype.card_le_of_injective enc hinj
    _ = Fintype.card {t : Fin c // t ∈ Set.range φ} *
          Fintype.card ({y : V // y ≠ u ∧ y ≠ x} → Fin c) := Fintype.card_prod _ _
    _ ≤ Fintype.card V * c ^ (Fintype.card V - 2) :=
        Nat.mul_le_mul (card_range_le_card φ) (le_of_eq hRest)

theorem exists_avoid_of_large {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ} (u : V)
    (b : Fin c) (φ : V → Fin c) (S : Finset (V → Fin c))
    (hS : ∀ ψ ∈ S, ψ u = b)
    (hScard : (Fintype.card V) ^ 2 * c ^ (Fintype.card V - 2) < S.card) :
    ∃ ψ ∈ S, ∀ x : V, x ≠ u → ψ x ∉ Set.range φ := by
  classical
  by_contra hcon
  push_neg at hcon
  have hconT : ∀ ψ : {ψ : V → Fin c // ψ ∈ S}, ∃ x : V, x ≠ u ∧ ψ.1 x ∈ Set.range φ :=
    fun ψ => hcon ψ.1 ψ.2
  choose f hfne hfmem using hconT
  let g : (V → Fin c) → V := fun ψ => if h : ψ ∈ S then f ⟨ψ, h⟩ else u
  have hg : ∀ ψ ∈ S, g ψ ≠ u ∧ ψ (g ψ) ∈ Set.range φ := by
    intro ψ hψ
    have h1 : g ψ = f ⟨ψ, hψ⟩ := dif_pos hψ
    rw [h1]
    exact ⟨hfne ⟨ψ, hψ⟩, hfmem ⟨ψ, hψ⟩⟩
  have hsub : S ⊆ Finset.biUnion (Finset.univ.filter (fun x : V => x ≠ u))
      (fun x => S.filter (fun ψ => g ψ = x)) := by
    intro ψ hψ
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨g ψ, (hg ψ hψ).1, hψ, rfl⟩
  have hle1 : S.card ≤ ∑ x ∈ Finset.univ.filter (fun x : V => x ≠ u),
      (S.filter (fun ψ => g ψ = x)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hle2 : (∑ x ∈ Finset.univ.filter (fun x : V => x ≠ u),
        (S.filter (fun ψ => g ψ = x)).card)
      ≤ ∑ _x ∈ Finset.univ.filter (fun x : V => x ≠ u),
        Fintype.card V * c ^ (Fintype.card V - 2) := by
    apply Finset.sum_le_sum
    intro x hx
    have hxne : x ≠ u := (Finset.mem_filter.mp hx).2
    exact card_filter_le_of_forall_avoid u b φ S hS x hxne g hg
  have hsum : (∑ _x ∈ Finset.univ.filter (fun x : V => x ≠ u),
        Fintype.card V * c ^ (Fintype.card V - 2))
      ≤ (Fintype.card V) ^ 2 * c ^ (Fintype.card V - 2) := by
    rw [Finset.sum_const, smul_eq_mul]
    have hcard : (Finset.univ.filter (fun x : V => x ≠ u)).card ≤ Fintype.card V :=
      (Finset.card_filter_le _ _).trans_eq Finset.card_univ
    calc (Finset.univ.filter (fun x : V => x ≠ u)).card *
          (Fintype.card V * c ^ (Fintype.card V - 2))
        ≤ Fintype.card V * (Fintype.card V * c ^ (Fintype.card V - 2)) :=
          Nat.mul_le_mul hcard le_rfl
      _ = (Fintype.card V) ^ 2 * c ^ (Fintype.card V - 2) := by ring
  exact (not_lt.mpr ((hle1.trans hle2).trans hsum)) hScard

theorem robust_of_large {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ} (R : V → V → Prop)
    (hsymm : ∀ x y : V, R x y → R y x) (Ψ : (V → Fin c) → Fin c) (hprop : ExpProper R Ψ)
    (u : V) (b : Fin c)
    (hlarge : (Fintype.card V) ^ 2 * c ^ (Fintype.card V - 2) < (ClassSet Ψ u b).card) :
    Robust R Ψ u b := by
  intro φ hφb
  obtain ⟨ψ, hψmem, hψavoid⟩ := exists_avoid_of_large u b φ (ClassSet Ψ u b)
    (fun ψ hψ => (Finset.mem_filter.mp hψ).2.2) hlarge
  by_contra hcon
  push_neg at hcon
  have hadj : ExpAdj R ψ φ := expAdj_of_avoid R hsymm u b ψ φ
    (Finset.mem_filter.mp hψmem).2.2 hψavoid hcon
  have hne := hprop ψ φ hadj
  exact hne (by rw [(Finset.mem_filter.mp hψmem).2.1, hφb])

/-- Observation 1. -/
def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (R : V → V → Prop) {c : ℕ}
    (Ψ : (V → Fin c) → Fin c), ExpProper R Ψ → Suited Ψ →
    ∀ φ : V → Fin c, Ψ φ ∈ Set.range φ

theorem prove_claim_1 : claim_1 := by
  intro V _ _ _ R c Ψ hprop hsuit φ
  by_contra hmem
  obtain ⟨x0⟩ := (inferInstance : Nonempty V)
  have hne : (fun _ => Ψ φ) ≠ φ := by
    intro hcon
    apply hmem
    refine ⟨x0, ?_⟩
    have h1 := congrFun hcon x0
    exact h1.symm
  have hadj2 : ∀ x y : V, R x y → Ψ φ ≠ φ y := by
    intro x y _ heq
    exact hmem ⟨y, heq.symm⟩
  have hne2 := hprop (fun _ => Ψ φ) φ ⟨hne, hadj2⟩
  exact hne2 (hsuit (Ψ φ))

/-- Claim 2. -/
def claim_2 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (R : V → V → Prop),
    (∀ x y : V, R x y → R y x) → ∀ {c : ℕ} (Ψ : (V → Fin c) → Fin c),
    ExpProper R Ψ → Suited Ψ →
    ∃ v : V, (c : ℝ) - (((Fintype.card V : ℝ) ^ 3 *
      (c : ℝ) ^ (Fintype.card V - 1)) ^ ((Fintype.card V : ℝ)⁻¹)) ≤
      (robustCount R Ψ v : ℝ)

/-- Claim 3. -/
def claim_3 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V),
    (6 : ℕ∞) ≤ G.egirth →
    ∃ q0 : ℕ, ∀ q : ℕ, q0 ≤ q →
      ¬ ∃ Λ : ((V × Fin q) → Fin (cval31 q)) → Fin (cval31 q),
        ExpProper (StrongAdj G q) Λ

/-- Proof step: every proper coloring can be renamed to a suited one. -/
def claim_4 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (R : V → V → Prop) {c : ℕ}
    (Ψ : (V → Fin c) → Fin c), ExpProper R Ψ →
    ∃ Ψ' : (V → Fin c) → Fin c, ExpProper R Ψ' ∧ Suited Ψ'

theorem prove_claim_4 : claim_4 := by
  intro V _ _ _ R c Ψ hprop
  obtain ⟨x0⟩ := (inferInstance : Nonempty V)
  have hinj : Function.Injective (fun i : Fin c => Ψ (fun _ => i)) := by
    intro i j hij
    by_contra hne
    have hfun : (fun _ : V => i) ≠ (fun _ : V => j) :=
      fun hcon => hne (congrFun hcon x0)
    exact hprop _ _ ⟨hfun, fun _ _ _ => hne⟩ hij
  have hbij : Function.Bijective (fun i : Fin c => Ψ (fun _ => i)) :=
    hinj.bijective_of_finite
  let e : Fin c ≃ Fin c := Equiv.ofBijective _ hbij
  refine ⟨fun φ => e.symm (Ψ φ), ?_, ?_⟩
  · intro φ ψ hφψ hEq
    have h1 := congrArg (fun t => e t) hEq
    simp only [Equiv.apply_symm_apply] at h1
    exact hprop φ ψ hφψ h1
  · intro i
    show e.symm (Ψ (fun _ => i)) = i
    rw [show Ψ (fun _ => i) = e i from rfl]
    exact e.symm_apply_apply i

/-- Proof step: a large class is robust. -/
def claim_5 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (R : V → V → Prop),
    (∀ x y : V, R x y → R y x) → ∀ {c : ℕ} (Ψ : (V → Fin c) → Fin c),
    ExpProper R Ψ → ∀ (u : V) (b : Fin c),
    (Fintype.card V) ^ 2 * c ^ (Fintype.card V - 2) < (ClassSet Ψ u b).card →
    Robust R Ψ u b

theorem prove_claim_5 : claim_5 := by
  intro V _ _ R hsymm c Ψ hprop u b hlarge
  exact robust_of_large R hsymm Ψ hprop u b hlarge

/-- Proof step: the cover bound. -/
def claim_6 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ} (Ψ : (V → Fin c) → Fin c) (N : ℕ)
    (S : Finset (V → Fin c)),
    (∀ φ ∈ S, ∃ u : V, φ u = Ψ φ ∧ (ClassSet Ψ u (Ψ φ)).card ≤ N) →
    S.card ≤ Fintype.card V * c * N

theorem prove_claim_6 : claim_6 := by
  intro V _ _ c Ψ N S hS
  have hsub : S ⊆ Finset.biUnion Finset.univ (fun u => Finset.biUnion Finset.univ
      (fun b => if (ClassSet Ψ u b).card ≤ N then ClassSet Ψ u b else ∅)) := by
    intro φ hφ
    obtain ⟨u, hu1, hu2⟩ := hS φ hφ
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨u, Ψ φ, ?_⟩
    rw [if_pos hu2]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ φ, rfl, hu1⟩
  calc S.card ≤ (Finset.biUnion Finset.univ (fun u => Finset.biUnion Finset.univ
          (fun b => if (ClassSet Ψ u b).card ≤ N then ClassSet Ψ u b else ∅))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ Finset.univ, ∑ b ∈ Finset.univ,
          (if (ClassSet Ψ u b).card ≤ N then ClassSet Ψ u b else ∅).card :=
        Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun u _ => Finset.card_biUnion_le)
    _ ≤ ∑ _u ∈ Finset.univ, ∑ _b ∈ Finset.univ, N := by
        apply Finset.sum_le_sum
        intro u _
        apply Finset.sum_le_sum
        intro b _
        by_cases h : (ClassSet Ψ u b).card ≤ N <;> simp [h]
    _ = Fintype.card V * c * N := by
        simp [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]

/-- Proof step: the number of mappings avoiding large colors is a product. -/
def claim_7 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ} (L : V → Finset (Fin c)),
    Fintype.card {φ : V → Fin c // ∀ v : V, φ v ∉ L v} =
      ∏ v : V, (c - (L v).card)

theorem prove_claim_7 : claim_7 := by
  intro V _ _ c L
  classical
  let e : {φ : V → Fin c // ∀ v : V, φ v ∉ L v} ≃ ∀ v, {x : Fin c // x ∉ L v} :=
    { toFun := fun φ v => ⟨φ.1 v, φ.2 v⟩
      invFun := fun g => ⟨fun v => (g v).1, fun v => (g v).2⟩
      left_inv := fun φ => Subtype.ext (funext fun v => rfl)
      right_inv := fun g => funext fun v => Subtype.ext rfl }
  have hfactor : ∀ v : V, Fintype.card {x : Fin c // x ∉ L v} = c - (L v).card := by
    intro v
    rw [Fintype.card_subtype]
    have hEq : Finset.univ.filter (fun x : Fin c => x ∉ L v) = Finset.univ \ L v := by
      ext x
      simp [Finset.mem_sdiff]
    rw [hEq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_congr e, Fintype.card_pi]
  exact Finset.prod_congr rfl fun v _ => hfactor v

/-- Proof step: a product exceeds the bound when every factor does. -/
def claim_8 : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] (m : V → ℕ) (K : ℕ),
    (∀ v : V, K < (m v) ^ (Fintype.card V)) → K < ∏ v : V, m v

theorem prove_claim_8 : claim_8 := by
  intro V _ _ m K hm
  by_contra hcon
  push_neg at hcon
  obtain ⟨v0⟩ := (inferInstance : Nonempty V)
  have hne : (Finset.univ.image m).Nonempty :=
    ⟨m v0, Finset.mem_image.mpr ⟨v0, Finset.mem_univ v0, rfl⟩⟩
  obtain ⟨v1, _, hv1eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  have hmin : ∀ v : V, m v1 ≤ m v := by
    intro v
    rw [hv1eq]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
  have hprod : (m v1) ^ (Fintype.card V) ≤ ∏ v : V, m v := by
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod fun v _ => hmin v
  exact (not_lt.mpr (hprod.trans hcon)) (hm v1)

/-- Proof step: restriction of a coloring of the strong product exponential graph. -/
def claim_9 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (q c : ℕ),
    0 < q →
    ∀ Λ : ((V × Fin q) → Fin c) → Fin c, ExpProper (StrongAdj G q) Λ →
    ExpProper (fun x y : V => G.Adj x y ∨ x = y)
      (fun φ : V → Fin c => Λ (fun p : V × Fin q => φ p.1))

theorem prove_claim_9 : claim_9 := by
  intro V _ _ G q c hq Λ hΛ φ ψ hadj
  have hne : (fun p : V × Fin q => φ p.1) ≠ (fun p : V × Fin q => ψ p.1) := by
    intro hEq
    apply hadj.1
    funext g
    exact congrFun hEq ⟨g, ⟨0, hq⟩⟩
  have hadj' : ExpAdj (StrongAdj G q) (fun p : V × Fin q => φ p.1)
      (fun p : V × Fin q => ψ p.1) := by
    refine ⟨hne, ?_⟩
    intro p r hpr
    rcases hpr with h | ⟨h1, h2⟩
    · exact hadj.2 p.1 r.1 (Or.inl h)
    · exact hadj.2 p.1 r.1 (Or.inr h1)
  exact hΛ _ _ hadj'

/-- Proof step: the evaluation coloring of a tensor product. -/
def claim_10 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (R : V → V → Prop) (c : ℕ),
    ∃ Ψ : (V × (V → Fin c)) → Fin c,
      ∀ (p r : V × (V → Fin c)), R p.1 r.1 → ExpAdj R p.2 r.2 → Ψ p ≠ Ψ r

theorem prove_claim_10 : claim_10 := by
  intro V _ _ R c
  exact ⟨fun p => p.2 p.1, fun p r hR hExp => hExp.2 p.1 r.1 hR⟩

/-- Proof step: the inequality direction of (H) by lifting a coloring. -/
def claim_11 : Prop :=
  ∀ {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    {c : ℕ} (Ψ : V → Fin c), (∀ a b : V, G.Adj a b → Ψ a ≠ Ψ b) →
    ∃ Ψ' : V × W → Fin c, ∀ p r : V × W, G.Adj p.1 r.1 → H.Adj p.2 r.2 →
      Ψ' p ≠ Ψ' r

theorem prove_claim_11 : claim_11 := by
  intro V W _ _ G H c Ψ hΨ
  exact ⟨fun p => Ψ p.1, fun p r h1 _ => hΨ p.1 r.1 h1⟩

/-- Main result: some tensor product has strictly smaller chromatic number
than both factors require. -/
def claim_12 : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
    (G : SimpleGraph V) (q c : ℕ), 0 < q ∧ c = cval31 q ∧
    ¬ ChiLeSimple (strongGraph G q) c ∧
    ¬ ChiLeExp (strongGraph G q).Adj c ∧
    ∃ Ψ : ((V × Fin q) × ((V × Fin q) → Fin c)) → Fin c,
      ∀ (p r : (V × Fin q) × ((V × Fin q) → Fin c)),
        (strongGraph G q).Adj p.1 r.1 →
        ExpAdj (strongGraph G q).Adj p.2 r.2 → Ψ p ≠ Ψ r

end Audit.A2736
