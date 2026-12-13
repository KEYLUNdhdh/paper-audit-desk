import Mathlib

set_option autoImplicit false

namespace Audit.A2895

open scoped BigOperators

/-- Pontryagin dual of a finite abelian group, written additively as in Section 2. -/
abbrev DualGroup (G : Type*) [AddCommGroup G] := Additive (AddChar G Circle)

/-- Evaluation of a dual character γ ∈ Ĝ at x ∈ G as a complex number on the unit circle. -/
def evalChar {G : Type*} [AddCommGroup G] (γ : DualGroup G) (x : G) : ℂ :=
  ((Additive.toMul γ x : Circle) : ℂ)

private lemma dual_finite (G : Type*) [AddCommGroup G] [Fintype G] :
    Finite (DualGroup G) := by
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
  let R := { z : ℂ // z ^ Fintype.card G = 1 }
  have hR_fin : Finite R := by
    have hpoly_ne : (Polynomial.X ^ Fintype.card G - Polynomial.C 1 : Polynomial ℂ) ≠ 0 := by
      intro h
      have hdeg := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
      omega
    have hsub : { z : ℂ | z ^ Fintype.card G = 1 } ⊆
        ((Polynomial.X ^ Fintype.card G - Polynomial.C 1 : Polynomial ℂ).roots.toFinset : Set ℂ) := by
      intro z hz
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne,
        Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      exact sub_eq_zero.mpr hz
    exact Set.Finite.to_subtype (Set.Finite.subset (Finset.finite_toSet _) hsub)
  let Φ : DualGroup G → (G → R) := fun γ x =>
    ⟨evalChar γ x, by
      simp only [evalChar]
      have hpow : ∀ (z : Circle) (k : ℕ), ((z : ℂ) ^ k) = ((z ^ k : Circle) : ℂ) := by
        intro z k
        induction k with
        | zero => rfl
        | succ m ih => rw [pow_succ, pow_succ, ih]; rfl
      rw [hpow, ← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
      rfl⟩
  have hΦ_inj : Function.Injective Φ := by
    intro γ₁ γ₂ h
    apply Additive.toMul.injective
    ext x
    have hx := congrArg (fun f => (f x).val) h
    exact hx
  exact Finite.of_injective Φ hΦ_inj

/-- Noncomputable Fintype instance on DualGroup G for finite abelian groups G. -/
noncomputable def dualFintype (G : Type*) [AddCommGroup G] [Fintype G] :
    Fintype (DualGroup G) :=
  @Fintype.ofFinite _ (dual_finite G)

open Classical in
noncomputable def ESharp (G : Type*) [AddCommGroup G] [Fintype G] (t₁ t₂ : ℕ)
    (ω : DualGroup G → ℝ) (Γ : Finset (DualGroup G)) : ℝ :=
  letI : Fintype (DualGroup G) := dualFintype G
  if t₁ = 0 ∧ t₂ = 0 then 1
  else
    ∑ Δ₁ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard t₁,
      ∑ Δ₂ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard t₂,
        if Disjoint Δ₁ Δ₂ ∧ (∑ γ ∈ Δ₁, γ) - (∑ γ ∈ Δ₂, γ) ∈ Γ then
          ∏ γ ∈ Δ₁ ∪ Δ₂, ω γ
        else 0

open Classical in
def IsGammaDissociated {G : Type*} [AddCommGroup G]
    (Γ Δ : Finset (DualGroup G)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ lam : DualGroup G,
    ((Δ.powerset ×ˢ Δ.powerset).filter (fun p =>
      Disjoint p.1 p.2 ∧ (p.1 ∪ p.2).card = k ∧
      (∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) ∈ Γ.image (· + lam))).card ≤ 2 ^ k

/-- S has Γ-dimension d (Section 2). -/
def HasGammaDim {G : Type*} [AddCommGroup G]
    (Γ S : Finset (DualGroup G)) (d : ℕ) : Prop :=
  (∃ S₀ ⊆ S, IsGammaDissociated Γ S₀ ∧ S₀.card = d) ∧
  (∀ T ⊆ S, IsGammaDissociated Γ T → T.card ≤ d)

/-- L^1 norm on G with respect to counting measure (Section 2). -/
noncomputable def l1Norm (G : Type*) [Fintype G] (f : G → ℂ) : ℝ :=
  ∑ x : G, ‖f x‖

/-- L^p norm on G with respect to counting measure (Section 2). -/
noncomputable def lpNorm (G : Type*) [Fintype G] (p : ℝ) (f : G → ℂ) : ℝ :=
  (∑ x : G, ‖f x‖ ^ p) ^ (1 / p)

/-- L^1 norm on Ĝ with respect to counting measure (Section 2). -/
noncomputable def l1NormDual (G : Type*) [AddCommGroup G] [Fintype G]
    (ω : DualGroup G → ℝ) : ℝ :=
  letI : Fintype (DualGroup G) := dualFintype G
  ∑ γ : DualGroup G, |ω γ|

/-- Fourier transform f̂(γ) = ∑_x f(x) γ(x) (Section 2). -/
noncomputable def fourierTransform (G : Type*) [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (γ : DualGroup G) : ℂ :=
  ∑ x : G, f x * evalChar γ x

open Classical in
noncomputable def DeltaEtaSet (G : Type*) [AddCommGroup G] [Fintype G]
    (ε : ℝ) (B : Finset G) : Finset (DualGroup G) :=
  letI : Fintype (DualGroup G) := dualFintype G
  let fB : G → ℂ := fun x => if x ∈ B then 1 else 0
  Finset.univ.filter (fun γ : DualGroup G => ε * l1Norm G fB ≤ ‖fourierTransform G fB γ‖)

open Classical in
noncomputable def E2m (G : Type*) [AddCommGroup G] [Fintype G]
    (m : ℕ) (ω : DualGroup G → ℝ) (Γ : Finset (DualGroup G)) : ℝ :=
  letI : Fintype (DualGroup G) := dualFintype G
  ∑ γ : Fin m → DualGroup G, ∑ γ' : Fin m → DualGroup G,
    if (∑ i : Fin m, γ i) - (∑ j : Fin m, γ' j) ∈ Γ then
      (∏ i : Fin m, ω (γ i)) * (∏ j : Fin m, ω (γ' j))
    else 0

/-- Scalar action of F on DualGroup A via (a • γ)(x) = γ(a • x) (Section 6). -/
noncomputable def dualSMul (F A : Type*) [Field F] [AddCommGroup A] [Module F A]
    (a : F) (γ : DualGroup A) : DualGroup A :=
  Additive.ofMul
    { toFun := fun x => Additive.toMul γ (a • x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by rw [smul_add, AddChar.map_add_eq_mul] }

/-- F-module structure on DualGroup A (Section 6). -/
noncomputable def dualModule (F A : Type*) [Field F] [AddCommGroup A] [Module F A] :
    Module F (DualGroup A) where
  smul := dualSMul F A
  one_smul := fun γ => by
    apply Additive.toMul.injective
    ext x
    change ((Additive.toMul γ ((1 : F) • x) : Circle) : ℂ) = ((Additive.toMul γ x : Circle) : ℂ)
    rw [one_smul]
  mul_smul := fun a b γ => by
    apply Additive.toMul.injective
    ext x
    change ((Additive.toMul γ ((a * b) • x) : Circle) : ℂ) =
      ((Additive.toMul γ (b • (a • x)) : Circle) : ℂ)
    rw [mul_comm a b, mul_smul]
  smul_zero := fun a => by
    apply Additive.toMul.injective
    ext x
    change ((Additive.toMul (0 : DualGroup A) (a • x) : Circle) : ℂ) =
      ((Additive.toMul (0 : DualGroup A) x : Circle) : ℂ)
    simp
  smul_add := fun a γ₁ γ₂ => by
    apply Additive.toMul.injective
    ext x
    rfl
  add_smul := fun a b γ => by
    apply Additive.toMul.injective
    ext x
    change ((Additive.toMul γ ((a + b) • x) : Circle) : ℂ) =
      ((Additive.toMul γ (a • x) * Additive.toMul γ (b • x) : Circle) : ℂ)
    rw [add_smul, AddChar.map_add_eq_mul]
  zero_smul := fun γ => by
    apply Additive.toMul.injective
    ext x
    change ((Additive.toMul γ ((0 : F) • x) : Circle) : ℂ) =
      ((Additive.toMul (0 : DualGroup A) x : Circle) : ℂ)
    simp

/-- Bohr space B(Γ) = {x ∈ A | ∀ γ ∈ Γ, γ(x) = 1} (Section 6). -/
def bohrSpace {A : Type*} [AddCommGroup A] (Γ : Set (DualGroup A)) : Set A :=
  { x : A | ∀ γ ∈ Γ, evalChar γ x = 1 }

/-- Frequency set [B] = {γ ∈ Ĝ | ∀ x ∈ B, γ(x) = 1} (Section 6). -/
def freqSet {A : Type*} [AddCommGroup A] (B : Set A) : Set (DualGroup A) :=
  { γ : DualGroup A | ∀ x ∈ B, evalChar γ x = 1 }

/-- Bohr set B_ρ(Γ) in ZMod N (Section 7). -/
def bohrSetZMod {N : ℕ} (Γ : Finset (DualGroup (ZMod N)))
    (ρ : DualGroup (ZMod N) → ℝ) : Set (ZMod N) :=
  { n : ZMod N | ∀ γ ∈ Γ, ‖evalChar γ n - 1‖ < ρ γ }

/-- Lemma 3.1. -/
def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
  ∀ (Γ S : Finset (DualGroup G)) (d k m t₁ t₂ : ℕ),
    HasGammaDim Γ S d →
    d + k = S.card →
    t₁ ≤ m → t₂ ≤ m →
      ESharp G t₁ t₂ (fun γ => if γ ∈ S then (1 : ℝ) else 0) Γ ≤ (4 : ℝ) ^ (k + m)

/-- Lemma 4.1 (as printed, with f : B → ℂ and ω supported on Ĝ instead of Δ_η(f)). -/
def claim_2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
  ∀ (ε η : ℝ), 0 ≤ ε → ε ≤ 1 → 0 ≤ η → η ≤ 1 →
  ∀ (B : Finset G) (f : B → ℂ),
  ∀ (ω : DualGroup G → ℝ), (∀ γ, 0 ≤ ω γ) →
  ∀ (m : ℕ), 1 ≤ m →
    E2m G m ω (DeltaEtaSet G ε B) ≥
      (l1NormDual G ω) ^ (2 * m) *
        ((η * (l1Norm B f / (lpNorm B ((2 * (m : ℝ)) / (2 * (m : ℝ) - 1)) f *
          ((B.card : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ))))))) ^ (2 * m) - ε)

/-- Lemma 6.1 (as printed, claiming every Bohr space over F_q is an F_q-subspace). -/
def claim_3 : Prop :=
  ∀ (q n : ℕ), Odd q → IsPrimePow q → 1 ≤ n →
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q →
  ∀ (p : Polynomial F), Irreducible p → p.natDegree = n →
    let A := Polynomial F ⧸ Ideal.span {p}
    letI : Module F (DualGroup A) := dualModule F A
    (∀ Γ : Set (DualGroup A), ∃ V : Submodule F A, (V : Set A) = bohrSpace Γ) ∧
    (∀ V : Submodule F A, ∃ Γ : Set (DualGroup A), (V : Set A) = bohrSpace Γ) ∧
    (∀ Γ : Set (DualGroup A),
      ∃ W : Submodule F (DualGroup A),
        (W : Set (DualGroup A)) = freqSet (bohrSpace Γ) ∧
        (Nat.card (bohrSpace Γ) : ℝ) = (q : ℝ) ^ (-(Module.finrank F W : ℤ)) * ((q : ℝ) ^ n))

/-- Lemma 7.3. -/
def claim_4 : Prop :=
  ∀ (N : ℕ), Nat.Prime N →
  ∀ (Γ : Finset (DualGroup (ZMod N))) (ρ : DualGroup (ZMod N) → ℝ),
    (∀ γ ∈ Γ, 0 ≤ ρ γ ∧ ρ γ ≤ 2) →
  ∀ (c : (ZMod N)ˣ),
    ∃ (Γ' : Finset (DualGroup (ZMod N))) (ρ' : DualGroup (ZMod N) → ℝ),
      (∀ γ ∈ Γ', 0 ≤ ρ' γ ∧ ρ' γ ≤ 2) ∧
      Γ'.card = Γ.card ∧
      bohrSetZMod Γ' ρ' = ((c : ZMod N) * ·) '' bohrSetZMod Γ ρ ∧
      ∀ (lam : ℝ), 0 < lam →
        ((c : ZMod N) * ·) '' bohrSetZMod Γ (fun γ => lam * ρ γ) =
        bohrSetZMod Γ' (fun γ => lam * ρ' γ)

-- ============================================================
-- Proof of claim_1 (Lemma 3.1)
-- ============================================================

theorem prove_claim_1 : claim_1 := by
  classical
  intro G _ _ Γ S d k m t₁ t₂ hdim hdk ht₁ ht₂
  unfold ESharp
  split_ifs with h00
  · exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
  · obtain ⟨S₀, hS₀sub, hS₀diss, hS₀card⟩ := hdim.1
    let S₁ : Finset (DualGroup G) := S \ S₀
    have hS₁card : S₁.card = k := by
      show (S \ S₀).card = k
      rw [Finset.card_sdiff_of_subset hS₀sub]
      omega
    letI : Fintype (DualGroup G) := dualFintype G
    let Good : Finset (Finset (DualGroup G) × Finset (DualGroup G)) :=
      ((S.powersetCard t₁) ×ˢ (S.powersetCard t₂)).filter (fun p =>
        Disjoint p.1 p.2 ∧ (∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) ∈ Γ)
    have hsum_eq :
        (∑ Δ₁ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard t₁,
          ∑ Δ₂ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard t₂,
            if Disjoint Δ₁ Δ₂ ∧ (∑ γ ∈ Δ₁, γ) - (∑ γ ∈ Δ₂, γ) ∈ Γ then
              ∏ γ ∈ Δ₁ ∪ Δ₂, (if γ ∈ S then (1 : ℝ) else 0)
            else 0)
        = (Good.card : ℝ) := by
      rw [← Finset.sum_product']
      have hterm : ∀ p : Finset (DualGroup G) × Finset (DualGroup G),
          p ∈ (Finset.univ : Finset (DualGroup G)).powersetCard t₁ ×ˢ
              (Finset.univ : Finset (DualGroup G)).powersetCard t₂ →
          (if Disjoint p.1 p.2 ∧ (∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) ∈ Γ then
            ∏ γ ∈ p.1 ∪ p.2, (if γ ∈ S then (1 : ℝ) else 0)
          else 0) = if p ∈ Good then (1 : ℝ) else 0 := by
        intro p hp
        simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
        by_cases hsub : p.1 ⊆ S ∧ p.2 ⊆ S
        · have hprod : (∏ γ ∈ p.1 ∪ p.2, (if γ ∈ S then (1 : ℝ) else 0)) = 1 := by
            apply Finset.prod_eq_one
            intro γ hγ
            rcases Finset.mem_union.mp hγ with h1 | h2
            · exact if_pos (hsub.1 h1)
            · exact if_pos (hsub.2 h2)
          rw [hprod]
          by_cases hc : Disjoint p.1 p.2 ∧ (∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) ∈ Γ
          · have hmem : p ∈ Good := by
              simp only [Good, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
              exact ⟨⟨⟨hsub.1, hp.1⟩, ⟨hsub.2, hp.2⟩⟩, hc⟩
            rw [if_pos hc, if_pos hmem]
          · have hnot : p ∉ Good := by
              simp only [Good, Finset.mem_filter]
              exact fun h => hc h.2
            rw [if_neg hc, if_neg hnot]
        · have hnot : p ∉ Good := by
            simp only [Good, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
            intro h
            exact hsub ⟨h.1.1.1, h.1.2.1⟩
          rw [if_neg hnot]
          have hprod0 : (∏ γ ∈ p.1 ∪ p.2, (if γ ∈ S then (1 : ℝ) else 0)) = 0 := by
            apply Finset.prod_eq_zero_iff.mpr
            by_contra hall
            push Not at hall
            apply hsub
            constructor
            · intro γ hγ
              have := hall γ (Finset.mem_union_left _ hγ)
              by_contra hγS
              exact this (if_neg hγS)
            · intro γ hγ
              have := hall γ (Finset.mem_union_right _ hγ)
              by_contra hγS
              exact this (if_neg hγS)
          rw [hprod0, ite_self]
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
      congr 1
      apply Finset.card_bij (fun p _ => p)
      · intro p hp
        exact (Finset.mem_filter.mp hp).2
      · intro _ _ _ _ h; exact h
      · intro p hp
        refine ⟨p, Finset.mem_filter.mpr ⟨?_, hp⟩, rfl⟩
        simp only [Good, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hp
        simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨hp.1.1.2, hp.1.2.2⟩
    rw [hsum_eq]
    have hcard_bound : Good.card ≤ 4 ^ (k + m) := by
      let proj : Finset (DualGroup G) × Finset (DualGroup G) →
          Finset (DualGroup G) × Finset (DualGroup G) :=
        fun p => (p.1 ∩ S₁, p.2 ∩ S₁)
      have hmaps : ∀ p ∈ Good, proj p ∈ S₁.powerset ×ˢ S₁.powerset := by
        intro p _
        simp only [proj, Finset.mem_product, Finset.mem_powerset]
        exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
      have hfiber : ∀ r ∈ S₁.powerset ×ˢ S₁.powerset,
          (Good.filter (fun p => proj p = r)).card ≤ 4 ^ m := by
        intro r hr
        let lam : DualGroup G := -((∑ γ ∈ r.1, γ) - (∑ γ ∈ r.2, γ))
        let map0 : Finset (DualGroup G) × Finset (DualGroup G) →
            Finset (DualGroup G) × Finset (DualGroup G) :=
          fun p => (p.1 ∩ S₀, p.2 ∩ S₀)
        let fiber := Good.filter (fun p => proj p = r)
        have hinj : Set.InjOn map0 (fiber : Set _) := by
          intro p hp q hq heq
          simp only [Finset.mem_coe, fiber, Finset.mem_filter, Good, Finset.mem_product,
            Finset.mem_powersetCard] at hp hq
          have hp1 : p.1 = (p.1 ∩ S₀) ∪ (p.1 ∩ S₁) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter, S₁, Finset.mem_sdiff]
            constructor
            · intro hx
              by_cases hx0 : x ∈ S₀
              · exact Or.inl ⟨hx, hx0⟩
              · exact Or.inr ⟨hx, hp.1.1.1.1 hx, hx0⟩
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          have hp2 : p.2 = (p.2 ∩ S₀) ∪ (p.2 ∩ S₁) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter, S₁, Finset.mem_sdiff]
            constructor
            · intro hx
              by_cases hx0 : x ∈ S₀
              · exact Or.inl ⟨hx, hx0⟩
              · exact Or.inr ⟨hx, hp.1.1.2.1 hx, hx0⟩
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          have hq1 : q.1 = (q.1 ∩ S₀) ∪ (q.1 ∩ S₁) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter, S₁, Finset.mem_sdiff]
            constructor
            · intro hx
              by_cases hx0 : x ∈ S₀
              · exact Or.inl ⟨hx, hx0⟩
              · exact Or.inr ⟨hx, hq.1.1.1.1 hx, hx0⟩
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          have hq2 : q.2 = (q.2 ∩ S₀) ∪ (q.2 ∩ S₁) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter, S₁, Finset.mem_sdiff]
            constructor
            · intro hx
              by_cases hx0 : x ∈ S₀
              · exact Or.inl ⟨hx, hx0⟩
              · exact Or.inr ⟨hx, hq.1.1.2.1 hx, hx0⟩
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          have h0_1 : p.1 ∩ S₀ = q.1 ∩ S₀ := congrArg Prod.fst heq
          have h0_2 : p.2 ∩ S₀ = q.2 ∩ S₀ := congrArg Prod.snd heq
          have h1_eq : proj p = proj q := hp.2.trans hq.2.symm
          have h1_1 : p.1 ∩ S₁ = q.1 ∩ S₁ := congrArg Prod.fst h1_eq
          have h1_2 : p.2 ∩ S₁ = q.2 ∩ S₁ := congrArg Prod.snd h1_eq
          exact Prod.ext (by rw [hp1, hq1, h0_1, h1_1]) (by rw [hp2, hq2, h0_2, h1_2])
        by_cases hfib_empty : fiber = ∅
        · change fiber.card ≤ 4 ^ m
          rw [hfib_empty, Finset.card_empty]
          exact Nat.zero_le _
        · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hfib_empty
          let j : ℕ := (p₀.1 ∩ S₀).card + (p₀.2 ∩ S₀).card
          have hcard_const : ∀ p ∈ fiber,
              (p.1 ∩ S₀).card + (p.2 ∩ S₀).card = j ∧
              (p.1 ∩ S₀ ∪ p.2 ∩ S₀).card = j ∧
              j ≤ 2 * m := by
            intro p hp
            have hcard_p : ∀ q ∈ fiber, (q.1 ∩ S₀).card + r.1.card = t₁ ∧
                (q.2 ∩ S₀).card + r.2.card = t₂ := by
              intro q hq
              simp only [fiber, Finset.mem_filter, Good, Finset.mem_product,
                Finset.mem_powersetCard] at hq
              have hq1_eq : q.1 = (q.1 ∩ S₀) ∪ (q.1 ∩ S₁) := by
                ext x
                simp only [Finset.mem_union, Finset.mem_inter, S₁, Finset.mem_sdiff]
                constructor
                · intro hx
                  by_cases hx0 : x ∈ S₀
                  · exact Or.inl ⟨hx, hx0⟩
                  · exact Or.inr ⟨hx, hq.1.1.1.1 hx, hx0⟩
                · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
              have hq2_eq : q.2 = (q.2 ∩ S₀) ∪ (q.2 ∩ S₁) := by
                ext x
                simp only [Finset.mem_union, Finset.mem_inter, S₁, Finset.mem_sdiff]
                constructor
                · intro hx
                  by_cases hx0 : x ∈ S₀
                  · exact Or.inl ⟨hx, hx0⟩
                  · exact Or.inr ⟨hx, hq.1.1.2.1 hx, hx0⟩
                · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
              have hd1 : Disjoint (q.1 ∩ S₀) (q.1 ∩ S₁) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
              have hd2 : Disjoint (q.2 ∩ S₀) (q.2 ∩ S₁) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
              have hr1 : q.1 ∩ S₁ = r.1 := congrArg Prod.fst hq.2
              have hr2 : q.2 ∩ S₁ = r.2 := congrArg Prod.snd hq.2
              constructor
              · rw [← hr1, ← Finset.card_union_of_disjoint hd1, ← hq1_eq, hq.1.1.1.2]
              · rw [← hr2, ← Finset.card_union_of_disjoint hd2, ← hq2_eq, hq.1.1.2.2]
            have hcp := hcard_p p hp
            have hcp₀ := hcard_p p₀ hp₀
            have hsum_j : (p.1 ∩ S₀).card + (p.2 ∩ S₀).card = j := by omega
            have hdisj_p : Disjoint (p.1 ∩ S₀) (p.2 ∩ S₀) := by
              simp only [fiber, Finset.mem_filter, Good] at hp
              exact hp.1.2.1.mono Finset.inter_subset_left Finset.inter_subset_left
            refine ⟨hsum_j, ?_, by omega⟩
            rw [Finset.card_union_of_disjoint hdisj_p, hsum_j]
          by_cases hj0 : j = 0
          · have hsub1 : (fiber.image map0) ⊆ {(∅, ∅)} := by
              intro y hy
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
              have hc := (hcard_const p hp).1
              rw [hj0] at hc
              have h1 : p.1 ∩ S₀ = ∅ := Finset.card_eq_zero.mp (by omega)
              have h2 : p.2 ∩ S₀ = ∅ := Finset.card_eq_zero.mp (by omega)
              simp [map0, h1, h2]
            calc fiber.card = (fiber.image map0).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ ({(∅, ∅)} : Finset _).card := Finset.card_le_card hsub1
              _ = 1 := Finset.card_singleton _
              _ ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
          · have hj1 : 1 ≤ j := by omega
            let target := (S₀.powerset ×ˢ S₀.powerset).filter (fun q =>
              Disjoint q.1 q.2 ∧ (q.1 ∪ q.2).card = j ∧
              (∑ γ ∈ q.1, γ) - (∑ γ ∈ q.2, γ) ∈ Γ.image (· + lam))
            have hsub_t : fiber.image map0 ⊆ target := by
              intro y hy
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
              have hc := hcard_const p hp
              simp only [fiber, Finset.mem_filter, Good, Finset.mem_product,
                Finset.mem_powersetCard] at hp
              simp only [target, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, map0]
              refine ⟨⟨Finset.inter_subset_right, Finset.inter_subset_right⟩,
                hp.1.2.1.mono Finset.inter_subset_left Finset.inter_subset_left, hc.2.1, ?_⟩
              have hp1_eq : p.1 = (p.1 ∩ S₀) ∪ (p.1 ∩ S₁) := by
                ext x
                simp only [Finset.mem_union, Finset.mem_inter, S₁, Finset.mem_sdiff]
                constructor
                · intro hx
                  by_cases hx0 : x ∈ S₀
                  · exact Or.inl ⟨hx, hx0⟩
                  · exact Or.inr ⟨hx, hp.1.1.1.1 hx, hx0⟩
                · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
              have hp2_eq : p.2 = (p.2 ∩ S₀) ∪ (p.2 ∩ S₁) := by
                ext x
                simp only [Finset.mem_union, Finset.mem_inter, S₁, Finset.mem_sdiff]
                constructor
                · intro hx
                  by_cases hx0 : x ∈ S₀
                  · exact Or.inl ⟨hx, hx0⟩
                  · exact Or.inr ⟨hx, hp.1.1.2.1 hx, hx0⟩
                · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
              have hd1 : Disjoint (p.1 ∩ S₀) (p.1 ∩ S₁) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
              have hd2 : Disjoint (p.2 ∩ S₀) (p.2 ∩ S₁) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
              have hr1 : p.1 ∩ S₁ = r.1 := congrArg Prod.fst hp.2
              have hr2 : p.2 ∩ S₁ = r.2 := congrArg Prod.snd hp.2
              have hs1 : ∑ γ ∈ p.1, γ = (∑ γ ∈ p.1 ∩ S₀, γ) + (∑ γ ∈ r.1, γ) := by
                conv_lhs => rw [hp1_eq]
                rw [Finset.sum_union hd1, hr1]
              have hs2 : ∑ γ ∈ p.2, γ = (∑ γ ∈ p.2 ∩ S₀, γ) + (∑ γ ∈ r.2, γ) := by
                conv_lhs => rw [hp2_eq]
                rw [Finset.sum_union hd2, hr2]
              refine Finset.mem_image.mpr ⟨(∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ), hp.1.2.2, ?_⟩
              rw [hs1, hs2]
              simp only [lam]
              abel
            have hj_le : j ≤ 2 * m := (hcard_const p₀ hp₀).2.2
            calc fiber.card = (fiber.image map0).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ target.card := Finset.card_le_card hsub_t
              _ ≤ 2 ^ j := hS₀diss j hj1 lam
              _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) hj_le
              _ = 4 ^ m := by rw [pow_mul]; norm_num
      have hcard_le : Good.card ≤ (S₁.powerset ×ˢ S₁.powerset).card * 4 ^ m := by
        calc Good.card
            = ∑ r ∈ S₁.powerset ×ˢ S₁.powerset, (Good.filter (fun p => proj p = r)).card :=
              Finset.card_eq_sum_card_fiberwise hmaps
          _ ≤ ∑ _r ∈ S₁.powerset ×ˢ S₁.powerset, 4 ^ m := Finset.sum_le_sum hfiber
          _ = (S₁.powerset ×ˢ S₁.powerset).card * 4 ^ m := by simp
      have hpow_card : (S₁.powerset ×ˢ S₁.powerset).card = 4 ^ k := by
        rw [Finset.card_product, Finset.card_powerset, hS₁card]
        calc 2 ^ k * 2 ^ k = (2 * 2) ^ k := (Nat.mul_pow 2 2 k).symm
          _ = 4 ^ k := by norm_num
      rw [hpow_card, ← pow_add] at hcard_le
      exact hcard_le
    exact_mod_cast hcard_bound

-- ============================================================
-- Refutation of claim_2 (Lemma 4.1)
-- ============================================================

private lemma evalChar_zmod2_cases (γ : DualGroup (ZMod 2)) :
    evalChar γ 1 = 1 ∨ evalChar γ 1 = -1 := by
  have hsq : evalChar γ 1 ^ 2 = 1 := by
    simp only [evalChar]
    have h1 : ((Additive.toMul γ (1 : ZMod 2) : Circle) : ℂ) ^ 2 =
        (((Additive.toMul γ (1 : ZMod 2) ^ 2 : Circle) : ℂ)) := by
      rw [sq, sq]; rfl
    rw [h1, ← AddChar.map_nsmul_eq_pow]
    have h20 : (2 : ℕ) • (1 : ZMod 2) = 0 := by decide
    rw [h20, AddChar.map_zero_eq_one]
    rfl
  exact sq_eq_one_iff.mp hsq

private noncomputable def chi1ZMod2 : DualGroup (ZMod 2) :=
  Additive.ofMul
    { toFun := fun x => if x = 0 then 1 else Circle.exp Real.pi
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by
        have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
          intro z; fin_cases z <;> [left; right] <;> rfl
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl
        · simp
        · simp [h10]
        · simp [h10]
        · rw [show (1 : ZMod 2) + 1 = 0 by decide, if_pos rfl, if_neg h10,
              ← Circle.exp_add, show Real.pi + Real.pi = 2 * Real.pi by ring, Circle.exp_two_pi] }

private lemma evalChar_chi1ZMod2_one : evalChar chi1ZMod2 1 = -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  change (((if (1 : ZMod 2) = 0 then (1 : Circle) else Circle.exp Real.pi) : Circle) : ℂ) = -1
  rw [if_neg h10, Circle.coe_exp, Complex.exp_pi_mul_I]

private lemma dual_zmod2_univ :
    letI : Fintype (DualGroup (ZMod 2)) := dualFintype (ZMod 2)
    (Finset.univ : Finset (DualGroup (ZMod 2))) = {0, chi1ZMod2} := by
  letI : Fintype (DualGroup (ZMod 2)) := dualFintype (ZMod 2)
  ext γ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases evalChar_zmod2_cases γ with h1 | hneg1
  · left
    apply Additive.toMul.injective
    ext x
    fin_cases x
    · change evalChar γ 0 = 1
      simp [evalChar]
    · exact h1
  · right
    apply Additive.toMul.injective
    ext x
    fin_cases x
    · change evalChar γ 0 = 1
      simp [evalChar]
    · change evalChar γ 1 = evalChar chi1ZMod2 1
      rw [evalChar_chi1ZMod2_one]
      exact hneg1

private lemma chi1ZMod2_ne_zero : chi1ZMod2 ≠ (0 : DualGroup (ZMod 2)) := by
  intro h
  have h1 := congrArg (fun γ => evalChar γ 1) h
  have hL : evalChar chi1ZMod2 1 = -1 := evalChar_chi1ZMod2_one
  have hR : evalChar (0 : DualGroup (ZMod 2)) 1 = 1 := by
    simp [evalChar]
  rw [hL, hR] at h1
  norm_num at h1

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  letI : Fintype (DualGroup (ZMod 2)) := dualFintype (ZMod 2)
  let B0 : Finset (ZMod 2) := Finset.univ
  have hspec := h (ZMod 2) (1 / 16) (7 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    B0 (fun _ => 1)
    (fun _ => 1) (fun _ => zero_le_one) 1 le_rfl
  have hl1f_B : l1Norm B0 (fun _ => 1) = 2 := by
    simp [l1Norm, B0]
  have hl2f_B : lpNorm B0 ((2 * (1 : ℝ)) / (2 * (1 : ℝ) - 1)) (fun _ => 1) = Real.sqrt 2 := by
    simp only [lpNorm, norm_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      B0, ZMod.card, nsmul_eq_mul, mul_one]
    norm_num
    rw [← Real.sqrt_eq_rpow]
  have hl1f : l1Norm (ZMod 2) (fun _ => 1) = 2 := by
    simp [l1Norm]
  have hBcard : ((Finset.univ : Finset (ZMod 2)).card : ℝ) ^ ((1 : ℝ) / (2 * (1 : ℝ))) = Real.sqrt 2 := by
    norm_num
    rw [← Real.sqrt_eq_rpow]
  have hdual_card : (Finset.univ : Finset (DualGroup (ZMod 2))).card = 2 := by
    rw [dual_zmod2_univ, Finset.card_pair chi1ZMod2_ne_zero.symm]
  have hl1ω : l1NormDual (ZMod 2) (fun _ => 1) = 2 := by
    simp only [l1NormDual, abs_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hdual_card
  have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hft0 : fourierTransform (ZMod 2) (fun _ => 1) 0 = 2 := by
    simp only [fourierTransform, one_mul]
    rw [huniv2, Finset.sum_pair (by decide)]
    have h0 : evalChar (0 : DualGroup (ZMod 2)) 0 = 1 := by simp [evalChar]
    have h1 : evalChar (0 : DualGroup (ZMod 2)) 1 = 1 := by simp [evalChar]
    rw [h0, h1]; norm_num
  have hft1 : fourierTransform (ZMod 2) (fun _ => 1) chi1ZMod2 = 0 := by
    simp only [fourierTransform, one_mul]
    rw [huniv2, Finset.sum_pair (by decide)]
    have h0 : evalChar chi1ZMod2 0 = 1 := by simp [evalChar, chi1ZMod2]
    rw [h0, evalChar_chi1ZMod2_one]; norm_num
  have hDelta : DeltaEtaSet (ZMod 2) (1 / 16) (Finset.univ : Finset (ZMod 2)) = {0} := by
    ext γ
    simp only [DeltaEtaSet, Finset.mem_filter, Finset.mem_univ, ↓reduceIte, true_and, Finset.mem_singleton]
    rw [hl1f]
    have hmem : γ ∈ ({0, chi1ZMod2} : Finset (DualGroup (ZMod 2))) := by
      rw [← dual_zmod2_univ]
      exact Finset.mem_univ γ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · rw [hft0]
      simp only [iff_true]
      norm_num
    · rw [hft1]
      simp only [norm_zero, chi1ZMod2_ne_zero, iff_false]
      norm_num
  have hE2 : E2m (ZMod 2) 1 (fun _ => 1) {0} = 2 := by
    simp only [E2m, Finset.prod_const_one, mul_one, Finset.mem_singleton, Fin.sum_univ_one]
    have hbi : ∀ (g : DualGroup (ZMod 2) → ℝ),
        (∑ f : Fin 1 → DualGroup (ZMod 2), g (f 0)) = ∑ γ : DualGroup (ZMod 2), g γ := by
      intro g
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (DualGroup (ZMod 2))) _ _ (fun _ => rfl)
    trans (∑ γ : DualGroup (ZMod 2), ∑ γ' : DualGroup (ZMod 2), if γ - γ' = 0 then (1 : ℝ) else 0)
    · rw [← hbi (fun γ => ∑ γ' : DualGroup (ZMod 2), if γ - γ' = 0 then (1 : ℝ) else 0)]
      apply Finset.sum_congr rfl
      intro f _
      exact hbi (fun γ' => if f 0 - γ' = 0 then (1 : ℝ) else 0)
    · rw [dual_zmod2_univ]
      simp only [Finset.sum_insert (Finset.notMem_singleton.mpr chi1ZMod2_ne_zero.symm),
        Finset.sum_singleton, sub_self, ↓reduceIte]
      have hne1 : (0 : DualGroup (ZMod 2)) - chi1ZMod2 ≠ 0 := by
        intro heq
        exact chi1ZMod2_ne_zero (sub_eq_zero.mp heq).symm
      have hne2 : chi1ZMod2 - (0 : DualGroup (ZMod 2)) ≠ 0 := by
        intro heq
        exact chi1ZMod2_ne_zero (sub_eq_zero.mp heq)
      rw [if_neg hne1, if_neg hne2]
      norm_num
  simp only [Nat.cast_one] at hspec
  change E2m (ZMod 2) 1 (fun _ => 1) (DeltaEtaSet (ZMod 2) (1 / 16) (Finset.univ : Finset (ZMod 2))) ≥
      (l1NormDual (ZMod 2) (fun _ => 1)) ^ (2 * 1) *
        (((7 / 8 : ℝ) * (l1Norm B0 (fun _ => 1) / (lpNorm B0 ((2 * (1 : ℝ)) / (2 * (1 : ℝ) - 1)) (fun _ => 1) *
          (((Finset.univ : Finset (ZMod 2)).card : ℝ) ^ ((1 : ℝ) / (2 * (1 : ℝ))))))) ^ (2 * 1) - 1 / 16) at hspec
  rw [hDelta, hE2, hl1ω, hl1f_B, hl2f_B, hBcard] at hspec
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [hsq2] at hspec
  norm_num at hspec

-- ============================================================
-- Refutation of claim_3 (Lemma 6.1)
-- ============================================================

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let F := GaloisField 3 2
  letI : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 9 := by
    have h1 := GaloisField.card 3 2 (by norm_num)
    rw [Nat.card_eq_fintype_card] at h1
    simpa using h1
  have hspec := h 9 1 ⟨4, rfl⟩ ⟨3, 2, Nat.prime_three.prime, by norm_num, rfl⟩ le_rfl
    F hcardF Polynomial.X Polynomial.irreducible_X Polynomial.natDegree_X
  have hfirst := hspec.1
  let A := Polynomial F ⧸ Ideal.span {(Polynomial.X : Polynomial F)}
  let e : A →ₐ[F] F :=
    Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : Polynomial F)})
      (Polynomial.aeval (0 : F))
      (by
        intro q hq
        rw [Ideal.mem_span_singleton] at hq
        obtain ⟨r, rfl⟩ := hq
        simp)
  have he_surj : Function.Surjective e := by
    intro a
    refine ⟨Ideal.Quotient.mk _ (Polynomial.C a), ?_⟩
    change Polynomial.aeval (0 : F) (Polynomial.C a) = a
    simp
  have hfinrank : Module.finrank (ZMod 3) F = 2 := by
    have h1 : Fintype.card F = Fintype.card (ZMod 3) ^ Module.finrank (ZMod 3) F :=
      Module.card_eq_pow_finrank (K := ZMod 3) (V := F)
    rw [hcardF, ZMod.card] at h1
    have hpow : 3 ^ 2 = 3 ^ Module.finrank (ZMod 3) F := by simpa using h1
    exact (Nat.pow_right_injective (by norm_num : 1 < 3) hpow).symm
  let b : Module.Basis (Fin 2) (ZMod 3) F :=
    (Module.finBasis (ZMod 3) F).reindex (finCongr hfinrank)
  let ψ : F →ₗ[ZMod 3] ZMod 3 := b.coord 0
  have hψ0 : ψ (b 0) = 1 := by simp [ψ]
  have hψ1 : ψ (b 1) = 0 := by simp [ψ]
  have hb1_ne : b 1 ≠ 0 := b.ne_zero 1
  let γ : DualGroup A :=
    Additive.ofMul
      { toFun := fun x => Circle.exp (2 * Real.pi * ((ψ (e x)).val : ℝ) / 3)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun x y => by
          rw [map_add, map_add, ← Circle.exp_add]
          let qNat : ℕ := ((ψ (e x)).val + (ψ (e y)).val) / 3
          have hval : ((ψ (e x) + ψ (e y)).val : ℝ) =
              ((ψ (e x)).val : ℝ) + ((ψ (e y)).val : ℝ) - 3 * (qNat : ℝ) := by
            have hmod : (ψ (e x) + ψ (e y)).val = ((ψ (e x)).val + (ψ (e y)).val) % 3 :=
              ZMod.val_add _ _
            have hdiv := Nat.div_add_mod ((ψ (e x)).val + (ψ (e y)).val) 3
            have hcast : (((ψ (e x)).val + (ψ (e y)).val : ℕ) : ℝ) =
                3 * (qNat : ℝ) + (((ψ (e x)).val + (ψ (e y)).val) % 3 : ℕ) := by
              exact_mod_cast hdiv.symm
            rw [hmod]; push_cast at hcast ⊢; linarith
          have harg : 2 * Real.pi * ((ψ (e x) + ψ (e y)).val : ℝ) / 3 =
              (2 * Real.pi * ((ψ (e x)).val : ℝ) / 3 + 2 * Real.pi * ((ψ (e y)).val : ℝ) / 3) +
              (-(qNat : ℤ) : ℤ) * (2 * Real.pi) := by
            rw [hval]; push_cast; ring
          rw [harg, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one] }
  obtain ⟨V, hV⟩ := hfirst {γ}
  obtain ⟨x₁, hx₁⟩ := he_surj (b 1)
  obtain ⟨x₀, hx₀⟩ := he_surj (b 0)
  have hx₁_mem : x₁ ∈ V := by
    have : x₁ ∈ (V : Set A) := by
      rw [hV]
      intro γ' hγ'
      rw [Set.mem_singleton_iff.mp hγ']
      simp [evalChar, γ, hx₁, hψ1]
    exact this
  let c : F := b 0 * (b 1)⁻¹
  have hcx₁_mem : c • x₁ ∈ V := V.smul_mem c hx₁_mem
  have hcx₁_bohr : evalChar γ (c • x₁) = 1 := by
    have : c • x₁ ∈ (V : Set A) := hcx₁_mem
    rw [hV] at this
    exact this γ (Set.mem_singleton γ)
  have he_cx₁ : e (c • x₁) = b 0 := by
    rw [map_smul, hx₁]
    simp only [c, smul_eq_mul]
    exact inv_mul_cancel_right₀ hb1_ne (b 0)
  have hval1 : evalChar γ (c • x₁) = Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) := by
    change (Circle.exp (2 * Real.pi * ((ψ (e (c • x₁))).val : ℝ) / 3) : ℂ) = _
    rw [he_cx₁, hψ0, ZMod.val_one, Nat.cast_one, mul_one, Circle.coe_exp]
  rw [hval1] at hcx₁_bohr
  have hre := congrArg Complex.re hcx₁_bohr
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  linarith

-- ============================================================
-- Proof of claim_4 (Lemma 7.3)
-- ============================================================

private noncomputable def actZMod {N : ℕ} (a : ZMod N)
    (γ : DualGroup (ZMod N)) : DualGroup (ZMod N) :=
  Additive.ofMul
    { toFun := fun x => Additive.toMul γ (a * x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by rw [mul_add, AddChar.map_add_eq_mul] }

private lemma evalChar_actZMod {N : ℕ} (a : ZMod N) (γ : DualGroup (ZMod N)) (x : ZMod N) :
    evalChar (actZMod a γ) x = evalChar γ (a * x) := rfl

private lemma actZMod_mul {N : ℕ} (a b : ZMod N) (γ : DualGroup (ZMod N)) :
    actZMod a (actZMod b γ) = actZMod (b * a) γ := by
  apply Additive.toMul.injective
  ext x
  change evalChar γ (b * (a * x)) = evalChar γ ((b * a) * x)
  rw [mul_assoc]

private lemma actZMod_one {N : ℕ} (γ : DualGroup (ZMod N)) :
    actZMod (1 : ZMod N) γ = γ := by
  apply Additive.toMul.injective
  ext x
  change evalChar γ (1 * x) = evalChar γ x
  rw [one_mul]

theorem prove_claim_4 : claim_4 := by
  classical
  intro N _ Γ ρ hρ c
  let cInv : ZMod N := (c⁻¹ : (ZMod N)ˣ)
  let cVal : ZMod N := (c : ZMod N)
  have hccInv : cVal * cInv = 1 := Units.mul_inv c
  have hcInvc : cInv * cVal = 1 := Units.inv_mul c
  let Γ' : Finset (DualGroup (ZMod N)) := Γ.image (actZMod cInv)
  let ρ' : DualGroup (ZMod N) → ℝ := fun γ' => ρ (actZMod cVal γ')
  have hinj : Function.Injective (actZMod cInv) := by
    intro γ₁ γ₂ h
    have h1 := congrArg (actZMod cVal) h
    rw [actZMod_mul, actZMod_mul, hcInvc, actZMod_one, actZMod_one] at h1
    exact h1
  have hact_cancel : ∀ γ : DualGroup (ZMod N), actZMod cVal (actZMod cInv γ) = γ := by
    intro γ
    rw [actZMod_mul, hcInvc, actZMod_one]
  refine ⟨Γ', ρ', ?_, ?_, ?_, ?_⟩
  · intro γ' hγ'
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hγ'
    simp only [ρ', hact_cancel]
    exact hρ γ hγ
  · exact Finset.card_image_of_injective Γ hinj
  · ext m
    simp only [bohrSetZMod, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hm
      refine ⟨cInv * m, ?_, ?_⟩
      · intro γ hγ
        have hγ' : actZMod cInv γ ∈ Γ' := Finset.mem_image_of_mem _ hγ
        have h1 := hm (actZMod cInv γ) hγ'
        simp only [evalChar_actZMod, ρ', hact_cancel] at h1
        exact h1
      · simp only [cVal, cInv]
        rw [← mul_assoc, Units.mul_inv, one_mul]
    · rintro ⟨n, hn, rfl⟩ γ' hγ'
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hγ'
      simp only [evalChar_actZMod, ρ', hact_cancel]
      have hmul : cInv * ((c : ZMod N) * n) = n := by
        rw [← mul_assoc]
        change (cInv * cVal) * n = n
        rw [hcInvc, one_mul]
      rw [hmul]
      exact hn γ hγ
  · intro lam _
    ext m
    simp only [bohrSetZMod, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨n, hn, rfl⟩ γ' hγ'
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hγ'
      simp only [evalChar_actZMod, ρ', hact_cancel]
      have hmul : cInv * ((c : ZMod N) * n) = n := by
        rw [← mul_assoc]
        change (cInv * cVal) * n = n
        rw [hcInvc, one_mul]
      rw [hmul]
      exact hn γ hγ
    · intro hm
      refine ⟨cInv * m, ?_, ?_⟩
      · intro γ hγ
        have hγ' : actZMod cInv γ ∈ Γ' := Finset.mem_image_of_mem _ hγ
        have h1 := hm (actZMod cInv γ) hγ'
        simp only [evalChar_actZMod, ρ', hact_cancel] at h1
        exact h1
      · simp only [cVal, cInv]
        rw [← mul_assoc, Units.mul_inv, one_mul]

end Audit.A2895
