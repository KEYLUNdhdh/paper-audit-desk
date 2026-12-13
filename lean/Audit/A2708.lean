import Mathlib

set_option autoImplicit false

namespace Audit.A2708

noncomputable def compSize {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Nat.card {u : Fin n // G.Reachable v u}

noncomputable def L1of {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (fun v => compSize G v)

noncomputable def Ngeof {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => k ≤ compSize G v)).card

noncomputable def Nleof {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => compSize G v ≤ k)).card

noncomputable def Neqof {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => compSize G v = k)).card

noncomputable def Nbinof {n : ℕ} (G : SimpleGraph (Fin n)) (k B : ℕ) : ℕ :=
  Ngeof G k - Ngeof G (B * k)

def isCompSet {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop :=
  C.Nonempty ∧ ∀ v ∈ C, ∀ u, (G.Reachable v u ↔ u ∈ C)

def IsEllRule {ℓ : ℕ} (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, MeasureTheory.Measure (Ω n))
    (G : ∀ n, Ω n → ℕ → SimpleGraph (Fin n))
    (V : ∀ n, Ω n → ℕ → Fin ℓ → Fin n)
    (ℱ : ∀ n, MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace (Ω n))) : Prop :=
  ∀ n, 1 ≤ n →
    (∀ ω, G n ω 0 = ⊥) ∧
    (∀ ω t, G n ω t ≤ G n ω (t + 1)) ∧
    (∀ ω t x y, (G n ω (t + 1)).Adj x y → (G n ω t).Adj x y ∨
      ∃ i j, V n ω t i = x ∧ V n ω t j = y) ∧
    (∀ ω t, (∀ i j, i ≠ j → ¬ (G n ω t).Reachable (V n ω t i) (V n ω t j)) →
      ∃ i j, i ≠ j ∧ (G n ω (t + 1)).Adj (V n ω t i) (V n ω t j)) ∧
    (∀ t s, MeasurableSet s →
      @MeasurableSet (Ω n) ((ℱ n).seq t) ((G n · t) ⁻¹' s)) ∧
    (∀ t s, MeasurableSet s →
      @MeasurableSet (Ω n) ((ℱ n).seq (t + 1)) ((V n · t) ⁻¹' s)) ∧
    (∀ t, ProbabilityTheory.Indep (MeasurableSpace.comap (V n · t) inferInstance)
      ((ℱ n).seq t) (μ n)) ∧
    (∀ t s, MeasurableSet s →
      μ n ((V n · t) ⁻¹' s) = (s.ncard : ENNReal) / ((n : ENNReal) ^ ℓ))

def IsMerging (ℓ : ℕ) (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, MeasureTheory.Measure (Ω n))
    (G : ∀ n, Ω n → ℕ → SimpleGraph (Fin n))
    (ℱ : ∀ n, MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace (Ω n))) : Prop :=
  ∀ n, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ∀ t, ∀ C C' : Finset (Fin n), C ≠ C' →
    ∀ s : Set (Ω n), @MeasurableSet (Ω n) ((ℱ n).seq t) s →
    s ⊆ {ω | isCompSet (G n ω t) C ∧ isCompSet (G n ω t) C' ∧
      ε * (n : ℝ) ≤ (C.card : ℝ) ∧ ε * (n : ℝ) ≤ (C'.card : ℝ)} →
    ENNReal.ofReal (ε ^ ℓ) * μ n s ≤
      μ n (s ∩ {ω | ∃ v ∈ C, ∃ w ∈ C', (G n ω (t + 1)).Reachable v w})

def ConvProb {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, MeasureTheory.Measure (Ω n)) (x : ∀ n, Ω n → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Filter.Tendsto (fun n => ((μ n) {ω | ε < |x n ω - a|}).toReal) Filter.atTop (nhds 0)


def GloballyConvWith {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, MeasureTheory.Measure (Ω n))
    (G : ∀ n, Ω n → ℕ → SimpleGraph (Fin n)) (ρ : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → 0 ≤ ρ t ∧ ρ t ≤ 1) ∧
  (∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → ρ t₁ ≤ ρ t₂) ∧
  ∀ t, 0 ≤ t → ContinuousWithinAt ρ (Set.Ici 0) t →
    ConvProb μ (fun n ω => (L1of (G n ω ⌊t * (n : ℝ)⌋₊) : ℝ) / (n : ℝ)) (ρ t)

/-- Theorem 1: no jump of the largest component for an ell vertex rule. -/
def claim_1 : Prop :=
  ∀ (ℓ : ℕ), 2 ≤ ℓ → ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, MeasureTheory.Measure (Ω n))
    (hμ : ∀ n, MeasureTheory.IsProbabilityMeasure (μ n))
    (G : ∀ n, Ω n → ℕ → SimpleGraph (Fin n))
    (V : ∀ n, Ω n → ℕ → Fin ℓ → Fin n)
    (ℱ : ∀ n, MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace (Ω n))),
    IsEllRule Ω μ G V ℱ →
    ∀ (hL hm : ℕ → ℝ),
      Asymptotics.IsLittleO Filter.atTop hL (fun n => (n : ℝ)) →
      Asymptotics.IsLittleO Filter.atTop hm (fun n => (n : ℝ)) →
      ∀ δ : ℝ, 0 < δ →
      Filter.Tendsto
        (fun n => ((μ n) {ω | ∃ m₁ m₂,
          (L1of (G n ω m₁) : ℝ) ≤ hL n ∧ δ * (n : ℝ) ≤ (L1of (G n ω m₂) : ℝ) ∧
          (m₂ : ℝ) ≤ (m₁ : ℝ) + hm n}).toReal)
        Filter.atTop (nhds 0)

/-- Theorem 2: large component vertices almost all lie in the largest component, merging case. -/
def claim_2 : Prop :=
  ∀ (ℓ : ℕ), 2 ≤ ℓ → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
    ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, MeasureTheory.Measure (Ω n))
    (hμ : ∀ n, MeasureTheory.IsProbabilityMeasure (μ n))
    (G : ∀ n, Ω n → ℕ → SimpleGraph (Fin n))
    (V : ∀ n, Ω n → ℕ → Fin ℓ → Fin n)
    (ℱ : ∀ n, MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace (Ω n))),
    IsEllRule Ω μ G V ℱ → IsMerging ℓ Ω μ G ℱ →
    Filter.Tendsto
      (fun n => ((μ n) {ω | ∀ m,
        (Ngeof (G n ω m) K : ℝ) < (L1of (G n ω m) : ℝ) + ε * (n : ℝ)}).toReal)
      Filter.atTop (nhds 1)

/-- Theorem 3: local convergence implies global convergence, merging case. -/
def claim_3 : Prop :=
  ∀ (ℓ : ℕ), 2 ≤ ℓ → ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, MeasureTheory.Measure (Ω n))
    (hμ : ∀ n, MeasureTheory.IsProbabilityMeasure (μ n))
    (G : ∀ n, Ω n → ℕ → SimpleGraph (Fin n))
    (V : ∀ n, Ω n → ℕ → Fin ℓ → Fin n)
    (ℱ : ∀ n, MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace (Ω n))),
    IsEllRule Ω μ G V ℱ → IsMerging ℓ Ω μ G ℱ →
    ∀ ρk : ℕ → ℝ → ℝ,
      (∀ k t, 1 ≤ k → 0 ≤ t → 0 ≤ ρk k t ∧ ρk k t ≤ 1) →
      (∀ k t, 1 ≤ k → 0 ≤ t →
        ConvProb μ (fun n ω => (Neqof (G n ω ⌊t * (n : ℝ)⌋₊) k : ℝ) / (n : ℝ)) (ρk k t)) →
      ∃ ρ : ℝ → ℝ,
        (∀ t, 0 ≤ t → 0 ≤ ρ t ∧ ρ t ≤ 1) ∧
        (∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → ρ t₁ ≤ ρ t₂) ∧
        (∀ t, 0 ≤ t → ContinuousWithinAt ρ (Set.Ici 0) t →
          ConvProb μ (fun n ω => (L1of (G n ω ⌊t * (n : ℝ)⌋₊) : ℝ) / (n : ℝ)) (ρ t)) ∧
        (∀ t, 0 ≤ t → ContinuousWithinAt ρ (Set.Ici 0) t) ∧
        (∀ t, 0 ≤ t → ρ t = 1 - ∑' k, ρk (k + 1) t)

/-- Lemma 4: many vertices in large components create a large component soon. -/
def claim_4 : Prop :=
  ∀ (ℓ : ℕ), 2 ≤ ℓ → ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, MeasureTheory.Measure (Ω n))
    (hμ : ∀ n, MeasureTheory.IsProbabilityMeasure (μ n))
    (G : ∀ n, Ω n → ℕ → SimpleGraph (Fin n))
    (V : ∀ n, Ω n → ℕ → Fin ℓ → Fin n)
    (ℱ : ∀ n, MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace (Ω n))),
    IsEllRule Ω μ G V ℱ →
    ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ n : ℕ, 2 ≤ n →
    1 - 1 / (n : ℝ) ≤ ((μ n) {ω | ∀ m, m ≤ n ^ 2 → ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ≤ (α / 16) * ((n : ℝ) / Real.log (n : ℝ)) →
      α * (n : ℝ) ≤ (Ngeof (G n ω m) k : ℝ) →
      (α / (ℓ : ℝ) ^ 2) * (n : ℝ) <
        (L1of (G n ω (m + ⌈(4 / α ^ (ℓ - 1)) * ((n : ℝ) / (k : ℝ))⌉₊)) : ℝ)}).toReal

/-- Lemma 5: many vertices in a size bin persist for a short interval. -/
def claim_5 : Prop :=
  ∀ (ℓ : ℕ), 2 ≤ ℓ → ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, MeasureTheory.Measure (Ω n))
    (hμ : ∀ n, MeasureTheory.IsProbabilityMeasure (μ n))
    (G : ∀ n, Ω n → ℕ → SimpleGraph (Fin n))
    (V : ∀ n, Ω n → ℕ → Fin ℓ → Fin n)
    (ℱ : ∀ n, MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace (Ω n))),
    IsEllRule Ω μ G V ℱ →
    ∀ (α : ℝ) (D : ℝ) (B : ℕ), 0 < α → α ≤ 1 → 0 < D → 2 ≤ B → ∀ n : ℕ, 2 ≤ n →
    1 - 1 / (n : ℝ) ≤ ((μ n) {ω | ∀ m, m ≤ n ^ 2 → ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ≤ min ((α ^ 2 * Real.exp (-4 * (ℓ : ℝ) * (B : ℝ) * D) /
          (8 * (ℓ : ℝ) ^ 2 * (B : ℝ) ^ 2 * D)) * ((n : ℝ) / Real.log (n : ℝ)))
        ((n : ℝ) / (2 * (B : ℝ))) →
      α * (n : ℝ) ≤ (Nbinof (G n ω m) k B : ℝ) →
      ∀ Δ : ℕ, (Δ : ℝ) ≤ D * (n : ℝ) / (k : ℝ) →
        (α / (2 * (B : ℝ))) * Real.exp (-2 * (ℓ : ℝ) * (B : ℝ) * D) * (n : ℝ) <
          (Nbinof (G n ω (m + Δ)) k B : ℝ)}).toReal

/-- Lemma 6: merging variant creating one component with almost all large component vertices. -/
def claim_6 : Prop :=
  ∀ (ℓ : ℕ), 2 ≤ ℓ → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, MeasureTheory.Measure (Ω n))
    (hμ : ∀ n, MeasureTheory.IsProbabilityMeasure (μ n))
    (G : ∀ n, Ω n → ℕ → SimpleGraph (Fin n))
    (V : ∀ n, Ω n → ℕ → Fin ℓ → Fin n)
    (ℱ : ∀ n, MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace (Ω n))),
    IsEllRule Ω μ G V ℱ → IsMerging ℓ Ω μ G ℱ →
    ∀ k m n : ℕ, 1 ≤ k → 1 ≤ n →
    ∀ s : Set (Ω n), @MeasurableSet (Ω n) ((ℱ n).seq m) s →
    ENNReal.ofReal (1 - (ℓ : ℝ) * Real.exp (-c * (n : ℝ) / (k : ℝ))) * μ n s ≤
      μ n (s ∩ {ω | ∃ C : Finset (Fin n), isCompSet
        (G n ω (m + 2 * ⌈((2 : ℝ) ^ ℓ / ε ^ (ℓ - 1)) * ((n : ℝ) / (k : ℝ))⌉₊)) C ∧
        (Ngeof (G n ω m) k : ℝ) - ε * (n : ℝ) ≤
          ((C.filter (fun v => k ≤ compSize (G n ω m) v)).card : ℝ)})

/-- Theorem 7: no jump between positive linear sizes, merging case. -/
def claim_7 : Prop :=
  ∀ (ℓ : ℕ), 2 ≤ ℓ → ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, MeasureTheory.Measure (Ω n))
    (hμ : ∀ n, MeasureTheory.IsProbabilityMeasure (μ n))
    (G : ∀ n, Ω n → ℕ → SimpleGraph (Fin n))
    (V : ∀ n, Ω n → ℕ → Fin ℓ → Fin n)
    (ℱ : ∀ n, MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace (Ω n))),
    IsEllRule Ω μ G V ℱ → IsMerging ℓ Ω μ G ℱ →
    ∀ (hm : ℕ → ℝ), Asymptotics.IsLittleO Filter.atTop hm (fun n => (n : ℝ)) →
    ∀ a b : ℝ, 0 ≤ a → a < b →
    Filter.Tendsto
      (fun n => ((μ n) {ω | ∃ m₁ m₂,
        (L1of (G n ω m₁) : ℝ) ≤ a * (n : ℝ) ∧ b * (n : ℝ) ≤ (L1of (G n ω m₂) : ℝ) ∧
        (m₂ : ℝ) ≤ (m₁ : ℝ) + hm n}).toReal)
      Filter.atTop (nhds 0)

/-- Corollary 8: global convergence implies continuity, merging case. -/
def claim_8 : Prop :=
  ∀ (ℓ : ℕ), 2 ≤ ℓ → ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, MeasureTheory.Measure (Ω n))
    (hμ : ∀ n, MeasureTheory.IsProbabilityMeasure (μ n))
    (G : ∀ n, Ω n → ℕ → SimpleGraph (Fin n))
    (V : ∀ n, Ω n → ℕ → Fin ℓ → Fin n)
    (ℱ : ∀ n, MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace (Ω n))),
    IsEllRule Ω μ G V ℱ → IsMerging ℓ Ω μ G ℱ →
    ∀ ρ : ℝ → ℝ, GloballyConvWith μ G ρ →
    ∀ t, 0 ≤ t → ContinuousWithinAt ρ (Set.Ici 0) t


theorem reachable_mono {n : ℕ} {G H : SimpleGraph (Fin n)} (h : G ≤ H)
    {v u : Fin n} (hr : G.Reachable v u) : H.Reachable v u := by
  obtain ⟨p⟩ := hr
  exact ⟨p.mapLe h⟩

theorem compSize_mono {n : ℕ} {G H : SimpleGraph (Fin n)} (h : G ≤ H) (v : Fin n) :
    compSize G v ≤ compSize H v := by
  unfold compSize
  exact Nat.card_le_card_of_injective
    (fun x : {u : Fin n // G.Reachable v u} => (⟨x.1, reachable_mono h x.2⟩ :
      {u : Fin n // H.Reachable v u}))
    (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))

theorem L1_mono {n : ℕ} {G H : SimpleGraph (Fin n)} (h : G ≤ H) :
    L1of G ≤ L1of H := by
  unfold L1of
  apply Finset.sup_le
  intro v _
  exact le_trans (compSize_mono h v)
    (Finset.le_sup (s := Finset.univ) (f := fun x => compSize H x) (Finset.mem_univ v))

theorem Nge_mono_graph {n : ℕ} {G H : SimpleGraph (Fin n)} (h : G ≤ H) (k : ℕ) :
    Ngeof G k ≤ Ngeof H k := by
  unfold Ngeof
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact le_trans hv (compSize_mono h v)

theorem Nle_anti_graph {n : ℕ} {G H : SimpleGraph (Fin n)} (h : G ≤ H) (k : ℕ) :
    Nleof H k ≤ Nleof G k := by
  unfold Nleof
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact le_trans (compSize_mono h v) hv

theorem Nge_anti_k {n : ℕ} (G : SimpleGraph (Fin n)) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    Ngeof G k₂ ≤ Ngeof G k₁ := by
  unfold Ngeof
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact le_trans h hv

theorem compSize_pos {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    1 ≤ compSize G v := by
  unfold compSize
  have hne : Nonempty {u : Fin n // G.Reachable v u} := ⟨⟨v, ⟨SimpleGraph.Walk.nil⟩⟩⟩
  haveI := hne
  exact Nat.card_pos

theorem compSize_le_n {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    compSize G v ≤ n := by
  unfold compSize
  have h := Nat.card_le_card_of_injective
    (fun x : {u : Fin n // G.Reachable v u} => x.1) Subtype.val_injective
  simpa using h

theorem sum_Neq {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ k ∈ Finset.range (n + 1), Neqof G k = n := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := Finset.range (n + 1)) (f := fun v => compSize G v)
    (by intro v _; simp [compSize_le_n G v])
  simpa [Neqof] using h.symm

theorem Nle_add_Nge {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    Nleof G k + Ngeof G (k + 1) = n := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun v => compSize G v ≤ k)
  have hfil : Finset.univ.filter (fun v => ¬ compSize G v ≤ k) =
      Finset.univ.filter (fun v => k + 1 ≤ compSize G v) := by
    apply Finset.filter_congr
    intro v _
    omega
  rw [hfil] at h
  simpa [Nleof, Ngeof] using h

theorem compSize_bot {n : ℕ} (v : Fin n) :
    compSize (⊥ : SimpleGraph (Fin n)) v = 1 := by
  classical
  unfold compSize
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  refine ⟨⟨v, ⟨SimpleGraph.Walk.nil⟩⟩, ?_⟩
  intro ⟨u, hu⟩
  apply Subtype.ext
  exact (SimpleGraph.reachable_bot.mp hu).symm

theorem L1_bot {n : ℕ} (hn : 1 ≤ n) : L1of (⊥ : SimpleGraph (Fin n)) = 1 := by
  unfold L1of
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    rw [compSize_bot v]
  · have hv : Fin n := ⟨0, hn⟩
    calc (1 : ℕ) = compSize (⊥ : SimpleGraph (Fin n)) hv := (compSize_bot hv).symm
    _ ≤ Finset.univ.sup (fun v => compSize (⊥ : SimpleGraph (Fin n)) v) :=
        Finset.le_sup (Finset.mem_univ hv)

theorem Neq_bot_one {n : ℕ} : Neqof (⊥ : SimpleGraph (Fin n)) 1 = n := by
  unfold Neqof
  simp [compSize_bot]


theorem Nbin_eq_filter {n : ℕ} (G : SimpleGraph (Fin n)) (k B : ℕ) (hB : 1 ≤ B) :
    Nbinof G k B =
      (Finset.univ.filter (fun v => k ≤ compSize G v ∧ compSize G v < B * k)).card := by
  have hkB : k ≤ B * k := Nat.le_mul_of_pos_left k hB
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun v => k ≤ compSize G v))
    (p := fun v => compSize G v < B * k)
  rw [Finset.filter_filter] at h
  have h2 : (Finset.univ.filter (fun v => k ≤ compSize G v)).filter
        (fun v => ¬ compSize G v < B * k) =
      Finset.univ.filter (fun v => B * k ≤ compSize G v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [h2] at h
  unfold Nbinof Ngeof at *
  omega

theorem Mbin_lower {n : ℕ} (G : SimpleGraph (Fin n)) (k B : ℕ) (hB : 1 ≤ B)
    (δ : ℝ) (nn : ℕ)
    (h1 : (δ / 2) * (nn : ℝ) ≤ (Ngeof G k : ℝ))
    (h2 : (Ngeof G (B * k) : ℝ) ≤ (δ / 4) * (nn : ℝ)) :
    (δ / 4) * (nn : ℝ) ≤ (Nbinof G k B : ℝ) := by
  have hkB : k ≤ B * k := Nat.le_mul_of_pos_left k hB
  have hle : Ngeof G (B * k) ≤ Ngeof G k := Nge_anti_k G hkB
  unfold Nbinof
  rw [Nat.cast_sub hle]
  push_cast at h1 h2 ⊢
  linarith

theorem choose_algebra (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (a : ℝ) (ha : 0 < a) :
    (ℓ.choose 2 : ℝ) * a ^ (ℓ - 1) * (a / (ℓ : ℝ) ^ 2) < a ^ ℓ / 2 := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hpow : a ^ (ℓ - 1) * a = a ^ ℓ := by
    conv_rhs => rw [← Nat.sub_add_cancel hℓ1]
    rw [pow_succ]
  have hchoose_nat : 2 * (ℓ.choose 2) < ℓ ^ 2 := by
    have h1 : ℓ.choose 2 = ℓ * (ℓ - 1) / 2 := Nat.choose_two_right ℓ
    have h2 : 2 * (ℓ.choose 2) ≤ ℓ * (ℓ - 1) := by
      have hd := Nat.div_mul_le_self (ℓ * (ℓ - 1)) 2
      rw [h1]
      omega
    have h3 : ℓ * (ℓ - 1) < ℓ * ℓ := by
      apply Nat.mul_lt_mul_of_pos_left
      · omega
      · omega
    have h4 : ℓ * ℓ = ℓ ^ 2 := by ring
    omega
  have hchoose : (ℓ.choose 2 : ℝ) < (ℓ : ℝ) ^ 2 / 2 := by
    have hc : ((2 * (ℓ.choose 2) : ℕ) : ℝ) < ((ℓ ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hchoose_nat
    push_cast at hc
    linarith
  have haℓ : 0 < a ^ ℓ := pow_pos ha ℓ
  have hℓ2 : (0 : ℝ) < (ℓ : ℝ) ^ 2 := by
    have : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    positivity
  have heq : (ℓ.choose 2 : ℝ) * a ^ (ℓ - 1) * (a / (ℓ : ℝ) ^ 2) =
      ((ℓ.choose 2 : ℝ) / (ℓ : ℝ) ^ 2) * a ^ ℓ := by
    rw [← hpow]
    ring
  rw [heq]
  have hlt : (ℓ.choose 2 : ℝ) / (ℓ : ℝ) ^ 2 < 1 / 2 := by
    rw [div_lt_iff₀ hℓ2]
    linarith
  calc ((ℓ.choose 2 : ℝ) / (ℓ : ℝ) ^ 2) * a ^ ℓ < (1 / 2) * a ^ ℓ :=
        mul_lt_mul_of_pos_right hlt haℓ
    _ = a ^ ℓ / 2 := by ring

theorem mean_algebra (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (α aa x y : ℝ)
    (hα : 0 < α) (hαle : α ≤ aa) (hx : 0 < x) (hy : 0 < y) :
    2 * aa * x / y ≤ (⌈(4 / α ^ (ℓ - 1)) * (x / y)⌉₊ : ℝ) * aa ^ ℓ / 2 := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have haa : 0 < aa := lt_of_lt_of_le hα hαle
  have hq : 0 < x / y := div_pos hx hy
  have hαpow_pos : 0 < α ^ (ℓ - 1) := pow_pos hα _
  have hΔ : (4 / α ^ (ℓ - 1)) * (x / y) ≤ (⌈(4 / α ^ (ℓ - 1)) * (x / y)⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hpowα : α ^ (ℓ - 1) ≤ aa ^ (ℓ - 1) :=
    pow_le_pow_left₀ (le_of_lt hα) hαle _
  have hrat : aa ≤ aa ^ ℓ / α ^ (ℓ - 1) := by
    have hpow : aa ^ ℓ = aa ^ (ℓ - 1) * aa := by
      conv_lhs => rw [← Nat.sub_add_cancel hℓ1]
      rw [pow_succ]
    have hdiv1 : (1 : ℝ) ≤ aa ^ (ℓ - 1) / α ^ (ℓ - 1) :=
      (one_le_div hαpow_pos).mpr hpowα
    have heq : aa ^ ℓ / α ^ (ℓ - 1) = (aa ^ (ℓ - 1) / α ^ (ℓ - 1)) * aa := by
      rw [hpow]
      field_simp
    rw [heq]
    calc aa = 1 * aa := (one_mul aa).symm
      _ ≤ (aa ^ (ℓ - 1) / α ^ (ℓ - 1)) * aa :=
          mul_le_mul_of_nonneg_right hdiv1 (le_of_lt haa)
  have hstep1 : ((4 / α ^ (ℓ - 1)) * (x / y)) * aa ^ ℓ / 2 ≤
      (⌈(4 / α ^ (ℓ - 1)) * (x / y)⌉₊ : ℝ) * aa ^ ℓ / 2 := by
    have hpos : 0 < aa ^ ℓ / 2 := by positivity
    have h := mul_le_mul_of_nonneg_right hΔ (le_of_lt hpos)
    calc ((4 / α ^ (ℓ - 1)) * (x / y)) * aa ^ ℓ / 2 =
          ((4 / α ^ (ℓ - 1)) * (x / y)) * (aa ^ ℓ / 2) := by ring
      _ ≤ (⌈(4 / α ^ (ℓ - 1)) * (x / y)⌉₊ : ℝ) * (aa ^ ℓ / 2) := h
      _ = (⌈(4 / α ^ (ℓ - 1)) * (x / y)⌉₊ : ℝ) * aa ^ ℓ / 2 := by ring
  have hstep2 : 2 * aa * x / y ≤ ((4 / α ^ (ℓ - 1)) * (x / y)) * aa ^ ℓ / 2 := by
    have heq : ((4 / α ^ (ℓ - 1)) * (x / y)) * aa ^ ℓ / 2 =
        2 * (x / y) * (aa ^ ℓ / α ^ (ℓ - 1)) := by
      field_simp
      ring
    rw [heq]
    have h := mul_le_mul_of_nonneg_left hrat (show (0 : ℝ) ≤ 2 * (x / y) by positivity)
    calc 2 * aa * x / y = (2 * (x / y)) * aa := by field_simp
      _ ≤ (2 * (x / y)) * (aa ^ ℓ / α ^ (ℓ - 1)) := h
  exact le_trans hstep2 hstep1

theorem exp_base (u : ℝ) (hu : 0 < u) (hu2 : u ≤ 1 / 2) :
    Real.exp (-2 * u) < 1 - u := by
  have h1 : (0 : ℝ) < 1 - u := by linarith
  have hne : (1 - u)⁻¹ ≠ 1 := by
    intro hcon
    have h2 : (1 : ℝ) < (1 - u)⁻¹ := by
      rw [one_lt_inv_iff₀]
      constructor <;> linarith
    rw [hcon] at h2
    exact lt_irrefl _ h2
  have hlog : Real.log (1 - u)⁻¹ < u / (1 - u) := by
    have h := Real.log_lt_sub_one_of_pos (x := (1 - u)⁻¹) (by positivity) hne
    have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by
      field_simp
      ring
    rwa [heq] at h
  have hle : u / (1 - u) ≤ 2 * u := by
    rw [div_le_iff₀ h1]
    nlinarith [hu, hu2]
  have hlog2 : Real.log (1 - u) = -Real.log (1 - u)⁻¹ := by
    rw [Real.log_inv]
    simp
  have hlt : -2 * u < Real.log (1 - u) := by linarith
  calc Real.exp (-2 * u) < Real.exp (Real.log (1 - u)) := Real.exp_lt_exp.mpr hlt
    _ = 1 - u := Real.exp_log h1

theorem safety_prob (ℓ B : ℕ) (hℓ : 1 ≤ ℓ) (D u : ℝ) (Δt : ℕ)
    (hu : 0 < u) (hu2 : u ≤ 1 / 2) (hΔ : 1 ≤ Δt)
    (hle : (Δt : ℝ) * u ≤ (B : ℝ) * D) :
    Real.exp (-2 * (ℓ : ℝ) * (B : ℝ) * D) < (1 - u) ^ (ℓ * Δt) := by
  have hM : (0 : ℕ) < ℓ * Δt := Nat.mul_pos (by omega) hΔ
  have hexp_arg : -2 * (ℓ : ℝ) * (B : ℝ) * D ≤ ((ℓ * Δt : ℕ) : ℝ) * (-2 * u) := by
    have hℓnn : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 2 * (ℓ : ℝ) by positivity)
    push_cast at h ⊢
    nlinarith [h]
  have h1 : Real.exp (-2 * (ℓ : ℝ) * (B : ℝ) * D) ≤
      Real.exp (((ℓ * Δt : ℕ) : ℝ) * (-2 * u)) :=
    Real.exp_le_exp.mpr hexp_arg
  have h2 : Real.exp (((ℓ * Δt : ℕ) : ℝ) * (-2 * u)) =
      (Real.exp (-2 * u)) ^ (ℓ * Δt) := by
    rw [Real.exp_nat_mul]
  have h3 : (Real.exp (-2 * u)) ^ (ℓ * Δt) < (1 - u) ^ (ℓ * Δt) := by
    exact pow_lt_pow_left₀ (exp_base u hu hu2) (Real.exp_nonneg _) (by omega)
  exact lt_of_le_of_lt h1 (by rw [h2]; exact h3)

theorem safe_count_algebra (k B : ℕ) (α e X r x : ℝ)
    (hk : 0 < k) (hB : 0 < B) (hα : 0 ≤ α) (hn : 0 ≤ x) (he : 0 ≤ e)
    (hr : α * x / ((B : ℝ) * (k : ℝ)) ≤ r) (hX : r * e / 2 < X) :
    α * e * x / (2 * (B : ℝ)) < (k : ℝ) * X := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hstep : (k : ℝ) * (r * e / 2) < (k : ℝ) * X :=
    mul_lt_mul_of_pos_left hX hkR
  have hge : (k : ℝ) * (α * x / ((B : ℝ) * (k : ℝ)) * e / 2) ≤ (k : ℝ) * (r * e / 2) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hkR)
    have h := mul_le_mul_of_nonneg_right hr (show (0 : ℝ) ≤ e / 2 by positivity)
    calc α * x / ((B : ℝ) * (k : ℝ)) * e / 2 =
          (α * x / ((B : ℝ) * (k : ℝ))) * (e / 2) := by ring
      _ ≤ r * (e / 2) := h
      _ = r * e / 2 := by ring
  have heq : α * e * x / (2 * (B : ℝ)) =
      (k : ℝ) * (α * x / ((B : ℝ) * (k : ℝ)) * e / 2) := by
    field_simp
  rw [heq]
  exact lt_of_le_of_lt hge hstep


theorem bin_counting {n B : ℕ} (size : Fin n → ℕ) (β : ℝ)
    (hB : 1 ≤ B) (hβ : 0 < β) (hn : 0 < n)
    (h : ∀ j, j ≤ ⌈1 / β⌉₊ →
      β * (n : ℝ) ≤
        ((Finset.univ.filter (fun v => B ^ j ≤ size v ∧ size v < B ^ (j + 1))).card : ℝ)) :
    False := by
  set J := ⌈1 / β⌉₊ with hJdef
  set S : ℕ → Finset (Fin n) :=
    fun j => Finset.univ.filter (fun v => B ^ j ≤ size v ∧ size v < B ^ (j + 1)) with hSdef
  have hdisj : ((Finset.range (J + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ hij
    show Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : B ^ (i + 1) ≤ B ^ j := Nat.pow_le_pow_right hB hlt
      omega
    · have hle : B ^ (j + 1) ≤ B ^ i := Nat.pow_le_pow_right hB hlt
      omega
  have hcard : ∑ j ∈ Finset.range (J + 1), (S j).card ≤ n := by
    have hle := Finset.card_le_card
      (Finset.subset_univ (Finset.biUnion (Finset.range (J + 1)) S))
    rw [Finset.card_biUnion hdisj, Finset.card_univ] at hle
    simpa using hle
  have hsum_real : ((J : ℝ) + 1) * (β * (n : ℝ)) ≤
      ((∑ j ∈ Finset.range (J + 1), (S j).card : ℕ) : ℝ) := by
    have hconst : ((J : ℝ) + 1) * (β * (n : ℝ)) =
        ∑ j ∈ Finset.range (J + 1), β * (n : ℝ) := by
      rw [Finset.sum_const, Finset.card_range]
      simp [nsmul_eq_mul]
    rw [hconst]
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_range] at hj
    exact h j (by omega)
  have hJn : 1 / β ≤ (J : ℝ) := Nat.le_ceil _
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hgt : (n : ℝ) < ((J : ℝ) + 1) * (β * (n : ℝ)) := by
    have h1 : (1 / β) < (J : ℝ) + 1 := by linarith
    have h2 : (1 / β) * (β * (n : ℝ)) < ((J : ℝ) + 1) * (β * (n : ℝ)) :=
      mul_lt_mul_of_pos_right h1 (mul_pos hβ hnR)
    have h3 : (1 / β) * (β * (n : ℝ)) = (n : ℝ) := by
      field_simp
    linarith
  have hle_real : ((∑ j ∈ Finset.range (J + 1), (S j).card : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hcard
  linarith


/-- Complement size monotonicity under adding edges, used throughout the proofs. -/
def claim_9 : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)), G ≤ H → ∀ v : Fin n,
    compSize G v ≤ compSize H v

theorem prove_claim_9 : claim_9 := by
  intro n G H h v
  exact compSize_mono h v

/-- Largest component size monotonicity under adding edges. -/
def claim_10 : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)), G ≤ H → L1of G ≤ L1of H

theorem prove_claim_10 : claim_10 := by
  intro n G H h
  exact L1_mono h

/-- Vertices in large components monotonicity under adding edges. -/
def claim_11 : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (k : ℕ), G ≤ H → Ngeof G k ≤ Ngeof H k

theorem prove_claim_11 : claim_11 := by
  intro n G H k h
  exact Nge_mono_graph h k

/-- Vertices in small components antitonicity under adding edges. -/
def claim_12 : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (k : ℕ), G ≤ H → Nleof H k ≤ Nleof G k

theorem prove_claim_12 : claim_12 := by
  intro n G H k h
  exact Nle_anti_graph h k

/-- Vertices in components of at least a threshold antitonicity in the threshold. -/
def claim_13 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k₁ k₂ : ℕ), k₁ ≤ k₂ → Ngeof G k₂ ≤ Ngeof G k₁

theorem prove_claim_13 : claim_13 := by
  intro n G k₁ k₂ h
  exact Nge_anti_k G h

/-- Every component has at least one vertex. -/
def claim_14 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n), 1 ≤ compSize G v

theorem prove_claim_14 : claim_14 := by
  intro n G v
  exact compSize_pos G v

/-- Counts by exact component size sum to the number of vertices. -/
def claim_15 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ∑ k ∈ Finset.range (n + 1), Neqof G k = n

theorem prove_claim_15 : claim_15 := by
  intro n G
  exact sum_Neq G

/-- Small and large component vertex counts partition the vertex set. -/
def claim_16 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    Nleof G k + Ngeof G (k + 1) = n

theorem prove_claim_16 : claim_16 := by
  intro n G k
  exact Nle_add_Nge G k

/-- Empty graph component data, start of the proof of Theorem 1. -/
def claim_17 : Prop :=
  ∀ n : ℕ, (1 ≤ n → L1of (⊥ : SimpleGraph (Fin n)) = 1) ∧
    Neqof (⊥ : SimpleGraph (Fin n)) 1 = n ∧
    ∀ v : Fin n, compSize (⊥ : SimpleGraph (Fin n)) v = 1

theorem prove_claim_17 : claim_17 := by
  intro n
  exact ⟨fun hn => L1_bot hn, Neq_bot_one, fun v => compSize_bot v⟩

/-- Bin count as a difference of large component counts. -/
def claim_18 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k B : ℕ), 1 ≤ B →
    Nbinof G k B =
      (Finset.univ.filter (fun v => k ≤ compSize G v ∧ compSize G v < B * k)).card

theorem prove_claim_18 : claim_18 := by
  intro n G k B hB
  exact Nbin_eq_filter G k B hB

/-- Proof of Theorem 1: a bin lower bound from two threshold bounds. -/
def claim_19 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k B : ℕ), 1 ≤ B →
    ∀ (δ : ℝ) (nn : ℕ),
      (δ / 2) * (nn : ℝ) ≤ (Ngeof G k : ℝ) →
      (Ngeof G (B * k) : ℝ) ≤ (δ / 4) * (nn : ℝ) →
      (δ / 4) * (nn : ℝ) ≤ (Nbinof G k B : ℝ)

theorem prove_claim_19 : claim_19 := by
  intro n G k B hB δ nn h1 h2
  exact Mbin_lower G k B hB δ nn h1 h2

/-- Proof of the first lemma: pair collision algebra. -/
def claim_20 : Prop :=
  ∀ (ℓ : ℕ), 2 ≤ ℓ → ∀ a : ℝ, 0 < a →
    (ℓ.choose 2 : ℝ) * a ^ (ℓ - 1) * (a / (ℓ : ℝ) ^ 2) < a ^ ℓ / 2

theorem prove_claim_20 : claim_20 := by
  intro ℓ hℓ a ha
  exact choose_algebra ℓ hℓ a ha

/-- Proof of the first lemma: expected good steps algebra. -/
def claim_21 : Prop :=
  ∀ (ℓ : ℕ), 2 ≤ ℓ → ∀ (α aa x y : ℝ),
    0 < α → α ≤ aa → 0 < x → 0 < y →
    2 * aa * x / y ≤ (⌈(4 / α ^ (ℓ - 1)) * (x / y)⌉₊ : ℝ) * aa ^ ℓ / 2

theorem prove_claim_21 : claim_21 := by
  intro ℓ hℓ α aa x y hα hαle hx hy
  exact mean_algebra ℓ hℓ α aa x y hα hαle hx hy

/-- Proof of the second lemma: exponential bound for a safe component. -/
def claim_22 : Prop :=
  ∀ u : ℝ, 0 < u → u ≤ 1 / 2 → Real.exp (-2 * u) < 1 - u

theorem prove_claim_22 : claim_22 := by
  intro u hu hu2
  exact exp_base u hu hu2

/-- Proof of the second lemma: safe component probability lower bound. -/
def claim_23 : Prop :=
  ∀ (ℓ B : ℕ), 1 ≤ ℓ → ∀ (D u : ℝ) (Δt : ℕ),
    0 < u → u ≤ 1 / 2 → 1 ≤ Δt → (Δt : ℝ) * u ≤ (B : ℝ) * D →
    Real.exp (-2 * (ℓ : ℝ) * (B : ℝ) * D) < (1 - u) ^ (ℓ * Δt)

theorem prove_claim_23 : claim_23 := by
  intro ℓ B hℓ D u Δt hu hu2 hΔ hle
  exact safety_prob ℓ B hℓ D u Δt hu hu2 hΔ hle

/-- Proof of the second lemma: safe components vertex count algebra. -/
def claim_24 : Prop :=
  ∀ (k B : ℕ) (α e X r x : ℝ),
    0 < k → 0 < B → 0 ≤ α → 0 ≤ x → 0 ≤ e →
    α * x / ((B : ℝ) * (k : ℝ)) ≤ r → r * e / 2 < X →
    α * e * x / (2 * (B : ℝ)) < (k : ℝ) * X

theorem prove_claim_24 : claim_24 := by
  intro k B α e X r x hk hB hα hn he hr hX
  exact safe_count_algebra k B α e X r x hk hB hα hn he hr hX

/-- Proof of Theorem 1: disjoint size bins cannot all be large. -/
def claim_25 : Prop :=
  ∀ (n B : ℕ) (size : Fin n → ℕ) (β : ℝ),
    1 ≤ B → 0 < β → 0 < n →
    (∀ j, j ≤ ⌈1 / β⌉₊ →
      β * (n : ℝ) ≤
        ((Finset.univ.filter (fun v => B ^ j ≤ size v ∧ size v < B ^ (j + 1))).card : ℝ)) →
    False

theorem prove_claim_25 : claim_25 := by
  intro n B size β hB hβ hn h
  exact bin_counting size β hB hβ hn h

end Audit.A2708
