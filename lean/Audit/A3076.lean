import Mathlib

set_option autoImplicit false

namespace Audit.A3076

open scoped BigOperators

-- ============================================================
-- Part 1: Finite probability spaces, relative entropy, couplings
-- ============================================================

structure FinProb (α : Type) [Fintype α] where
  p : α → ℝ
  nonneg : ∀ x, 0 ≤ p x
  sum_eq : ∑ x : α, p x = 1

def AbsCont {α : Type} [Fintype α] (μ ν : FinProb α) : Prop :=
  ∀ x : α, ν.p x = 0 → μ.p x = 0

noncomputable def relEntropy {α : Type} [Fintype α] (μ ν : FinProb α) : ℝ :=
  ∑ x : α, if μ.p x = 0 then 0 else (Real.log (μ.p x) - Real.log (ν.p x)) * μ.p x

def IsMeasPres {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinProb α) (ν : FinProb β) (ψ : α → β) : Prop :=
  ∀ y : β, ν.p y = ∑ x ∈ Finset.univ.filter (fun x : α => ψ x = y), μ.p x

noncomputable def pushDist {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinProb α) (ψ : α → β) : FinProb β where
  p := fun y => ∑ x ∈ Finset.univ.filter (fun x : α => ψ x = y), μ.p x
  nonneg := fun y => Finset.sum_nonneg (fun x _ => μ.nonneg x)
  sum_eq := by
    rw [Finset.sum_fiberwise_of_maps_to (g := ψ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    exact μ.sum_eq

abbrev Fiber {X₁ X₂ X₃ : Type} (ψ₁ : X₁ → X₃) (ψ₂ : X₂ → X₃) : Type :=
  {q : X₁ × X₂ // ψ₁ q.1 = ψ₂ q.2}

def IsCoupling {X₁ X₂ X₃ : Type} [Fintype X₁] [Fintype X₂] [Fintype X₃]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq X₃]
    (μ₁ : FinProb X₁) (μ₂ : FinProb X₂) (ψ₁ : X₁ → X₃) (ψ₂ : X₂ → X₃)
    (μ : FinProb (Fiber ψ₁ ψ₂)) : Prop :=
  IsMeasPres μ μ₁ (fun q => q.val.1) ∧ IsMeasPres μ μ₂ (fun q => q.val.2)

private theorem condIndep_sum_eq_one {X₁ X₂ X₃ : Type}
    [Fintype X₁] [Fintype X₂] [Fintype X₃] [DecidableEq X₃]
    (μ₁ : FinProb X₁) (μ₂ : FinProb X₂) (μ₃ : FinProb X₃)
    (ψ₁ : X₁ → X₃) (ψ₂ : X₂ → X₃)
    (h1 : IsMeasPres μ₁ μ₃ ψ₁) (h2 : IsMeasPres μ₂ μ₃ ψ₂) :
    ∑ q : Fiber ψ₁ ψ₂,
      (if μ₃.p (ψ₁ q.val.1) = 0 then 0 else μ₁.p q.val.1 * μ₂.p q.val.2 / μ₃.p (ψ₁ q.val.1)) = 1 := by
  classical
  have hfib :
      ∑ q : Fiber ψ₁ ψ₂,
        (if μ₃.p (ψ₁ q.val.1) = 0 then 0 else μ₁.p q.val.1 * μ₂.p q.val.2 / μ₃.p (ψ₁ q.val.1)) =
      ∑ z : X₃, ∑ x₁ ∈ Finset.univ.filter (fun x => ψ₁ x = z),
        ∑ x₂ ∈ Finset.univ.filter (fun x => ψ₂ x = z),
          (if μ₃.p z = 0 then 0 else μ₁.p x₁ * μ₂.p x₂ / μ₃.p z) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : Fiber ψ₁ ψ₂ => ψ₁ q.val.1)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun q _ => q.val) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hq ⊢
      exact ⟨hq, q.property.symm.trans hq⟩
    · intro q₁ _ q₂ _ h
      exact Subtype.ext h
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨⟨p, hp.1.trans hp.2.symm⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [hq]
  rw [hfib]
  have hinner : ∀ z : X₃,
      ∑ x₁ ∈ Finset.univ.filter (fun x => ψ₁ x = z),
        ∑ x₂ ∈ Finset.univ.filter (fun x => ψ₂ x = z),
          (if μ₃.p z = 0 then 0 else μ₁.p x₁ * μ₂.p x₂ / μ₃.p z) = μ₃.p z := by
    intro z
    by_cases hz : μ₃.p z = 0
    · simp [hz]
    · simp only [if_neg hz]
      have hfactor :
          ∑ x₁ ∈ Finset.univ.filter (fun x => ψ₁ x = z),
            ∑ x₂ ∈ Finset.univ.filter (fun x => ψ₂ x = z),
              μ₁.p x₁ * μ₂.p x₂ / μ₃.p z =
          (∑ x₁ ∈ Finset.univ.filter (fun x => ψ₁ x = z), μ₁.p x₁) *
          (∑ x₂ ∈ Finset.univ.filter (fun x => ψ₂ x = z), μ₂.p x₂) / μ₃.p z := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl (fun x₁ _ => ?_)
        rw [Finset.mul_sum, Finset.sum_div]
      rw [hfactor, ← h1 z, ← h2 z, mul_div_cancel_right₀ _ hz]
  simp_rw [hinner]
  exact μ₃.sum_eq

noncomputable def condIndep {X₁ X₂ X₃ : Type}
    [Fintype X₁] [Fintype X₂] [Fintype X₃] [DecidableEq X₃]
    (μ₁ : FinProb X₁) (μ₂ : FinProb X₂) (μ₃ : FinProb X₃)
    (ψ₁ : X₁ → X₃) (ψ₂ : X₂ → X₃)
    (h1 : IsMeasPres μ₁ μ₃ ψ₁) (h2 : IsMeasPres μ₂ μ₃ ψ₂) :
    FinProb (Fiber ψ₁ ψ₂) where
  p := fun q =>
    if μ₃.p (ψ₁ q.val.1) = 0 then 0
    else μ₁.p q.val.1 * μ₂.p q.val.2 / μ₃.p (ψ₁ q.val.1)
  nonneg := fun q => by
    split_ifs
    · exact le_refl 0
    · exact div_nonneg (mul_nonneg (μ₁.nonneg _) (μ₂.nonneg _)) (μ₃.nonneg _)
  sum_eq := condIndep_sum_eq_one μ₁ μ₂ μ₃ ψ₁ ψ₂ h1 h2

/-- Lemma 2.1: conditionally independent coupling minimizes relative entropy. -/
def claim_1 : Prop :=
  ∀ (X₁ X₂ X₃ : Type) [Fintype X₁] [Fintype X₂] [Fintype X₃]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq X₃]
    (μ₁ : FinProb X₁) (μ₂ : FinProb X₂) (μ₃ : FinProb X₃)
    (ν₁ : FinProb X₁) (ν₂ : FinProb X₂) (ν₃ : FinProb X₃)
    (ψ₁ : X₁ → X₃) (ψ₂ : X₂ → X₃)
    (hμ1 : IsMeasPres μ₁ μ₃ ψ₁) (hμ2 : IsMeasPres μ₂ μ₃ ψ₂)
    (hν1 : IsMeasPres ν₁ ν₃ ψ₁) (hν2 : IsMeasPres ν₂ ν₃ ψ₂),
    AbsCont μ₁ ν₁ → AbsCont μ₂ ν₂ →
    ∀ (μ : FinProb (Fiber ψ₁ ψ₂)),
      IsCoupling μ₁ μ₂ ψ₁ ψ₂ μ →
      relEntropy μ (condIndep ν₁ ν₂ ν₃ ψ₁ ψ₂ hν1 hν2) ≥
        relEntropy (condIndep μ₁ μ₂ μ₃ ψ₁ ψ₂ hμ1 hμ2) (condIndep ν₁ ν₂ ν₃ ψ₁ ψ₂ hν1 hν2)

-- ============================================================
-- Part 2: Graphs, homomorphism density, probability schemes
-- ============================================================

structure NonEmptyGraph where
  n : ℕ
  adj : SimpleGraph (Fin n)
  decAdj : DecidableRel adj.Adj
  nonempty_edge : ∃ u v : Fin n, adj.Adj u v

theorem nonEmptyGraph_pos (G : NonEmptyGraph) : 0 < G.n := by
  rcases G.nonempty_edge with ⟨u, _, _⟩
  exact Fin.pos u

def IsGraphHom {V W : Type} (H : SimpleGraph V) (G : SimpleGraph W) (φ : V → W) : Prop :=
  ∀ u v : V, H.Adj u v → G.Adj (φ u) (φ v)

noncomputable def edgeCard {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : ℕ :=
  (Finset.univ.filter (fun e : Finset V => ∃ u v : V, H.Adj u v ∧ e = {u, v})).card

noncomputable def homCount {V W : Type} [Fintype V] [Fintype W] [DecidableEq V]
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj] : ℕ :=
  (@Finset.filter (V → W) (fun φ : V → W => IsGraphHom H G φ) (Classical.decPred _) Finset.univ).card

noncomputable def homDensity {V W : Type} [Fintype V] [Fintype W] [DecidableEq V]
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj] : ℝ :=
  (homCount H G : ℝ) / ((Fintype.card W : ℝ) ^ (Fintype.card V))

noncomputable def edgeDensity {W : Type} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] : ℝ :=
  ((Finset.univ.filter (fun p : W × W => G.Adj p.1 p.2)).card : ℝ) /
    ((Fintype.card W : ℝ) ^ 2)

def SatisfiesSidorenko {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
    (∃ u v : W, G.Adj u v) →
    homDensity H G ≥ (edgeDensity G) ^ (edgeCard H)

noncomputable def unifDist (α : Type) [Fintype α] [Nonempty α] : FinProb α where
  p := fun _ => (1 : ℝ) / (Fintype.card α : ℝ)
  nonneg := fun _ => by positivity
  sum_eq := by
    have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hpos]

noncomputable def unifFuncDist (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (hm : 0 < m) :
    FinProb (V → Fin m) :=
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unifDist (V → Fin m)

noncomputable def unifEdge (G : NonEmptyGraph) : FinProb (Fin 2 → Fin G.n) := by
  letI := G.decAdj
  let S : Finset (Fin 2 → Fin G.n) := Finset.univ.filter (fun φ => G.adj.Adj (φ 0) (φ 1))
  have hS_ne : S.Nonempty := by
    rcases G.nonempty_edge with ⟨u, v, huv⟩
    refine ⟨fun i => if i = 0 then u else v, ?_⟩
    simp [S, huv]
  exact
    { p := fun φ => if φ ∈ S then (1 : ℝ) / (S.card : ℝ) else 0
      nonneg := fun φ => by split_ifs <;> positivity
      sum_eq := by
        rw [← Finset.sum_filter]
        have hflt : Finset.univ.filter (fun φ => φ ∈ S) = S := by ext x; simp
        rw [hflt, Finset.sum_const, nsmul_eq_mul]
        have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS_ne)
        field_simp [hpos] }

noncomputable def kappaDist (G : NonEmptyGraph) : FinProb (Fin G.n) :=
  pushDist (unifEdge G) (fun φ => φ 0)

noncomputable def De (G : NonEmptyGraph) : ℝ :=
  relEntropy (unifEdge G) (unifFuncDist (Fin 2) G.n (nonEmptyGraph_pos G))

noncomputable def Dv (G : NonEmptyGraph) : ℝ :=
  letI : Nonempty (Fin G.n) := ⟨⟨0, nonEmptyGraph_pos G⟩⟩
  relEntropy (kappaDist G) (unifDist (Fin G.n))

def singleEdgeGraph : SimpleGraph (Fin 2) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance instDecidableRelSingleEdge : DecidableRel singleEdgeGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v))

structure ProbScheme {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) where
  dist : ∀ G : NonEmptyGraph, FinProb (V → Fin G.n)
  supported : ∀ (G : NonEmptyGraph) (φ : V → Fin G.n),
    (dist G).p φ ≠ 0 → IsGraphHom H G.adj φ

noncomputable def vertexFactor {V S W : Type} [Fintype V] [Fintype S] [Fintype W]
    [DecidableEq V] [DecidableEq S] [DecidableEq W]
    (μ : FinProb (V → W)) (β : S → V) : FinProb (S → W) :=
  pushDist μ (fun φ => φ ∘ β)

def IsWitnessScheme {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (f : ProbScheme H) : Prop :=
  ∀ G : NonEmptyGraph,
    relEntropy (f.dist G) (unifFuncDist V G.n (nonEmptyGraph_pos G)) ≤
      (edgeCard H : ℝ) * De G

-- Pushout vertex set V₁ ⊔_{F} V₂ along injections φ₁ : F → V₁, φ₂ : F → V₂
abbrev GlueVert {V₁ V₂ F : Type} [Fintype F] [DecidableEq V₂]
    (φ₂ : F → V₂) : Type :=
  V₁ ⊕ {v : V₂ // v ∉ Finset.univ.image φ₂}

def glueInl {V₁ V₂ F : Type} [Fintype F] [DecidableEq V₂] (φ₂ : F → V₂) :
    V₁ → GlueVert (V₁ := V₁) φ₂ :=
  Sum.inl

noncomputable def glueInr {V₁ V₂ F : Type} [Fintype F] [DecidableEq V₂]
    (φ₁ : F → V₁) (φ₂ : F → V₂) : V₂ → GlueVert (V₁ := V₁) φ₂ :=
  fun v =>
    if h : v ∈ Finset.univ.image φ₂ then
      Sum.inl (φ₁ (Classical.choose (Finset.mem_image.mp h)))
    else
      Sum.inr ⟨v, h⟩

def gluedGraph {V₁ V₂ F : Type} [Fintype F] [DecidableEq V₁] [DecidableEq V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (φ₁ : F → V₁) (φ₂ : F → V₂) :
    SimpleGraph (GlueVert (V₁ := V₁) φ₂) where
  Adj x y :=
    x ≠ y ∧
    ((∃ u v : V₁, H₁.Adj u v ∧ glueInl φ₂ u = x ∧ glueInl φ₂ v = y) ∨
     (∃ u v : V₂, H₂.Adj u v ∧ glueInr φ₁ φ₂ u = x ∧ glueInr φ₁ φ₂ v = y))
  symm := ⟨fun x y h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩
    · exact Or.inl ⟨v, u, huv.symm, rfl, rfl⟩
    · exact Or.inr ⟨v, u, huv.symm, rfl, rfl⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def transportDist {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (μ : FinProb α) : FinProb β where
  p := fun b => μ.p (e.symm b)
  nonneg := fun b => μ.nonneg (e.symm b)
  sum_eq := by
    rw [Equiv.sum_comp e.symm μ.p]
    exact μ.sum_eq

private theorem glueInr_comp_eq {V₁ V₂ F : Type} [Fintype F] [DecidableEq V₂]
    (φ₁ : F → V₁) (φ₂ : F → V₂) (hφ₂ : Function.Injective φ₂) (x : F) :
    glueInr φ₁ φ₂ (φ₂ x) = glueInl φ₂ (φ₁ x) := by
  have hmem : φ₂ x ∈ Finset.univ.image φ₂ := Finset.mem_image_of_mem φ₂ (Finset.mem_univ x)
  simp only [glueInr, dif_pos hmem, glueInl]
  have hspec := Classical.choose_spec (Finset.mem_image.mp hmem)
  have heq : Classical.choose (Finset.mem_image.mp hmem) = x := hφ₂ hspec.2
  rw [heq]

private theorem glueInr_inj {V₁ V₂ F : Type} [Fintype F] [DecidableEq V₂]
    (φ₁ : F → V₁) (φ₂ : F → V₂) (hφ₁ : Function.Injective φ₁) :
    Function.Injective (glueInr φ₁ φ₂) := by
  intro u v huv
  by_cases hu : u ∈ Finset.univ.image φ₂ <;> by_cases hv : v ∈ Finset.univ.image φ₂
  · simp only [glueInr, dif_pos hu, dif_pos hv] at huv
    have h1 := hφ₁ (Sum.inl.inj huv)
    have hsu := (Classical.choose_spec (Finset.mem_image.mp hu)).2
    have hsv := (Classical.choose_spec (Finset.mem_image.mp hv)).2
    rw [← hsu, ← hsv, h1]
  · simp only [glueInr, dif_pos hu, dif_neg hv] at huv
    exact absurd huv Sum.inl_ne_inr
  · simp only [glueInr, dif_neg hu, dif_pos hv] at huv
    exact absurd huv Sum.inr_ne_inl
  · simp only [glueInr, dif_neg hu, dif_neg hv] at huv
    exact congrArg Subtype.val (Sum.inr.inj huv)

noncomputable def glueFuncEquiv {V₁ V₂ F W : Type} [Fintype F] [DecidableEq V₂]
    (φ₁ : F → V₁) (φ₂ : F → V₂) (hφ₂ : Function.Injective φ₂) :
    (GlueVert (V₁ := V₁) φ₂ → W) ≃
      Fiber (fun ψ₁ : V₁ → W => ψ₁ ∘ φ₁) (fun ψ₂ : V₂ → W => ψ₂ ∘ φ₂) where
  toFun := fun ψ =>
    ⟨(ψ ∘ glueInl φ₂, ψ ∘ glueInr φ₁ φ₂), by
      funext x
      simp only [Function.comp_apply, glueInr_comp_eq φ₁ φ₂ hφ₂ x]⟩
  invFun := fun q => fun v =>
    match v with
    | Sum.inl u => q.val.1 u
    | Sum.inr w => q.val.2 w.val
  left_inv := by
    intro ψ
    funext v
    cases v with
    | inl u => rfl
    | inr w =>
      dsimp only
      simp only [Function.comp_apply, glueInr, dif_neg w.property]
  right_inv := by
    intro ⟨⟨ψ₁, ψ₂⟩, hEq⟩
    apply Subtype.ext
    apply Prod.ext
    · funext u; rfl
    · funext v
      dsimp only [Function.comp_apply]
      by_cases hv : v ∈ Finset.univ.image φ₂
      · simp only [glueInr, dif_pos hv]
        have hspec := Classical.choose_spec (Finset.mem_image.mp hv)
        have hfun := congrFun hEq (Classical.choose (Finset.mem_image.mp hv))
        simpa only [Function.comp_apply, hspec.2] using hfun
      · simp only [glueInr, dif_neg hv]

noncomputable def coupleDist {V₁ V₂ F W : Type}
    [Fintype V₁] [Fintype V₂] [Fintype F] [Fintype W]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq F] [DecidableEq W]
    (μ₁ : FinProb (V₁ → W)) (μ₂ : FinProb (V₂ → W))
    (φ₁ : F → V₁) (φ₂ : F → V₂) (hφ₂ : Function.Injective φ₂)
    (hjoint : vertexFactor μ₁ φ₁ = vertexFactor μ₂ φ₂) :
    FinProb (GlueVert (V₁ := V₁) φ₂ → W) :=
  let μ₃ := vertexFactor μ₁ φ₁
  have h1 : IsMeasPres μ₁ μ₃ (fun ψ => ψ ∘ φ₁) := fun _ => rfl
  have h2 : IsMeasPres μ₂ μ₃ (fun ψ => ψ ∘ φ₂) := fun y => by
    have := congrArg (fun d : FinProb (F → W) => d.p y) hjoint
    exact this
  transportDist (glueFuncEquiv φ₁ φ₂ hφ₂).symm (condIndep μ₁ μ₂ μ₃ _ _ h1 h2)

noncomputable def coupleScheme {V₁ V₂ F : Type}
    [Fintype V₁] [Fintype V₂] [Fintype F]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq F]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (f₁ : ProbScheme H₁) (f₂ : ProbScheme H₂)
    (φ₁ : F → V₁) (φ₂ : F → V₂) (hφ₂ : Function.Injective φ₂)
    (hjoint : ∀ G : NonEmptyGraph, vertexFactor (f₁.dist G) φ₁ = vertexFactor (f₂.dist G) φ₂) :
    ProbScheme (gluedGraph H₁ H₂ φ₁ φ₂) where
  dist := fun G => coupleDist (f₁.dist G) (f₂.dist G) φ₁ φ₂ hφ₂ (hjoint G)
  supported := fun G ψ hne => by
    have hci : (condIndep (f₁.dist G) (f₂.dist G) (vertexFactor (f₁.dist G) φ₁)
        (fun χ => χ ∘ φ₁) (fun χ => χ ∘ φ₂) (fun _ => rfl)
        (fun y => congrArg (fun d => d.p y) (hjoint G))).p
        (glueFuncEquiv φ₁ φ₂ hφ₂ ψ) ≠ 0 := by
      simpa [coupleDist, transportDist] using hne
    have h1ne : (f₁.dist G).p (ψ ∘ glueInl φ₂) ≠ 0 := by
      intro h0
      apply hci
      dsimp only [condIndep, glueFuncEquiv]
      simp [h0]
    have h2ne : (f₂.dist G).p (ψ ∘ glueInr φ₁ φ₂) ≠ 0 := by
      intro h0
      apply hci
      dsimp only [condIndep, glueFuncEquiv]
      simp [h0]
    have hhom1 := f₁.supported G (ψ ∘ glueInl φ₂) h1ne
    have hhom2 := f₂.supported G (ψ ∘ glueInr φ₁ φ₂) h2ne
    intro x y hxy
    rcases hxy.2 with ⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩
    · exact hhom1 u v huv
    · exact hhom2 u v huv

noncomputable def edgeScheme : ProbScheme singleEdgeGraph where
  dist := fun G => unifEdge G
  supported := fun G φ hne => by
    letI := G.decAdj
    have hadj : G.adj.Adj (φ 0) (φ 1) := by
      by_contra hnot
      apply hne
      simp [unifEdge, hnot]
    intro u v huv
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl huv

def SchemeEquiv {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : V ≃ W) (f₁ : ProbScheme H₁) (f₂ : ProbScheme H₂) : Prop :=
  (∀ u v : V, H₁.Adj u v ↔ H₂.Adj (e u) (e v)) ∧
  (∀ G : NonEmptyGraph, f₂.dist G = transportDist (Equiv.arrowCongr e (Equiv.refl (Fin G.n))) (f₁.dist G))

def IsIndepSet {V : Type} (H : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v

def SpansForest {V : Type} (H : SimpleGraph V) (S : Set V) : Prop :=
  (H.induce S).IsAcyclic

inductive InA : ∀ {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V},
    ProbScheme H → Prop
| base {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (f : ProbScheme H) (e : Fin 2 ≃ V) (he : SchemeEquiv e edgeScheme f) : InA f
| couple {V₁ V₂ V : Type} [Fintype V₁] [Fintype V₂] [Fintype V]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} {H : SimpleGraph V}
    {f₁ : ProbScheme H₁} {f₂ : ProbScheme H₂} (hf₁ : InA f₁) (hf₂ : InA f₂)
    (k : ℕ) (β₁ : Fin k → V₁) (β₂ : Fin k → V₂)
    (hβ₁ : Function.Injective β₁) (hβ₂ : Function.Injective β₂)
    (hjoint : ∀ G : NonEmptyGraph, vertexFactor (f₁.dist G) β₁ = vertexFactor (f₂.dist G) β₂)
    (f : ProbScheme H) (e : GlueVert (V₁ := V₁) β₂ ≃ V)
    (he : SchemeEquiv e (coupleScheme f₁ f₂ β₁ β₂ hβ₂ hjoint) f) : InA f

inductive InA1 : ∀ {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V},
    ProbScheme H → Prop
| base {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (f : ProbScheme H) (e : Fin 2 ≃ V) (he : SchemeEquiv e edgeScheme f) : InA1 f
| couple {V₁ V₂ V : Type} [Fintype V₁] [Fintype V₂] [Fintype V]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} {H : SimpleGraph V}
    {f₁ : ProbScheme H₁} {f₂ : ProbScheme H₂} (hf₁ : InA1 f₁) (hf₂ : InA1 f₂)
    (k : ℕ) (β₁ : Fin k → V₁) (β₂ : Fin k → V₂)
    (hβ₁ : Function.Injective β₁) (hβ₂ : Function.Injective β₂)
    (hind₁ : IsIndepSet H₁ (Set.range β₁)) (hind₂ : IsIndepSet H₂ (Set.range β₂))
    (hjoint : ∀ G : NonEmptyGraph, vertexFactor (f₁.dist G) β₁ = vertexFactor (f₂.dist G) β₂)
    (f : ProbScheme H) (e : GlueVert (V₁ := V₁) β₂ ≃ V)
    (he : SchemeEquiv e (coupleScheme f₁ f₂ β₁ β₂ hβ₂ hjoint) f) : InA1 f

inductive InA2 : ∀ {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V},
    ProbScheme H → Prop
| base {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (f : ProbScheme H) (e : Fin 2 ≃ V) (he : SchemeEquiv e edgeScheme f) : InA2 f
| couple {V₁ V₂ V : Type} [Fintype V₁] [Fintype V₂] [Fintype V]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} {H : SimpleGraph V}
    {f₁ : ProbScheme H₁} {f₂ : ProbScheme H₂} (hf₁ : InA2 f₁) (hf₂ : InA2 f₂)
    (k : ℕ) (β₁ : Fin k → V₁) (β₂ : Fin k → V₂)
    (hβ₁ : Function.Injective β₁) (hβ₂ : Function.Injective β₂)
    (hfor₁ : SpansForest H₁ (Set.range β₁)) (hfor₂ : SpansForest H₂ (Set.range β₂))
    (hjoint : ∀ G : NonEmptyGraph, vertexFactor (f₁.dist G) β₁ = vertexFactor (f₂.dist G) β₂)
    (f : ProbScheme H) (e : GlueVert (V₁ := V₁) β₂ ≃ V)
    (he : SchemeEquiv e (coupleScheme f₁ f₂ β₁ β₂ hβ₂ hjoint) f) : InA2 f

def InS {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) : Prop :=
  ∃ f : ProbScheme H, InA f

def InS1 {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) : Prop :=
  ∃ f : ProbScheme H, InA1 f

def InS2 {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) : Prop :=
  ∃ f : ProbScheme H, InA2 f

/-- Proposition 3.1: every scheme in A_1 is a witness; every graph in S_1 satisfies Sidorenko. -/
def claim_2 : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (f : ProbScheme H), InA1 f → IsWitnessScheme f) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
    InS1 H → SatisfiesSidorenko H)

/-- Theorem 1: every scheme in A_2 is a witness; every graph in S_2 satisfies Sidorenko. -/
def claim_3 : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (f : ProbScheme H), InA2 f → IsWitnessScheme f) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
    InS2 H → SatisfiesSidorenko H)

/-- Lemma 3.1: entropy lower bound for a forest with edge marginals tau(e,G) and vertex marginals kappa. -/
def claim_4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
    H.IsAcyclic →
    ∀ (G : NonEmptyGraph) (μ : FinProb (V → Fin G.n)),
      (∀ φ : V → Fin G.n, μ.p φ ≠ 0 → IsGraphHom H G.adj φ) →
      (∀ u v : V, H.Adj u v →
        pushDist μ (fun φ (i : Fin 2) => if i = 0 then φ u else φ v) = unifEdge G) →
      (∀ v : V, pushDist μ (fun φ => φ v) = kappaDist G) →
      relEntropy μ (unifFuncDist V G.n (nonEmptyGraph_pos G)) ≥
        De G * (edgeCard H : ℝ) - Dv G * (2 * (edgeCard H : ℝ) - (Fintype.card V : ℝ))

-- ============================================================
-- Part 3: Set functions and Theorem 2 (General theorem)
-- ============================================================

def ind {V : Type} [DecidableEq V] (S : Finset V) : Finset V → ℝ :=
  fun T => if T = S then 1 else 0

def tVec {V : Type} [DecidableEq V] (A B : Finset V) : Finset V → ℝ :=
  ind (A ∪ B) - ind A - ind B + ind (A ∩ B)

def Wb {V : Type} [DecidableEq V] (b : Set (Finset V × Finset V)) :
    Submodule ℝ (Finset V → ℝ) :=
  Submodule.span ℝ {v : Finset V → ℝ | ∃ p ∈ b, v = tVec p.1 p.2}

def inQV {V : Type} [Fintype V] [DecidableEq V] (v : Finset V → ℝ) : Prop :=
  ∃ (c₀ : ℝ) (α : Finset V → Finset V → ℝ) (β : Finset V → ℝ),
    (∀ A B : Finset V, 0 ≤ α A B) ∧
    (∀ A : Finset V, 0 ≤ β A) ∧
    v = c₀ • ind (∅ : Finset V) +
        (∑ A : Finset V, ∑ B : Finset V, α A B • tVec A B) +
        (∑ A : Finset V, β A • ind A)

noncomputable def inducedEdges {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) : Finset (Finset V) :=
  Finset.univ.filter (fun e : Finset V => ∃ u ∈ A, ∃ v ∈ A, H.Adj u v ∧ e = {u, v})

noncomputable def inducedDeg {V : Type} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) (v : V) : ℕ :=
  (A.filter (fun w => H.Adj v w)).card

noncomputable def sH {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) : Finset V → ℝ :=
  - ind A + ∑ e ∈ inducedEdges H A, ind e

noncomputable def hH {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) : Finset V → ℝ :=
  - ind X + (∑ e ∈ inducedEdges H X, ind e) -
    ∑ v ∈ X, ((inducedDeg H X v : ℝ) - 1) • ind {v}

def resSub {V W : Type} (S : Finset V) (φ : V → W) : {v : V // v ∈ S} → W :=
  fun v => φ v.val

noncomputable def subMarginal {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (μ : FinProb (V → W)) (S : Finset V) : FinProb ({v : V // v ∈ S} → W) :=
  pushDist μ (resSub S)

def CondIndepPairDist {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (μ : FinProb (V → W)) (A B : Finset V) : Prop :=
  ∀ φ : {v : V // v ∈ A ∪ B} → W,
    (subMarginal μ (A ∪ B)).p φ *
      (subMarginal μ (A ∩ B)).p (fun v => φ ⟨v.val, Finset.mem_union_left B (Finset.mem_inter.mp v.property).1⟩) =
    (subMarginal μ A).p (fun v => φ ⟨v.val, Finset.mem_union_left B v.property⟩) *
      (subMarginal μ B).p (fun v => φ ⟨v.val, Finset.mem_union_right A v.property⟩)

def CI {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (f : ProbScheme H) : Set (Finset V × Finset V) :=
  {p | ∀ G : NonEmptyGraph, CondIndepPairDist (f.dist G) p.1 p.2}

def IS {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (f : ProbScheme H) : Set (Finset V × Finset V) :=
  {p | ∃ e : {v : V // v ∈ p.1} ≃ {v : V // v ∈ p.2},
    ∀ G : NonEmptyGraph,
      subMarginal (f.dist G) p.2 =
        transportDist (Equiv.arrowCongr e (Equiv.refl (Fin G.n))) (subMarginal (f.dist G) p.1)}

def Cf {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (f : ProbScheme H) : Submodule ℝ (Finset V → ℝ) :=
  Wb (CI f)

def If {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (f : ProbScheme H) : Submodule ℝ (Finset V → ℝ) :=
  Submodule.span ℝ {v : Finset V → ℝ | ∃ p ∈ IS f, v = ind p.1 - ind p.2}

/-- Theorem 2: general linear-algebraic criterion for Sidorenko's conjecture. -/
def claim_5 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (f : ProbScheme H), InA f →
    ∀ A : Finset V,
      (∃ c ∈ Cf f, ∃ w ∈ If f, ∃ q : Finset V → ℝ, inQV q ∧ sH H A = c + w + q) →
      SatisfiesSidorenko (H.induce (A : Set V))

-- ============================================================
-- Part 4: b-hypergraphs, reflection complexes, thick graphs
-- ============================================================

structure BHypergraph (V : Type) [Fintype V] [DecidableEq V] where
  edges : Finset (Finset V)
  rel : Finset (Finset V × Finset V)
  rel_symm : ∀ p ∈ rel, (p.2, p.1) ∈ rel

def subBHypergraph {V : Type} [Fintype V] [DecidableEq V]
    (M : BHypergraph V) (W : Finset V) : BHypergraph {v : V // v ∈ W} where
  edges := (M.edges.filter (fun L => L ⊆ W)).image (fun L =>
    Finset.univ.filter (fun v : {v : V // v ∈ W} => v.val ∈ L))
  rel := (M.rel.filter (fun p => p.1 ⊆ W ∧ p.2 ⊆ W)).image (fun p =>
    (Finset.univ.filter (fun v : {v : V // v ∈ W} => v.val ∈ p.1),
     Finset.univ.filter (fun v : {v : V // v ∈ W} => v.val ∈ p.2)))
  rel_symm := by
    intro q hq
    simp only [Finset.mem_image, Finset.mem_filter] at hq ⊢
    rcases hq with ⟨⟨a, b⟩, ⟨hab, ha, hb⟩, rfl⟩
    exact ⟨(b, a), ⟨M.rel_symm (a, b) hab, hb, ha⟩, rfl⟩

noncomputable def glueStar {V₁ V₂ F : Type}
    [Fintype V₁] [Fintype V₂] [Fintype F]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq F]
    (M₁ : BHypergraph V₁) (M₂ : BHypergraph V₂)
    (φ₁ : F → V₁) (φ₂ : F → V₂) :
    BHypergraph (GlueVert (V₁ := V₁) φ₂) :=
  let τ₁ := glueInl (V₁ := V₁) φ₂
  let τ₂ := glueInr φ₁ φ₂
  let E_first : Finset (Finset (GlueVert (V₁ := V₁) φ₂)) :=
    M₁.edges.image (Finset.image τ₁) ∪ M₂.edges.image (Finset.image τ₂)
  let E_second : Finset (Finset (GlueVert (V₁ := V₁) φ₂)) :=
    ((M₁.edges.filter (fun K₁ => Finset.univ.image φ₁ ⊆ K₁)) ×ˢ
     (M₂.edges.filter (fun K₂ => Finset.univ.image φ₂ ⊆ K₂))).image
      (fun p => p.1.image τ₁ ∪ p.2.image τ₂)
  let B_first : Finset (Finset (GlueVert (V₁ := V₁) φ₂) × Finset (GlueVert (V₁ := V₁) φ₂)) :=
    M₁.rel.image (fun p => (p.1.image τ₁, p.2.image τ₁)) ∪
    M₂.rel.image (fun p => (p.1.image τ₂, p.2.image τ₂))
  let B_second_dir : Finset (Finset (GlueVert (V₁ := V₁) φ₂) × Finset (GlueVert (V₁ := V₁) φ₂)) :=
    ((M₁.edges.filter (fun K₁ => Finset.univ.image φ₁ ⊆ K₁)) ×ˢ
     (M₂.edges.filter (fun K₂ => Finset.univ.image φ₂ ⊆ K₂))).image
      (fun p => (p.1.image τ₁, p.2.image τ₂))
  let B_second : Finset (Finset (GlueVert (V₁ := V₁) φ₂) × Finset (GlueVert (V₁ := V₁) φ₂)) :=
    B_second_dir ∪ B_second_dir.image Prod.swap
  { edges := E_first ∪ E_second
    rel := B_first ∪ B_second
    rel_symm := by
      intro q hq
      simp only [Finset.mem_union, B_first, B_second, Finset.mem_image] at hq ⊢
      rcases hq with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | (hq | ⟨p, hp, rfl⟩)
      · exact Or.inl (Or.inl ⟨(p.2, p.1), M₁.rel_symm p hp, rfl⟩)
      · exact Or.inl (Or.inr ⟨(p.2, p.1), M₂.rel_symm p hp, rfl⟩)
      · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)
      · exact Or.inr (Or.inl (by simpa [Prod.swap] using hp)) }

noncomputable def rOp {V : Type} [Fintype V] [DecidableEq V]
    (M : BHypergraph V) (L X : Finset V) (hXL : X ⊆ L) :
    BHypergraph (GlueVert (V₁ := V) (fun x : {v : V // v ∈ X} => (⟨x.val, hXL x.property⟩ : {v : V // v ∈ L}))) :=
  glueStar M (subBHypergraph M L)
    (fun x : {v : V // v ∈ X} => x.val)
    (fun x : {v : V // v ∈ X} => ⟨x.val, hXL x.property⟩)

def BHypergraphIso {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (M : BHypergraph V) (N : BHypergraph W) : Prop :=
  ∃ e : V ≃ W,
    M.edges.image (Finset.image e) = N.edges ∧
    M.rel.image (fun p => (p.1.image e, p.2.image e)) = N.rel

def trivialKReflComplex (k : ℕ) : BHypergraph (Fin k) where
  edges := {Finset.univ}
  rel := ∅
  rel_symm := by intro _ h; exact False.elim (Finset.notMem_empty _ h)

def trivialReflComplex : BHypergraph (Fin 2) :=
  trivialKReflComplex 2

inductive IsKReflComplex (k : ℕ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V], BHypergraph V → Prop
| trivial {V : Type} [Fintype V] [DecidableEq V] (M : BHypergraph V)
    (hiso : BHypergraphIso (trivialKReflComplex k) M) : IsKReflComplex k M
| step {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {M : BHypergraph V} (hM : IsKReflComplex k M)
    (L : Finset V) (hL : L ∈ M.edges) (X : Finset V) (hXL : X ⊆ L)
    (N : BHypergraph W) (hiso : BHypergraphIso (rOp M L X hXL) N) :
    IsKReflComplex k N

def IsReflComplex {V : Type} [Fintype V] [DecidableEq V] (M : BHypergraph V) : Prop :=
  IsKReflComplex 2 M

def IsKReducible (k : ℕ) {V : Type} [Fintype V] [DecidableEq V] (M : BHypergraph V) : Prop :=
  Finset.univ ∈ M.edges ∧
  ∀ T ∈ M.edges, k < T.card →
    ∃ A₁ ∈ M.edges, ∃ A₂ ∈ M.edges,
      T = A₁ ∪ A₂ ∧ max A₁.card A₂.card < T.card ∧ (A₁, A₂) ∈ M.rel

def frameEdges {V : Type} [Fintype V] [DecidableEq V] (M : BHypergraph V) : Finset (Finset V) :=
  M.edges.filter (fun K => K.card = 2)

def frameGraph {V : Type} [Fintype V] [DecidableEq V] (M : BHypergraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ({u, v} : Finset V) ∈ M.edges
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelFrameGraph {V : Type} [Fintype V] [DecidableEq V] (M : BHypergraph V) :
    DecidableRel (frameGraph M).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ({u, v} : Finset V) ∈ M.edges))

def IsThick {V : Type} [Fintype V] [DecidableEq V] (M : BHypergraph V) : Prop :=
  ∃ w ∈ Wb (M.rel : Set (Finset V × Finset V)), ∃ q : Finset V → ℝ,
    inQV q ∧ hH (frameGraph M) Finset.univ = w + q

def IsThickGraph {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) : Prop :=
  ∃ M : BHypergraph V, IsReflComplex M ∧ IsThick M ∧ frameGraph M = H

inductive InClassC : ∀ {V : Type} [Fintype V] [DecidableEq V], BHypergraph V → Prop
| trivial {V : Type} [Fintype V] [DecidableEq V] (M : BHypergraph V)
    (hiso : BHypergraphIso trivialReflComplex M) : InClassC M
| step {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {M : BHypergraph V} (hM : InClassC M)
    (L : Finset V) (hL : L ∈ M.edges) (X : Finset V) (hXL : X ⊆ L)
    (hfor : SpansForest (frameGraph M) (X : Set V))
    (N : BHypergraph W) (hiso : BHypergraphIso (rOp M L X hXL) N) :
    InClassC N

def InClassR {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) : Prop :=
  ∃ M : BHypergraph V, InClassC M ∧ frameGraph M = H

/-- Lemma 5.1: every reflection complex is 2-reducible. -/
def claim_6 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : BHypergraph V),
    IsReflComplex M → IsKReducible 2 M

/-- Lemma 5.2: frame of r_{L,X}(M) equals union of frames of M and sub-b-hypergraph on L. -/
def claim_7 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : BHypergraph V),
    IsReflComplex M →
    ∀ (L : Finset V) (_hL : L ∈ M.edges) (X : Finset V) (hXL : X ⊆ L),
      let φ₁ : {v : V // v ∈ X} → V := fun x => x.val
      let φ₂ : {v : V // v ∈ X} → {v : V // v ∈ L} := fun x => ⟨x.val, hXL x.property⟩
      frameEdges (rOp M L X hXL) =
        (frameEdges M).image (Finset.image (glueInl (V₁ := V) φ₂)) ∪
        (frameEdges (subBHypergraph M L)).image (Finset.image (glueInr φ₁ φ₂))

/-- Theorem 3: thick graphs satisfy Sidorenko's conjecture. -/
def claim_8 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
    IsThickGraph H → SatisfiesSidorenko H

/-- Lemma 6.1 (as printed): inclusion-exclusion for h_H without no-crossing-edges hypothesis. -/
def claim_9 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A₁ A₂ : Finset V),
    hH H (A₁ ∪ A₂) = hH H A₁ + hH H A₂ - hH H (A₁ ∩ A₂) - tVec A₁ A₂

/-- Lemma 6.2: for every forest H = (V, E), -h_H(V) ∈ Q_V. -/
def claim_10 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
    H.IsAcyclic → inQV (- hH H Finset.univ)

/-- Lemma 6.3 (as printed): glueStar of two thick b-hypergraphs along an isomorphic forest is thick. -/
def claim_11 : Prop :=
  ∀ (V₁ V₂ F : Type) [Fintype V₁] [Fintype V₂] [Fintype F]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq F]
    (M₁ : BHypergraph V₁) (M₂ : BHypergraph V₂)
    (φ₁ : F → V₁) (φ₂ : F → V₂),
    IsThick M₁ → IsThick M₂ →
    Function.Injective φ₁ → Function.Injective φ₂ →
    (∀ x y : F, (frameGraph M₁).Adj (φ₁ x) (φ₁ y) ↔ (frameGraph M₂).Adj (φ₂ x) (φ₂ y)) →
    SpansForest (frameGraph M₁) (Set.range φ₁) →
    IsThick (glueStar M₁ M₂ φ₁ φ₂)

/-- Theorem 4: every edge in M ∈ C spans a thick b-hypergraph; in particular M is thick. -/
def claim_12 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : BHypergraph V),
    InClassC M →
    (∀ K ∈ M.edges, IsThick (subBHypergraph M K)) ∧ IsThick M

/-- Corollary 6.1: every graph in R is thick. -/
def claim_13 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V),
    InClassR H → IsThickGraph H

-- Subdivision construction (Section 7)
def IsBipartition {V : Type} (H : SimpleGraph V) (m : V → Fin 2) : Prop :=
  ∀ u v : V, H.Adj u v → m u ≠ m v

abbrev SubdivVert {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    (H₂ : SimpleGraph V₂) (m : V₂ → Fin 2) (J₁ J₂ : Finset V₁) : Type :=
  (Σ v : V₂, {x : V₁ // x ∈ if m v = 0 then J₁ else J₂}) ⊕
  ({p : V₂ × V₂ // H₂.Adj p.1 p.2 ∧ m p.1 = 0 ∧ m p.2 = 1} × {x : V₁ // x ∉ J₁ ∧ x ∉ J₂})

def subdivEdgeEmbed {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    (H₂ : SimpleGraph V₂) (m : V₂ → Fin 2) (J₁ J₂ : Finset V₁)
    (e : {p : V₂ × V₂ // H₂.Adj p.1 p.2 ∧ m p.1 = 0 ∧ m p.2 = 1}) (x : V₁) :
    SubdivVert H₂ m J₁ J₂ :=
  if h1 : x ∈ J₁ then
    Sum.inl ⟨e.val.1, ⟨x, by rw [if_pos e.property.2.1]; exact h1⟩⟩
  else if h2 : x ∈ J₂ then
    Sum.inl ⟨e.val.2, ⟨x, by rw [if_neg (by rw [e.property.2.2]; decide)]; exact h2⟩⟩
  else
    Sum.inr (e, ⟨x, ⟨h1, h2⟩⟩)

def subdivisionGraph {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (m : V₂ → Fin 2) (J₁ J₂ : Finset V₁) :
    SimpleGraph (SubdivVert H₂ m J₁ J₂) where
  Adj u w :=
    u ≠ w ∧
    ∃ e : {p : V₂ × V₂ // H₂.Adj p.1 p.2 ∧ m p.1 = 0 ∧ m p.2 = 1},
      ∃ x y : V₁, H₁.Adj x y ∧
        subdivEdgeEmbed H₂ m J₁ J₂ e x = u ∧ subdivEdgeEmbed H₂ m J₁ J₂ e y = w
  symm := ⟨fun u w h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨e, x, y, hxy, rfl, rfl⟩
    exact ⟨e, y, x, hxy.symm, rfl, rfl⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Theorem 5: {H_1, J_1, J_2}-subdivision of a thick graph H_2 is thick when J_1, J_2 are disjoint forests. -/
def claim_14 : Prop :=
  ∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₂.Adj] (m : V₂ → Fin 2)
    (J₁ J₂ : Finset V₁),
    IsThickGraph H₁ → IsThickGraph H₂ →
    IsBipartition H₂ m →
    Disjoint J₁ J₂ →
    SpansForest H₁ (J₁ : Set V₁) →
    SpansForest H₁ (J₂ : Set V₁) →
    IsThickGraph (subdivisionGraph H₁ H₂ m J₁ J₂)

/-- Corollary 7.1: Cartesian product H_1 □ H_2 of a tree H_1 and a thick graph H_2 is thick. -/
def claim_15 : Prop :=
  ∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂),
    H₁.IsTree → IsThickGraph H₂ → IsThickGraph (SimpleGraph.boxProd H₁ H₂)

def IsUnifEdgeOn {V : Type} [Fintype V] [DecidableEq V]
    (G : NonEmptyGraph) (μ : FinProb (V → Fin G.n)) (A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
    pushDist μ (fun φ (i : Fin 2) => if i = 0 then φ u else φ v) = unifEdge G

/-- Lemma 8.1 (as printed): uniqueness of distribution on a 2-reducible b-hypergraph. -/
def claim_16 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : BHypergraph V),
    IsKReducible 2 M →
    ∀ (G : NonEmptyGraph) (μ₁ μ₂ : FinProb (V → Fin G.n)),
      (∀ A₁ ∈ M.edges, ∀ A₂ ∈ M.edges, (A₁, A₂) ∈ M.rel → CondIndepPairDist μ₁ A₁ A₂) →
      (∀ A ∈ M.edges, A.card = 2 → IsUnifEdgeOn G μ₁ A) →
      (∀ A₁ ∈ M.edges, ∀ A₂ ∈ M.edges, (A₁, A₂) ∈ M.rel → CondIndepPairDist μ₂ A₁ A₂) →
      (∀ A ∈ M.edges, A.card = 2 → IsUnifEdgeOn G μ₂ A) →
      μ₁ = μ₂

noncomputable def restrictScheme {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (f : ProbScheme H) (A : Finset V) :
    ProbScheme (H.induce (A : Set V)) where
  dist := fun G => subMarginal (f.dist G) A
  supported := fun G ψ hne => by
    have hex : ∃ φ : V → Fin G.n, resSub A φ = ψ ∧ (f.dist G).p φ ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hne
      dsimp only [subMarginal, pushDist]
      exact Finset.sum_eq_zero (fun φ hφ => hall φ (Finset.mem_filter.mp hφ).2)
    rcases hex with ⟨φ, rfl, hφne⟩
    have hhom := f.supported G φ hφne
    intro u v huv
    exact hhom u.val v.val huv

/-- Theorem 6: unique coupling structure associated to a reflection complex N. -/
def claim_17 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (N : BHypergraph V),
    IsReflComplex N →
    (∃! f : ProbScheme (frameGraph N),
      InA f ∧
      (∀ (G : NonEmptyGraph) (u v : V), (frameGraph N).Adj u v →
        pushDist (f.dist G) (fun φ (i : Fin 2) => if i = 0 then φ u else φ v) = unifEdge G) ∧
      (∀ p ∈ N.rel, p ∈ CI f)) ∧
    (∀ f : ProbScheme (frameGraph N),
      InA f →
      (∀ (G : NonEmptyGraph) (u v : V), (frameGraph N).Adj u v →
        pushDist (f.dist G) (fun φ (i : Fin 2) => if i = 0 then φ u else φ v) = unifEdge G) →
      (∀ p ∈ N.rel, p ∈ CI f) →
      ∀ A ∈ N.edges, InA (restrictScheme f A))

/-- Corollary 8.1: frames of reflection complexes are coupling frames. -/
def claim_18 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (N : BHypergraph V),
    IsReflComplex N → InS (frameGraph N)

-- ============================================================
-- Part 5: Section 9 — k-uniform hypergraphs (Theorems 7 and 8)
-- ============================================================

structure KHypergraph (k : ℕ) (V : Type) [Fintype V] [DecidableEq V] where
  edges : Finset (Finset V)
  unif : ∀ e ∈ edges, e.card = k

def kFrame {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (M : BHypergraph V) : KHypergraph k V where
  edges := M.edges.filter (fun K => K.card = k)
  unif := fun _ h => (Finset.mem_filter.mp h).2

def sHyper {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (H : KHypergraph k V) (A : Finset V) : Finset V → ℝ :=
  - ind A + ∑ e ∈ H.edges.filter (fun e => e ⊆ A), ind e

def IsWeaklyThickK (k : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (M : BHypergraph V) : Prop :=
  ∃ w ∈ Wb (M.rel : Set (Finset V × Finset V)), ∃ q : Finset V → ℝ,
    inQV q ∧ sHyper (kFrame (k := k) M) Finset.univ = w + q

def IsWeaklyThickKHyper (k : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (H : KHypergraph k V) : Prop :=
  ∃ M : BHypergraph V, IsKReflComplex k M ∧ IsWeaklyThickK k M ∧ kFrame M = H

def IsHyperHom {k : ℕ} {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : KHypergraph k V) (G : KHypergraph k W) (φ : V → W) : Prop :=
  ∀ e ∈ H.edges, e.image φ ∈ G.edges

noncomputable def hyperHomDensity {k : ℕ} {V W : Type}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : KHypergraph k V) (G : KHypergraph k W) : ℝ :=
  ((@Finset.filter (V → W) (fun φ : V → W => IsHyperHom H G φ)
    (Classical.decPred _) Finset.univ).card : ℝ) /
    ((Fintype.card W : ℝ) ^ (Fintype.card V))

noncomputable def kEdgeDensity {k : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (G : KHypergraph k W) : ℝ :=
  ((Finset.univ.filter (fun φ : Fin k → W =>
    Finset.univ.image φ ∈ G.edges)).card : ℝ) / ((Fintype.card W : ℝ) ^ k)

def SatisfiesHyperSidorenko {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (H : KHypergraph k V) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : KHypergraph k W),
    G.edges.Nonempty →
    hyperHomDensity H G ≥ (kEdgeDensity G) ^ H.edges.card

def InClassZk {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (H : KHypergraph k V) (X : Finset V) : Prop :=
  ∀ e₁ ∈ H.edges, e₁ ⊆ X → ∀ e₂ ∈ H.edges, e₂ ⊆ X → e₁ ≠ e₂ → Disjoint e₁ e₂

inductive InClassCk (k : ℕ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V], BHypergraph V → Prop
| trivial {V : Type} [Fintype V] [DecidableEq V] (M : BHypergraph V)
    (hiso : BHypergraphIso (trivialKReflComplex k) M) : InClassCk k M
| step {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {M : BHypergraph V} (hM : InClassCk k M)
    (L : Finset V) (hL : L ∈ M.edges) (X : Finset V) (hXL : X ⊆ L)
    (hzk : InClassZk (kFrame (k := k) M) X)
    (N : BHypergraph W) (hiso : BHypergraphIso (rOp M L X hXL) N) :
    InClassCk k N

def InClassRk (k : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (H : KHypergraph k V) : Prop :=
  ∃ M : BHypergraph V, InClassCk k M ∧ kFrame M = H

/-- Theorem 7: every weakly thick k-uniform hypergraph satisfies Sidorenko's conjecture. -/
def claim_19 : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V] (H : KHypergraph k V),
    IsWeaklyThickKHyper k H → SatisfiesHyperSidorenko H

/-- Theorem 8: hypergraphs in R_k are weakly thick and satisfy Sidorenko's conjecture. -/
def claim_20 : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V] (H : KHypergraph k V),
    InClassRk k H → IsWeaklyThickKHyper k H ∧ SatisfiesHyperSidorenko H

-- ============================================================
-- Part 6: Line 349 Lead — tree-arrangeable graphs and even cycles
-- ============================================================

inductive IsTreeArrangeableBip :
    ∀ {V : Type} [Fintype V] [DecidableEq V],
      SimpleGraph V → Finset V → Finset V → Prop
| singleEdge {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (A B : Finset V)
    (a b : V) (hab : a ≠ b) (hA : A = {a}) (hB : B = {b})
    (hV : ∀ v : V, v = a ∨ v = b)
    (hAdj : ∀ u w : V, H.Adj u w ↔ (u = a ∧ w = b) ∨ (u = b ∧ w = a)) :
    IsTreeArrangeableBip H A B
| addSecond {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (A B : Finset V)
    (w : V) (hw : w ∈ B) (a : V) (ha : a ∈ A)
    (hNw : ∀ u : V, H.Adj w u ↔ u = a)
    (hprev : IsTreeArrangeableBip (H.induce {v : V | v ≠ w})
      (Finset.univ.filter (fun v : {v : V // v ≠ w} => v.val ∈ A))
      (Finset.univ.filter (fun v : {v : V // v ≠ w} => v.val ∈ B))) :
    IsTreeArrangeableBip H A B
| addFirst {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (A B : Finset V)
    (u : V) (hu : u ∈ A) (v : V) (hv : v ∈ A) (huv : u ≠ v)
    (hNu : ∀ w : V, H.Adj u w → H.Adj v w)
    (hprev : IsTreeArrangeableBip (H.induce {x : V | x ≠ u})
      (Finset.univ.filter (fun x : {x : V // x ≠ u} => x.val ∈ A))
      (Finset.univ.filter (fun x : {x : V // x ≠ u} => x.val ∈ B))) :
    IsTreeArrangeableBip H A B

def IsTreeArrangeable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) : Prop :=
  ∃ A B : Finset V, IsTreeArrangeableBip H A B

def evenCycleGraph (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj u v := (u.val + 1) % (2 * k) = v.val ∨ (v.val + 1) % (2 * k) = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    have hlt := u.isLt
    have hne : (u.val + 1) % (2 * k) ≠ u.val := by
      by_cases h1 : u.val + 1 < 2 * k
      · rw [Nat.mod_eq_of_lt h1]; omega
      · have h2 : u.val + 1 = 2 * k := by omega
        rw [h2, Nat.mod_self]; omega
    exact h.elim hne hne⟩

instance instDecidableRelEvenCycle (k : ℕ) : DecidableRel (evenCycleGraph k).Adj :=
  fun u v => inferInstanceAs (Decidable ((u.val + 1) % (2 * k) = v.val ∨ (v.val + 1) % (2 * k) = u.val))

/-- Section 3, line 349 (lead): even cycles are tree-arrangeable. -/
def claim_21 : Prop :=
  ∀ k : ℕ, 2 ≤ k → IsTreeArrangeable (evenCycleGraph k)


-- ============================================================
-- Part 7: Proofs and Refutations (Wave 1)
-- ============================================================

private theorem relEntropy_nonneg {α : Type} [Fintype α]
    (μ ν : FinProb α) (hac : AbsCont μ ν) :
    0 ≤ relEntropy μ ν := by
  unfold relEntropy
  have hterm : ∀ x : α,
      μ.p x - ν.p x ≤
        if μ.p x = 0 then 0 else (Real.log (μ.p x) - Real.log (ν.p x)) * μ.p x := by
    intro x
    by_cases hμ : μ.p x = 0
    · rw [if_pos hμ, hμ, zero_sub]
      linarith [ν.nonneg x]
    · rw [if_neg hμ]
      have hμ_pos : 0 < μ.p x := lt_of_le_of_ne (μ.nonneg x) (Ne.symm hμ)
      have hν_ne : ν.p x ≠ 0 := fun h0 => hμ (hac x h0)
      have hν_pos : 0 < ν.p x := lt_of_le_of_ne (ν.nonneg x) (Ne.symm hν_ne)
      have hlog : Real.log (ν.p x / μ.p x) ≤ ν.p x / μ.p x - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hν_pos hμ_pos)
      rw [Real.log_div (ne_of_gt hν_pos) (ne_of_gt hμ_pos)] at hlog
      have hmul := mul_le_mul_of_nonneg_right hlog (le_of_lt hμ_pos)
      have hdiv : (ν.p x / μ.p x - 1) * μ.p x = ν.p x - μ.p x := by
        field_simp [hμ]
      rw [hdiv] at hmul
      linarith
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hterm x)
  rw [Finset.sum_sub_distrib, μ.sum_eq, ν.sum_eq, sub_self] at hsum
  exact hsum

private theorem isMeasPres_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {μ : FinProb α} {ν : FinProb β} {ψ : α → β} (h : IsMeasPres μ ν ψ) (x : α) :
    μ.p x ≤ ν.p (ψ x) := by
  rw [h (ψ x)]
  exact Finset.single_le_sum (fun y _ => μ.nonneg y) (by simp)

private theorem isMeasPres_absCont {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {μ : FinProb α} {ν : FinProb β} {ψ : α → β} (h : IsMeasPres μ ν ψ)
    {x : α} (hx : ν.p (ψ x) = 0) : μ.p x = 0 := by
  have hle := isMeasPres_le h x
  linarith [μ.nonneg x]

private theorem isMeasPres_absCont_target {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {μ₁ ν₁ : FinProb α} {μ₂ ν₂ : FinProb β} {ψ : α → β}
    (hμ : IsMeasPres μ₁ μ₂ ψ) (hν : IsMeasPres ν₁ ν₂ ψ) (hac : AbsCont μ₁ ν₁) :
    AbsCont μ₂ ν₂ := by
  intro y hy
  rw [hμ y]
  refine Finset.sum_eq_zero (fun x hx => ?_)
  have hψ : ψ x = y := (Finset.mem_filter.mp hx).2
  apply hac x
  exact isMeasPres_absCont hν (hψ.symm ▸ hy)

private theorem condIndep_isCoupling {X₁ X₂ X₃ : Type}
    [Fintype X₁] [Fintype X₂] [Fintype X₃]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq X₃]
    (μ₁ : FinProb X₁) (μ₂ : FinProb X₂) (μ₃ : FinProb X₃)
    (ψ₁ : X₁ → X₃) (ψ₂ : X₂ → X₃)
    (h1 : IsMeasPres μ₁ μ₃ ψ₁) (h2 : IsMeasPres μ₂ μ₃ ψ₂) :
    IsCoupling μ₁ μ₂ ψ₁ ψ₂ (condIndep μ₁ μ₂ μ₃ ψ₁ ψ₂ h1 h2) := by
  constructor
  · intro x₁
    dsimp only [condIndep]
    have hbij :
        ∑ q ∈ Finset.univ.filter (fun q : Fiber ψ₁ ψ₂ => q.val.1 = x₁),
          (if μ₃.p (ψ₁ q.val.1) = 0 then 0
           else μ₁.p q.val.1 * μ₂.p q.val.2 / μ₃.p (ψ₁ q.val.1)) =
        ∑ x₂ ∈ Finset.univ.filter (fun x₂ : X₂ => ψ₂ x₂ = ψ₁ x₁),
          (if μ₃.p (ψ₁ x₁) = 0 then 0 else μ₁.p x₁ * μ₂.p x₂ / μ₃.p (ψ₁ x₁)) := by
      refine Finset.sum_bij (fun q _ => q.val.2) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rw [← hq]; exact q.property.symm
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
        exact Subtype.ext (Prod.ext (hq₁.trans hq₂.symm) heq)
      · intro x₂ hx₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₂
        exact ⟨⟨(x₁, x₂), hx₂.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rw [hq]
    rw [hbij]
    by_cases hz : μ₃.p (ψ₁ x₁) = 0
    · simp only [if_pos hz, Finset.sum_const_zero]
      exact isMeasPres_absCont h1 hz
    · simp only [if_neg hz]
      have hfac :
          ∑ x₂ ∈ Finset.univ.filter (fun x₂ : X₂ => ψ₂ x₂ = ψ₁ x₁),
            μ₁.p x₁ * μ₂.p x₂ / μ₃.p (ψ₁ x₁) =
          μ₁.p x₁ * (∑ x₂ ∈ Finset.univ.filter (fun x₂ : X₂ => ψ₂ x₂ = ψ₁ x₁), μ₂.p x₂) /
            μ₃.p (ψ₁ x₁) := by
        rw [Finset.mul_sum, Finset.sum_div]
      rw [hfac, ← h2 (ψ₁ x₁), mul_div_cancel_right₀ _ hz]
  · intro x₂
    dsimp only [condIndep]
    have hbij :
        ∑ q ∈ Finset.univ.filter (fun q : Fiber ψ₁ ψ₂ => q.val.2 = x₂),
          (if μ₃.p (ψ₁ q.val.1) = 0 then 0
           else μ₁.p q.val.1 * μ₂.p q.val.2 / μ₃.p (ψ₁ q.val.1)) =
        ∑ x₁ ∈ Finset.univ.filter (fun x₁ : X₁ => ψ₁ x₁ = ψ₂ x₂),
          (if μ₃.p (ψ₂ x₂) = 0 then 0 else μ₁.p x₁ * μ₂.p x₂ / μ₃.p (ψ₂ x₂)) := by
      refine Finset.sum_bij (fun q _ => q.val.1) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rw [← hq]; exact q.property
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
        exact Subtype.ext (Prod.ext heq (hq₁.trans hq₂.symm))
      · intro x₁ hx₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁
        exact ⟨⟨(x₁, x₂), hx₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rw [q.property, hq]
    rw [hbij]
    by_cases hz : μ₃.p (ψ₂ x₂) = 0
    · simp only [if_pos hz, Finset.sum_const_zero]
      exact isMeasPres_absCont h2 hz
    · simp only [if_neg hz]
      have hfac :
          ∑ x₁ ∈ Finset.univ.filter (fun x₁ : X₁ => ψ₁ x₁ = ψ₂ x₂),
            μ₁.p x₁ * μ₂.p x₂ / μ₃.p (ψ₂ x₂) =
          (∑ x₁ ∈ Finset.univ.filter (fun x₁ : X₁ => ψ₁ x₁ = ψ₂ x₂), μ₁.p x₁) *
            μ₂.p x₂ / μ₃.p (ψ₂ x₂) := by
        rw [Finset.sum_mul, Finset.sum_div]
      rw [hfac, ← h1 (ψ₂ x₂), mul_div_cancel_left₀ _ hz]

private theorem sum_weighted_pullback {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {μ : FinProb α} {ν : FinProb β} {ψ : α → β} (h : IsMeasPres μ ν ψ) (g : β → ℝ) :
    ∑ x : α, g (ψ x) * μ.p x = ∑ y : β, g y * ν.p y := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := ψ) (t := Finset.univ) (s := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hEq : ∑ x ∈ Finset.univ.filter (fun x => ψ x = y), g (ψ x) * μ.p x =
      ∑ x ∈ Finset.univ.filter (fun x => ψ x = y), g y * μ.p x :=
    Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
  rw [hEq, ← Finset.mul_sum, ← h y]

private theorem coupling_measPres_third {X₁ X₂ X₃ : Type}
    [Fintype X₁] [Fintype X₂] [Fintype X₃]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq X₃]
    {μ₁ : FinProb X₁} {μ₂ : FinProb X₂} {μ₃ : FinProb X₃}
    {ψ₁ : X₁ → X₃} {ψ₂ : X₂ → X₃}
    (h1 : IsMeasPres μ₁ μ₃ ψ₁) {μ : FinProb (Fiber ψ₁ ψ₂)}
    (hc : IsCoupling μ₁ μ₂ ψ₁ ψ₂ μ) :
    IsMeasPres μ μ₃ (fun q => ψ₁ q.val.1) := by
  intro z
  rw [h1 z]
  have hsum :
      ∑ x₁ ∈ Finset.univ.filter (fun x₁ : X₁ => ψ₁ x₁ = z), μ₁.p x₁ =
      ∑ x₁ ∈ Finset.univ.filter (fun x₁ : X₁ => ψ₁ x₁ = z),
        ∑ q ∈ Finset.univ.filter (fun q : Fiber ψ₁ ψ₂ => q.val.1 = x₁), μ.p q :=
    Finset.sum_congr rfl (fun x₁ _ => hc.1 x₁)
  rw [hsum]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x₁, hx₁, rfl⟩; exact hx₁
    · intro hq; exact ⟨q.val.1, hq, rfl⟩
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hqa hqb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hqa hqb
    exact hab (hqa.symm.trans hqb)

private theorem relEntropy_condIndep_inex {X₁ X₂ X₃ : Type}
    [Fintype X₁] [Fintype X₂] [Fintype X₃]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq X₃]
    (μ₁ : FinProb X₁) (μ₂ : FinProb X₂) (μ₃ : FinProb X₃)
    (ν₁ : FinProb X₁) (ν₂ : FinProb X₂) (ν₃ : FinProb X₃)
    (ψ₁ : X₁ → X₃) (ψ₂ : X₂ → X₃)
    (hμ1 : IsMeasPres μ₁ μ₃ ψ₁) (hμ2 : IsMeasPres μ₂ μ₃ ψ₂)
    (hν1 : IsMeasPres ν₁ ν₃ ψ₁) (hν2 : IsMeasPres ν₂ ν₃ ψ₂)
    (hac1 : AbsCont μ₁ ν₁) (hac2 : AbsCont μ₂ ν₂) :
    relEntropy (condIndep μ₁ μ₂ μ₃ ψ₁ ψ₂ hμ1 hμ2) (condIndep ν₁ ν₂ ν₃ ψ₁ ψ₂ hν1 hν2) =
      relEntropy μ₁ ν₁ + relEntropy μ₂ ν₂ - relEntropy μ₃ ν₃ := by
  let μ₄ := condIndep μ₁ μ₂ μ₃ ψ₁ ψ₂ hμ1 hμ2
  let ν₄ := condIndep ν₁ ν₂ ν₃ ψ₁ ψ₂ hν1 hν2
  have hcμ := condIndep_isCoupling μ₁ μ₂ μ₃ ψ₁ ψ₂ hμ1 hμ2
  have hμ3 := coupling_measPres_third hμ1 hcμ
  have hac3 : AbsCont μ₃ ν₃ := isMeasPres_absCont_target hμ1 hν1 hac1
  have hterm : ∀ q : Fiber ψ₁ ψ₂,
      (if μ₄.p q = 0 then 0 else (Real.log (μ₄.p q) - Real.log (ν₄.p q)) * μ₄.p q) =
      (if μ₁.p q.val.1 = 0 then 0 else Real.log (μ₁.p q.val.1) - Real.log (ν₁.p q.val.1)) * μ₄.p q +
      (if μ₂.p q.val.2 = 0 then 0 else Real.log (μ₂.p q.val.2) - Real.log (ν₂.p q.val.2)) * μ₄.p q -
      (if μ₃.p (ψ₁ q.val.1) = 0 then 0
       else Real.log (μ₃.p (ψ₁ q.val.1)) - Real.log (ν₃.p (ψ₁ q.val.1))) * μ₄.p q := by
    intro q
    by_cases hq : μ₄.p q = 0
    · simp [hq]
    · rw [if_neg hq]
      have h3ne : μ₃.p (ψ₁ q.val.1) ≠ 0 := by
        intro h0; apply hq; simp [μ₄, condIndep, h0]
      have h1ne : μ₁.p q.val.1 ≠ 0 := by
        intro h0; apply hq; simp [μ₄, condIndep, h3ne, h0]
      have h2ne : μ₂.p q.val.2 ≠ 0 := by
        intro h0; apply hq; simp [μ₄, condIndep, h3ne, h0]
      have hn1ne : ν₁.p q.val.1 ≠ 0 := fun h0 => h1ne (hac1 _ h0)
      have hn2ne : ν₂.p q.val.2 ≠ 0 := fun h0 => h2ne (hac2 _ h0)
      have hn3ne : ν₃.p (ψ₁ q.val.1) ≠ 0 := fun h0 => h3ne (hac3 _ h0)
      rw [if_neg h1ne, if_neg h2ne, if_neg h3ne]
      have hμ4_eq : μ₄.p q = μ₁.p q.val.1 * μ₂.p q.val.2 / μ₃.p (ψ₁ q.val.1) := by
        simp [μ₄, condIndep, h3ne]
      have hν4_eq : ν₄.p q = ν₁.p q.val.1 * ν₂.p q.val.2 / ν₃.p (ψ₁ q.val.1) := by
        simp [ν₄, condIndep, hn3ne]
      rw [hμ4_eq, hν4_eq,
        Real.log_div (mul_ne_zero h1ne h2ne) h3ne,
        Real.log_mul h1ne h2ne,
        Real.log_div (mul_ne_zero hn1ne hn2ne) hn3ne,
        Real.log_mul hn1ne hn2ne]
      rw [← hμ4_eq]
      ring
  unfold relEntropy
  change (∑ q : Fiber ψ₁ ψ₂, if μ₄.p q = 0 then 0 else (Real.log (μ₄.p q) - Real.log (ν₄.p q)) * μ₄.p q) = _
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 := sum_weighted_pullback hcμ.1 (fun x₁ => if μ₁.p x₁ = 0 then 0 else Real.log (μ₁.p x₁) - Real.log (ν₁.p x₁))
  have h2 := sum_weighted_pullback hcμ.2 (fun x₂ => if μ₂.p x₂ = 0 then 0 else Real.log (μ₂.p x₂) - Real.log (ν₂.p x₂))
  have h3 := sum_weighted_pullback hμ3 (fun z => if μ₃.p z = 0 then 0 else Real.log (μ₃.p z) - Real.log (ν₃.p z))
  change (∑ x : Fiber ψ₁ ψ₂, (if μ₁.p x.val.1 = 0 then 0 else Real.log (μ₁.p x.val.1) - Real.log (ν₁.p x.val.1)) * μ₄.p x) = _ at h1
  change (∑ x : Fiber ψ₁ ψ₂, (if μ₂.p x.val.2 = 0 then 0 else Real.log (μ₂.p x.val.2) - Real.log (ν₂.p x.val.2)) * μ₄.p x) = _ at h2
  change (∑ x : Fiber ψ₁ ψ₂, (if μ₃.p (ψ₁ x.val.1) = 0 then 0 else Real.log (μ₃.p (ψ₁ x.val.1)) - Real.log (ν₃.p (ψ₁ x.val.1))) * μ₄.p x) = _ at h3
  rw [h1, h2, h3]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp)
    · refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp)
  · refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp)

theorem prove_claim_1 : claim_1 := by
  intro X₁ X₂ X₃ _ _ _ _ _ _ μ₁ μ₂ μ₃ ν₁ ν₂ ν₃ ψ₁ ψ₂ hμ1 hμ2 hν1 hν2 hac1 hac2 μ hc
  let μ₄ := condIndep μ₁ μ₂ μ₃ ψ₁ ψ₂ hμ1 hμ2
  let ν₄ := condIndep ν₁ ν₂ ν₃ ψ₁ ψ₂ hν1 hν2
  have hcμ4 := condIndep_isCoupling μ₁ μ₂ μ₃ ψ₁ ψ₂ hμ1 hμ2
  have hμ_third := coupling_measPres_third hμ1 hc
  have hμ4_third := coupling_measPres_third hμ1 hcμ4
  have hac3 : AbsCont μ₃ ν₃ := isMeasPres_absCont_target hμ1 hν1 hac1
  have hac_μ_μ4 : AbsCont μ μ₄ := by
    intro q hq4
    by_cases h3 : μ₃.p (ψ₁ q.val.1) = 0
    · exact isMeasPres_absCont hμ_third h3
    · have hprod : μ₁.p q.val.1 * μ₂.p q.val.2 = 0 := by
        dsimp only [μ₄, condIndep] at hq4
        rw [if_neg h3, div_eq_zero_iff] at hq4
        exact hq4.resolve_right h3
      rcases mul_eq_zero.mp hprod with h1 | h2
      · exact isMeasPres_absCont hc.1 h1
      · exact isMeasPres_absCont hc.2 h2
  have hdiff : relEntropy μ ν₄ - relEntropy μ₄ ν₄ = relEntropy μ μ₄ := by
    have hsum_ratio : ∀ (ρ : FinProb (Fiber ψ₁ ψ₂)),
        IsCoupling μ₁ μ₂ ψ₁ ψ₂ ρ →
        (∑ q : Fiber ψ₁ ψ₂, if ρ.p q = 0 then 0 else (Real.log (μ₄.p q) - Real.log (ν₄.p q)) * ρ.p q) =
        relEntropy μ₁ ν₁ + relEntropy μ₂ ν₂ - relEntropy μ₃ ν₃ := by
      intro ρ hcρ
      have hρ3 := coupling_measPres_third hμ1 hcρ
      have hterm : ∀ q : Fiber ψ₁ ψ₂,
          (if ρ.p q = 0 then 0 else (Real.log (μ₄.p q) - Real.log (ν₄.p q)) * ρ.p q) =
          (if μ₁.p q.val.1 = 0 then 0 else Real.log (μ₁.p q.val.1) - Real.log (ν₁.p q.val.1)) * ρ.p q +
          (if μ₂.p q.val.2 = 0 then 0 else Real.log (μ₂.p q.val.2) - Real.log (ν₂.p q.val.2)) * ρ.p q -
          (if μ₃.p (ψ₁ q.val.1) = 0 then 0
           else Real.log (μ₃.p (ψ₁ q.val.1)) - Real.log (ν₃.p (ψ₁ q.val.1))) * ρ.p q := by
        intro q
        by_cases hq : ρ.p q = 0
        · simp [hq]
        · rw [if_neg hq]
          have h1ne : μ₁.p q.val.1 ≠ 0 := fun h0 => hq (isMeasPres_absCont hcρ.1 h0)
          have h2ne : μ₂.p q.val.2 ≠ 0 := fun h0 => hq (isMeasPres_absCont hcρ.2 h0)
          have h3ne : μ₃.p (ψ₁ q.val.1) ≠ 0 := fun h0 => hq (isMeasPres_absCont hρ3 h0)
          have hn1ne : ν₁.p q.val.1 ≠ 0 := fun h0 => h1ne (hac1 _ h0)
          have hn2ne : ν₂.p q.val.2 ≠ 0 := fun h0 => h2ne (hac2 _ h0)
          have hn3ne : ν₃.p (ψ₁ q.val.1) ≠ 0 := fun h0 => h3ne (hac3 _ h0)
          rw [if_neg h1ne, if_neg h2ne, if_neg h3ne]
          have hμ4_eq : μ₄.p q = μ₁.p q.val.1 * μ₂.p q.val.2 / μ₃.p (ψ₁ q.val.1) := by
            simp [μ₄, condIndep, h3ne]
          have hν4_eq : ν₄.p q = ν₁.p q.val.1 * ν₂.p q.val.2 / ν₃.p (ψ₁ q.val.1) := by
            simp [ν₄, condIndep, hn3ne]
          rw [hμ4_eq, hν4_eq,
            Real.log_div (mul_ne_zero h1ne h2ne) h3ne,
            Real.log_mul h1ne h2ne,
            Real.log_div (mul_ne_zero hn1ne hn2ne) hn3ne,
            Real.log_mul hn1ne hn2ne]
          ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        sum_weighted_pullback hcρ.1 (fun x₁ => if μ₁.p x₁ = 0 then 0 else Real.log (μ₁.p x₁) - Real.log (ν₁.p x₁)),
        sum_weighted_pullback hcρ.2 (fun x₂ => if μ₂.p x₂ = 0 then 0 else Real.log (μ₂.p x₂) - Real.log (ν₂.p x₂)),
        sum_weighted_pullback hρ3 (fun z => if μ₃.p z = 0 then 0 else Real.log (μ₃.p z) - Real.log (ν₃.p z))]
      unfold relEntropy
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp)
        · refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp)
      · refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp)
    have hsplit : relEntropy μ ν₄ = relEntropy μ μ₄ +
        ∑ q : Fiber ψ₁ ψ₂, if μ.p q = 0 then 0 else (Real.log (μ₄.p q) - Real.log (ν₄.p q)) * μ.p q := by
      unfold relEntropy
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      by_cases hq : μ.p q = 0
      · simp [hq]
      · simp only [if_neg hq]; ring
    rw [hsplit, hsum_ratio μ hc, relEntropy_condIndep_inex μ₁ μ₂ μ₃ ν₁ ν₂ ν₃ ψ₁ ψ₂ hμ1 hμ2 hν1 hν2 hac1 hac2]
    ring
  have hnn : 0 ≤ relEntropy μ μ₄ := relEntropy_nonneg μ μ₄ hac_μ_μ4
  linarith

-- ============================================================
-- Wave 1: Lemmas 5.1, 5.2, 6.1 (refuted), 6.2, 6.3 (refuted),
--         Theorem 4, Corollary 6.1, Lemma 8.1 (refuted), Line 349 (refuted)
-- ============================================================

private theorem isKReflComplex_basic {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {M : BHypergraph V} (hM : IsKReflComplex k M) :
    Finset.univ ∈ M.edges ∧ ∀ K ∈ M.edges, k ≤ K.card := by
  induction hM with
  | trivial M hiso =>
    rcases hiso with ⟨e, hE, _⟩
    rw [← hE]
    constructor
    · simp only [trivialKReflComplex, Finset.image_singleton, Finset.mem_singleton]
      ext w
      simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
      exact ⟨e.symm w, e.apply_symm_apply w⟩
    · intro K hK
      simp only [trivialKReflComplex, Finset.image_singleton, Finset.mem_singleton] at hK
      subst hK
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  | @step V₀ W₀ _ _ _ _ M₀ hM L hL X hXL N hiso ih =>
    rcases hiso with ⟨e, hE, _⟩
    let φ₁ : {v : V₀ // v ∈ X} → V₀ := fun x => x.val
    let φ₂ : {v : V₀ // v ∈ X} → {v : V₀ // v ∈ L} := fun x => ⟨x.val, hXL x.property⟩
    have hφ₁ : Function.Injective φ₁ := fun a b h => Subtype.ext h
    have hφ₂ : Function.Injective φ₂ := fun a b h => Subtype.ext (congrArg (Subtype.val : {v : V₀ // v ∈ L} → V₀) h)
    have hτ₁ : Function.Injective (glueInl (V₁ := V₀) φ₂) := Sum.inl_injective
    have hτ₂ : Function.Injective (glueInr φ₁ φ₂) := glueInr_inj φ₁ φ₂ hφ₁
    have hsub_univ : Finset.univ ∈ (subBHypergraph M₀ L).edges := by
      simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter]
      refine ⟨L, ⟨hL, Finset.Subset.refl L⟩, ?_⟩
      ext ⟨v, hv⟩
      simp [hv]
    have hrop_univ : Finset.univ ∈ (rOp M₀ L X hXL).edges := by
      unfold rOp glueStar
      simp only [Finset.mem_union]
      right
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter]
      refine ⟨(Finset.univ, Finset.univ),
        ⟨⟨ih.1, Finset.subset_univ _⟩, ⟨hsub_univ, Finset.subset_univ _⟩⟩, ?_⟩
      ext w
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      cases w with
      | inl v => exact Or.inl ⟨v, rfl⟩
      | inr v =>
        refine Or.inr ⟨v.val, ?_⟩
        simp only [glueInr, dif_neg v.property]
    have hrop_card : ∀ K ∈ (rOp M₀ L X hXL).edges, k ≤ K.card := by
      intro K hK
      unfold rOp glueStar at hK
      simp only [subBHypergraph, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hK
      rcases hK with (⟨K₁, hK₁, rfl⟩ | ⟨K₂, ⟨K', ⟨hK', hK'L⟩, rfl⟩, rfl⟩) | ⟨⟨K₁, K₂⟩, ⟨⟨hK₁, _⟩, ⟨_, _⟩⟩, rfl⟩
      · rw [Finset.card_image_of_injective _ hτ₁]
        exact ih.2 K₁ hK₁
      · rw [Finset.card_image_of_injective _ hτ₂]
        have hbij : (Finset.univ.filter (fun v : {v : V₀ // v ∈ L} => v.val ∈ K')).card = K'.card := by
          apply Finset.card_bij (fun v _ => v.val)
          · intro v hv; exact (Finset.mem_filter.mp hv).2
          · intro a _ b _ h; exact Subtype.ext h
          · intro v hv; exact ⟨⟨v, hK'L hv⟩, by simp [hv], rfl⟩
        rw [hbij]
        exact ih.2 K' hK'
      · have hle : (K₁.image (glueInl (V₁ := V₀) φ₂)).card ≤
            (K₁.image (glueInl (V₁ := V₀) φ₂) ∪ K₂.image (glueInr φ₁ φ₂)).card :=
          Finset.card_le_card Finset.subset_union_left
        rw [Finset.card_image_of_injective _ hτ₁] at hle
        exact le_trans (ih.2 K₁ hK₁) hle
    rw [← hE]
    constructor
    · simp only [Finset.mem_image]
      refine ⟨Finset.univ, hrop_univ, ?_⟩
      ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨e.symm w, e.apply_symm_apply w⟩
    · intro K hK
      simp only [Finset.mem_image] at hK
      rcases hK with ⟨K₀, hK₀, rfl⟩
      rw [Finset.card_image_of_injective _ e.injective]
      exact hrop_card K₀ hK₀

private theorem isKReducible_of_iso {k : ℕ} {V W : Type}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {M : BHypergraph V} {N : BHypergraph W}
    (hiso : BHypergraphIso M N) (hM : IsKReducible k M) :
    IsKReducible k N := by
  rcases hiso with ⟨e, hE, hB⟩
  unfold IsKReducible
  rw [← hE, ← hB]
  constructor
  · simp only [Finset.mem_image]
    refine ⟨Finset.univ, hM.1, ?_⟩
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨e.symm w, e.apply_symm_apply w⟩
  · intro T hT hcard
    simp only [Finset.mem_image] at hT
    rcases hT with ⟨T₀, hT₀, rfl⟩
    rw [Finset.card_image_of_injective _ e.injective] at hcard
    rcases hM.2 T₀ hT₀ hcard with ⟨A₁, hA₁, A₂, hA₂, hEq, hmax, hrel⟩
    refine ⟨A₁.image e, Finset.mem_image_of_mem _ hA₁,
      A₂.image e, Finset.mem_image_of_mem _ hA₂, ?_, ?_, ?_⟩
    · rw [← Finset.image_union, hEq]
    · simp only [Finset.card_image_of_injective _ e.injective]
      exact hmax
    · exact Finset.mem_image.mpr ⟨(A₁, A₂), hrel, rfl⟩

private theorem isKReducible_isKReflComplex {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {M : BHypergraph V} (hM : IsKReflComplex k M) : IsKReducible k M := by
  induction hM with
  | trivial M hiso =>
    apply isKReducible_of_iso hiso
    refine ⟨Finset.mem_singleton_self _, ?_⟩
    intro T hT hcard
    rw [Finset.mem_singleton.mp hT, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  | @step V₀ W₀ _ _ _ _ M₀ hM L hL X hXL N hiso ih =>
    apply isKReducible_of_iso hiso
    let φ₁ : {v : V₀ // v ∈ X} → V₀ := fun x => x.val
    let φ₂ : {v : V₀ // v ∈ X} → {v : V₀ // v ∈ L} := fun x => ⟨x.val, hXL x.property⟩
    have hφ₁ : Function.Injective φ₁ := fun a b h => Subtype.ext h
    have hτ₁ : Function.Injective (glueInl (V₁ := V₀) φ₂) := Sum.inl_injective
    have hτ₂ : Function.Injective (glueInr φ₁ φ₂) := glueInr_inj φ₁ φ₂ hφ₁
    have hbasic := isKReflComplex_basic (IsKReflComplex.step hM L hL X hXL (rOp M₀ L X hXL)
      ⟨Equiv.refl _, by ext K; simp, by ext p; simp⟩)
    refine ⟨hbasic.1, ?_⟩
    have hfirst1 : ∀ K₁ ∈ M₀.edges, k < (K₁.image (glueInl (V₁ := V₀) φ₂)).card →
        ∃ A₁ ∈ (rOp M₀ L X hXL).edges, ∃ A₂ ∈ (rOp M₀ L X hXL).edges,
          K₁.image (glueInl (V₁ := V₀) φ₂) = A₁ ∪ A₂ ∧
          max A₁.card A₂.card < (K₁.image (glueInl (V₁ := V₀) φ₂)).card ∧
          (A₁, A₂) ∈ (rOp M₀ L X hXL).rel := by
      intro K₁ hK₁ hcard
      rw [Finset.card_image_of_injective _ hτ₁] at hcard
      rcases ih.2 K₁ hK₁ hcard with ⟨A₁, hA₁, A₂, hA₂, hEq, hmax, hrel⟩
      refine ⟨A₁.image (glueInl φ₂), ?_, A₂.image (glueInl φ₂), ?_, ?_, ?_, ?_⟩
      · unfold rOp glueStar; simp only [Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inl ⟨A₁, hA₁, rfl⟩)
      · unfold rOp glueStar; simp only [Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inl ⟨A₂, hA₂, rfl⟩)
      · rw [← Finset.image_union, hEq]
      · simp only [Finset.card_image_of_injective _ hτ₁]; exact hmax
      · unfold rOp glueStar; simp only [Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inl ⟨(A₁, A₂), hrel, rfl⟩)
    have hfirst2 : ∀ K₂ ∈ (subBHypergraph M₀ L).edges, k < (K₂.image (glueInr φ₁ φ₂)).card →
        ∃ A₁ ∈ (rOp M₀ L X hXL).edges, ∃ A₂ ∈ (rOp M₀ L X hXL).edges,
          K₂.image (glueInr φ₁ φ₂) = A₁ ∪ A₂ ∧
          max A₁.card A₂.card < (K₂.image (glueInr φ₁ φ₂)).card ∧
          (A₁, A₂) ∈ (rOp M₀ L X hXL).rel := by
      intro K₂ hK₂ hcard
      rw [Finset.card_image_of_injective _ hτ₂] at hcard
      simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter] at hK₂
      rcases hK₂ with ⟨K', ⟨hK', hK'L⟩, rfl⟩
      have hcard' : (Finset.univ.filter (fun v : {v : V₀ // v ∈ L} => v.val ∈ K')).card = K'.card := by
        apply Finset.card_bij (fun v _ => v.val)
        · intro v hv; exact (Finset.mem_filter.mp hv).2
        · intro a _ b _ h; exact Subtype.ext h
        · intro v hv; exact ⟨⟨v, hK'L hv⟩, by simp [hv], rfl⟩
      rw [hcard'] at hcard
      rcases ih.2 K' hK' hcard with ⟨A₁, hA₁, A₂, hA₂, hEq, hmax, hrel⟩
      have hA₁L : A₁ ⊆ L := Finset.Subset.trans (hEq ▸ Finset.subset_union_left) hK'L
      have hA₂L : A₂ ⊆ L := Finset.Subset.trans (hEq ▸ Finset.subset_union_right) hK'L
      let B₁ : Finset {v : V₀ // v ∈ L} := Finset.univ.filter (fun v => v.val ∈ A₁)
      let B₂ : Finset {v : V₀ // v ∈ L} := Finset.univ.filter (fun v => v.val ∈ A₂)
      have hB₁_mem : B₁ ∈ (subBHypergraph M₀ L).edges := by
        simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter]
        exact ⟨A₁, ⟨hA₁, hA₁L⟩, rfl⟩
      have hB₂_mem : B₂ ∈ (subBHypergraph M₀ L).edges := by
        simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter]
        exact ⟨A₂, ⟨hA₂, hA₂L⟩, rfl⟩
      have hB₁_card : B₁.card = A₁.card := by
        apply Finset.card_bij (fun v _ => v.val)
        · intro v hv; exact (Finset.mem_filter.mp hv).2
        · intro a _ b _ h; exact Subtype.ext h
        · intro v hv; exact ⟨⟨v, hA₁L hv⟩, by simp [B₁, hv], rfl⟩
      have hB₂_card : B₂.card = A₂.card := by
        apply Finset.card_bij (fun v _ => v.val)
        · intro v hv; exact (Finset.mem_filter.mp hv).2
        · intro a _ b _ h; exact Subtype.ext h
        · intro v hv; exact ⟨⟨v, hA₂L hv⟩, by simp [B₂, hv], rfl⟩
      have hBun : Finset.univ.filter (fun v : {v : V₀ // v ∈ L} => v.val ∈ K') = B₁ ∪ B₂ := by
        ext ⟨v, hv⟩; simp [B₁, B₂, hEq]
      refine ⟨B₁.image (glueInr φ₁ φ₂), ?_, B₂.image (glueInr φ₁ φ₂), ?_, ?_, ?_, ?_⟩
      · unfold rOp glueStar; simp only [Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inr ⟨B₁, hB₁_mem, rfl⟩)
      · unfold rOp glueStar; simp only [Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inr ⟨B₂, hB₂_mem, rfl⟩)
      · rw [← Finset.image_union, ← hBun]
      · simp only [Finset.card_image_of_injective _ hτ₂, hB₁_card, hB₂_card, hcard']
        exact hmax
      · unfold rOp glueStar; simp only [Finset.mem_union, Finset.mem_image]
        refine Or.inl (Or.inr ⟨(B₁, B₂), ?_, rfl⟩)
        simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter]
        exact ⟨(A₁, A₂), ⟨hrel, hA₁L, hA₂L⟩, rfl⟩
    intro T hT hcard
    unfold rOp glueStar at hT
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hT
    rcases hT with (⟨K₁, hK₁, rfl⟩ | ⟨K₂, hK₂, rfl⟩) | ⟨⟨K₁, K₂⟩, ⟨⟨hK₁, hXK₁⟩, ⟨hK₂, hXK₂⟩⟩, rfl⟩
    · exact hfirst1 K₁ hK₁ hcard
    · exact hfirst2 K₂ hK₂ hcard
    · by_cases hsub1 : K₂.image (glueInr φ₁ φ₂) ⊆ K₁.image (glueInl (V₁ := V₀) φ₂)
      · have hEq : K₁.image (glueInl (V₁ := V₀) φ₂) ∪ K₂.image (glueInr φ₁ φ₂) =
            K₁.image (glueInl (V₁ := V₀) φ₂) := Finset.union_eq_left.mpr hsub1
        rw [hEq] at hcard ⊢
        exact hfirst1 K₁ hK₁ hcard
      · by_cases hsub2 : K₁.image (glueInl (V₁ := V₀) φ₂) ⊆ K₂.image (glueInr φ₁ φ₂)
        · have hEq : K₁.image (glueInl (V₁ := V₀) φ₂) ∪ K₂.image (glueInr φ₁ φ₂) =
              K₂.image (glueInr φ₁ φ₂) := Finset.union_eq_right.mpr hsub2
          rw [hEq] at hcard ⊢
          exact hfirst2 K₂ hK₂ hcard
        · refine ⟨K₁.image (glueInl (V₁ := V₀) φ₂), ?_, K₂.image (glueInr φ₁ φ₂), ?_, rfl, ?_, ?_⟩
          · unfold rOp glueStar; simp only [Finset.mem_union, Finset.mem_image]
            exact Or.inl (Or.inl ⟨K₁, hK₁, rfl⟩)
          · unfold rOp glueStar; simp only [Finset.mem_union, Finset.mem_image]
            exact Or.inl (Or.inr ⟨K₂, hK₂, rfl⟩)
          · have hlt1 : (K₁.image (glueInl (V₁ := V₀) φ₂)).card <
                (K₁.image (glueInl (V₁ := V₀) φ₂) ∪ K₂.image (glueInr φ₁ φ₂)).card := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              exact ⟨Finset.subset_union_left, fun h => hsub1 (h ▸ Finset.subset_union_right)⟩
            have hlt2 : (K₂.image (glueInr φ₁ φ₂)).card <
                (K₁.image (glueInl (V₁ := V₀) φ₂) ∪ K₂.image (glueInr φ₁ φ₂)).card := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              exact ⟨Finset.subset_union_right, fun h => hsub2 (h ▸ Finset.subset_union_left)⟩
            exact max_lt hlt1 hlt2
          · unfold rOp glueStar; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product,
              Finset.mem_filter]
            exact Or.inr (Or.inl ⟨(K₁, K₂), ⟨⟨hK₁, hXK₁⟩, ⟨hK₂, hXK₂⟩⟩, rfl⟩)

theorem prove_claim_6 : claim_6 := by
  intro V _ _ M hM
  exact isKReducible_isKReflComplex hM

theorem prove_claim_7 : claim_7 := by
  intro V _ _ M hM L _hL X hXL
  dsimp only
  let φ₁ : {v : V // v ∈ X} → V := fun x => x.val
  let φ₂ : {v : V // v ∈ X} → {v : V // v ∈ L} := fun x => ⟨x.val, hXL x.property⟩
  have hφ₁ : Function.Injective φ₁ := fun a b h => Subtype.ext h
  have hτ₁ : Function.Injective (glueInl (V₁ := V) φ₂) := Sum.inl_injective
  have hτ₂ : Function.Injective (glueInr φ₁ φ₂) := glueInr_inj φ₁ φ₂ hφ₁
  have hge2 := (isKReflComplex_basic hM).2
  ext T
  simp only [frameEdges, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hT, hcard⟩
    unfold rOp glueStar at hT
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hT
    rcases hT with (⟨K₁, hK₁, rfl⟩ | ⟨K₂, hK₂, rfl⟩) | ⟨⟨K₁, K₂⟩, ⟨⟨hK₁, _⟩, ⟨_, _⟩⟩, rfl⟩
    · left
      rw [Finset.card_image_of_injective _ hτ₁] at hcard
      exact ⟨K₁, ⟨hK₁, hcard⟩, rfl⟩
    · right
      rw [Finset.card_image_of_injective _ hτ₂] at hcard
      exact ⟨K₂, ⟨hK₂, hcard⟩, rfl⟩
    · left
      have hle : (K₁.image (glueInl (V₁ := V) φ₂)).card ≤
          (K₁.image (glueInl (V₁ := V) φ₂) ∪ K₂.image (glueInr φ₁ φ₂)).card :=
        Finset.card_le_card Finset.subset_union_left
      have hK₁_ge : 2 ≤ (K₁.image (glueInl (V₁ := V) φ₂)).card := by
        rw [Finset.card_image_of_injective _ hτ₁]; exact hge2 K₁ hK₁
      have hcard_eq : (K₁.image (glueInl (V₁ := V) φ₂)).card =
          (K₁.image (glueInl (V₁ := V) φ₂) ∪ K₂.image (glueInr φ₁ φ₂)).card :=
        le_antisymm hle (hcard.symm ▸ hK₁_ge)
      have hEq : K₁.image (glueInl (V₁ := V) φ₂) =
          K₁.image (glueInl (V₁ := V) φ₂) ∪ K₂.image (glueInr φ₁ φ₂) :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (le_of_eq hcard_eq.symm)
      refine ⟨K₁, ⟨hK₁, ?_⟩, hEq⟩
      rw [← Finset.card_image_of_injective K₁ hτ₁, hEq]
      exact hcard
  · rintro (⟨K₁, ⟨hK₁, hcard⟩, rfl⟩ | ⟨K₂, ⟨hK₂, hcard⟩, rfl⟩)
    · refine ⟨?_, by rw [Finset.card_image_of_injective _ hτ₁]; exact hcard⟩
      unfold rOp glueStar; simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl ⟨K₁, hK₁, rfl⟩)
    · refine ⟨?_, by rw [Finset.card_image_of_injective _ hτ₂]; exact hcard⟩
      unfold rOp glueStar; simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨K₂, hK₂, rfl⟩)

-- Refutation of Lemma 6.1 (missing no-crossing-edges hypothesis)
theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  have hspec := h (Fin 2) singleEdgeGraph {0} {1}
  have heval := congrFun hspec ({0, 1} : Finset (Fin 2))
  have hun : ({0} : Finset (Fin 2)) ∪ {1} = {0, 1} := rfl
  have hinter : ({0} : Finset (Fin 2)) ∩ {1} = ∅ := by decide
  rw [hun, hinter] at heval
  have hE01 : inducedEdges singleEdgeGraph ({0, 1} : Finset (Fin 2)) = {{0, 1}} := by
    ext e
    simp only [inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_insert, singleEdgeGraph]
    constructor
    · rintro ⟨u, hu, v, hv, huv, rfl⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · rfl
      · exact Finset.pair_comm 1 0
      · exact absurd rfl huv
    · rintro rfl
      exact ⟨0, Or.inl rfl, 1, Or.inr rfl, by decide, rfl⟩
  have hE0 : inducedEdges singleEdgeGraph ({0} : Finset (Fin 2)) = ∅ := by
    ext e; simp only [inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_exists, not_and, Finset.mem_singleton, singleEdgeGraph]
    rintro u rfl v rfl huv _; exact huv rfl
  have hE1 : inducedEdges singleEdgeGraph ({1} : Finset (Fin 2)) = ∅ := by
    ext e; simp only [inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_exists, not_and, Finset.mem_singleton, singleEdgeGraph]
    rintro u rfl v rfl huv _; exact huv rfl
  have hEemp : inducedEdges singleEdgeGraph (∅ : Finset (Fin 2)) = ∅ := by
    ext e; simp [inducedEdges]
  have hne0 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
  have hne1 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  have hneemp : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
  simp only [hH, tVec, hE01, hE0, hE1, hEemp, Finset.sum_singleton, Finset.sum_empty,
    Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    ind, if_pos rfl, if_neg hne0, if_neg hne1, if_neg hneemp, hun, hinter,
    Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide)] at heval
  norm_num at heval

-- Corrected Lemma 6.1 (when there are no crossing edges) and Lemma 6.2
private theorem hH_union_of_no_cross {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A₁ A₂ : Finset V)
    (hnocross : ∀ u ∈ A₁, ∀ v ∈ A₂, H.Adj u v → u ∈ A₁ ∩ A₂ ∨ v ∈ A₁ ∩ A₂) :
    hH H (A₁ ∪ A₂) = hH H A₁ + hH H A₂ - hH H (A₁ ∩ A₂) - tVec A₁ A₂ := by
  have hEun : inducedEdges H (A₁ ∪ A₂) = inducedEdges H A₁ ∪ inducedEdges H A₂ := by
    ext e
    simp only [inducedEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, v, hv, huv, rfl⟩
      rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
      · exact Or.inl ⟨u, hu1, v, hv1, huv, rfl⟩
      · rcases hnocross u hu1 v hv2 huv with h | h
        · exact Or.inr ⟨u, (Finset.mem_inter.mp h).2, v, hv2, huv, rfl⟩
        · exact Or.inl ⟨u, hu1, v, (Finset.mem_inter.mp h).1, huv, rfl⟩
      · rcases hnocross v hv1 u hu2 huv.symm with h | h
        · exact Or.inr ⟨u, hu2, v, (Finset.mem_inter.mp h).2, huv, rfl⟩
        · exact Or.inl ⟨u, (Finset.mem_inter.mp h).1, v, hv1, huv, rfl⟩
      · exact Or.inr ⟨u, hu2, v, hv2, huv, rfl⟩
    · rintro (⟨u, hu, v, hv, huv, rfl⟩ | ⟨u, hu, v, hv, huv, rfl⟩)
      · exact ⟨u, Or.inl hu, v, Or.inl hv, huv, rfl⟩
      · exact ⟨u, Or.inr hu, v, Or.inr hv, huv, rfl⟩
  have hEint : inducedEdges H (A₁ ∩ A₂) = inducedEdges H A₁ ∩ inducedEdges H A₂ := by
    ext e
    simp only [inducedEdges, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, v, ⟨hv1, hv2⟩, huv, rfl⟩
      exact ⟨⟨u, hu1, v, hv1, huv, rfl⟩, ⟨u, hu2, v, hv2, huv, rfl⟩⟩
    · rintro ⟨⟨u, hu1, v, hv1, huv, rfl⟩, ⟨u', hu2, v', hv2, _, hpair⟩⟩
      have hu_mem : u ∈ ({u', v'} : Finset V) := by rw [← hpair]; simp
      have hv_mem : v ∈ ({u', v'} : Finset V) := by rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
      have hu2' : u ∈ A₂ := by rcases hu_mem with rfl | rfl <;> assumption
      have hv2' : v ∈ A₂ := by rcases hv_mem with rfl | rfl <;> assumption
      exact ⟨u, ⟨hu1, hu2'⟩, v, ⟨hv1, hv2'⟩, huv, rfl⟩
  have hEsum : (∑ e ∈ inducedEdges H (A₁ ∪ A₂), ind e) =
      (∑ e ∈ inducedEdges H A₁, ind e) + (∑ e ∈ inducedEdges H A₂, ind e) -
      (∑ e ∈ inducedEdges H (A₁ ∩ A₂), ind e) := by
    rw [hEun, hEint]
    have := Finset.sum_union_inter (s₁ := inducedEdges H A₁) (s₂ := inducedEdges H A₂) (f := ind)
    funext S
    have hS := congrFun this S
    simp only [Pi.add_apply, Pi.sub_apply] at hS ⊢
    linarith
  have hVsum : (∑ v ∈ A₁ ∪ A₂, ((inducedDeg H (A₁ ∪ A₂) v : ℝ) - 1) • ind {v}) =
      (∑ v ∈ A₁, ((inducedDeg H A₁ v : ℝ) - 1) • ind {v}) +
      (∑ v ∈ A₂, ((inducedDeg H A₂ v : ℝ) - 1) • ind {v}) -
      (∑ v ∈ A₁ ∩ A₂, ((inducedDeg H (A₁ ∩ A₂) v : ℝ) - 1) • ind {v}) := by
    funext S
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hcoeff : ∀ v : V,
        (if v ∈ A₁ ∪ A₂ then ((inducedDeg H (A₁ ∪ A₂) v : ℝ) - 1) * ind {v} S else 0) =
        (if v ∈ A₁ then ((inducedDeg H A₁ v : ℝ) - 1) * ind {v} S else 0) +
        (if v ∈ A₂ then ((inducedDeg H A₂ v : ℝ) - 1) * ind {v} S else 0) -
        (if v ∈ A₁ ∩ A₂ then ((inducedDeg H (A₁ ∩ A₂) v : ℝ) - 1) * ind {v} S else 0) := by
      intro v
      by_cases hv1 : v ∈ A₁ <;> by_cases hv2 : v ∈ A₂
      · have hvu : v ∈ A₁ ∪ A₂ := Finset.mem_union_left _ hv1
        have hvi : v ∈ A₁ ∩ A₂ := Finset.mem_inter.mpr ⟨hv1, hv2⟩
        simp only [if_pos hvu, if_pos hv1, if_pos hv2, if_pos hvi]
        have hdeg : inducedDeg H (A₁ ∪ A₂) v + inducedDeg H (A₁ ∩ A₂) v =
            inducedDeg H A₁ v + inducedDeg H A₂ v := by
          unfold inducedDeg
          have hu : (A₁ ∪ A₂).filter (fun w => H.Adj v w) =
              A₁.filter (fun w => H.Adj v w) ∪ A₂.filter (fun w => H.Adj v w) := by
            ext w; simp only [Finset.mem_filter, Finset.mem_union]; tauto
          have hi : (A₁ ∩ A₂).filter (fun w => H.Adj v w) =
              A₁.filter (fun w => H.Adj v w) ∩ A₂.filter (fun w => H.Adj v w) := by
            ext w; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
          rw [hu, hi]
          exact Finset.card_union_add_card_inter _ _
        have hdegR : (inducedDeg H (A₁ ∪ A₂) v : ℝ) + (inducedDeg H (A₁ ∩ A₂) v : ℝ) =
            (inducedDeg H A₁ v : ℝ) + (inducedDeg H A₂ v : ℝ) := by exact_mod_cast hdeg
        have hlin : ((inducedDeg H (A₁ ∪ A₂) v : ℝ) - 1) =
            ((inducedDeg H A₁ v : ℝ) - 1) + ((inducedDeg H A₂ v : ℝ) - 1) -
            ((inducedDeg H (A₁ ∩ A₂) v : ℝ) - 1) := by linarith
        rw [hlin]; ring
      · have hvu : v ∈ A₁ ∪ A₂ := Finset.mem_union_left _ hv1
        have hvi : v ∉ A₁ ∩ A₂ := fun h => hv2 (Finset.mem_inter.mp h).2
        simp only [if_pos hvu, if_pos hv1, if_neg hv2, if_neg hvi]
        have hflt : (A₁ ∪ A₂).filter (fun w => H.Adj v w) = A₁.filter (fun w => H.Adj v w) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hw1 | hw2, hvw⟩
            · exact ⟨hw1, hvw⟩
            · rcases hnocross v hv1 w hw2 hvw with h | h
              · exact absurd (Finset.mem_inter.mp h).2 hv2
              · exact ⟨(Finset.mem_inter.mp h).1, hvw⟩
          · rintro ⟨hw1, hvw⟩; exact ⟨Or.inl hw1, hvw⟩
        have hdeg : inducedDeg H (A₁ ∪ A₂) v = inducedDeg H A₁ v := congrArg Finset.card hflt
        rw [hdeg]; ring
      · have hvu : v ∈ A₁ ∪ A₂ := Finset.mem_union_right _ hv2
        have hvi : v ∉ A₁ ∩ A₂ := fun h => hv1 (Finset.mem_inter.mp h).1
        simp only [if_pos hvu, if_neg hv1, if_pos hv2, if_neg hvi]
        have hflt : (A₁ ∪ A₂).filter (fun w => H.Adj v w) = A₂.filter (fun w => H.Adj v w) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hw1 | hw2, hvw⟩
            · rcases hnocross w hw1 v hv2 hvw.symm with h | h
              · exact ⟨(Finset.mem_inter.mp h).2, hvw⟩
              · exact absurd (Finset.mem_inter.mp h).1 hv1
            · exact ⟨hw2, hvw⟩
          · rintro ⟨hw2, hvw⟩; exact ⟨Or.inr hw2, hvw⟩
        have hdeg : inducedDeg H (A₁ ∪ A₂) v = inducedDeg H A₂ v := congrArg Finset.card hflt
        rw [hdeg]; ring
      · have hvu : v ∉ A₁ ∪ A₂ := by simp [hv1, hv2]
        have hvi : v ∉ A₁ ∩ A₂ := by simp [hv1]
        simp [hvu, hv1, hv2, hvi]
    have hrew : ∀ (T : Finset V) (f : V → ℝ),
        (∑ v ∈ T, f v) = ∑ v : V, if v ∈ T then f v else 0 := fun T f => by
      rw [← Finset.sum_filter]; congr 1; ext v; simp
    rw [hrew (A₁ ∪ A₂), hrew A₁, hrew A₂, hrew (A₁ ∩ A₂), ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun v _ => hcoeff v)
  funext S
  have h1 := congrFun hEsum S
  have h2 := congrFun hVsum S
  simp only [hH, tVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at h1 h2 ⊢
  linarith

private theorem inQV_zero {V : Type} [Fintype V] [DecidableEq V] : inQV (0 : Finset V → ℝ) :=
  ⟨0, fun _ _ => 0, fun _ => 0, fun _ _ => le_refl 0, fun _ => le_refl 0, by simp⟩

private theorem inQV_add {V : Type} [Fintype V] [DecidableEq V] {u v : Finset V → ℝ}
    (hu : inQV u) (hv : inQV v) : inQV (u + v) := by
  rcases hu with ⟨c₁, α₁, β₁, hα₁, hβ₁, rfl⟩
  rcases hv with ⟨c₂, α₂, β₂, hα₂, hβ₂, rfl⟩
  refine ⟨c₁ + c₂, fun A B => α₁ A B + α₂ A B, fun A => β₁ A + β₂ A,
    fun A B => add_nonneg (hα₁ A B) (hα₂ A B),
    fun A => add_nonneg (hβ₁ A) (hβ₂ A), ?_⟩
  funext S
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib]
  ring

private theorem inQV_smul_ind_empty {V : Type} [Fintype V] [DecidableEq V] (c : ℝ) :
    inQV (c • ind (∅ : Finset V)) :=
  ⟨c, fun _ _ => 0, fun _ => 0, fun _ _ => le_refl 0, fun _ => le_refl 0, by simp⟩

private theorem inQV_tVec {V : Type} [Fintype V] [DecidableEq V] (A B : Finset V) :
    inQV (tVec A B) := by
  refine ⟨0, fun X Y => if X = A ∧ Y = B then 1 else 0, fun _ => 0,
    fun X Y => by dsimp only; split_ifs <;> norm_num, fun _ => le_refl 0, ?_⟩
  funext S
  simp only [zero_smul, zero_add, add_zero, Finset.sum_const_zero, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ X : Finset V,
      (∑ Y : Finset V, (if X = A ∧ Y = B then (1 : ℝ) else 0) * tVec X Y S) =
      if X = A then tVec A B S else 0 := by
    intro X
    by_cases hX : X = A
    · subst hX; simp
    · simp [hX]
  simp_rw [h1]
  simp

private theorem inQV_ind {V : Type} [Fintype V] [DecidableEq V] (A : Finset V) :
    inQV (ind A) := by
  refine ⟨0, fun _ _ => 0, fun X => if X = A then 1 else 0,
    fun _ _ => le_refl 0, fun X => by dsimp only; split_ifs <;> norm_num, ?_⟩
  funext S
  simp

private theorem inQV_smul_nonneg {V : Type} [Fintype V] [DecidableEq V]
    {c : ℝ} (hc : 0 ≤ c) {v : Finset V → ℝ} (hv : inQV v) : inQV (c • v) := by
  rcases hv with ⟨c₀, α, β, hα, hβ, rfl⟩
  refine ⟨c * c₀, fun A B => c * α A B, fun A => c * β A,
    fun A B => mul_nonneg hc (hα A B), fun A => mul_nonneg hc (hβ A), ?_⟩
  funext S
  simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    · ring
    · refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => by ring))
  · refine Finset.sum_congr rfl (fun A _ => by ring)

private theorem hH_empty {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    hH H ∅ = - ind (∅ : Finset V) := by
  have hE : inducedEdges H ∅ = ∅ := by ext e; simp [inducedEdges]
  simp [hH, hE]

private theorem hH_singleton {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    hH H {v} = 0 := by
  have hE : inducedEdges H {v} = ∅ := by
    ext e
    simp only [inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_exists, not_and, Finset.mem_singleton]
    rintro x rfl y rfl hxy _
    exact H.loopless.irrefl _ hxy
  have hdeg : inducedDeg H {v} v = 0 := by
    unfold inducedDeg
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    exact H.loopless.irrefl v
  funext S
  simp [hH, hE, hdeg]

private theorem hH_edge {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {u v : V} (huv : H.Adj u v) :
    hH H {u, v} = 0 := by
  have hne : u ≠ v := H.ne_of_adj huv
  have hE : inducedEdges H {u, v} = {{u, v}} := by
    ext e
    simp only [inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_insert]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd hxy (H.loopless.irrefl _)
      · rfl
      · exact Finset.pair_comm _ _
      · exact absurd hxy (H.loopless.irrefl _)
    · rintro rfl; exact ⟨u, Or.inl rfl, v, Or.inr rfl, huv, rfl⟩
  have hdu : inducedDeg H {u, v} u = 1 := by
    unfold inducedDeg
    have hflt : ({u, v} : Finset V).filter (fun w => H.Adj u w) = {v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hw⟩
        · exact absurd hw (H.loopless.irrefl _)
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, huv⟩
    rw [hflt, Finset.card_singleton]
  have hdv : inducedDeg H {u, v} v = 1 := by
    unfold inducedDeg
    have hflt : ({u, v} : Finset V).filter (fun w => H.Adj v w) = {u} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hw⟩
        · rfl
        · exact absurd hw (H.loopless.irrefl _)
      · rintro rfl; exact ⟨Or.inl rfl, huv.symm⟩
    rw [hflt, Finset.card_singleton]
  funext S
  simp [hH, hE, Finset.sum_pair hne, hdu, hdv]

private theorem neg_hH_forest_inQV {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∀ n : ℕ, ∀ A : Finset V, A.card = n → (H.induce (A : Set V)).IsAcyclic →
      inQV (- hH H A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hcard hacyc
    by_cases h0 : n = 0
    · subst h0
      have hAe : A = ∅ := Finset.card_eq_zero.mp hcard
      subst hAe
      rw [hH_empty, neg_neg]
      exact inQV_ind ∅
    · by_cases h1 : n = 1
      · subst h1
        rcases Finset.card_eq_one.mp hcard with ⟨v, rfl⟩
        rw [hH_singleton, neg_zero]
        exact inQV_zero
      · by_cases hconn : (H.induce (A : Set V)).Connected
        · haveI : Nonempty {x : V // x ∈ A} := by
            have hpos : 0 < A.card := by omega
            rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
            exact ⟨⟨v, hv⟩⟩
          haveI : Nontrivial {x : V // x ∈ A} := by
            rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe, hcard]
            omega
          have htree : (H.induce (A : Set V)).IsTree := ⟨hconn, hacyc⟩
          rcases htree.exists_ne_and_degree_eq_one with ⟨u, _, _, hdeg1, _⟩
          have hcard1 : ((H.induce (A : Set V)).neighborFinset u).card = 1 := hdeg1
          rcases Finset.card_eq_one.mp hcard1 with ⟨w, hw_eq⟩
          have hw_mem : w ∈ (H.induce (A : Set V)).neighborFinset u := by rw [hw_eq]; simp
          have huw : H.Adj u.val w.val :=
            (SimpleGraph.mem_neighborFinset (H.induce (A : Set V)) u w).mp hw_mem
          have huw_ne : u.val ≠ w.val := H.ne_of_adj huw
          by_cases h2 : n = 2
          · have hA_eq : A = {u.val, w.val} := (Finset.eq_of_subset_of_card_le (by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact u.property
              · exact w.property) (by rw [Finset.card_pair huw_ne, hcard, h2])).symm
            rw [hA_eq, hH_edge H huw, neg_zero]
            exact inQV_zero
          · let A₁ : Finset V := {u.val, w.val}
            let A₂ : Finset V := A.erase u.val
            have hAun : A₁ ∪ A₂ = A := by
              ext x
              simp only [A₁, A₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_erase]
              constructor
              · rintro ((rfl | rfl) | ⟨_, hx⟩)
                · exact u.property
                · exact w.property
                · exact hx
              · intro hx
                by_cases hxu : x = u.val
                · exact Or.inl (Or.inl hxu)
                · exact Or.inr ⟨hxu, hx⟩
            have hAint : A₁ ∩ A₂ = {w.val} := by
              ext x
              simp only [A₁, A₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_erase]
              constructor
              · rintro ⟨rfl | rfl, hne, _⟩
                · exact absurd rfl hne
                · rfl
              · rintro rfl
                exact ⟨Or.inr rfl, huw_ne.symm, w.property⟩
            have hnocross : ∀ x ∈ A₁, ∀ y ∈ A₂, H.Adj x y → x ∈ A₁ ∩ A₂ ∨ y ∈ A₁ ∩ A₂ := by
              intro x hx y hy hxy
              simp only [A₁, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · right
                have hyA : y ∈ A := (Finset.mem_erase.mp hy).2
                have hmem : (⟨y, hyA⟩ : {z : V // z ∈ A}) ∈
                    (H.induce (A : Set V)).neighborFinset u :=
                  (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
                rw [hw_eq, Finset.mem_singleton] at hmem
                have hyw : y = w.val := congrArg Subtype.val hmem
                rw [hAint, Finset.mem_singleton]
                exact hyw
              · left
                rw [hAint, Finset.mem_singleton]
            have hdecomp := hH_union_of_no_cross H A₁ A₂ hnocross
            rw [hAun, hAint, hH_edge H huw, hH_singleton H w.val] at hdecomp
            have hneg : - hH H A = - hH H A₂ + tVec A₁ A₂ := by
              funext S
              have hS := congrFun hdecomp S
              simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hS ⊢
              linarith
            rw [hneg]
            have hA₂_card : A₂.card = n - 1 := by
              rw [Finset.card_erase_of_mem u.property, hcard]
            have hA₂_acyc : (H.induce (A₂ : Set V)).IsAcyclic := by
              intro x c hc
              let emb : H.induce (A₂ : Set V) ↪g H.induce (A : Set V) :=
                { toFun := fun z => ⟨z.val, (Finset.mem_erase.mp z.property).2⟩
                  inj' := fun a b h => Subtype.ext (congrArg (Subtype.val : {z : V // z ∈ A} → V) h)
                  map_rel_iff' := Iff.rfl }
              exact hacyc (c.map emb.toHom) (hc.map emb.injective)
            have hih2 := ih (n - 1) (by omega) A₂ hA₂_card hA₂_acyc
            exact inQV_add hih2 (inQV_tVec A₁ A₂)
        · have hpos : 0 < A.card := by omega
          rcases Finset.card_pos.mp hpos with ⟨v₀, hv₀⟩
          let u₀ : {x : V // x ∈ A} := ⟨v₀, hv₀⟩
          have hex : ∃ u₁ : {x : V // x ∈ A}, ¬ (H.induce (A : Set V)).Reachable u₀ u₁ := by
            by_contra hall
            push_neg at hall
            have : Nonempty {x : V // x ∈ A} := ⟨u₀⟩
            apply hconn
            exact ⟨fun a b => (hall a).symm.trans (hall b)⟩
          rcases hex with ⟨u₁, hu₁⟩
          classical
          let A₁ : Finset V := A.filter (fun x =>
            ∃ hx : x ∈ A, (H.induce (A : Set V)).Reachable u₀ ⟨x, hx⟩)
          let A₂ : Finset V := A \ A₁
          have hAun : A₁ ∪ A₂ = A := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
          have hAint : A₁ ∩ A₂ = ∅ := Finset.inter_sdiff_self A₁ A
          have hv₀_in : v₀ ∈ A₁ := by
            simp only [A₁, Finset.mem_filter]
            exact ⟨hv₀, hv₀, SimpleGraph.Reachable.refl u₀⟩
          have hu₁_in : u₁.val ∈ A₂ := by
            simp only [A₂, Finset.mem_sdiff, A₁, Finset.mem_filter]
            exact ⟨u₁.property, fun h => hu₁ h.2.choose_spec⟩
          have hA₁_lt : A₁.card < n := by
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
            have hmem : u₁.val ∈ A₁ := by rw [h]; exact u₁.property
            exact (Finset.mem_sdiff.mp hu₁_in).2 hmem
          have hA₂_lt : A₂.card < n := by
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset, fun h => ?_⟩
            have hmem : v₀ ∈ A₂ := by rw [h]; exact hv₀
            exact (Finset.mem_sdiff.mp hmem).2 hv₀_in
          have hnocross : ∀ x ∈ A₁, ∀ y ∈ A₂, H.Adj x y → x ∈ A₁ ∩ A₂ ∨ y ∈ A₁ ∩ A₂ := by
            intro x hx y hy hxy
            exfalso
            have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
            have hxR : (H.induce (A : Set V)).Reachable u₀ ⟨x, hxA⟩ := (Finset.mem_filter.mp hx).2.choose_spec
            have hyA : y ∈ A := (Finset.mem_sdiff.mp hy).1
            have hyR : (H.induce (A : Set V)).Reachable u₀ ⟨y, hyA⟩ :=
              hxR.trans (SimpleGraph.Adj.reachable hxy)
            have hy1 : y ∈ A₁ := by
              simp only [A₁, Finset.mem_filter]
              exact ⟨hyA, hyA, hyR⟩
            exact (Finset.mem_sdiff.mp hy).2 hy1
          have hdecomp := hH_union_of_no_cross H A₁ A₂ hnocross
          rw [hAun, hAint, hH_empty] at hdecomp
          have hneg : - hH H A = - hH H A₁ + (- hH H A₂ + ((-1 : ℝ) • ind ∅ + tVec A₁ A₂)) := by
            funext S
            have hS := congrFun hdecomp S
            simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hS ⊢
            linarith
          rw [hneg]
          have hA₁_acyc : (H.induce (A₁ : Set V)).IsAcyclic := by
            intro x c hc
            let emb : H.induce (A₁ : Set V) ↪g H.induce (A : Set V) :=
              { toFun := fun z => ⟨z.val, (Finset.mem_filter.mp z.property).1⟩
                inj' := fun a b h => Subtype.ext (congrArg (Subtype.val : {z : V // z ∈ A} → V) h)
                map_rel_iff' := Iff.rfl }
            exact hacyc (c.map emb.toHom) (hc.map emb.injective)
          have hA₂_acyc : (H.induce (A₂ : Set V)).IsAcyclic := by
            intro x c hc
            let emb : H.induce (A₂ : Set V) ↪g H.induce (A : Set V) :=
              { toFun := fun z => ⟨z.val, (Finset.mem_sdiff.mp z.property).1⟩
                inj' := fun a b h => Subtype.ext (congrArg (Subtype.val : {z : V // z ∈ A} → V) h)
                map_rel_iff' := Iff.rfl }
            exact hacyc (c.map emb.toHom) (hc.map emb.injective)
          exact inQV_add (ih A₁.card hA₁_lt A₁ rfl hA₁_acyc)
            (inQV_add (ih A₂.card hA₂_lt A₂ rfl hA₂_acyc)
              (inQV_add (inQV_smul_ind_empty (-1)) (inQV_tVec A₁ A₂)))

theorem prove_claim_10 : claim_10 := by
  intro V _ _ H _ hacyc
  have hacyc' : (H.induce ((Finset.univ : Finset V) : Set V)).IsAcyclic := by
    intro x c hc
    let emb : H.induce ((Finset.univ : Finset V) : Set V) ↪g H :=
      { toFun := fun z => z.val
        inj' := fun a b h => Subtype.ext h
        map_rel_iff' := Iff.rfl }
    exact hacyc (c.map emb.toHom) (hc.map emb.injective)
  exact neg_hH_forest_inQV H (Finset.univ.card) Finset.univ rfl hacyc'

-- Refutation of Lemma 6.3 (omitted V_i ∈ E_i hypothesis)
theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  let M₀ : BHypergraph (Fin 1) :=
    { edges := ∅, rel := ∅, rel_symm := fun _ h => False.elim (Finset.notMem_empty _ h) }
  have hthick0 : IsThick M₀ := by
    refine ⟨0, Submodule.zero_mem _, 0, inQV_zero, ?_⟩
    rw [add_zero]
    have h1 : (Finset.univ : Finset (Fin 1)) = {0} := by ext x; fin_cases x; simp
    rw [h1]
    exact hH_singleton (frameGraph M₀) 0
  have hspec := h (Fin 1) (Fin 1) (Fin 0) M₀ M₀ Fin.elim0 Fin.elim0
    hthick0 hthick0 (fun a => Fin.elim0 a) (fun a => Fin.elim0 a)
    (fun a => Fin.elim0 a) (fun ⟨_, ha⟩ => by rcases ha with ⟨a, _⟩; exact Fin.elim0 a)
  let W := GlueVert (V₁ := Fin 1) (V₂ := Fin 1) (F := Fin 0) Fin.elim0
  let M := glueStar M₀ M₀ Fin.elim0 Fin.elim0
  have hM_edges : M.edges = ∅ := by
    ext K; simp [M, glueStar, M₀]
  have hM_rel : M.rel = ∅ := by
    ext p; simp [M, glueStar, M₀]
  rcases hspec with ⟨w, hw, q, hq, heq⟩
  have hw0 : w = 0 := by
    rw [hM_rel, Finset.coe_empty] at hw
    have hbot : Wb (∅ : Set (Finset W × Finset W)) = ⊥ := by
      unfold Wb
      have hempty : {v : Finset W → ℝ | ∃ p ∈ (∅ : Set (Finset W × Finset W)), v = tVec p.1 p.2} = ∅ := by
        ext v; simp
      rw [hempty, Submodule.span_empty]
    rw [hbot, Submodule.mem_bot] at hw
    exact hw
  rw [hw0, zero_add] at heq
  rcases hq with ⟨c₀, α, β, hα, hβ, rfl⟩
  let g : Finset W → ℝ := fun S => if S = Finset.univ then 1 else 0
  have hpair_ge : ∀ A B : Finset W, 0 ≤ ∑ S : Finset W, g S * tVec A B S := by
    intro A B
    have hsum : ∀ T : Finset W, ∑ S : Finset W, g S * ind T S = g T := by
      intro T; simp [ind]
    simp only [tVec, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum]
    by_cases hAB : A ∪ B = Finset.univ
    · by_cases hA : A = Finset.univ
      · subst hA; simp [g]
      · by_cases hB : B = Finset.univ
        · subst hB; simp [g]
        · have hAiB : A ∩ B ≠ Finset.univ := fun h => hA (Finset.eq_univ_of_forall fun x =>
            (Finset.mem_inter.mp (h ▸ Finset.mem_univ x)).1)
          simp [g, hAB, hA, hB, hAiB]
    · have hA : A ≠ Finset.univ := fun h => hAB (by rw [h]; exact Finset.union_eq_left.mpr (Finset.subset_univ _))
      have hB : B ≠ Finset.univ := fun h => hAB (by rw [h]; exact Finset.union_eq_right.mpr (Finset.subset_univ _))
      have hAiB : A ∩ B ≠ Finset.univ := fun h => hA (Finset.eq_univ_of_forall fun x =>
        (Finset.mem_inter.mp (h ▸ Finset.mem_univ x)).1)
      simp [g, hAB, hA, hB, hAiB]
  have hge0 : 0 ≤ ∑ S : Finset W, g S *
      (c₀ • ind (∅ : Finset W) +
       (∑ A : Finset W, ∑ B : Finset W, α A B • tVec A B) +
       (∑ A : Finset W, β A • ind A)) S := by
    have hne_emp : (∅ : Finset W) ≠ Finset.univ := by
      intro h
      have : (Sum.inl (0 : Fin 1) : W) ∈ (∅ : Finset W) := h ▸ Finset.mem_univ _
      exact Finset.notMem_empty _ this
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    have hc0 : ∑ S : Finset W, g S * (c₀ * ind (∅ : Finset W) S) = 0 := by
      have : ∀ S : Finset W, g S * (c₀ * ind (∅ : Finset W) S) = 0 := by
        intro S
        by_cases hS : S = ∅
        · subst hS; simp [g, hne_emp]
        · simp [ind, hS]
      simp [this]
    have h1 : 0 ≤ ∑ S : Finset W, g S * ∑ A : Finset W, ∑ B : Finset W, α A B * tVec A B S := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_nonneg (fun A _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_nonneg (fun B _ => ?_)
      have hpull : ∑ S : Finset W, g S * (α A B * tVec A B S) =
          α A B * ∑ S : Finset W, g S * tVec A B S := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S _ => by ring)
      rw [hpull]
      exact mul_nonneg (hα A B) (hpair_ge A B)
    have h2 : 0 ≤ ∑ S : Finset W, g S * ∑ A : Finset W, β A * ind A S := by
      refine Finset.sum_nonneg (fun S _ => mul_nonneg (by dsimp [g]; split_ifs <;> norm_num)
        (Finset.sum_nonneg (fun A _ => mul_nonneg (hβ A) (by dsimp [ind]; split_ifs <;> norm_num))))
    linarith
  rw [← heq] at hge0
  have hE_emp : inducedEdges (frameGraph M) Finset.univ = ∅ := by
    ext e
    simp only [inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_exists, not_and, frameGraph, hM_edges]
    intro u v h; exact False.elim h.2
  have hcardW : (Finset.univ : Finset W).card = 2 := by
    have h1 : Fintype.card W = 2 := by
      dsimp only [W, GlueVert]
      rw [Fintype.card_sum, Fintype.card_fin]
      have h2 : Fintype.card {v : Fin 1 // v ∉ Finset.univ.image (Fin.elim0 : Fin 0 → Fin 1)} = 1 := by
        have heq : {v : Fin 1 // v ∉ Finset.univ.image (Fin.elim0 : Fin 0 → Fin 1)} ≃ Fin 1 :=
          Equiv.subtypeUnivEquiv (fun v => by simp)
        rw [Fintype.card_congr heq, Fintype.card_fin]
      omega
    exact h1
  have hsing_ne : ∀ v : W, ({v} : Finset W) ≠ Finset.univ := by
    intro v h
    have := congrArg Finset.card h
    rw [Finset.card_singleton, hcardW] at this
    omega
  have hlhs : ∑ S : Finset W, g S * hH (frameGraph M) Finset.univ S = -1 := by
    have honly : ∑ S : Finset W, g S * hH (frameGraph M) Finset.univ S =
        hH (frameGraph M) Finset.univ Finset.univ := by
      have : ∀ S : Finset W, g S * hH (frameGraph M) Finset.univ S =
          if S = Finset.univ then hH (frameGraph M) Finset.univ S else 0 := by
        intro S; dsimp [g]; split_ifs <;> ring
      simp_rw [this]
      simp
    rw [honly]
    simp only [hH, hE_emp, Finset.sum_empty, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ind, if_pos rfl]
    have hzero : ∑ v : W, ((inducedDeg (frameGraph M) Finset.univ v : ℝ) - 1) *
        (if (Finset.univ : Finset W) = {v} then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero (fun v _ => by rw [if_neg (hsing_ne v).symm, mul_zero])
    rw [hzero]
    norm_num
  linarith

-- Refutation of Lemma 8.1 (omitted |A| ≥ 2 hypothesis)
theorem refute_claim_16 : ¬ claim_16 := by
  intro h
  let M : BHypergraph (Fin 1) :=
    { edges := {Finset.univ}, rel := ∅, rel_symm := fun _ h => False.elim (Finset.notMem_empty _ h) }
  have hred : IsKReducible 2 M := by
    refine ⟨Finset.mem_singleton_self _, ?_⟩
    intro T hT hcard
    rw [Finset.mem_singleton.mp hT, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  let G : NonEmptyGraph :=
    { n := 2, adj := singleEdgeGraph, decAdj := instDecidableRelSingleEdge,
      nonempty_edge := ⟨0, 1, by decide⟩ }
  let f0 : Fin 1 → Fin 2 := fun _ => 0
  let f1 : Fin 1 → Fin 2 := fun _ => 1
  let μ₁ : FinProb (Fin 1 → Fin 2) :=
    { p := fun f => if f = f0 then 1 else 0
      nonneg := fun f => by split_ifs <;> norm_num
      sum_eq := by simp }
  let μ₂ : FinProb (Fin 1 → Fin 2) :=
    { p := fun f => if f = f1 then 1 else 0
      nonneg := fun f => by split_ifs <;> norm_num
      sum_eq := by simp }
  have hcard2 : ∀ A ∈ M.edges, A.card = 2 → False := by
    intro A hA h2
    rw [Finset.mem_singleton.mp hA, Finset.card_univ, Fintype.card_fin] at h2
    omega
  have heq := h (Fin 1) M hred G μ₁ μ₂
    (fun _ _ _ _ hr => False.elim (Finset.notMem_empty _ hr))
    (fun A hA h2 => False.elim (hcard2 A hA h2))
    (fun _ _ _ _ hr => False.elim (Finset.notMem_empty _ hr))
    (fun A hA h2 => False.elim (hcard2 A hA h2))
  have hp := congrArg (fun d : FinProb (Fin 1 → Fin 2) => d.p f0) heq
  have hne : f0 ≠ f1 := fun h => by
    have := congrFun h 0
    exact (show (0 : Fin 2) ≠ 1 by decide) this
  simp [μ₁, μ₂, hne] at hp

-- Refutation of Line 349 lead: C_6 is an even cycle that is not tree-arrangeable
theorem refute_claim_21 : ¬ claim_21 := by
  intro h
  rcases h 3 (by norm_num) with ⟨A, B, hT⟩
  cases hT with
  | singleEdge _ _ _ a b _ _ _ hV _ =>
    have hsub : (Finset.univ : Finset (Fin 6)) ⊆ {a, b} := by
      intro x _
      rcases hV x with rfl | rfl <;> simp
    have hle := Finset.card_le_card hsub
    have h2 : ({a, b} : Finset (Fin 6)).card ≤ 2 := Finset.card_le_two
    simp at hle
    omega
  | addSecond _ _ _ w _ a _ hNw _ =>
    have hdeg : ∀ w a : Fin 6, ¬ ∀ u : Fin 6, (evenCycleGraph 3).Adj w u ↔ u = a := by
      decide
    exact hdeg w a hNw
  | addFirst _ _ _ u _ v _ huv hNu _ =>
    have hdom : ∀ u v : Fin 6, u ≠ v → ¬ ∀ w : Fin 6, (evenCycleGraph 3).Adj u w → (evenCycleGraph 3).Adj v w := by
      decide
    exact hdom u v huv hNu


-- ============================================================
-- Part 8: Wave 2A — Theorem 4 (claim_12) & Corollary 6.1 (claim_13)
-- ============================================================

noncomputable def pushSetVec {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
    (τ : V → W) (v : Finset V → ℝ) : Finset W → ℝ :=
  ∑ S : Finset V, v S • ind (S.image τ)

private theorem pushSetVec_add {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
    (τ : V → W) (u v : Finset V → ℝ) :
    pushSetVec τ (u + v) = pushSetVec τ u + pushSetVec τ v := by
  unfold pushSetVec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  simp [add_smul]

private theorem pushSetVec_smul {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
    (τ : V → W) (c : ℝ) (v : Finset V → ℝ) :
    pushSetVec τ (c • v) = c • pushSetVec τ v := by
  unfold pushSetVec
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  simp [mul_smul]

private theorem pushSetVec_sub {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
    (τ : V → W) (u v : Finset V → ℝ) :
    pushSetVec τ (u - v) = pushSetVec τ u - pushSetVec τ v := by
  rw [sub_eq_add_neg, sub_eq_add_neg, pushSetVec_add]
  congr 1
  have h1 : -v = (-1 : ℝ) • v := by simp
  rw [h1, pushSetVec_smul]; simp

private theorem pushSetVec_neg {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
    (τ : V → W) (v : Finset V → ℝ) :
    pushSetVec τ (-v) = -pushSetVec τ v := by
  have h1 : -v = (-1 : ℝ) • v := by simp
  rw [h1, pushSetVec_smul]; simp

private theorem pushSetVec_sum {ι V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
    (τ : V → W) (s : Finset ι) (f : ι → Finset V → ℝ) :
    pushSetVec τ (∑ i ∈ s, f i) = ∑ i ∈ s, pushSetVec τ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [pushSetVec]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pushSetVec_add, ih]

private theorem pushSetVec_ind {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
    (τ : V → W) (S : Finset V) :
    pushSetVec τ (ind S) = ind (S.image τ) := by
  unfold pushSetVec
  funext T
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ X : Finset V, ind S X * ind (X.image τ) T =
      if X = S then ind (S.image τ) T else 0 := by
    intro X
    by_cases hX : X = S
    · subst hX; simp [ind]
    · simp [ind, hX]
  simp_rw [hterm]
  simp

private theorem pushSetVec_tVec {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
    (τ : V → W) (hτ : Function.Injective τ) (A B : Finset V) :
    pushSetVec τ (tVec A B) = tVec (A.image τ) (B.image τ) := by
  unfold tVec
  rw [pushSetVec_add, pushSetVec_sub, pushSetVec_sub,
    pushSetVec_ind, pushSetVec_ind, pushSetVec_ind, pushSetVec_ind,
    Finset.image_union, Finset.image_inter _ _ hτ]

private theorem pushSetVec_inQV {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (τ : V → W) (hτ : Function.Injective τ) {q : Finset V → ℝ} (hq : inQV q) :
    inQV (pushSetVec τ q) := by
  rcases hq with ⟨c₀, α, β, hα, hβ, rfl⟩
  rw [pushSetVec_add, pushSetVec_add, pushSetVec_smul, pushSetVec_ind, Finset.image_empty]
  apply inQV_add
  · apply inQV_add
    · exact inQV_smul_ind_empty c₀
    · rw [pushSetVec_sum]
      have hsum : ∀ s : Finset (Finset V),
          inQV (∑ A ∈ s, pushSetVec τ (∑ B : Finset V, α A B • tVec A B)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [inQV_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine inQV_add ?_ ih
          rw [pushSetVec_sum]
          have hinner : ∀ t : Finset (Finset V),
              inQV (∑ B ∈ t, pushSetVec τ (α a B • tVec a B)) := by
            intro t
            induction t using Finset.induction_on with
            | empty => simp [inQV_zero]
            | insert b t hb iht =>
              rw [Finset.sum_insert hb, pushSetVec_smul, pushSetVec_tVec τ hτ]
              exact inQV_add (inQV_smul_nonneg (hα a b) (inQV_tVec _ _)) iht
          exact hinner Finset.univ
      exact hsum Finset.univ
  · rw [pushSetVec_sum]
    have hsum : ∀ s : Finset (Finset V),
        inQV (∑ A ∈ s, pushSetVec τ (β A • ind A)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [inQV_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, pushSetVec_smul, pushSetVec_ind]
        exact inQV_add (inQV_smul_nonneg (hβ a) (inQV_ind _)) ih
    exact hsum Finset.univ

private theorem pushSetVec_mem_Wb {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
    (τ : V → W) (hτ : Function.Injective τ)
    {b₁ : Set (Finset V × Finset V)} {b₂ : Set (Finset W × Finset W)}
    (hb : ∀ p ∈ b₁, (p.1.image τ, p.2.image τ) ∈ b₂)
    {w : Finset V → ℝ} (hw : w ∈ Wb b₁) :
    pushSetVec τ w ∈ Wb b₂ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨p, hp, rfl⟩
    rw [pushSetVec_tVec τ hτ]
    exact Submodule.subset_span ⟨(p.1.image τ, p.2.image τ), hb p hp, rfl⟩
  · simp [pushSetVec]
  · intro x y _ _ hx hy
    rw [pushSetVec_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [pushSetVec_smul]
    exact Submodule.smul_mem _ c hx

private theorem pushSetVec_hH {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H₁ : SimpleGraph V) (H₂ : SimpleGraph W) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (τ : V → W) (hτ : Function.Injective τ)
    (hadj : ∀ u v : V, H₁.Adj u v ↔ H₂.Adj (τ u) (τ v))
    (A : Finset V) :
    pushSetVec τ (hH H₁ A) = hH H₂ (A.image τ) := by
  unfold hH
  rw [pushSetVec_sub, pushSetVec_add, pushSetVec_neg, pushSetVec_ind,
    pushSetVec_sum, pushSetVec_sum]
  congr 1
  · congr 1
    have hE : (inducedEdges H₁ A).image (Finset.image τ) = inducedEdges H₂ (A.image τ) := by
      ext e'
      simp only [Finset.mem_image, inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, ⟨u, hu, v, hv, huv, rfl⟩, rfl⟩
        refine ⟨τ u, ⟨u, hu, rfl⟩, τ v, ⟨v, hv, rfl⟩, (hadj u v).mp huv, ?_⟩
        ext x; simp
      · rintro ⟨u', ⟨u, hu, rfl⟩, v', ⟨v, hv, rfl⟩, huv', rfl⟩
        refine ⟨{u, v}, ⟨u, hu, v, hv, (hadj u v).mpr huv', rfl⟩, ?_⟩
        ext x; simp
    rw [← hE, Finset.sum_image]
    · refine Finset.sum_congr rfl (fun e _ => pushSetVec_ind τ e)
    · intro e₁ _ e₂ _ h
      exact Finset.image_injective hτ h
  · rw [Finset.sum_image (fun a _ b _ h => hτ h)]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [pushSetVec_smul, pushSetVec_ind, Finset.image_singleton]
    have hdeg : inducedDeg H₁ A v = inducedDeg H₂ (A.image τ) (τ v) := by
      unfold inducedDeg
      apply Finset.card_bij (fun w _ => τ w)
      · intro w hw
        simp only [Finset.mem_filter] at hw ⊢
        exact ⟨Finset.mem_image_of_mem τ hw.1, (hadj v w).mp hw.2⟩
      · intro a _ b _ h; exact hτ h
      · intro w' hw'
        simp only [Finset.mem_filter, Finset.mem_image] at hw'
        rcases hw'.1 with ⟨w, hw, rfl⟩
        exact ⟨w, Finset.mem_filter.mpr ⟨hw, (hadj v w).mpr hw'.2⟩, rfl⟩
    rw [hdeg]

private theorem isThick_of_mono {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {M : BHypergraph V} {N : BHypergraph W}
    (e : V ≃ W)
    (hadj : ∀ u v : V, (frameGraph M).Adj u v ↔ (frameGraph N).Adj (e u) (e v))
    (hrel : ∀ p ∈ M.rel, (p.1.image e, p.2.image e) ∈ N.rel)
    (hM : IsThick M) : IsThick N := by
  rcases hM with ⟨w, hw, q, hq, heq⟩
  refine ⟨pushSetVec e w,
    pushSetVec_mem_Wb e e.injective (fun p hp => hrel p hp) hw,
    pushSetVec e q,
    pushSetVec_inQV e e.injective hq, ?_⟩
  have huniv : (Finset.univ : Finset V).image e = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨e.symm x, e.apply_symm_apply x⟩
  rw [← huniv, ← pushSetVec_hH (frameGraph M) (frameGraph N) e e.injective hadj Finset.univ,
    heq, pushSetVec_add]

private theorem isThick_of_iso {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {M : BHypergraph V} {N : BHypergraph W}
    (hiso : BHypergraphIso M N) (hM : IsThick M) : IsThick N := by
  rcases hiso with ⟨e, hE, hB⟩
  apply isThick_of_mono e
  · intro u v
    simp only [frameGraph, ← hE, Finset.mem_image]
    constructor
    · rintro ⟨hne, hmem⟩
      refine ⟨fun h => hne (e.injective h), {u, v}, hmem, ?_⟩
      ext x; simp
    · rintro ⟨hne, K, hK, hKeq⟩
      refine ⟨fun h => hne (congrArg e h), ?_⟩
      have hK_eq : K = {u, v} := by
        apply Finset.image_injective e.injective
        rw [hKeq]; ext x; simp
      rwa [← hK_eq]
  · intro p hp
    rw [← hB]
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  · exact hM

private theorem frameGraph_glueStar_adj {V₁ V₂ F : Type}
    [Fintype V₁] [Fintype V₂] [Fintype F]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq F]
    (M₁ : BHypergraph V₁) (M₂ : BHypergraph V₂)
    (φ₁ : F → V₁) (φ₂ : F → V₂)
    (hφ₁ : Function.Injective φ₁)
    (hge1 : ∀ K ∈ M₁.edges, 2 ≤ K.card)
    (hge2 : ∀ K ∈ M₂.edges, 2 ≤ K.card)
    (x y : GlueVert (V₁ := V₁) φ₂) :
    (frameGraph (glueStar M₁ M₂ φ₁ φ₂)).Adj x y ↔
      (∃ u v : V₁, (frameGraph M₁).Adj u v ∧ glueInl φ₂ u = x ∧ glueInl φ₂ v = y) ∨
      (∃ u v : V₂, (frameGraph M₂).Adj u v ∧ glueInr φ₁ φ₂ u = x ∧ glueInr φ₁ φ₂ v = y) := by
  let τ₁ := glueInl (V₁ := V₁) φ₂
  let τ₂ := glueInr φ₁ φ₂
  have hτ₁ : Function.Injective τ₁ := Sum.inl_injective
  have hτ₂ : Function.Injective τ₂ := glueInr_inj φ₁ φ₂ hφ₁
  constructor
  · rintro ⟨hne, hmem⟩
    have hcard2 : ({x, y} : Finset _).card = 2 := Finset.card_pair hne
    unfold glueStar at hmem
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hmem
    rcases hmem with (⟨K₁, hK₁, hK₁eq⟩ | ⟨K₂, hK₂, hK₂eq⟩) |
        ⟨⟨K₁, K₂⟩, ⟨⟨hK₁, _⟩, ⟨_, _⟩⟩, hKeq⟩
    · left
      have hx : x ∈ K₁.image τ₁ := hK₁eq.symm ▸ Finset.mem_insert_self x {y}
      have hy : y ∈ K₁.image τ₁ := hK₁eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      have hK₁_eq : K₁ = {u, v} := by
        apply Finset.image_injective hτ₁
        rw [hK₁eq]; ext z; simp
      exact ⟨u, v, ⟨fun h => hne (congrArg τ₁ h), hK₁_eq ▸ hK₁⟩, rfl, rfl⟩
    · right
      have hx : x ∈ K₂.image τ₂ := hK₂eq.symm ▸ Finset.mem_insert_self x {y}
      have hy : y ∈ K₂.image τ₂ := hK₂eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      have hK₂_eq : K₂ = {u, v} := by
        apply Finset.image_injective hτ₂
        rw [hK₂eq]; ext z; simp
      exact ⟨u, v, ⟨fun h => hne (congrArg τ₂ h), hK₂_eq ▸ hK₂⟩, rfl, rfl⟩
    · left
      have hle : (K₁.image τ₁).card ≤ ({x, y} : Finset _).card := by
        rw [← hKeq]; exact Finset.card_le_card Finset.subset_union_left
      have hge : 2 ≤ (K₁.image τ₁).card := by
        rw [Finset.card_image_of_injective _ hτ₁]; exact hge1 K₁ hK₁
      have hsub : K₁.image τ₁ ⊆ {x, y} := hKeq ▸ Finset.subset_union_left
      have hEq : K₁.image τ₁ = {x, y} :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hx : x ∈ K₁.image τ₁ := hEq.symm ▸ Finset.mem_insert_self x {y}
      have hy : y ∈ K₁.image τ₁ := hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      have hK₁_eq : K₁ = {u, v} := by
        apply Finset.image_injective hτ₁
        rw [hEq]; ext z; simp
      exact ⟨u, v, ⟨fun h => hne (congrArg τ₁ h), hK₁_eq ▸ hK₁⟩, rfl, rfl⟩
  · rintro (⟨u, v, ⟨hne, hmem⟩, rfl, rfl⟩ | ⟨u, v, ⟨hne, hmem⟩, rfl, rfl⟩)
    · refine ⟨fun h => hne (hτ₁ h), ?_⟩
      unfold glueStar
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl ⟨{u, v}, hmem, by ext z; simp [τ₁]⟩)
    · refine ⟨fun h => hne (hτ₂ h), ?_⟩
      unfold glueStar
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨{u, v}, hmem, by ext z; simp [τ₂]⟩)

private theorem isThick_glueStar_corrected {V₁ V₂ F : Type}
    [Fintype V₁] [Fintype V₂] [Fintype F]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq F]
    (M₁ : BHypergraph V₁) (M₂ : BHypergraph V₂)
    (φ₁ : F → V₁) (φ₂ : F → V₂)
    (hth1 : IsThick M₁) (hth2 : IsThick M₂)
    (huniv1 : Finset.univ ∈ M₁.edges) (huniv2 : Finset.univ ∈ M₂.edges)
    (hge1 : ∀ K ∈ M₁.edges, 2 ≤ K.card) (hge2 : ∀ K ∈ M₂.edges, 2 ≤ K.card)
    (hφ₁ : Function.Injective φ₁) (hφ₂ : Function.Injective φ₂)
    (hiso : ∀ x y : F, (frameGraph M₁).Adj (φ₁ x) (φ₁ y) ↔ (frameGraph M₂).Adj (φ₂ x) (φ₂ y))
    (hfor : SpansForest (frameGraph M₁) (Set.range φ₁)) :
    IsThick (glueStar M₁ M₂ φ₁ φ₂) := by
  let M := glueStar M₁ M₂ φ₁ φ₂
  let H := frameGraph M
  let τ₁ := glueInl (V₁ := V₁) φ₂
  let τ₂ := glueInr φ₁ φ₂
  have hτ₁ : Function.Injective τ₁ := Sum.inl_injective
  have hτ₂ : Function.Injective τ₂ := glueInr_inj φ₁ φ₂ hφ₁
  have hcross_eq : ∀ (u : V₁) (v : V₂), τ₁ u = τ₂ v → ∃ x : F, φ₁ x = u ∧ φ₂ x = v := by
    intro u v huv
    by_cases hv : v ∈ Finset.univ.image φ₂
    · simp only [τ₁, τ₂, glueInl, glueInr, dif_pos hv] at huv
      have hspec := Classical.choose_spec (Finset.mem_image.mp hv)
      exact ⟨Classical.choose (Finset.mem_image.mp hv), (Sum.inl.inj huv).symm, hspec.2⟩
    · simp only [τ₁, τ₂, glueInl, glueInr, dif_neg hv] at huv
      exact absurd huv Sum.inl_ne_inr
  have hadj1 : ∀ u v : V₁, (frameGraph M₁).Adj u v ↔ H.Adj (τ₁ u) (τ₁ v) := by
    intro u v
    rw [frameGraph_glueStar_adj M₁ M₂ φ₁ φ₂ hφ₁ hge1 hge2]
    constructor
    · intro h; exact Or.inl ⟨u, v, h, rfl, rfl⟩
    · rintro (⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩)
      · rw [← hτ₁ ha, ← hτ₁ hb]; exact hab
      · rcases hcross_eq u a ha.symm with ⟨x, rfl, rfl⟩
        rcases hcross_eq v b hb.symm with ⟨y, rfl, rfl⟩
        exact (hiso x y).mpr hab
  have hadj2 : ∀ u v : V₂, (frameGraph M₂).Adj u v ↔ H.Adj (τ₂ u) (τ₂ v) := by
    intro u v
    rw [frameGraph_glueStar_adj M₁ M₂ φ₁ φ₂ hφ₁ hge1 hge2]
    constructor
    · intro h; exact Or.inr ⟨u, v, h, rfl, rfl⟩
    · rintro (⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩)
      · rcases hcross_eq a u ha with ⟨x, rfl, rfl⟩
        rcases hcross_eq b v hb with ⟨y, rfl, rfl⟩
        exact (hiso x y).mp hab
      · rw [← hτ₂ ha, ← hτ₂ hb]; exact hab
  let A₁ : Finset (GlueVert (V₁ := V₁) φ₂) := Finset.univ.image τ₁
  let A₂ : Finset (GlueVert (V₁ := V₁) φ₂) := Finset.univ.image τ₂
  have hAun : A₁ ∪ A₂ = Finset.univ := by
    ext w
    simp only [A₁, A₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    cases w with
    | inl u => exact Or.inl ⟨u, rfl⟩
    | inr v =>
      refine Or.inr ⟨v.val, ?_⟩
      simp only [τ₂, glueInr, dif_neg v.property]
  have hAint : A₁ ∩ A₂ = Finset.univ.image (τ₁ ∘ φ₁) := by
    ext w
    simp only [A₁, A₂, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
      rcases hcross_eq u v hv.symm with ⟨x, rfl, _⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨φ₁ x, rfl⟩, ⟨φ₂ x, glueInr_comp_eq φ₁ φ₂ hφ₂ x⟩⟩
  have hnocross : ∀ x ∈ A₁, ∀ y ∈ A₂, H.Adj x y → x ∈ A₁ ∩ A₂ ∨ y ∈ A₁ ∩ A₂ := by
    intro x hx y hy hxy
    rw [frameGraph_glueStar_adj M₁ M₂ φ₁ φ₂ hφ₁ hge1 hge2] at hxy
    rcases hxy with ⟨u, v, _, rfl, rfl⟩ | ⟨u, v, _, rfl, rfl⟩
    · right; exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem τ₁ (Finset.mem_univ v), hy⟩
    · left; exact Finset.mem_inter.mpr ⟨hx, Finset.mem_image_of_mem τ₂ (Finset.mem_univ u)⟩
  have hdecomp := hH_union_of_no_cross H A₁ A₂ hnocross
  rw [hAun] at hdecomp
  have hfor_int : (H.induce ((A₁ ∩ A₂ : Finset _) : Set _)).IsAcyclic := by
    intro x c hc
    have hmem_range : ∀ z : {w // w ∈ A₁ ∩ A₂}, ∃ a : F, τ₁ (φ₁ a) = z.val := by
      rintro ⟨w, hw⟩
      rw [hAint, Finset.mem_image] at hw
      rcases hw with ⟨a, _, ha⟩
      exact ⟨a, ha⟩
    let emb : H.induce ((A₁ ∩ A₂ : Finset _) : Set _) ↪g (frameGraph M₁).induce (Set.range φ₁) :=
      { toFun := fun z => ⟨φ₁ (Classical.choose (hmem_range z)), ⟨_, rfl⟩⟩
        inj' := fun a b hab => by
          apply Subtype.ext
          rw [← Classical.choose_spec (hmem_range a), ← Classical.choose_spec (hmem_range b)]
          exact congrArg τ₁ (congrArg Subtype.val hab)
        map_rel_iff' := by
          intro a b
          have h1 := hadj1 (φ₁ (Classical.choose (hmem_range a))) (φ₁ (Classical.choose (hmem_range b)))
          rw [Classical.choose_spec (hmem_range a), Classical.choose_spec (hmem_range b)] at h1
          exact h1 }
    exact hfor (c.map emb.toHom) (hc.map emb.injective)
  have hneg_for : inQV (- hH H (A₁ ∩ A₂)) :=
    neg_hH_forest_inQV H (A₁ ∩ A₂).card (A₁ ∩ A₂) rfl hfor_int
  have hpair_rel : (A₁, A₂) ∈ M.rel := by
    unfold M glueStar
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter]
    exact Or.inr (Or.inl ⟨(Finset.univ, Finset.univ),
      ⟨⟨huniv1, Finset.subset_univ _⟩, ⟨huniv2, Finset.subset_univ _⟩⟩, rfl⟩)
  rcases hth1 with ⟨w₁, hw₁, q₁, hq₁, heq₁⟩
  rcases hth2 with ⟨w₂, hw₂, q₂, hq₂, heq₂⟩
  have hH1 : hH H A₁ = pushSetVec τ₁ w₁ + pushSetVec τ₁ q₁ := by
    rw [← pushSetVec_hH (frameGraph M₁) H τ₁ hτ₁ hadj1 Finset.univ, heq₁, pushSetVec_add]
  have hH2 : hH H A₂ = pushSetVec τ₂ w₂ + pushSetVec τ₂ q₂ := by
    rw [← pushSetVec_hH (frameGraph M₂) H τ₂ hτ₂ hadj2 Finset.univ, heq₂, pushSetVec_add]
  have hw1_mem : pushSetVec τ₁ w₁ ∈ Wb (M.rel : Set _) :=
    pushSetVec_mem_Wb τ₁ hτ₁ (fun p hp => by
      unfold M glueStar; simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl ⟨p, hp, rfl⟩)) hw₁
  have hw2_mem : pushSetVec τ₂ w₂ ∈ Wb (M.rel : Set _) :=
    pushSetVec_mem_Wb τ₂ hτ₂ (fun p hp => by
      unfold M glueStar; simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨p, hp, rfl⟩)) hw₂
  have ht_mem : tVec A₁ A₂ ∈ Wb (M.rel : Set _) :=
    Submodule.subset_span ⟨(A₁, A₂), hpair_rel, rfl⟩
  refine ⟨pushSetVec τ₁ w₁ + pushSetVec τ₂ w₂ - tVec A₁ A₂,
    Submodule.sub_mem _ (Submodule.add_mem _ hw1_mem hw2_mem) ht_mem,
    pushSetVec τ₁ q₁ + pushSetVec τ₂ q₂ + (- hH H (A₁ ∩ A₂)),
    inQV_add (inQV_add (pushSetVec_inQV τ₁ hτ₁ hq₁) (pushSetVec_inQV τ₂ hτ₂ hq₂)) hneg_for, ?_⟩
  rw [hdecomp, hH1, hH2]
  funext S
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

private theorem inClassC_isReflComplex {V : Type} [Fintype V] [DecidableEq V]
    {M : BHypergraph V} (hM : InClassC M) : IsReflComplex M := by
  induction hM with
  | trivial M hiso => exact IsKReflComplex.trivial M hiso
  | step _ L hL X hXL _ N hiso ih => exact IsKReflComplex.step ih L hL X hXL N hiso

private theorem subBHypergraph_frameGraph_adj {V : Type} [Fintype V] [DecidableEq V]
    (M : BHypergraph V) (W : Finset V) (u v : {x : V // x ∈ W}) :
    (frameGraph (subBHypergraph M W)).Adj u v ↔ (frameGraph M).Adj u.val v.val := by
  simp only [frameGraph, subBHypergraph, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨hne, K, ⟨hK, hKW⟩, hKeq⟩
    refine ⟨fun h => hne (Subtype.ext h), ?_⟩
    have hK_eq : K = {u.val, v.val} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have hmem : (⟨x, hKW hx⟩ : {z : V // z ∈ W}) ∈ ({u, v} : Finset _) := by
          rw [← hKeq]; simp [hx]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (congrArg Subtype.val h)
      · rintro (rfl | rfl)
        · have : u ∈ Finset.univ.filter (fun z : {z : V // z ∈ W} => z.val ∈ K) := by
            rw [hKeq]; simp
          exact (Finset.mem_filter.mp this).2
        · have : v ∈ Finset.univ.filter (fun z : {z : V // z ∈ W} => z.val ∈ K) := by
            rw [hKeq]; simp
          exact (Finset.mem_filter.mp this).2
    rwa [← hK_eq]
  · rintro ⟨hne, hmem⟩
    refine ⟨fun h => hne (congrArg Subtype.val h), {u.val, v.val}, ⟨hmem, ?_⟩, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact u.property
      · exact v.property
    · ext ⟨x, hx⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff]

private theorem subBHypergraph_basic {V : Type} [Fintype V] [DecidableEq V]
    {M : BHypergraph V} (hge : ∀ K ∈ M.edges, 2 ≤ K.card)
    {W : Finset V} (hW : W ∈ M.edges) :
    Finset.univ ∈ (subBHypergraph M W).edges ∧ ∀ K ∈ (subBHypergraph M W).edges, 2 ≤ K.card := by
  constructor
  · simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter]
    refine ⟨W, ⟨hW, Finset.Subset.refl W⟩, ?_⟩
    ext ⟨x, hx⟩; simp [hx]
  · intro K hK
    simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter] at hK
    rcases hK with ⟨K', ⟨hK', hK'W⟩, rfl⟩
    have hbij : (Finset.univ.filter (fun v : {v : V // v ∈ W} => v.val ∈ K')).card = K'.card := by
      apply Finset.card_bij (fun v _ => v.val)
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro a _ b _ h; exact Subtype.ext h
      · intro v hv; exact ⟨⟨v, hK'W hv⟩, by simp [hv], rfl⟩
    rw [hbij]
    exact hge K' hK'

private theorem isThick_subBHypergraph_of_iso {V W : Type}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {M : BHypergraph V} {N : BHypergraph W}
    (hiso : BHypergraphIso M N)
    (hM : ∀ K ∈ M.edges, IsThick (subBHypergraph M K)) :
    ∀ K ∈ N.edges, IsThick (subBHypergraph N K) := by
  rcases hiso with ⟨e, hE, hB⟩
  intro K hK
  rw [← hE] at hK
  rcases Finset.mem_image.mp hK with ⟨K₀, hK₀, rfl⟩
  let f : {v : V // v ∈ K₀} ≃ {w : W // w ∈ K₀.image e} :=
    { toFun := fun v => ⟨e v.val, Finset.mem_image_of_mem e v.property⟩
      invFun := fun w => ⟨e.symm w.val, by
        rcases Finset.mem_image.mp w.property with ⟨v, hv, hvw⟩
        simpa [← hvw] using hv⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v.val)
      right_inv := fun w => Subtype.ext (e.apply_symm_apply w.val) }
  apply isThick_of_mono f
  · intro u v
    rw [subBHypergraph_frameGraph_adj, subBHypergraph_frameGraph_adj]
    simp only [f, frameGraph, ← hE, Finset.mem_image]
    constructor
    · rintro ⟨hne, hmem⟩
      exact ⟨fun h => hne (e.injective h), {u.val, v.val}, hmem, by ext x; simp⟩
    · rintro ⟨hne, T, hT, hTeq⟩
      refine ⟨fun h => hne (congrArg e h), ?_⟩
      have hT_eq : T = {u.val, v.val} := by
        apply Finset.image_injective e.injective
        rw [hTeq]; ext x; simp
      rwa [← hT_eq]
  · intro p hp
    simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter, ← hB] at hp ⊢
    rcases hp with ⟨⟨a, b⟩, ⟨hab, ha, hb⟩, rfl⟩
    refine ⟨(a.image e, b.image e), ⟨⟨(a, b), hab, rfl⟩,
      Finset.image_subset_image ha, Finset.image_subset_image hb⟩, ?_⟩
    apply Prod.ext
    · ext ⟨w, hw⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, ha hv⟩, hv, rfl⟩
      · rintro ⟨v, hv, hvw⟩
        have hwe : w = e v.val := congrArg Subtype.val hvw.symm
        rw [hwe]; exact ⟨v.val, hv, rfl⟩
    · ext ⟨w, hw⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, hb hv⟩, hv, rfl⟩
      · rintro ⟨v, hv, hvw⟩
        have hwe : w = e v.val := congrArg Subtype.val hvw.symm
        rw [hwe]; exact ⟨v.val, hv, rfl⟩
  · exact hM K₀ hK₀

private theorem isThick_of_sub_univ {V : Type} [Fintype V] [DecidableEq V]
    {M : BHypergraph V} (h : IsThick (subBHypergraph M Finset.univ)) : IsThick M := by
  let e : {v : V // v ∈ (Finset.univ : Finset V)} ≃ V :=
    Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
  apply isThick_of_mono e
  · intro u v
    exact subBHypergraph_frameGraph_adj M Finset.univ u v
  · intro p hp
    simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter] at hp
    rcases hp with ⟨⟨a, b⟩, ⟨hab, _, _⟩, rfl⟩
    have ha : (Finset.univ.filter (fun v : {v : V // v ∈ (Finset.univ : Finset V)} => v.val ∈ a)).image e = a := by
      ext x; simp [e]
    have hb : (Finset.univ.filter (fun v : {v : V // v ∈ (Finset.univ : Finset V)} => v.val ∈ b)).image e = b := by
      ext x; simp [e]
    rw [ha, hb]
    exact hab
  · exact h

theorem prove_claim_12 : claim_12 := by
  have hmain : ∀ {V : Type} [Fintype V] [DecidableEq V] {M : BHypergraph V},
      InClassC M → ∀ K ∈ M.edges, IsThick (subBHypergraph M K) := by
    intro V _ _ M hM
    induction hM with
    | @trivial V₀ _ _ M₀ hiso =>
      apply isThick_subBHypergraph_of_iso hiso
      intro K hK
      simp only [trivialReflComplex, trivialKReflComplex, Finset.mem_singleton] at hK
      subst hK
      refine ⟨0, Submodule.zero_mem _, 0, inQV_zero, ?_⟩
      rw [add_zero]
      let u0 : {v : Fin 2 // v ∈ (Finset.univ : Finset (Fin 2))} := ⟨0, Finset.mem_univ 0⟩
      let u1 : {v : Fin 2 // v ∈ (Finset.univ : Finset (Fin 2))} := ⟨1, Finset.mem_univ 1⟩
      have huniv : (Finset.univ : Finset {v : Fin 2 // v ∈ (Finset.univ : Finset (Fin 2))}) = {u0, u1} := by
        ext ⟨x, hx⟩; fin_cases x <;> simp [u0, u1]
      rw [huniv]
      have hadj01 : (frameGraph (subBHypergraph trivialReflComplex Finset.univ)).Adj u0 u1 := by
        rw [subBHypergraph_frameGraph_adj]
        refine ⟨by decide, ?_⟩
        have h01 : ({0, 1} : Finset (Fin 2)) = Finset.univ := by ext x; fin_cases x <;> simp
        rw [h01]; simp [trivialReflComplex, trivialKReflComplex]
      exact hH_edge _ hadj01
    | @step V₀ W₀ _ _ _ _ M₀ hM₀ L hL X hXL hfor N hiso ih =>
      apply isThick_subBHypergraph_of_iso hiso
      let R := rOp M₀ L X hXL
      let φ₁ : {v : V₀ // v ∈ X} → V₀ := fun x => x.val
      let φ₂ : {v : V₀ // v ∈ X} → {v : V₀ // v ∈ L} := fun x => ⟨x.val, hXL x.property⟩
      let τ₁ := glueInl (V₁ := V₀) φ₂
      let τ₂ := glueInr φ₁ φ₂
      have hφ₁ : Function.Injective φ₁ := fun a b h => Subtype.ext h
      have hφ₂ : Function.Injective φ₂ := fun a b h =>
        Subtype.ext (congrArg (Subtype.val : {v : V₀ // v ∈ L} → V₀) h)
      have hτ₁ : Function.Injective τ₁ := Sum.inl_injective
      have hτ₂ : Function.Injective τ₂ := glueInr_inj φ₁ φ₂ hφ₁
      have hbasic_M₀ := isKReflComplex_basic (inClassC_isReflComplex hM₀)
      have hbasic_L := subBHypergraph_basic hbasic_M₀.2 hL
      have hcross_eq : ∀ (u : V₀) (v : {x : V₀ // x ∈ L}),
          τ₁ u = τ₂ v → u = v.val ∧ u ∈ X := by
        intro u v huv
        by_cases hv : v ∈ Finset.univ.image φ₂
        · simp only [τ₁, τ₂, glueInl, glueInr, dif_pos hv] at huv
          have hspec := Classical.choose_spec (Finset.mem_image.mp hv)
          have hchoose : (Classical.choose (Finset.mem_image.mp hv)).val = u := (Sum.inl.inj huv).symm
          have hveq : (Classical.choose (Finset.mem_image.mp hv)).val = v.val :=
            congrArg Subtype.val hspec.2
          exact ⟨hchoose.symm.trans hveq, hchoose ▸ (Classical.choose (Finset.mem_image.mp hv)).property⟩
        · simp only [τ₁, τ₂, glueInl, glueInr, dif_neg hv] at huv
          exact absurd huv Sum.inl_ne_inr
      have hadj_τ₁ : ∀ u v : V₀, (frameGraph M₀).Adj u v ↔ (frameGraph R).Adj (τ₁ u) (τ₁ v) := by
        intro u v
        dsimp only [R, rOp]
        rw [frameGraph_glueStar_adj M₀ (subBHypergraph M₀ L) φ₁ φ₂ hφ₁ hbasic_M₀.2 hbasic_L.2]
        constructor
        · intro h; exact Or.inl ⟨u, v, h, rfl, rfl⟩
        · rintro (⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩)
          · rw [← hτ₁ ha, ← hτ₁ hb]; exact hab
          · rw [subBHypergraph_frameGraph_adj] at hab
            rw [(hcross_eq u a ha.symm).1, (hcross_eq v b hb.symm).1]
            exact hab
      have hadj_τ₂ : ∀ u v : {x : V₀ // x ∈ L},
          (frameGraph M₀).Adj u.val v.val ↔ (frameGraph R).Adj (τ₂ u) (τ₂ v) := by
        intro u v
        dsimp only [R, rOp]
        rw [frameGraph_glueStar_adj M₀ (subBHypergraph M₀ L) φ₁ φ₂ hφ₁ hbasic_M₀.2 hbasic_L.2]
        constructor
        · intro h; exact Or.inr ⟨u, v, (subBHypergraph_frameGraph_adj M₀ L u v).mpr h, rfl, rfl⟩
        · rintro (⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩)
          · rw [← (hcross_eq a u ha).1, ← (hcross_eq b v hb).1]; exact hab
          · rw [← hτ₂ ha, ← hτ₂ hb]
            exact (subBHypergraph_frameGraph_adj M₀ L a b).mp hab
      intro K hK
      have hK' := hK
      unfold R rOp glueStar at hK'
      simp only [subBHypergraph, Finset.mem_union, Finset.mem_image, Finset.mem_product,
        Finset.mem_filter] at hK'
      rcases hK' with (⟨K₁, hK₁, rfl⟩ | ⟨K₂, ⟨K', ⟨hK', hK'L⟩, rfl⟩, rfl⟩) |
          ⟨⟨K₁, K₂⟩, ⟨⟨hK₁, hXK₁⟩, ⟨⟨K', ⟨hK', hK'L⟩, rfl⟩, hXK₂⟩⟩, rfl⟩
      · -- Case 1: K = K₁.image τ₁
        let f_fun : {v : V₀ // v ∈ K₁} → {w // w ∈ K₁.image τ₁} :=
          fun v => ⟨τ₁ v.val, Finset.mem_image_of_mem τ₁ v.property⟩
        have hf_bij : Function.Bijective f_fun := by
          constructor
          · intro a b hab; exact Subtype.ext (hτ₁ (congrArg Subtype.val hab))
          · intro ⟨w, hw⟩
            rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
            exact ⟨⟨v, hv⟩, rfl⟩
        let e := Equiv.ofBijective f_fun hf_bij
        apply isThick_of_mono e
        · intro u v
          rw [subBHypergraph_frameGraph_adj, subBHypergraph_frameGraph_adj]
          exact hadj_τ₁ u.val v.val
        · intro p hp
          simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter] at hp ⊢
          rcases hp with ⟨⟨a, b⟩, ⟨hab, ha, hb⟩, rfl⟩
          refine ⟨(a.image τ₁, b.image τ₁), ⟨?_,
            Finset.image_subset_image ha, Finset.image_subset_image hb⟩, ?_⟩
          · unfold rOp glueStar
            simp only [Finset.mem_union, Finset.mem_image]
            exact Or.inl (Or.inl ⟨(a, b), hab, rfl⟩)
          · apply Prod.ext
            · ext ⟨w, hw⟩
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, e,
                Equiv.ofBijective_apply, f_fun]
              constructor
              · rintro ⟨v, hv, rfl⟩
                exact ⟨⟨v, ha hv⟩, hv, rfl⟩
              · rintro ⟨v, hv, hvw⟩
                have hwe : w = τ₁ v.val := congrArg Subtype.val hvw.symm
                rw [hwe]; exact ⟨v.val, hv, rfl⟩
            · ext ⟨w, hw⟩
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, e,
                Equiv.ofBijective_apply, f_fun]
              constructor
              · rintro ⟨v, hv, rfl⟩
                exact ⟨⟨v, hb hv⟩, hv, rfl⟩
              · rintro ⟨v, hv, hvw⟩
                have hwe : w = τ₁ v.val := congrArg Subtype.val hvw.symm
                rw [hwe]; exact ⟨v.val, hv, rfl⟩
        · exact ih K₁ hK₁
      · -- Case 2: K = (filter K').image τ₂
        let S₂ : Finset {v : V₀ // v ∈ L} := Finset.univ.filter (fun v => v.val ∈ K')
        let f_fun : {v : V₀ // v ∈ K'} → {w // w ∈ S₂.image τ₂} :=
          fun v => ⟨τ₂ ⟨v.val, hK'L v.property⟩,
            Finset.mem_image_of_mem τ₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩)⟩
        have hf_bij : Function.Bijective f_fun := by
          constructor
          · intro a b hab
            exact Subtype.ext (congrArg (Subtype.val : {x : V₀ // x ∈ L} → V₀) (hτ₂ (congrArg Subtype.val hab)))
          · intro ⟨w, hw⟩
            rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
            exact ⟨⟨u.val, (Finset.mem_filter.mp hu).2⟩, rfl⟩
        let e := Equiv.ofBijective f_fun hf_bij
        apply isThick_of_mono e
        · intro u v
          rw [subBHypergraph_frameGraph_adj, subBHypergraph_frameGraph_adj]
          exact hadj_τ₂ ⟨u.val, hK'L u.property⟩ ⟨v.val, hK'L v.property⟩
        · intro p hp
          simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter] at hp ⊢
          rcases hp with ⟨⟨a, b⟩, ⟨hab, ha, hb⟩, rfl⟩
          let aL : Finset {v : V₀ // v ∈ L} := Finset.univ.filter (fun v => v.val ∈ a)
          let bL : Finset {v : V₀ // v ∈ L} := Finset.univ.filter (fun v => v.val ∈ b)
          have haS : aL ⊆ S₂ := fun v hv =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha (Finset.mem_filter.mp hv).2⟩
          have hbS : bL ⊆ S₂ := fun v hv =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb (Finset.mem_filter.mp hv).2⟩
          refine ⟨(aL.image τ₂, bL.image τ₂), ⟨?_,
            Finset.image_subset_image haS, Finset.image_subset_image hbS⟩, ?_⟩
          · unfold rOp glueStar
            simp only [Finset.mem_union, Finset.mem_image]
            refine Or.inl (Or.inr ⟨(aL, bL), ?_, rfl⟩)
            simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter]
            exact ⟨(a, b), ⟨hab, Finset.Subset.trans ha hK'L, Finset.Subset.trans hb hK'L⟩, rfl⟩
          · apply Prod.ext
            · ext ⟨w, hw⟩
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, e,
                Equiv.ofBijective_apply, f_fun, aL]
              constructor
              · rintro ⟨u, hu, rfl⟩
                exact ⟨⟨u.val, ha hu⟩, hu, rfl⟩
              · rintro ⟨v, hv, hvw⟩
                have hwe : w = τ₂ ⟨v.val, hK'L v.property⟩ := congrArg Subtype.val hvw.symm
                rw [hwe]; exact ⟨⟨v.val, hK'L v.property⟩, hv, rfl⟩
            · ext ⟨w, hw⟩
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, e,
                Equiv.ofBijective_apply, f_fun, bL]
              constructor
              · rintro ⟨u, hu, rfl⟩
                exact ⟨⟨u.val, hb hu⟩, hu, rfl⟩
              · rintro ⟨v, hv, hvw⟩
                have hwe : w = τ₂ ⟨v.val, hK'L v.property⟩ := congrArg Subtype.val hvw.symm
                rw [hwe]; exact ⟨⟨v.val, hK'L v.property⟩, hv, rfl⟩
        · exact ih K' hK'
      · -- Case 3: K = K₁.image τ₁ ∪ (filter K').image τ₂
        let S₂ : Finset {v : V₀ // v ∈ L} := Finset.univ.filter (fun v => v.val ∈ K')
        have hXK₁' : X ⊆ K₁ := fun x hx =>
          hXK₁ (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
        have hXK' : X ⊆ K' := fun x hx => by
          have hmem : (⟨x, hXL hx⟩ : {v : V₀ // v ∈ L}) ∈ S₂ :=
            hXK₂ (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
          exact (Finset.mem_filter.mp hmem).2
        let M₁ := subBHypergraph M₀ K₁
        let M₂ := subBHypergraph M₀ K'
        let ψ₁ : {v : V₀ // v ∈ X} → {v : V₀ // v ∈ K₁} := fun x => ⟨x.val, hXK₁' x.property⟩
        let ψ₂ : {v : V₀ // v ∈ X} → {v : V₀ // v ∈ K'} := fun x => ⟨x.val, hXK' x.property⟩
        have hψ₁ : Function.Injective ψ₁ := fun a b h =>
          Subtype.ext (congrArg (Subtype.val : {v : V₀ // v ∈ K₁} → V₀) h)
        have hψ₂ : Function.Injective ψ₂ := fun a b h =>
          Subtype.ext (congrArg (Subtype.val : {v : V₀ // v ∈ K'} → V₀) h)
        have hbasic1 := subBHypergraph_basic hbasic_M₀.2 hK₁
        have hbasic2 := subBHypergraph_basic hbasic_M₀.2 hK'
        have hfor₁ : SpansForest (frameGraph M₁) (Set.range ψ₁) := by
          intro x c hc
          let emb : (frameGraph M₁).induce (Set.range ψ₁) ↪g (frameGraph M₀).induce (X : Set V₀) :=
            { toFun := fun z => ⟨z.val.val, by
                rcases z.property with ⟨a, ha⟩
                rw [← congrArg Subtype.val ha]; exact a.property⟩
              inj' := fun a b h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : {v : V₀ // v ∈ X} → V₀) h))
              map_rel_iff' := by
                intro a b
                simp only [SimpleGraph.induce_adj]
                exact (subBHypergraph_frameGraph_adj M₀ K₁ a.val b.val).symm }
          exact hfor (c.map emb.toHom) (hc.map emb.injective)
        have hG_thick : IsThick (glueStar M₁ M₂ ψ₁ ψ₂) :=
          isThick_glueStar_corrected M₁ M₂ ψ₁ ψ₂ (ih K₁ hK₁) (ih K' hK')
            hbasic1.1 hbasic2.1 hbasic1.2 hbasic2.2 hψ₁ hψ₂
            (fun a b => by rw [subBHypergraph_frameGraph_adj, subBHypergraph_frameGraph_adj]) hfor₁
        let K_un := K₁.image τ₁ ∪ S₂.image τ₂
        let f_fun : GlueVert (V₁ := {v : V₀ // v ∈ K₁}) ψ₂ → {w // w ∈ K_un} := fun g =>
          match g with
          | Sum.inl u => ⟨τ₁ u.val, Finset.mem_union_left _ (Finset.mem_image_of_mem τ₁ u.property)⟩
          | Sum.inr v => ⟨τ₂ ⟨v.val.val, hK'L v.val.property⟩,
              Finset.mem_union_right _ (Finset.mem_image_of_mem τ₂
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.val.property⟩))⟩
        have hnotX : ∀ v : {v : {x : V₀ // x ∈ K'} // v ∉ Finset.univ.image ψ₂},
            v.val.val ∉ X := by
          intro v hx
          apply v.property
          exact Finset.mem_image.mpr ⟨⟨v.val.val, hx⟩, Finset.mem_univ _, rfl⟩
        have hf_bij : Function.Bijective f_fun := by
          constructor
          · intro a b hab
            cases a with
            | inl u₁ =>
              cases b with
              | inl u₂ => exact congrArg Sum.inl (Subtype.ext (hτ₁ (congrArg Subtype.val hab)))
              | inr v₂ =>
                have hcr := hcross_eq u₁.val ⟨v₂.val.val, hK'L v₂.val.property⟩ (congrArg Subtype.val hab)
                exact absurd (hcr.1 ▸ hcr.2) (hnotX v₂)
            | inr v₁ =>
              cases b with
              | inl u₂ =>
                have hcr := hcross_eq u₂.val ⟨v₁.val.val, hK'L v₁.val.property⟩ (congrArg Subtype.val hab).symm
                exact absurd (hcr.1 ▸ hcr.2) (hnotX v₁)
              | inr v₂ =>
                have hv := hτ₂ (congrArg Subtype.val hab)
                exact congrArg Sum.inr (Subtype.ext (Subtype.ext (congrArg (Subtype.val : {x : V₀ // x ∈ L} → V₀) hv)))
          · intro ⟨w, hw⟩
            rcases Finset.mem_union.mp hw with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨u, hu, rfl⟩
              exact ⟨Sum.inl ⟨u, hu⟩, rfl⟩
            · rcases Finset.mem_image.mp h2 with ⟨u, hu, rfl⟩
              have huK' : u.val ∈ K' := (Finset.mem_filter.mp hu).2
              by_cases huX : u.val ∈ X
              · refine ⟨Sum.inl ⟨u.val, hXK₁' huX⟩, Subtype.ext ?_⟩
                exact (glueInr_comp_eq φ₁ φ₂ hφ₂ ⟨u.val, huX⟩).symm
              · have hnotim : (⟨u.val, huK'⟩ : {x : V₀ // x ∈ K'}) ∉ Finset.univ.image ψ₂ := by
                  intro hmem
                  rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
                  exact huX (congrArg Subtype.val hx ▸ x.property)
                exact ⟨Sum.inr ⟨⟨u.val, huK'⟩, hnotim⟩, rfl⟩
        let e := Equiv.ofBijective f_fun hf_bij
        have he_inl : ∀ u : {v : V₀ // v ∈ K₁}, (e (glueInl ψ₂ u)).val = τ₁ u.val := fun _ => rfl
        have he_inr : ∀ v : {v : V₀ // v ∈ K'},
            (e (glueInr ψ₁ ψ₂ v)).val = τ₂ ⟨v.val, hK'L v.property⟩ := by
          intro v
          by_cases hv : v ∈ Finset.univ.image ψ₂
          · simp only [glueInr, dif_pos hv, e, Equiv.ofBijective_apply, f_fun]
            have hspec := Classical.choose_spec (Finset.mem_image.mp hv)
            let x := Classical.choose (Finset.mem_image.mp hv)
            have hxv : x.val = v.val := congrArg Subtype.val hspec.2
            have hcmp := glueInr_comp_eq φ₁ φ₂ hφ₂ x
            have hφ2x : φ₂ x = ⟨v.val, hK'L v.property⟩ := Subtype.ext hxv
            dsimp only [τ₁, τ₂]
            rw [← hφ2x, hcmp]
          · simp only [glueInr, dif_neg hv, e, Equiv.ofBijective_apply, f_fun]
        apply isThick_of_mono e
        · intro x y
          rw [subBHypergraph_frameGraph_adj,
            frameGraph_glueStar_adj M₁ M₂ ψ₁ ψ₂ hψ₁ hbasic1.2 hbasic2.2]
          dsimp only [rOp]
          rw [frameGraph_glueStar_adj M₀ (subBHypergraph M₀ L) φ₁ φ₂ hφ₁ hbasic_M₀.2 hbasic_L.2]
          constructor
          · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩)
            · left
              rw [subBHypergraph_frameGraph_adj] at huv
              exact ⟨u.val, v.val, huv, (he_inl u).symm, (he_inl v).symm⟩
            · right
              rw [subBHypergraph_frameGraph_adj] at huv
              exact ⟨⟨u.val, hK'L u.property⟩, ⟨v.val, hK'L v.property⟩,
                (subBHypergraph_frameGraph_adj M₀ L _ _).mpr huv,
                (he_inr u).symm, (he_inr v).symm⟩
          · rintro (⟨u, v, huv, hu, hv⟩ | ⟨u, v, huv, hu, hv⟩)
            · have hxu : u ∈ K₁ := by
                cases x with
                | inl a =>
                  have ha := hτ₁ (hu.trans (he_inl a))
                  rw [ha]; exact a.property
                | inr b =>
                  have hcr := hcross_eq u ⟨b.val.val, hK'L b.val.property⟩ hu
                  exact hXK₁' hcr.2
              have hyv : v ∈ K₁ := by
                cases y with
                | inl a =>
                  have ha := hτ₁ (hv.trans (he_inl a))
                  rw [ha]; exact a.property
                | inr b =>
                  have hcr := hcross_eq v ⟨b.val.val, hK'L b.val.property⟩ hv
                  exact hXK₁' hcr.2
              left
              refine ⟨⟨u, hxu⟩, ⟨v, hyv⟩, (subBHypergraph_frameGraph_adj M₀ K₁ _ _).mpr huv,
                e.injective (Subtype.ext ((he_inl ⟨u, hxu⟩).trans hu)),
                e.injective (Subtype.ext ((he_inl ⟨v, hyv⟩).trans hv))⟩
            · rw [subBHypergraph_frameGraph_adj] at huv
              have hxu : u.val ∈ K' := by
                cases x with
                | inl a =>
                  have hcr := hcross_eq a.val u hu.symm
                  rw [← hcr.1]; exact hXK' hcr.2
                | inr b =>
                  have hb := hτ₂ (hu.trans rfl)
                  rw [congrArg Subtype.val hb]; exact b.val.property
              have hyv : v.val ∈ K' := by
                cases y with
                | inl a =>
                  have hcr := hcross_eq a.val v hv.symm
                  rw [← hcr.1]; exact hXK' hcr.2
                | inr b =>
                  have hb := hτ₂ (hv.trans rfl)
                  rw [congrArg Subtype.val hb]; exact b.val.property
              right
              refine ⟨⟨u.val, hxu⟩, ⟨v.val, hyv⟩, (subBHypergraph_frameGraph_adj M₀ K' _ _).mpr huv,
                e.injective (Subtype.ext ((he_inr ⟨u.val, hxu⟩).trans hu)),
                e.injective (Subtype.ext ((he_inr ⟨v.val, hyv⟩).trans hv))⟩
        · have him1 : ∀ a : Finset V₀, a ⊆ K₁ →
              ((Finset.univ.filter (fun v : {v : V₀ // v ∈ K₁} => v.val ∈ a)).image (glueInl ψ₂)).image e =
              Finset.univ.filter (fun w : {w // w ∈ K_un} => w.val ∈ a.image τ₁) := by
            intro a ha
            ext ⟨w, hw⟩
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨g, ⟨v, hv, rfl⟩, hgw⟩
              have hwe : w = τ₁ v.val := (congrArg Subtype.val hgw).symm.trans (he_inl v)
              rw [hwe]; exact ⟨v.val, hv, rfl⟩
            · rintro ⟨v, hv, rfl⟩
              exact ⟨glueInl ψ₂ ⟨v, ha hv⟩, ⟨⟨v, ha hv⟩, hv, rfl⟩, Subtype.ext (he_inl ⟨v, ha hv⟩)⟩
          have him2 : ∀ b : Finset V₀, b ⊆ K' →
              ((Finset.univ.filter (fun v : {v : V₀ // v ∈ K'} => v.val ∈ b)).image (glueInr ψ₁ ψ₂)).image e =
              Finset.univ.filter (fun w : {w // w ∈ K_un} =>
                w.val ∈ (Finset.univ.filter (fun v : {v : V₀ // v ∈ L} => v.val ∈ b)).image τ₂) := by
            intro b hb
            ext ⟨w, hw⟩
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨g, ⟨v, hv, rfl⟩, hgw⟩
              have hwe : w = τ₂ ⟨v.val, hK'L v.property⟩ :=
                (congrArg Subtype.val hgw).symm.trans (he_inr v)
              rw [hwe]; exact ⟨⟨v.val, hK'L v.property⟩, hv, rfl⟩
            · rintro ⟨v, hv, rfl⟩
              exact ⟨glueInr ψ₁ ψ₂ ⟨v.val, hb hv⟩, ⟨⟨v.val, hb hv⟩, hv, rfl⟩,
                Subtype.ext (he_inr ⟨v.val, hb hv⟩)⟩
          intro p hp
          unfold glueStar at hp
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hp
          rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | (⟨⟨a, b⟩, ⟨⟨ha, hXa⟩, ⟨hb, hXb⟩⟩, rfl⟩ |
              ⟨q, ⟨⟨a, b⟩, ⟨⟨ha, hXa⟩, ⟨hb, hXb⟩⟩, rfl⟩, rfl⟩)
          · simp only [M₁, subBHypergraph, Finset.mem_image, Finset.mem_filter] at hq
            rcases hq with ⟨⟨a, b⟩, ⟨hab, ha, hb⟩, rfl⟩
            simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter]
            refine ⟨(a.image τ₁, b.image τ₁), ⟨?_,
              Finset.Subset.trans (Finset.image_subset_image ha) Finset.subset_union_left,
              Finset.Subset.trans (Finset.image_subset_image hb) Finset.subset_union_left⟩, ?_⟩
            · unfold rOp glueStar; simp only [Finset.mem_union, Finset.mem_image]
              exact Or.inl (Or.inl ⟨(a, b), hab, rfl⟩)
            · exact Prod.ext (him1 a ha).symm (him1 b hb).symm
          · simp only [M₂, subBHypergraph, Finset.mem_image, Finset.mem_filter] at hq
            rcases hq with ⟨⟨a, b⟩, ⟨hab, ha, hb⟩, rfl⟩
            simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter]
            let aL := Finset.univ.filter (fun v : {v : V₀ // v ∈ L} => v.val ∈ a)
            let bL := Finset.univ.filter (fun v : {v : V₀ // v ∈ L} => v.val ∈ b)
            refine ⟨(aL.image τ₂, bL.image τ₂), ⟨?_,
              Finset.Subset.trans (Finset.image_subset_image (fun v hv =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha (Finset.mem_filter.mp hv).2⟩))
                Finset.subset_union_right,
              Finset.Subset.trans (Finset.image_subset_image (fun v hv =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb (Finset.mem_filter.mp hv).2⟩))
                Finset.subset_union_right⟩, ?_⟩
            · unfold rOp glueStar; simp only [Finset.mem_union, Finset.mem_image]
              refine Or.inl (Or.inr ⟨(aL, bL), ?_, rfl⟩)
              simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter]
              exact ⟨(a, b), ⟨hab, Finset.Subset.trans ha hK'L, Finset.Subset.trans hb hK'L⟩, rfl⟩
            · exact Prod.ext (him2 a ha).symm (him2 b hb).symm
          · simp only [M₁, M₂, subBHypergraph, Finset.mem_image, Finset.mem_filter] at ha hb
            rcases ha with ⟨a₀, ⟨ha₀, ha₀K₁⟩, rfl⟩
            rcases hb with ⟨b₀, ⟨hb₀, hb₀K'⟩, rfl⟩
            let bL := Finset.univ.filter (fun v : {v : V₀ // v ∈ L} => v.val ∈ b₀)
            have hXa₀ : Finset.univ.image φ₁ ⊆ a₀ := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
              exact (Finset.mem_filter.mp (hXa (Finset.mem_image_of_mem ψ₁ (Finset.mem_univ z)))).2
            have hXbL : Finset.univ.image φ₂ ⊆ bL := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp (hXb (Finset.mem_image_of_mem ψ₂ (Finset.mem_univ z)))).2⟩
            simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter]
            refine ⟨(a₀.image τ₁, bL.image τ₂), ⟨?_,
              Finset.Subset.trans (Finset.image_subset_image ha₀K₁) Finset.subset_union_left,
              Finset.Subset.trans (Finset.image_subset_image (fun v hv =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀K' (Finset.mem_filter.mp hv).2⟩))
                Finset.subset_union_right⟩, ?_⟩
            · unfold rOp glueStar
              simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter]
              refine Or.inr (Or.inl ⟨(a₀, bL), ⟨⟨ha₀, hXa₀⟩, ⟨?_, hXbL⟩⟩, rfl⟩)
              simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter]
              exact ⟨b₀, ⟨hb₀, Finset.Subset.trans hb₀K' hK'L⟩, rfl⟩
            · exact Prod.ext (him1 a₀ ha₀K₁).symm (him2 b₀ hb₀K').symm
          · simp only [M₁, M₂, subBHypergraph, Finset.mem_image, Finset.mem_filter] at ha hb
            rcases ha with ⟨a₀, ⟨ha₀, ha₀K₁⟩, rfl⟩
            rcases hb with ⟨b₀, ⟨hb₀, hb₀K'⟩, rfl⟩
            let bL := Finset.univ.filter (fun v : {v : V₀ // v ∈ L} => v.val ∈ b₀)
            have hXa₀ : Finset.univ.image φ₁ ⊆ a₀ := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
              exact (Finset.mem_filter.mp (hXa (Finset.mem_image_of_mem ψ₁ (Finset.mem_univ z)))).2
            have hXbL : Finset.univ.image φ₂ ⊆ bL := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp (hXb (Finset.mem_image_of_mem ψ₂ (Finset.mem_univ z)))).2⟩
            simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter]
            refine ⟨(bL.image τ₂, a₀.image τ₁), ⟨?_,
              Finset.Subset.trans (Finset.image_subset_image (fun v hv =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀K' (Finset.mem_filter.mp hv).2⟩))
                Finset.subset_union_right,
              Finset.Subset.trans (Finset.image_subset_image ha₀K₁) Finset.subset_union_left⟩, ?_⟩
            · unfold rOp glueStar
              simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter]
              refine Or.inr (Or.inr ⟨(a₀.image τ₁, bL.image τ₂),
                ⟨(a₀, bL), ⟨⟨ha₀, hXa₀⟩, ⟨?_, hXbL⟩⟩, rfl⟩, rfl⟩)
              simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter]
              exact ⟨b₀, ⟨hb₀, Finset.Subset.trans hb₀K' hK'L⟩, rfl⟩
            · exact Prod.ext (him2 b₀ hb₀K').symm (him1 a₀ ha₀K₁).symm
        · exact hG_thick
  intro V _ _ M hMC
  have hall := hmain hMC
  refine ⟨hall, ?_⟩
  have huniv : Finset.univ ∈ M.edges := (isKReflComplex_basic (inClassC_isReflComplex hMC)).1
  exact isThick_of_sub_univ (hall Finset.univ huniv)

theorem prove_claim_13 : claim_13 := by
  intro V _ _ H ⟨M, hMC, hH⟩
  exact ⟨M, inClassC_isReflComplex hMC, (prove_claim_12 V M hMC).2, hH⟩


-- ============================================================
-- Part 9: Wave 2B — Entropy/Sidorenko Helpers, Prop 3.1, Lem 3.1, Thm 1, Thm 2
-- ============================================================

private theorem finProb_ext {α : Type} [Fintype α] {μ ν : FinProb α}
    (h : ∀ x : α, μ.p x = ν.p x) : μ = ν := by
  cases μ; cases ν
  congr
  funext x
  exact h x

private theorem relEntropy_transportDist {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (μ ν : FinProb α) :
    relEntropy (transportDist e μ) (transportDist e ν) = relEntropy μ ν := by
  unfold relEntropy transportDist
  exact Equiv.sum_comp e.symm (fun x => if μ.p x = 0 then 0 else (Real.log (μ.p x) - Real.log (ν.p x)) * μ.p x)

private theorem transportDist_unifDist {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) :
    transportDist e (unifDist α) = unifDist β := by
  apply finProb_ext
  intro y
  simp [transportDist, unifDist, Fintype.card_congr e]

private theorem absCont_unifDist {α : Type} [Fintype α] [Nonempty α] (μ : FinProb α) :
    AbsCont μ (unifDist α) := by
  intro x hx
  exfalso
  simp only [unifDist, one_div, inv_eq_zero, Nat.cast_eq_zero] at hx
  exact Fintype.card_ne_zero hx

private theorem relEntropy_nonneg_unif {α : Type} [Fintype α] [Nonempty α] (μ : FinProb α) :
    0 ≤ relEntropy μ (unifDist α) :=
  relEntropy_nonneg μ (unifDist α) (absCont_unifDist μ)

private theorem relEntropy_card_one {α : Type} [Fintype α] (h1 : Fintype.card α = 1)
    (μ ν : FinProb α) : relEntropy μ ν = 0 := by
  rcases Fintype.card_eq_one_iff.mp h1 with ⟨a, ha⟩
  have huniv : (Finset.univ : Finset α) = {a} := by
    ext x; simp [ha x]
  have hμa : μ.p a = 1 := by
    have := μ.sum_eq; rw [huniv, Finset.sum_singleton] at this; exact this
  have hνa : ν.p a = 1 := by
    have := ν.sum_eq; rw [huniv, Finset.sum_singleton] at this; exact this
  unfold relEntropy
  rw [huniv, Finset.sum_singleton, hμa, hνa]
  simp

private theorem pushDist_comp {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (μ : FinProb α) (f : α → β) (g : β → γ) :
    pushDist (pushDist μ f) g = pushDist μ (g ∘ f) := by
  classical
  apply finProb_ext
  intro z
  dsimp only [pushDist, Function.comp_apply]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨f x, hx, rfl⟩
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
    exact hab (hxa.symm.trans hxb)

private theorem pushDist_transportDist {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] (e : α ≃ β) (μ : FinProb α) (g : β → γ) :
    pushDist (transportDist e μ) g = pushDist μ (g ∘ e) := by
  apply finProb_ext
  intro z
  dsimp only [pushDist, transportDist, Function.comp_apply]
  refine Finset.sum_bij (fun y _ => e.symm y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rwa [e.apply_symm_apply]
  · intro a _ b _ h; exact e.symm.injective h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, e.symm_apply_apply x⟩
  · intro _ _; rfl

private theorem pushDist_equiv_eq_transportDist {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (μ : FinProb α) :
    pushDist μ e = transportDist e μ := by
  apply finProb_ext
  intro y
  dsimp only [pushDist, transportDist]
  have hflt : Finset.univ.filter (fun x : α => e x = y) = {e.symm y} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => e.injective (h.trans (e.apply_symm_apply y).symm),
      fun h => by rw [h, e.apply_symm_apply]⟩
  rw [hflt, Finset.sum_singleton]

private theorem unifFuncDist_measPres_comp {V S : Type} [Fintype V] [Fintype S]
    [DecidableEq V] [DecidableEq S] (m : ℕ) (hm : 0 < m)
    (β : S → V) (hβ : Function.Injective β) :
    IsMeasPres (unifFuncDist V m hm) (unifFuncDist S m hm) (fun φ => φ ∘ β) := by
  intro ψ
  let T : Finset V := Finset.univ.image β
  have hT_card : T.card = Fintype.card S := by
    rw [Finset.card_image_of_injective _ hβ, Finset.card_univ]
  have hS_le : Fintype.card S ≤ Fintype.card V := Fintype.card_le_of_injective β hβ
  have hcompl_card : Fintype.card {v : V // v ∉ T} = Fintype.card V - Fintype.card S := by
    have h1 : Fintype.card {v : V // v ∉ T} = (Finset.univ.filter (fun v : V => v ∉ T)).card :=
      Fintype.card_subtype _
    rw [h1]
    have h2 : Finset.univ.filter (fun v : V => v ∉ T) = Finset.univ \ T := by ext x; simp
    rw [h2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hT_card]
  have hfib_card : (Finset.univ.filter (fun φ : V → Fin m => φ ∘ β = ψ)).card =
      m ^ (Fintype.card V - Fintype.card S) := by
    let e : {φ : V → Fin m // φ ∘ β = ψ} ≃ ({v : V // v ∉ T} → Fin m) :=
      { toFun := fun φ v => φ.val v.val
        invFun := fun χ =>
          ⟨fun v => if h : v ∈ T then ψ (Classical.choose (Finset.mem_image.mp h)) else χ ⟨v, h⟩, by
            funext s
            have hmem : β s ∈ T := Finset.mem_image_of_mem β (Finset.mem_univ s)
            simp only [Function.comp_apply, dif_pos hmem]
            have hspec := Classical.choose_spec (Finset.mem_image.mp hmem)
            rw [hβ hspec.2]⟩
        left_inv := fun ⟨φ, hφ⟩ => by
          apply Subtype.ext
          funext v
          by_cases hv : v ∈ T
          · simp only [dif_pos hv]
            have hspec := Classical.choose_spec (Finset.mem_image.mp hv)
            have hval := congrFun hφ (Classical.choose (Finset.mem_image.mp hv))
            simpa only [Function.comp_apply, hspec.2] using hval.symm
          · simp only [dif_neg hv]
        right_inv := fun χ => by
          funext ⟨v, hv⟩
          simp only [dif_neg hv] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, hcompl_card]
  dsimp only [unifFuncDist, unifDist]
  rw [Finset.sum_const, nsmul_eq_mul, hfib_card]
  simp only [Fintype.card_fun, Fintype.card_fin]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hpow : (m : ℝ) ^ (Fintype.card S) * (m : ℝ) ^ (Fintype.card V - Fintype.card S) =
      (m : ℝ) ^ (Fintype.card V) := by
    rw [← pow_add, Nat.add_sub_of_le hS_le]
  have hden1 : ((m : ℝ) ^ Fintype.card S) ≠ 0 := pow_ne_zero _ hm_ne
  have hden2 : ((m : ℝ) ^ Fintype.card V) ≠ 0 := pow_ne_zero _ hm_ne
  push_cast
  field_simp [hden1, hden2]
  linarith [hpow]

private theorem card_glueVert {V₁ V₂ F : Type} [Fintype V₁] [Fintype V₂] [Fintype F]
    [DecidableEq V₂] (φ₂ : F → V₂) (hφ₂ : Function.Injective φ₂) :
    Fintype.card (GlueVert (V₁ := V₁) φ₂) + Fintype.card F = Fintype.card V₁ + Fintype.card V₂ := by
  dsimp only [GlueVert]
  rw [Fintype.card_sum]
  have him : (Finset.univ.image φ₂).card = Fintype.card F := by
    rw [Finset.card_image_of_injective _ hφ₂, Finset.card_univ]
  have hle : Fintype.card F ≤ Fintype.card V₂ := Fintype.card_le_of_injective φ₂ hφ₂
  have hsub : Fintype.card {v : V₂ // v ∉ Finset.univ.image φ₂} = Fintype.card V₂ - Fintype.card F := by
    rw [Fintype.card_subtype]
    have hflt : Finset.univ.filter (fun v : V₂ => v ∉ Finset.univ.image φ₂) =
        Finset.univ \ Finset.univ.image φ₂ := by ext x; simp
    rw [hflt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, him]
  rw [hsub]
  omega

private theorem unifFuncDist_condIndep_glue {V₁ V₂ F : Type}
    [Fintype V₁] [Fintype V₂] [Fintype F]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq F]
    (m : ℕ) (hm : 0 < m)
    (φ₁ : F → V₁) (φ₂ : F → V₂) (hφ₁ : Function.Injective φ₁) (hφ₂ : Function.Injective φ₂) :
    transportDist (glueFuncEquiv φ₁ φ₂ hφ₂).symm
      (condIndep (unifFuncDist V₁ m hm) (unifFuncDist V₂ m hm) (unifFuncDist F m hm)
        (fun ψ => ψ ∘ φ₁) (fun ψ => ψ ∘ φ₂)
        (unifFuncDist_measPres_comp m hm φ₁ hφ₁)
        (unifFuncDist_measPres_comp m hm φ₂ hφ₂)) =
    unifFuncDist (GlueVert (V₁ := V₁) φ₂) m hm := by
  apply finProb_ext
  intro ψ
  dsimp only [transportDist, condIndep, unifFuncDist, unifDist]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hFne : (1 : ℝ) / (Fintype.card (F → Fin m) : ℝ) ≠ 0 := by
    simp [Fintype.card_fun, Fintype.card_fin, hm_ne]
  rw [if_neg hFne]
  simp only [Fintype.card_fun, Fintype.card_fin]
  have hcard := card_glueVert (V₁ := V₁) φ₂ hφ₂
  have hpow : (m : ℝ) ^ (Fintype.card (GlueVert (V₁ := V₁) φ₂)) * (m : ℝ) ^ (Fintype.card F) =
      (m : ℝ) ^ (Fintype.card V₁) * (m : ℝ) ^ (Fintype.card V₂) := by
    rw [← pow_add, ← pow_add, hcard]
  push_cast
  have h1 : (m : ℝ) ^ Fintype.card V₁ ≠ 0 := pow_ne_zero _ hm_ne
  have h2 : (m : ℝ) ^ Fintype.card V₂ ≠ 0 := pow_ne_zero _ hm_ne
  have h3 : (m : ℝ) ^ Fintype.card F ≠ 0 := pow_ne_zero _ hm_ne
  have h4 : (m : ℝ) ^ Fintype.card (GlueVert (V₁ := V₁) φ₂) ≠ 0 := pow_ne_zero _ hm_ne
  field_simp [h1, h2, h3, h4]
  linarith [hpow]

private theorem relEntropy_coupleDist_unif {V₁ V₂ F : Type}
    [Fintype V₁] [Fintype V₂] [Fintype F]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq F]
    (m : ℕ) (hm : 0 < m)
    (μ₁ : FinProb (V₁ → Fin m)) (μ₂ : FinProb (V₂ → Fin m))
    (φ₁ : F → V₁) (φ₂ : F → V₂) (hφ₁ : Function.Injective φ₁) (hφ₂ : Function.Injective φ₂)
    (hjoint : vertexFactor μ₁ φ₁ = vertexFactor μ₂ φ₂) :
    relEntropy (coupleDist μ₁ μ₂ φ₁ φ₂ hφ₂ hjoint) (unifFuncDist (GlueVert (V₁ := V₁) φ₂) m hm) =
      relEntropy μ₁ (unifFuncDist V₁ m hm) + relEntropy μ₂ (unifFuncDist V₂ m hm) -
        relEntropy (vertexFactor μ₁ φ₁) (unifFuncDist F m hm) := by
  rw [← unifFuncDist_condIndep_glue m hm φ₁ φ₂ hφ₁ hφ₂]
  unfold coupleDist
  rw [relEntropy_transportDist]
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact relEntropy_condIndep_inex μ₁ μ₂ (vertexFactor μ₁ φ₁)
    (unifFuncDist V₁ m hm) (unifFuncDist V₂ m hm) (unifFuncDist F m hm)
    (fun ψ => ψ ∘ φ₁) (fun ψ => ψ ∘ φ₂)
    (fun _ => rfl) (fun y => congrArg (fun d => d.p y) hjoint)
    (unifFuncDist_measPres_comp m hm φ₁ hφ₁) (unifFuncDist_measPres_comp m hm φ₂ hφ₂)
    (absCont_unifDist μ₁) (absCont_unifDist μ₂)

private theorem coupleDist_proj1 {V₁ V₂ F W : Type}
    [Fintype V₁] [Fintype V₂] [Fintype F] [Fintype W]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq F] [DecidableEq W]
    (μ₁ : FinProb (V₁ → W)) (μ₂ : FinProb (V₂ → W))
    (φ₁ : F → V₁) (φ₂ : F → V₂) (hφ₂ : Function.Injective φ₂)
    (hjoint : vertexFactor μ₁ φ₁ = vertexFactor μ₂ φ₂) :
    pushDist (coupleDist μ₁ μ₂ φ₁ φ₂ hφ₂ hjoint) (fun ψ => ψ ∘ glueInl φ₂) = μ₁ := by
  unfold coupleDist
  rw [pushDist_transportDist]
  apply finProb_ext
  intro ψ₁
  have hc := condIndep_isCoupling μ₁ μ₂ (vertexFactor μ₁ φ₁)
    (fun ψ => ψ ∘ φ₁) (fun ψ => ψ ∘ φ₂)
    (fun _ => rfl) (fun y => congrArg (fun d => d.p y) hjoint)
  have h1 := (hc.1 ψ₁).symm
  dsimp only [pushDist, Function.comp_apply]
  convert h1 using 2
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcomp : ((glueFuncEquiv φ₁ φ₂ hφ₂).symm q) ∘ glueInl φ₂ = q.val.1 := by
    funext u; rfl
  rw [hcomp]

private theorem coupleDist_proj2 {V₁ V₂ F W : Type}
    [Fintype V₁] [Fintype V₂] [Fintype F] [Fintype W]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq F] [DecidableEq W]
    (μ₁ : FinProb (V₁ → W)) (μ₂ : FinProb (V₂ → W))
    (φ₁ : F → V₁) (φ₂ : F → V₂) (hφ₂ : Function.Injective φ₂)
    (hjoint : vertexFactor μ₁ φ₁ = vertexFactor μ₂ φ₂) :
    pushDist (coupleDist μ₁ μ₂ φ₁ φ₂ hφ₂ hjoint) (fun ψ => ψ ∘ glueInr φ₁ φ₂) = μ₂ := by
  unfold coupleDist
  rw [pushDist_transportDist]
  apply finProb_ext
  intro ψ₂
  have hc := condIndep_isCoupling μ₁ μ₂ (vertexFactor μ₁ φ₁)
    (fun ψ => ψ ∘ φ₁) (fun ψ => ψ ∘ φ₂)
    (fun _ => rfl) (fun y => congrArg (fun d => d.p y) hjoint)
  have h2 := (hc.2 ψ₂).symm
  dsimp only [pushDist, Function.comp_apply]
  convert h2 using 2
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcomp : ((glueFuncEquiv φ₁ φ₂ hφ₂).symm q) ∘ glueInr φ₁ φ₂ = q.val.2 := by
    have hinv := (glueFuncEquiv φ₁ φ₂ hφ₂).apply_symm_apply q
    exact congrArg (fun r => r.val.2) hinv
  rw [hcomp]

private def resInterL {V : Type} [DecidableEq V] (A B : Finset V)
    (z : {v : V // v ∈ A ∩ B}) : {v : V // v ∈ A} :=
  ⟨z.val, (Finset.mem_inter.mp z.property).1⟩

private def resInterR {V : Type} [DecidableEq V] (A B : Finset V)
    (z : {v : V // v ∈ A ∩ B}) : {v : V // v ∈ B} :=
  ⟨z.val, (Finset.mem_inter.mp z.property).2⟩

private theorem resInterL_inj {V : Type} [DecidableEq V] (A B : Finset V) :
    Function.Injective (resInterL A B) :=
  fun _ _ h => Subtype.ext (congrArg (Subtype.val : {v : V // v ∈ A} → V) h)

private theorem resInterR_inj {V : Type} [DecidableEq V] (A B : Finset V) :
    Function.Injective (resInterR A B) :=
  fun _ _ h => Subtype.ext (congrArg (Subtype.val : {v : V // v ∈ B} → V) h)

-- Sub-union fiber equivalence for subMarginal supermodularity and CI equality
private def subUnionEquiv {V W : Type} [DecidableEq V] (A B : Finset V) :
    ({v : V // v ∈ A ∪ B} → W) ≃
      Fiber
        (fun φ : {v : V // v ∈ A} → W => φ ∘ resInterL A B)
        (fun φ : {v : V // v ∈ B} → W => φ ∘ resInterR A B) where
  toFun := fun ψ =>
    ⟨(fun v => ψ ⟨v.val, Finset.mem_union_left B v.property⟩,
      fun v => ψ ⟨v.val, Finset.mem_union_right A v.property⟩), rfl⟩
  invFun := fun q v =>
    if h : v.val ∈ A then q.val.1 ⟨v.val, h⟩
    else q.val.2 ⟨v.val, (Finset.mem_union.mp v.property).resolve_left h⟩
  left_inv := fun ψ => by
    funext ⟨v, hv⟩
    by_cases h : v ∈ A <;> simp [h]
  right_inv := fun ⟨⟨φ₁, φ₂⟩, hEq⟩ => by
    apply Subtype.ext
    apply Prod.ext
    · funext ⟨v, hv⟩; simp [hv]
    · funext ⟨v, hv⟩
      by_cases h : v ∈ A
      · simp only [dif_pos h]
        exact congrFun hEq ⟨v, Finset.mem_inter.mpr ⟨h, hv⟩⟩
      · simp only [dif_neg h]

private theorem subMarginal_subUnion_isCoupling {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (μ : FinProb (V → W)) (A B : Finset V) :
    IsCoupling (subMarginal μ A) (subMarginal μ B)
      (fun φ : {v : V // v ∈ A} → W => φ ∘ resInterL A B)
      (fun φ : {v : V // v ∈ B} → W => φ ∘ resInterR A B)
      (transportDist (subUnionEquiv A B) (subMarginal μ (A ∪ B))) := by
  constructor
  · intro φ₁
    have h : pushDist (transportDist (subUnionEquiv A B) (subMarginal μ (A ∪ B)))
        (fun q => q.val.1) = subMarginal μ A := by
      rw [pushDist_transportDist]
      unfold subMarginal
      rw [pushDist_comp]
      rfl
    exact congrArg (fun d => d.p φ₁) h.symm
  · intro φ₂
    have h : pushDist (transportDist (subUnionEquiv A B) (subMarginal μ (A ∪ B)))
        (fun q => q.val.2) = subMarginal μ B := by
      rw [pushDist_transportDist]
      unfold subMarginal
      rw [pushDist_comp]
      rfl
    exact congrArg (fun d => d.p φ₂) h.symm

private theorem subMarginal_measPres_subset {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (μ : FinProb (V → W)) {S T : Finset V} (hST : S ⊆ T) :
    IsMeasPres (subMarginal μ T) (subMarginal μ S)
      (fun φ : {v : V // v ∈ T} → W => φ ∘ (fun z : {v : V // v ∈ S} => ⟨z.val, hST z.property⟩)) := by
  intro ψ
  have h : pushDist (subMarginal μ T)
      (fun φ : {v : V // v ∈ T} → W => φ ∘ (fun z : {v : V // v ∈ S} => ⟨z.val, hST z.property⟩)) =
      subMarginal μ S := by
    unfold subMarginal
    rw [pushDist_comp]
    rfl
  exact congrArg (fun d => d.p ψ) h.symm

private theorem unifFuncDist_subUnion_eq {V : Type} [Fintype V] [DecidableEq V]
    (m : ℕ) (hm : 0 < m) (A B : Finset V) :
    transportDist (subUnionEquiv A B) (unifFuncDist {v : V // v ∈ A ∪ B} m hm) =
    condIndep (unifFuncDist {v : V // v ∈ A} m hm) (unifFuncDist {v : V // v ∈ B} m hm)
      (unifFuncDist {v : V // v ∈ A ∩ B} m hm)
      (fun φ : {v : V // v ∈ A} → Fin m => φ ∘ resInterL A B)
      (fun φ : {v : V // v ∈ B} → Fin m => φ ∘ resInterR A B)
      (unifFuncDist_measPres_comp m hm (resInterL A B) (resInterL_inj A B))
      (unifFuncDist_measPres_comp m hm (resInterR A B) (resInterR_inj A B)) := by
  apply finProb_ext
  intro q
  dsimp only [transportDist, condIndep, unifFuncDist, unifDist]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hne : (1 : ℝ) / (Fintype.card ({v : V // v ∈ A ∩ B} → Fin m) : ℝ) ≠ 0 := by
    simp [Fintype.card_fun, Fintype.card_fin, hm_ne]
  simp only [hne, ↓reduceIte]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hcard : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
  have h3 : (m : ℝ) ^ (A ∩ B).card ≠ 0 := pow_ne_zero _ hm_ne
  push_cast
  have hpow : (m : ℝ) ^ A.card * (m : ℝ) ^ B.card =
      (m : ℝ) ^ (A ∪ B).card * (m : ℝ) ^ (A ∩ B).card := by
    rw [← pow_add, ← pow_add, hcard]
  rw [one_div_mul_one_div, div_div_eq_mul_div, div_one, hpow, one_div, one_div,
    mul_inv, mul_assoc, inv_mul_cancel₀ h3, mul_one]

private theorem subMarginal_supermod {V : Type} [Fintype V] [DecidableEq V]
    (m : ℕ) (hm : 0 < m) (μ : FinProb (V → Fin m)) (A B : Finset V) :
    relEntropy (subMarginal μ (A ∪ B)) (unifFuncDist {v : V // v ∈ A ∪ B} m hm) ≥
      relEntropy (subMarginal μ A) (unifFuncDist {v : V // v ∈ A} m hm) +
      relEntropy (subMarginal μ B) (unifFuncDist {v : V // v ∈ B} m hm) -
      relEntropy (subMarginal μ (A ∩ B)) (unifFuncDist {v : V // v ∈ A ∩ B} m hm) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [← relEntropy_transportDist (subUnionEquiv A B), unifFuncDist_subUnion_eq m hm A B]
  have h1 := prove_claim_1
    ({v : V // v ∈ A} → Fin m) ({v : V // v ∈ B} → Fin m) ({v : V // v ∈ A ∩ B} → Fin m)
    (subMarginal μ A) (subMarginal μ B) (subMarginal μ (A ∩ B))
    (unifFuncDist {v : V // v ∈ A} m hm) (unifFuncDist {v : V // v ∈ B} m hm)
    (unifFuncDist {v : V // v ∈ A ∩ B} m hm)
    (fun φ => φ ∘ resInterL A B)
    (fun φ => φ ∘ resInterR A B)
    (subMarginal_measPres_subset μ Finset.inter_subset_left)
    (subMarginal_measPres_subset μ Finset.inter_subset_right)
    (unifFuncDist_measPres_comp m hm (resInterL A B) (resInterL_inj A B))
    (unifFuncDist_measPres_comp m hm (resInterR A B) (resInterR_inj A B))
    (absCont_unifDist _) (absCont_unifDist _)
    (transportDist (subUnionEquiv A B) (subMarginal μ (A ∪ B)))
    (subMarginal_subUnion_isCoupling μ A B)
  have h2 := relEntropy_condIndep_inex
    (subMarginal μ A) (subMarginal μ B) (subMarginal μ (A ∩ B))
    (unifFuncDist {v : V // v ∈ A} m hm) (unifFuncDist {v : V // v ∈ B} m hm)
    (unifFuncDist {v : V // v ∈ A ∩ B} m hm)
    (fun φ => φ ∘ resInterL A B)
    (fun φ => φ ∘ resInterR A B)
    (subMarginal_measPres_subset μ Finset.inter_subset_left)
    (subMarginal_measPres_subset μ Finset.inter_subset_right)
    (unifFuncDist_measPres_comp m hm (resInterL A B) (resInterL_inj A B))
    (unifFuncDist_measPres_comp m hm (resInterR A B) (resInterR_inj A B))
    (absCont_unifDist _) (absCont_unifDist _)
  linarith

private theorem subMarginal_condIndep_eq {V : Type} [Fintype V] [DecidableEq V]
    (m : ℕ) (hm : 0 < m) (μ : FinProb (V → Fin m)) (A B : Finset V)
    (hci : CondIndepPairDist μ A B) :
    relEntropy (subMarginal μ (A ∪ B)) (unifFuncDist {v : V // v ∈ A ∪ B} m hm) =
      relEntropy (subMarginal μ A) (unifFuncDist {v : V // v ∈ A} m hm) +
      relEntropy (subMarginal μ B) (unifFuncDist {v : V // v ∈ B} m hm) -
      relEntropy (subMarginal μ (A ∩ B)) (unifFuncDist {v : V // v ∈ A ∩ B} m hm) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hci_eq : transportDist (subUnionEquiv A B) (subMarginal μ (A ∪ B)) =
      condIndep (subMarginal μ A) (subMarginal μ B) (subMarginal μ (A ∩ B))
        (fun φ => φ ∘ resInterL A B)
        (fun φ => φ ∘ resInterR A B)
        (subMarginal_measPres_subset μ Finset.inter_subset_left)
        (subMarginal_measPres_subset μ Finset.inter_subset_right) := by
    apply finProb_ext
    intro q
    let ψ := (subUnionEquiv A B).symm q
    have hq1 : (fun v : {v : V // v ∈ A} => ψ ⟨v.val, Finset.mem_union_left B v.property⟩) = q.val.1 := by
      have h := (subUnionEquiv A B).apply_symm_apply q
      exact congrArg (fun r => r.val.1) h
    have hq2 : (fun v : {v : V // v ∈ B} => ψ ⟨v.val, Finset.mem_union_right A v.property⟩) = q.val.2 := by
      have h := (subUnionEquiv A B).apply_symm_apply q
      exact congrArg (fun r => r.val.2) h
    have hq3 : (fun v : {v : V // v ∈ A ∩ B} => ψ ⟨v.val, Finset.mem_union_left B (Finset.mem_inter.mp v.property).1⟩) =
        q.val.1 ∘ resInterL A B := by
      funext z; exact congrFun hq1 (resInterL A B z)
    dsimp only [transportDist, condIndep]
    by_cases h3 : (subMarginal μ (A ∩ B)).p (q.val.1 ∘ resInterL A B) = 0
    · rw [if_pos h3]
      have hmp := subMarginal_measPres_subset μ (S := A ∩ B) (T := A ∪ B)
        (Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_left)
      have h3' : (subMarginal μ (A ∩ B)).p (ψ ∘ (fun z : {v : V // v ∈ A ∩ B} =>
          ⟨z.val, Finset.mem_union_left B (Finset.mem_inter.mp z.property).1⟩)) = 0 := by
        change (subMarginal μ (A ∩ B)).p (fun v => ψ ⟨v.val, _⟩) = 0
        rw [hq3]; exact h3
      exact isMeasPres_absCont hmp h3'
    · rw [if_neg h3]
      have hspec := hci ψ
      rw [hq1, hq2, hq3] at hspec
      exact eq_div_of_mul_eq h3 hspec
  rw [← relEntropy_transportDist (subUnionEquiv A B), hci_eq, unifFuncDist_subUnion_eq m hm A B]
  exact relEntropy_condIndep_inex
    (subMarginal μ A) (subMarginal μ B) (subMarginal μ (A ∩ B))
    (unifFuncDist {v : V // v ∈ A} m hm) (unifFuncDist {v : V // v ∈ B} m hm)
    (unifFuncDist {v : V // v ∈ A ∩ B} m hm)
    (fun φ => φ ∘ resInterL A B)
    (fun φ => φ ∘ resInterR A B)
    (subMarginal_measPres_subset μ Finset.inter_subset_left)
    (subMarginal_measPres_subset μ Finset.inter_subset_right)
    (unifFuncDist_measPres_comp m hm (resInterL A B) (resInterL_inj A B))
    (unifFuncDist_measPres_comp m hm (resInterR A B) (resInterR_inj A B))
    (absCont_unifDist _) (absCont_unifDist _)

-- Witness scheme implies Sidorenko's conjecture
private theorem De_eq_neg_log_edgeDensity (G : NonEmptyGraph) :
    letI := G.decAdj
    De G = - Real.log (edgeDensity G.adj) := by
  letI := G.decAdj
  unfold De unifEdge unifFuncDist unifDist relEntropy edgeDensity
  let S : Finset (Fin 2 → Fin G.n) := Finset.univ.filter (fun φ => G.adj.Adj (φ 0) (φ 1))
  let P : Finset (Fin G.n × Fin G.n) := Finset.univ.filter (fun p => G.adj.Adj p.1 p.2)
  have hS_card : S.card = P.card := by
    apply Finset.card_bij (fun φ _ => (φ 0, φ 1))
    · intro φ hφ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2⟩
    · intro a _ b _ h
      funext i; fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · intro p hp
      refine ⟨fun i => if i = 0 then p.1 else p.2, ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  have hS_ne : S.Nonempty := by
    rcases G.nonempty_edge with ⟨u, v, huv⟩
    exact ⟨fun i => if i = 0 then u else v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
  have hn_pos : (0 : ℝ) < (G.n : ℝ) := Nat.cast_pos.mpr (nonEmptyGraph_pos G)
  have hinv_ne : (1 : ℝ) / (S.card : ℝ) ≠ 0 := by positivity
  have hterm : ∀ φ : Fin 2 → Fin G.n,
      (if (if φ ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) = 0 then 0
       else (Real.log (if φ ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) -
             Real.log ((1 : ℝ) / (Fintype.card (Fin 2 → Fin G.n) : ℝ))) *
            (if φ ∈ S then (1 : ℝ) / (S.card : ℝ) else 0)) =
      if φ ∈ S then (Real.log ((1 : ℝ) / (S.card : ℝ)) -
        Real.log ((1 : ℝ) / ((G.n : ℝ) ^ 2))) * ((1 : ℝ) / (S.card : ℝ)) else 0 := by
    intro φ
    by_cases hφ : φ ∈ S
    · simp only [if_pos hφ, if_neg hinv_ne, Fintype.card_fun, Fintype.card_fin]
      push_cast; rfl
    · simp [hφ]
  change (∑ φ : Fin 2 → Fin G.n,
      if (if φ ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) = 0 then 0
      else (Real.log (if φ ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) -
            Real.log ((1 : ℝ) / (Fintype.card (Fin 2 → Fin G.n) : ℝ))) *
           (if φ ∈ S then (1 : ℝ) / (S.card : ℝ) else 0)) = _
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hflt : Finset.univ.filter (fun φ => φ ∈ S) = S := by ext x; simp
  rw [hflt, Finset.sum_const, nsmul_eq_mul]
  have hcancel : (S.card : ℝ) * ((Real.log ((1 : ℝ) / (S.card : ℝ)) -
      Real.log ((1 : ℝ) / ((G.n : ℝ) ^ 2))) * ((1 : ℝ) / (S.card : ℝ))) =
      Real.log ((1 : ℝ) / (S.card : ℝ)) - Real.log ((1 : ℝ) / ((G.n : ℝ) ^ 2)) := by
    field_simp [hS_pos.ne']
  rw [hcancel, hS_card, Fintype.card_fin]
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by rw [← hS_card]; exact hS_pos
  rw [Real.log_div (by norm_num) hP_pos.ne', Real.log_one, zero_sub,
    Real.log_div (by norm_num) (pow_pos hn_pos 2).ne', Real.log_one, zero_sub,
    Real.log_div hP_pos.ne' (pow_pos hn_pos 2).ne']
  ring

private theorem neg_log_homDensity_le_relEntropy {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (f : ProbScheme H) (G : NonEmptyGraph) :
    letI := G.decAdj
    0 < homDensity H G.adj ∧
    - Real.log (homDensity H G.adj) ≤
      relEntropy (f.dist G) (unifFuncDist V G.n (nonEmptyGraph_pos G)) := by
  letI := G.decAdj
  letI : DecidablePred (fun φ : V → Fin G.n => IsGraphHom H G.adj φ) := Classical.decPred _
  let S : Finset (V → Fin G.n) :=
    @Finset.filter (V → Fin G.n) (fun φ => IsGraphHom H G.adj φ) (Classical.decPred _) Finset.univ
  have hS_mem : ∀ φ : V → Fin G.n, φ ∈ S ↔ IsGraphHom H G.adj φ := fun φ => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hS_ne : S.Nonempty := by
    have hex : ∃ φ : V → Fin G.n, (f.dist G).p φ ≠ 0 := by
      by_contra hall
      push_neg at hall
      have h0 : ∑ φ : V → Fin G.n, (f.dist G).p φ = 0 := Finset.sum_eq_zero (fun φ _ => hall φ)
      linarith [(f.dist G).sum_eq]
    rcases hex with ⟨φ, hφ⟩
    exact ⟨φ, (hS_mem φ).mpr (f.supported G φ hφ)⟩
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
  have hn_pos : (0 : ℝ) < (G.n : ℝ) := Nat.cast_pos.mpr (nonEmptyGraph_pos G)
  have hdens_eq : homDensity H G.adj = (S.card : ℝ) / ((G.n : ℝ) ^ Fintype.card V) := by
    simp only [homDensity, homCount, Fintype.card_fin, S]
  have hdens_pos : 0 < homDensity H G.adj := by rw [hdens_eq]; positivity
  refine ⟨hdens_pos, ?_⟩
  let ν : FinProb (V → Fin G.n) :=
    { p := fun φ => if φ ∈ S then (1 : ℝ) / (S.card : ℝ) else 0
      nonneg := fun φ => by split_ifs <;> positivity
      sum_eq := by
        rw [← Finset.sum_filter]
        have hflt : Finset.univ.filter (fun φ => φ ∈ S) = S := by ext x; simp
        rw [hflt, Finset.sum_const, nsmul_eq_mul]
        field_simp [hS_pos.ne'] }
  have hac : AbsCont (f.dist G) ν := by
    intro φ h0
    by_contra hne
    have hmem : φ ∈ S := (hS_mem φ).mpr (f.supported G φ hne)
    have hval : ν.p φ = (1 : ℝ) / (S.card : ℝ) := by simp [ν, hmem]
    rw [hval] at h0
    have : (0 : ℝ) < (1 : ℝ) / (S.card : ℝ) := by positivity
    linarith
  have hnn : 0 ≤ relEntropy (f.dist G) ν := relEntropy_nonneg (f.dist G) ν hac
  have hdiff : relEntropy (f.dist G) (unifFuncDist V G.n (nonEmptyGraph_pos G)) -
      relEntropy (f.dist G) ν = - Real.log (homDensity H G.adj) := by
    unfold relEntropy
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ φ : V → Fin G.n,
        (if (f.dist G).p φ = 0 then 0
         else (Real.log ((f.dist G).p φ) -
               Real.log ((unifFuncDist V G.n (nonEmptyGraph_pos G)).p φ)) * (f.dist G).p φ) -
        (if (f.dist G).p φ = 0 then 0
         else (Real.log ((f.dist G).p φ) - Real.log (ν.p φ)) * (f.dist G).p φ) =
        (- Real.log (homDensity H G.adj)) * (f.dist G).p φ := by
      intro φ
      by_cases h0 : (f.dist G).p φ = 0
      · simp [h0]
      · rw [if_neg h0, if_neg h0]
        have hmem : φ ∈ S := (hS_mem φ).mpr (f.supported G φ h0)
        have hν : ν.p φ = (1 : ℝ) / (S.card : ℝ) := by simp [ν, hmem]
        have hu : (unifFuncDist V G.n (nonEmptyGraph_pos G)).p φ =
            (1 : ℝ) / ((G.n : ℝ) ^ Fintype.card V) := by
          simp only [unifFuncDist, unifDist, Fintype.card_fun, Fintype.card_fin]
          push_cast; rfl
        rw [hν, hu, hdens_eq,
          Real.log_div (by norm_num) hS_pos.ne', Real.log_one, zero_sub,
          Real.log_div (by norm_num) (pow_pos hn_pos _).ne', Real.log_one, zero_sub,
          Real.log_div hS_pos.ne' (pow_pos hn_pos _).ne']
        ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, (f.dist G).sum_eq, mul_one]
  linarith

private theorem witness_implies_sidorenko {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {f : ProbScheme H}
    (hf : IsWitnessScheme f) : SatisfiesSidorenko H := by
  intro W _ _ G _ hGedge
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let Gadj : SimpleGraph (Fin (Fintype.card W)) :=
    { Adj := fun a b => G.Adj (e.symm a) (e.symm b)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => G.loopless.irrefl (e.symm a) h⟩ }
  letI decGadj : DecidableRel Gadj.Adj := fun a b => inferInstanceAs (Decidable (G.Adj (e.symm a) (e.symm b)))
  let G' : NonEmptyGraph :=
    { n := Fintype.card W
      adj := Gadj
      decAdj := decGadj
      nonempty_edge := by
        rcases hGedge with ⟨u, v, huv⟩
        exact ⟨e u, e v, by simpa [Gadj] using huv⟩ }
  have hhom_eq : homDensity H G = homDensity H G'.adj := by
    unfold homDensity homCount
    rw [Fintype.card_fin]
    congr 1
    exact congrArg Nat.cast (Finset.card_bij (fun φ _ => e ∘ φ)
      (fun φ hφ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
        intro u v huv
        simpa [G', Gadj] using hφ u v huv)
      (fun a _ b _ h => by funext v; exact e.injective (congrFun h v))
      (fun ψ hψ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ
        refine ⟨e.symm ∘ ψ, ?_, by funext v; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro u v huv
        exact hψ u v huv))
  have hedge_eq : edgeDensity G = edgeDensity G'.adj := by
    unfold edgeDensity
    rw [Fintype.card_fin]
    congr 1
    exact congrArg Nat.cast (Finset.card_bij (fun p _ => (e p.1, e p.2))
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        simpa [G', Gadj] using hp)
      (fun a _ b _ h => Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h)))
      (fun q hq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨(e.symm q.1, e.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩,
          Prod.ext (e.apply_symm_apply q.1) (e.apply_symm_apply q.2)⟩))
  rw [hhom_eq, hedge_eq]
  have h1 := neg_log_homDensity_le_relEntropy f G'
  have h2 := hf G'
  have h3 := De_eq_neg_log_edgeDensity G'
  have hed_pos : 0 < edgeDensity G'.adj := by
    unfold edgeDensity
    have hne : (Finset.univ.filter (fun p : Fin G'.n × Fin G'.n => G'.adj.Adj p.1 p.2)).Nonempty := by
      rcases G'.nonempty_edge with ⟨u, v, huv⟩
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
    have hnum : (0 : ℝ) < ((Finset.univ.filter (fun p : Fin G'.n × Fin G'.n => G'.adj.Adj p.1 p.2)).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hden : (0 : ℝ) < (Fintype.card (Fin G'.n) : ℝ) ^ 2 := by
      rw [Fintype.card_fin]
      exact pow_pos (Nat.cast_pos.mpr (nonEmptyGraph_pos G')) 2
    exact div_pos hnum hden
  have hlog : Real.log ((edgeDensity G'.adj) ^ edgeCard H) ≤ Real.log (homDensity H G'.adj) := by
    rw [Real.log_pow]
    have hmul : (edgeCard H : ℝ) * De G' = -((edgeCard H : ℝ) * Real.log (edgeDensity G'.adj)) := by
      rw [h3]; ring
    linarith [h1.2, h2, hmul]
  exact (Real.log_le_log_iff (pow_pos hed_pos _) h1.1).mp hlog

-- Basic properties of edgeCard under isomorphism and gluing
private theorem edgeCard_of_iso {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (e : V ≃ W) (hadj : ∀ u v : V, H₁.Adj u v ↔ H₂.Adj (e u) (e v)) :
    edgeCard H₁ = edgeCard H₂ := by
  unfold edgeCard
  apply Finset.card_bij (fun S _ => S.image e)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    rcases hS with ⟨u, v, huv, rfl⟩
    exact ⟨e u, e v, (hadj u v).mp huv, by ext x; simp⟩
  · intro a _ b _ h; exact Finset.image_injective e.injective h
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rcases hT with ⟨u', v', huv', rfl⟩
    refine ⟨{e.symm u', e.symm v'}, ?_, by ext x; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨e.symm u', e.symm v', (hadj (e.symm u') (e.symm v')).mpr (by simpa using huv'), rfl⟩

private theorem edgeCard_congr_dec {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (d1 d2 : DecidableRel H.Adj) :
    @edgeCard V _ _ H d1 = @edgeCard V _ _ H d2 := by
  unfold edgeCard
  congr 1
  ext S; simp

private theorem edgeCard_singleEdge : edgeCard singleEdgeGraph = 1 := by
  unfold edgeCard
  have hcard : (Finset.univ.filter (fun e : Finset (Fin 2) =>
      ∃ u v : Fin 2, singleEdgeGraph.Adj u v ∧ e = {u, v})) = {{0, 1}} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨u, v, huv, rfl⟩
      fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · rfl
      · exact Finset.pair_comm 1 0
      · exact absurd rfl huv
    · rintro rfl; exact ⟨0, 1, by decide, rfl⟩
  exact (congrArg Finset.card (by convert hcard)).trans (Finset.card_singleton _)

private theorem unifEdge_swap (G : NonEmptyGraph) :
    pushDist (unifEdge G) (fun φ (i : Fin 2) => φ (if i = 0 then 1 else 0)) = unifEdge G := by
  letI := G.decAdj
  let sw : (Fin 2 → Fin G.n) ≃ (Fin 2 → Fin G.n) :=
    { toFun := fun φ i => φ (if i = 0 then 1 else 0)
      invFun := fun φ i => φ (if i = 0 then 1 else 0)
      left_inv := fun φ => by funext i; fin_cases i <;> rfl
      right_inv := fun φ => by funext i; fin_cases i <;> rfl }
  change pushDist (unifEdge G) sw = unifEdge G
  rw [pushDist_equiv_eq_transportDist]
  apply finProb_ext
  intro φ
  simp only [transportDist, unifEdge, Finset.mem_filter, Finset.mem_univ, true_and, sw]
  have hiff : G.adj.Adj (φ 1) (φ 0) ↔ G.adj.Adj (φ 0) (φ 1) := ⟨fun h => h.symm, fun h => h.symm⟩
  by_cases h : G.adj.Adj (φ 0) (φ 1)
  · simp [h, hiff.mpr h]
  · simp [h, show ¬ G.adj.Adj (φ 1) (φ 0) from fun h' => h h'.symm]

private theorem kappaDist_eq_proj1 (G : NonEmptyGraph) :
    pushDist (unifEdge G) (fun φ => φ 1) = kappaDist G := by
  unfold kappaDist
  conv_lhs => rw [← unifEdge_swap G]
  rw [pushDist_comp]
  rfl

-- Marginals and minimum degree of every scheme in InA
private theorem inA_properties {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {f : ProbScheme H} (hf : InA f) :
    (∀ (G : NonEmptyGraph) (u v : V), H.Adj u v →
      pushDist (f.dist G) (fun φ (i : Fin 2) => if i = 0 then φ u else φ v) = unifEdge G) ∧
    (∀ (G : NonEmptyGraph) (v : V), pushDist (f.dist G) (fun φ => φ v) = kappaDist G) ∧
    (∀ v : V, ∃ w : V, H.Adj v w) := by
  induction hf with
  | @base V₀ _ _ H₀ f₀ e he =>
    refine ⟨?_, ?_, ?_⟩
    · intro G u v huv
      rw [he.2 G, pushDist_transportDist]
      have h01 : singleEdgeGraph.Adj (e.symm u) (e.symm v) := by
        rw [he.1]; simpa using huv
      have hne : e.symm u ≠ e.symm v := h01
      have hcase : (e.symm u = 0 ∧ e.symm v = 1) ∨ (e.symm u = 1 ∧ e.symm v = 0) := by
        generalize h1 : e.symm u = a at hne ⊢
        generalize h2 : e.symm v = b at hne ⊢
        fin_cases a <;> fin_cases b <;> simp_all
      rcases hcase with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hfn : ((fun φ (i : Fin 2) => if i = 0 then φ u else φ v) ∘
            Equiv.arrowCongr e (Equiv.refl (Fin G.n))) = id := by
          funext φ i
          simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.refl_apply, id_eq]
          fin_cases i
          · simp [hu]
          · simp [hv]
        rw [hfn]
        dsimp only [edgeScheme]
        change pushDist (unifEdge G) (Equiv.refl (Fin 2 → Fin G.n)) = unifEdge G
        rw [pushDist_equiv_eq_transportDist]
        apply finProb_ext; intro φ; rfl
      · have hfn : ((fun φ (i : Fin 2) => if i = 0 then φ u else φ v) ∘
            Equiv.arrowCongr e (Equiv.refl (Fin G.n))) =
            (fun φ (i : Fin 2) => φ (if i = 0 then 1 else 0)) := by
          funext φ i
          simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.refl_apply]
          fin_cases i
          · simp [hu]
          · simp [hv]
        rw [hfn]
        exact unifEdge_swap G
    · intro G v
      rw [he.2 G, pushDist_transportDist]
      have h01 : e.symm v = 0 ∨ e.symm v = 1 := by
        generalize ha : e.symm v = a
        fin_cases a <;> simp
      rcases h01 with hv | hv
      · have hfn : ((fun φ : V₀ → Fin G.n => φ v) ∘ Equiv.arrowCongr e (Equiv.refl (Fin G.n))) =
            (fun φ => φ 0) := by
          funext φ; simp [hv]
        rw [hfn]; rfl
      · have hfn : ((fun φ : V₀ → Fin G.n => φ v) ∘ Equiv.arrowCongr e (Equiv.refl (Fin G.n))) =
            (fun φ => φ 1) := by
          funext φ; simp [hv]
        rw [hfn]; exact kappaDist_eq_proj1 G
    · intro v
      refine ⟨e (if e.symm v = 0 then 1 else 0), ?_⟩
      have hadj : singleEdgeGraph.Adj (e.symm v) (if e.symm v = 0 then 1 else 0) := by
        have h01 : e.symm v = 0 ∨ e.symm v = 1 := by
          generalize ha : e.symm v = a
          fin_cases a <;> simp
        rcases h01 with hv | hv <;> simp [hv, singleEdgeGraph]
      simpa using (he.1 (e.symm v) (if e.symm v = 0 then 1 else 0)).mp hadj
  | @couple V₁ V₂ V₀ _ _ _ _ _ _ H₁ H₂ H₀ f₁ f₂ _ _ k β₁ β₂ hβ₁ hβ₂ hjoint f₀ e he ih1 ih2 =>
    refine ⟨?_, ?_, ?_⟩
    · intro G u v huv
      rw [he.2 G, pushDist_transportDist]
      have hglued : (gluedGraph H₁ H₂ β₁ β₂).Adj (e.symm u) (e.symm v) := by
        rw [he.1]; simpa using huv
      rcases hglued.2 with ⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩
      · have hfn : ((fun φ (i : Fin 2) => if i = 0 then φ u else φ v) ∘
            Equiv.arrowCongr e (Equiv.refl (Fin G.n))) =
            (fun ψ (i : Fin 2) => if i = 0 then ψ a else ψ b) ∘ (fun ψ => ψ ∘ glueInl β₂) := by
          funext ψ i
          simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.refl_apply]
          rw [ha, hb]
        rw [hfn, ← pushDist_comp]
        dsimp only [coupleScheme]
        rw [coupleDist_proj1]
        exact ih1.1 G a b hab
      · have hfn : ((fun φ (i : Fin 2) => if i = 0 then φ u else φ v) ∘
            Equiv.arrowCongr e (Equiv.refl (Fin G.n))) =
            (fun ψ (i : Fin 2) => if i = 0 then ψ a else ψ b) ∘ (fun ψ => ψ ∘ glueInr β₁ β₂) := by
          funext ψ i
          simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.refl_apply]
          rw [ha, hb]
        rw [hfn, ← pushDist_comp]
        dsimp only [coupleScheme]
        rw [coupleDist_proj2]
        exact ih2.1 G a b hab
    · intro G v
      rw [he.2 G, pushDist_transportDist]
      cases hv : e.symm v with
      | inl a =>
        have hfn : ((fun φ : V₀ → Fin G.n => φ v) ∘ Equiv.arrowCongr e (Equiv.refl (Fin G.n))) =
            (fun ψ : V₁ → Fin G.n => ψ a) ∘ (fun ψ => ψ ∘ glueInl β₂) := by
          funext ψ; simp [hv, glueInl]
        rw [hfn, ← pushDist_comp]
        dsimp only [coupleScheme]
        rw [coupleDist_proj1]
        exact ih1.2.1 G a
      | inr b =>
        have hfn : ((fun φ : V₀ → Fin G.n => φ v) ∘ Equiv.arrowCongr e (Equiv.refl (Fin G.n))) =
            (fun ψ : V₂ → Fin G.n => ψ b.val) ∘ (fun ψ => ψ ∘ glueInr β₁ β₂) := by
          funext ψ
          simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.refl_apply, hv, glueInr,
            dif_neg b.property]
        rw [hfn, ← pushDist_comp]
        dsimp only [coupleScheme]
        rw [coupleDist_proj2]
        exact ih2.2.1 G b.val
    · intro v
      cases hv : e.symm v with
      | inl a =>
        rcases ih1.2.2 a with ⟨b, hab⟩
        refine ⟨e (glueInl β₂ b), ?_⟩
        have hgl : (gluedGraph H₁ H₂ β₁ β₂).Adj (glueInl β₂ a) (glueInl β₂ b) :=
          ⟨fun h => H₁.ne_of_adj hab (Sum.inl_injective h), Or.inl ⟨a, b, hab, rfl, rfl⟩⟩
        have h := (he.1 (glueInl β₂ a) (glueInl β₂ b)).mp hgl
        have ha_eq : e (glueInl β₂ a) = v := by
          dsimp only [glueInl]; rw [← hv, e.apply_symm_apply]
        rwa [ha_eq] at h
      | inr b =>
        rcases ih2.2.2 b.val with ⟨c, hbc⟩
        refine ⟨e (glueInr β₁ β₂ c), ?_⟩
        have hgl : (gluedGraph H₁ H₂ β₁ β₂).Adj (glueInr β₁ β₂ b.val) (glueInr β₁ β₂ c) :=
          ⟨fun h => H₂.ne_of_adj hbc (glueInr_inj β₁ β₂ hβ₁ h), Or.inr ⟨b.val, c, hbc, rfl, rfl⟩⟩
        have h := (he.1 (glueInr β₁ β₂ b.val) (glueInr β₁ β₂ c)).mp hgl
        have hb_eq : glueInr β₁ β₂ b.val = Sum.inr b := by
          dsimp only [glueInr]; rw [dif_neg b.property]
        rw [hb_eq, ← hv, e.apply_symm_apply] at h
        exact h

-- Edge counting for gluedGraph along β₁, β₂
private theorem edgeCard_gluedGraph {V₁ V₂ F : Type}
    [Fintype V₁] [Fintype V₂] [Fintype F]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq F]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (φ₁ : F → V₁) (φ₂ : F → V₂) (hφ₁ : Function.Injective φ₁) (hφ₂ : Function.Injective φ₂)
    [DecidableRel (gluedGraph H₁ H₂ φ₁ φ₂).Adj] :
    let Fint : SimpleGraph F :=
      { Adj := fun x y => H₁.Adj (φ₁ x) (φ₁ y) ∧ H₂.Adj (φ₂ x) (φ₂ y)
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun x h => H₁.loopless.irrefl (φ₁ x) h.1⟩ }
    letI : DecidableRel Fint.Adj := fun x y =>
      inferInstanceAs (Decidable (H₁.Adj (φ₁ x) (φ₁ y) ∧ H₂.Adj (φ₂ x) (φ₂ y)))
    edgeCard (gluedGraph H₁ H₂ φ₁ φ₂) + edgeCard Fint = edgeCard H₁ + edgeCard H₂ := by
  dsimp only
  let Fint : SimpleGraph F :=
    { Adj := fun x y => H₁.Adj (φ₁ x) (φ₁ y) ∧ H₂.Adj (φ₂ x) (φ₂ y)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun x h => H₁.loopless.irrefl (φ₁ x) h.1⟩ }
  letI : DecidableRel Fint.Adj := fun x y =>
    inferInstanceAs (Decidable (H₁.Adj (φ₁ x) (φ₁ y) ∧ H₂.Adj (φ₂ x) (φ₂ y)))
  let τ₁ := glueInl (V₁ := V₁) φ₂
  let τ₂ := glueInr φ₁ φ₂
  have hτ₁ : Function.Injective τ₁ := Sum.inl_injective
  have hτ₂ : Function.Injective τ₂ := glueInr_inj φ₁ φ₂ hφ₁
  let E₁ : Finset (Finset V₁) := Finset.univ.filter (fun e => ∃ u v, H₁.Adj u v ∧ e = {u, v})
  let E₂ : Finset (Finset V₂) := Finset.univ.filter (fun e => ∃ u v, H₂.Adj u v ∧ e = {u, v})
  let EG : Finset (Finset (GlueVert (V₁ := V₁) φ₂)) :=
    Finset.univ.filter (fun e => ∃ u v, (gluedGraph H₁ H₂ φ₁ φ₂).Adj u v ∧ e = {u, v})
  let EF : Finset (Finset F) := Finset.univ.filter (fun e => ∃ x y, Fint.Adj x y ∧ e = {x, y})
  have hcross_eq : ∀ (u : V₁) (v : V₂), τ₁ u = τ₂ v → ∃ x : F, φ₁ x = u ∧ φ₂ x = v := by
    intro u v huv
    by_cases hv : v ∈ Finset.univ.image φ₂
    · simp only [τ₁, τ₂, glueInl, glueInr, dif_pos hv] at huv
      have hspec := Classical.choose_spec (Finset.mem_image.mp hv)
      exact ⟨Classical.choose (Finset.mem_image.mp hv), (Sum.inl.inj huv).symm, hspec.2⟩
    · simp only [τ₁, τ₂, glueInl, glueInr, dif_neg hv] at huv
      exact absurd huv Sum.inl_ne_inr
  have hEG_eq : EG = E₁.image (Finset.image τ₁) ∪ E₂.image (Finset.image τ₂) := by
    ext S
    simp only [EG, E₁, E₂, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, y, hxy, rfl⟩
      rcases hxy.2 with ⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩
      · exact Or.inl ⟨{u, v}, ⟨u, v, huv, rfl⟩, by ext z; simp [τ₁]⟩
      · exact Or.inr ⟨{u, v}, ⟨u, v, huv, rfl⟩, by ext z; simp [τ₂]⟩
    · rintro (⟨e, ⟨u, v, huv, rfl⟩, rfl⟩ | ⟨e, ⟨u, v, huv, rfl⟩, rfl⟩)
      · exact ⟨τ₁ u, τ₁ v, ⟨fun h => H₁.ne_of_adj huv (hτ₁ h), Or.inl ⟨u, v, huv, rfl, rfl⟩⟩,
          by ext z; simp [τ₁]⟩
      · exact ⟨τ₂ u, τ₂ v, ⟨fun h => H₂.ne_of_adj huv (hτ₂ h), Or.inr ⟨u, v, huv, rfl, rfl⟩⟩,
          by ext z; simp [τ₂]⟩
  have hInt_eq : E₁.image (Finset.image τ₁) ∩ E₂.image (Finset.image τ₂) =
      EF.image (Finset.image (τ₁ ∘ φ₁)) := by
    ext S
    simp only [E₁, E₂, EF, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e₁, ⟨u₁, v₁, huv₁, rfl⟩, hS₁⟩, ⟨e₂, ⟨u₂, v₂, huv₂, rfl⟩, hS₂⟩⟩
      have hpair : ({τ₁ u₁, τ₁ v₁} : Finset _) = {τ₂ u₂, τ₂ v₂} := by
        have h1 : ({u₁, v₁} : Finset V₁).image τ₁ = {τ₁ u₁, τ₁ v₁} := by ext z; simp
        have h2 : ({u₂, v₂} : Finset V₂).image τ₂ = {τ₂ u₂, τ₂ v₂} := by ext z; simp
        rw [← h1, ← h2, hS₁, hS₂]
      have hu1_in : τ₁ u₁ ∈ ({τ₂ u₂, τ₂ v₂} : Finset _) := hpair ▸ Finset.mem_insert_self _ _
      have hv1_in : τ₁ v₁ ∈ ({τ₂ u₂, τ₂ v₂} : Finset _) :=
        hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1_in hv1_in
      rcases hu1_in with hu | hu <;> rcases hv1_in with hv | hv
      · exact absurd (hτ₁ (hu.trans hv.symm)) (H₁.ne_of_adj huv₁)
      · rcases hcross_eq u₁ u₂ hu with ⟨x, rfl, rfl⟩
        rcases hcross_eq v₁ v₂ hv with ⟨y, rfl, rfl⟩
        refine ⟨{x, y}, ⟨x, y, ⟨huv₁, huv₂⟩, rfl⟩, ?_⟩
        rw [← hS₁]; ext z; simp
      · rcases hcross_eq u₁ v₂ hu with ⟨x, rfl, rfl⟩
        rcases hcross_eq v₁ u₂ hv with ⟨y, rfl, rfl⟩
        refine ⟨{x, y}, ⟨x, y, ⟨huv₁, huv₂.symm⟩, rfl⟩, ?_⟩
        rw [← hS₁]; ext z; simp
      · exact absurd (hτ₁ (hu.trans hv.symm)) (H₁.ne_of_adj huv₁)
    · rintro ⟨e, ⟨x, y, ⟨h1, h2⟩, rfl⟩, rfl⟩
      refine ⟨⟨{φ₁ x, φ₁ y}, ⟨φ₁ x, φ₁ y, h1, rfl⟩, by ext z; simp⟩,
        ⟨{φ₂ x, φ₂ y}, ⟨φ₂ x, φ₂ y, h2, rfl⟩, ?_⟩⟩
      ext z
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Function.comp_apply]
      constructor
      · rintro ⟨w, rfl | rfl, rfl⟩
        · exact ⟨x, Or.inl rfl, (glueInr_comp_eq φ₁ φ₂ hφ₂ x).symm⟩
        · exact ⟨y, Or.inr rfl, (glueInr_comp_eq φ₁ φ₂ hφ₂ y).symm⟩
      · rintro ⟨a, ha, rfl⟩
        rcases ha with rfl | rfl
        · exact ⟨φ₂ a, Or.inl rfl, glueInr_comp_eq φ₁ φ₂ hφ₂ a⟩
        · exact ⟨φ₂ a, Or.inr rfl, glueInr_comp_eq φ₁ φ₂ hφ₂ a⟩
  change EG.card + EF.card = E₁.card + E₂.card
  rw [hEG_eq]
  have hcard1 : (E₁.image (Finset.image τ₁)).card = E₁.card :=
    Finset.card_image_of_injective _ (Finset.image_injective hτ₁)
  have hcard2 : (E₂.image (Finset.image τ₂)).card = E₂.card :=
    Finset.card_image_of_injective _ (Finset.image_injective hτ₂)
  have hcardF : (EF.image (Finset.image (τ₁ ∘ φ₁))).card = EF.card :=
    Finset.card_image_of_injective _ (Finset.image_injective (hτ₁.comp hφ₁))
  have hu := Finset.card_union_add_card_inter (E₁.image (Finset.image τ₁)) (E₂.image (Finset.image τ₂))
  rw [hInt_eq, hcard1, hcard2, hcardF] at hu
  exact hu

-- Proposition 3.1 (claim_2)
theorem prove_claim_2 : claim_2 := by
  have h1 : ∀ {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
      {f : ProbScheme H}, InA1 f → ∀ [DecidableRel H.Adj], IsWitnessScheme f := by
    intro V _ _ H f hf
    induction hf with
    | @base V₀ _ _ H₀ f₀ e he =>
      intro decH₀ G
      rw [he.2 G]
      have hcard : edgeCard H₀ = 1 :=
        (edgeCard_of_iso e he.1).symm.trans edgeCard_singleEdge
      rw [hcard, Nat.cast_one, one_mul]
      have hunif : unifFuncDist V₀ G.n (nonEmptyGraph_pos G) =
          transportDist (Equiv.arrowCongr e (Equiv.refl (Fin G.n)))
            (unifFuncDist (Fin 2) G.n (nonEmptyGraph_pos G)) := by
        haveI : Nonempty (Fin G.n) := ⟨⟨0, nonEmptyGraph_pos G⟩⟩
        exact (transportDist_unifDist _).symm
      rw [hunif, relEntropy_transportDist]
      exact le_refl (De G)
    | @couple V₁ V₂ V₀ _ _ _ _ _ _ H₁ H₂ H₀ f₁ f₂ _ _ k β₁ β₂ hβ₁ hβ₂ hind₁ hind₂ hjoint f₀ e he ih1 ih2 =>
      intro decH₀ G
      classical
      have hedge_iso : edgeCard H₀ = edgeCard (gluedGraph H₁ H₂ β₁ β₂) :=
        (edgeCard_of_iso e he.1).symm
      have hedge_glued := edgeCard_gluedGraph H₁ H₂ β₁ β₂ hβ₁ hβ₂
      have hFint_zero : edgeCard
          ({ Adj := fun x y : Fin k => H₁.Adj (β₁ x) (β₁ y) ∧ H₂.Adj (β₂ x) (β₂ y)
             symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
             loopless := ⟨fun x h => H₁.loopless.irrefl (β₁ x) h.1⟩ } : SimpleGraph (Fin k)) = 0 := by
        unfold edgeCard
        trans (∅ : Finset (Finset (Fin k))).card
        · congr 1
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨x, y, ⟨h1, _⟩, _⟩
          exact hind₁ (β₁ x) ⟨x, rfl⟩ (β₁ y) ⟨y, rfl⟩ h1
        · exact Finset.card_empty
      have hedge_sum : edgeCard H₀ = edgeCard H₁ + edgeCard H₂ := by
        have hgl : edgeCard (gluedGraph H₁ H₂ β₁ β₂) +
            edgeCard ({ Adj := fun x y : Fin k => H₁.Adj (β₁ x) (β₁ y) ∧ H₂.Adj (β₂ x) (β₂ y)
                        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                        loopless := ⟨fun x h => H₁.loopless.irrefl (β₁ x) h.1⟩ } : SimpleGraph (Fin k)) =
            edgeCard H₁ + edgeCard H₂ := by
          convert hedge_glued using 2
        rw [hedge_iso]; omega
      rw [he.2 G]
      have hunif : unifFuncDist V₀ G.n (nonEmptyGraph_pos G) =
          transportDist (Equiv.arrowCongr e (Equiv.refl (Fin G.n)))
            (unifFuncDist (GlueVert (V₁ := V₁) β₂) G.n (nonEmptyGraph_pos G)) := by
        haveI : Nonempty (Fin G.n) := ⟨⟨0, nonEmptyGraph_pos G⟩⟩
        exact (transportDist_unifDist _).symm
      rw [hunif, relEntropy_transportDist]
      dsimp only [coupleScheme]
      rw [relEntropy_coupleDist_unif G.n (nonEmptyGraph_pos G) (f₁.dist G) (f₂.dist G)
        β₁ β₂ hβ₁ hβ₂ (hjoint G)]
      haveI : Nonempty (Fin G.n) := ⟨⟨0, nonEmptyGraph_pos G⟩⟩
      have hnn : 0 ≤ relEntropy (vertexFactor (f₁.dist G) β₁) (unifFuncDist (Fin k) G.n (nonEmptyGraph_pos G)) :=
        relEntropy_nonneg_unif _
      have hih1 := ih1 G
      have hih2 := ih2 G
      rw [hedge_sum, Nat.cast_add]
      linarith
  refine ⟨fun V _ _ H _ f hf => h1 hf, ?_⟩
  intro V _ _ H _ ⟨f, hf⟩
  exact witness_implies_sidorenko (h1 hf)


-- Lemma 3.1 (claim_4), Theorem 1 (claim_3), Theorem 2 (claim_5)
private theorem relEntropy_subMarginal_singleton {V : Type} [Fintype V] [DecidableEq V]
    (G : NonEmptyGraph) (μ : FinProb (V → Fin G.n)) (v : V)
    (hv : pushDist μ (fun φ => φ v) = kappaDist G) :
    relEntropy (subMarginal μ {v}) (unifFuncDist {x : V // x ∈ ({v} : Finset V)} G.n (nonEmptyGraph_pos G)) =
      Dv G := by
  let e : ({x : V // x ∈ ({v} : Finset V)} → Fin G.n) ≃ Fin G.n :=
    { toFun := fun ψ => ψ ⟨v, Finset.mem_singleton_self v⟩
      invFun := fun c _ => c
      left_inv := fun ψ => by
        funext ⟨x, hx⟩
        have hxv : x = v := Finset.mem_singleton.mp hx
        subst hxv; rfl
      right_inv := fun _ => rfl }
  have h1 : transportDist e (subMarginal μ {v}) = kappaDist G := by
    rw [← pushDist_equiv_eq_transportDist]
    unfold subMarginal
    rw [pushDist_comp]
    exact hv
  haveI : Nonempty (Fin G.n) := ⟨⟨0, nonEmptyGraph_pos G⟩⟩
  have h2 : transportDist e (unifFuncDist {x : V // x ∈ ({v} : Finset V)} G.n (nonEmptyGraph_pos G)) =
      unifDist (Fin G.n) :=
    transportDist_unifDist e
  rw [← relEntropy_transportDist e, h1, h2]
  rfl

private theorem relEntropy_subMarginal_pair {V : Type} [Fintype V] [DecidableEq V]
    (G : NonEmptyGraph) (μ : FinProb (V → Fin G.n)) {u v : V} (huv : u ≠ v)
    (he : pushDist μ (fun φ (i : Fin 2) => if i = 0 then φ u else φ v) = unifEdge G) :
    relEntropy (subMarginal μ {u, v}) (unifFuncDist {x : V // x ∈ ({u, v} : Finset V)} G.n (nonEmptyGraph_pos G)) =
      De G := by
  let e : ({x : V // x ∈ ({u, v} : Finset V)} → Fin G.n) ≃ (Fin 2 → Fin G.n) :=
    { toFun := fun ψ i =>
        if i = 0 then ψ ⟨u, Finset.mem_insert_self u {v}⟩
        else ψ ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
      invFun := fun χ x => if x.val = u then χ 0 else χ 1
      left_inv := fun ψ => by
        funext ⟨x, hx⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp
        · simp [huv.symm]
      right_inv := fun χ => by
        funext i
        fin_cases i
        · simp
        · simp [huv.symm] }
  have h1 : transportDist e (subMarginal μ {u, v}) = unifEdge G := by
    rw [← pushDist_equiv_eq_transportDist]
    unfold subMarginal
    rw [pushDist_comp]
    exact he
  haveI : Nonempty (Fin G.n) := ⟨⟨0, nonEmptyGraph_pos G⟩⟩
  have h2 : transportDist e (unifFuncDist {x : V // x ∈ ({u, v} : Finset V)} G.n (nonEmptyGraph_pos G)) =
      unifFuncDist (Fin 2) G.n (nonEmptyGraph_pos G) :=
    transportDist_unifDist e
  rw [← relEntropy_transportDist e, h1, h2]
  rfl

private theorem forest_entropy_lower_sub {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (G : NonEmptyGraph) (μ : FinProb (V → Fin G.n))
    (hedge : ∀ u v : V, H.Adj u v →
      pushDist μ (fun φ (i : Fin 2) => if i = 0 then φ u else φ v) = unifEdge G)
    (hvert : ∀ v : V, pushDist μ (fun φ => φ v) = kappaDist G) :
    ∀ n : ℕ, ∀ A : Finset V, A.card = n → (H.induce (A : Set V)).IsAcyclic →
      relEntropy (subMarginal μ A) (unifFuncDist {x : V // x ∈ A} G.n (nonEmptyGraph_pos G)) ≥
        De G * ((inducedEdges H A).card : ℝ) -
          Dv G * (2 * ((inducedEdges H A).card : ℝ) - (A.card : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hcard hacyc
    by_cases h0 : n = 0
    · subst h0
      have hAe : A = ∅ := Finset.card_eq_zero.mp hcard
      subst hAe
      have hE : inducedEdges H ∅ = ∅ := by ext e; simp [inducedEdges]
      have hc1 : Fintype.card ({x : V // x ∈ (∅ : Finset V)} → Fin G.n) = 1 := by
        rw [Fintype.card_fun, Fintype.card_coe, Finset.card_empty, pow_zero]
      rw [relEntropy_card_one hc1, hE, Finset.card_empty]
      norm_num
    · by_cases h1 : n = 1
      · subst h1
        rcases Finset.card_eq_one.mp hcard with ⟨v, rfl⟩
        have hE : inducedEdges H {v} = ∅ := by
          ext e
          simp only [inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_exists, not_and, Finset.mem_singleton]
          rintro x rfl y rfl hxy _
          exact H.loopless.irrefl _ hxy
        rw [relEntropy_subMarginal_singleton G μ v (hvert v), hE, Finset.card_empty,
          Finset.card_singleton]
        norm_num
      · by_cases hconn : (H.induce (A : Set V)).Connected
        · have : Nonempty {x : V // x ∈ A} := by
            have hpos : 0 < A.card := by omega
            rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
            exact ⟨⟨v, hv⟩⟩
          have : Nontrivial {x : V // x ∈ A} := by
            rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe, hcard]
            omega
          have htree : (H.induce (A : Set V)).IsTree := ⟨hconn, hacyc⟩
          rcases htree.exists_ne_and_degree_eq_one with ⟨u, _, _, hdeg1, _⟩
          have hcard1 : ((H.induce (A : Set V)).neighborFinset u).card = 1 := hdeg1
          rcases Finset.card_eq_one.mp hcard1 with ⟨w, hw_eq⟩
          have hw_mem : w ∈ (H.induce (A : Set V)).neighborFinset u := by rw [hw_eq]; simp
          have huw : H.Adj u.val w.val :=
            (SimpleGraph.mem_neighborFinset (H.induce (A : Set V)) u w).mp hw_mem
          have huw_ne : u.val ≠ w.val := H.ne_of_adj huw
          by_cases h2 : n = 2
          · have hA_eq : A = {u.val, w.val} := (Finset.eq_of_subset_of_card_le (by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact u.property
              · exact w.property) (by rw [Finset.card_pair huw_ne, hcard, h2])).symm
            have hE : inducedEdges H {u.val, w.val} = {{u.val, w.val}} := by
              ext e
              simp only [inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Finset.mem_insert]
              constructor
              · rintro ⟨x, hx, y, hy, hxy, rfl⟩
                rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                · exact absurd hxy (H.loopless.irrefl _)
                · rfl
                · exact Finset.pair_comm _ _
                · exact absurd hxy (H.loopless.irrefl _)
              · rintro rfl; exact ⟨u.val, Or.inl rfl, w.val, Or.inr rfl, huw, rfl⟩
            rw [hA_eq, relEntropy_subMarginal_pair G μ huw_ne (hedge u.val w.val huw),
              hE, Finset.card_singleton, Finset.card_pair huw_ne]
            norm_num
          · let A₁ : Finset V := {u.val, w.val}
            let A₂ : Finset V := A.erase u.val
            have hAun : A₁ ∪ A₂ = A := by
              ext x
              simp only [A₁, A₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_erase]
              constructor
              · rintro ((rfl | rfl) | ⟨_, hx⟩)
                · exact u.property
                · exact w.property
                · exact hx
              · intro hx
                by_cases hxu : x = u.val
                · exact Or.inl (Or.inl hxu)
                · exact Or.inr ⟨hxu, hx⟩
            have hAint : A₁ ∩ A₂ = {w.val} := by
              ext x
              simp only [A₁, A₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_erase]
              constructor
              · rintro ⟨rfl | rfl, hne, _⟩
                · exact absurd rfl hne
                · rfl
              · rintro rfl
                exact ⟨Or.inr rfl, huw_ne.symm, w.property⟩
            have hE_eq : inducedEdges H A = insert {u.val, w.val} (inducedEdges H A₂) := by
              ext e
              simp only [inducedEdges, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
                true_and, A₂, Finset.mem_erase]
              constructor
              · rintro ⟨x, hx, y, hy, hxy, rfl⟩
                by_cases hxu : x = u.val
                · subst hxu
                  left
                  have hmem : (⟨y, hy⟩ : {z : V // z ∈ A}) ∈ (H.induce (A : Set V)).neighborFinset u :=
                    (SimpleGraph.mem_neighborFinset (H.induce (A : Set V)) u ⟨y, hy⟩).mpr hxy
                  rw [hw_eq, Finset.mem_singleton] at hmem
                  have hyw : y = w.val := congrArg Subtype.val hmem
                  rw [hyw]
                · by_cases hyu : y = u.val
                  · subst hyu
                    left
                    have hmem : (⟨x, hx⟩ : {z : V // z ∈ A}) ∈ (H.induce (A : Set V)).neighborFinset u :=
                      (SimpleGraph.mem_neighborFinset (H.induce (A : Set V)) u ⟨x, hx⟩).mpr hxy.symm
                    rw [hw_eq, Finset.mem_singleton] at hmem
                    have hxw : x = w.val := congrArg Subtype.val hmem
                    rw [hxw, Finset.pair_comm]
                  · right; exact ⟨x, ⟨hxu, hx⟩, y, ⟨hyu, hy⟩, hxy, rfl⟩
              · rintro (rfl | ⟨x, ⟨_, hx⟩, y, ⟨_, hy⟩, hxy, rfl⟩)
                · exact ⟨u.val, u.property, w.val, w.property, huw, rfl⟩
                · exact ⟨x, hx, y, hy, hxy, rfl⟩
            have hnotmem : ({u.val, w.val} : Finset V) ∉ inducedEdges H A₂ := by
              simp only [inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and, A₂,
                Finset.mem_erase, not_exists, not_and]
              intro x hx y hy _ heq
              have hu_in : u.val ∈ ({x, y} : Finset V) := heq ▸ Finset.mem_insert_self u.val {w.val}
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
              rcases hu_in with h | h
              · exact hx.1 h.symm
              · exact hy.1 h.symm
            have hE_card : (inducedEdges H A).card = (inducedEdges H A₂).card + 1 := by
              rw [hE_eq, Finset.card_insert_of_notMem hnotmem]
            have hA₂_card : A₂.card = n - 1 := by
              rw [Finset.card_erase_of_mem u.property, hcard]
            have hA_card_eq : A.card = A₂.card + 1 := by omega
            have hA₂_acyc : (H.induce (A₂ : Set V)).IsAcyclic := by
              intro x c hc
              let emb : H.induce (A₂ : Set V) ↪g H.induce (A : Set V) :=
                { toFun := fun z => ⟨z.val, (Finset.mem_erase.mp z.property).2⟩
                  inj' := fun a b h => Subtype.ext (congrArg (Subtype.val : {z : V // z ∈ A} → V) h)
                  map_rel_iff' := Iff.rfl }
              exact hacyc (c.map emb.toHom) (hc.map emb.injective)
            have hih2 := ih (n - 1) (by omega) A₂ hA₂_card hA₂_acyc
            have hsup := subMarginal_supermod G.n (nonEmptyGraph_pos G) μ A₁ A₂
            rw [hAun, hAint] at hsup
            have hD1 := relEntropy_subMarginal_pair G μ huw_ne (hedge u.val w.val huw)
            have hDw := relEntropy_subMarginal_singleton G μ w.val (hvert w.val)
            rw [hE_card, hA_card_eq]
            push_cast
            linarith
        · have hpos : 0 < A.card := by omega
          rcases Finset.card_pos.mp hpos with ⟨v₀, hv₀⟩
          let u₀ : {x : V // x ∈ A} := ⟨v₀, hv₀⟩
          have hex : ∃ u₁ : {x : V // x ∈ A}, ¬ (H.induce (A : Set V)).Reachable u₀ u₁ := by
            by_contra hall
            push_neg at hall
            have : Nonempty {x : V // x ∈ A} := ⟨u₀⟩
            apply hconn
            exact ⟨fun a b => (hall a).symm.trans (hall b)⟩
          rcases hex with ⟨u₁, hu₁⟩
          classical
          let A₁ : Finset V := A.filter (fun x =>
            ∃ hx : x ∈ A, (H.induce (A : Set V)).Reachable u₀ ⟨x, hx⟩)
          let A₂ : Finset V := A \ A₁
          have hAun : A₁ ∪ A₂ = A := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
          have hAint : A₁ ∩ A₂ = ∅ := Finset.inter_sdiff_self A₁ A
          have hv₀_in : v₀ ∈ A₁ := by
            simp only [A₁, Finset.mem_filter]
            exact ⟨hv₀, hv₀, SimpleGraph.Reachable.refl u₀⟩
          have hu₁_in : u₁.val ∈ A₂ := by
            simp only [A₂, Finset.mem_sdiff, A₁, Finset.mem_filter]
            exact ⟨u₁.property, fun h => hu₁ h.2.choose_spec⟩
          have hA₁_lt : A₁.card < n := by
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
            have hmem : u₁.val ∈ A₁ := by rw [h]; exact u₁.property
            exact (Finset.mem_sdiff.mp hu₁_in).2 hmem
          have hA₂_lt : A₂.card < n := by
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset, fun h => ?_⟩
            have hmem : v₀ ∈ A₂ := by rw [h]; exact hv₀
            exact (Finset.mem_sdiff.mp hmem).2 hv₀_in
          have hnocross : ∀ x ∈ A₁, ∀ y ∈ A₂, ¬ H.Adj x y := by
            intro x hx y hy hxy
            have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
            have hxR : (H.induce (A : Set V)).Reachable u₀ ⟨x, hxA⟩ := (Finset.mem_filter.mp hx).2.choose_spec
            have hyA : y ∈ A := (Finset.mem_sdiff.mp hy).1
            have hyR : (H.induce (A : Set V)).Reachable u₀ ⟨y, hyA⟩ :=
              hxR.trans (SimpleGraph.Adj.reachable hxy)
            have hy1 : y ∈ A₁ := by
              simp only [A₁, Finset.mem_filter]
              exact ⟨hyA, hyA, hyR⟩
            exact (Finset.mem_sdiff.mp hy).2 hy1
          have hE_un : inducedEdges H A = inducedEdges H A₁ ∪ inducedEdges H A₂ := by
            ext e
            simp only [inducedEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨x, hx, y, hy, hxy, rfl⟩
              rw [← hAun] at hx hy
              rcases Finset.mem_union.mp hx with hx1 | hx2 <;>
                rcases Finset.mem_union.mp hy with hy1 | hy2
              · exact Or.inl ⟨x, hx1, y, hy1, hxy, rfl⟩
              · exact absurd hxy (hnocross x hx1 y hy2)
              · exact absurd hxy.symm (hnocross y hy1 x hx2)
              · exact Or.inr ⟨x, hx2, y, hy2, hxy, rfl⟩
            · rintro (⟨x, hx, y, hy, hxy, rfl⟩ | ⟨x, hx, y, hy, hxy, rfl⟩)
              · exact ⟨x, hAun ▸ Finset.mem_union_left A₂ hx, y, hAun ▸ Finset.mem_union_left A₂ hy, hxy, rfl⟩
              · exact ⟨x, hAun ▸ Finset.mem_union_right A₁ hx, y, hAun ▸ Finset.mem_union_right A₁ hy, hxy, rfl⟩
          have hE_disj : Disjoint (inducedEdges H A₁) (inducedEdges H A₂) := by
            rw [Finset.disjoint_left]
            intro e he1 he2
            rcases (Finset.mem_filter.mp he1).2 with ⟨x, hx1, y, _, _, rfl⟩
            rcases (Finset.mem_filter.mp he2).2 with ⟨a, ha2, b, hb2, _, heq⟩
            have hx_in : x ∈ ({a, b} : Finset V) := heq ▸ Finset.mem_insert_self x {y}
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
            rcases hx_in with rfl | rfl
            · exact (Finset.mem_sdiff.mp ha2).2 hx1
            · exact (Finset.mem_sdiff.mp hb2).2 hx1
          have hE_card : (inducedEdges H A).card = (inducedEdges H A₁).card + (inducedEdges H A₂).card := by
            rw [hE_un, Finset.card_union_of_disjoint hE_disj]
          have hA_card : A.card = A₁.card + A₂.card := by
            rw [← hAun, Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hAint)]
          have hA₁_acyc : (H.induce (A₁ : Set V)).IsAcyclic := by
            intro x c hc
            let emb : H.induce (A₁ : Set V) ↪g H.induce (A : Set V) :=
              { toFun := fun z => ⟨z.val, (Finset.mem_filter.mp z.property).1⟩
                inj' := fun a b h => Subtype.ext (congrArg (Subtype.val : {z : V // z ∈ A} → V) h)
                map_rel_iff' := Iff.rfl }
            exact hacyc (c.map emb.toHom) (hc.map emb.injective)
          have hA₂_acyc : (H.induce (A₂ : Set V)).IsAcyclic := by
            intro x c hc
            let emb : H.induce (A₂ : Set V) ↪g H.induce (A : Set V) :=
              { toFun := fun z => ⟨z.val, (Finset.mem_sdiff.mp z.property).1⟩
                inj' := fun a b h => Subtype.ext (congrArg (Subtype.val : {z : V // z ∈ A} → V) h)
                map_rel_iff' := Iff.rfl }
            exact hacyc (c.map emb.toHom) (hc.map emb.injective)
          have hih1 := ih A₁.card hA₁_lt A₁ rfl hA₁_acyc
          have hih2 := ih A₂.card hA₂_lt A₂ rfl hA₂_acyc
          have hsup := subMarginal_supermod G.n (nonEmptyGraph_pos G) μ A₁ A₂
          rw [hAun, hAint] at hsup
          have hc1 : Fintype.card ({x : V // x ∈ (∅ : Finset V)} → Fin G.n) = 1 := by
            rw [Fintype.card_fun, Fintype.card_coe, Finset.card_empty, pow_zero]
          rw [relEntropy_card_one hc1] at hsup
          rw [hE_card, hA_card]
          push_cast
          linarith

theorem prove_claim_4 : claim_4 := by
  intro V _ _ H _ hacyc G μ _ hedge hvert
  have hacyc' : (H.induce ((Finset.univ : Finset V) : Set V)).IsAcyclic := by
    intro x c hc
    let emb : H.induce ((Finset.univ : Finset V) : Set V) ↪g H :=
      { toFun := fun z => z.val
        inj' := fun a b h => Subtype.ext h
        map_rel_iff' := Iff.rfl }
    exact hacyc (c.map emb.toHom) (hc.map emb.injective)
  have hmain := forest_entropy_lower_sub H G μ hedge hvert Finset.univ.card Finset.univ rfl hacyc'
  let e : ({v : V // v ∈ (Finset.univ : Finset V)} → Fin G.n) ≃ (V → Fin G.n) :=
    Equiv.arrowCongr (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)) (Equiv.refl (Fin G.n))
  have h1 : transportDist e (subMarginal μ Finset.univ) = μ := by
    rw [← pushDist_equiv_eq_transportDist]
    unfold subMarginal
    rw [pushDist_comp]
    have hfn : (e ∘ resSub (Finset.univ : Finset V)) = Equiv.refl (V → Fin G.n) := by
      funext φ v; rfl
    rw [hfn, pushDist_equiv_eq_transportDist]
    apply finProb_ext; intro φ; rfl
  haveI : Nonempty (Fin G.n) := ⟨⟨0, nonEmptyGraph_pos G⟩⟩
  have h2 : transportDist e (unifFuncDist {v : V // v ∈ (Finset.univ : Finset V)} G.n (nonEmptyGraph_pos G)) =
      unifFuncDist V G.n (nonEmptyGraph_pos G) :=
    transportDist_unifDist e
  have hE : (inducedEdges H Finset.univ).card = edgeCard H := by
    unfold inducedEdges edgeCard
    congr 1; ext S; simp
  rw [← relEntropy_transportDist e, h1, h2] at hmain
  rw [hE, Finset.card_univ] at hmain
  exact hmain

-- Handshake bound for graphs without isolated vertices
private theorem card_le_two_mul_edgeCard_of_no_iso {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hnoiso : ∀ v : V, ∃ w : V, H.Adj v w) :
    Fintype.card V ≤ 2 * edgeCard H := by
  let P : Finset (V × V) := Finset.univ.filter (fun p => H.Adj p.1 p.2)
  let E : Finset (Finset V) := Finset.univ.filter (fun e => ∃ u v : V, H.Adj u v ∧ e = {u, v})
  have hV_le_P : Fintype.card V ≤ P.card := by
    calc Fintype.card V = ∑ _v : V, 1 := by simp
      _ ≤ ∑ v : V, (Finset.univ.filter (fun w : V => H.Adj v w)).card := by
        refine Finset.sum_le_sum (fun v _ => ?_)
        rcases hnoiso v with ⟨w, hvw⟩
        exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
      _ = P.card := by
        have hfib := Finset.card_eq_sum_card_fiberwise (s := P) (t := (Finset.univ : Finset V))
          (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
        rw [hfib]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        apply Finset.card_bij (fun w _ => (v, w))
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hw ⊢
          exact ⟨hw, trivial⟩
        · intro a _ b _ h; exact congrArg Prod.snd h
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hp
          exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2 ▸ hp.1⟩, Prod.ext hp.2.symm rfl⟩
  have hP_eq_2E : P.card = 2 * E.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := P) (t := E)
      (f := fun p : V × V => ({p.1, p.2} : Finset V))
      (fun p hp => by
        rw [Finset.mem_coe] at hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, p.2, (Finset.mem_filter.mp hp).2, rfl⟩)
    rw [hfib]
    have h2 : ∀ e ∈ E, (P.filter (fun p => ({p.1, p.2} : Finset V) = e)).card = 2 := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨u, v, huv, rfl⟩
      have hne : u ≠ v := H.ne_of_adj huv
      have hflt : P.filter (fun p => ({p.1, p.2} : Finset V) = {u, v}) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, P, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hab, heq⟩
          have ha : a ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_self a {b}
          have hb : b ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd hab (H.loopless.irrefl _)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd hab (H.loopless.irrefl _)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨huv, rfl⟩
          · exact ⟨huv.symm, Finset.pair_comm _ _⟩
      rw [hflt, Finset.card_pair (fun h => hne (congrArg Prod.fst h))]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  change Fintype.card V ≤ 2 * E.card
  omega

private theorem inA2_inA {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {f : ProbScheme H} (hf : InA2 f) : InA f := by
  induction hf with
  | base f e he => exact InA.base f e he
  | couple _ _ k β₁ β₂ hβ₁ hβ₂ _ _ hjoint f e he ih1 ih2 =>
    exact InA.couple ih1 ih2 k β₁ β₂ hβ₁ hβ₂ hjoint f e he

-- Theorem 1 (claim_3)
theorem prove_claim_3 : claim_3 := by
  have hstrong : ∀ {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
      {f : ProbScheme H}, InA2 f → ∀ [DecidableRel H.Adj] (G : NonEmptyGraph),
      relEntropy (f.dist G) (unifFuncDist V G.n (nonEmptyGraph_pos G)) ≤
        De G * (edgeCard H : ℝ) - Dv G * (2 * (edgeCard H : ℝ) - (Fintype.card V : ℝ)) := by
    intro V _ _ H f hf
    induction hf with
    | @base V₀ _ _ H₀ f₀ e he =>
      intro decH₀ G
      rw [he.2 G]
      have hcardE : edgeCard H₀ = 1 :=
        (edgeCard_of_iso e he.1).symm.trans edgeCard_singleEdge
      have hcardV : Fintype.card V₀ = 2 := by
        rw [← Fintype.card_congr e, Fintype.card_fin]
      rw [hcardE, hcardV]
      have hunif : unifFuncDist V₀ G.n (nonEmptyGraph_pos G) =
          transportDist (Equiv.arrowCongr e (Equiv.refl (Fin G.n)))
            (unifFuncDist (Fin 2) G.n (nonEmptyGraph_pos G)) := by
        haveI : Nonempty (Fin G.n) := ⟨⟨0, nonEmptyGraph_pos G⟩⟩
        exact (transportDist_unifDist _).symm
      rw [hunif, relEntropy_transportDist]
      change De G ≤ De G * (1 : ℝ) - Dv G * (2 * (1 : ℝ) - (2 : ℝ))
      linarith
    | @couple V₁ V₂ V₀ _ _ _ _ _ _ H₁ H₂ H₀ f₁ f₂ hf₁ hf₂ k β₁ β₂ hβ₁ hβ₂ hfor₁ hfor₂ hjoint f₀ e he ih1 ih2 =>
      intro decH₀ G
      classical
      let Fint : SimpleGraph (Fin k) :=
        { Adj := fun x y => H₁.Adj (β₁ x) (β₁ y) ∧ H₂.Adj (β₂ x) (β₂ y)
          symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
          loopless := ⟨fun x h => H₁.loopless.irrefl (β₁ x) h.1⟩ }
      have hFint_acyc : Fint.IsAcyclic := by
        intro x c hc
        let hom : Fint →g H₁.induce (Set.range β₁) :=
          { toFun := fun i => ⟨β₁ i, ⟨i, rfl⟩⟩
            map_rel' := fun h => h.1 }
        have hinj : Function.Injective hom := fun a b h => hβ₁ (congrArg Subtype.val h)
        exact hfor₁ (c.map hom) (hc.map hinj)
      let μ₃ := vertexFactor (f₁.dist G) β₁
      have hμ₃_hom : ∀ φ : Fin k → Fin G.n, μ₃.p φ ≠ 0 → IsGraphHom Fint G.adj φ := by
        intro φ hne
        have hex : ∃ ψ : V₁ → Fin G.n, ψ ∘ β₁ = φ ∧ (f₁.dist G).p ψ ≠ 0 := by
          by_contra hall
          push_neg at hall
          apply hne
          dsimp only [μ₃, vertexFactor, pushDist]
          exact Finset.sum_eq_zero (fun ψ hψ => hall ψ (Finset.mem_filter.mp hψ).2)
        rcases hex with ⟨ψ, rfl, hψne⟩
        have hhom := f₁.supported G ψ hψne
        intro i j hij
        exact hhom (β₁ i) (β₁ j) hij.1
      have hμ₃_edge : ∀ i j : Fin k, Fint.Adj i j →
          pushDist μ₃ (fun φ (t : Fin 2) => if t = 0 then φ i else φ j) = unifEdge G := by
        intro i j hij
        dsimp only [μ₃, vertexFactor]
        rw [pushDist_comp]
        exact (inA_properties (inA2_inA hf₁)).1 G (β₁ i) (β₁ j) hij.1
      have hμ₃_vert : ∀ i : Fin k, pushDist μ₃ (fun φ => φ i) = kappaDist G := by
        intro i
        dsimp only [μ₃, vertexFactor]
        rw [pushDist_comp]
        exact (inA_properties (inA2_inA hf₁)).2.1 G (β₁ i)
      letI decFint : DecidableRel Fint.Adj := fun x y =>
        inferInstanceAs (Decidable (H₁.Adj (β₁ x) (β₁ y) ∧ H₂.Adj (β₂ x) (β₂ y)))
      have hfor_lb := prove_claim_4 (Fin k) Fint hFint_acyc G μ₃ hμ₃_hom hμ₃_edge hμ₃_vert
      have hedge_iso : edgeCard H₀ = edgeCard (gluedGraph H₁ H₂ β₁ β₂) :=
        (edgeCard_of_iso e he.1).symm
      have hedge_glued : edgeCard (gluedGraph H₁ H₂ β₁ β₂) + edgeCard Fint =
          edgeCard H₁ + edgeCard H₂ := by
        convert edgeCard_gluedGraph H₁ H₂ β₁ β₂ hβ₁ hβ₂ using 2
      have hcardV_iso : Fintype.card V₀ = Fintype.card (GlueVert (V₁ := V₁) β₂) :=
        (Fintype.card_congr e).symm
      have hcardV_glued : Fintype.card (GlueVert (V₁ := V₁) β₂) + Fintype.card (Fin k) =
          Fintype.card V₁ + Fintype.card V₂ := card_glueVert (V₁ := V₁) β₂ hβ₂
      rw [he.2 G]
      have hunif : unifFuncDist V₀ G.n (nonEmptyGraph_pos G) =
          transportDist (Equiv.arrowCongr e (Equiv.refl (Fin G.n)))
            (unifFuncDist (GlueVert (V₁ := V₁) β₂) G.n (nonEmptyGraph_pos G)) := by
        haveI : Nonempty (Fin G.n) := ⟨⟨0, nonEmptyGraph_pos G⟩⟩
        exact (transportDist_unifDist _).symm
      rw [hunif, relEntropy_transportDist]
      dsimp only [coupleScheme]
      rw [relEntropy_coupleDist_unif G.n (nonEmptyGraph_pos G) (f₁.dist G) (f₂.dist G)
        β₁ β₂ hβ₁ hβ₂ (hjoint G)]
      have hih1 := ih1 G
      have hih2 := ih2 G
      have hE_R : (edgeCard H₀ : ℝ) + (edgeCard Fint : ℝ) = (edgeCard H₁ : ℝ) + (edgeCard H₂ : ℝ) := by
        have h : edgeCard H₀ + edgeCard Fint = edgeCard H₁ + edgeCard H₂ := by omega
        exact_mod_cast h
      have hV_R : (Fintype.card V₀ : ℝ) + (Fintype.card (Fin k) : ℝ) =
          (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) := by
        have h : Fintype.card V₀ + Fintype.card (Fin k) = Fintype.card V₁ + Fintype.card V₂ := by omega
        exact_mod_cast h
      have hDe_eq : De G * (edgeCard H₀ : ℝ) =
          De G * (edgeCard H₁ : ℝ) + De G * (edgeCard H₂ : ℝ) - De G * (edgeCard Fint : ℝ) := by
        have : (edgeCard H₀ : ℝ) = (edgeCard H₁ : ℝ) + (edgeCard H₂ : ℝ) - (edgeCard Fint : ℝ) := by linarith
        rw [this]; ring
      have hDv_eq : Dv G * (2 * (edgeCard H₀ : ℝ) - (Fintype.card V₀ : ℝ)) =
          Dv G * (2 * (edgeCard H₁ : ℝ) - (Fintype.card V₁ : ℝ)) +
          Dv G * (2 * (edgeCard H₂ : ℝ) - (Fintype.card V₂ : ℝ)) -
          Dv G * (2 * (edgeCard Fint : ℝ) - (Fintype.card (Fin k) : ℝ)) := by
        have h1 : (edgeCard H₀ : ℝ) = (edgeCard H₁ : ℝ) + (edgeCard H₂ : ℝ) - (edgeCard Fint : ℝ) := by linarith
        have h2 : (Fintype.card V₀ : ℝ) = (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) - (Fintype.card (Fin k) : ℝ) := by linarith
        rw [h1, h2]; ring
      linarith
  have h1 : ∀ {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
      {f : ProbScheme H}, InA2 f → ∀ [DecidableRel H.Adj], IsWitnessScheme f := by
    intro V _ _ H f hf _ G
    have hs := hstrong hf G
    have hdeg := (inA_properties (inA2_inA hf)).2.2
    have hle : Fintype.card V ≤ 2 * edgeCard H := card_le_two_mul_edgeCard_of_no_iso H hdeg
    have hleR : (Fintype.card V : ℝ) ≤ 2 * (edgeCard H : ℝ) := by exact_mod_cast hle
    haveI : Nonempty (Fin G.n) := ⟨⟨0, nonEmptyGraph_pos G⟩⟩
    have hDv : 0 ≤ Dv G := relEntropy_nonneg_unif (kappaDist G)
    have hprod : 0 ≤ Dv G * (2 * (edgeCard H : ℝ) - (Fintype.card V : ℝ)) :=
      mul_nonneg hDv (sub_nonneg.mpr hleR)
    linarith
  refine ⟨fun V _ _ H _ f hf => h1 hf, ?_⟩
  intro V _ _ H _ ⟨f, hf⟩
  exact witness_implies_sidorenko (h1 hf)

-- Theorem 2 (claim_5)
theorem prove_claim_5 : claim_5 := by
  intro V _ _ H _ f hfA A ⟨c, hc, w, hw, q, hq, hsH⟩
  apply witness_implies_sidorenko (f := restrictScheme f A)
  intro G
  let g : Finset V → ℝ := fun S =>
    relEntropy (subMarginal (f.dist G) S) (unifFuncDist {v : V // v ∈ S} G.n (nonEmptyGraph_pos G))
  let ip : (Finset V → ℝ) → ℝ := fun v => ∑ S : Finset V, g S * v S
  have hip_add : ∀ u v : Finset V → ℝ, ip (u + v) = ip u + ip v := fun u v => by
    unfold ip
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun S _ => by simp only [Pi.add_apply]; ring)
  have hip_smul : ∀ (a : ℝ) (v : Finset V → ℝ), ip (a • v) = a * ip v := fun a v => by
    unfold ip
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have hip_sub : ∀ u v : Finset V → ℝ, ip (u - v) = ip u - ip v := fun u v => by
    unfold ip
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun S _ => by simp only [Pi.sub_apply]; ring)
  have hip_neg : ∀ v : Finset V → ℝ, ip (-v) = -ip v := fun v => by
    unfold ip
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun S _ => by simp only [Pi.neg_apply]; ring)
  have hip_sum : ∀ {ι : Type} (s : Finset ι) (F : ι → Finset V → ℝ),
      ip (∑ i ∈ s, F i) = ∑ i ∈ s, ip (F i) := by
    intro ι s F
    classical
    induction s using Finset.induction_on with
    | empty => simp [ip]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hip_add, ih]
  have hip_ind : ∀ S : Finset V, ip (ind S) = g S := fun S => by
    unfold ip
    have hterm : ∀ T : Finset V, g T * ind S T = if T = S then g S else 0 := fun T => by
      by_cases hT : T = S
      · subst hT; simp [ind]
      · simp [ind, hT]
    simp_rw [hterm]
    simp
  have hip_tVec : ∀ X Y : Finset V, ip (tVec X Y) = g (X ∪ Y) - g X - g Y + g (X ∩ Y) := fun X Y => by
    unfold tVec
    rw [hip_add, hip_sub, hip_sub, hip_ind, hip_ind, hip_ind, hip_ind]
  have hg_emp : g ∅ = 0 := by
    have hc1 : Fintype.card ({v : V // v ∈ (∅ : Finset V)} → Fin G.n) = 1 := by
      rw [Fintype.card_fun, Fintype.card_coe, Finset.card_empty, pow_zero]
    exact relEntropy_card_one hc1 _ _
  have hg_nn : ∀ S : Finset V, 0 ≤ g S := fun S => by
    haveI : Nonempty (Fin G.n) := ⟨⟨0, nonEmptyGraph_pos G⟩⟩
    exact relEntropy_nonneg_unif _
  have hip_tVec_nn : ∀ X Y : Finset V, 0 ≤ ip (tVec X Y) := fun X Y => by
    rw [hip_tVec]
    have hsup := subMarginal_supermod G.n (nonEmptyGraph_pos G) (f.dist G) X Y
    linarith
  have hip_c : ip c = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨p, hp, rfl⟩
      rw [hip_tVec]
      have heq := subMarginal_condIndep_eq G.n (nonEmptyGraph_pos G) (f.dist G) p.1 p.2 (hp G)
      linarith
    · simp [ip]
    · intro x y _ _ hx hy; rw [hip_add, hx, hy, add_zero]
    · intro a x _ hx; rw [hip_smul, hx, mul_zero]
  have hip_w : ip w = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨p, ⟨e, he⟩, rfl⟩
      rw [hip_sub, hip_ind, hip_ind]
      have h1 := he G
      haveI : Nonempty (Fin G.n) := ⟨⟨0, nonEmptyGraph_pos G⟩⟩
      have h2 : transportDist (Equiv.arrowCongr e (Equiv.refl (Fin G.n)))
          (unifFuncDist {v : V // v ∈ p.1} G.n (nonEmptyGraph_pos G)) =
          unifFuncDist {v : V // v ∈ p.2} G.n (nonEmptyGraph_pos G) :=
        transportDist_unifDist _
      have hg2 : g p.2 = g p.1 := by
        dsimp only [g]
        rw [h1, ← h2, relEntropy_transportDist]
      linarith
    · simp [ip]
    · intro x y _ _ hx hy; rw [hip_add, hx, hy, add_zero]
    · intro a x _ hx; rw [hip_smul, hx, mul_zero]
  have hip_q : 0 ≤ ip q := by
    rcases hq with ⟨c₀, α, β, hα, hβ, rfl⟩
    rw [hip_add, hip_add, hip_smul, hip_ind, hg_emp, mul_zero, zero_add]
    apply add_nonneg
    · rw [hip_sum]
      refine Finset.sum_nonneg (fun X _ => ?_)
      rw [hip_sum]
      refine Finset.sum_nonneg (fun Y _ => ?_)
      rw [hip_smul]
      exact mul_nonneg (hα X Y) (hip_tVec_nn X Y)
    · rw [hip_sum]
      refine Finset.sum_nonneg (fun X _ => ?_)
      rw [hip_smul, hip_ind]
      exact mul_nonneg (hβ X) (hg_nn X)
  have hsH_nn : 0 ≤ ip (sH H A) := by
    rw [hsH, hip_add, hip_add, hip_c, hip_w]
    linarith
  have hsH_eval : ip (sH H A) = - g A + ∑ e ∈ inducedEdges H A, g e := by
    unfold sH
    rw [hip_add, hip_neg, hip_ind, hip_sum]
    congr 1
    exact Finset.sum_congr rfl (fun e _ => hip_ind e)
  have hedge_val : ∀ e ∈ inducedEdges H A, g e = De G := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨u, _, v, _, huv, rfl⟩
    exact relEntropy_subMarginal_pair G (f.dist G) (H.ne_of_adj huv)
      ((inA_properties hfA).1 G u v huv)
  have hE_card : (inducedEdges H A).card = edgeCard (H.induce (A : Set V)) := by
    unfold inducedEdges edgeCard
    apply Finset.card_bij (fun e _ => Finset.univ.filter (fun v : {x : V // x ∈ A} => v.val ∈ e))
    · intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨u, hu, v, hv, huv, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨u, hu⟩, ⟨v, hv⟩, huv, ?_⟩
      ext ⟨x, hx⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff]
    · intro e₁ he₁ e₂ he₂ h
      rcases (Finset.mem_filter.mp he₁).2 with ⟨u₁, hu₁, v₁, hv₁, _, rfl⟩
      rcases (Finset.mem_filter.mp he₂).2 with ⟨u₂, hu₂, v₂, hv₂, _, rfl⟩
      ext x
      constructor
      · intro hx
        have hxA : x ∈ A := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hmem : (⟨x, hxA⟩ : {z : V // z ∈ A}) ∈
            Finset.univ.filter (fun z : {z : V // z ∈ A} => z.val ∈ ({u₂, v₂} : Finset V)) := by
          rw [← h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        exact (Finset.mem_filter.mp hmem).2
      · intro hx
        have hxA : x ∈ A := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hmem : (⟨x, hxA⟩ : {z : V // z ∈ A}) ∈
            Finset.univ.filter (fun z : {z : V // z ∈ A} => z.val ∈ ({u₁, v₁} : Finset V)) := by
          rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        exact (Finset.mem_filter.mp hmem).2
    · intro e' he'
      rcases (Finset.mem_filter.mp he').2 with ⟨u, v, huv, rfl⟩
      refine ⟨{u.val, v.val}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨u.val, u.property, v.val, v.property, huv, rfl⟩⟩, ?_⟩
      ext ⟨x, hx⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff]
  rw [hsH_eval, Finset.sum_congr rfl hedge_val, Finset.sum_const, nsmul_eq_mul, hE_card] at hsH_nn
  change g A ≤ (edgeCard (H.induce (A : Set V)) : ℝ) * De G
  linarith


-- ============================================================
-- Part 10: Wave 2C — Theorem 6 (claim_17), Corollary 8.1 (claim_18), Theorem 3 (claim_8)
-- ============================================================

private theorem probScheme_ext {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {f₁ f₂ : ProbScheme H} (h : ∀ G : NonEmptyGraph, f₁.dist G = f₂.dist G) : f₁ = f₂ := by
  cases f₁; cases f₂
  congr
  funext G
  exact h G

private theorem unique_dist_of_2reducible_ge2 {V : Type} [Fintype V] [DecidableEq V]
    (M : BHypergraph V) (hred : IsKReducible 2 M) (hge : ∀ K ∈ M.edges, 2 ≤ K.card)
    (G : NonEmptyGraph) (μ₁ μ₂ : FinProb (V → Fin G.n))
    (hci1 : ∀ A₁ ∈ M.edges, ∀ A₂ ∈ M.edges, (A₁, A₂) ∈ M.rel → CondIndepPairDist μ₁ A₁ A₂)
    (he1 : ∀ u v : V, (frameGraph M).Adj u v →
      pushDist μ₁ (fun φ (i : Fin 2) => if i = 0 then φ u else φ v) = unifEdge G)
    (hci2 : ∀ A₁ ∈ M.edges, ∀ A₂ ∈ M.edges, (A₁, A₂) ∈ M.rel → CondIndepPairDist μ₂ A₁ A₂)
    (he2 : ∀ u v : V, (frameGraph M).Adj u v →
      pushDist μ₂ (fun φ (i : Fin 2) => if i = 0 then φ u else φ v) = unifEdge G) :
    μ₁ = μ₂ := by
  have hsub : ∀ n : ℕ, ∀ T ∈ M.edges, T.card = n → subMarginal μ₁ T = subMarginal μ₂ T := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hT hcard
      by_cases hle : n ≤ 2
      · have h2 : T.card = 2 := by have := hge T hT; omega
        rcases Finset.card_eq_two.mp h2 with ⟨u, v, huv, rfl⟩
        have hadj : (frameGraph M).Adj u v := ⟨huv, hT⟩
        let e : ({x : V // x ∈ ({u, v} : Finset V)} → Fin G.n) ≃ (Fin 2 → Fin G.n) :=
          { toFun := fun ψ i =>
              if i = 0 then ψ ⟨u, Finset.mem_insert_self u {v}⟩
              else ψ ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
            invFun := fun χ x => if x.val = u then χ 0 else χ 1
            left_inv := fun ψ => by
              funext ⟨x, hx⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · simp
              · simp [huv.symm]
            right_inv := fun χ => by
              funext i; fin_cases i <;> simp [huv.symm] }
        have hm1 : transportDist e (subMarginal μ₁ {u, v}) = unifEdge G := by
          rw [← pushDist_equiv_eq_transportDist]; unfold subMarginal; rw [pushDist_comp]
          exact he1 u v hadj
        have hm2 : transportDist e (subMarginal μ₂ {u, v}) = unifEdge G := by
          rw [← pushDist_equiv_eq_transportDist]; unfold subMarginal; rw [pushDist_comp]
          exact he2 u v hadj
        apply finProb_ext
        intro ψ
        have hp := congrArg (fun d : FinProb (Fin 2 → Fin G.n) => d.p (e ψ)) (hm1.trans hm2.symm)
        simpa [transportDist] using hp
      · have hgt : 2 < T.card := by omega
        rcases hred.2 T hT hgt with ⟨A₁, hA₁, A₂, hA₂, rfl, hmax, hrel⟩
        have h1 : subMarginal μ₁ A₁ = subMarginal μ₂ A₁ :=
          ih A₁.card (by omega) A₁ hA₁ rfl
        have h2 : subMarginal μ₁ A₂ = subMarginal μ₂ A₂ :=
          ih A₂.card (by omega) A₂ hA₂ rfl
        have h12 : subMarginal μ₁ (A₁ ∩ A₂) = subMarginal μ₂ (A₁ ∩ A₂) := by
          have ha : pushDist (subMarginal μ₁ A₁) (fun φ => φ ∘ resInterL A₁ A₂) = subMarginal μ₁ (A₁ ∩ A₂) := by
            unfold subMarginal; rw [pushDist_comp]; rfl
          have hb : pushDist (subMarginal μ₂ A₁) (fun φ => φ ∘ resInterL A₁ A₂) = subMarginal μ₂ (A₁ ∩ A₂) := by
            unfold subMarginal; rw [pushDist_comp]; rfl
          rw [← ha, ← hb, h1]
        have hc1 := hci1 A₁ hA₁ A₂ hA₂ hrel
        have hc2 := hci2 A₁ hA₁ A₂ hA₂ hrel
        apply finProb_ext
        intro φ
        let φ_int : {v : V // v ∈ A₁ ∩ A₂} → Fin G.n :=
          fun v => φ ⟨v.val, Finset.mem_union_left A₂ (Finset.mem_inter.mp v.property).1⟩
        by_cases h0 : (subMarginal μ₁ (A₁ ∩ A₂)).p φ_int = 0
        · have h0' : (subMarginal μ₂ (A₁ ∩ A₂)).p φ_int = 0 := by rw [← h12]; exact h0
          have hmp1 := subMarginal_measPres_subset μ₁ (S := A₁ ∩ A₂) (T := A₁ ∪ A₂)
            (Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_left)
          have hmp2 := subMarginal_measPres_subset μ₂ (S := A₁ ∩ A₂) (T := A₁ ∪ A₂)
            (Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_left)
          have hz1 : (subMarginal μ₁ (A₁ ∪ A₂)).p φ = 0 := isMeasPres_absCont hmp1 h0
          have hz2 : (subMarginal μ₂ (A₁ ∪ A₂)).p φ = 0 := isMeasPres_absCont hmp2 h0'
          rw [hz1, hz2]
        · have hs1 := hc1 φ
          have hs2 := hc2 φ
          rw [← h1, ← h2, ← h12] at hs2
          exact mul_right_cancel₀ h0 (hs1.trans hs2.symm)
  have huniv := hsub Finset.univ.card Finset.univ hred.1 rfl
  let e : ({v : V // v ∈ (Finset.univ : Finset V)} → Fin G.n) ≃ (V → Fin G.n) :=
    Equiv.arrowCongr (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)) (Equiv.refl (Fin G.n))
  have hm1 : transportDist e (subMarginal μ₁ Finset.univ) = μ₁ := by
    rw [← pushDist_equiv_eq_transportDist]; unfold subMarginal; rw [pushDist_comp]
    have hfn : (e ∘ resSub (Finset.univ : Finset V)) = Equiv.refl (V → Fin G.n) := by
      funext φ v; rfl
    rw [hfn, pushDist_equiv_eq_transportDist]; apply finProb_ext; intro φ; rfl
  have hm2 : transportDist e (subMarginal μ₂ Finset.univ) = μ₂ := by
    rw [← pushDist_equiv_eq_transportDist]; unfold subMarginal; rw [pushDist_comp]
    have hfn : (e ∘ resSub (Finset.univ : Finset V)) = Equiv.refl (V → Fin G.n) := by
      funext φ v; rfl
    rw [hfn, pushDist_equiv_eq_transportDist]; apply finProb_ext; intro φ; rfl
  rw [← hm1, ← hm2, huniv]

private theorem schemeEquiv_trans {V₁ V₂ V₃ : Type}
    [Fintype V₁] [Fintype V₂] [Fintype V₃] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} {H₃ : SimpleGraph V₃}
    {f₁ : ProbScheme H₁} {f₂ : ProbScheme H₂} {f₃ : ProbScheme H₃}
    {e₁ : V₁ ≃ V₂} {e₂ : V₂ ≃ V₃}
    (h1 : SchemeEquiv e₁ f₁ f₂) (h2 : SchemeEquiv e₂ f₂ f₃) :
    SchemeEquiv (e₁.trans e₂) f₁ f₃ := by
  refine ⟨fun u v => (h1.1 u v).trans (h2.1 (e₁ u) (e₁ v)), fun G => ?_⟩
  rw [h2.2 G, h1.2 G]
  apply finProb_ext
  intro φ
  rfl

private theorem inA_of_schemeEquiv {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    {f₁ : ProbScheme H₁} {f₂ : ProbScheme H₂} (e : V ≃ W)
    (he : SchemeEquiv e f₁ f₂) (hf₁ : InA f₁) : InA f₂ := by
  cases hf₁ with
  | base _ e₀ he₀ =>
    exact InA.base f₂ (e₀.trans e) (schemeEquiv_trans he₀ he)
  | couple hf_a hf_b k β₁ β₂ hβ₁ hβ₂ hjoint _ e₀ he₀ =>
    exact InA.couple hf_a hf_b k β₁ β₂ hβ₁ hβ₂ hjoint f₂ (e₀.trans e) (schemeEquiv_trans he₀ he)

private noncomputable def transportScheme {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : V ≃ W) (hadj : ∀ u v : V, H₁.Adj u v ↔ H₂.Adj (e u) (e v))
    (f₁ : ProbScheme H₁) : ProbScheme H₂ where
  dist := fun G => transportDist (Equiv.arrowCongr e (Equiv.refl (Fin G.n))) (f₁.dist G)
  supported := fun G φ hne => by
    have hhom := f₁.supported G (φ ∘ e) hne
    intro u v huv
    have huv' : H₁.Adj (e.symm u) (e.symm v) := (hadj (e.symm u) (e.symm v)).mpr (by simpa using huv)
    simpa using hhom (e.symm u) (e.symm v) huv'

private theorem transportScheme_equiv {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : V ≃ W) (hadj : ∀ u v : V, H₁.Adj u v ↔ H₂.Adj (e u) (e v))
    (f₁ : ProbScheme H₁) :
    SchemeEquiv e f₁ (transportScheme e hadj f₁) :=
  ⟨hadj, fun _ => rfl⟩

private theorem condIndepPairDist_symm {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {μ : FinProb (V → W)} {A B : Finset V}
    (h : CondIndepPairDist μ A B) : CondIndepPairDist μ B A := by
  intro φ
  let φ' : {v : V // v ∈ A ∪ B} → W := fun v => φ ⟨v.val, Finset.union_comm A B ▸ v.property⟩
  have hspec := h φ'
  have heq_un : (subMarginal μ (B ∪ A)).p φ = (subMarginal μ (A ∪ B)).p φ' := by
    unfold subMarginal pushDist
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hχ; funext ⟨v, hv⟩; exact congrFun hχ ⟨v, Finset.union_comm A B ▸ hv⟩
    · intro hχ; funext ⟨v, hv⟩; exact congrFun hχ ⟨v, Finset.union_comm B A ▸ hv⟩
  have heq_int :
      (subMarginal μ (B ∩ A)).p (fun v => φ ⟨v.val, Finset.mem_union_left A (Finset.mem_inter.mp v.property).1⟩) =
      (subMarginal μ (A ∩ B)).p (fun v => φ' ⟨v.val, Finset.mem_union_left B (Finset.mem_inter.mp v.property).1⟩) := by
    unfold subMarginal pushDist
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hχ; funext ⟨v, hv⟩; exact congrFun hχ ⟨v, Finset.inter_comm A B ▸ hv⟩
    · intro hχ; funext ⟨v, hv⟩; exact congrFun hχ ⟨v, Finset.inter_comm B A ▸ hv⟩
  rw [heq_un, heq_int, hspec, mul_comm]

private theorem condIndepPairDist_of_push {V₁ V₂ W : Type}
    [Fintype V₁] [Fintype V₂] [Fintype W] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W]
    (τ : V₁ → V₂) (hτ : Function.Injective τ)
    (μ₂ : FinProb (V₂ → W)) (μ₁ : FinProb (V₁ → W))
    (hpush : pushDist μ₂ (fun ψ => ψ ∘ τ) = μ₁)
    {A B : Finset V₁} (hci : CondIndepPairDist μ₁ A B) :
    CondIndepPairDist μ₂ (A.image τ) (B.image τ) := by
  have hsub_eq : ∀ (S : Finset V₁) (χ : {w : V₂ // w ∈ S.image τ} → W),
      (subMarginal μ₂ (S.image τ)).p χ =
      (subMarginal μ₁ S).p (fun v => χ ⟨τ v.val, Finset.mem_image_of_mem τ v.property⟩) := by
    intro S χ
    rw [← hpush]
    unfold subMarginal
    rw [pushDist_comp]
    unfold pushDist
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · intro hψ; funext ⟨v, hv⟩; exact congrFun hψ ⟨τ v, Finset.mem_image_of_mem τ hv⟩
    · intro hψ; funext ⟨w, hw⟩
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      exact congrFun hψ ⟨v, hv⟩
  intro φ
  have hun : A.image τ ∪ B.image τ = (A ∪ B).image τ := by rw [Finset.image_union]
  have hint : A.image τ ∩ B.image τ = (A ∩ B).image τ := (Finset.image_inter _ _ hτ).symm
  let φ_un : {w : V₂ // w ∈ (A ∪ B).image τ} → W := fun w => φ ⟨w.val, by rw [hun]; exact w.property⟩
  let φ_1 : {v : V₁ // v ∈ A ∪ B} → W := fun v => φ_un ⟨τ v.val, Finset.mem_image_of_mem τ v.property⟩
  have h1 : (subMarginal μ₂ (A.image τ ∪ B.image τ)).p φ = (subMarginal μ₁ (A ∪ B)).p φ_1 := by
    rw [← hsub_eq (A ∪ B) φ_un]
    unfold subMarginal pushDist
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hψ; funext ⟨w, hw⟩; exact congrFun hψ ⟨w, by rw [hun]; exact hw⟩
    · intro hψ; funext ⟨w, hw⟩; exact congrFun hψ ⟨w, by rw [← hun]; exact hw⟩
  have h2 : (subMarginal μ₂ (A.image τ ∩ B.image τ)).p
      (fun w => φ ⟨w.val, Finset.mem_union_left _ (Finset.mem_inter.mp w.property).1⟩) =
      (subMarginal μ₁ (A ∩ B)).p
        (fun v => φ_1 ⟨v.val, Finset.mem_union_left B (Finset.mem_inter.mp v.property).1⟩) := by
    let χ : {w : V₂ // w ∈ (A ∩ B).image τ} → W :=
      fun w => φ ⟨w.val, Finset.mem_union_left _ (Finset.mem_inter.mp (by rw [hint]; exact w.property)).1⟩
    rw [← hsub_eq (A ∩ B) χ]
    unfold subMarginal pushDist
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hψ; funext ⟨w, hw⟩; exact congrFun hψ ⟨w, by rw [hint]; exact hw⟩
    · intro hψ; funext ⟨w, hw⟩; exact congrFun hψ ⟨w, by rw [← hint]; exact hw⟩
  have h3 := hsub_eq A (fun w => φ ⟨w.val, Finset.mem_union_left _ w.property⟩)
  have h4 := hsub_eq B (fun w => φ ⟨w.val, Finset.mem_union_right _ w.property⟩)
  rw [h1, h2, h3, h4]
  exact hci φ_1

private theorem coupleDist_p_eq {V₁ V₂ F W : Type}
    [Fintype V₁] [Fintype V₂] [Fintype F] [Fintype W]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq F] [DecidableEq W]
    (μ₁ : FinProb (V₁ → W)) (μ₂ : FinProb (V₂ → W))
    (φ₁ : F → V₁) (φ₂ : F → V₂) (hφ₂ : Function.Injective φ₂)
    (hjoint : vertexFactor μ₁ φ₁ = vertexFactor μ₂ φ₂)
    (ψ : GlueVert (V₁ := V₁) φ₂ → W) :
    (coupleDist μ₁ μ₂ φ₁ φ₂ hφ₂ hjoint).p ψ =
      if (vertexFactor μ₁ φ₁).p ((ψ ∘ glueInl φ₂) ∘ φ₁) = 0 then 0
      else μ₁.p (ψ ∘ glueInl φ₂) * μ₂.p (ψ ∘ glueInr φ₁ φ₂) /
        (vertexFactor μ₁ φ₁).p ((ψ ∘ glueInl φ₂) ∘ φ₁) := rfl

-- Marginalization of coupleDist onto (K₁.image τ₁, K₂.image τ₂) containing F
private theorem subMarginal_coupleDist_union_eval {V₁ V₂ F W : Type}
    [Fintype V₁] [Fintype V₂] [Fintype F] [Fintype W]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq F] [DecidableEq W]
    (μ₁ : FinProb (V₁ → W)) (μ₂ : FinProb (V₂ → W))
    (φ₁ : F → V₁) (φ₂ : F → V₂) (hφ₁ : Function.Injective φ₁) (hφ₂ : Function.Injective φ₂)
    (hjoint : vertexFactor μ₁ φ₁ = vertexFactor μ₂ φ₂)
    (K₁ : Finset V₁) (K₂ : Finset V₂)
    (hFK₁ : Finset.univ.image φ₁ ⊆ K₁) (hFK₂ : Finset.univ.image φ₂ ⊆ K₂)
    (φ : {w : GlueVert (V₁ := V₁) φ₂ // w ∈ K₁.image (glueInl φ₂) ∪ K₂.image (glueInr φ₁ φ₂)} → W) :
    let μ := coupleDist μ₁ μ₂ φ₁ φ₂ hφ₂ hjoint
    let τ₁ := glueInl (V₁ := V₁) φ₂
    let τ₂ := glueInr φ₁ φ₂
    let φA : {v : V₁ // v ∈ K₁} → W := fun v => φ ⟨τ₁ v.val, Finset.mem_union_left _ (Finset.mem_image_of_mem τ₁ v.property)⟩
    let φB : {v : V₂ // v ∈ K₂} → W := fun v => φ ⟨τ₂ v.val, Finset.mem_union_right _ (Finset.mem_image_of_mem τ₂ v.property)⟩
    let z₀ : F → W := fun x => φ ⟨τ₁ (φ₁ x), Finset.mem_union_left _ (Finset.mem_image_of_mem τ₁ (hFK₁ (Finset.mem_image_of_mem φ₁ (Finset.mem_univ x))))⟩
    (subMarginal μ (K₁.image τ₁ ∪ K₂.image τ₂)).p φ =
      if (vertexFactor μ₁ φ₁).p z₀ = 0 then 0
      else (subMarginal μ₁ K₁).p φA * (subMarginal μ₂ K₂).p φB / (vertexFactor μ₁ φ₁).p z₀ := by
  dsimp only
  let μ := coupleDist μ₁ μ₂ φ₁ φ₂ hφ₂ hjoint
  let μ₃ := vertexFactor μ₁ φ₁
  let τ₁ := glueInl (V₁ := V₁) φ₂
  let τ₂ := glueInr φ₁ φ₂
  let φA : {v : V₁ // v ∈ K₁} → W := fun v => φ ⟨τ₁ v.val, Finset.mem_union_left _ (Finset.mem_image_of_mem τ₁ v.property)⟩
  let φB : {v : V₂ // v ∈ K₂} → W := fun v => φ ⟨τ₂ v.val, Finset.mem_union_right _ (Finset.mem_image_of_mem τ₂ v.property)⟩
  let z₀ : F → W := fun x => φ ⟨τ₁ (φ₁ x), Finset.mem_union_left _ (Finset.mem_image_of_mem τ₁ (hFK₁ (Finset.mem_image_of_mem φ₁ (Finset.mem_univ x))))⟩
  let S₁ : Finset (V₁ → W) := Finset.univ.filter (fun ψ₁ => resSub K₁ ψ₁ = φA)
  let S₂ : Finset (V₂ → W) := Finset.univ.filter (fun ψ₂ => resSub K₂ ψ₂ = φB)
  have hS1_z : ∀ ψ₁ ∈ S₁, ψ₁ ∘ φ₁ = z₀ := by
    intro ψ₁ hψ₁
    have h := (Finset.mem_filter.mp hψ₁).2
    funext x
    exact congrFun h ⟨φ₁ x, hFK₁ (Finset.mem_image_of_mem φ₁ (Finset.mem_univ x))⟩
  have hS2_z : ∀ ψ₂ ∈ S₂, ψ₂ ∘ φ₂ = z₀ := by
    intro ψ₂ hψ₂
    have h := (Finset.mem_filter.mp hψ₂).2
    funext x
    have h1 := congrFun h ⟨φ₂ x, hFK₂ (Finset.mem_image_of_mem φ₂ (Finset.mem_univ x))⟩
    have h2 : τ₂ (φ₂ x) = τ₁ (φ₁ x) := glueInr_comp_eq φ₁ φ₂ hφ₂ x
    simpa only [Function.comp_apply, resSub, φB, z₀, h2] using h1
  have hsum : (subMarginal μ (K₁.image τ₁ ∪ K₂.image τ₂)).p φ =
      ∑ p ∈ S₁ ×ˢ S₂,
        (if μ₃.p z₀ = 0 then 0 else μ₁.p p.1 * μ₂.p p.2 / μ₃.p z₀) := by
    unfold subMarginal pushDist
    refine Finset.sum_bij (fun ψ _ => (ψ ∘ τ₁, ψ ∘ τ₂)) ?_ ?_ ?_ ?_
    · intro ψ hψ
      have hres := (Finset.mem_filter.mp hψ).2
      rw [Finset.mem_product]
      constructor
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          funext ⟨v, hv⟩
          exact congrFun hres ⟨τ₁ v, Finset.mem_union_left _ (Finset.mem_image_of_mem τ₁ hv)⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          funext ⟨v, hv⟩
          exact congrFun hres ⟨τ₂ v, Finset.mem_union_right _ (Finset.mem_image_of_mem τ₂ hv)⟩⟩
    · intro ψa _ ψb _ h
      have h1 : ψa ∘ τ₁ = ψb ∘ τ₁ := congrArg Prod.fst h
      have h2 : ψa ∘ τ₂ = ψb ∘ τ₂ := congrArg Prod.snd h
      have heq : glueFuncEquiv φ₁ φ₂ hφ₂ ψa = glueFuncEquiv φ₁ φ₂ hφ₂ ψb :=
        Subtype.ext (Prod.ext h1 h2)
      exact (glueFuncEquiv φ₁ φ₂ hφ₂).injective heq
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hEq : p.1 ∘ φ₁ = p.2 ∘ φ₂ := (hS1_z p.1 hp1).trans (hS2_z p.2 hp2).symm
      let ψ := (glueFuncEquiv φ₁ φ₂ hφ₂).symm ⟨p, hEq⟩
      have hψ1 : ψ ∘ τ₁ = p.1 := congrArg (fun r => r.val.1) ((glueFuncEquiv φ₁ φ₂ hφ₂).apply_symm_apply ⟨p, hEq⟩)
      have hψ2 : ψ ∘ τ₂ = p.2 := congrArg (fun r => r.val.2) ((glueFuncEquiv φ₁ φ₂ hφ₂).apply_symm_apply ⟨p, hEq⟩)
      refine ⟨ψ, ?_, Prod.ext hψ1 hψ2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      funext ⟨w, hw⟩
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · rcases Finset.mem_image.mp hw1 with ⟨v, hv, rfl⟩
        have h1 := congrFun hψ1 v
        have h2 := congrFun (Finset.mem_filter.mp hp1).2 ⟨v, hv⟩
        exact h1.trans h2
      · rcases Finset.mem_image.mp hw2 with ⟨v, hv, rfl⟩
        have h1 := congrFun hψ2 v
        have h2 := congrFun (Finset.mem_filter.mp hp2).2 ⟨v, hv⟩
        exact h1.trans h2
    · intro ψ hψ
      have hres := (Finset.mem_filter.mp hψ).2
      have hψ1_in : ψ ∘ τ₁ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        funext ⟨v, hv⟩
        exact congrFun hres ⟨τ₁ v, Finset.mem_union_left _ (Finset.mem_image_of_mem τ₁ hv)⟩⟩
      have hz : (ψ ∘ τ₁) ∘ φ₁ = z₀ := hS1_z (ψ ∘ τ₁) hψ1_in
      dsimp only [τ₁] at hz
      change (coupleDist μ₁ μ₂ φ₁ φ₂ hφ₂ hjoint).p ψ = _
      rw [coupleDist_p_eq, hz]
  rw [hsum]
  by_cases hz : (vertexFactor μ₁ φ₁).p z₀ = 0
  · rw [if_pos hz]
    exact Finset.sum_eq_zero (fun _ _ => by dsimp only [μ₃]; rw [if_pos hz])
  · rw [if_neg hz]
    have hneg : ∀ p ∈ S₁ ×ˢ S₂,
        (if μ₃.p z₀ = 0 then 0 else μ₁.p p.1 * μ₂.p p.2 / μ₃.p z₀) =
        μ₁.p p.1 * μ₂.p p.2 / μ₃.p z₀ := fun _ _ => if_neg hz
    rw [Finset.sum_congr rfl hneg, Finset.sum_product]
    have hfactor : (∑ x ∈ S₁, ∑ y ∈ S₂, μ₁.p x * μ₂.p y / μ₃.p z₀) =
        (∑ x ∈ S₁, μ₁.p x) * (∑ y ∈ S₂, μ₂.p y) / μ₃.p z₀ := by
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum, Finset.sum_div]
    rw [hfactor]
    rfl

private theorem condIndepPairDist_coupleDist_sub {V₁ V₂ F W : Type}
    [Fintype V₁] [Fintype V₂] [Fintype F] [Fintype W]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq F] [DecidableEq W]
    (μ₁ : FinProb (V₁ → W)) (μ₂ : FinProb (V₂ → W))
    (φ₁ : F → V₁) (φ₂ : F → V₂) (hφ₁ : Function.Injective φ₁) (hφ₂ : Function.Injective φ₂)
    (hjoint : vertexFactor μ₁ φ₁ = vertexFactor μ₂ φ₂)
    (K₁ : Finset V₁) (K₂ : Finset V₂)
    (hFK₁ : Finset.univ.image φ₁ ⊆ K₁) (hFK₂ : Finset.univ.image φ₂ ⊆ K₂) :
    CondIndepPairDist (coupleDist μ₁ μ₂ φ₁ φ₂ hφ₂ hjoint)
      (K₁.image (glueInl φ₂)) (K₂.image (glueInr φ₁ φ₂)) := by
  let μ := coupleDist μ₁ μ₂ φ₁ φ₂ hφ₂ hjoint
  let τ₁ := glueInl (V₁ := V₁) φ₂
  let τ₂ := glueInr φ₁ φ₂
  have hτ₁ : Function.Injective τ₁ := Sum.inl_injective
  have hτ₂ : Function.Injective τ₂ := glueInr_inj φ₁ φ₂ hφ₁
  have hcross : ∀ (u : V₁) (v : V₂), τ₁ u = τ₂ v → ∃ x : F, φ₁ x = u ∧ φ₂ x = v := by
    intro u v huv
    by_cases hv : v ∈ Finset.univ.image φ₂
    · simp only [τ₁, τ₂, glueInl, glueInr, dif_pos hv] at huv
      have hspec := Classical.choose_spec (Finset.mem_image.mp hv)
      exact ⟨Classical.choose (Finset.mem_image.mp hv), (Sum.inl.inj huv).symm, hspec.2⟩
    · simp only [τ₁, τ₂, glueInl, glueInr, dif_neg hv] at huv
      exact absurd huv Sum.inl_ne_inr
  have hInt : K₁.image τ₁ ∩ K₂.image τ₂ = Finset.univ.image (τ₁ ∘ φ₁) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨⟨u, _, rfl⟩, ⟨v, _, hv⟩⟩
      rcases hcross u v hv.symm with ⟨x, rfl, _⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨φ₁ x, hFK₁ (Finset.mem_image_of_mem φ₁ (Finset.mem_univ x)), rfl⟩,
        ⟨φ₂ x, hFK₂ (Finset.mem_image_of_mem φ₂ (Finset.mem_univ x)), glueInr_comp_eq φ₁ φ₂ hφ₂ x⟩⟩
  intro φ
  let φA : {v : V₁ // v ∈ K₁} → W := fun v => φ ⟨τ₁ v.val, Finset.mem_union_left _ (Finset.mem_image_of_mem τ₁ v.property)⟩
  let φB : {v : V₂ // v ∈ K₂} → W := fun v => φ ⟨τ₂ v.val, Finset.mem_union_right _ (Finset.mem_image_of_mem τ₂ v.property)⟩
  let z₀ : F → W := fun x => φ ⟨τ₁ (φ₁ x), Finset.mem_union_left _ (Finset.mem_image_of_mem τ₁ (hFK₁ (Finset.mem_image_of_mem φ₁ (Finset.mem_univ x))))⟩
  have hA : (subMarginal μ (K₁.image τ₁)).p (fun v => φ ⟨v.val, Finset.mem_union_left _ v.property⟩) =
      (subMarginal μ₁ K₁).p φA := by
    rw [← coupleDist_proj1 μ₁ μ₂ φ₁ φ₂ hφ₂ hjoint]
    unfold subMarginal; rw [pushDist_comp]; unfold pushDist
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · intro hψ; funext ⟨v, hv⟩; exact congrFun hψ ⟨τ₁ v, Finset.mem_image_of_mem τ₁ hv⟩
    · intro hψ; funext ⟨w, hw⟩; rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      exact congrFun hψ ⟨v, hv⟩
  have hB : (subMarginal μ (K₂.image τ₂)).p (fun v => φ ⟨v.val, Finset.mem_union_right _ v.property⟩) =
      (subMarginal μ₂ K₂).p φB := by
    rw [← coupleDist_proj2 μ₁ μ₂ φ₁ φ₂ hφ₂ hjoint]
    unfold subMarginal; rw [pushDist_comp]; unfold pushDist
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · intro hψ; funext ⟨v, hv⟩; exact congrFun hψ ⟨τ₂ v, Finset.mem_image_of_mem τ₂ hv⟩
    · intro hψ; funext ⟨w, hw⟩; rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      exact congrFun hψ ⟨v, hv⟩
  have hZ : (subMarginal μ (K₁.image τ₁ ∩ K₂.image τ₂)).p
      (fun v => φ ⟨v.val, Finset.mem_union_left _ (Finset.mem_inter.mp v.property).1⟩) =
      (vertexFactor μ₁ φ₁).p z₀ := by
    unfold vertexFactor
    rw [← coupleDist_proj1 μ₁ μ₂ φ₁ φ₂ hφ₂ hjoint, pushDist_comp]
    unfold subMarginal pushDist
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · intro hψ; funext x
      have hx : τ₁ (φ₁ x) ∈ K₁.image τ₁ ∩ K₂.image τ₂ := by
        rw [hInt]; exact Finset.mem_image_of_mem (τ₁ ∘ φ₁) (Finset.mem_univ x)
      exact congrFun hψ ⟨τ₁ (φ₁ x), hx⟩
    · intro hψ; funext ⟨w, hw⟩
      have hw' : w ∈ Finset.univ.image (τ₁ ∘ φ₁) := hInt ▸ hw
      rcases Finset.mem_image.mp hw' with ⟨x, _, rfl⟩
      exact congrFun hψ x
  have hUn := subMarginal_coupleDist_union_eval μ₁ μ₂ φ₁ φ₂ hφ₁ hφ₂ hjoint K₁ K₂ hFK₁ hFK₂ φ
  rw [hA, hB, hZ, hUn]
  by_cases hz : (vertexFactor μ₁ φ₁).p z₀ = 0
  · rw [if_pos hz, zero_mul]
    have hmp : IsMeasPres (subMarginal μ₁ K₁) (vertexFactor μ₁ φ₁)
        (fun χ x => χ ⟨φ₁ x, hFK₁ (Finset.mem_image_of_mem φ₁ (Finset.mem_univ x))⟩) := by
      intro y
      have h : pushDist (subMarginal μ₁ K₁)
          (fun χ x => χ ⟨φ₁ x, hFK₁ (Finset.mem_image_of_mem φ₁ (Finset.mem_univ x))⟩) =
          vertexFactor μ₁ φ₁ := by
        unfold subMarginal vertexFactor; rw [pushDist_comp]; rfl
      exact congrArg (fun d => d.p y) h.symm
    have hA0 : (subMarginal μ₁ K₁).p φA = 0 := isMeasPres_absCont hmp hz
    rw [hA0, zero_mul]
  · rw [if_neg hz, div_mul_cancel₀ _ hz]

-- Theorem 6 (claim_17)
theorem prove_claim_17 : claim_17 := by
  have hexist : ∀ {V : Type} [Fintype V] [DecidableEq V] {N : BHypergraph V},
      IsReflComplex N →
      ∃ f : ProbScheme (frameGraph N),
        InA f ∧ (∀ p ∈ N.rel, p ∈ CI f) ∧ (∀ A ∈ N.edges, InA (restrictScheme f A)) := by
    intro V _ _ N hN
    induction hN with
    | @trivial V₀ _ _ M₀ hiso =>
      rcases hiso with ⟨e, hE, hB⟩
      have hadj : ∀ u v : Fin 2, singleEdgeGraph.Adj u v ↔ (frameGraph M₀).Adj (e u) (e v) := by
        intro u v
        simp only [singleEdgeGraph, frameGraph, ← hE, trivialKReflComplex, Finset.image_singleton,
          Finset.mem_singleton]
        constructor
        · intro hne
          refine ⟨fun h => hne (e.injective h), ?_⟩
          have h01 : ({u, v} : Finset (Fin 2)) = Finset.univ := by
            ext x; fin_cases u <;> fin_cases v <;> fin_cases x <;> simp_all
          rw [← h01]; ext x; simp
        · rintro ⟨hne, _⟩; exact fun h => hne (congrArg e h)
      let f₀ := transportScheme e hadj edgeScheme
      have hf₀_inA : InA f₀ := InA.base f₀ e (transportScheme_equiv e hadj edgeScheme)
      refine ⟨f₀, hf₀_inA, ?_, ?_⟩
      · intro p hp
        rw [← hB] at hp
        simp [trivialKReflComplex] at hp
      · intro A hA
        rw [← hE] at hA
        simp only [trivialKReflComplex, Finset.image_singleton, Finset.mem_singleton] at hA
        subst hA
        have hA_univ : (Finset.univ : Finset (Fin 2)).image e = Finset.univ := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          exact ⟨e.symm x, e.apply_symm_apply x⟩
        let e' : V₀ ≃ {v : V₀ // v ∈ (Finset.univ : Finset (Fin 2)).image e} :=
          { toFun := fun v => ⟨v, hA_univ.symm ▸ Finset.mem_univ v⟩
            invFun := fun v => v.val
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        apply inA_of_schemeEquiv e' _ hf₀_inA
        refine ⟨fun _ _ => Iff.rfl, fun G => ?_⟩
        dsimp only [restrictScheme]
        rw [← pushDist_equiv_eq_transportDist]
        rfl
    | @step V₀ W₀ _ _ _ _ M₀ hM₀ L hL X hXL N₀ hiso ih =>
      rcases ih with ⟨f_M, hfM_inA, hfM_rel, hfM_res⟩
      let φ₁ : {v : V₀ // v ∈ X} → V₀ := fun x => x.val
      let φ₂ : {v : V₀ // v ∈ X} → {v : V₀ // v ∈ L} := fun x => ⟨x.val, hXL x.property⟩
      let τ₁ := glueInl (V₁ := V₀) φ₂
      let τ₂ := glueInr φ₁ φ₂
      have hφ₁ : Function.Injective φ₁ := fun a b h => Subtype.ext h
      have hφ₂ : Function.Injective φ₂ := fun a b h =>
        Subtype.ext (congrArg (Subtype.val : {v : V₀ // v ∈ L} → V₀) h)
      have hτ₁ : Function.Injective τ₁ := Sum.inl_injective
      have hτ₂ : Function.Injective τ₂ := glueInr_inj φ₁ φ₂ hφ₁
      let f_L : ProbScheme ((frameGraph M₀).induce (L : Set V₀)) := restrictScheme f_M L
      have hfL_inA : InA f_L := hfM_res L hL
      have hjoint : ∀ G : NonEmptyGraph,
          vertexFactor (f_M.dist G) φ₁ = vertexFactor (f_L.dist G) φ₂ := by
        intro G
        dsimp only [f_L, restrictScheme, vertexFactor, subMarginal]
        rw [pushDist_comp]
        rfl
      let f_c := coupleScheme f_M f_L φ₁ φ₂ hφ₂ hjoint
      have hbasic_M₀ := isKReflComplex_basic hM₀
      have hbasic_L := subBHypergraph_basic hbasic_M₀.2 hL
      have hadj_glued : ∀ x y : GlueVert (V₁ := V₀) φ₂,
          (gluedGraph (frameGraph M₀) ((frameGraph M₀).induce (L : Set V₀)) φ₁ φ₂).Adj x y ↔
          (frameGraph (rOp M₀ L X hXL)).Adj x y := by
        intro x y
        dsimp only [rOp]
        rw [frameGraph_glueStar_adj M₀ (subBHypergraph M₀ L) φ₁ φ₂ hφ₁ hbasic_M₀.2 hbasic_L.2]
        constructor
        · rintro ⟨_, ⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩⟩
          · exact Or.inl ⟨u, v, huv, rfl, rfl⟩
          · exact Or.inr ⟨u, v, (subBHypergraph_frameGraph_adj M₀ L u v).mpr huv, rfl, rfl⟩
        · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩)
          · exact ⟨fun h => (frameGraph M₀).ne_of_adj huv (hτ₁ h), Or.inl ⟨u, v, huv, rfl, rfl⟩⟩
          · rw [subBHypergraph_frameGraph_adj] at huv
            exact ⟨fun h => (frameGraph M₀).ne_of_adj huv (congrArg Subtype.val (hτ₂ h)),
              Or.inr ⟨u, v, huv, rfl, rfl⟩⟩
      let f_R : ProbScheme (frameGraph (rOp M₀ L X hXL)) :=
        transportScheme (Equiv.refl _) hadj_glued f_c
      have hfR_dist : ∀ G : NonEmptyGraph, f_R.dist G = f_c.dist G := fun G => by
        apply finProb_ext; intro ψ; rfl
      have hfR_inA : InA f_R := by
        let eX : Fin (Fintype.card {v : V₀ // v ∈ X}) ≃ {v : V₀ // v ∈ X} := (Fintype.equivFin _).symm
        let β₁ := φ₁ ∘ eX
        let β₂ := φ₂ ∘ eX
        have hβ₁ : Function.Injective β₁ := hφ₁.comp eX.injective
        have hβ₂ : Function.Injective β₂ := hφ₂.comp eX.injective
        have hjoint' : ∀ G : NonEmptyGraph,
            vertexFactor (f_M.dist G) β₁ = vertexFactor (f_L.dist G) β₂ := by
          intro G
          have h1 : vertexFactor (f_M.dist G) β₁ = pushDist (vertexFactor (f_M.dist G) φ₁) (fun χ => χ ∘ eX) := by
            unfold vertexFactor; rw [pushDist_comp]; rfl
          have h2 : vertexFactor (f_L.dist G) β₂ = pushDist (vertexFactor (f_L.dist G) φ₂) (fun χ => χ ∘ eX) := by
            unfold vertexFactor; rw [pushDist_comp]; rfl
          rw [h1, h2, hjoint G]
        have him_eq : Finset.univ.image β₂ = Finset.univ.image φ₂ := by
          ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, β₂, Function.comp_apply]
          exact ⟨fun ⟨i, hi⟩ => ⟨eX i, hi⟩, fun ⟨x, hx⟩ => ⟨eX.symm x, by simpa using hx⟩⟩
        let eV : GlueVert (V₁ := V₀) β₂ ≃ GlueVert (V₁ := V₀) φ₂ :=
          Equiv.sumCongr (Equiv.refl V₀)
            { toFun := fun v => ⟨v.val, him_eq ▸ v.property⟩
              invFun := fun v => ⟨v.val, him_eq.symm ▸ v.property⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have heV_inl : ∀ u : V₀, eV (glueInl β₂ u) = τ₁ u := fun _ => rfl
        have heV_inr : ∀ v : {x : V₀ // x ∈ L}, eV (glueInr β₁ β₂ v) = τ₂ v := by
          intro v
          by_cases hv : v ∈ Finset.univ.image β₂
          · have hv' : v ∈ Finset.univ.image φ₂ := him_eq ▸ hv
            simp only [glueInr, dif_pos hv, eV, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
              τ₂, dif_pos hv']
            have h1 := (Classical.choose_spec (Finset.mem_image.mp hv)).2
            have h2 := (Classical.choose_spec (Finset.mem_image.mp hv')).2
            have heq := hφ₂ (h1.trans h2.symm)
            change Sum.inl (φ₁ (eX (Classical.choose (Finset.mem_image.mp hv)))) =
              Sum.inl (φ₁ (Classical.choose (Finset.mem_image.mp hv')))
            rw [heq]
          · have hv' : v ∉ Finset.univ.image φ₂ := by rwa [← him_eq]
            simp only [glueInr, dif_neg hv, eV, Equiv.sumCongr_apply, Sum.map_inr, τ₂, dif_neg hv']
            rfl
        apply InA.couple hfM_inA hfL_inA _ β₁ β₂ hβ₁ hβ₂ hjoint' f_R eV
        refine ⟨?_, ?_⟩
        · intro x y
          rw [← hadj_glued]
          constructor
          · rintro ⟨hne, ⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩⟩
            · exact ⟨fun h => hne (eV.injective h), Or.inl ⟨u, v, huv, (heV_inl u).symm, (heV_inl v).symm⟩⟩
            · exact ⟨fun h => hne (eV.injective h), Or.inr ⟨u, v, huv, (heV_inr u).symm, (heV_inr v).symm⟩⟩
          · rintro ⟨hne, ⟨u, v, huv, hu, hv⟩ | ⟨u, v, huv, hu, hv⟩⟩
            · exact ⟨fun h => hne (congrArg eV h),
                Or.inl ⟨u, v, huv, eV.injective ((heV_inl u).trans hu), eV.injective ((heV_inl v).trans hv)⟩⟩
            · exact ⟨fun h => hne (congrArg eV h),
                Or.inr ⟨u, v, huv, eV.injective ((heV_inr u).trans hu), eV.injective ((heV_inr v).trans hv)⟩⟩
        · intro G
          rw [hfR_dist G]
          apply finProb_ext
          intro ψ
          change (coupleDist (f_M.dist G) (f_L.dist G) φ₁ φ₂ hφ₂ (hjoint G)).p ψ =
            (coupleDist (f_M.dist G) (f_L.dist G) β₁ β₂ hβ₂ (hjoint' G)).p (ψ ∘ eV)
          rw [coupleDist_p_eq, coupleDist_p_eq]
          have hc1 : (ψ ∘ eV) ∘ glueInl β₂ = ψ ∘ glueInl φ₂ := by funext u; rfl
          have hc2 : (ψ ∘ eV) ∘ glueInr β₁ β₂ = ψ ∘ glueInr φ₁ φ₂ := by
            funext v; simp only [Function.comp_apply, heV_inr]; rfl
          have hμ3 : (vertexFactor (f_M.dist G) β₁).p ((ψ ∘ glueInl φ₂) ∘ β₁) =
              (vertexFactor (f_M.dist G) φ₁).p ((ψ ∘ glueInl φ₂) ∘ φ₁) := by
            unfold vertexFactor pushDist
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext χ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h; funext x
              have := congrFun h (eX.symm x)
              simpa [β₁] using this
            · intro h; funext i; exact congrFun h (eX i)
          rw [hc1, hc2, hμ3]
      have hfR_rel : ∀ p ∈ (rOp M₀ L X hXL).rel, p ∈ CI f_R := by
        intro p hp G
        rw [hfR_dist G]
        unfold rOp glueStar at hp
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hp
        rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) |
            (⟨⟨K₁, K₂⟩, ⟨⟨_, hXK₁⟩, ⟨_, hXK₂⟩⟩, rfl⟩ |
             ⟨_, ⟨⟨K₁, K₂⟩, ⟨⟨_, hXK₁⟩, ⟨_, hXK₂⟩⟩, rfl⟩, rfl⟩)
        · exact condIndepPairDist_of_push τ₁ hτ₁ (f_c.dist G) (f_M.dist G)
            (coupleDist_proj1 _ _ _ _ hφ₂ (hjoint G)) (hfM_rel q hq G)
        · simp only [subBHypergraph, Finset.mem_image, Finset.mem_filter] at hq
          rcases hq with ⟨⟨a, b⟩, ⟨hab, haL, hbL⟩, rfl⟩
          have hci_L : CondIndepPairDist (f_L.dist G)
              (Finset.univ.filter (fun v : {v : V₀ // v ∈ L} => v.val ∈ a))
              (Finset.univ.filter (fun v : {v : V₀ // v ∈ L} => v.val ∈ b)) := by
            have hpushL : pushDist (f_M.dist G) (fun ψ => ψ ∘ (fun v : {v : V₀ // v ∈ L} => v.val)) = f_L.dist G := rfl
            have him_a : (Finset.univ.filter (fun v : {v : V₀ // v ∈ L} => v.val ∈ a)).image Subtype.val = a := by
              ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨v, hv, hvx⟩ => hvx ▸ hv, fun hx => ⟨⟨x, haL hx⟩, hx, rfl⟩⟩
            have him_b : (Finset.univ.filter (fun v : {v : V₀ // v ∈ L} => v.val ∈ b)).image Subtype.val = b := by
              ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨v, hv, hvx⟩ => hvx ▸ hv, fun hx => ⟨⟨x, hbL hx⟩, hx, rfl⟩⟩
            have hres_eq : ∀ (T : Finset V₀) (hTL : T ⊆ L)
                (χ : {v : {x : V₀ // x ∈ L} // v ∈ Finset.univ.filter (fun z : {x : V₀ // x ∈ L} => z.val ∈ T)} → Fin G.n),
                (subMarginal (f_L.dist G) (Finset.univ.filter (fun z : {x : V₀ // x ∈ L} => z.val ∈ T))).p χ =
                (subMarginal (f_M.dist G) T).p (fun v => χ ⟨⟨v.val, hTL v.property⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩⟩) := by
              intro T hTL χ
              dsimp only [f_L, restrictScheme, subMarginal]
              rw [pushDist_comp]
              unfold pushDist
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext ψ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
              constructor
              · intro hψ; funext ⟨v, hv⟩
                exact congrFun hψ ⟨⟨v, hTL hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
              · intro hψ; funext ⟨⟨v, hvL⟩, hvT⟩
                exact congrFun hψ ⟨v, (Finset.mem_filter.mp hvT).2⟩
            intro φ
            let aL := Finset.univ.filter (fun v : {v : V₀ // v ∈ L} => v.val ∈ a)
            let bL := Finset.univ.filter (fun v : {v : V₀ // v ∈ L} => v.val ∈ b)
            have hunL : aL ∪ bL = Finset.univ.filter (fun v : {v : V₀ // v ∈ L} => v.val ∈ a ∪ b) := by
              ext ⟨v, hv⟩; simp [aL, bL]
            have hintL : aL ∩ bL = Finset.univ.filter (fun v : {v : V₀ // v ∈ L} => v.val ∈ a ∩ b) := by
              ext ⟨v, hv⟩; simp [aL, bL]
            let φ_un : {v : {x : V₀ // x ∈ L} // v ∈ Finset.univ.filter (fun z : {x : V₀ // x ∈ L} => z.val ∈ a ∪ b)} → Fin G.n :=
              fun v => φ ⟨v.val, by rw [hunL]; exact v.property⟩
            have h1 : (subMarginal (f_L.dist G) (aL ∪ bL)).p φ =
                (subMarginal (f_L.dist G) (Finset.univ.filter (fun z : {x : V₀ // x ∈ L} => z.val ∈ a ∪ b))).p φ_un := by
              unfold subMarginal pushDist
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext ψ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hψ; funext ⟨v, hv⟩; exact congrFun hψ ⟨v, by rw [hunL]; exact hv⟩
              · intro hψ; funext ⟨v, hv⟩; exact congrFun hψ ⟨v, by rw [← hunL]; exact hv⟩
            have h2 : (subMarginal (f_L.dist G) (aL ∩ bL)).p
                (fun v => φ ⟨v.val, Finset.mem_union_left _ (Finset.mem_inter.mp v.property).1⟩) =
                (subMarginal (f_L.dist G) (Finset.univ.filter (fun z : {x : V₀ // x ∈ L} => z.val ∈ a ∩ b))).p
                  (fun v => φ ⟨v.val, Finset.mem_union_left _ (Finset.mem_inter.mp (by rw [hintL]; exact v.property)).1⟩) := by
              unfold subMarginal pushDist
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext ψ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hψ; funext ⟨v, hv⟩; exact congrFun hψ ⟨v, by rw [hintL]; exact hv⟩
              · intro hψ; funext ⟨v, hv⟩; exact congrFun hψ ⟨v, by rw [← hintL]; exact hv⟩
            rw [h1, h2, hres_eq (a ∪ b) (Finset.union_subset haL hbL) φ_un,
              hres_eq (a ∩ b) (Finset.Subset.trans Finset.inter_subset_left haL) _,
              hres_eq a haL _, hres_eq b hbL _]
            exact hfM_rel (a, b) hab G _
          exact condIndepPairDist_of_push τ₂ hτ₂ (f_c.dist G) (f_L.dist G)
            (coupleDist_proj2 _ _ _ _ hφ₂ (hjoint G)) hci_L
        · exact condIndepPairDist_coupleDist_sub (f_M.dist G) (f_L.dist G) φ₁ φ₂ hφ₁ hφ₂ (hjoint G) K₁ K₂ hXK₁ hXK₂
        · exact condIndepPairDist_symm
            (condIndepPairDist_coupleDist_sub (f_M.dist G) (f_L.dist G) φ₁ φ₂ hφ₁ hφ₂ (hjoint G) K₁ K₂ hXK₁ hXK₂)
      have hfR_res : ∀ A ∈ (rOp M₀ L X hXL).edges, InA (restrictScheme f_R A) := by
        intro A hA
        have hA' := hA
        unfold rOp glueStar at hA'
        simp only [subBHypergraph, Finset.mem_union, Finset.mem_image, Finset.mem_product,
          Finset.mem_filter] at hA'
        rcases hA' with (⟨K₁, hK₁, rfl⟩ | ⟨K₂, ⟨K', ⟨hK', hK'L⟩, rfl⟩, rfl⟩) |
            ⟨⟨K₁, K₂⟩, ⟨⟨hK₁, hXK₁⟩, ⟨⟨K', ⟨hK', hK'L⟩, rfl⟩, hXK₂⟩⟩, rfl⟩
        · -- Case 1: A = K₁.image τ₁
          let e₁ : {v : V₀ // v ∈ K₁} ≃ {w // w ∈ K₁.image τ₁} :=
            Equiv.ofBijective (fun v => ⟨τ₁ v.val, Finset.mem_image_of_mem τ₁ v.property⟩)
              ⟨fun a b h => Subtype.ext (hτ₁ (congrArg Subtype.val h)),
               fun ⟨w, hw⟩ => by rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩⟩
          apply inA_of_schemeEquiv e₁ _ (hfM_res K₁ hK₁)
          refine ⟨?_, ?_⟩
          · intro u v
            simp only [SimpleGraph.induce_adj, e₁, Equiv.ofBijective_apply]
            rw [← hadj_glued]
            constructor
            · intro huv
              exact ⟨fun h => (frameGraph M₀).ne_of_adj huv (hτ₁ h), Or.inl ⟨u.val, v.val, huv, rfl, rfl⟩⟩
            · rintro ⟨_, ⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩⟩
              · rw [← hτ₁ ha, ← hτ₁ hb]; exact hab
              · have hcr : ∀ (u0 : V₀) (a0 : {x : V₀ // x ∈ L}), τ₁ u0 = τ₂ a0 → u0 = a0.val := by
                  intro u0 a0 h0
                  by_cases ha0 : a0 ∈ Finset.univ.image φ₂
                  · simp only [τ₁, τ₂, glueInl, glueInr, dif_pos ha0] at h0
                    have hspec := Classical.choose_spec (Finset.mem_image.mp ha0)
                    exact (Sum.inl.inj h0).trans (congrArg Subtype.val hspec.2)
                  · simp only [τ₁, τ₂, glueInl, glueInr, dif_neg ha0] at h0
                    exact absurd h0 Sum.inl_ne_inr
                rw [hcr u.val a ha.symm, hcr v.val b hb.symm]; exact hab
          · intro G
            dsimp only [restrictScheme]
            rw [hfR_dist G, ← pushDist_equiv_eq_transportDist]
            unfold subMarginal; rw [pushDist_comp]
            rw [← coupleDist_proj1 (f_M.dist G) (f_L.dist G) φ₁ φ₂ hφ₂ (hjoint G)]
            rw [pushDist_comp]
            apply finProb_ext
            intro χ
            unfold pushDist
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext ψ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
            constructor
            · intro hψ; funext ⟨w, hw⟩
              rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
              have he1s : e₁.symm ⟨τ₁ v, Finset.mem_image_of_mem τ₁ hv⟩ = ⟨v, hv⟩ :=
                e₁.symm_apply_apply ⟨v, hv⟩
              have h1 := congrFun hψ ⟨τ₁ v, Finset.mem_image_of_mem τ₁ hv⟩
              simpa only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, he1s, resSub] using h1
            · intro hψ; funext ⟨w, hw⟩
              rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
              have he1s : e₁.symm ⟨τ₁ v, Finset.mem_image_of_mem τ₁ hv⟩ = ⟨v, hv⟩ :=
                e₁.symm_apply_apply ⟨v, hv⟩
              have h1 := congrFun hψ ⟨τ₁ v, Finset.mem_image_of_mem τ₁ hv⟩
              simpa only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, he1s, resSub] using h1
        · -- Case 2: A = (filter K').image τ₂
          let S₂ : Finset {v : V₀ // v ∈ L} := Finset.univ.filter (fun v => v.val ∈ K')
          let e₂ : {v : V₀ // v ∈ K'} ≃ {w // w ∈ S₂.image τ₂} :=
            Equiv.ofBijective (fun v => ⟨τ₂ ⟨v.val, hK'L v.property⟩,
                Finset.mem_image_of_mem τ₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩)⟩)
              ⟨fun a b h => Subtype.ext (congrArg (Subtype.val : {v : V₀ // v ∈ L} → V₀) (hτ₂ (congrArg Subtype.val h))),
               fun ⟨w, hw⟩ => by
                 rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
                 exact ⟨⟨u.val, (Finset.mem_filter.mp hu).2⟩, rfl⟩⟩
          apply inA_of_schemeEquiv e₂ _ (hfM_res K' hK')
          refine ⟨?_, ?_⟩
          · intro u v
            simp only [SimpleGraph.induce_adj, e₂, Equiv.ofBijective_apply]
            rw [← hadj_glued]
            constructor
            · intro huv
              exact ⟨fun h => (frameGraph M₀).ne_of_adj huv (congrArg (Subtype.val : {x : V₀ // x ∈ L} → V₀) (hτ₂ h)),
                Or.inr ⟨⟨u.val, hK'L u.property⟩, ⟨v.val, hK'L v.property⟩, huv, rfl, rfl⟩⟩
            · rintro ⟨_, ⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩⟩
              · have hcr : ∀ (a0 : V₀) (u0 : {x : V₀ // x ∈ L}), τ₁ a0 = τ₂ u0 → a0 = u0.val := by
                  intro a0 u0 h0
                  by_cases hu0 : u0 ∈ Finset.univ.image φ₂
                  · simp only [τ₁, τ₂, glueInl, glueInr, dif_pos hu0] at h0
                    have hspec := Classical.choose_spec (Finset.mem_image.mp hu0)
                    exact (Sum.inl.inj h0).trans (congrArg Subtype.val hspec.2)
                  · simp only [τ₁, τ₂, glueInl, glueInr, dif_neg hu0] at h0
                    exact absurd h0 Sum.inl_ne_inr
                rw [← hcr a ⟨u.val, hK'L u.property⟩ ha, ← hcr b ⟨v.val, hK'L v.property⟩ hb]; exact hab
              · have ha' := congrArg (Subtype.val : {x : V₀ // x ∈ L} → V₀) (hτ₂ ha)
                have hb' := congrArg (Subtype.val : {x : V₀ // x ∈ L} → V₀) (hτ₂ hb)
                rw [← ha', ← hb']; exact hab
          · intro G
            dsimp only [restrictScheme]
            rw [hfR_dist G, ← pushDist_equiv_eq_transportDist]
            have hproj2 : f_L.dist G = pushDist (f_c.dist G) (fun ψ => ψ ∘ τ₂) :=
              (coupleDist_proj2 (f_M.dist G) (f_L.dist G) φ₁ φ₂ hφ₂ (hjoint G)).symm
            have hK'L_dist : subMarginal (f_M.dist G) K' =
                pushDist (f_L.dist G) (fun χ v => χ ⟨v.val, hK'L v.property⟩) := by
              dsimp only [f_L, restrictScheme, subMarginal]; rw [pushDist_comp]; rfl
            rw [hK'L_dist, hproj2, pushDist_comp, pushDist_comp]
            unfold subMarginal
            apply finProb_ext
            intro χ
            unfold pushDist
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext ψ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
            constructor
            · intro hψ; funext ⟨w, hw⟩
              rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
              have he2s : e₂.symm ⟨τ₂ u, Finset.mem_image_of_mem τ₂ hu⟩ = ⟨u.val, (Finset.mem_filter.mp hu).2⟩ :=
                e₂.symm_apply_apply ⟨u.val, (Finset.mem_filter.mp hu).2⟩
              have h1 := congrFun hψ ⟨τ₂ u, Finset.mem_image_of_mem τ₂ hu⟩
              simpa only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, he2s, resSub, Subtype.eta] using h1
            · intro hψ; funext ⟨w, hw⟩
              rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
              have he2s : e₂.symm ⟨τ₂ u, Finset.mem_image_of_mem τ₂ hu⟩ = ⟨u.val, (Finset.mem_filter.mp hu).2⟩ :=
                e₂.symm_apply_apply ⟨u.val, (Finset.mem_filter.mp hu).2⟩
              have h1 := congrFun hψ ⟨τ₂ u, Finset.mem_image_of_mem τ₂ hu⟩
              simpa only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, he2s, resSub, Subtype.eta] using h1
        · -- Case 3: A = K₁.image τ₁ ∪ (filter K').image τ₂
          let S₂ : Finset {v : V₀ // v ∈ L} := Finset.univ.filter (fun v => v.val ∈ K')
          have hXK₁' : X ⊆ K₁ := fun x hx =>
            hXK₁ (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
          have hXK' : X ⊆ K' := fun x hx => by
            have hmem : (⟨x, hXL hx⟩ : {v : V₀ // v ∈ L}) ∈ S₂ :=
              hXK₂ (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
            exact (Finset.mem_filter.mp hmem).2
          let eX : Fin (Fintype.card {v : V₀ // v ∈ X}) ≃ {v : V₀ // v ∈ X} := (Fintype.equivFin _).symm
          let β₁ : Fin (Fintype.card {v : V₀ // v ∈ X}) → {v : V₀ // v ∈ K₁} :=
            fun i => ⟨(eX i).val, hXK₁' (eX i).property⟩
          let β₂ : Fin (Fintype.card {v : V₀ // v ∈ X}) → {v : V₀ // v ∈ K'} :=
            fun i => ⟨(eX i).val, hXK' (eX i).property⟩
          have hβ₁ : Function.Injective β₁ := fun a b h =>
            eX.injective (Subtype.ext (congrArg (Subtype.val : {v : V₀ // v ∈ K₁} → V₀) h))
          have hβ₂ : Function.Injective β₂ := fun a b h =>
            eX.injective (Subtype.ext (congrArg (Subtype.val : {v : V₀ // v ∈ K'} → V₀) h))
          have hjoint3 : ∀ G : NonEmptyGraph,
              vertexFactor ((restrictScheme f_M K₁).dist G) β₁ =
              vertexFactor ((restrictScheme f_M K').dist G) β₂ := by
            intro G
            dsimp only [restrictScheme, vertexFactor, subMarginal]
            rw [pushDist_comp, pushDist_comp]; rfl
          let K_un := K₁.image τ₁ ∪ S₂.image τ₂
          let f_fun : GlueVert (V₁ := {v : V₀ // v ∈ K₁}) β₂ → {w // w ∈ K_un} := fun g =>
            match g with
            | Sum.inl u => ⟨τ₁ u.val, Finset.mem_union_left _ (Finset.mem_image_of_mem τ₁ u.property)⟩
            | Sum.inr v => ⟨τ₂ ⟨v.val.val, hK'L v.val.property⟩,
                Finset.mem_union_right _ (Finset.mem_image_of_mem τ₂
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.val.property⟩))⟩
          have hcross : ∀ (u : V₀) (v : {x : V₀ // x ∈ L}), τ₁ u = τ₂ v → u = v.val ∧ u ∈ X := by
            intro u v huv
            by_cases hv : v ∈ Finset.univ.image φ₂
            · simp only [τ₁, τ₂, glueInl, glueInr, dif_pos hv] at huv
              have hspec := Classical.choose_spec (Finset.mem_image.mp hv)
              have hc : (Classical.choose (Finset.mem_image.mp hv)).val = u := (Sum.inl.inj huv).symm
              exact ⟨hc.symm.trans (congrArg Subtype.val hspec.2),
                hc ▸ (Classical.choose (Finset.mem_image.mp hv)).property⟩
            · simp only [τ₁, τ₂, glueInl, glueInr, dif_neg hv] at huv
              exact absurd huv Sum.inl_ne_inr
          have hnotX : ∀ v : {v : {x : V₀ // x ∈ K'} // v ∉ Finset.univ.image β₂}, v.val.val ∉ X := by
            intro v hx; apply v.property
            exact Finset.mem_image.mpr ⟨eX.symm ⟨v.val.val, hx⟩, Finset.mem_univ _, by simp [β₂]⟩
          have hf_bij : Function.Bijective f_fun := by
            constructor
            · intro a b hab
              cases a with
              | inl u₁ =>
                cases b with
                | inl u₂ => exact congrArg Sum.inl (Subtype.ext (hτ₁ (congrArg Subtype.val hab)))
                | inr v₂ =>
                  have hcr := hcross u₁.val ⟨v₂.val.val, hK'L v₂.val.property⟩ (congrArg Subtype.val hab)
                  exact absurd (hcr.1 ▸ hcr.2) (hnotX v₂)
              | inr v₁ =>
                cases b with
                | inl u₂ =>
                  have hcr := hcross u₂.val ⟨v₁.val.val, hK'L v₁.val.property⟩ (congrArg Subtype.val hab).symm
                  exact absurd (hcr.1 ▸ hcr.2) (hnotX v₁)
                | inr v₂ =>
                  have hv := hτ₂ (congrArg Subtype.val hab)
                  exact congrArg Sum.inr (Subtype.ext (Subtype.ext (congrArg (Subtype.val : {x : V₀ // x ∈ L} → V₀) hv)))
            · intro ⟨w, hw⟩
              rcases Finset.mem_union.mp hw with h1 | h2
              · rcases Finset.mem_image.mp h1 with ⟨u, hu, rfl⟩
                exact ⟨Sum.inl ⟨u, hu⟩, rfl⟩
              · rcases Finset.mem_image.mp h2 with ⟨u, hu, rfl⟩
                have huK' : u.val ∈ K' := (Finset.mem_filter.mp hu).2
                by_cases huX : u.val ∈ X
                · refine ⟨Sum.inl ⟨u.val, hXK₁' huX⟩, Subtype.ext ?_⟩
                  exact (glueInr_comp_eq φ₁ φ₂ hφ₂ ⟨u.val, huX⟩).symm
                · have hnotim : (⟨u.val, huK'⟩ : {x : V₀ // x ∈ K'}) ∉ Finset.univ.image β₂ := by
                    intro hmem
                    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
                    exact huX (congrArg Subtype.val hi ▸ (eX i).property)
                  exact ⟨Sum.inr ⟨⟨u.val, huK'⟩, hnotim⟩, rfl⟩
          let e₃ := Equiv.ofBijective f_fun hf_bij
          have he3_inl : ∀ u : {v : V₀ // v ∈ K₁}, (e₃ (glueInl β₂ u)).val = τ₁ u.val := fun _ => rfl
          have he3_inr : ∀ v : {v : V₀ // v ∈ K'},
              (e₃ (glueInr β₁ β₂ v)).val = τ₂ ⟨v.val, hK'L v.property⟩ := by
            intro v
            by_cases hv : v ∈ Finset.univ.image β₂
            · simp only [glueInr, dif_pos hv, e₃, Equiv.ofBijective_apply, f_fun]
              have hspec := Classical.choose_spec (Finset.mem_image.mp hv)
              let i := Classical.choose (Finset.mem_image.mp hv)
              have hxv : (eX i).val = v.val := congrArg Subtype.val hspec.2
              have hcmp := glueInr_comp_eq φ₁ φ₂ hφ₂ (eX i)
              have hφ2x : φ₂ (eX i) = ⟨v.val, hK'L v.property⟩ := Subtype.ext hxv
              dsimp only [τ₁, τ₂, β₁]; rw [← hφ2x, hcmp]
            · simp only [glueInr, dif_neg hv, e₃, Equiv.ofBijective_apply, f_fun]
          apply InA.couple (hfM_res K₁ hK₁) (hfM_res K' hK') _ β₁ β₂ hβ₁ hβ₂ hjoint3 (restrictScheme f_R K_un) e₃
          refine ⟨?_, ?_⟩
          · intro x y
            simp only [SimpleGraph.induce_adj]
            rw [← hadj_glued]
            constructor
            · rintro ⟨hne, ⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩⟩
              · exact ⟨fun h => hne (e₃.injective (Subtype.ext h)),
                  Or.inl ⟨u.val, v.val, huv, (he3_inl u).symm, (he3_inl v).symm⟩⟩
              · exact ⟨fun h => hne (e₃.injective (Subtype.ext h)),
                  Or.inr ⟨⟨u.val, hK'L u.property⟩, ⟨v.val, hK'L v.property⟩, huv,
                    (he3_inr u).symm, (he3_inr v).symm⟩⟩
            · rintro ⟨hne, ⟨u, v, huv, hu, hv⟩ | ⟨u, v, huv, hu, hv⟩⟩
              · have hxu : u ∈ K₁ := by
                  cases x with
                  | inl a => rw [hτ₁ (hu.trans (he3_inl a))]; exact a.property
                  | inr b => exact hXK₁' (hcross u ⟨b.val.val, hK'L b.val.property⟩ hu).2
                have hyv : v ∈ K₁ := by
                  cases y with
                  | inl a => rw [hτ₁ (hv.trans (he3_inl a))]; exact a.property
                  | inr b => exact hXK₁' (hcross v ⟨b.val.val, hK'L b.val.property⟩ hv).2
                exact ⟨fun h => hne (congrArg (fun z => (e₃ z).val) h),
                  Or.inl ⟨⟨u, hxu⟩, ⟨v, hyv⟩, huv,
                    e₃.injective (Subtype.ext ((he3_inl ⟨u, hxu⟩).trans hu)),
                    e₃.injective (Subtype.ext ((he3_inl ⟨v, hyv⟩).trans hv))⟩⟩
              · have hxu : u.val ∈ K' := by
                  cases x with
                  | inl a =>
                    have hcr := hcross a.val u hu.symm
                    rw [← hcr.1]; exact hXK' hcr.2
                  | inr b =>
                    have hb := hτ₂ hu
                    rw [congrArg Subtype.val hb]; exact b.val.property
                have hyv : v.val ∈ K' := by
                  cases y with
                  | inl a =>
                    have hcr := hcross a.val v hv.symm
                    rw [← hcr.1]; exact hXK' hcr.2
                  | inr b =>
                    have hb := hτ₂ hv
                    rw [congrArg Subtype.val hb]; exact b.val.property
                exact ⟨fun h => hne (congrArg (fun z => (e₃ z).val) h),
                  Or.inr ⟨⟨u.val, hxu⟩, ⟨v.val, hyv⟩, huv,
                    e₃.injective (Subtype.ext ((he3_inr ⟨u.val, hxu⟩).trans hu)),
                    e₃.injective (Subtype.ext ((he3_inr ⟨v.val, hyv⟩).trans hv))⟩⟩
          · intro G
            apply finProb_ext
            intro φ
            dsimp only [restrictScheme]
            rw [hfR_dist G]
            have hLhs := subMarginal_coupleDist_union_eval (f_M.dist G) (f_L.dist G) φ₁ φ₂ hφ₁ hφ₂
              (hjoint G) K₁ S₂ hXK₁ hXK₂ φ
            dsimp only [f_c, coupleScheme, K_un, τ₁, τ₂]
            rw [hLhs]
            change _ = (coupleDist (subMarginal (f_M.dist G) K₁) (subMarginal (f_M.dist G) K') β₁ β₂ hβ₂ (hjoint3 G)).p (φ ∘ e₃)
            rw [coupleDist_p_eq (subMarginal (f_M.dist G) K₁) (subMarginal (f_M.dist G) K') β₁ β₂ hβ₂ (hjoint3 G) (φ ∘ e₃)]
            have h1 : (φ ∘ e₃) ∘ glueInl β₂ =
                (fun v : {v : V₀ // v ∈ K₁} => φ ⟨glueInl φ₂ v.val, Finset.mem_union_left _ (Finset.mem_image_of_mem (glueInl φ₂) v.property)⟩) := by
              funext u; rfl
            have h2 : (subMarginal (f_M.dist G) K').p ((φ ∘ e₃) ∘ glueInr β₁ β₂) =
                (subMarginal (f_L.dist G) S₂).p
                  (fun v : {v : {x : V₀ // x ∈ L} // v ∈ S₂} =>
                    φ ⟨glueInr φ₁ φ₂ v.val, Finset.mem_union_right _ (Finset.mem_image_of_mem (glueInr φ₁ φ₂) v.property)⟩) := by
              dsimp only [f_L, restrictScheme, subMarginal]
              rw [pushDist_comp]; unfold pushDist
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext ψ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
              constructor
              · intro hψ; funext ⟨u, hu⟩
                have h := congrFun hψ ⟨u.val, (Finset.mem_filter.mp hu).2⟩
                have he : e₃ (glueInr β₁ β₂ ⟨u.val, (Finset.mem_filter.mp hu).2⟩) =
                    ⟨glueInr φ₁ φ₂ u, Finset.mem_union_right _ (Finset.mem_image_of_mem (glueInr φ₁ φ₂) hu)⟩ :=
                  Subtype.ext (he3_inr ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
                dsimp only [Function.comp_apply, resSub] at h ⊢
                rwa [he] at h
              · intro hψ; funext ⟨v, hv⟩
                have hu : (⟨v, hK'L hv⟩ : {x : V₀ // x ∈ L}) ∈ S₂ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
                have h := congrFun hψ ⟨⟨v, hK'L hv⟩, hu⟩
                have he : e₃ (glueInr β₁ β₂ ⟨v, hv⟩) =
                    ⟨glueInr φ₁ φ₂ ⟨v, hK'L hv⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem (glueInr φ₁ φ₂) hu)⟩ :=
                  Subtype.ext (he3_inr ⟨v, hv⟩)
                dsimp only [Function.comp_apply, resSub] at h ⊢
                rwa [← he] at h
            have h3 : (vertexFactor (subMarginal (f_M.dist G) K₁) β₁).p (((φ ∘ e₃) ∘ glueInl β₂) ∘ β₁) =
                (vertexFactor (f_M.dist G) φ₁).p
                  (fun x => φ ⟨glueInl φ₂ (φ₁ x), Finset.mem_union_left _ (Finset.mem_image_of_mem (glueInl φ₂) (hXK₁ (Finset.mem_image_of_mem φ₁ (Finset.mem_univ x))))⟩) := by
              unfold vertexFactor subMarginal
              rw [pushDist_comp]; unfold pushDist
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext ψ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
              constructor
              · intro hψ; funext x
                have hx := congrFun hψ (eX.symm x)
                dsimp only [Function.comp_apply, resSub, β₁, φ₁, e₃, Equiv.ofBijective_apply,
                  f_fun] at hx ⊢
                dsimp only [τ₁, glueInl] at hx ⊢
                simpa only [Equiv.apply_symm_apply] using hx
              · intro hψ; funext i
                exact congrFun hψ (eX i)
            rw [h3, h1, h2]
            rfl
      -- Transport f_R along hiso : BHypergraphIso (rOp M₀ L X hXL) N₀
      rcases hiso with ⟨e, hE, hB⟩
      have hadj_e : ∀ u v, (frameGraph (rOp M₀ L X hXL)).Adj u v ↔ (frameGraph N₀).Adj (e u) (e v) := by
        intro u v
        simp only [frameGraph, ← hE, Finset.mem_image]
        constructor
        · rintro ⟨hne, hmem⟩
          exact ⟨fun h => hne (e.injective h), {u, v}, hmem, by ext x; simp⟩
        · rintro ⟨hne, K, hK, hKeq⟩
          refine ⟨fun h => hne (congrArg e h), ?_⟩
          have hK_eq : K = {u, v} := by
            apply Finset.image_injective e.injective; rw [hKeq]; ext x; simp
          rwa [← hK_eq]
      let f_N := transportScheme e hadj_e f_R
      refine ⟨f_N, inA_of_schemeEquiv e (transportScheme_equiv e hadj_e f_R) hfR_inA, ?_, ?_⟩
      · intro p hp G
        rw [← hB] at hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        have hpush : pushDist (f_N.dist G) (fun ψ => ψ ∘ e) = f_R.dist G := by
          dsimp only [f_N, transportScheme]
          rw [pushDist_transportDist]
          have hfn : ((fun ψ : W₀ → Fin G.n => ψ ∘ e) ∘ Equiv.arrowCongr e (Equiv.refl (Fin G.n))) =
              Equiv.refl _ := by
            funext ψ v; simp
          rw [hfn, pushDist_equiv_eq_transportDist]
          apply finProb_ext; intro ψ; rfl
        exact condIndepPairDist_of_push e e.injective (f_N.dist G) (f_R.dist G) hpush (hfR_rel q hq G)
      · intro A hA
        rw [← hE] at hA
        rcases Finset.mem_image.mp hA with ⟨A₀, hA₀, rfl⟩
        let eA : {v // v ∈ A₀} ≃ {w // w ∈ A₀.image e} :=
          { toFun := fun v => ⟨e v.val, Finset.mem_image_of_mem e v.property⟩
            invFun := fun w => ⟨e.symm w.val, by
              rcases Finset.mem_image.mp w.property with ⟨v, hv, hvw⟩
              simpa [← hvw] using hv⟩
            left_inv := fun v => Subtype.ext (e.symm_apply_apply v.val)
            right_inv := fun w => Subtype.ext (e.apply_symm_apply w.val) }
        apply inA_of_schemeEquiv eA _ (hfR_res A₀ hA₀)
        refine ⟨fun u v => hadj_e u.val v.val, fun G => ?_⟩
        dsimp only [restrictScheme, f_N, transportScheme, subMarginal]
        rw [pushDist_transportDist, ← pushDist_equiv_eq_transportDist, pushDist_comp]
        apply finProb_ext
        intro χ
        unfold pushDist
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ψ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
        constructor
        · intro hψ; funext ⟨w, hw⟩
          rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
          have h1 := congrFun hψ ⟨e v, Finset.mem_image_of_mem e hv⟩
          simpa [eA, resSub] using h1
        · intro hψ; funext ⟨w, hw⟩
          rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
          have h1 := congrFun hψ ⟨e v, Finset.mem_image_of_mem e hv⟩
          simpa [eA, resSub] using h1
  intro V _ _ N hN
  rcases hexist hN with ⟨f₀, hf₀_inA, hf₀_rel, hf₀_res⟩
  have hf₀_edge := (inA_properties hf₀_inA).1
  have hred : IsKReducible 2 N := isKReducible_isKReflComplex hN
  have hge2 : ∀ K ∈ N.edges, 2 ≤ K.card := (isKReflComplex_basic hN).2
  have huniq : ∀ f : ProbScheme (frameGraph N),
      (∀ (G : NonEmptyGraph) (u v : V), (frameGraph N).Adj u v →
        pushDist (f.dist G) (fun φ (i : Fin 2) => if i = 0 then φ u else φ v) = unifEdge G) →
      (∀ p ∈ N.rel, p ∈ CI f) → f = f₀ := by
    intro f hf_edge hf_rel
    apply probScheme_ext
    intro G
    exact unique_dist_of_2reducible_ge2 N hred hge2 G (f.dist G) (f₀.dist G)
      (fun A₁ _ A₂ _ hr => hf_rel (A₁, A₂) hr G) (hf_edge G)
      (fun A₁ _ A₂ _ hr => hf₀_rel (A₁, A₂) hr G) (hf₀_edge G)
  refine ⟨⟨f₀, ⟨hf₀_inA, hf₀_edge, hf₀_rel⟩, fun f ⟨_, hfe, hfr⟩ => huniq f hfe hfr⟩, ?_⟩
  intro f _ hfe hfr A hA
  rw [huniq f hfe hfr]
  exact hf₀_res A hA

-- Corollary 8.1 (claim_18)
theorem prove_claim_18 : claim_18 := by
  intro V _ _ N hN
  rcases (prove_claim_17 V N hN).1 with ⟨f, ⟨hfA, _, _⟩, _⟩
  exact ⟨f, hfA⟩

-- Theorem 3 (claim_8)
theorem prove_claim_8 : claim_8 := by
  intro V _ _ H decH ⟨M, hM, ⟨w, hw, q, hq, heq⟩, hEqH⟩
  rcases (prove_claim_17 V M hM).1 with ⟨f, ⟨hfA, _, hf_rel⟩, _⟩
  have hnoiso := (inA_properties hfA).2.2
  have hq_deg : inQV (∑ v : V, ((inducedDeg (frameGraph M) Finset.univ v : ℝ) - 1) • ind {v}) := by
    have hsum : ∀ s : Finset V,
        inQV (∑ v ∈ s, ((inducedDeg (frameGraph M) Finset.univ v : ℝ) - 1) • ind {v}) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [inQV_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        apply inQV_add _ ih
        have hpos : 1 ≤ inducedDeg (frameGraph M) Finset.univ a := by
          rcases hnoiso a with ⟨b, hab⟩
          exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
        have hnn : (0 : ℝ) ≤ (inducedDeg (frameGraph M) Finset.univ a : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (inducedDeg (frameGraph M) Finset.univ a : ℝ) := by exact_mod_cast hpos
          linarith
        exact inQV_smul_nonneg hnn (inQV_ind {a})
    exact hsum Finset.univ
  have hw_Cf : w ∈ Cf f := Submodule.span_mono (fun v hv => by
    rcases hv with ⟨p, hp, rfl⟩
    exact ⟨p, hf_rel p hp, rfl⟩) hw
  have hsH_eq : sH (frameGraph M) Finset.univ =
      w + 0 + (q + ∑ v : V, ((inducedDeg (frameGraph M) Finset.univ v : ℝ) - 1) • ind {v}) := by
    have hdiff : sH (frameGraph M) Finset.univ =
        hH (frameGraph M) Finset.univ +
          ∑ v : V, ((inducedDeg (frameGraph M) Finset.univ v : ℝ) - 1) • ind {v} := by
      unfold sH hH; abel
    rw [hdiff, heq, add_zero, add_assoc]
  have hsid_ind : SatisfiesSidorenko ((frameGraph M).induce ((Finset.univ : Finset V) : Set V)) :=
    prove_claim_5 V (frameGraph M) f hfA Finset.univ ⟨w, hw_Cf, 0, Submodule.zero_mem _,
      q + ∑ v : V, ((inducedDeg (frameGraph M) Finset.univ v : ℝ) - 1) • ind {v},
      inQV_add hq hq_deg, hsH_eq⟩
  intro W _ _ G _ hGedge
  have hspec := hsid_ind W G hGedge
  let e : {v : V // v ∈ ((Finset.univ : Finset V) : Set V)} ≃ V :=
    Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
  have hE : edgeCard ((frameGraph M).induce ((Finset.univ : Finset V) : Set V)) =
      edgeCard H := edgeCard_of_iso e (fun u v => by rw [← hEqH]; rfl)
  have hhom : homDensity ((frameGraph M).induce ((Finset.univ : Finset V) : Set V)) G =
      homDensity H G := by
    classical
    unfold homDensity homCount
    rw [Fintype.card_congr e]
    congr 1
    exact congrArg Nat.cast (Finset.card_bij (fun φ _ => φ ∘ e.symm)
      (fun φ hφ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
        intro u v huv; rw [← hEqH] at huv; exact hφ (e.symm u) (e.symm v) huv)
      (fun a _ b _ h => by funext x; have := congrFun h (e x); simpa using this)
      (fun ψ hψ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ
        exact ⟨ψ ∘ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => hψ u.val v.val (hEqH ▸ huv)⟩,
          by funext v; rfl⟩))
  rw [hE, hhom] at hspec
  exact hspec

end Audit.A3076
