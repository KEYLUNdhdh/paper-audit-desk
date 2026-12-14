import Mathlib

set_option autoImplicit false

namespace Audit.A3422

open scoped FirstOrder

/-! Helpers for Topological Dynamics (Lemma 13). -/

/-- A topological group is extremely amenable iff every continuous action on a
    nonempty compact Hausdorff space has a fixed point (Definition 11). -/
def ExtremelyAmenable (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MulAction G X] [ContinuousSMul G X],
    ∃ x : X, ∀ g : G, g • x = x

/-- Right-coset equivalence relation on G modulo subgroup H: g1 ~ g2 iff g1 * g2⁻¹ ∈ H. -/
def rightCosetSetoid {G : Type} [Group G] (H : Subgroup G) : Setoid G where
  r a b := a * b⁻¹ ∈ H
  iseqv :=
    { refl := fun a => by simp
      symm := fun {a b} hab => by
        have h := H.inv_mem hab
        simpa [mul_inv_rev] using h
      trans := fun {a b c} hab hbc => by
        have h := H.mul_mem hab hbc
        simpa [mul_assoc] using h }

/-- Right coset space H \ G. -/
abbrev RightCosets {G : Type} [Group G] (H : Subgroup G) : Type :=
  Quotient (rightCosetSetoid H)

/-- Right action of G on H \ G by (Hk) * g = H(kg). -/
def actRightCoset {G : Type} [Group G] (H : Subgroup G) (w : RightCosets H) (g : G) :
    RightCosets H :=
  Quotient.liftOn w (fun k => (⟦k * g⟧ : RightCosets H)) (fun k₁ k₂ h => by
    apply Quotient.sound
    change (k₁ * g) * (k₂ * g)⁻¹ ∈ H
    have heq : (k₁ * g) * (k₂ * g)⁻¹ = k₁ * k₂⁻¹ := by group
    rwa [heq])

theorem actRightCoset_one {G : Type} [Group G] (H : Subgroup G) (w : RightCosets H) :
    actRightCoset H w 1 = w := by
  refine Quotient.inductionOn w fun k => ?_
  change (⟦k * 1⟧ : RightCosets H) = ⟦k⟧
  simp

theorem actRightCoset_mul {G : Type} [Group G] (H : Subgroup G)
    (w : RightCosets H) (g₁ g₂ : G) :
    actRightCoset H w (g₁ * g₂) = actRightCoset H (actRightCoset H w g₁) g₂ := by
  refine Quotient.inductionOn w fun k => ?_
  change (⟦k * (g₁ * g₂)⟧ : RightCosets H) = ⟦(k * g₁) * g₂⟧
  rw [mul_assoc]

/-! Helpers for Ordered Ramsey Structures (Lemma 19). -/

/-- A binary relation is a total order (either strict or reflexive total order). -/
def IsTotalOrderRel {α : Type} (R : α → α → Prop) : Prop :=
  IsStrictTotalOrder α R ∨ IsLinearOrder α R

/-- A structure is ordered iff its signature contains a binary relation denoting a total order. -/
def IsOrdered (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] : Prop :=
  ∃ ord : L.Relations 2,
    IsTotalOrderRel (fun x y : M => FirstOrder.Language.Structure.RelMap ord ![x, y])

/-- Induced substructure on any Finset in a relational language. -/
def relSubstructure {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]
    (hrel : ∀ r, IsEmpty (L.Functions r)) (A : Finset M) : L.Substructure M where
  carrier := (A : Set M)
  fun_mem := fun {n} f => (hrel n).elim f

/-- A' is a copy of A inside B (induced substructure of B isomorphic to A). -/
def IsCopyIn {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]
    (hrel : ∀ r, IsEmpty (L.Functions r)) (A A' B : Finset M) : Prop :=
  A' ⊆ B ∧ Nonempty (relSubstructure hrel A ≃[L] relSubstructure hrel A')

/-- A relational structure is Ramsey iff its age satisfies S -> (H)^P_k for all k >= 1 and H, P. -/
def IsRamsey (L : FirstOrder.Language.{0, 0}) (hrel : ∀ r, IsEmpty (L.Functions r))
    (M : Type) [L.Structure M] : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (H P : Finset M),
    ∃ S : Finset M,
      ∀ χ : {P' : Finset M // IsCopyIn hrel P P' S} → Fin k,
        ∃ H' : Finset M, IsCopyIn hrel H H' S ∧
          ∃ c : Fin k, ∀ P' : {P' : Finset M // IsCopyIn hrel P P' S},
            P'.val ⊆ H' → χ P' = c

/-- The first-order n-type of an n-tuple in a structure M (set of satisfied formulas). -/
def tupleType (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] {n : ℕ} (t : Fin n → M) :
    Set (L.Formula (Fin n)) :=
  {φ | φ.Realize t}

/-! Helpers for Clones, Orbits, and Endomorphisms (Lemma 23 and Proposition 26). -/

/-- A finitary operation f : D^p -> D preserves an n-ary relation R on D. -/
def Preserves {D : Type} {p n : ℕ} (f : (Fin p → D) → D) (R : Set (Fin n → D)) : Prop :=
  ∀ r : Fin p → Fin n → D, (∀ i, r i ∈ R) → (fun j => f (fun i => r i j)) ∈ R

/-- A family of finitary operations of positive arity on D. -/
abbrev OpSet (D : Type) := ∀ k : ℕ, 1 ≤ k → Set ((Fin k → D) → D)

/-- Pointwise inclusion of families of finitary operations. -/
def OpSubset {D : Type} (C₁ C₂ : OpSet D) : Prop :=
  ∀ (k : ℕ) (hk : 1 ≤ k), C₁ k hk ⊆ C₂ k hk

/-- Strict inclusion of families of finitary operations. -/
def OpSSubset {D : Type} (C₁ C₂ : OpSet D) : Prop :=
  OpSubset C₁ C₂ ∧ ¬ OpSubset C₂ C₁

/-- A clone contains all projections and is closed under composition. -/
def IsClone {D : Type} (C : OpSet D) : Prop :=
  (∀ (k : ℕ) (hk : 1 ≤ k) (i : Fin k), (fun x : Fin k → D => x i) ∈ C k hk) ∧
  (∀ (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hm : 1 ≤ m)
    (f : (Fin k → D) → D) (gs : Fin k → (Fin m → D) → D),
    f ∈ C k hk → (∀ i, gs i ∈ C m hm) → (fun x => f (fun i => gs i x)) ∈ C m hm)

/-- A family of finitary operations is locally closed (closed in the product of discrete topologies). -/
def IsLocallyClosed {D : Type} (C : OpSet D) : Prop :=
  ∀ (k : ℕ) (hk : 1 ≤ k) (g : (Fin k → D) → D),
    (∀ F : Finset (Fin k → D), ∃ h ∈ C k hk, ∀ x ∈ F, h x = g x) → g ∈ C k hk

/-- A closed (locally closed) clone on D. -/
def IsClosedClone {D : Type} (C : OpSet D) : Prop :=
  IsClone C ∧ IsLocallyClosed C

/-- The smallest closed clone containing F. -/
def closedCloneGen {D : Type} (F : OpSet D) : OpSet D :=
  fun k hk => {g | ∀ C : OpSet D, IsClosedClone C → OpSubset F C → g ∈ C k hk}

/-- The family consisting of a single operation f and all automorphisms of Θ. -/
def withAut (L : FirstOrder.Language.{0, 0}) {Θ : Type} [L.Structure Θ]
    {p : ℕ} (_hp : 1 ≤ p) (f : (Fin p → Θ) → Θ) : OpSet Θ :=
  fun k hk => {g |
    (∃ h : p = k, (fun x => f (x ∘ Fin.cast h)) = g) ∨
    (∃ (_ : k = 1) (α : Θ ≃[L] Θ), (fun x => α (x ⟨0, hk⟩)) = g)}

/-- The n-orbit of a tuple a in Θ under Aut(Θ). -/
def nOrbit (L : FirstOrder.Language.{0, 0}) (Θ : Type) [L.Structure Θ] {n : ℕ} (a : Fin n → Θ) :
    Set (Fin n → Θ) :=
  {b | ∃ α : Θ ≃[L] Θ, (fun j => α (a j)) = b}

/-- The set of all n-orbits of Θ. -/
def allOrbits (L : FirstOrder.Language.{0, 0}) (Θ : Type) [L.Structure Θ] (n : ℕ) :
    Set (Set (Fin n → Θ)) :=
  Set.range (nOrbit L Θ (n := n))

/-- The endomorphism monoid End(Θ) of a relational structure Θ. -/
def EndSet (L : FirstOrder.Language.{0, 0}) (Θ : Type) [L.Structure Θ] : Set (Θ → Θ) :=
  {h | ∀ {r : ℕ} (R : L.Relations r) (t : Fin r → Θ),
    FirstOrder.Language.Structure.RelMap R t →
    FirstOrder.Language.Structure.RelMap R (fun i => h (t i))}

/-- The closed clone generated by End(Θ). -/
def EndClone (L : FirstOrder.Language.{0, 0}) (Θ : Type) [L.Structure Θ] : OpSet Θ :=
  closedCloneGen (fun k hk => {g | ∃ (_ : k = 1) (h : Θ → Θ),
    h ∈ EndSet L Θ ∧ (fun x => h (x ⟨0, hk⟩)) = g})

/-- Adjoin a single operation f of arity m >= 1 to an OpSet C. -/
def adjoinOp {D : Type} (C : OpSet D) {m : ℕ} (_hm : 1 ≤ m) (f : (Fin m → D) → D) : OpSet D :=
  fun k hk => {g | g ∈ C k hk ∨ (∃ h : m = k, (fun x => f (x ∘ Fin.cast h)) = g)}

/-- Dclone is a minimal closed clone above C (Definition 22). -/
def IsMinimalClosedCloneAbove {D : Type} (C Dclone : OpSet D) : Prop :=
  IsClosedClone C ∧ IsClosedClone Dclone ∧ OpSSubset C Dclone ∧
  ∀ E : OpSet D, IsClosedClone E → OpSSubset C E → OpSubset E Dclone → E = Dclone

/-! Formalized Claims -/

/-- Lemma 13: Every open subgroup of an extremely amenable topological group is extremely amenable. -/
def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G), IsOpen (H : Set G) →
    ExtremelyAmenable G → ExtremelyAmenable H

/-- Lemma 19 (The ordered Ramsey product lemma). -/
def claim_2 : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
    ∀ (L : Fin m → FirstOrder.Language.{0, 0})
      (hrel : ∀ i r, IsEmpty ((L i).Functions r))
      (Ξ : Fin m → Type)
      [∀ i, (L i).Structure (Ξ i)],
      (∀ i, IsOrdered (L i) (Ξ i)) →
      (∀ i, IsRamsey (L i) (hrel i) (Ξ i)) →
      ∀ (k : ℕ), 1 ≤ k →
      ∀ (n : ℕ)
        (a : Fin n → ∀ i : Fin m, Ξ i)
        (F : ∀ i : Fin m, Finset (Ξ i)),
        ∃ S : ∀ i : Fin m, Finset (Ξ i),
          ∀ χ : {d : Fin n → ∀ i : Fin m, Ξ i //
              (∀ j i, d j i ∈ S i) ∧
              (∀ i, tupleType (L i) (Ξ i) (fun j => d j i) =
                    tupleType (L i) (Ξ i) (fun j => a j i))} → Fin k,
            ∃ F' : ∀ i : Fin m, Finset (Ξ i),
              (∀ i, IsCopyIn (hrel i) (F i) (F' i) (S i)) ∧
              ∃ c : Fin k,
                ∀ d : {d : Fin n → ∀ i : Fin m, Ξ i //
                    (∀ j i, d j i ∈ S i) ∧
                    (∀ i, tupleType (L i) (Ξ i) (fun j => d j i) =
                          tupleType (L i) (Ξ i) (fun j => a j i))},
                  (∀ j i, d.val j i ∈ F' i) → χ d = c

/-- Lemma 23: Arity reduction for relations intersecting m n-orbits. -/
def claim_3 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) (Θ : Type) [L.Structure Θ]
    (m n p : ℕ) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (R : Set (Fin n → Θ)),
    let interOrbits := {O ∈ allOrbits L Θ n | (O ∩ R).Nonempty}
    interOrbits.Finite → interOrbits.ncard = m →
    ∀ f : (Fin p → Θ) → Θ,
      ¬ Preserves f R →
      ∃ g : (Fin m → Θ) → Θ,
        g ∈ closedCloneGen (withAut L hp f) m hm ∧ ¬ Preserves g R

/-- Proposition 26: Minimal closed clones above End(Θ) have a generator of arity <= 2 * o^Θ(2) - 1. -/
def claim_4 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) (_hrel : ∀ r, IsEmpty (L.Functions r))
    (Θ : Type) [L.Structure Θ],
    (allOrbits L Θ 2).Finite →
    ∀ Dclone : OpSet Θ,
      IsMinimalClosedCloneAbove (EndClone L Θ) Dclone →
      ∃ (m : ℕ) (hm : 1 ≤ m), m ≤ 2 * (allOrbits L Θ 2).ncard - 1 ∧
        ∃ g : (Fin m → Θ) → Θ,
          Dclone = closedCloneGen (adjoinOp (EndClone L Θ) hm g)

/-! Proof of Lemma 13 (claim_1). -/

theorem prove_claim_1 : claim_1 := by
  classical
  intro G _ _ _ H hHopen hG X _ _ _ _ _ _
  let Q := RightCosets H
  -- Section s : H \ G -> G with s(H) = 1
  let s : Q → G := fun w => if w = ⟦1⟧ then 1 else Quotient.out w
  have hs_one : s ⟦1⟧ = 1 := if_pos rfl
  have hs_sec : ∀ w : Q, (⟦s w⟧ : Q) = w := by
    intro w
    dsimp [s]
    split_ifs with hw
    · exact hw.symm
    · exact Quotient.out_eq w
  -- Cocycle alpha(w, g) = s(w) * g * s(w * g)⁻¹ ∈ H
  have hα_mem : ∀ (w : Q) (g : G), s w * g * (s (actRightCoset H w g))⁻¹ ∈ H := by
    intro w g
    have h1 : (⟦s w * g⟧ : Q) = actRightCoset H w g := by
      have := hs_sec w
      conv_rhs => rw [← this]
      rfl
    have h2 : (⟦s w * g⟧ : Q) = ⟦s (actRightCoset H w g)⟧ := by
      rw [h1, hs_sec]
    exact Quotient.exact h2
  let α : Q → G → H := fun w g => ⟨s w * g * (s (actRightCoset H w g))⁻¹, hα_mem w g⟩
  have hα_one : ∀ w : Q, α w 1 = 1 := by
    intro w
    apply Subtype.ext
    dsimp [α]
    rw [actRightCoset_one, mul_one, mul_inv_cancel]
  have hα_cocycle : ∀ (w : Q) (g₁ g₂ : G),
      α w (g₁ * g₂) = α w g₁ * α (actRightCoset H w g₁) g₂ := by
    intro w g₁ g₂
    apply Subtype.ext
    change s w * (g₁ * g₂) * (s (actRightCoset H w (g₁ * g₂)))⁻¹ =
      (s w * g₁ * (s (actRightCoset H w g₁))⁻¹) *
        (s (actRightCoset H w g₁) * g₂ * (s (actRightCoset H (actRightCoset H w g₁) g₂))⁻¹)
    rw [actRightCoset_mul]
    group
  -- Co-induced action of G on Q -> X
  letI : MulAction G (Q → X) :=
    { smul := fun g ξ w => α w g • ξ (actRightCoset H w g)
      one_smul := fun ξ => by
        funext w
        change α w 1 • ξ (actRightCoset H w 1) = ξ w
        rw [hα_one, actRightCoset_one, one_smul]
      mul_smul := fun g₁ g₂ ξ => by
        funext w
        change α w (g₁ * g₂) • ξ (actRightCoset H w (g₁ * g₂)) =
          α w g₁ • (α (actRightCoset H w g₁) g₂ • ξ (actRightCoset H (actRightCoset H w g₁) g₂))
        rw [hα_cocycle, actRightCoset_mul, mul_smul] }
  -- Prove continuity of the co-induced action
  haveI : ContinuousSMul G (Q → X) := by
    refine ⟨continuous_pi fun w => ?_⟩
    rw [continuous_iff_continuousAt]
    rintro ⟨g₀, ξ₀⟩
    obtain ⟨k, rfl⟩ := Quotient.exists_rep w
    let U : Set G := (fun g : G => k * g * (k * g₀)⁻¹) ⁻¹' (H : Set G)
    have hU_open : IsOpen U :=
      hHopen.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    have hg₀U : g₀ ∈ U := by
      show k * g₀ * (k * g₀)⁻¹ ∈ H
      rw [mul_inv_cancel]
      exact H.one_mem
    have hact_const : ∀ g ∈ U, actRightCoset H ⟦k⟧ g = actRightCoset H ⟦k⟧ g₀ := by
      intro g hg
      exact Quotient.sound hg
    have hV_nhds : U ×ˢ (Set.univ : Set (Q → X)) ∈ nhds (g₀, ξ₀) :=
      (hU_open.prod isOpen_univ).mem_nhds ⟨hg₀U, trivial⟩
    have hcont_on : ContinuousOn
        (fun p : G × (Q → X) => α ⟦k⟧ p.1 • p.2 (actRightCoset H ⟦k⟧ p.1))
        (U ×ˢ Set.univ) := by
      have hα_cont : ContinuousOn (fun p : G × (Q → X) => α ⟦k⟧ p.1) (U ×ˢ Set.univ) := by
        rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
        have hEq : Set.EqOn (fun p : G × (Q → X) => (α ⟦k⟧ p.1).val)
            (fun p : G × (Q → X) => s ⟦k⟧ * p.1 * (s (actRightCoset H ⟦k⟧ g₀))⁻¹)
            (U ×ˢ Set.univ) := by
          intro p hp
          dsimp [α]
          rw [hact_const p.1 hp.1]
        exact (((continuous_const.mul continuous_fst).mul continuous_const).continuousOn).congr hEq
      have hξ_cont : ContinuousOn
          (fun p : G × (Q → X) => p.2 (actRightCoset H ⟦k⟧ p.1)) (U ×ˢ Set.univ) := by
        have hEq : Set.EqOn (fun p : G × (Q → X) => p.2 (actRightCoset H ⟦k⟧ p.1))
            (fun p : G × (Q → X) => p.2 (actRightCoset H ⟦k⟧ g₀)) (U ×ˢ Set.univ) := by
          intro p hp
          dsimp
          rw [hact_const p.1 hp.1]
        exact (((continuous_apply (actRightCoset H ⟦k⟧ g₀)).comp continuous_snd).continuousOn).congr hEq
      exact continuous_smul.comp_continuousOn (hα_cont.prodMk hξ_cont)
    exact hcont_on.continuousAt hV_nhds
  -- Apply extreme amenability of G to Q -> X (compact Hausdorff by Tychonoff)
  obtain ⟨ξ₀, hξ₀⟩ := hG (Q → X)
  refine ⟨ξ₀ ⟦1⟧, fun h => ?_⟩
  have hact_h : actRightCoset H ⟦1⟧ h.val = ⟦1⟧ := by
    apply Quotient.sound
    change (1 * h.val) * 1⁻¹ ∈ H
    simpa using h.prop
  have hα_h : α ⟦1⟧ h.val = h := by
    apply Subtype.ext
    dsimp [α]
    rw [hact_h, hs_one]
    simp
  have hfix := congrFun (hξ₀ h.val) ⟦1⟧
  change α ⟦1⟧ h.val • ξ₀ (actRightCoset H ⟦1⟧ h.val) = ξ₀ ⟦1⟧ at hfix
  rwa [hα_h, hact_h] at hfix

/-! Proof of Lemma 19 (claim_2). -/

/-- Helper: Any strict-order-preserving bijection of a finite type is the identity. -/
theorem finite_strictMono_equiv_eq_id {α : Type} [Finite α] (lt : α → α → Prop)
    [IsStrictTotalOrder α lt] (e : α ≃ α)
    (he : ∀ x y, lt x y ↔ lt (e x) (e y)) : ∀ x, e x = x := by
  classical
  haveI : Fintype α := Fintype.ofFinite α
  by_contra hne
  push_neg at hne
  let bad : Finset α := Finset.univ.filter (fun x => e x ≠ x)
  have hbad_ne : bad.Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  -- Pick a lt-minimal element in bad
  have hmin : ∃ x ∈ bad, ∀ y ∈ bad, ¬ lt y x := by
    have hwf : WellFounded lt := Finite.wellFounded_of_trans_of_irrefl lt
    obtain ⟨x, hx, hxmin⟩ := hwf.has_min (bad : Set α) hbad_ne
    exact ⟨x, hx, fun y hy => hxmin y hy⟩
  rcases hmin with ⟨x, hx, hxmin⟩
  have hne_x : e x ≠ x := (Finset.mem_filter.mp hx).2
  rcases trichotomous (r := lt) (e x) x with hlt | heq | hgt
  · have hex_not_bad : e x ∉ bad := fun hmem => hxmin (e x) hmem hlt
    have heex : e (e x) = e x := by
      by_contra h
      exact hex_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact hne_x (e.injective heex)
  · exact hne_x heq
  · have hlt_inv : lt (e.symm x) x := by
      rw [he (e.symm x) x, e.apply_symm_apply]
      exact hgt
    have hinv_not_bad : e.symm x ∉ bad := fun hmem => hxmin (e.symm x) hmem hlt_inv
    have hfix : e (e.symm x) = e.symm x := by
      by_contra h
      exact hinv_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [e.apply_symm_apply] at hfix
    have : e x = x := by
      calc e x = e (e.symm x) := congrArg e hfix
        _ = x := e.apply_symm_apply x
    exact hne_x this

/-- Helper: Isomorphisms between finite substructures of an ordered structure are unique. -/
theorem ordered_iso_unique {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]
    (hrel : ∀ r, IsEmpty (L.Functions r)) (hord : IsOrdered L M)
    (A B : Finset M) (e₁ e₂ : relSubstructure hrel A ≃[L] relSubstructure hrel B) :
    e₁ = e₂ := by
  haveI : Finite (relSubstructure hrel A) := A.finite_toSet.to_subtype
  rcases hord with ⟨ord, hR | hR⟩
  · let lt : relSubstructure hrel A → relSubstructure hrel A → Prop :=
      fun x y => FirstOrder.Language.Structure.RelMap ord ![x.val, y.val]
    haveI : IsStrictTotalOrder (relSubstructure hrel A) lt :=
      { irrefl := fun x => hR.irrefl x.val
        trans := fun x y z h1 h2 => hR.trans x.val y.val z.val h1 h2
        trichotomous := fun x y h1 h2 => Subtype.ext (hR.trichotomous x.val y.val h1 h2) }
    let e := e₂.symm.comp e₁
    have he_lt : ∀ x y : relSubstructure hrel A, lt x y ↔ lt (e x) (e y) := by
      intro x y
      have hmap : FirstOrder.Language.Structure.RelMap ord (fun i : Fin 2 => (e (![x, y] i)).val) ↔
          FirstOrder.Language.Structure.RelMap ord (fun i : Fin 2 => (![x, y] i).val) :=
        e.map_rel ord ![x, y]
      have h1 : (fun i : Fin 2 => (![x, y] i).val) = ![x.val, y.val] := by
        ext i; fin_cases i <;> rfl
      have h2 : (fun i : Fin 2 => (e (![x, y] i)).val) = ![(e x).val, (e y).val] := by
        ext i; fin_cases i <;> rfl
      rw [h1, h2] at hmap
      exact hmap.symm
    have hid := finite_strictMono_equiv_eq_id lt e.toEquiv he_lt
    ext x
    have hx : e₂.symm (e₁ x) = x := hid x
    have h_rs : ∀ z, e₂ (e₂.symm z) = z := e₂.toEquiv.apply_symm_apply
    have := congrArg (fun z => (e₂ z).val) hx
    simpa [h_rs] using this
  · let lt : relSubstructure hrel A → relSubstructure hrel A → Prop :=
      fun x y => FirstOrder.Language.Structure.RelMap ord ![x.val, y.val] ∧ x ≠ y
    haveI : IsStrictTotalOrder (relSubstructure hrel A) lt :=
      { irrefl := fun x h => h.2 rfl
        trans := fun x y z h1 h2 =>
          ⟨hR.trans x.val y.val z.val h1.1 h2.1, fun hxz => by
            subst hxz
            exact h1.2 (Subtype.ext (hR.antisymm x.val y.val h1.1 h2.1))⟩
        trichotomous := fun x y h1 h2 => by
          by_contra hxy
          rcases hR.total x.val y.val with h | h
          · exact h1 ⟨h, hxy⟩
          · exact h2 ⟨h, Ne.symm hxy⟩ }
    let e := e₂.symm.comp e₁
    have he_lt : ∀ x y : relSubstructure hrel A, lt x y ↔ lt (e x) (e y) := by
      intro x y
      have hmap : FirstOrder.Language.Structure.RelMap ord (fun i : Fin 2 => (e (![x, y] i)).val) ↔
          FirstOrder.Language.Structure.RelMap ord (fun i : Fin 2 => (![x, y] i).val) :=
        e.map_rel ord ![x, y]
      have h1 : (fun i : Fin 2 => (![x, y] i).val) = ![x.val, y.val] := by
        ext i; fin_cases i <;> rfl
      have h2 : (fun i : Fin 2 => (e (![x, y] i)).val) = ![(e x).val, (e y).val] := by
        ext i; fin_cases i <;> rfl
      rw [h1, h2] at hmap
      have hrel_iff : FirstOrder.Language.Structure.RelMap ord ![x.val, y.val] ↔
          FirstOrder.Language.Structure.RelMap ord ![(e x).val, (e y).val] := hmap.symm
      constructor
      · rintro ⟨h1', h2'⟩
        exact ⟨hrel_iff.mp h1', fun heq => h2' (e.toEquiv.injective heq)⟩
      · rintro ⟨h1', h2'⟩
        exact ⟨hrel_iff.mpr h1', fun heq => h2' (congrArg e heq)⟩
    have hid := finite_strictMono_equiv_eq_id lt e.toEquiv he_lt
    ext x
    have hx : e₂.symm (e₁ x) = x := hid x
    have h_rs : ∀ z, e₂ (e₂.symm z) = z := e₂.toEquiv.apply_symm_apply
    have := congrArg (fun z => (e₂ z).val) hx
    simpa [h_rs] using this

/-- Helper: Tuples of the same first-order type induce an L-isomorphism of their image substructures. -/
theorem relSubstructure_iso_of_tupleType_eq {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]
    [DecidableEq M]
    (hrel : ∀ r, IsEmpty (L.Functions r)) {n : ℕ} (a b : Fin n → M)
    (htp : tupleType L M a = tupleType L M b) :
    ∃ e : relSubstructure hrel (Finset.univ.image a) ≃[L]
          relSubstructure hrel (Finset.univ.image b),
      ∀ j : Fin n,
        (e ⟨a j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩).val = b j := by
  classical
  have heq_iff : ∀ i j : Fin n, a i = a j ↔ b i = b j := by
    intro i j
    let φ : L.Formula (Fin n) :=
      FirstOrder.Language.Term.equal (FirstOrder.Language.Term.var i) (FirstOrder.Language.Term.var j)
    have hmem : φ ∈ tupleType L M a ↔ φ ∈ tupleType L M b := by rw [htp]
    simpa [tupleType, φ, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.Term.equal] using hmem
  have hrel_iff : ∀ {r : ℕ} (R : L.Relations r) (idx : Fin r → Fin n),
      FirstOrder.Language.Structure.RelMap R (fun u => a (idx u)) ↔
      FirstOrder.Language.Structure.RelMap R (fun u => b (idx u)) := by
    intro r R idx
    let φ : L.Formula (Fin n) := R.formula (fun u => FirstOrder.Language.Term.var (idx u))
    have hmem : φ ∈ tupleType L M a ↔ φ ∈ tupleType L M b := by rw [htp]
    simpa [tupleType, φ, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.Relations.formula] using hmem
  let toFun : relSubstructure hrel (Finset.univ.image a) →
      relSubstructure hrel (Finset.univ.image b) := fun x =>
    let j := Classical.choose (Finset.mem_image.mp x.prop)
    ⟨b j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  let invFun : relSubstructure hrel (Finset.univ.image b) →
      relSubstructure hrel (Finset.univ.image a) := fun y =>
    let j := Classical.choose (Finset.mem_image.mp y.prop)
    ⟨a j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  have hto_spec : ∀ j : Fin n,
      (toFun ⟨a j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩).val = b j := by
    intro j
    dsimp [toFun]
    have hmem : a j ∈ Finset.univ.image a := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hj := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
    exact (heq_iff _ j).mp hj
  have hinv_spec : ∀ j : Fin n,
      (invFun ⟨b j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩).val = a j := by
    intro j
    dsimp [invFun]
    have hmem : b j ∈ Finset.univ.image b := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hj := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
    exact (heq_iff _ j).mpr hj
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun x => by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp x.prop
      apply Subtype.ext
      have hx : x = ⟨a j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩ := Subtype.ext hj.symm
      rw [hx]
      have h1 : toFun ⟨a j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩ =
          ⟨b j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩ := Subtype.ext (hto_spec j)
      rw [h1, hinv_spec j]
    right_inv := fun y => by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp y.prop
      apply Subtype.ext
      have hy : y = ⟨b j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩ := Subtype.ext hj.symm
      rw [hy]
      have h1 : invFun ⟨b j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩ =
          ⟨a j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩ := Subtype.ext (hinv_spec j)
      rw [h1, hto_spec j]
    map_fun' := fun {r} f => (hrel r).elim f
    map_rel' := fun {r} R x => by
      let idx : Fin r → Fin n := fun u => Classical.choose (Finset.mem_image.mp (x u).prop)
      have hxa : ∀ u, (x u).val = a (idx u) := fun u =>
        (Classical.choose_spec (Finset.mem_image.mp (x u).prop)).2.symm
      have htx : ∀ u, (toFun (x u)).val = b (idx u) := fun u => by
        have hx : x u = ⟨a (idx u), Finset.mem_image.mpr ⟨idx u, Finset.mem_univ _, rfl⟩⟩ :=
          Subtype.ext (hxa u)
        rw [hx, hto_spec]
      change FirstOrder.Language.Structure.RelMap R (fun u => (toFun (x u)).val) ↔
        FirstOrder.Language.Structure.RelMap R (fun u => (x u).val)
      have hfun1 : (fun u => (toFun (x u)).val) = (fun u => b (idx u)) := funext htx
      have hfun2 : (fun u => (x u).val) = (fun u => a (idx u)) := funext hxa
      rw [hfun1, hfun2]
      exact (hrel_iff R idx).symm
  }, hto_spec⟩

/-- Helper: Composing IsCopyIn across an ambient L-isomorphism. -/
theorem copy_image_of_iso {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]
    [DecidableEq M]
    (hrel : ∀ r, IsEmpty (L.Functions r)) {A B B' : Finset M}
    (e : relSubstructure hrel B ≃[L] relSubstructure hrel B') (hAB : A ⊆ B) :
    let A' : Finset M := A.attach.image (fun x => (e ⟨x.val, hAB x.prop⟩).val)
    A' ⊆ B' ∧ Nonempty (relSubstructure hrel A ≃[L] relSubstructure hrel A') := by
  let A' : Finset M := A.attach.image (fun x => (e ⟨x.val, hAB x.prop⟩).val)
  have hsub : A' ⊆ B' := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact (e ⟨x.val, hAB x.prop⟩).prop
  refine ⟨hsub, ⟨?_⟩⟩
  let toFun : relSubstructure hrel A → relSubstructure hrel A' := fun x =>
    ⟨(e ⟨x.val, hAB x.prop⟩).val,
      Finset.mem_image.mpr ⟨⟨x.val, x.prop⟩, Finset.mem_attach A ⟨x.val, x.prop⟩, rfl⟩⟩
  have hto_inj : Function.Injective toFun := by
    intro x₁ x₂ h
    have hval : (e ⟨x₁.val, hAB x₁.prop⟩).val = (e ⟨x₂.val, hAB x₂.prop⟩).val :=
      congrArg (fun z : relSubstructure hrel A' => z.val) h
    have heq := e.toEquiv.injective (Subtype.ext hval)
    exact Subtype.ext (congrArg (fun z : relSubstructure hrel B => z.val) heq)
  have hto_surj : Function.Surjective toFun := by
    intro y
    rcases Finset.mem_image.mp y.prop with ⟨x, _, hx⟩
    exact ⟨⟨x.val, Finset.mem_coe.mpr x.prop⟩, Subtype.ext hx⟩
  let eqv := Equiv.ofBijective toFun ⟨hto_inj, hto_surj⟩
  exact
    { toEquiv := eqv
      map_fun' := fun {r} f => (hrel r).elim f
      map_rel' := fun {r} R x => by
        change FirstOrder.Language.Structure.RelMap R (fun u => (e ⟨(x u).val, hAB (x u).prop⟩).val) ↔
          FirstOrder.Language.Structure.RelMap R (fun u => (x u).val)
        exact e.map_rel R (fun u => ⟨(x u).val, hAB (x u).prop⟩) }

/-- Helper: Simultaneous Ramsey thinning for p colorings of copies of P in a single structure. -/
theorem ramsey_single_copies_iter {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]
    (hrel : ∀ r, IsEmpty (L.Functions r)) (hRam : IsRamsey L hrel M)
    (k : ℕ) (hk : 1 ≤ k) (H P : Finset M) (p : ℕ) :
    ∃ S : Finset M,
      ∀ χ : Fin p → {P' : Finset M // IsCopyIn hrel P P' S} → Fin k,
        ∃ H' : Finset M, IsCopyIn hrel H H' S ∧
          ∀ u : Fin p, ∃ c : Fin k,
            ∀ P' : {P' : Finset M // IsCopyIn hrel P P' S}, P'.val ⊆ H' → χ u P' = c := by
  classical
  induction p with
  | zero =>
    refine ⟨H, fun _ => ⟨H, ⟨Finset.Subset.refl H, ⟨FirstOrder.Language.Equiv.refl L _⟩⟩,
      fun u => Fin.elim0 u⟩⟩
  | succ p ih =>
    rcases ih with ⟨S₁, hS₁⟩
    rcases hRam k hk S₁ P with ⟨S₂, hS₂⟩
    refine ⟨S₂, fun χ => ?_⟩
    rcases hS₂ (χ (Fin.last p)) with ⟨S₁', ⟨hS₁'_sub, ⟨e⟩⟩, c_last, hc_last⟩
    -- Pull back the first p colorings along e : S₁ ≃[L] S₁'
    let χ_pull : Fin p → {P' : Finset M // IsCopyIn hrel P P' S₁} → Fin k := fun u P' =>
      let img := copy_image_of_iso hrel e P'.prop.1
      let P'' : Finset M := P'.val.attach.image (fun x =>
        (e ⟨x.val, P'.prop.1 x.prop⟩).val)
      have hcopy : IsCopyIn hrel P P'' S₂ :=
        ⟨img.1.trans hS₁'_sub, ⟨img.2.some.comp P'.prop.2.some⟩⟩
      χ u.castSucc ⟨P'', hcopy⟩
    rcases hS₁ χ_pull with ⟨H_in, ⟨hH_in_sub, ⟨eH⟩⟩, hc_init⟩
    let imgH := copy_image_of_iso hrel e hH_in_sub
    let H' : Finset M := H_in.attach.image (fun x =>
      (e ⟨x.val, hH_in_sub x.prop⟩).val)
    have hH'_copy : IsCopyIn hrel H H' S₂ :=
      ⟨imgH.1.trans hS₁'_sub, ⟨imgH.2.some.comp eH⟩⟩
    refine ⟨H', hH'_copy, fun u => ?_⟩
    by_cases hlast : u = Fin.last p
    · subst hlast
      refine ⟨c_last, fun P' hP'H' => hc_last P' (hP'H'.trans imgH.1)⟩
    · let u' : Fin p := ⟨u.val, by have := u.isLt; have : u.val ≠ p := fun h => hlast (Fin.ext h); omega⟩
      have hu_eq : u = u'.castSucc := Fin.ext rfl
      rw [hu_eq]
      rcases hc_init u' with ⟨c, hc⟩
      refine ⟨c, fun P' hP'H' => ?_⟩
      -- Preimage of P' under e inside H_in ⊆ S₁
      have hP'S₁' : P'.val ⊆ S₁' := hP'H'.trans imgH.1
      let img_inv := copy_image_of_iso hrel e.symm hP'S₁'
      let P_pre : Finset M := P'.val.attach.image (fun x =>
        (e.symm ⟨x.val, hP'S₁' x.prop⟩).val)
      have h_ls : ∀ z, e.symm (e z) = z := e.toEquiv.symm_apply_apply
      have h_rs : ∀ z, e (e.symm z) = z := e.toEquiv.apply_symm_apply
      have hP_pre_H : P_pre ⊆ H_in := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
        have hxH' : x.val ∈ H' := hP'H' x.prop
        rcases Finset.mem_image.mp hxH' with ⟨y, _, hy⟩
        have heq : (e ⟨y.val, hH_in_sub y.prop⟩) = ⟨x.val, hP'S₁' x.prop⟩ := Subtype.ext hy
        have : (e.symm ⟨x.val, hP'S₁' x.prop⟩).val = y.val := by
          rw [← heq, h_ls]
        rw [this]
        exact y.prop
      have hP_pre_copy : IsCopyIn hrel P P_pre S₁ :=
        ⟨img_inv.1, ⟨img_inv.2.some.comp P'.prop.2.some⟩⟩
      have himg_back : P_pre.attach.image (fun x =>
          (e ⟨x.val, img_inv.1 x.prop⟩).val) = P'.val := by
        ext z
        simp only [Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨w, rfl⟩
          rcases Finset.mem_image.mp w.prop with ⟨x, _, hxw⟩
          have hw : (⟨w.val, img_inv.1 w.prop⟩ : relSubstructure hrel S₁) =
              e.symm ⟨x.val, hP'S₁' x.prop⟩ := Subtype.ext hxw.symm
          rw [hw, h_rs]
          exact x.prop
        · intro hz
          let x : {v // v ∈ P'.val} := ⟨z, hz⟩
          let wval := (e.symm ⟨z, hP'S₁' hz⟩).val
          have hw_mem : wval ∈ P_pre := Finset.mem_image.mpr ⟨x, Finset.mem_attach _ x, rfl⟩
          refine ⟨⟨wval, hw_mem⟩, ?_⟩
          have hw : (⟨wval, img_inv.1 hw_mem⟩ : relSubstructure hrel S₁) =
              e.symm ⟨z, hP'S₁' hz⟩ := Subtype.ext rfl
          rw [hw, h_rs]
      have hc_eq := hc ⟨P_pre, hP_pre_copy⟩ hP_pre_H
      have hEq : χ_pull u' ⟨P_pre, hP_pre_copy⟩ = χ u'.castSucc P' := by
        dsimp only [χ_pull]
        exact congrArg (χ u'.castSucc) (Subtype.ext himg_back)
      rw [← hEq]
      exact hc_eq

/-- Helper: Product Ramsey theorem for copies in a product of m relational Ramsey structures. -/
theorem ramsey_product_copies (m : ℕ)
    (L : Fin m → FirstOrder.Language.{0, 0})
    (hrel : ∀ i r, IsEmpty ((L i).Functions r))
    (Ξ : Fin m → Type)
    [∀ i, (L i).Structure (Ξ i)]
    (hRam : ∀ i, IsRamsey (L i) (hrel i) (Ξ i))
    (k : ℕ) (hk : 1 ≤ k)
    (H P : ∀ i : Fin m, Finset (Ξ i)) :
    ∃ S : ∀ i : Fin m, Finset (Ξ i),
      ∀ χ : (∀ i : Fin m, {P' : Finset (Ξ i) // IsCopyIn (hrel i) (P i) P' (S i)}) → Fin k,
        ∃ H' : ∀ i : Fin m, Finset (Ξ i),
          (∀ i, IsCopyIn (hrel i) (H i) (H' i) (S i)) ∧
          ∃ c : Fin k,
            ∀ Q : (∀ i : Fin m, {P' : Finset (Ξ i) // IsCopyIn (hrel i) (P i) P' (S i)}),
              (∀ i, (Q i).val ⊆ H' i) → χ Q = c := by
  classical
  induction m with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, fun χ => ?_⟩
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, χ (fun i => Fin.elim0 i), fun Q _ => ?_⟩
    congr 1
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    let L_init : Fin m → FirstOrder.Language.{0, 0} := fun i => L i.castSucc
    let hrel_init : ∀ i r, IsEmpty ((L_init i).Functions r) := fun i r => hrel i.castSucc r
    let Ξ_init : Fin m → Type := fun i => Ξ i.castSucc
    let H_init : ∀ i : Fin m, Finset (Ξ_init i) := fun i => H i.castSucc
    let P_init : ∀ i : Fin m, Finset (Ξ_init i) := fun i => P i.castSucc
    rcases ih L_init hrel_init Ξ_init (fun i => hRam i.castSucc) H_init P_init with ⟨S_init, hS_init⟩
    -- The set of product copies of P_init in S_init is finite
    let CopyInit := ∀ i : Fin m, {P' : Finset (Ξ_init i) // IsCopyIn (hrel_init i) (P_init i) P' (S_init i)}
    have hfin_i : ∀ i : Fin m,
        Finite {P' : Finset (Ξ_init i) // IsCopyIn (hrel_init i) (P_init i) P' (S_init i)} := by
      intro i
      refine Finite.of_injective (f := fun x => (⟨x.val, Finset.mem_powerset.mpr x.prop.1⟩ :
        {t : Finset (Ξ_init i) // t ∈ (S_init i).powerset})) ?_
      intro a b h
      exact Subtype.ext (Subtype.mk.inj h)
    haveI : ∀ i : Fin m,
        Fintype {P' : Finset (Ξ_init i) // IsCopyIn (hrel_init i) (P_init i) P' (S_init i)} :=
      fun i => Fintype.ofFinite _
    letI : Fintype CopyInit := Pi.instFintype
    let eqvInit : Fin (Fintype.card CopyInit) ≃ CopyInit := (Fintype.equivFin CopyInit).symm
    rcases ramsey_single_copies_iter (hrel (Fin.last m)) (hRam (Fin.last m)) k hk
        (H (Fin.last m)) (P (Fin.last m)) (Fintype.card CopyInit) with ⟨S_last, hS_last⟩
    let S : ∀ i : Fin (m + 1), Finset (Ξ i) :=
      Fin.lastCases (motive := fun i => Finset (Ξ i)) S_last S_init
    have hS_init_eq : ∀ i : Fin m, S i.castSucc = S_init i := fun i => by simp [S]
    have hS_last_eq : S (Fin.last m) = S_last := by simp [S]
    refine ⟨S, fun χ => ?_⟩
    -- Build coloring of copies of P_last indexed by CopyInit
    let mkQ : CopyInit →
        {P' : Finset (Ξ (Fin.last m)) // IsCopyIn (hrel (Fin.last m)) (P (Fin.last m)) P' S_last} →
        (∀ i : Fin (m + 1), {P' : Finset (Ξ i) // IsCopyIn (hrel i) (P i) P' (S i)}) :=
      fun q_init q_last =>
        Fin.lastCases
          (motive := fun i => {P' : Finset (Ξ i) // IsCopyIn (hrel i) (P i) P' (S i)})
          ⟨q_last.val, hS_last_eq.symm ▸ q_last.prop⟩
          (fun i => ⟨(q_init i).val, (hS_init_eq i).symm ▸ (q_init i).prop⟩)
    let χ_last : Fin (Fintype.card CopyInit) →
        {P' : Finset (Ξ (Fin.last m)) // IsCopyIn (hrel (Fin.last m)) (P (Fin.last m)) P' S_last} →
        Fin k :=
      fun u q_last => χ (mkQ (eqvInit u) q_last)
    rcases hS_last χ_last with ⟨H'_last, hH'_last_copy, hc_last⟩
    choose c_of hc_of using hc_last
    let χ_init : CopyInit → Fin k := fun q_init => c_of (eqvInit.symm q_init)
    rcases hS_init χ_init with ⟨H'_init, hH'_init_copy, c_final, hc_final⟩
    let H' : ∀ i : Fin (m + 1), Finset (Ξ i) :=
      Fin.lastCases (motive := fun i => Finset (Ξ i)) H'_last H'_init
    have hH'_init_eq : ∀ i : Fin m, H' i.castSucc = H'_init i := fun i => by simp [H']
    have hH'_last_eq : H' (Fin.last m) = H'_last := by simp [H']
    refine ⟨H', fun i => ?_, c_final, fun Q hQH' => ?_⟩
    · refine Fin.lastCases ?_ ?_ i
      · rw [hH'_last_eq, hS_last_eq]; exact hH'_last_copy
      · intro j; rw [hH'_init_eq j, hS_init_eq j]; exact hH'_init_copy j
    · let q_init : CopyInit := fun j => ⟨(Q j.castSucc).val, (hS_init_eq j) ▸ (Q j.castSucc).prop⟩
      let q_last : {P' : Finset (Ξ (Fin.last m)) //
          IsCopyIn (hrel (Fin.last m)) (P (Fin.last m)) P' S_last} :=
        ⟨(Q (Fin.last m)).val, hS_last_eq ▸ (Q (Fin.last m)).prop⟩
      have hQ_eq : Q = mkQ q_init q_last := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · apply Subtype.ext
          change (Q (Fin.last m)).val = (mkQ q_init q_last (Fin.last m)).val
          dsimp [mkQ]
          rw [Fin.lastCases_last]
        · intro j
          apply Subtype.ext
          change (Q j.castSucc).val = (mkQ q_init q_last j.castSucc).val
          dsimp [mkQ]
          rw [Fin.lastCases_castSucc]
      rw [hQ_eq]
      have h1 : χ (mkQ q_init q_last) = χ_init q_init := by
        have h2 := hc_of (eqvInit.symm q_init) q_last (by
          simpa [q_last, hH'_last_eq] using hQH' (Fin.last m))
        simpa [χ_last, χ_init] using h2
      rw [h1]
      exact hc_final q_init (fun j => by simpa [q_init, hH'_init_eq j] using hQH' j.castSucc)

theorem prove_claim_2 : claim_2 := by
  classical
  intro m _ L hrel Ξ _ hord hRam k hk n a F
  let P : ∀ i : Fin m, Finset (Ξ i) := fun i => Finset.univ.image (fun j : Fin n => a j i)
  rcases ramsey_product_copies m L hrel Ξ hRam k hk F P with ⟨S, hS⟩
  refine ⟨S, fun χ => ?_⟩
  let GoodTuple := {d : Fin n → ∀ i : Fin m, Ξ i //
    (∀ j i, d j i ∈ S i) ∧
    (∀ i, tupleType (L i) (Ξ i) (fun j => d j i) = tupleType (L i) (Ξ i) (fun j => a j i))}
  let CopyProd := ∀ i : Fin m, {P' : Finset (Ξ i) // IsCopyIn (hrel i) (P i) P' (S i)}
  let χ_copy : CopyProd → Fin k := fun Q =>
    if h : ∃ d : GoodTuple, ∀ i : Fin m, Finset.univ.image (fun j => d.val j i) = (Q i).val
    then χ (Classical.choose h)
    else ⟨0, by omega⟩
  rcases hS χ_copy with ⟨F', hF'_copy, c, hc⟩
  refine ⟨F', hF'_copy, c, fun d hdF' => ?_⟩
  -- Build the product copy Q induced by d
  have hd_copy : ∀ i : Fin m, IsCopyIn (hrel i) (P i) (Finset.univ.image (fun j => d.val j i)) (S i) := by
    intro i
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact d.prop.1 j i
    · rcases relSubstructure_iso_of_tupleType_eq (hrel i) (fun j => a j i) (fun j => d.val j i)
        (d.prop.2 i).symm with ⟨e, _⟩
      exact ⟨e⟩
  let Q : CopyProd := fun i => ⟨Finset.univ.image (fun j => d.val j i), hd_copy i⟩
  have hQF' : ∀ i : Fin m, (Q i).val ⊆ F' i := by
    intro i x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact hdF' j i
  have hQ_ex : ∃ d' : GoodTuple, ∀ i : Fin m, Finset.univ.image (fun j => d'.val j i) = (Q i).val :=
    ⟨d, fun _ => rfl⟩
  have huniq : Classical.choose hQ_ex = d := by
    let d' := Classical.choose hQ_ex
    have hd'_img : ∀ i : Fin m, Finset.univ.image (fun j => d'.val j i) = (Q i).val :=
      Classical.choose_spec hQ_ex
    apply Subtype.ext
    funext j i
    obtain ⟨e₁, he₁⟩ := relSubstructure_iso_of_tupleType_eq (hrel i)
      (fun u => a u i) (fun u => d'.val u i) (d'.prop.2 i).symm
    obtain ⟨e₂, he₂⟩ := relSubstructure_iso_of_tupleType_eq (hrel i)
      (fun u => a u i) (fun u => d.val u i) (d.prop.2 i).symm
    have hEqImg : Finset.univ.image (fun u => d'.val u i) = Finset.univ.image (fun u => d.val u i) :=
      hd'_img i
    let eqIso : relSubstructure (hrel i) (Finset.univ.image (fun u => d'.val u i)) ≃[L i]
        relSubstructure (hrel i) (Finset.univ.image (fun u => d.val u i)) :=
      { toFun := fun x => ⟨x.val, hEqImg ▸ x.prop⟩
        invFun := fun y => ⟨y.val, hEqImg.symm ▸ y.prop⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_fun' := fun {r} f => (hrel i r).elim f
        map_rel' := fun {_} _ _ => Iff.rfl }
    let he₁' : relSubstructure (hrel i) (P i) ≃[L i]
        relSubstructure (hrel i) (Finset.univ.image (fun u => d.val u i)) :=
      eqIso.comp e₁
    have hiso_eq : he₁' = e₂ := ordered_iso_unique (hrel i) (hord i) _ _ he₁' e₂
    have hval_eq : (he₁' ⟨a j i, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩).val =
        (e₂ ⟨a j i, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩).val := by
      rw [hiso_eq]
    have hcast : (he₁' ⟨a j i, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩).val =
        (e₁ ⟨a j i, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩).val := rfl
    rw [hcast, he₁ j, he₂ j] at hval_eq
    exact hval_eq
  have hval := hc Q hQF'
  dsimp [χ_copy] at hval
  rw [dif_pos hQ_ex, huniq] at hval
  exact hval

/-! Proof of Lemma 23 (claim_3). -/

theorem prove_claim_3 : claim_3 := by
  classical
  intro L Θ _ m n p hm hp R interOrbits hfin hcard f hviol
  haveI : Finite interOrbits := hfin.to_subtype
  have hcard_eq : Nat.card interOrbits = m := (Set.ncard_def interOrbits).symm.trans hcard
  let eqv : Fin m ≃ interOrbits := (Finite.equivFinOfCardEq hcard_eq).symm
  -- Pick a representative tuple s u ∈ (eqv u).val ∩ R for each u : Fin m
  let s : Fin m → Fin n → Θ := fun u => Classical.choose (eqv u).prop.2
  have hs_mem_orbit : ∀ u : Fin m, s u ∈ (eqv u).val := fun u =>
    (Classical.choose_spec (eqv u).prop.2).1
  have hs_mem_R : ∀ u : Fin m, s u ∈ R := fun u =>
    (Classical.choose_spec (eqv u).prop.2).2
  -- Extract witness r_1, ..., r_p ∈ R with f(r_1, ..., r_p) ∉ R
  unfold Preserves at hviol
  push_neg at hviol
  rcases hviol with ⟨r, hrR, hfr_notR⟩
  -- Map each r i to its orbit index jIdx i : Fin m
  have hr_orbit_mem : ∀ i : Fin p, nOrbit L Θ (r i) ∈ interOrbits := fun i =>
    ⟨⟨r i, rfl⟩, ⟨r i, ⟨FirstOrder.Language.Equiv.refl L Θ, rfl⟩, hrR i⟩⟩
  let jIdx : Fin p → Fin m := fun i => eqv.symm ⟨nOrbit L Θ (r i), hr_orbit_mem i⟩
  have hsame : ∀ i : Fin p, ∃ α : Θ ≃[L] Θ, (fun t => α (s (jIdx i) t)) = r i := by
    intro i
    have hmem : s (jIdx i) ∈ (eqv (jIdx i)).val := hs_mem_orbit (jIdx i)
    have heq : (eqv (jIdx i)).val = nOrbit L Θ (r i) := by
      simp [jIdx]
    rw [heq] at hmem
    rcases hmem with ⟨β, hβ⟩
    have h_ls : ∀ z, β.symm (β z) = z := β.toEquiv.symm_apply_apply
    refine ⟨β.symm, funext fun t => ?_⟩
    have := congrFun hβ t
    rw [← this, h_ls]
  let α : Fin p → (Θ ≃[L] Θ) := fun i => Classical.choose (hsame i)
  have hα_spec : ∀ i : Fin p, (fun t => α i (s (jIdx i) t)) = r i :=
    fun i => Classical.choose_spec (hsame i)
  let g : (Fin m → Θ) → Θ := fun x => f (fun i => α i (x (jIdx i)))
  refine ⟨g, ?_, ?_⟩
  · -- Show g ∈ closedCloneGen (withAut hp f) m hm
    intro C hC hsub
    have hfC : f ∈ C p hp := hsub p hp (Or.inl ⟨rfl, rfl⟩)
    have hcomp_i : ∀ i : Fin p, (fun x : Fin m → Θ => α i (x (jIdx i))) ∈ C m hm := by
      intro i
      have hαC : (fun y : Fin 1 → Θ => α i (y ⟨0, by omega⟩)) ∈ C 1 le_rfl :=
        hsub 1 le_rfl (Or.inr ⟨rfl, α i, rfl⟩)
      have hproj : (fun x : Fin m → Θ => x (jIdx i)) ∈ C m hm := hC.1.1 m hm (jIdx i)
      exact hC.1.2 1 le_rfl m hm (fun y => α i (y ⟨0, by omega⟩))
        (fun _ => fun x => x (jIdx i)) hαC (fun _ => hproj)
    exact hC.1.2 p hp m hm f (fun i x => α i (x (jIdx i))) hfC hcomp_i
  · -- Show g violates R on (s 0, ..., s (m-1))
    intro hpres
    have hmem := hpres s hs_mem_R
    have hEq : (fun t => g (fun u => s u t)) = (fun t => f (fun i => r i t)) := by
      funext t
      dsimp [g]
      congr 1
      funext i
      exact congrFun (hα_spec i) t
    rw [hEq] at hmem
    exact hfr_notR hmem

/-! Proof of Proposition 26 (claim_4). -/

/-- Helper: The 3-ary relation P3 = {(x, y, z) | x = y ∨ y = z}. -/
def relP3 (D : Type) : Set (Fin 3 → D) :=
  {t | t 0 = t 1 ∨ t 1 = t 2}

/-- Helper: A finitary operation preserves P3 iff it is essentially unary. -/
theorem preserves_P3_iff_essentiallyUnary {D : Type} [Nonempty D] {k : ℕ} (hk : 1 ≤ k)
    (f : (Fin k → D) → D) :
    Preserves f (relP3 D) ↔ ∃ (i : Fin k) (F : D → D), ∀ x : Fin k → D, f x = F (x i) := by
  constructor
  · intro hpres
    by_cases hconst : ∀ x y : Fin k → D, f x = f y
    · obtain ⟨d₀⟩ := ‹Nonempty D›
      exact ⟨⟨0, hk⟩, fun _ => f (fun _ => d₀), fun x => hconst x (fun _ => d₀)⟩
    · push_neg at hconst
      rcases hconst with ⟨x₀, y₀, hxy₀⟩
      -- Walk coordinate-by-coordinate from x₀ to y₀ to find adjacent u, v differing only at i
      let step : ℕ → Fin k → D := fun t j => if j.val < t then y₀ j else x₀ j
      have hstep0 : step 0 = x₀ := funext fun j => by simp [step]
      have hstepk : step k = y₀ := funext fun j => by simp [step, j.isLt]
      have hex_adj : ∃ t : ℕ, ∃ ht : t < k, f (step t) ≠ f (step (t + 1)) := by
        by_contra hall
        push_neg at hall
        have hsame : ∀ t ≤ k, f (step t) = f (step 0) := by
          intro t ht
          induction t with
          | zero => rfl
          | succ t ih =>
            have ht' : t < k := by omega
            rw [← hall t ht', ih (by omega)]
        have := hsame k le_rfl
        rw [hstep0, hstepk] at this
        exact hxy₀ this.symm
      rcases hex_adj with ⟨t, ht, hne_uv⟩
      let i : Fin k := ⟨t, ht⟩
      let u := step t
      let v := step (t + 1)
      have huv_other : ∀ j : Fin k, j ≠ i → u j = v j := by
        intro j hji
        have hne_val : j.val ≠ t := fun h => hji (Fin.ext h)
        dsimp [u, v, step]
        split_ifs with h1 h2 <;> first | rfl | omega
      -- Key step: if a and b differ only at i with f a ≠ f b, then any w with w i = b i has f w = f b
      have hagree : ∀ (a b w : Fin k → D), (∀ j, j ≠ i → a j = b j) → f a ≠ f b →
          w i = b i → f w = f b := by
        intro a b w hab hfab hwi
        have hP3 : ∀ j : Fin k, ![a j, b j, w j] ∈ relP3 D := by
          intro j
          by_cases hji : j = i
          · subst hji; right; exact hwi.symm
          · left; exact hab j hji
        have hres := hpres (fun j => ![a j, b j, w j]) hP3
        rcases hres with h1 | h2
        · exfalso; exact hfab h1
        · exact h2.symm
      have hagree_u : ∀ w : Fin k → D, w i = u i → f w = f u := fun w hw =>
        hagree v u w (fun j hji => (huv_other j hji).symm) hne_uv.symm hw
      have hagree_v : ∀ w : Fin k → D, w i = v i → f w = f v := fun w hw =>
        hagree u v w huv_other hne_uv hw
      -- Now for arbitrary w₁, w₂ with w₁ i = w₂ i, we get f w₁ = f w₂
      have hdep : ∀ w₁ w₂ : Fin k → D, w₁ i = w₂ i → f w₁ = f w₂ := by
        intro w₁ w₂ hwi
        let w₁u := Function.update w₁ i (u i)
        let w₁v := Function.update w₁ i (v i)
        have hfu : f w₁u = f u := hagree_u w₁u (by simp [w₁u])
        have hfv : f w₁v = f v := hagree_v w₁v (by simp [w₁v])
        by_cases h1 : f w₁u = f w₁
        · have hne2 : f w₁v ≠ f w₁ := by rw [hfv, ← h1, hfu]; exact hne_uv.symm
          exact (hagree w₁v w₁ w₂ (fun j hji => Function.update_of_ne hji _ _) hne2 hwi.symm).symm
        · exact (hagree w₁u w₁ w₂ (fun j hji => Function.update_of_ne hji _ _) h1 hwi.symm).symm
      refine ⟨i, fun a => f (fun _ => a), fun x => hdep x (fun _ => x i) rfl⟩
  · rintro ⟨i, F, hF⟩ r hr
    rcases hr i with h1 | h2
    · left
      change f (fun u => r u 0) = f (fun u => r u 1)
      rw [hF, hF, h1]
    · right
      change f (fun u => r u 1) = f (fun u => r u 2)
      rw [hF, hF, h2]

/-- Helper: Closed clone generated by End(Θ) equals the set of essentially unary ops with unary part in End(Θ). -/
theorem EndClone_eq_essUnary (L : FirstOrder.Language.{0, 0}) (Θ : Type) [L.Structure Θ] [Nonempty Θ] :
    EndClone L Θ = fun k _ => {g | ∃ (i : Fin k) (F : Θ → Θ), F ∈ EndSet L Θ ∧ ∀ x, g x = F (x i)} := by
  classical
  let E : OpSet Θ := fun k _ => {g | ∃ (i : Fin k) (F : Θ → Θ), F ∈ EndSet L Θ ∧ ∀ x, g x = F (x i)}
  have hE_closed : IsClosedClone E := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro k hk i
      refine ⟨i, id, fun _ _ ht => ht, fun _ => rfl⟩
    · intro k hk m hm f gs hf hgs
      rcases hf with ⟨i, F, hF, hfEq⟩
      rcases hgs i with ⟨j, G, hG, hgEq⟩
      refine ⟨j, F ∘ G, fun R t ht => hF R _ (hG R t ht), fun x => ?_⟩
      dsimp
      rw [hfEq, hgEq]
    · intro k hk g hloc
      -- First show g preserves P3 (hence is essentially unary)
      have hpresP3 : Preserves g (relP3 Θ) := by
        intro r hr
        let Fset : Finset (Fin k → Θ) := {fun i => r i 0, fun i => r i 1, fun i => r i 2}
        rcases hloc Fset with ⟨h, ⟨i, H, _, hhEq⟩, hagree⟩
        have h0 : h (fun u => r u 0) = g (fun u => r u 0) :=
          hagree _ (by simp [Fset])
        have h1 : h (fun u => r u 1) = g (fun u => r u 1) :=
          hagree _ (by simp [Fset])
        have h2 : h (fun u => r u 2) = g (fun u => r u 2) :=
          hagree _ (by simp [Fset])
        rcases hr i with h01 | h12
        · left; change g (fun u => r u 0) = g (fun u => r u 1)
          rw [← h0, ← h1, hhEq, hhEq, h01]
        · right; change g (fun u => r u 1) = g (fun u => r u 2)
          rw [← h1, ← h2, hhEq, hhEq, h12]
      rcases (preserves_P3_iff_essentiallyUnary hk g).mp hpresP3 with ⟨i, F, hF⟩
      refine ⟨i, F, ?_, hF⟩
      -- Show F ∈ EndSet L Θ
      intro r R t ht
      let Fset : Finset (Fin k → Θ) := Finset.univ.image (fun u : Fin r => fun _ : Fin k => t u)
      rcases hloc Fset with ⟨h, ⟨j, H, hH, hhEq⟩, hagree⟩
      have hFH : ∀ u : Fin r, F (t u) = H (t u) := by
        intro u
        have hmem : (fun _ : Fin k => t u) ∈ Fset :=
          Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
        have ha := hagree _ hmem
        rw [hF, hhEq] at ha
        exact ha.symm
      have hfun : (fun u => F (t u)) = (fun u => H (t u)) := funext hFH
      rw [hfun]
      exact hH R t ht
  have hE_contains : OpSubset
      (fun k hk => {g | ∃ (_ : k = 1) (h : Θ → Θ),
        h ∈ EndSet L Θ ∧ (fun x => h (x ⟨0, hk⟩)) = g}) E := by
    intro k hk g ⟨hk1, h, hh, hEq⟩
    exact ⟨⟨0, hk⟩, h, hh, fun x => by rw [← hEq]⟩
  funext k hk
  ext g
  constructor
  · intro hg
    exact hg E hE_closed hE_contains
  · rintro ⟨i, F, hF, hEq⟩ C hC hsub
    have hF1 : (fun y : Fin 1 → Θ => F (y ⟨0, Nat.zero_lt_one⟩)) ∈ C 1 le_rfl :=
      hsub 1 le_rfl ⟨rfl, F, hF, rfl⟩
    have hproj : (fun x : Fin k → Θ => x i) ∈ C k hk := hC.1.1 k hk i
    have hcomp := hC.1.2 1 le_rfl k hk (fun y => F (y ⟨0, Nat.zero_lt_one⟩))
      (fun _ => fun x => x i) hF1 (fun _ => hproj)
    have hfun : (fun x => F (x i)) = g := funext fun x => (hEq x).symm
    rwa [hfun] at hcomp

/-- Helper: ClosedCloneGen is itself a closed clone. -/
theorem isClosedClone_closedCloneGen {D : Type} (F : OpSet D) :
    IsClosedClone (closedCloneGen F) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k hk i C hC _
    exact hC.1.1 k hk i
  · intro k hk m hm f gs hf hgs C hC hsub
    exact hC.1.2 k hk m hm f gs (hf C hC hsub) (fun i => hgs i C hC hsub)
  · intro k hk g hloc C hC hsub
    refine hC.2 k hk g fun Fset => ?_
    rcases hloc Fset with ⟨h, hh, hagree⟩
    exact ⟨h, hh C hC hsub, hagree⟩

theorem prove_claim_4 : claim_4 := by
  classical
  intro L _ Θ _ hfin2 Dclone hmin
  -- Empty or subsingleton Θ has no clone strictly above EndClone L Θ
  by_cases hsub : Subsingleton Θ
  · exfalso
    apply hmin.2.2.1.2
    intro k hk g _
    have hproj : (fun x : Fin k → Θ => x ⟨0, hk⟩) ∈ EndClone L Θ k hk :=
      (isClosedClone_closedCloneGen _).1.1 k hk ⟨0, hk⟩
    have hEq : g = fun x : Fin k → Θ => x ⟨0, hk⟩ :=
      funext fun x => Subsingleton.elim _ _
    rwa [hEq]
  have h2pts : ∃ a b : Θ, a ≠ b := by
    by_contra h
    push_neg at h
    exact hsub ⟨h⟩
  rcases h2pts with ⟨a₀, b₀, hab₀⟩
  haveI : Nonempty Θ := ⟨a₀⟩
  -- Hence allOrbits L Θ 2 has at least 2 elements
  have ho2_ge2 : 2 ≤ (allOrbits L Θ 2).ncard := by
    let O₁ := nOrbit L Θ ![a₀, a₀]
    let O₂ := nOrbit L Θ ![a₀, b₀]
    have hO₁ : O₁ ∈ allOrbits L Θ 2 := ⟨![a₀, a₀], rfl⟩
    have hO₂ : O₂ ∈ allOrbits L Θ 2 := ⟨![a₀, b₀], rfl⟩
    have hne : O₁ ≠ O₂ := by
      intro hEq
      have hmem : ![a₀, b₀] ∈ O₁ := by
        rw [hEq]
        exact ⟨FirstOrder.Language.Equiv.refl L Θ, rfl⟩
      rcases hmem with ⟨α, hα⟩
      have h0 := congrFun hα 0
      have h1 := congrFun hα 1
      dsimp at h0 h1
      exact hab₀ (h0.symm.trans h1)
    have hsub2 : ({O₁, O₂} : Set (Set (Fin 2 → Θ))) ⊆ allOrbits L Θ 2 := by
      rintro O (rfl | rfl) <;> assumption
    calc 2 = ({O₁, O₂} : Set (Set (Fin 2 → Θ))).ncard := (Set.ncard_pair hne).symm
      _ ≤ (allOrbits L Θ 2).ncard := Set.ncard_le_ncard hsub2 hfin2
  -- Split on whether all operations in Dclone are essentially unary
  by_cases hall_unary : ∀ (k : ℕ) (hk : 1 ≤ k) (f : (Fin k → Θ) → Θ),
      f ∈ Dclone k hk → ∃ (i : Fin k) (F : Θ → Θ), ∀ x, f x = F (x i)
  · -- Pick f ∈ Dclone \ EndClone
    have hex_diff : ∃ (k : ℕ) (hk : 1 ≤ k) (f : (Fin k → Θ) → Θ),
        f ∈ Dclone k hk ∧ f ∉ EndClone L Θ k hk := by
      by_contra h
      push_neg at h
      exact hmin.2.2.1.2 h
    rcases hex_diff with ⟨k, hk, f, hfD, hfNotE⟩
    rcases hall_unary k hk f hfD with ⟨i, F, hF⟩
    let g : (Fin 1 → Θ) → Θ := fun y => F (y ⟨0, Nat.zero_lt_one⟩)
    have hgD : g ∈ Dclone 1 le_rfl := by
      have hproj : (fun y : Fin 1 → Θ => y ⟨0, Nat.zero_lt_one⟩) ∈ Dclone 1 le_rfl :=
        hmin.2.1.1.1 1 le_rfl ⟨0, Nat.zero_lt_one⟩
      have hcomp := hmin.2.1.1.2 k hk 1 le_rfl f
        (fun _ => fun y : Fin 1 → Θ => y ⟨0, Nat.zero_lt_one⟩) hfD (fun _ => hproj)
      have hEq : (fun y : Fin 1 → Θ => f (fun _ => y ⟨0, Nat.zero_lt_one⟩)) = g :=
        funext fun y => hF _
      rwa [hEq] at hcomp
    have hgNotE : g ∉ EndClone L Θ 1 le_rfl := by
      intro hgE
      rw [EndClone_eq_essUnary L Θ] at hgE
      rcases hgE with ⟨j, H, hH, hEq⟩
      have hFH : F = H := funext fun a => by
        have := hEq (fun _ => a)
        simpa [g] using this
      subst hFH
      apply hfNotE
      rw [EndClone_eq_essUnary L Θ]
      exact ⟨i, F, hH, hF⟩
    refine ⟨1, le_rfl, by omega, g, ?_⟩
    let Egen := closedCloneGen (adjoinOp (EndClone L Θ) le_rfl g)
    have hE_closed : IsClosedClone Egen := isClosedClone_closedCloneGen _
    have hE_above : OpSSubset (EndClone L Θ) Egen := by
      refine ⟨fun k' hk' h hh C hC hsubC => hsubC k' hk' (Or.inl hh), ?_⟩
      intro hle
      exact hgNotE (hle 1 le_rfl (fun C _ hsubC => hsubC 1 le_rfl (Or.inr ⟨rfl, rfl⟩)))
    have hE_le : OpSubset Egen Dclone := fun k' hk' h hh =>
      hh Dclone hmin.2.1 (fun k'' hk'' q hq => by
        rcases hq with hqE | ⟨rfl, rfl⟩
        · exact hmin.2.2.1.1 k'' hk'' hqE
        · exact hgD)
    exact (hmin.2.2.2 Egen hE_closed hE_above hE_le).symm
  · -- There is an essential operation f ∈ Dclone
    push_neg at hall_unary
    rcases hall_unary with ⟨p, hp, f, hfD, hfEss⟩
    have hfViol : ¬ Preserves f (relP3 Θ) := fun hpres => by
      rcases (preserves_P3_iff_essentiallyUnary hp f).mp hpres with ⟨i, F, hF⟩
      rcases hfEss i F with ⟨x, hx⟩
      exact hx (hF x)
    -- Count 3-orbits intersecting relP3 Θ
    let interOrbits := {O ∈ allOrbits L Θ 3 | (O ∩ relP3 Θ).Nonempty}
    let liftL : Set (Fin 2 → Θ) → Set (Fin 3 → Θ) :=
      fun O => {t | ∃ s ∈ O, t = ![s 0, s 1, s 1]}
    let liftR : Set (Fin 2 → Θ) → Set (Fin 3 → Θ) :=
      fun O => {t | ∃ s ∈ O, t = ![s 0, s 0, s 1]}
    have hliftL_orb : ∀ s : Fin 2 → Θ, liftL (nOrbit L Θ s) = nOrbit L Θ ![s 0, s 1, s 1] := by
      intro s
      ext t
      constructor
      · rintro ⟨u, ⟨α, rfl⟩, rfl⟩
        refine ⟨α, funext fun j => ?_⟩
        fin_cases j <;> rfl
      · rintro ⟨α, rfl⟩
        refine ⟨fun j => α (s j), ⟨α, rfl⟩, funext fun j => ?_⟩
        fin_cases j <;> rfl
    have hliftR_orb : ∀ s : Fin 2 → Θ, liftR (nOrbit L Θ s) = nOrbit L Θ ![s 0, s 0, s 1] := by
      intro s
      ext t
      constructor
      · rintro ⟨u, ⟨α, rfl⟩, rfl⟩
        refine ⟨α, funext fun j => ?_⟩
        fin_cases j <;> rfl
      · rintro ⟨α, rfl⟩
        refine ⟨fun j => α (s j), ⟨α, rfl⟩, funext fun j => ?_⟩
        fin_cases j <;> rfl
    let imgL := liftL '' allOrbits L Θ 2
    let imgR := liftR '' allOrbits L Θ 2
    have hsub_union : interOrbits ⊆ imgL ∪ imgR := by
      rintro O ⟨⟨a, rfl⟩, ht⟩
      rcases ht with ⟨t, ⟨α, hα⟩, htP3⟩
      have haP3 : a 0 = a 1 ∨ a 1 = a 2 := by
        have h0 := congrFun hα 0
        have h1 := congrFun hα 1
        have h2 := congrFun hα 2
        rcases htP3 with h01 | h12
        · left; exact α.toEquiv.injective (h0.trans (h01.trans h1.symm))
        · right; exact α.toEquiv.injective (h1.trans (h12.trans h2.symm))
      rcases haP3 with h01 | h12
      · right
        refine ⟨nOrbit L Θ ![a 0, a 2], ⟨![a 0, a 2], rfl⟩, ?_⟩
        rw [hliftR_orb]
        congr 1
        funext j
        fin_cases j <;> simp [h01]
      · left
        refine ⟨nOrbit L Θ ![a 0, a 1], ⟨![a 0, a 1], rfl⟩, ?_⟩
        rw [hliftL_orb]
        congr 1
        funext j
        fin_cases j <;> simp [h12]
    have hfinL : imgL.Finite := hfin2.image liftL
    have hfinR : imgR.Finite := hfin2.image liftR
    have hfin_inter : interOrbits.Finite := (hfinL.union hfinR).subset hsub_union
    have hdiag_mem_L : nOrbit L Θ ![a₀, a₀, a₀] ∈ imgL := by
      refine ⟨nOrbit L Θ ![a₀, a₀], ⟨![a₀, a₀], rfl⟩, ?_⟩
      rw [hliftL_orb]
      simp
    have hdiag_mem_R : nOrbit L Θ ![a₀, a₀, a₀] ∈ imgR := by
      refine ⟨nOrbit L Θ ![a₀, a₀], ⟨![a₀, a₀], rfl⟩, ?_⟩
      rw [hliftR_orb]
      simp
    have hdiag_mem_inter : nOrbit L Θ ![a₀, a₀, a₀] ∈ interOrbits :=
      ⟨⟨![a₀, a₀, a₀], rfl⟩, ⟨![a₀, a₀, a₀], ⟨FirstOrder.Language.Equiv.refl L Θ, rfl⟩, Or.inl rfl⟩⟩
    let m := interOrbits.ncard
    have hm_pos : 1 ≤ m := by
      have hne : interOrbits.Nonempty := ⟨nOrbit L Θ ![a₀, a₀, a₀], hdiag_mem_inter⟩
      exact (Set.ncard_pos hfin_inter).mpr hne
    have hcardL : imgL.ncard ≤ (allOrbits L Θ 2).ncard := Set.ncard_image_le hfin2
    have hcardR : imgR.ncard ≤ (allOrbits L Θ 2).ncard := Set.ncard_image_le hfin2
    have hcard_cap : 1 ≤ (imgL ∩ imgR).ncard :=
      (Set.ncard_pos (hfinL.subset Set.inter_subset_left)).mpr
        ⟨nOrbit L Θ ![a₀, a₀, a₀], hdiag_mem_L, hdiag_mem_R⟩
    have hunion_eq := Set.ncard_union_add_ncard_inter imgL imgR hfinL hfinR
    have hm_le : m ≤ 2 * (allOrbits L Θ 2).ncard - 1 := by
      have h1 : m ≤ (imgL ∪ imgR).ncard := Set.ncard_le_ncard hsub_union (hfinL.union hfinR)
      omega
    -- Apply Lemma 23 (prove_claim_3) to f and relP3 Θ
    rcases prove_claim_3 L Θ m 3 p hm_pos hp (relP3 Θ) hfin_inter rfl f hfViol with
      ⟨g, hgGen, hgViol⟩
    have hgD : g ∈ Dclone m hm_pos := by
      refine hgGen Dclone hmin.2.1 ?_
      intro k' hk' q hq
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, α, rfl⟩
      · exact hfD
      · apply hmin.2.2.1.1 1 le_rfl
        rw [EndClone_eq_essUnary L Θ]
        refine ⟨⟨0, Nat.zero_lt_one⟩, fun x => α x, ?_, fun _ => rfl⟩
        intro r R t ht
        exact (α.map_rel R t).mpr ht
    have hgNotE : g ∉ EndClone L Θ m hm_pos := by
      intro hgE
      rw [EndClone_eq_essUnary L Θ] at hgE
      rcases hgE with ⟨i, F, _, hEq⟩
      exact hgViol ((preserves_P3_iff_essentiallyUnary hm_pos g).mpr ⟨i, F, hEq⟩)
    refine ⟨m, hm_pos, hm_le, g, ?_⟩
    let Egen := closedCloneGen (adjoinOp (EndClone L Θ) hm_pos g)
    have hE_closed : IsClosedClone Egen := isClosedClone_closedCloneGen _
    have hE_above : OpSSubset (EndClone L Θ) Egen := by
      refine ⟨fun k' hk' h hh C hC hsubC => hsubC k' hk' (Or.inl hh), ?_⟩
      intro hle
      exact hgNotE (hle m hm_pos (fun C _ hsubC => hsubC m hm_pos (Or.inr ⟨rfl, rfl⟩)))
    have hE_le : OpSubset Egen Dclone := fun k' hk' h hh =>
      hh Dclone hmin.2.1 (fun k'' hk'' q hq => by
        rcases hq with hqE | ⟨rfl, rfl⟩
        · exact hmin.2.2.1.1 k'' hk'' hqE
        · exact hgD)
    exact (hmin.2.2.2 Egen hE_closed hE_above hE_le).symm

/-! Additional Definitions for Full Coverage (Lemmas 8, 14, 16, 21; Propositions 10, 17, 24) -/

/-- Language L expanded by n constant symbols (0-ary function symbols). -/
def addConsts (L : FirstOrder.Language.{0, 0}) (n : ℕ) : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => L.Functions 0 ⊕ Fin n
    | k + 1 => L.Functions (k + 1)
  Relations r := L.Relations r

/-- Structure on Δ for (Δ, c_1, ..., c_n) interpreting the n new constants via c. -/
def addConstsStruct {L : FirstOrder.Language.{0, 0}} {Δ : Type} [L.Structure Δ]
    {n : ℕ} (c : Fin n → Δ) : (addConsts L n).Structure Δ where
  funMap {k} f x :=
    match k, f with
    | 0, Sum.inl f₀ => @FirstOrder.Language.Structure.funMap L Δ _ 0 f₀ x
    | 0, Sum.inr i => c i
    | k' + 1, f' => @FirstOrder.Language.Structure.funMap L Δ _ (k' + 1) f' x
  RelMap {r} R x := @FirstOrder.Language.Structure.RelMap L Δ _ r R x

theorem addConsts_hfn {L : FirstOrder.Language.{0, 0}} (hrel : ∀ r, IsEmpty (L.Functions r)) (n : ℕ) :
    ∀ r, 1 ≤ r → IsEmpty ((addConsts L n).Functions r) := by
  intro r hr
  cases r with
  | zero => omega
  | succ k => exact hrel (k + 1)

/-- A Finset A is closed under all 0-ary constants of L (carrier of a finite substructure). -/
def IsFinSubstructure (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M]
    (A : Finset M) : Prop :=
  ∀ f₀ : L.Functions 0, FirstOrder.Language.Structure.funMap f₀ Fin.elim0 ∈ A

/-- Induced L-substructure on a Finset A containing all constants (when L has no >=1-ary functions). -/
def constSubstructure {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]
    (hfn : ∀ r, 1 ≤ r → IsEmpty (L.Functions r))
    (A : Finset M) (hA : IsFinSubstructure L M A) : L.Substructure M where
  carrier := (A : Set M)
  fun_mem := fun {k} f x _ =>
    match k with
    | 0 => by
      have hx : x = Fin.elim0 := Subsingleton.elim _ _
      rw [hx]
      exact hA f
    | k + 1 => (hfn (k + 1) (Nat.succ_pos k)).elim f

/-- A' is an induced copy of A inside B in a language with relations and constants. -/
def IsCopyInC {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]
    (hfn : ∀ r, 1 ≤ r → IsEmpty (L.Functions r))
    (A A' B : Finset M) (hA : IsFinSubstructure L M A) : Prop :=
  A' ⊆ B ∧ ∃ hA' : IsFinSubstructure L M A',
    Nonempty (constSubstructure hfn A hA ≃[L] constSubstructure hfn A' hA')

/-- Ramsey property for a structure in a language with relations and constants. -/
def IsRamseyC (L : FirstOrder.Language.{0, 0}) (hfn : ∀ r, 1 ≤ r → IsEmpty (L.Functions r))
    (M : Type) [L.Structure M] : Prop :=
  ∀ (k : ℕ), 1 ≤ k →
    ∀ (H P : Finset M) (hH : IsFinSubstructure L M H) (hP : IsFinSubstructure L M P),
      ∃ (S : Finset M) (_hS : IsFinSubstructure L M S),
        ∀ χ : {P' : Finset M // IsCopyInC hfn P P' S hP} → Fin k,
          ∃ H' : Finset M, IsCopyInC hfn H H' S hH ∧
            ∃ c : Fin k, ∀ P' : {P' : Finset M // IsCopyInC hfn P P' S hP},
              P'.val ⊆ H' → χ P' = c

/-- Homogeneity: every isomorphism between finite induced substructures extends to an automorphism. -/
def IsHomogeneousC (L : FirstOrder.Language.{0, 0}) (hfn : ∀ r, 1 ≤ r → IsEmpty (L.Functions r))
    (M : Type) [L.Structure M] : Prop :=
  ∀ (A B : Finset M) (hA : IsFinSubstructure L M A) (hB : IsFinSubstructure L M B)
    (e : constSubstructure hfn A hA ≃[L] constSubstructure hfn B hB),
    ∃ α : M ≃[L] M, ∀ x : A, α x.1 = (e x).1

/-- A language has a finite relational signature. -/
def HasFiniteRelSignature (L : FirstOrder.Language.{0, 0}) : Prop :=
  (∀ r, IsEmpty (L.Functions r)) ∧ Finite (Σ r : ℕ, L.Relations r)

/-- Supremum n(Δ) of the arities of the relations of L (Definition 7). -/
noncomputable def maxRelArity (L : FirstOrder.Language.{0, 0}) : ℕ :=
  sSup {r : ℕ | Nonempty (L.Relations r)}

/-- A structure Ω is omega-categorical iff its complete first-order theory has a unique countable model up to isomorphism. -/
def IsOmegaCategorical (L : FirstOrder.Language.{0, 0}) (Ω : Type) [L.Structure Ω] : Prop :=
  ∀ (M₁ M₂ : Type) [L.Structure M₁] [L.Structure M₂],
    M₁ ⊨ L.completeTheory Ω → M₂ ⊨ L.completeTheory Ω →
    Cardinal.mk M₁ = Cardinal.aleph0 → Cardinal.mk M₂ = Cardinal.aleph0 →
    Nonempty (M₁ ≃[L] M₂)

/-- f : Ξ → Ω is canonical on a subset F ⊆ Ξ (Definition 6). -/
def IsCanonicalOn (LΞ LΩ : FirstOrder.Language.{0, 0}) {Ξ Ω : Type}
    [LΞ.Structure Ξ] [LΩ.Structure Ω] (f : Ξ → Ω) (F : Set Ξ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ a b : Fin n → Ξ, (∀ i, a i ∈ F) → (∀ i, b i ∈ F) →
      tupleType LΞ Ξ a = tupleType LΞ Ξ b →
      tupleType LΩ Ω (fun i => f (a i)) = tupleType LΩ Ω (fun i => f (b i))

/-- f : Ξ → Ω is canonical (Definition 6). -/
def IsCanonical (LΞ LΩ : FirstOrder.Language.{0, 0}) {Ξ Ω : Type}
    [LΞ.Structure Ξ] [LΩ.Structure Ω] (f : Ξ → Ω) : Prop :=
  IsCanonicalOn LΞ LΩ f Set.univ

/-- An m-ary function f : Ξ_1 × ... × Ξ_m → Ω is canonical (Definition 18). -/
def IsCanonicalProd {m : ℕ}
    (L : Fin m → FirstOrder.Language.{0, 0}) (Ξ : Fin m → Type) [∀ i, (L i).Structure (Ξ i)]
    (LΩ : FirstOrder.Language.{0, 0}) (Ω : Type) [LΩ.Structure Ω]
    (f : (∀ i : Fin m, Ξ i) → Ω) : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ a b : Fin n → ∀ i : Fin m, Ξ i,
      (∀ i : Fin m, tupleType (L i) (Ξ i) (fun j => a j i) = tupleType (L i) (Ξ i) (fun j => b j i)) →
      tupleType LΩ Ω (fun j => f (a j)) = tupleType LΩ Ω (fun j => f (b j))

/-- Θ is a reduct of Δ (same domain; every relation of Θ is first-order definable in Δ). -/
def IsReduct (LΘ LΔ : FirstOrder.Language.{0, 0}) (D : Type)
    [LΘ.Structure D] [LΔ.Structure D] : Prop :=
  ∀ {r : ℕ} (R : LΘ.Relations r),
    ∃ φ : LΔ.Formula (Fin r), ∀ t : Fin r → D,
      FirstOrder.Language.Structure.RelMap R t ↔ φ.Realize t

/-- A locally closed transformation monoid on D. -/
def IsClosedMonoid {D : Type} (M : Set (D → D)) : Prop :=
  id ∈ M ∧
  (∀ f ∈ M, ∀ g ∈ M, f ∘ g ∈ M) ∧
  (∀ g : D → D, (∀ F : Finset D, ∃ h ∈ M, ∀ x ∈ F, h x = g x) → g ∈ M)

/-- The smallest closed transformation monoid containing F (Definition 9). -/
def closedMonoidGen {D : Type} (F : Set (D → D)) : Set (D → D) :=
  {g | ∀ M : Set (D → D), IsClosedMonoid M → F ⊆ M → g ∈ M}

/-- N is a minimal closed monoid above M (Definition 15). -/
def IsMinimalClosedMonoidAbove {D : Type} (M N : Set (D → D)) : Prop :=
  IsClosedMonoid M ∧ IsClosedMonoid N ∧ M ⊂ N ∧
  ∀ R : Set (D → D), IsClosedMonoid R → M ⊂ R → R ⊆ N → R = N

/-- The set of underlying maps of automorphisms of Δ. -/
def AutSet (L : FirstOrder.Language.{0, 0}) (Δ : Type) [L.Structure Δ] : Set (Δ → Δ) :=
  {f | ∃ α : Δ ≃[L] Δ, (α : Δ → Δ) = f}

/-- The polymorphism clone Pol(Θ) of a relational structure Θ. -/
def PolSet (L : FirstOrder.Language.{0, 0}) (Θ : Type) [L.Structure Θ] : OpSet Θ :=
  fun _ _ => {f | ∀ {r : ℕ} (R : L.Relations r),
    Preserves f {t : Fin r → Θ | FirstOrder.Language.Structure.RelMap R t}}

/-! Missing Numbered Claims (Lemmas 8, 14, 16, 21; Propositions 10, 17, 24) -/

/-- Lemma 8: For ordered Ramsey Ξ, omega-categorical Ω, and f : Ξ → Ω, every finite F ⊆ Ξ has a copy in Ξ on which f is canonical. -/
def claim_5 : Prop :=
  ∀ (LΞ LΩ : FirstOrder.Language.{0, 0})
    (hrelΞ : ∀ r, IsEmpty (LΞ.Functions r))
    (Ξ Ω : Type) [LΞ.Structure Ξ] [LΩ.Structure Ω],
    IsOrdered LΞ Ξ → IsRamsey LΞ hrelΞ Ξ → IsOmegaCategorical LΩ Ω →
    ∀ (f : Ξ → Ω) (F : Finset Ξ),
      ∃ F' : Finset Ξ,
        Nonempty (relSubstructure hrelΞ F ≃[LΞ] relSubstructure hrelΞ F') ∧
        IsCanonicalOn LΞ LΩ f (F' : Set Ξ)

/-- Proposition 10: Expanding an ordered homogeneous Ramsey structure Δ by finitely many constants preserves ordered, homogeneous, and Ramsey. -/
def claim_6 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) (hrel : ∀ r, IsEmpty (L.Functions r))
    (Δ : Type) [L.Structure Δ],
    IsOrdered L Δ → IsHomogeneousC L (fun r _ => hrel r) Δ → IsRamsey L hrel Δ →
    ∀ (n : ℕ) (c : Fin n → Δ),
      letI : (addConsts L n).Structure Δ := addConstsStruct c
      IsOrdered (addConsts L n) Δ ∧
      IsHomogeneousC (addConsts L n) (addConsts_hfn hrel n) Δ ∧
      IsRamseyC (addConsts L n) (addConsts_hfn hrel n) Δ

/-- Lemma 14: Unary canonization with constants over a countable ordered homogeneous Ramsey structure Δ with finite relational signature. -/
def claim_7 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) (hfin : HasFiniteRelSignature L)
    (Δ : Type) [Countable Δ] [L.Structure Δ],
    IsOrdered L Δ → IsHomogeneousC L (fun r _ => hfin.1 r) Δ → IsRamsey L hfin.1 Δ →
    ∀ (f : Δ → Δ) (n : ℕ) (c : Fin n → Δ),
      ∃ g : Δ → Δ,
        g ∈ closedMonoidGen ({f} ∪ AutSet L Δ) ∧
        (∀ i : Fin n, g (c i) = f (c i)) ∧
        (letI : (addConsts L n).Structure Δ := addConstsStruct c
         IsCanonical (addConsts L n) L g)

/-- Lemma 16: Every minimal closed monoid above End(Θ) is generated by End(Θ) and a canonical function on (Δ, c_1, ..., c_{n(Θ)}). -/
def claim_8 : Prop :=
  ∀ (LΘ LΔ : FirstOrder.Language.{0, 0})
    (hfinΘ : HasFiniteRelSignature LΘ) (hfinΔ : HasFiniteRelSignature LΔ)
    (Δ : Type) [Countable Δ] [LΘ.Structure Δ] [LΔ.Structure Δ],
    IsReduct LΘ LΔ Δ →
    IsOrdered LΔ Δ → IsHomogeneousC LΔ (fun r _ => hfinΔ.1 r) Δ → IsRamsey LΔ hfinΔ.1 Δ →
    ∀ N : Set (Δ → Δ), IsMinimalClosedMonoidAbove (EndSet LΘ Δ) N →
      ∃ (c : Fin (maxRelArity LΘ) → Δ) (f : Δ → Δ),
        (letI : (addConsts LΔ (maxRelArity LΘ)).Structure Δ := addConstsStruct c
         IsCanonical (addConsts LΔ (maxRelArity LΘ)) LΔ f) ∧
        N = closedMonoidGen (EndSet LΘ Δ ∪ {f})

/-- Proposition 17: Finitely many minimal closed monoids above End(Θ), and every closed monoid containing End(Θ) contains a minimal one. -/
def claim_9 : Prop :=
  ∀ (LΘ LΔ : FirstOrder.Language.{0, 0})
    (hfinΘ : HasFiniteRelSignature LΘ) (hfinΔ : HasFiniteRelSignature LΔ)
    (Δ : Type) [Countable Δ] [LΘ.Structure Δ] [LΔ.Structure Δ],
    IsReduct LΘ LΔ Δ →
    IsOrdered LΔ Δ → IsHomogeneousC LΔ (fun r _ => hfinΔ.1 r) Δ → IsRamsey LΔ hfinΔ.1 Δ →
    {N : Set (Δ → Δ) | IsMinimalClosedMonoidAbove (EndSet LΘ Δ) N}.Finite ∧
    ∀ M : Set (Δ → Δ), IsClosedMonoid M → EndSet LΘ Δ ⊆ M →
      ∃ N : Set (Δ → Δ), IsMinimalClosedMonoidAbove (EndSet LΘ Δ) N ∧ N ⊆ M

/-- Lemma 21: Higher-arity canonization with constants over a countable ordered homogeneous Ramsey structure Δ with finite relational signature. -/
def claim_10 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) (hfin : HasFiniteRelSignature L)
    (Δ : Type) [Countable Δ] [L.Structure Δ],
    IsOrdered L Δ → IsHomogeneousC L (fun r _ => hfin.1 r) Δ → IsRamsey L hfin.1 Δ →
    ∀ (m : ℕ) (hm : 1 ≤ m) (f : (Fin m → Δ) → Δ)
      (ns : Fin m → ℕ) (cs : ∀ i : Fin m, Fin (ns i) → Δ),
      ∃ g : (Fin m → Δ) → Δ,
        g ∈ closedCloneGen (withAut L hm f) m hm ∧
        (letI : ∀ i : Fin m, (addConsts L (ns i)).Structure Δ := fun i => addConstsStruct (cs i)
         IsCanonicalProd (fun i => addConsts L (ns i)) (fun _ => Δ) L Δ g) ∧
        (∀ j : ∀ i : Fin m, Fin (ns i), g (fun i => cs i (j i)) = f (fun i => cs i (j i)))

/-- Proposition 24: Finitely many minimal closed clones above Pol(Θ), and every closed clone containing Pol(Θ) contains a minimal one. -/
def claim_11 : Prop :=
  ∀ (LΘ LΔ : FirstOrder.Language.{0, 0})
    (hfinΘ : HasFiniteRelSignature LΘ) (hfinΔ : HasFiniteRelSignature LΔ)
    (Δ : Type) [Countable Δ] [LΘ.Structure Δ] [LΔ.Structure Δ],
    IsReduct LΘ LΔ Δ →
    IsOrdered LΔ Δ → IsHomogeneousC LΔ (fun r _ => hfinΔ.1 r) Δ → IsRamsey LΔ hfinΔ.1 Δ →
    {Dclone : OpSet Δ | IsMinimalClosedCloneAbove (PolSet LΘ Δ) Dclone}.Finite ∧
    ∀ C : OpSet Δ, IsClosedClone C → OpSubset (PolSet LΘ Δ) C →
      ∃ Dclone : OpSet Δ, IsMinimalClosedCloneAbove (PolSet LΘ Δ) Dclone ∧ OpSubset Dclone C

/-! Proved Verbatim Claims from the Text (Claims 12 to 23) -/

/-- Section 3 (line 284): When Θ is a reduct of Δ, Aut(Δ) ⊆ Aut(Θ). -/
def claim_12 : Prop :=
  ∀ (LΘ LΔ : FirstOrder.Language.{0, 0}) (hrelΘ : ∀ r, IsEmpty (LΘ.Functions r))
    (D : Type) [LΘ.Structure D] [LΔ.Structure D],
    IsReduct LΘ LΔ D → AutSet LΔ D ⊆ AutSet LΘ D

theorem prove_claim_12 : claim_12 := by
  intro LΘ LΔ hrelΘ D _ _ hred f ⟨α, hα⟩
  refine ⟨{
    toEquiv := α.toEquiv
    map_fun' := fun {r} fn => (hrelΘ r).elim fn
    map_rel' := fun {r} R x => by
      obtain ⟨φ, hφ⟩ := hred R
      change FirstOrder.Language.Structure.RelMap R (α ∘ x) ↔
        FirstOrder.Language.Structure.RelMap R x
      rw [hφ (α ∘ x), hφ x]
      exact α.toElementaryEmbedding.map_formula φ x
  }, hα⟩

/-- Section 3 (line 288): A permutation α on Θ is an automorphism iff both α and α⁻¹ preserve all relations of Θ. -/
def claim_13 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) (hrel : ∀ r, IsEmpty (L.Functions r))
    (Θ : Type) [L.Structure Θ] (α : Equiv.Perm Θ),
    (∃ e : Θ ≃[L] Θ, ∀ x, e x = α x) ↔
      (∀ {r : ℕ} (R : L.Relations r),
        Preserves (fun t : Fin 1 → Θ => α (t 0)) {a : Fin r → Θ | FirstOrder.Language.Structure.RelMap R a} ∧
        Preserves (fun t : Fin 1 → Θ => α.symm (t 0)) {a : Fin r → Θ | FirstOrder.Language.Structure.RelMap R a})

theorem prove_claim_13 : claim_13 := by
  intro L hrel Θ _ α
  constructor
  · rintro ⟨e, he⟩ r R
    constructor
    · intro tup htup
      have ht : FirstOrder.Language.Structure.RelMap R (tup 0) := htup 0
      have hmap : (fun j => α (tup 0 j)) = e ∘ tup 0 := by ext j; exact (he (tup 0 j)).symm
      rw [show (fun j => α (tup 0 j)) = e ∘ tup 0 from hmap]
      exact (e.map_rel R (tup 0)).mpr ht
    · intro tup htup
      have ht : FirstOrder.Language.Structure.RelMap R (tup 0) := htup 0
      have hsymm : ∀ x, α.symm x = e.symm x := by
        intro x
        apply α.injective
        rw [α.apply_symm_apply, ← he (e.symm x), e.apply_symm_apply]
      have hmap : (fun j => α.symm (tup 0 j)) = e.symm ∘ tup 0 := by ext j; exact hsymm (tup 0 j)
      rw [show (fun j => α.symm (tup 0 j)) = e.symm ∘ tup 0 from hmap]
      exact (e.symm.map_rel R (tup 0)).mpr ht
  · intro hpres
    refine ⟨{
      toEquiv := α
      map_fun' := fun {r} fn => (hrel r).elim fn
      map_rel' := fun {r} R x => by
        constructor
        · intro hx
          have h2 := (hpres R).2 (fun _ => α ∘ x) (fun _ => hx)
          have hsimp : (fun j => α.symm (α (x j))) = x := by ext j; simp
          simpa [hsimp] using h2
        · intro hx
          exact (hpres R).1 (fun _ => x) (fun _ => hx)
    }, fun _ => rfl⟩

/-- Section 4.1 (line 322): Every canonical function f : Ξ → Ω defines a sort-respecting map S^Ξ → S^Ω. -/
def claim_14 : Prop :=
  ∀ (LΞ LΩ : FirstOrder.Language.{0, 0}) (Ξ Ω : Type) [LΞ.Structure Ξ] [LΩ.Structure Ω]
    (f : Ξ → Ω), IsCanonical LΞ LΩ f →
    ∃ σ : ∀ n : ℕ, 1 ≤ n → Set (LΞ.Formula (Fin n)) → Set (LΩ.Formula (Fin n)),
      ∀ (n : ℕ) (hn : 1 ≤ n) (a : Fin n → Ξ),
        tupleType LΩ Ω (fun i => f (a i)) = σ n hn (tupleType LΞ Ξ a)

theorem prove_claim_14 : claim_14 := by
  classical
  intro LΞ LΩ Ξ Ω _ _ f hcan
  refine ⟨fun n _ s =>
    if h : ∃ a : Fin n → Ξ, tupleType LΞ Ξ a = s then
      tupleType LΩ Ω (fun i => f (h.choose i))
    else ∅, ?_⟩
  intro n hn a
  have hex : ∃ b : Fin n → Ξ, tupleType LΞ Ξ b = tupleType LΞ Ξ a := ⟨a, rfl⟩
  dsimp only
  rw [dif_pos hex]
  exact hcan n hn a hex.choose (fun _ => trivial) (fun _ => trivial) hex.choose_spec.symm

/-- Section 4.2 (line 373): End(Δ) is a locally closed transformation monoid. -/
def claim_15 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) (Δ : Type) [L.Structure Δ],
    IsClosedMonoid (EndSet L Δ)

theorem prove_claim_15 : claim_15 := by
  classical
  intro L Δ _
  refine ⟨?_, ?_, ?_⟩
  · intro r R t ht; exact ht
  · intro f hf g hg r R t ht
    exact hf R (fun i => g (t i)) (hg R t ht)
  · intro g hloc r R t ht
    obtain ⟨h, hh, hagree⟩ := hloc (Finset.univ.image t)
    have heq : (fun i => g (t i)) = (fun i => h (t i)) := by
      ext i
      exact (hagree (t i) (Finset.mem_image_of_mem t (Finset.mem_univ i))).symm
    rw [heq]
    exact hh R t ht

/-- Section 4.2 (line 373): If F preserves a relation R, then so does the smallest closed monoid containing F. -/
def claim_16 : Prop :=
  ∀ (D : Type) (F : Set (D → D)) (r : ℕ) (R : Set (Fin r → D)),
    (∀ f ∈ F, Preserves (fun t : Fin 1 → D => f (t 0)) R) →
    ∀ g ∈ closedMonoidGen F, Preserves (fun t : Fin 1 → D => g (t 0)) R

theorem prove_claim_16 : claim_16 := by
  classical
  intro D F r R hF g hg
  let M : Set (D → D) := {h | Preserves (fun t : Fin 1 → D => h (t 0)) R}
  have hM : IsClosedMonoid M := by
    refine ⟨?_, ?_, ?_⟩
    · intro tup htup; exact htup 0
    · intro f hf h hh tup htup
      have h1 : (fun j => h (tup 0 j)) ∈ R := hh tup htup
      exact hf (fun _ => fun j => h (tup 0 j)) (fun _ => h1)
    · intro q hloc tup htup
      obtain ⟨h, hh, hagree⟩ := hloc (Finset.univ.image (tup 0))
      have heq : (fun j => q (tup 0 j)) = (fun j => h (tup 0 j)) := by
        ext j
        exact (hagree (tup 0 j) (Finset.mem_image_of_mem (tup 0) (Finset.mem_univ j))).symm
      rw [heq]
      exact hh tup htup
  exact hg M hM hF

/-- Section 4.2 (lines 385-388): Every unary operation f on Δ generates over Δ a canonical operation, namely id. -/
def claim_17 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) (Δ : Type) [L.Structure Δ] (f : Δ → Δ),
    (id : Δ → Δ) ∈ closedMonoidGen ({f} ∪ AutSet L Δ) ∧ IsCanonical L L (id : Δ → Δ)

theorem prove_claim_17 : claim_17 := by
  intro L Δ _ f
  constructor
  · intro M hM _
    exact hM.1
  · intro n _ a b _ _ hab
    exact hab

/-- Section 4.3 (line 407): Expanding any homogeneous relational structure by finitely many constants preserves homogeneity. -/
def claim_18 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) (hrel : ∀ r, IsEmpty (L.Functions r))
    (Δ : Type) [L.Structure Δ],
    IsHomogeneousC L (fun r _ => hrel r) Δ →
    ∀ (n : ℕ) (c : Fin n → Δ),
      letI : (addConsts L n).Structure Δ := addConstsStruct c
      IsHomogeneousC (addConsts L n) (addConsts_hfn hrel n) Δ

theorem prove_claim_18 : claim_18 := by
  intro L hrel Δ _ hhom n c
  letI : (addConsts L n).Structure Δ := addConstsStruct c
  intro A B hA hB e
  have hA0 : IsFinSubstructure L Δ A := fun f₀ => (hrel 0).elim f₀
  have hB0 : IsFinSubstructure L Δ B := fun f₀ => (hrel 0).elim f₀
  let eL : constSubstructure (fun r _ => hrel r) A hA0 ≃[L]
      constSubstructure (fun r _ => hrel r) B hB0 :=
    { toEquiv := e.toEquiv
      map_fun' := fun {r} fn => (hrel r).elim fn
      map_rel' := fun {r} R x => e.map_rel' R x }
  obtain ⟨α, hα⟩ := hhom A B hA0 hB0 eL
  have hfix : ∀ i : Fin n, α (c i) = c i := by
    intro i
    have hciA : c i ∈ A := hA (Sum.inr i)
    have hciB : c i ∈ B := hB (Sum.inr i)
    have h1 := hα ⟨c i, hciA⟩
    have hmap : e ⟨c i, hciA⟩ = ⟨c i, hciB⟩ := by
      have h0 := e.map_fun' (n := 0) (Sum.inr i)
        (Fin.elim0 : Fin 0 → constSubstructure (addConsts_hfn hrel n) A hA)
      exact Subtype.ext (congrArg Subtype.val h0)
    rw [h1]
    exact congrArg Subtype.val hmap
  refine ⟨{
    toEquiv := α.toEquiv
    map_fun' := fun {k} fn x => by
      cases k with
      | zero =>
        rcases fn with f₀ | i
        · exact (hrel 0).elim f₀
        · exact hfix i
      | succ k' => exact (hrel (k' + 1)).elim fn
    map_rel' := fun {r} R x => α.map_rel' R x
  }, hα⟩

/-- Section 4.3 (line 420): Aut(Δ, c_1, ..., c_n) is an open subgroup of Aut(Δ) in the pointwise convergence topology. -/
def claim_19 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) (Δ : Type) [L.Structure Δ] (n : ℕ) (c : Fin n → Δ),
    letI : TopologicalSpace Δ := ⊥
    letI : TopologicalSpace (Δ ≃[L] Δ) :=
      TopologicalSpace.induced (fun α : Δ ≃[L] Δ => (α : Δ → Δ)) inferInstance
    IsOpen {α : Δ ≃[L] Δ | ∀ i : Fin n, α (c i) = c i}

theorem prove_claim_19 : claim_19 := by
  intro L Δ _ n c
  letI : TopologicalSpace Δ := ⊥
  letI : DiscreteTopology Δ := ⟨rfl⟩
  letI : TopologicalSpace (Δ ≃[L] Δ) :=
    TopologicalSpace.induced (fun α : Δ ≃[L] Δ => (α : Δ → Δ)) inferInstance
  have hset : {α : Δ ≃[L] Δ | ∀ i : Fin n, α (c i) = c i} =
      ⋂ i : Fin n, {α : Δ ≃[L] Δ | α (c i) = c i} := by
    ext α; simp
  rw [hset]
  apply isOpen_iInter_of_finite
  intro i
  have hcont : Continuous (fun α : Δ ≃[L] Δ => α (c i)) :=
    (continuous_apply (c i)).comp continuous_induced_dom
  exact (isOpen_discrete ({c i} : Set Δ)).preimage hcont

/-- Section 4.4 (line 528): Every minimal closed monoid above M is generated by M and a single function. -/
def claim_20 : Prop :=
  ∀ (D : Type) (M N : Set (D → D)),
    IsMinimalClosedMonoidAbove M N →
    ∃ f : D → D, f ∉ M ∧ N = closedMonoidGen (M ∪ {f})

theorem prove_claim_20 : claim_20 := by
  intro D M N hmin
  have hne : (N \ M).Nonempty := Set.nonempty_of_ssubset hmin.2.2.1
  obtain ⟨f, hfN, hfNotM⟩ := hne
  refine ⟨f, hfNotM, ?_⟩
  let R := closedMonoidGen (M ∪ {f})
  have hR_closed : IsClosedMonoid R := by
    refine ⟨fun K hK _ => hK.1,
      fun g hg h hh K hK hsub => hK.2.1 g (hg K hK hsub) h (hh K hK hsub),
      fun g hloc K hK hsub => hK.2.2 g (fun F => by
        obtain ⟨h, hhR, hagree⟩ := hloc F
        exact ⟨h, hhR K hK hsub, hagree⟩)⟩
  have hM_sub_R : M ⊆ R := fun g hg K _ hsub => hsub (Or.inl hg)
  have hf_mem_R : f ∈ R := fun K _ hsub => hsub (Or.inr rfl)
  have hM_ssub_R : M ⊂ R := ⟨hM_sub_R, fun h => hfNotM (h hf_mem_R)⟩
  have hR_sub_N : R ⊆ N := fun g hg =>
    hg N hmin.2.1 (Set.union_subset hmin.2.2.1.1 (Set.singleton_subset_iff.mpr hfN))
  exact (hmin.2.2.2 R hR_closed hM_ssub_R hR_sub_N).symm

/-- Section 4.5 (line 583): Pol(Δ) is a locally closed clone, and if F preserves R then so does closedCloneGen F. -/
def claim_21 : Prop :=
  (∀ (L : FirstOrder.Language.{0, 0}) (Δ : Type) [L.Structure Δ],
    IsClosedClone (PolSet L Δ)) ∧
  (∀ (D : Type) (F : OpSet D) (r : ℕ) (R : Set (Fin r → D)),
    (∀ k hk, ∀ f ∈ F k hk, Preserves f R) →
    ∀ k hk, ∀ g ∈ closedCloneGen F k hk, Preserves g R)

theorem prove_claim_21 : claim_21 := by
  classical
  have hpres_closed : ∀ (D : Type) (r : ℕ) (R : Set (Fin r → D)),
      IsClosedClone (fun _ _ => {f | Preserves f R}) := by
    intro D r R
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro k hk i tup htup
      exact htup i
    · intro k hk m hm f gs hf hgs tup htup
      exact hf (fun i j => gs i (fun l => tup l j)) (fun i => hgs i tup htup)
    · intro k hk g hloc tup htup
      let Fset : Finset (Fin k → D) := Finset.univ.image (fun j i => tup i j)
      obtain ⟨h, hh, hagree⟩ := hloc Fset
      have heq : (fun j => g (fun i => tup i j)) = (fun j => h (fun i => tup i j)) := by
        ext j
        exact (hagree (fun i => tup i j)
          (Finset.mem_image_of_mem (fun j i => tup i j) (Finset.mem_univ j))).symm
      rw [heq]
      exact hh tup htup
  constructor
  · intro L Δ _
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro k hk i r R
      exact (hpres_closed Δ r _).1.1 k hk i
    · intro k hk m hm f gs hf hgs r R
      exact (hpres_closed Δ r _).1.2 k hk m hm f gs (hf R) (fun i => hgs i R)
    · intro k hk g hloc r R
      exact (hpres_closed Δ r _).2 k hk g (fun Fset => by
        obtain ⟨h, hh, hagree⟩ := hloc Fset
        exact ⟨h, hh R, hagree⟩)
  · intro D F r R hF k hk g hg
    exact hg (fun _ _ => {f | Preserves f R}) (hpres_closed D r R) hF

/-- Section 4.5 (line 602): Every minimal closed clone above C is generated by C plus a single operation outside C. -/
def claim_22 : Prop :=
  ∀ (D : Type) (C Dclone : OpSet D),
    IsMinimalClosedCloneAbove C Dclone →
    ∃ (m : ℕ) (hm : 1 ≤ m) (f : (Fin m → D) → D),
      f ∉ C m hm ∧ Dclone = closedCloneGen (adjoinOp C hm f)

theorem prove_claim_22 : claim_22 := by
  intro D C Dclone hmin
  have hex : ∃ (m : ℕ) (hm : 1 ≤ m) (f : (Fin m → D) → D), f ∈ Dclone m hm ∧ f ∉ C m hm := by
    by_contra h
    push_neg at h
    exact hmin.2.2.1.2 (fun k hk f hf => h k hk f hf)
  obtain ⟨m, hm, f, hfD, hfNotC⟩ := hex
  refine ⟨m, hm, f, hfNotC, ?_⟩
  let E := closedCloneGen (adjoinOp C hm f)
  have hE_closed : IsClosedClone E := isClosedClone_closedCloneGen _
  have hE_above : OpSSubset C E := by
    refine ⟨fun k hk g hg K _ hsub => hsub k hk (Or.inl hg), ?_⟩
    intro hle
    exact hfNotC (hle m hm (fun K _ hsub => hsub m hm (Or.inr ⟨rfl, rfl⟩)))
  have hE_le : OpSubset E Dclone := fun k hk g hg =>
    hg Dclone hmin.2.1 (fun k' hk' q hq => by
      rcases hq with hqC | ⟨rfl, rfl⟩
      · exact hmin.2.2.1.1 k' hk' hqC
      · exact hfD)
  exact (hmin.2.2.2 E hE_closed hE_above hE_le).symm

/-- Section 4.5 (line 640): When Θ is a reduct of Δ, Δ has at least as many 2-orbits as Θ (so 2 * o^Θ(2) - 1 ≤ 2 * o^Δ(2) - 1). -/
def claim_23 : Prop :=
  ∀ (LΘ LΔ : FirstOrder.Language.{0, 0}) (hrelΘ : ∀ r, IsEmpty (LΘ.Functions r))
    (D : Type) [LΘ.Structure D] [LΔ.Structure D],
    IsReduct LΘ LΔ D → (allOrbits LΔ D 2).Finite →
    (allOrbits LΘ D 2).Finite ∧
    (allOrbits LΘ D 2).ncard ≤ (allOrbits LΔ D 2).ncard

theorem prove_claim_23 : claim_23 := by
  classical
  intro LΘ LΔ hrelΘ D _ _ hred hfinΔ
  have haut : AutSet LΔ D ⊆ AutSet LΘ D := prove_claim_12 LΘ LΔ hrelΘ D hred
  let proj : Set (Fin 2 → D) → Set (Fin 2 → D) := fun O =>
    if h : ∃ a : Fin 2 → D, nOrbit LΔ D a = O then nOrbit LΘ D h.choose else ∅
  have hproj_eq : ∀ a : Fin 2 → D, proj (nOrbit LΔ D a) = nOrbit LΘ D a := by
    intro a
    have hex : ∃ b : Fin 2 → D, nOrbit LΔ D b = nOrbit LΔ D a := ⟨a, rfl⟩
    dsimp only [proj]
    rw [dif_pos hex]
    have hmem : a ∈ nOrbit LΔ D hex.choose := by
      rw [hex.choose_spec]
      exact ⟨FirstOrder.Language.Equiv.refl LΔ D, rfl⟩
    rcases hmem with ⟨α, hα⟩
    obtain ⟨β, hβ⟩ := haut ⟨α, rfl⟩
    ext x
    constructor
    · rintro ⟨γ, rfl⟩
      refine ⟨γ.comp β.symm, ?_⟩
      ext j
      have : α (hex.choose j) = a j := congrFun hα j
      have hβeq : ∀ z, β z = α z := fun z => congrFun hβ z
      change γ (β.symm (a j)) = γ (hex.choose j)
      congr 1
      apply β.injective
      rw [β.apply_symm_apply, hβeq, this]
    · rintro ⟨γ, rfl⟩
      refine ⟨γ.comp β, ?_⟩
      ext j
      have : α (hex.choose j) = a j := congrFun hα j
      have hβeq : ∀ z, β z = α z := fun z => congrFun hβ z
      change γ (β (hex.choose j)) = γ (a j)
      rw [hβeq, this]
  have himg : proj '' allOrbits LΔ D 2 = allOrbits LΘ D 2 := by
    ext O
    constructor
    · rintro ⟨O', ⟨a, rfl⟩, rfl⟩
      rw [hproj_eq a]
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨nOrbit LΔ D a, ⟨a, rfl⟩, hproj_eq a⟩
  rw [← himg]
  exact ⟨hfinΔ.image proj, Set.ncard_image_le hfinΔ⟩

/-! Refutations of Proposition 17 (claim_9) and Proposition 24 (claim_11) as printed -/

/-- A finite relational language with a single binary relation symbol. -/
def oneOrdLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => Unit
    | _ => Empty

/-- Structure on Unit interpreting the single binary relation as the strict empty order. -/
def oneOrdStruct : oneOrdLang.Structure Unit where
  funMap {n} f := f.elim
  RelMap {n} R _ :=
    match n, R with
    | 2, () => False

theorem oneOrdLang_finRel : HasFiniteRelSignature oneOrdLang := by
  refine ⟨fun _ => ⟨fun f => f.elim⟩, ?_⟩
  haveI : Subsingleton (Σ r : ℕ, oneOrdLang.Relations r) := by
    refine ⟨fun a b => ?_⟩
    rcases a with ⟨ra, Ra⟩
    rcases b with ⟨rb, Rb⟩
    match ra, Ra, rb, Rb with
    | 2, (), 2, () => rfl
  exact Finite.of_subsingleton

theorem oneOrdStruct_reduct :
    @IsReduct oneOrdLang oneOrdLang Unit oneOrdStruct oneOrdStruct := by
  letI : oneOrdLang.Structure Unit := oneOrdStruct
  intro r R
  refine ⟨FirstOrder.Language.BoundedFormula.falsum, fun t => ?_⟩
  match r, R with
  | 2, () =>
    change False ↔ False
    exact Iff.rfl

theorem oneOrdStruct_ordered : @IsOrdered oneOrdLang Unit oneOrdStruct := by
  letI : oneOrdLang.Structure Unit := oneOrdStruct
  refine ⟨(() : oneOrdLang.Relations 2), Or.inl ?_⟩
  change IsStrictTotalOrder Unit (fun _ _ : Unit => False)
  have h : (fun _ _ : Unit => False) = (fun x y : Unit => x < y) := by
    funext x y
    simp
  rw [h]
  exact inferInstance

theorem oneOrdStruct_homogeneous :
    @IsHomogeneousC oneOrdLang (fun r _ => oneOrdLang_finRel.1 r) Unit oneOrdStruct := by
  letI : oneOrdLang.Structure Unit := oneOrdStruct
  intro A B hA hB e
  refine ⟨FirstOrder.Language.Equiv.refl oneOrdLang Unit, fun x => ?_⟩
  exact Subsingleton.elim _ _

theorem oneOrdStruct_ramsey :
    @IsRamsey oneOrdLang oneOrdLang_finRel.1 Unit oneOrdStruct := by
  letI : oneOrdLang.Structure Unit := oneOrdStruct
  intro k hk H P
  refine ⟨H, fun χ => ⟨H, ⟨Finset.Subset.rfl, ⟨FirstOrder.Language.Equiv.refl _ _⟩⟩, ?_⟩⟩
  by_cases hne : Nonempty {P' : Finset Unit // IsCopyIn oneOrdLang_finRel.1 P P' H}
  · obtain ⟨P₀⟩ := hne
    refine ⟨χ P₀, fun P' _ => ?_⟩
    have hval : P'.val = P₀.val := by
      rcases P'.property.2 with ⟨e'⟩
      rcases P₀.property.2 with ⟨e₀⟩
      ext u
      constructor
      · intro hu
        have y : relSubstructure oneOrdLang_finRel.1 P := e'.symm ⟨u, hu⟩
        have z : relSubstructure oneOrdLang_finRel.1 P₀.val := e₀ y
        have hz : z.1 = u := Subsingleton.elim _ _
        rw [← hz]
        exact z.2
      · intro hu
        have y : relSubstructure oneOrdLang_finRel.1 P := e₀.symm ⟨u, hu⟩
        have z : relSubstructure oneOrdLang_finRel.1 P'.val := e' y
        have hz : z.1 = u := Subsingleton.elim _ _
        rw [← hz]
        exact z.2
    have hEq : P' = P₀ := Subtype.ext hval
    rw [hEq]
  · refine ⟨⟨0, by omega⟩, fun P' _ => (hne ⟨P'⟩).elim⟩

theorem refute_claim_9 : ¬ claim_9 := by
  intro hclaim
  letI : oneOrdLang.Structure Unit := oneOrdStruct
  have h := hclaim oneOrdLang oneOrdLang oneOrdLang_finRel oneOrdLang_finRel Unit
    oneOrdStruct_reduct oneOrdStruct_ordered oneOrdStruct_homogeneous oneOrdStruct_ramsey
  have hclosed : IsClosedMonoid (EndSet oneOrdLang Unit) := prove_claim_15 oneOrdLang Unit
  obtain ⟨N, hmin, hsub⟩ := h.2 (EndSet oneOrdLang Unit) hclosed Set.Subset.rfl
  exact hmin.2.2.1.2 hsub

theorem refute_claim_11 : ¬ claim_11 := by
  intro hclaim
  letI : oneOrdLang.Structure Unit := oneOrdStruct
  have h := hclaim oneOrdLang oneOrdLang oneOrdLang_finRel oneOrdLang_finRel Unit
    oneOrdStruct_reduct oneOrdStruct_ordered oneOrdStruct_homogeneous oneOrdStruct_ramsey
  have hclosed : IsClosedClone (PolSet oneOrdLang Unit) := prove_claim_21.1 oneOrdLang Unit
  obtain ⟨Dclone, hmin, hsub⟩ :=
    h.2 (PolSet oneOrdLang Unit) hclosed (fun _ _ => Set.Subset.rfl)
  exact hmin.2.2.1.2 hsub

end Audit.A3422
