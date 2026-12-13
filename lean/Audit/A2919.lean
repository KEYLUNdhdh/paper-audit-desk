import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

set_option autoImplicit false

namespace Audit.A2919

open CategoryTheory Limits

universe u

/-- Category of right A-modules, represented as left Aᵐᵒᵖ-modules. -/
abbrev ModA (A : Type u) [Ring A] := ModuleCat.{u} Aᵐᵒᵖ

/-- Regular right A-module A_A. -/
abbrev regMod (A : Type u) [Ring A] : ModA A := ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ

/-- M is isomorphic to a direct summand of N. -/
def IsDirectSummand {A : Type u} [Ring A] (M N : ModA A) : Prop :=
  ∃ (i : M ⟶ N) (p : N ⟶ M), i ≫ p = 𝟙 M

/-- Add(T): modules isomorphic to a direct summand of an arbitrary direct sum of copies of T. -/
def InAdd {A : Type u} [Ring A] (T M : ModA A) : Prop :=
  ∃ (I : Type u), IsDirectSummand M (∐ fun _ : I => T)

/-- Gen(T): epimorphic images of modules in Add(T). -/
def InGen {A : Type u} [Ring A] (T M : ModA A) : Prop :=
  ∃ (X : ModA A), InAdd T X ∧ ∃ (f : X ⟶ M), Epi f

/-- Pres(T): modules admitting an Add(T)-presentation T₁ → T₀ → M → 0. -/
def InPres {A : Type u} [Ring A] (T M : ModA A) : Prop :=
  ∃ (T₁ T₀ : ModA A) (f : T₁ ⟶ T₀) (g : T₀ ⟶ M) (hfg : f ≫ g = 0),
    InAdd T T₁ ∧ InAdd T T₀ ∧ (ShortComplex.mk f g hfg).Exact ∧ Epi g

/-- Closure of a class C under submodules (monomorphic preimages). -/
def InSubmodules {A : Type u} [Ring A] (C : ModA A → Prop) (M : ModA A) : Prop :=
  ∃ (N : ModA A) (f : M ⟶ N), C N ∧ Mono f

/-- T^∘: modules N with Hom_A(T, N) = 0. -/
def InRightHomOrth {A : Type u} [Ring A] (T N : ModA A) : Prop :=
  ∀ (f : T ⟶ N), f = 0

/-- C^∘: modules N with Hom_A(M, N) = 0 for all M in C. -/
def InClassRightOrth {A : Type u} [Ring A] (C : ModA A → Prop) (N : ModA A) : Prop :=
  ∀ (M : ModA A), C M → ∀ (f : M ⟶ N), f = 0

/-- ^∘C: modules M with Hom_A(M, N) = 0 for all N in C. -/
def InClassLeftOrth {A : Type u} [Ring A] (C : ModA A → Prop) (M : ModA A) : Prop :=
  ∀ (N : ModA A), C N → ∀ (f : M ⟶ N), f = 0

/-- T^{⊥₁}: modules N with Ext^1_A(T, N) = 0. -/
def InPerpOne {A : Type u} [Ring A] (T N : ModA A) : Prop :=
  ∀ (e : Abelian.Ext.{u} T N 1), e = 0

/-- Torsion pair (T, F) in Mod(A). -/
def IsTorsionPair {A : Type u} [Ring A] (T F : ModA A → Prop) : Prop :=
  (∀ M, T M ↔ InClassLeftOrth F M) ∧ (∀ N, F N ↔ InClassRightOrth T N)

/-- Torsion class in Mod(A). -/
def IsTorsionClass {A : Type u} [Ring A] (T : ModA A → Prop) : Prop :=
  ∃ (F : ModA A → Prop), IsTorsionPair T F

/-- M is Ext-projective in a class T: M ∈ T and Ext^1_A(M, T) = 0. -/
def IsExtProjectiveIn {A : Type u} [Ring A] (M : ModA A) (T : ModA A → Prop) : Prop :=
  T M ∧ ∀ (N : ModA A), T N → InPerpOne M N

/-- Tilting module: Gen(T) = T^{⊥₁}. -/
def IsTilting {A : Type u} [Ring A] (T : ModA A) : Prop :=
  ∀ (M : ModA A), InGen T M ↔ InPerpOne T M

/-- Partial tilting module: T^{⊥₁} is a torsion class and T ∈ T^{⊥₁}. -/
def IsPartialTilting {A : Type u} [Ring A] (T : ModA A) : Prop :=
  IsTorsionClass (InPerpOne T) ∧ InPerpOne T T

/-- *-module: Gen(T) = Pres(T) and Hom_A(T, -) is exact on short exact sequences in Gen(T). -/
def IsStarModule {A : Type u} [Ring A] (T : ModA A) : Prop :=
  (∀ M, InGen T M ↔ InPres T M) ∧
    ∀ (S : ShortComplex (ModA A)), S.ShortExact →
      InGen T S.X₁ → InGen T S.X₂ → InGen T S.X₃ →
      ∀ (f : T ⟶ S.X₃), ∃ (g : T ⟶ S.X₂), g ≫ S.g = f

/-- Quasitilting module: *-module such that Gen(T) is a torsion class. -/
def IsQuasitilting {A : Type u} [Ring A] (T : ModA A) : Prop :=
  IsStarModule T ∧ IsTorsionClass (InGen T)

/-- Finendo module: finitely generated over its endomorphism ring End_A(T). -/
def IsFinendo {A : Type u} [Ring A] (T : ModA A) : Prop :=
  Module.Finite (Module.End Aᵐᵒᵖ T) T

/-- Annihilator two-sided ideal Ann(T) in A. -/
def annIdeal {A : Type u} [Ring A] (T : ModA A) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {a : A | ∀ t : T, MulOpposite.op a • t = 0}
    (fun t => by simp)
    (fun {x y} hx hy t => by simp [MulOpposite.op_add, add_smul, hx t, hy t])
    (fun {x} hx t => by simp [MulOpposite.op_neg, neg_smul, hx t])
    (fun {x y} hy t => by
      have : MulOpposite.op (x * y) • t = MulOpposite.op y • (MulOpposite.op x • t) := by
        rw [MulOpposite.op_mul, mul_smul]
      rw [this, hy])
    (fun {x y} hx t => by
      have : MulOpposite.op (x * y) • t = MulOpposite.op y • (MulOpposite.op x • t) := by
        rw [MulOpposite.op_mul, mul_smul]
      rw [this, hx, smul_zero])

/-- Quotient ring A / Ann(T). -/
abbrev QuotAnn {A : Type u} [Ring A] (T : ModA A) := (annIdeal T).ringCon.Quotient

/-- Ring hom from A / Ann(T) to (AddMonoid.End T)ᵐᵒᵖ. -/
def quotAnnToEndOp {A : Type u} [Ring A] (T : ModA A) :
    QuotAnn T →+* (AddMonoid.End T)ᵐᵒᵖ :=
  RingCon.lift (annIdeal T).ringCon
    { toFun := fun a => MulOpposite.op (Module.toAddMonoidEnd Aᵐᵒᵖ T (MulOpposite.op a))
      map_one' := by simp
      map_mul' := fun x y => by simp [MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun x y => by simp [MulOpposite.op_add] }
    (fun {x y} hxy => by
      have hsub : x - y ∈ annIdeal T := ((annIdeal T).rel_iff x y).1 hxy
      change MulOpposite.op (Module.toAddMonoidEnd Aᵐᵒᵖ T (MulOpposite.op x)) =
        MulOpposite.op (Module.toAddMonoidEnd Aᵐᵒᵖ T (MulOpposite.op y))
      congr 1
      ext t
      have h0 : MulOpposite.op (x - y) • t = 0 := by simpa using hsub t
      rw [MulOpposite.op_sub, sub_smul, sub_eq_zero] at h0
      exact h0)

def modOverQuotModule {A : Type u} [Ring A] (T : ModA A) :
    Module (QuotAnn T)ᵐᵒᵖ T :=
  Module.compHom (R := AddMonoid.End T) T
    { toFun := fun q => MulOpposite.unop (quotAnnToEndOp T (MulOpposite.unop q))
      map_one' := by simp
      map_mul' := fun x y => by
        change MulOpposite.unop (quotAnnToEndOp T (MulOpposite.unop y * MulOpposite.unop x)) = _
        rw [map_mul, MulOpposite.unop_mul]
      map_zero' := by simp
      map_add' := fun x y => by simp }

abbrev modOverQuot {A : Type u} [Ring A] (T : ModA A) : ModA (QuotAnn T) :=
  @ModuleCat.of (QuotAnn T)ᵐᵒᵖ _ T _ (modOverQuotModule T)

/-- Faithful A-module: Ann(T) = 0. -/
def IsFaithful {A : Type u} [Ring A] (T : ModA A) : Prop :=
  annIdeal T = ⊥

/-- Sincere A-module: Hom_A(P, T) ≠ 0 for all nonzero projective P. -/
def IsSincere {A : Type u} [Ring A] (T : ModA A) : Prop :=
  ∀ (P : ModA A), Projective P → ¬ IsZero P → ∃ (f : P ⟶ T), f ≠ 0

/-- Projective dimension at most 1. -/
def HasProjDimLeOne {A : Type u} [Ring A] (T : ModA A) : Prop :=
  ∃ (P₁ P₀ : ModA A) (f : P₁ ⟶ P₀) (g : P₀ ⟶ T) (hfg : f ≫ g = 0),
    Projective P₁ ∧ Projective P₀ ∧ (ShortComplex.mk f g hfg).ShortExact

/-- Left C-approximation φ : M → B. -/
def IsLeftApprox {A : Type u} [Ring A] (C : ModA A → Prop) {M B : ModA A} (φ : M ⟶ B) : Prop :=
  C B ∧ ∀ (X : ModA A), C X → ∀ (f : M ⟶ X), ∃ (g : B ⟶ X), φ ≫ g = f

/-- Special T-preenvelope of M: SES 0 → M → B → C → 0 with B ∈ T and Ext^1(C, T) = 0. -/
def HasSpecialPreenvelope {A : Type u} [Ring A] (T : ModA A → Prop) (M : ModA A) : Prop :=
  ∃ (B C : ModA A) (φ : M ⟶ B) (π : B ⟶ C) (h : φ ≫ π = 0),
    (ShortComplex.mk φ π h).ShortExact ∧ T B ∧ ∀ (X : ModA A), T X → InPerpOne C X

/-- D_σ: modules X such that Hom_A(σ, X) is surjective. -/
def InDSigma {A : Type u} [Ring A] {P₁ P₀ : ModA A} (σ : P₁ ⟶ P₀) (X : ModA A) : Prop :=
  ∀ (f : P₁ ⟶ X), ∃ (g : P₀ ⟶ X), σ ≫ g = f

/-- Projective presentation σ : P_{-1} → P_0 of T. -/
def IsProjPres {A : Type u} [Ring A] {P₁ P₀ : ModA A} (σ : P₁ ⟶ P₀) (T : ModA A) : Prop :=
  Projective P₁ ∧ Projective P₀ ∧
    ∃ (p : P₀ ⟶ T) (h : σ ≫ p = 0), (ShortComplex.mk σ p h).Exact ∧ Epi p

/-- Partial silting module with respect to projective presentation σ. -/
def IsPartialSiltingWrt {A : Type u} [Ring A] (T : ModA A) {P₁ P₀ : ModA A} (σ : P₁ ⟶ P₀) : Prop :=
  IsProjPres σ T ∧ IsTorsionClass (InDSigma σ) ∧ InDSigma σ T

/-- Silting module with respect to projective presentation σ. -/
def IsSiltingWrt {A : Type u} [Ring A] (T : ModA A) {P₁ P₀ : ModA A} (σ : P₁ ⟶ P₀) : Prop :=
  IsProjPres σ T ∧ ∀ (M : ModA A), InGen T M ↔ InDSigma σ M

/-- Partial silting module. -/
def IsPartialSilting {A : Type u} [Ring A] (T : ModA A) : Prop :=
  ∃ (P₁ P₀ : ModA A) (σ : P₁ ⟶ P₀), IsPartialSiltingWrt T σ

/-- Silting module. -/
def IsSilting {A : Type u} [Ring A] (T : ModA A) : Prop :=
  ∃ (P₁ P₀ : ModA A) (σ : P₁ ⟶ P₀), IsSiltingWrt T σ

-- Helper lemmas for basic module and homological constructions

lemma inAdd_self {A : Type u} [Ring A] (T : ModA A) : InAdd T T := by
  refine ⟨PUnit, Sigma.ι (fun _ : PUnit => T) PUnit.unit, Sigma.desc (fun _ => 𝟙 T), ?_⟩
  simp

lemma inAdd_coprod {A : Type u} [Ring A] (T : ModA A) (I : Type u) :
    InAdd T (∐ fun _ : I => T) :=
  ⟨I, 𝟙 _, 𝟙 _, by simp⟩

lemma inAdd_of_isDirectSummand {A : Type u} [Ring A] {T M N : ModA A}
    (hMN : IsDirectSummand M N) (hN : InAdd T N) : InAdd T M := by
  rcases hMN with ⟨i₁, p₁, h₁⟩
  rcases hN with ⟨I, i₂, p₂, h₂⟩
  exact ⟨I, i₁ ≫ i₂, p₂ ≫ p₁, by rw [Category.assoc, reassoc_of% h₂, h₁]⟩

lemma inAdd_of_iso {A : Type u} [Ring A] {T M N : ModA A} (e : M ≅ N) (hN : InAdd T N) :
    InAdd T M :=
  inAdd_of_isDirectSummand ⟨e.hom, e.inv, e.hom_inv_id⟩ hN

lemma inAdd_coprod_family {A : Type u} [Ring A] {T : ModA A} {J : Type u}
    (X : J → ModA A) (hX : ∀ j, InAdd T (X j)) :
    InAdd T (∐ X) := by
  choose I i p hip using hX
  refine ⟨Σ j : J, I j, ?_, ?_, ?_⟩
  · exact Sigma.desc fun j => i j ≫ Sigma.desc fun k => Sigma.ι (fun _ : Σ j, I j => T) ⟨j, k⟩
  · exact Sigma.desc fun ⟨j, k⟩ => Sigma.ι (fun _ : I j => T) k ≫ p j ≫ Sigma.ι X j
  · apply Sigma.hom_ext
    intro j
    simp only [colimit.ι_desc_assoc, Cofan.mk_pt, Cofan.mk_ι_app, Category.comp_id]
    have h1 : (Sigma.desc fun k : I j => Sigma.ι (fun _ : Σ j, I j => T) ⟨j, k⟩) ≫
        (Sigma.desc fun jk : Σ j, I j => Sigma.ι (fun _ : I jk.1 => T) jk.2 ≫ p jk.1 ≫ Sigma.ι X jk.1) =
        p j ≫ Sigma.ι X j := by
      apply Sigma.hom_ext
      intro k
      simp
    rw [Category.assoc, h1, reassoc_of% (hip j)]

lemma inAdd_biprod {A : Type u} [Ring A] {T M N : ModA A}
    (hM : InAdd T M) (hN : InAdd T N) : InAdd T (M ⊞ N) := by
  rcases hM with ⟨I₁, i₁, p₁, h₁⟩
  rcases hN with ⟨I₂, i₂, p₂, h₂⟩
  refine ⟨I₁ ⊕ I₂, ?_, ?_, ?_⟩
  · exact biprod.desc
      (i₁ ≫ Sigma.desc fun x => Sigma.ι (fun _ : I₁ ⊕ I₂ => T) (Sum.inl x))
      (i₂ ≫ Sigma.desc fun y => Sigma.ι (fun _ : I₁ ⊕ I₂ => T) (Sum.inr y))
  · exact Sigma.desc fun s => match s with
      | Sum.inl x => Sigma.ι (fun _ : I₁ => T) x ≫ p₁ ≫ biprod.inl
      | Sum.inr y => Sigma.ι (fun _ : I₂ => T) y ≫ p₂ ≫ biprod.inr
  · apply biprod.hom_ext'
    · simp only [biprod.inl_desc_assoc, Category.comp_id]
      have hL : (Sigma.desc fun x : I₁ => Sigma.ι (fun _ : I₁ ⊕ I₂ => T) (Sum.inl x)) ≫
          Sigma.desc (fun s : I₁ ⊕ I₂ => match s with
            | Sum.inl x => Sigma.ι (fun _ : I₁ => T) x ≫ p₁ ≫ biprod.inl
            | Sum.inr y => Sigma.ι (fun _ : I₂ => T) y ≫ p₂ ≫ biprod.inr) =
          p₁ ≫ biprod.inl := by
        apply Sigma.hom_ext; intro x; simp
      rw [Category.assoc, hL, reassoc_of% h₁]
    · simp only [biprod.inr_desc_assoc, Category.comp_id]
      have hR : (Sigma.desc fun y : I₂ => Sigma.ι (fun _ : I₁ ⊕ I₂ => T) (Sum.inr y)) ≫
          Sigma.desc (fun s : I₁ ⊕ I₂ => match s with
            | Sum.inl x => Sigma.ι (fun _ : I₁ => T) x ≫ p₁ ≫ biprod.inl
            | Sum.inr y => Sigma.ι (fun _ : I₂ => T) y ≫ p₂ ≫ biprod.inr) =
          p₂ ≫ biprod.inr := by
        apply Sigma.hom_ext; intro y; simp
      rw [Category.assoc, hR, reassoc_of% h₂]

lemma inGen_iff_exists_coprod {A : Type u} [Ring A] (T M : ModA A) :
    InGen T M ↔ ∃ (I : Type u) (f : (∐ fun _ : I => T) ⟶ M), Epi f := by
  constructor
  · rintro ⟨X, ⟨I, i, p, hip⟩, f, hf⟩
    have hp : Epi p := epi_of_epi_fac hip
    exact ⟨I, p ≫ f, epi_comp p f⟩
  · rintro ⟨I, f, hf⟩
    exact ⟨∐ fun _ : I => T, inAdd_coprod T I, f, hf⟩

lemma inGen_self {A : Type u} [Ring A] (T : ModA A) : InGen T T :=
  ⟨T, inAdd_self T, 𝟙 T, inferInstance⟩

lemma inGen_of_inAdd {A : Type u} [Ring A] {T M : ModA A} (h : InAdd T M) : InGen T M :=
  ⟨M, h, 𝟙 M, inferInstance⟩

lemma inGen_of_epi {A : Type u} [Ring A] {T M N : ModA A}
    (hM : InGen T M) (f : M ⟶ N) [Epi f] : InGen T N := by
  rcases (inGen_iff_exists_coprod T M).1 hM with ⟨I, g, hg⟩
  exact (inGen_iff_exists_coprod T N).2 ⟨I, g ≫ f, epi_comp g f⟩

lemma inGen_of_iso {A : Type u} [Ring A] {T M N : ModA A}
    (e : M ≅ N) (hM : InGen T M) : InGen T N :=
  inGen_of_epi hM e.hom

lemma inGen_iff_universal_epi {A : Type u} [Ring A] (T M : ModA A) :
    InGen T M ↔ Epi (Sigma.desc (fun f : T ⟶ M => f)) := by
  rw [inGen_iff_exists_coprod]
  constructor
  · rintro ⟨I, g, hg⟩
    have hfac : Sigma.desc (fun i : I => Sigma.ι (fun _ : T ⟶ M => T) (Sigma.ι (fun _ : I => T) i ≫ g)) ≫
        Sigma.desc (fun f : T ⟶ M => f) = g := by
      apply Sigma.hom_ext
      intro i
      simp
    exact epi_of_epi_fac hfac
  · intro h
    exact ⟨T ⟶ M, Sigma.desc (fun f : T ⟶ M => f), h⟩

lemma inGen_coprod {A : Type u} [Ring A] {T : ModA A} {J : Type u}
    (X : J → ModA A) (hX : ∀ j, InGen T (X j)) : InGen T (∐ X) := by
  have h' : ∀ j, ∃ (I : Type u) (f : (∐ fun _ : I => T) ⟶ X j), Epi f :=
    fun j => (inGen_iff_exists_coprod T (X j)).1 (hX j)
  choose I f hf using h'
  rw [inGen_iff_exists_coprod]
  refine ⟨Σ j : J, I j, Sigma.desc fun ⟨j, i⟩ => Sigma.ι (fun _ : I j => T) i ≫ f j ≫ Sigma.ι X j, ?_⟩
  rw [Preadditive.epi_iff_cancel_zero]
  intro Z g hg
  apply Sigma.hom_ext
  intro j
  rw [Limits.comp_zero, ← cancel_epi (f j), Limits.comp_zero]
  apply Sigma.hom_ext
  intro i
  have := congrArg (fun h => Sigma.ι (fun _ : Σ j, I j => T) ⟨j, i⟩ ≫ h) hg
  simpa using this

/-- Claim 1: Lemma 2.3. -/
def claim_1 : Prop :=
  ∀ (A : Type u) [Ring A] (T : ModA A),
    (∀ M, InGen T M → InPerpOne T M) →
    IsTorsionPair (InGen T) (InRightHomOrth T)

theorem prove_claim_1 : claim_1 := by
  intro A _ T hgen
  constructor
  · intro M
    constructor
    · intro hM N hN f
      rcases (inGen_iff_exists_coprod T M).1 hM with ⟨I, p, hp⟩
      rw [← cancel_epi p, Limits.comp_zero]
      apply Sigma.hom_ext
      intro i
      exact hN _
    · intro hM
      let u : (∐ fun _ : T ⟶ M => T) ⟶ M := Sigma.desc fun f => f
      let τ : Submodule Aᵐᵒᵖ M := LinearMap.range u.hom
      let τM : ModA A := ModuleCat.of Aᵐᵒᵖ τ
      let Q : ModA A := ModuleCat.of Aᵐᵒᵖ (M ⧸ τ)
      let ι : τM ⟶ M := ModuleCat.ofHom τ.subtype
      let π : M ⟶ Q := ModuleCat.ofHom τ.mkQ
      have hιπ : ι ≫ π = 0 := by
        ext x
        exact (Submodule.Quotient.mk_eq_zero τ).2 x.2
      let S : ShortComplex (ModA A) := ShortComplex.mk ι π hιπ
      have hS : S.ShortExact := {
        exact := by
          rw [ShortComplex.moduleCat_exact_iff]
          intro x hx
          have hmem : x ∈ τ := (Submodule.Quotient.mk_eq_zero τ).1 hx
          exact ⟨⟨x, hmem⟩, rfl⟩
        mono_f := (ModuleCat.mono_iff_injective ι).2 Subtype.val_injective
        epi_g := (ModuleCat.epi_iff_surjective π).2 (Submodule.mkQ_surjective τ) }
      have hτ_gen : InGen T τM := by
        rw [inGen_iff_exists_coprod]
        refine ⟨T ⟶ M, ModuleCat.ofHom (u.hom.rangeRestrict), ?_⟩
        rw [ModuleCat.epi_iff_surjective]
        exact LinearMap.surjective_rangeRestrict u.hom
      have hτ_perp : InPerpOne T τM := hgen τM hτ_gen
      have hQ_orth : InRightHomOrth T Q := by
        intro g
        have h0 : (Abelian.Ext.mk₀ g).comp hS.extClass (zero_add 1) = 0 := hτ_perp _
        obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ (X := T) hS (Abelian.Ext.mk₀ g) (zero_add 1) h0
        obtain ⟨f, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x₂
        have hfg : f ≫ π = g := by
          have h1 : Abelian.Ext.mk₀ (f ≫ π) = Abelian.Ext.mk₀ g := by
            simpa [Abelian.Ext.mk₀_comp_mk₀] using hx₂
          exact Abelian.Ext.homEquiv₀.symm.injective h1
        rw [← hfg]
        ext t
        have hmem : f t ∈ τ := by
          refine ⟨Sigma.ι (fun _ : T ⟶ M => T) f t, ?_⟩
          have hu : Sigma.ι (fun _ : T ⟶ M => T) f ≫ u = f := by simp [u]
          exact congrArg (fun h : T ⟶ M => h t) hu
        exact (Submodule.Quotient.mk_eq_zero τ).2 hmem
      have hπ0 : π = 0 := hM Q hQ_orth π
      rw [inGen_iff_universal_epi]
      rw [ModuleCat.epi_iff_surjective]
      intro m
      have hm0 : π m = 0 := congrArg (fun h : M ⟶ Q => h m) hπ0
      exact (Submodule.Quotient.mk_eq_zero τ).1 hm0
  · intro N
    constructor
    · intro hN M hM f
      rcases (inGen_iff_exists_coprod T M).1 hM with ⟨I, p, hp⟩
      rw [← cancel_epi p, Limits.comp_zero]
      apply Sigma.hom_ext
      intro i
      exact hN _
    · intro hN f
      exact hN T (inGen_self T) f

-- Explicit pushouts and pullbacks in ModA A

def pushoutRel {A : Type u} [Ring A] {K M P : ModA A} (a : K ⟶ M) (b : K ⟶ P) :
    Submodule Aᵐᵒᵖ (M × P) :=
  LinearMap.range (a.hom.prod (-b.hom))

def pushoutObj {A : Type u} [Ring A] {K M P : ModA A} (a : K ⟶ M) (b : K ⟶ P) : ModA A :=
  ModuleCat.of Aᵐᵒᵖ ((M × P) ⧸ pushoutRel a b)

def pushoutInl {A : Type u} [Ring A] {K M P : ModA A} (a : K ⟶ M) (b : K ⟶ P) :
    M ⟶ pushoutObj a b :=
  ModuleCat.ofHom ((pushoutRel a b).mkQ.comp (LinearMap.inl Aᵐᵒᵖ M P))

def pushoutInr {A : Type u} [Ring A] {K M P : ModA A} (a : K ⟶ M) (b : K ⟶ P) :
    P ⟶ pushoutObj a b :=
  ModuleCat.ofHom ((pushoutRel a b).mkQ.comp (LinearMap.inr Aᵐᵒᵖ M P))

lemma pushout_comm {A : Type u} [Ring A] {K M P : ModA A} (a : K ⟶ M) (b : K ⟶ P) :
    a ≫ pushoutInl a b = b ≫ pushoutInr a b := by
  ext k
  change (pushoutRel a b).mkQ (a k, 0) = (pushoutRel a b).mkQ (0, b k)
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨k, ?_⟩
  ext <;> simp

def pushoutDesc {A : Type u} [Ring A] {K M P X : ModA A} (a : K ⟶ M) (b : K ⟶ P)
    (u : M ⟶ X) (v : P ⟶ X) (h : a ≫ u = b ≫ v) : pushoutObj a b ⟶ X :=
  ModuleCat.ofHom <| (pushoutRel a b).liftQ (u.hom.coprod v.hom) (by
    rintro _ ⟨k, rfl⟩
    change u (a k) + v (-(b k)) = 0
    have hk : u (a k) = v (b k) := congrArg (fun f : K ⟶ X => f k) h
    rw [map_neg, hk, add_neg_cancel])

lemma pushoutInl_desc {A : Type u} [Ring A] {K M P X : ModA A} (a : K ⟶ M) (b : K ⟶ P)
    (u : M ⟶ X) (v : P ⟶ X) (h : a ≫ u = b ≫ v) :
    pushoutInl a b ≫ pushoutDesc a b u v h = u := by
  ext m
  change u m + v 0 = u m
  simp

lemma pushoutInr_desc {A : Type u} [Ring A] {K M P X : ModA A} (a : K ⟶ M) (b : K ⟶ P)
    (u : M ⟶ X) (v : P ⟶ X) (h : a ≫ u = b ≫ v) :
    pushoutInr a b ≫ pushoutDesc a b u v h = v := by
  ext p
  change u 0 + v p = v p
  simp

lemma pushoutInl_mono {A : Type u} [Ring A] {K M P : ModA A} (a : K ⟶ M) (b : K ⟶ P) [Mono b] :
    Mono (pushoutInl a b) := by
  rw [ModuleCat.mono_iff_injective]
  intro m₁ m₂ hm
  have hsub : (m₁ - m₂, (0 : P)) ∈ pushoutRel a b := by
    have : (pushoutRel a b).mkQ (m₁ - m₂, 0) = 0 := by
      have h1 : (pushoutRel a b).mkQ (m₁, 0) = (pushoutRel a b).mkQ (m₂, 0) := hm
      rw [← sub_eq_zero, ← map_sub] at h1
      simpa using h1
    exact (Submodule.Quotient.mk_eq_zero _).1 this
  rcases hsub with ⟨k, hk⟩
  have hbk : b k = 0 := by
    have h2 : -(b k) = 0 := congrArg Prod.snd hk
    exact neg_eq_zero.1 h2
  have hk0 : k = 0 := ((ModuleCat.mono_iff_injective b).1 inferInstance) (by simpa using hbk)
  have hm0 : m₁ - m₂ = 0 := by
    have h1 : a k = m₁ - m₂ := congrArg Prod.fst hk
    rw [hk0, map_zero] at h1
    exact h1.symm
  exact sub_eq_zero.1 hm0

lemma pushoutInr_epi {A : Type u} [Ring A] {K M P : ModA A} (a : K ⟶ M) (b : K ⟶ P) [Epi a] :
    Epi (pushoutInr a b) := by
  rw [ModuleCat.epi_iff_surjective]
  intro q
  obtain ⟨⟨m, p⟩, rfl⟩ := Submodule.mkQ_surjective (pushoutRel a b) q
  obtain ⟨k, hk⟩ := ((ModuleCat.epi_iff_surjective a).1 inferInstance) m
  refine ⟨p + b k, ?_⟩
  change (pushoutRel a b).mkQ (0, p + b k) = (pushoutRel a b).mkQ (m, p)
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨-k, ?_⟩
  ext
  · simp [hk]
  · simp

def pushoutCokerMap {A : Type u} [Ring A] {K M P T : ModA A} (a : K ⟶ M) (b : K ⟶ P)
    (g : P ⟶ T) (hbg : b ≫ g = 0) : pushoutObj a b ⟶ T :=
  pushoutDesc a b 0 g (by simp [hbg])

lemma pushoutInl_cokerMap {A : Type u} [Ring A] {K M P T : ModA A} (a : K ⟶ M) (b : K ⟶ P)
    (g : P ⟶ T) (hbg : b ≫ g = 0) :
    pushoutInl a b ≫ pushoutCokerMap a b g hbg = 0 :=
  pushoutInl_desc a b 0 g _

lemma pushoutInr_cokerMap {A : Type u} [Ring A] {K M P T : ModA A} (a : K ⟶ M) (b : K ⟶ P)
    (g : P ⟶ T) (hbg : b ≫ g = 0) :
    pushoutInr a b ≫ pushoutCokerMap a b g hbg = g :=
  pushoutInr_desc a b 0 g _

lemma pushoutCoker_epi {A : Type u} [Ring A] {K M P T : ModA A} (a : K ⟶ M) (b : K ⟶ P)
    (g : P ⟶ T) (hbg : b ≫ g = 0) [Epi g] :
    Epi (pushoutCokerMap a b g hbg) :=
  epi_of_epi_fac (pushoutInr_cokerMap a b g hbg)

lemma pushoutCoker_exact {A : Type u} [Ring A] {K M P T : ModA A} (a : K ⟶ M) (b : K ⟶ P)
    (g : P ⟶ T) (hbg : b ≫ g = 0) (hEx : (ShortComplex.mk b g hbg).Exact) :
    (ShortComplex.mk (pushoutInl a b) (pushoutCokerMap a b g hbg)
      (pushoutInl_cokerMap a b g hbg)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro q hq
  obtain ⟨⟨m, p⟩, rfl⟩ := Submodule.mkQ_surjective (pushoutRel a b) q
  have hgp : g p = 0 := by
    change (0 : M ⟶ T) m + g p = 0 at hq
    simpa using hq
  rw [ShortComplex.moduleCat_exact_iff] at hEx
  obtain ⟨k, hk⟩ := hEx p hgp
  refine ⟨m + a k, ?_⟩
  change (pushoutRel a b).mkQ (m + a k, 0) = (pushoutRel a b).mkQ (m, p)
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨k, ?_⟩
  ext
  · simp
  · simp [hk]

def pullbackSub {A : Type u} [Ring A] {X Y Z : ModA A} (a : X ⟶ Z) (b : Y ⟶ Z) :
    Submodule Aᵐᵒᵖ (X × Y) where
  carrier := {p | a p.1 = b p.2}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    change a (x.1 + y.1) = b (x.2 + y.2)
    rw [map_add, map_add, hx, hy]
  smul_mem' := fun r p hp => by
    change a (r • p.1) = b (r • p.2)
    rw [map_smul, map_smul, hp]

def pullbackObj {A : Type u} [Ring A] {X Y Z : ModA A} (a : X ⟶ Z) (b : Y ⟶ Z) : ModA A :=
  ModuleCat.of Aᵐᵒᵖ (pullbackSub a b)

def pullbackFst {A : Type u} [Ring A] {X Y Z : ModA A} (a : X ⟶ Z) (b : Y ⟶ Z) :
    pullbackObj a b ⟶ X :=
  ModuleCat.ofHom ((LinearMap.fst Aᵐᵒᵖ X Y).comp (pullbackSub a b).subtype)

def pullbackSnd {A : Type u} [Ring A] {X Y Z : ModA A} (a : X ⟶ Z) (b : Y ⟶ Z) :
    pullbackObj a b ⟶ Y :=
  ModuleCat.ofHom ((LinearMap.snd Aᵐᵒᵖ X Y).comp (pullbackSub a b).subtype)

lemma pullback_comm {A : Type u} [Ring A] {X Y Z : ModA A} (a : X ⟶ Z) (b : Y ⟶ Z) :
    pullbackFst a b ≫ a = pullbackSnd a b ≫ b := by
  ext p
  exact p.2

-- Ext^1 helpers

lemma ses_splits_of_inPerpOne {A : Type u} [Ring A] {S : ShortComplex (ModA A)}
    (hS : S.ShortExact) (h : InPerpOne S.X₃ S.X₁) :
    ∃ (s : S.X₃ ⟶ S.X₂), s ≫ S.g = 𝟙 S.X₃ := by
  have h0 : (Abelian.Ext.mk₀ (𝟙 S.X₃)).comp hS.extClass (zero_add 1) = 0 := h _
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ (X := S.X₃) hS
    (Abelian.Ext.mk₀ (𝟙 S.X₃)) (zero_add 1) h0
  obtain ⟨s, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x₂
  refine ⟨s, ?_⟩
  have h1 : Abelian.Ext.mk₀ (s ≫ S.g) = Abelian.Ext.mk₀ (𝟙 S.X₃) := by
    simpa [Abelian.Ext.mk₀_comp_mk₀] using hx₂
  exact Abelian.Ext.homEquiv₀.symm.injective h1

lemma ext1_eq_zero_of_ses_split' {A : Type u} [Ring A] {T M : ModA A}
    (hsplit : ∀ (N : ModA A) (f : M ⟶ N) (g : N ⟶ T) (hfg : f ≫ g = 0),
      (ShortComplex.mk f g hfg).ShortExact → ∃ (s : T ⟶ N), s ≫ g = 𝟙 T) :
    InPerpOne T M := by
  intro e
  let P : ModA A := Projective.over T
  let π : P ⟶ T := Projective.π T
  let K : ModA A := kernel π
  let ι : K ⟶ P := kernel.ι π
  let S₀ : ShortComplex (ModA A) := ShortComplex.mk ι π (kernel.condition π)
  have hS₀ : S₀.ShortExact := {
    exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π)
    mono_f := inferInstance
    epi_g := inferInstance }
  have heP : (Abelian.Ext.mk₀ π).comp e (zero_add 1) = 0 := Abelian.Ext.eq_zero_of_projective _
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS₀ M e heP (add_zero 1)
  obtain ⟨f, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x₁
  change hS₀.extClass.comp (Abelian.Ext.mk₀ f) (add_zero 1) = e at hx₁
  let N : ModA A := pushoutObj f ι
  let inl : M ⟶ N := pushoutInl f ι
  let inr : P ⟶ N := pushoutInr f ι
  let q : N ⟶ T := pushoutCokerMap f ι π (kernel.condition π)
  let S₁ : ShortComplex (ModA A) := ShortComplex.mk inl q (pushoutInl_cokerMap f ι π (kernel.condition π))
  have hS₁ : S₁.ShortExact := {
    exact := pushoutCoker_exact f ι π (kernel.condition π) hS₀.exact
    mono_f := pushoutInl_mono f ι
    epi_g := pushoutCoker_epi f ι π (kernel.condition π) }
  let φ : S₀ ⟶ S₁ := {
    τ₁ := f
    τ₂ := inr
    τ₃ := 𝟙 T
    comm₁₂ := pushout_comm f ι
    comm₂₃ := by simp [S₀, S₁, q, inr, pushoutInr_cokerMap] }
  have hnat : hS₀.extClass.comp (Abelian.Ext.mk₀ f) (add_zero 1) =
      (Abelian.Ext.mk₀ (𝟙 T)).comp hS₁.extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality hS₀ hS₁ φ
  obtain ⟨s, hs⟩ := hsplit N inl q (pushoutInl_cokerMap f ι π (kernel.condition π)) hS₁
  have hS₁0 : hS₁.extClass = 0 := by
    have hcomp := congrArg (fun u : T ⟶ T => (Abelian.Ext.mk₀ u).comp hS₁.extClass (zero_add 1)) hs.symm
    have hL : (Abelian.Ext.mk₀ (𝟙 T)).comp hS₁.extClass (zero_add 1) = hS₁.extClass := by simp
    have hR : (Abelian.Ext.mk₀ (s ≫ S₁.g)).comp hS₁.extClass (zero_add 1) = 0 := by
      rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc_of_second_deg_zero,
        ShortComplex.ShortExact.comp_extClass, Abelian.Ext.comp_zero]
    rw [← hL, hcomp, hR]
  rw [← hx₁, hnat, hS₁0, Abelian.Ext.comp_zero]

lemma inPerpOne_of_iso_left {A : Type u} [Ring A] {T₁ T₂ M : ModA A}
    (e : T₁ ≅ T₂) (h : InPerpOne T₁ M) : InPerpOne T₂ M := by
  apply ext1_eq_zero_of_ses_split'
  intro N f g hfg hS
  let S' : ShortComplex (ModA A) := ShortComplex.mk f (g ≫ e.inv) (by rw [reassoc_of% hfg, Limits.zero_comp])
  haveI := hS.epi_g
  have hS' : S'.ShortExact := {
    exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      have hgx : g x = 0 :=
        (ModuleCat.mono_iff_injective e.inv).1 inferInstance (by
          have : e.inv (g x) = 0 := hx
          simpa using this)
      exact (ShortComplex.moduleCat_exact_iff _).1 hS.exact x hgx
    mono_f := hS.mono_f
    epi_g := epi_comp g e.inv }
  obtain ⟨s, hs⟩ := ses_splits_of_inPerpOne hS' h
  refine ⟨e.inv ≫ s, ?_⟩
  have hs' : s ≫ g ≫ e.inv = 𝟙 T₁ := hs
  calc e.inv ≫ s ≫ g = e.inv ≫ (s ≫ g ≫ e.inv) ≫ e.hom := by simp [Category.assoc]
    _ = e.inv ≫ 𝟙 T₁ ≫ e.hom := by rw [hs']
    _ = 𝟙 T₂ := by simp

lemma inPerpOne_of_iso_right {A : Type u} [Ring A] {T M₁ M₂ : ModA A}
    (e : M₁ ≅ M₂) (h : InPerpOne T M₁) : InPerpOne T M₂ := by
  apply ext1_eq_zero_of_ses_split'
  intro N f g hfg hS
  let S' : ShortComplex (ModA A) := ShortComplex.mk (e.hom ≫ f) g (by rw [Category.assoc, hfg, Limits.comp_zero])
  haveI := hS.mono_f
  have hS' : S'.ShortExact := {
    exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      obtain ⟨m₂, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS.exact x hx
      refine ⟨e.inv m₂, ?_⟩
      change f (e.hom (e.inv m₂)) = f m₂
      have : e.hom (e.inv m₂) = m₂ := by
        have h2 := congrArg (fun h : M₂ ⟶ M₂ => h m₂) e.inv_hom_id
        simpa using h2
      rw [this]
    mono_f := mono_comp e.hom f
    epi_g := hS.epi_g }
  exact ses_splits_of_inPerpOne hS' h

lemma inPerpOne_of_isDirectSummand_left {A : Type u} [Ring A] {T₁ T₂ M : ModA A}
    (h12 : IsDirectSummand T₁ T₂) (h : InPerpOne T₂ M) : InPerpOne T₁ M := by
  rcases h12 with ⟨i, p, hip⟩
  intro e
  have h0 : (Abelian.Ext.mk₀ p).comp e (zero_add 1) = 0 := h _
  have h1 := congrArg (fun x => (Abelian.Ext.mk₀ i).comp x (zero_add 1)) h0
  rw [Abelian.Ext.mk₀_comp_mk₀_assoc, hip, Abelian.Ext.comp_zero] at h1
  simpa using h1

lemma inPerpOne_of_isDirectSummand_right {A : Type u} [Ring A] {T M₁ M₂ : ModA A}
    (h12 : IsDirectSummand M₁ M₂) (h : InPerpOne T M₂) : InPerpOne T M₁ := by
  rcases h12 with ⟨i, p, hip⟩
  intro e
  have h0 : e.comp (Abelian.Ext.mk₀ i) (add_zero 1) = 0 := h _
  have h1 := congrArg (fun x => x.comp (Abelian.Ext.mk₀ p) (add_zero 1)) h0
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, hip, Abelian.Ext.zero_comp] at h1
  simpa using h1

lemma inPerpOne_coprod_left {A : Type u} [Ring A] {T M : ModA A} (I : Type u)
    (h : InPerpOne T M) : InPerpOne (∐ fun _ : I => T) M := by
  apply ext1_eq_zero_of_ses_split'
  intro N f g hfg hS
  have hcomp : ∀ i : I, ∃ s_i : T ⟶ N, s_i ≫ g = Sigma.ι (fun _ : I => T) i := by
    intro i
    let ιi : T ⟶ (∐ fun _ : I => T) := Sigma.ι (fun _ : I => T) i
    let E : ModA A := pullbackObj ιi g
    let p₁ : E ⟶ T := pullbackFst ιi g
    let p₂ : E ⟶ N := pullbackSnd ιi g
    let j : M ⟶ E := ModuleCat.ofHom
      { toFun := fun m => ⟨(0, f m), by
          change ιi 0 = g (f m)
          rw [map_zero]
          exact (congrArg (fun h : M ⟶ (∐ fun _ : I => T) => h m) hfg).symm⟩
        map_add' := fun x y => by ext <;> simp
        map_smul' := fun r x => by ext <;> simp }
    have hjp : j ≫ p₁ = 0 := by ext m; rfl
    let Si : ShortComplex (ModA A) := ShortComplex.mk j p₁ hjp
    have hSi : Si.ShortExact := {
      exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        rintro ⟨⟨t, n⟩, htn⟩ ht0
        have ht : t = 0 := ht0
        have hgn : g n = 0 := by
          have : ιi t = g n := htn
          rw [ht, map_zero] at this
          exact this.symm
        obtain ⟨m, hm⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS.exact n hgn
        refine ⟨m, ?_⟩
        apply Subtype.ext
        ext
        · exact ht.symm
        · exact hm
      mono_f := by
        rw [ModuleCat.mono_iff_injective]
        intro m₁ m₂ hm
        have hf : f m₁ = f m₂ := congrArg (fun e : E => e.1.2) hm
        exact ((ModuleCat.mono_iff_injective f).1 hS.mono_f) hf
      epi_g := by
        rw [ModuleCat.epi_iff_surjective]
        intro t
        obtain ⟨n, hn⟩ := ((ModuleCat.epi_iff_surjective g).1 hS.epi_g) (ιi t)
        exact ⟨⟨(t, n), hn.symm⟩, rfl⟩ }
    obtain ⟨si, hsi⟩ := ses_splits_of_inPerpOne hSi h
    refine ⟨si ≫ p₂, ?_⟩
    have hsi' : si ≫ p₁ = 𝟙 T := hsi
    calc (si ≫ p₂) ≫ g = si ≫ (p₂ ≫ g) := Category.assoc _ _ _
      _ = si ≫ (p₁ ≫ ιi) := by rw [← pullback_comm ιi g]
      _ = (si ≫ p₁) ≫ ιi := (Category.assoc _ _ _).symm
      _ = ιi := by rw [hsi', Category.id_comp]
  choose s hs using hcomp
  refine ⟨Sigma.desc s, ?_⟩
  apply Sigma.hom_ext
  intro i
  simpa using hs i

lemma inPerpOne_inAdd_left {A : Type u} [Ring A] {T M N : ModA A}
    (hM : InAdd T M) (h : InPerpOne T N) : InPerpOne M N := by
  rcases hM with ⟨I, hI⟩
  exact inPerpOne_of_isDirectSummand_left hI (inPerpOne_coprod_left I h)

lemma inPerpOne_of_projective {A : Type u} [Ring A] (P M : ModA A) [Projective P] :
    InPerpOne P M :=
  fun e => Abelian.Ext.eq_zero_of_projective e

lemma inPerpOne_of_injective {A : Type u} [Ring A] (T E : ModA A) [Injective E] :
    InPerpOne T E :=
  fun e => Abelian.Ext.eq_zero_of_injective e

lemma projective_of_isDirectSummand {A : Type u} [Ring A] {P Q : ModA A}
    [Projective Q] (h : IsDirectSummand P Q) : Projective P := by
  rcases h with ⟨i, p, hip⟩
  exact { factors := fun {E X} f e he =>
    ⟨i ≫ Projective.factorThru (p ≫ f) e, by
      rw [Category.assoc, Projective.factorThru_comp, reassoc_of% hip]⟩ }

lemma projective_iff_inPerpOne_all {A : Type u} [Ring A] (P : ModA A) :
    Projective P ↔ ∀ M, InPerpOne P M := by
  constructor
  · intro _ M; exact inPerpOne_of_projective P M
  · intro h
    let Q := Projective.over P
    let π := Projective.π P
    let S : ShortComplex (ModA A) := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
    have hS : S.ShortExact := {
      exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π)
      mono_f := inferInstance
      epi_g := inferInstance }
    obtain ⟨s, hs⟩ := ses_splits_of_inPerpOne hS (h (kernel π))
    exact projective_of_isDirectSummand ⟨s, π, hs⟩

lemma inPerpOne_ext_left {A : Type u} [Ring A] {S : ShortComplex (ModA A)}
    (hS : S.ShortExact) {M : ModA A} (h1 : InPerpOne S.X₁ M) (h3 : InPerpOne S.X₃ M) :
    InPerpOne S.X₂ M := by
  intro e
  have h10 : (Abelian.Ext.mk₀ S.f).comp e (zero_add 1) = 0 := h1 _
  obtain ⟨x₃, hx₃⟩ := Abelian.Ext.contravariant_sequence_exact₂ hS M e h10
  rw [h3 x₃, Abelian.Ext.comp_zero] at hx₃
  exact hx₃.symm

lemma inPerpOne_ext_right {A : Type u} [Ring A] {S : ShortComplex (ModA A)}
    (hS : S.ShortExact) {T : ModA A} (h1 : InPerpOne T S.X₁) (h3 : InPerpOne T S.X₃) :
    InPerpOne T S.X₂ := by
  intro e
  have h30 : e.comp (Abelian.Ext.mk₀ S.g) (add_zero 1) = 0 := h3 _
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ (X := T) hS e h30
  rw [h1 x₁, Abelian.Ext.zero_comp] at hx₁
  exact hx₁.symm

lemma inPerpOne_of_ext2_dimshift {A : Type u} [Ring A] {T K P M E C : ModA A}
    [Projective P] [Injective E]
    {iK : K ⟶ P} {pT : P ⟶ T} {hKP : iK ≫ pT = 0}
    (hPT : (ShortComplex.mk iK pT hKP).ShortExact)
    {iM : M ⟶ E} {pC : E ⟶ C} {hME : iM ≫ pC = 0}
    (hEC : (ShortComplex.mk iM pC hME).ShortExact)
    (hTC : InPerpOne T C) :
    InPerpOne K M := by
  intro e
  have h0 : (hPT.extClass.comp e (show 1 + 1 = 2 by rfl)).comp (Abelian.Ext.mk₀ iM) (add_zero 2) = 0 :=
    Abelian.Ext.eq_zero_of_injective _
  obtain ⟨x₃, hx₃⟩ := Abelian.Ext.covariant_sequence_exact₁ (X := T) hEC
    (hPT.extClass.comp e (show 1 + 1 = 2 by rfl)) h0 (show 1 + 1 = 2 by rfl)
  rw [hTC x₃, Abelian.Ext.zero_comp] at hx₃
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hPT M e (show 1 + 1 = 2 by rfl) hx₃.symm
  rw [Abelian.Ext.eq_zero_of_projective x₂, Abelian.Ext.comp_zero] at hx₂
  exact hx₂.symm

lemma inPerpOne_iff_hom_surj_of_proj_ses {A : Type u} [Ring A] {P₁ P₀ T X : ModA A}
    [Projective P₀] (σ : P₁ ⟶ P₀) (p : P₀ ⟶ T) (h : σ ≫ p = 0)
    (hS : (ShortComplex.mk σ p h).ShortExact) :
    InPerpOne T X ↔ InDSigma σ X := by
  have hsub := Abelian.Ext.one_subsingleton_iff_of_projective (C := ModA A) X
    (ShortComplex.mk σ p h) hS inferInstance
  constructor
  · intro hT f
    haveI : Subsingleton (Abelian.Ext.{u} T X 1) := subsingleton_of_forall_eq 0 hT
    obtain ⟨x₀, hx₀⟩ := hsub.1 inferInstance (Abelian.Ext.mk₀ f)
    obtain ⟨g, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x₀
    refine ⟨g, ?_⟩
    have h1 : Abelian.Ext.mk₀ (σ ≫ g) = Abelian.Ext.mk₀ f := by
      simpa [Abelian.Ext.mk₀_comp_mk₀] using hx₀
    exact Abelian.Ext.homEquiv₀.symm.injective h1
  · intro hD
    have hsurj : Function.Surjective ((Abelian.Ext.mk₀ σ).precomp X (add_zero 0)) := by
      intro x
      obtain ⟨f, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x
      obtain ⟨g, hg⟩ := hD f
      refine ⟨Abelian.Ext.mk₀ g, ?_⟩
      simpa [Abelian.Ext.mk₀_comp_mk₀] using congrArg Abelian.Ext.mk₀ hg
    haveI := hsub.2 hsurj
    intro e
    exact Subsingleton.elim e 0

-- Torsion class closure properties and characterization

lemma isTorsionClass_closed_epi {A : Type u} [Ring A] {C : ModA A → Prop}
    (hC : IsTorsionClass C) {M N : ModA A} (hM : C M) (f : M ⟶ N) [Epi f] : C N := by
  rcases hC with ⟨F, hTF, hFT⟩
  rw [hTF]
  intro Y hY g
  rw [← cancel_epi f, Limits.comp_zero]
  exact (hTF M).1 hM Y hY (f ≫ g)

lemma isTorsionClass_closed_iso {A : Type u} [Ring A] {C : ModA A → Prop}
    (hC : IsTorsionClass C) {M N : ModA A} (hM : C M) (e : M ≅ N) : C N :=
  isTorsionClass_closed_epi hC hM e.hom

lemma isTorsionClass_closed_coprod {A : Type u} [Ring A] {C : ModA A → Prop}
    (hC : IsTorsionClass C) {I : Type u} (X : I → ModA A) (hX : ∀ i, C (X i)) :
    C (∐ X) := by
  rcases hC with ⟨F, hTF, hFT⟩
  rw [hTF]
  intro Y hY g
  apply Sigma.hom_ext
  intro i
  rw [Limits.comp_zero]
  exact (hTF (X i)).1 (hX i) Y hY (Sigma.ι X i ≫ g)

lemma isTorsionClass_closed_ext {A : Type u} [Ring A] {C : ModA A → Prop}
    (hC : IsTorsionClass C) {S : ShortComplex (ModA A)} (hS : S.ShortExact)
    (h1 : C S.X₁) (h3 : C S.X₃) : C S.X₂ := by
  rcases hC with ⟨F, hTF, hFT⟩
  rw [hTF]
  intro Y hY f
  have h10 : S.f ≫ f = 0 := (hTF S.X₁).1 h1 Y hY (S.f ≫ f)
  have hfac : ∃ g : S.X₃ ⟶ Y, S.g ≫ g = f := by
    have hker : LinearMap.ker S.g.hom ≤ LinearMap.ker f.hom := by
      rw [← hS.exact.moduleCat_range_eq_ker]
      rintro _ ⟨x, rfl⟩
      exact congrArg (fun h : S.X₁ ⟶ Y => h x) h10
    refine ⟨ModuleCat.ofHom ?_, ?_⟩
    · exact {
        toFun := fun z => f (Classical.choose ((ModuleCat.epi_iff_surjective S.g).1 hS.epi_g z))
        map_add' := fun z₁ z₂ => by
          have hz₁ := Classical.choose_spec ((ModuleCat.epi_iff_surjective S.g).1 hS.epi_g z₁)
          have hz₂ := Classical.choose_spec ((ModuleCat.epi_iff_surjective S.g).1 hS.epi_g z₂)
          have hz₁₂ := Classical.choose_spec ((ModuleCat.epi_iff_surjective S.g).1 hS.epi_g (z₁ + z₂))
          have hdiff : Classical.choose ((ModuleCat.epi_iff_surjective S.g).1 hS.epi_g (z₁ + z₂)) -
              (Classical.choose ((ModuleCat.epi_iff_surjective S.g).1 hS.epi_g z₁) +
               Classical.choose ((ModuleCat.epi_iff_surjective S.g).1 hS.epi_g z₂)) ∈ LinearMap.ker S.g.hom := by
            change S.g _ = 0
            simp [hz₁, hz₂, hz₁₂]
          have hf0 : f _ = 0 := hker hdiff
          simpa [sub_eq_zero] using hf0
        map_smul' := fun r z => by
          have hz := Classical.choose_spec ((ModuleCat.epi_iff_surjective S.g).1 hS.epi_g z)
          have hrz := Classical.choose_spec ((ModuleCat.epi_iff_surjective S.g).1 hS.epi_g (r • z))
          have hdiff : Classical.choose ((ModuleCat.epi_iff_surjective S.g).1 hS.epi_g (r • z)) -
              r • Classical.choose ((ModuleCat.epi_iff_surjective S.g).1 hS.epi_g z) ∈ LinearMap.ker S.g.hom := by
            change S.g _ = 0
            simp [hz, hrz]
          have hf0 : f _ = 0 := hker hdiff
          simpa [sub_eq_zero] using hf0 }
    · ext x
      have hx := Classical.choose_spec ((ModuleCat.epi_iff_surjective S.g).1 hS.epi_g (S.g x))
      have hdiff : Classical.choose ((ModuleCat.epi_iff_surjective S.g).1 hS.epi_g (S.g x)) - x ∈ LinearMap.ker S.g.hom := by
        change S.g _ = 0
        simp [hx]
      have hf0 : f _ = 0 := hker hdiff
      simpa [sub_eq_zero] using hf0
  rcases hfac with ⟨g, rfl⟩
  rw [(hTF S.X₃).1 h3 Y hY g, Limits.comp_zero]

lemma isTorsionClass_of_closed {A : Type u} [Ring A] {C : ModA A → Prop}
    (hepi : ∀ {M N : ModA A}, C M → ∀ (f : M ⟶ N), Epi f → C N)
    (hext : ∀ (S : ShortComplex (ModA A)), S.ShortExact → C S.X₁ → C S.X₃ → C S.X₂)
    (hcoprod : ∀ {I : Type u} (X : I → ModA A), (∀ i, C (X i)) → C (∐ X)) :
    IsTorsionClass C := by
  refine ⟨InClassRightOrth C, ?_, fun _ => Iff.rfl⟩
  intro M
  constructor
  · intro hM N hN f
    exact hN M hM f
  · intro hM
    let idx := { N : Submodule Aᵐᵒᵖ M // C (ModuleCat.of Aᵐᵒᵖ N) }
    let S_cop : ModA A := ∐ fun i : idx => ModuleCat.of Aᵐᵒᵖ i.1
    let u : S_cop ⟶ M := Sigma.desc fun i => ModuleCat.ofHom i.1.subtype
    let τ : Submodule Aᵐᵒᵖ M := LinearMap.range u.hom
    let τM : ModA A := ModuleCat.of Aᵐᵒᵖ τ
    let Q : ModA A := ModuleCat.of Aᵐᵒᵖ (M ⧸ τ)
    have hτC : C τM := by
      have hScop : C S_cop := hcoprod _ (fun i => i.2)
      refine hepi hScop (ModuleCat.ofHom u.hom.rangeRestrict) ?_
      rw [ModuleCat.epi_iff_surjective]
      exact LinearMap.surjective_rangeRestrict u.hom
    have hQ : InClassRightOrth C Q := by
      intro X hX f
      let imf : Submodule Aᵐᵒᵖ Q := LinearMap.range f.hom
      let pre : Submodule Aᵐᵒᵖ M := imf.comap τ.mkQ
      let preM : ModA A := ModuleCat.of Aᵐᵒᵖ pre
      let imfM : ModA A := ModuleCat.of Aᵐᵒᵖ imf
      have himfC : C imfM := by
        refine hepi hX (ModuleCat.ofHom f.hom.rangeRestrict) ?_
        rw [ModuleCat.epi_iff_surjective]
        exact LinearMap.surjective_rangeRestrict f.hom
      let j : τM ⟶ preM := ModuleCat.ofHom
        { toFun := fun x => ⟨x.1, by
            change τ.mkQ x.1 ∈ imf
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero τ).2 x.2]
            exact Submodule.zero_mem _⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let q : preM ⟶ imfM := ModuleCat.ofHom
        { toFun := fun x => ⟨τ.mkQ x.1, x.2⟩
          map_add' := fun _ _ => by ext; exact map_add _ _ _
          map_smul' := fun _ _ => by ext; exact map_smul _ _ _ }
      have hjq : j ≫ q = 0 := by
        ext x
        exact (Submodule.Quotient.mk_eq_zero τ).2 x.2
      have hSq : (ShortComplex.mk j q hjq).ShortExact := {
        exact := by
          rw [ShortComplex.moduleCat_exact_iff]
          intro x hx
          have hmem : x.1 ∈ τ := (Submodule.Quotient.mk_eq_zero τ).1 (congrArg Subtype.val hx)
          exact ⟨⟨x.1, hmem⟩, rfl⟩
        mono_f := (ModuleCat.mono_iff_injective j).2 (fun x y h => Subtype.ext (congrArg (fun z : preM => z.1) h))
        epi_g := by
          rw [ModuleCat.epi_iff_surjective]
          rintro ⟨y, hy⟩
          obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective τ y
          exact ⟨⟨m, hy⟩, rfl⟩ }
      have hpreC : C preM := hext _ hSq hτC himfC
      have hpre_le : pre ≤ τ := by
        intro m hm
        refine ⟨Sigma.ι (fun i : idx => ModuleCat.of Aᵐᵒᵖ i.1) ⟨pre, hpreC⟩ ⟨m, hm⟩, ?_⟩
        have hu : Sigma.ι (fun i : idx => ModuleCat.of Aᵐᵒᵖ i.1) ⟨pre, hpreC⟩ ≫ u =
            ModuleCat.ofHom pre.subtype := by simp [u]
        exact congrArg (fun h : preM ⟶ M => h ⟨m, hm⟩) hu
      ext x
      obtain ⟨m, hm⟩ := Submodule.mkQ_surjective τ (f x)
      have hm_pre : m ∈ pre := by
        change τ.mkQ m ∈ imf
        rw [hm]
        exact ⟨x, rfl⟩
      have hm_τ : m ∈ τ := hpre_le hm_pre
      rw [← hm]
      exact (Submodule.Quotient.mk_eq_zero τ).2 hm_τ
    have hπ0 : ModuleCat.ofHom τ.mkQ = (0 : M ⟶ Q) := hM Q hQ (ModuleCat.ofHom τ.mkQ)
    have hepi_iso : Epi (ModuleCat.ofHom τ.subtype : τM ⟶ M) := by
      rw [ModuleCat.epi_iff_surjective]
      intro m
      have hm0 : τ.mkQ m = 0 := congrArg (fun h : M ⟶ Q => h m) hπ0
      exact ⟨⟨m, (Submodule.Quotient.mk_eq_zero τ).1 hm0⟩, rfl⟩
    exact hepi hτC (ModuleCat.ofHom τ.subtype) hepi_iso

lemma regMod_projective {A : Type u} [Ring A] : Projective (regMod A) :=
  inferInstance

lemma epi_from_coprod_regMod {A : Type u} [Ring A] (M : ModA A) :
    ∃ (I : Type u) (f : (∐ fun _ : I => regMod A) ⟶ M), Epi f := by
  refine ⟨M, Sigma.desc fun m : M => ModuleCat.ofHom (LinearMap.toSpanSingleton Aᵐᵒᵖ M m), ?_⟩
  rw [ModuleCat.epi_iff_surjective]
  intro m
  refine ⟨Sigma.ι (fun _ : M => regMod A) m (1 : Aᵐᵒᵖ), ?_⟩
  have h1 : Sigma.ι (fun _ : M => regMod A) m ≫
      Sigma.desc (fun x : M => ModuleCat.ofHom (LinearMap.toSpanSingleton Aᵐᵒᵖ M x)) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton Aᵐᵒᵖ M m) := by simp
  have h2 := congrArg (fun f : regMod A ⟶ M => f (1 : Aᵐᵒᵖ)) h1
  simpa using h2

def homFromRegMod {A : Type u} [Ring A] {M : ModA A} (m : M) : regMod A ⟶ M :=
  ModuleCat.ofHom (X := regMod A) (Y := M)
    { toFun := fun (r : Aᵐᵒᵖ) => r • m
      map_add' := fun x y => add_smul x y m
      map_smul' := fun r x => mul_smul r x m }

lemma hom_regMod_of_elem {A : Type u} [Ring A] {M : ModA A} (m : M) :
    ∃ (f : regMod A ⟶ M), f (1 : Aᵐᵒᵖ) = m :=
  ⟨homFromRegMod m, one_smul _ m⟩

lemma inDSigma_eq_inPerpOne_of_mono {A : Type u} [Ring A] {P₁ P₀ T : ModA A}
    (σ : P₁ ⟶ P₀) [Mono σ] (hσ : IsProjPres σ T) (X : ModA A) :
    InDSigma σ X ↔ InPerpOne T X := by
  rcases hσ with ⟨hP₁, hP₀, p, h, hEx, hEpi⟩
  have := hP₀
  have hS : (ShortComplex.mk σ p h).ShortExact := ⟨hEx⟩
  exact (inPerpOne_iff_hom_surj_of_proj_ses σ p h hS).symm

-- Claim 3: Lemma and Definition 3.3 (Quasitilting equivalences)

def claim_3 : Prop :=
  ∀ (A : Type u) [Ring A] (T : ModA A),
    ((IsStarModule T ∧ IsTorsionClass (InGen T)) ↔
      ((∀ M, InPres T M ↔ InGen T M) ∧ IsExtProjectiveIn T (InGen T))) ∧
    (((∀ M, InPres T M ↔ InGen T M) ∧ IsExtProjectiveIn T (InGen T)) ↔
      (∀ M, InGen T M ↔ (InSubmodules (InGen T) M ∧ InPerpOne T M)))

lemma inPres_le_inGen {A : Type u} [Ring A] {T M : ModA A} (h : InPres T M) : InGen T M := by
  rcases h with ⟨T₁, T₀, f, g, hfg, hT₁, hT₀, hEx, hEpi⟩
  exact ⟨T₀, hT₀, g, hEpi⟩

lemma inPres_of_ses_ker_inGen {A : Type u} [Ring A] {T T₀ M K : ModA A}
    (hT₀ : InAdd T T₀) (hK : InGen T K) (i : K ⟶ T₀) (g : T₀ ⟶ M) (hig : i ≫ g = 0)
    (hEx : (ShortComplex.mk i g hig).Exact) (hEpi : Epi g) :
    InPres T M := by
  rcases hK with ⟨T₁, hT₁, p, hp⟩
  refine ⟨T₁, T₀, p ≫ i, g, by rw [Category.assoc, hig, Limits.comp_zero], hT₁, hT₀, ?_, hEpi⟩
  rw [ShortComplex.moduleCat_exact_iff] at hEx ⊢
  intro x hx
  obtain ⟨k, rfl⟩ := hEx x hx
  obtain ⟨t₁, rfl⟩ := ((ModuleCat.epi_iff_surjective p).1 hp) k
  exact ⟨t₁, rfl⟩

lemma ses_ker_inGen_of_inPres {A : Type u} [Ring A] {T M : ModA A} (h : InPres T M) :
    ∃ (T₀ K : ModA A) (i : K ⟶ T₀) (g : T₀ ⟶ M) (hig : i ≫ g = 0),
      InAdd T T₀ ∧ InGen T K ∧ (ShortComplex.mk i g hig).ShortExact := by
  rcases h with ⟨T₁, T₀, f, g, hfg, hT₁, hT₀, hEx, hEpi⟩
  let K : ModA A := ModuleCat.of Aᵐᵒᵖ (LinearMap.ker g.hom)
  let i : K ⟶ T₀ := ModuleCat.ofHom (LinearMap.ker g.hom).subtype
  have hig : i ≫ g = 0 := by ext x; exact x.2
  refine ⟨T₀, K, i, g, hig, hT₀, ?_, ?_⟩
  · refine ⟨T₁, hT₁, ModuleCat.ofHom (f.hom.codRestrict (LinearMap.ker g.hom)
      (fun x => congrArg (fun h : T₁ ⟶ M => h x) hfg)), ?_⟩
    rw [ModuleCat.epi_iff_surjective]
    rintro ⟨y, hy⟩
    obtain ⟨t₁, ht₁⟩ := (ShortComplex.moduleCat_exact_iff _).1 hEx y hy
    exact ⟨t₁, Subtype.ext ht₁⟩
  · exact {
      exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        exact ⟨⟨x, hx⟩, rfl⟩
      mono_f := (ModuleCat.mono_iff_injective i).2 Subtype.val_injective
      epi_g := hEpi }

theorem prove_claim_3 : claim_3 := by
  intro A _ T
  have h12 : (IsStarModule T ∧ IsTorsionClass (InGen T)) ↔
      ((∀ M, InPres T M ↔ InGen T M) ∧ IsExtProjectiveIn T (InGen T)) := by
    constructor
    · rintro ⟨⟨hgp, hexact⟩, htors⟩
      refine ⟨fun M => (hgp M).symm, inGen_self T, ?_⟩
      intro M hM
      apply ext1_eq_zero_of_ses_split'
      intro N f g hfg hS
      have hN : InGen T N := isTorsionClass_closed_ext htors hS hM (inGen_self T)
      exact hexact (ShortComplex.mk f g hfg) hS hM hN (inGen_self T) (𝟙 T)
    · rintro ⟨hpg, _, hperp⟩
      refine ⟨⟨fun M => (hpg M).symm, ?_⟩, ⟨InRightHomOrth T, prove_claim_1 A T hperp⟩⟩
      intro S hS h1 _ _ f
      have h0 : (Abelian.Ext.mk₀ f).comp hS.extClass (zero_add 1) = 0 := hperp S.X₁ h1 _
      obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ (X := T) hS
        (Abelian.Ext.mk₀ f) (zero_add 1) h0
      obtain ⟨g, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x₂
      refine ⟨g, ?_⟩
      have h1' : Abelian.Ext.mk₀ (g ≫ S.g) = Abelian.Ext.mk₀ f := by
        simpa [Abelian.Ext.mk₀_comp_mk₀] using hx₂
      exact Abelian.Ext.homEquiv₀.symm.injective h1'
  have h23 : ((∀ M, InPres T M ↔ InGen T M) ∧ IsExtProjectiveIn T (InGen T)) ↔
      (∀ M, InGen T M ↔ (InSubmodules (InGen T) M ∧ InPerpOne T M)) := by
    constructor
    · rintro ⟨hpg, _, hperp⟩ N
      constructor
      · intro hN
        exact ⟨⟨N, 𝟙 N, hN, inferInstance⟩, hperp N hN⟩
      · rintro ⟨⟨M, f, hM, hf⟩, hNperp⟩
        have hTors : IsTorsionClass (InGen T) := ⟨InRightHomOrth T, prove_claim_1 A T hperp⟩
        let C : ModA A := ModuleCat.of Aᵐᵒᵖ (M ⧸ LinearMap.range f.hom)
        let q : M ⟶ C := ModuleCat.ofHom (LinearMap.range f.hom).mkQ
        have hfq : f ≫ q = 0 := by
          ext n
          exact (Submodule.Quotient.mk_eq_zero _).2 ⟨n, rfl⟩
        have hS1 : (ShortComplex.mk f q hfq).ShortExact := {
          exact := by
            rw [ShortComplex.moduleCat_exact_iff]
            intro m hm
            exact (Submodule.Quotient.mk_eq_zero _).1 hm
          mono_f := hf
          epi_g := (ModuleCat.epi_iff_surjective q).2 (Submodule.mkQ_surjective _) }
        have hC : InGen T C := inGen_of_epi hM q
        obtain ⟨T', K, iK, g, hig, hT', hK, hS2⟩ := ses_ker_inGen_of_inPres ((hpg C).2 hC)
        have hT'perp : InPerpOne T' N := inPerpOne_inAdd_left hT' hNperp
        have h0 : (Abelian.Ext.mk₀ g).comp hS1.extClass (zero_add 1) = 0 := hT'perp _
        obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ (X := T') hS1
          (Abelian.Ext.mk₀ g) (zero_add 1) h0
        obtain ⟨b, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x₂
        have hbq : b ≫ q = g := by
          have h1' : Abelian.Ext.mk₀ (b ≫ q) = Abelian.Ext.mk₀ g := by
            simpa [Abelian.Ext.mk₀_comp_mk₀] using hx₂
          exact Abelian.Ext.homEquiv₀.symm.injective h1'
        -- Induced map a : K ⟶ N with a ≫ f = iK ≫ b
        have ha_ex : ∀ k : K, ∃ n : N, f n = b (iK k) := by
          intro k
          have hq0 : q (b (iK k)) = 0 := by
            have h1 : (iK ≫ b) ≫ q = 0 := by rw [Category.assoc, hbq, hig]
            exact congrArg (fun h : K ⟶ C => h k) h1
          exact (ShortComplex.moduleCat_exact_iff _).1 hS1.exact (b (iK k)) hq0
        let a : K ⟶ N := ModuleCat.ofHom
          { toFun := fun k => Classical.choose (ha_ex k)
            map_add' := fun k₁ k₂ => by
              apply (ModuleCat.mono_iff_injective f).1 hf
              calc f (Classical.choose (ha_ex (k₁ + k₂)))
                  = b (iK (k₁ + k₂)) := Classical.choose_spec (ha_ex (k₁ + k₂))
                _ = b (iK k₁) + b (iK k₂) := by rw [map_add, map_add]
                _ = f (Classical.choose (ha_ex k₁)) + f (Classical.choose (ha_ex k₂)) := by
                    rw [Classical.choose_spec (ha_ex k₁), Classical.choose_spec (ha_ex k₂)]
                _ = f (Classical.choose (ha_ex k₁) + Classical.choose (ha_ex k₂)) := (map_add _ _ _).symm
            map_smul' := fun r k => by
              apply (ModuleCat.mono_iff_injective f).1 hf
              calc f (Classical.choose (ha_ex (r • k)))
                  = b (iK (r • k)) := Classical.choose_spec (ha_ex (r • k))
                _ = r • b (iK k) := by rw [map_smul, map_smul]
                _ = r • f (Classical.choose (ha_ex k)) := by rw [Classical.choose_spec (ha_ex k)]
                _ = f (r • Classical.choose (ha_ex k)) := (map_smul _ _ _).symm }
        have haf : a ≫ f = iK ≫ b := by
          ext k
          exact Classical.choose_spec (ha_ex k)
        let imA : Submodule Aᵐᵒᵖ N := LinearMap.range a.hom
        let imAM : ModA A := ModuleCat.of Aᵐᵒᵖ imA
        let cokA : ModA A := ModuleCat.of Aᵐᵒᵖ (N ⧸ imA)
        let cokB : ModA A := ModuleCat.of Aᵐᵒᵖ (M ⧸ LinearMap.range b.hom)
        have himA_gen : InGen T imAM := by
          haveI : Epi (ModuleCat.ofHom a.hom.rangeRestrict : K ⟶ imAM) :=
            (ModuleCat.epi_iff_surjective _).2 (LinearMap.surjective_rangeRestrict a.hom)
          exact inGen_of_epi hK (ModuleCat.ofHom a.hom.rangeRestrict)
        -- Surjection M ⟶ N ⧸ imA? Actually cokA ≅ cokB, so cokB ↠ cokA suffices!
        have hcokB_to_cokA : ∃ (ψ : cokB ⟶ cokA), Epi ψ := by
          -- First show M ⟶ cokA factors through M ⧸ range b? Better: map f induces cokA ≅ cokB
          have hsub : ∀ m : M, ∃ n : N, ∃ t : T', m = f n + b t := by
            intro m
            obtain ⟨t, ht⟩ := ((ModuleCat.epi_iff_surjective g).1 hS2.epi_g) (q m)
            have hq0 : q (m - b t) = 0 := by
              rw [map_sub]
              have hbt : q (b t) = g t := congrArg (fun h : T' ⟶ C => h t) hbq
              rw [hbt, ht, sub_self]
            obtain ⟨n, hn⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS1.exact (m - b t) hq0
            refine ⟨n, t, ?_⟩
            rw [hn, sub_add_cancel]
          have hwell : ∀ m : M, ∀ n₁ n₂ : N, ∀ t₁ t₂ : T',
              m = f n₁ + b t₁ → m = f n₂ + b t₂ → imA.mkQ n₁ = imA.mkQ n₂ := by
            intro m n₁ n₂ t₁ t₂ h1 h2
            rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            have hfb : f (n₁ - n₂) = b (t₂ - t₁) := by
              rw [map_sub, map_sub]
              have h12 : f n₁ + b t₁ = f n₂ + b t₂ := h1.symm.trans h2
              exact sub_eq_of_eq_add (by
                calc f n₁ = f n₁ + b t₁ - b t₁ := (add_sub_cancel_right _ _).symm
                  _ = f n₂ + b t₂ - b t₁ := by rw [h12]
                  _ = b t₂ - b t₁ + f n₂ := by abel)
            have hg0 : g (t₂ - t₁) = 0 := by
              have hbt : g (t₂ - t₁) = q (b (t₂ - t₁)) :=
                (congrArg (fun h : T' ⟶ C => h (t₂ - t₁)) hbq).symm
              rw [hbt, ← hfb]
              exact congrArg (fun h : N ⟶ C => h (n₁ - n₂)) hfq
            obtain ⟨k, hk⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS2.exact (t₂ - t₁) hg0
            refine ⟨k, ?_⟩
            apply (ModuleCat.mono_iff_injective f).1 hf
            have hak : f (a k) = b (iK k) := congrArg (fun h : K ⟶ M => h k) haf
            rw [hak, hk, ← hfb]
          let ψ₀ : M ⟶ cokA := ModuleCat.ofHom
            { toFun := fun m => imA.mkQ (Classical.choose (hsub m))
              map_add' := fun m₁ m₂ => by
                obtain ⟨t₁, ht₁⟩ := Classical.choose_spec (hsub m₁)
                obtain ⟨t₂, ht₂⟩ := Classical.choose_spec (hsub m₂)
                obtain ⟨t₁₂, ht₁₂⟩ := Classical.choose_spec (hsub (m₁ + m₂))
                rw [← map_add]
                refine hwell (m₁ + m₂) _ _ t₁₂ (t₁ + t₂) ht₁₂ ?_
                rw [map_add, map_add]
                calc m₁ + m₂ = (f (Classical.choose (hsub m₁)) + b t₁) +
                    (f (Classical.choose (hsub m₂)) + b t₂) := by rw [← ht₁, ← ht₂]
                  _ = f (Classical.choose (hsub m₁)) + f (Classical.choose (hsub m₂)) + (b t₁ + b t₂) := by abel
              map_smul' := fun r m => by
                obtain ⟨t, ht⟩ := Classical.choose_spec (hsub m)
                obtain ⟨tr, htr⟩ := Classical.choose_spec (hsub (r • m))
                rw [← map_smul]
                refine hwell (r • m) _ _ tr (r • t) htr ?_
                calc r • m = r • (f (Classical.choose (hsub m)) + b t) := congrArg (r • ·) ht
                  _ = r • f (Classical.choose (hsub m)) + r • b t := smul_add _ _ _
                  _ = f (r • Classical.choose (hsub m)) + b (r • t) := by rw [map_smul, map_smul] }
          have hψ₀_epi : Epi ψ₀ := by
            rw [ModuleCat.epi_iff_surjective]
            intro x
            obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective imA x
            refine ⟨f n, ?_⟩
            obtain ⟨t, ht⟩ := Classical.choose_spec (hsub (f n))
            exact hwell (f n) _ n t 0 ht (by simp)
          have hker : LinearMap.range b.hom ≤ LinearMap.ker ψ₀.hom := by
            rintro _ ⟨t, rfl⟩
            change imA.mkQ (Classical.choose (hsub (b t))) = 0
            obtain ⟨t', ht'⟩ := Classical.choose_spec (hsub (b t))
            rw [hwell (b t) _ 0 t' t ht' (by simp), map_zero]
          refine ⟨ModuleCat.ofHom ((LinearMap.range b.hom).liftQ ψ₀.hom hker), ?_⟩
          have hfac : ModuleCat.ofHom (LinearMap.range b.hom).mkQ ≫
              ModuleCat.ofHom ((LinearMap.range b.hom).liftQ ψ₀.hom hker) = ψ₀ := by
            ext m; rfl
          exact epi_of_epi_fac hfac
        obtain ⟨ψ, hψ⟩ := hcokB_to_cokA
        have hcokB_gen : InGen T cokB := by
          haveI : Epi (ModuleCat.ofHom (LinearMap.range b.hom).mkQ : M ⟶ cokB) :=
            (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
          exact inGen_of_epi hM (ModuleCat.ofHom (LinearMap.range b.hom).mkQ)
        have hcokA_gen : InGen T cokA := inGen_of_epi hcokB_gen ψ
        let jA : imAM ⟶ N := ModuleCat.ofHom imA.subtype
        let qA : N ⟶ cokA := ModuleCat.ofHom imA.mkQ
        have hjqA : jA ≫ qA = 0 := by ext x; exact (Submodule.Quotient.mk_eq_zero _).2 x.2
        have hSA : (ShortComplex.mk jA qA hjqA).ShortExact := {
          exact := by
            rw [ShortComplex.moduleCat_exact_iff]
            intro n hn
            exact ⟨⟨n, (Submodule.Quotient.mk_eq_zero _).1 hn⟩, rfl⟩
          mono_f := (ModuleCat.mono_iff_injective jA).2 Subtype.val_injective
          epi_g := (ModuleCat.epi_iff_surjective qA).2 (Submodule.mkQ_surjective _) }
        exact isTorsionClass_closed_ext hTors hSA himA_gen hcokA_gen
    · intro h3
      have hperp : ∀ M, InGen T M → InPerpOne T M := fun M hM => ((h3 M).1 hM).2
      refine ⟨fun M => ⟨inPres_le_inGen, ?_⟩, inGen_self T, hperp⟩
      intro hM
      let I := T ⟶ M
      let Tcop : ModA A := ∐ fun _ : I => T
      let u : Tcop ⟶ M := Sigma.desc fun f => f
      have hu : Epi u := (inGen_iff_universal_epi T M).1 hM
      let K : ModA A := ModuleCat.of Aᵐᵒᵖ (LinearMap.ker u.hom)
      let iK : K ⟶ Tcop := ModuleCat.ofHom (LinearMap.ker u.hom).subtype
      have hiu : iK ≫ u = 0 := by ext x; exact x.2
      have hSu : (ShortComplex.mk iK u hiu).ShortExact := {
        exact := by
          rw [ShortComplex.moduleCat_exact_iff]
          intro x hx
          exact ⟨⟨x, hx⟩, rfl⟩
        mono_f := (ModuleCat.mono_iff_injective iK).2 Subtype.val_injective
        epi_g := hu }
      have hTcop_gen : InGen T Tcop := inGen_of_inAdd (inAdd_coprod T I)
      have hTcop_perp : InPerpOne T Tcop := hperp Tcop hTcop_gen
      have hK_perp : InPerpOne T K := by
        intro e
        have h0 : e.comp (Abelian.Ext.mk₀ iK) (add_zero 1) = 0 := hTcop_perp _
        obtain ⟨x₃, hx₃⟩ := Abelian.Ext.covariant_sequence_exact₁ (X := T) hSu e h0 (zero_add 1)
        obtain ⟨f, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x₃
        change (Abelian.Ext.mk₀ f).comp hSu.extClass (zero_add 1) = e at hx₃
        have hf_lift : Sigma.ι (fun _ : I => T) f ≫ u = f := by simp [u]
        have he0 : (Abelian.Ext.mk₀ f).comp hSu.extClass (zero_add 1) = 0 := by
          rw [← hf_lift, ← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc_of_second_deg_zero]
          have hc : (Abelian.Ext.mk₀ u).comp hSu.extClass (zero_add 1) = 0 := hSu.comp_extClass
          rw [hc, Abelian.Ext.comp_zero]
        rw [← hx₃]
        exact he0
      have hK_sub : InSubmodules (InGen T) K := ⟨Tcop, iK, hTcop_gen, hSu.mono_f⟩
      have hK_gen : InGen T K := (h3 K).2 ⟨hK_sub, hK_perp⟩
      exact inPres_of_ses_ker_inGen (inAdd_coprod T I) hK_gen iK u hiu hSu.exact hu
  exact ⟨h12, h23⟩

-- Claim 7: Lemma 3.7 (Recovering Add(T) from Gen(T) for quasitilting T)

def claim_7 : Prop :=
  ∀ (A : Type u) [Ring A] (T : ModA A),
    IsQuasitilting T → ∀ (M : ModA A), InAdd T M ↔ IsExtProjectiveIn M (InGen T)

theorem prove_claim_7 : claim_7 := by
  intro A _ T hqt M
  have h2 := (prove_claim_3 A T).1.1 hqt
  rcases h2 with ⟨hpg, _, hTperp⟩
  constructor
  · intro hM
    exact ⟨inGen_of_inAdd hM, fun N hN => inPerpOne_inAdd_left hM (hTperp N hN)⟩
  · rintro ⟨hMgen, hMperp⟩
    obtain ⟨T', K, iK, g, hig, hT', hK, hS⟩ := ses_ker_inGen_of_inPres ((hpg M).2 hMgen)
    obtain ⟨s, hs⟩ := ses_splits_of_inPerpOne hS (hMperp K hK)
    exact inAdd_of_isDirectSummand ⟨s, g, hs⟩ hT'

-- Coproduct exactness / mono / epi helpers

lemma sigma_map_directSum_apply {A : Type u} [Ring A] {X Y : ModA A} (f : X ⟶ Y)
    (I : Type u) [DecidableEq I] (y : DirectSum I (fun _ => X)) (i : I) :
    ((ModuleCat.coprodIsoDirectSum (fun _ : I => Y)).hom
      ((Limits.Sigma.map fun _ : I => f) ((ModuleCat.coprodIsoDirectSum (fun _ : I => X)).inv y))) i =
    f (y i) := by
  let eX := ModuleCat.coprodIsoDirectSum (fun _ : I => X)
  let eY := ModuleCat.coprodIsoDirectSum (fun _ : I => Y)
  induction y using DirectSum.induction_on with
  | zero => simp
  | of j w =>
    have h1 : ModuleCat.ofHom (DirectSum.lof Aᵐᵒᵖ I (fun _ => X) j) ≫ eX.inv ≫
        (Limits.Sigma.map fun _ : I => f) ≫ eY.hom =
        f ≫ ModuleCat.ofHom (DirectSum.lof Aᵐᵒᵖ I (fun _ => Y) j) := by
      rw [← Category.assoc, ← Category.assoc, ModuleCat.lof_coprodIsoDirectSum_inv]
      have hmap : Sigma.ι (fun _ : I => X) j ≫ (Limits.Sigma.map fun _ : I => f) =
          f ≫ Sigma.ι (fun _ : I => Y) j := by
        simp [Limits.Sigma.map]
      rw [hmap, Category.assoc, ModuleCat.ι_coprodIsoDirectSum_hom]
    have h2 := congrArg (fun h : X ⟶ ModuleCat.of Aᵐᵒᵖ (DirectSum I (fun _ => Y)) => (h w) i) h1
    change ((eY.hom ((Limits.Sigma.map fun _ : I => f) (eX.inv (DirectSum.of (fun _ : I => X) j w)))) i) =
      (DirectSum.of (fun _ : I => Y) j (f w)) i at h2
    rw [h2]
    by_cases hij : j = i
    · subst hij
      simp only [DirectSum.of_eq_same]
    · simp [DirectSum.of_eq_of_ne, hij, Ne.symm hij]
  | add y₁ y₂ hy₁ hy₂ =>
    change ((eY.hom ((Limits.Sigma.map fun _ : I => f) (eX.inv (y₁ + y₂)))) i) = f ((y₁ + y₂) i)
    rw [map_add, map_add, map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hy₁, hy₂]

lemma coprod_mono_of_mono {A : Type u} [Ring A] {X Y : ModA A} (f : X ⟶ Y) [Mono f] (I : Type u) :
    Mono (Limits.Sigma.map fun _ : I => f) := by
  classical
  let eX := ModuleCat.coprodIsoDirectSum (fun _ : I => X)
  let eY := ModuleCat.coprodIsoDirectSum (fun _ : I => Y)
  rw [ModuleCat.mono_iff_injective]
  intro x₁ x₂ hx
  apply (ModuleCat.mono_iff_injective eX.hom).1 inferInstance
  ext i
  apply (ModuleCat.mono_iff_injective f).1 inferInstance
  have hx₁ : eX.inv (eX.hom x₁) = x₁ := by
    have := congrArg (fun h : (∐ fun _ : I => X) ⟶ (∐ fun _ : I => X) => h x₁) eX.hom_inv_id
    simpa using this
  have hx₂ : eX.inv (eX.hom x₂) = x₂ := by
    have := congrArg (fun h : (∐ fun _ : I => X) ⟶ (∐ fun _ : I => X) => h x₂) eX.hom_inv_id
    simpa using this
  have h1 := sigma_map_directSum_apply f I (eX.hom x₁) i
  have h2 := sigma_map_directSum_apply f I (eX.hom x₂) i
  rw [hx₁] at h1
  rw [hx₂] at h2
  rw [← h1, ← h2, hx]

lemma coprod_epi_of_epi {A : Type u} [Ring A] {X Y : ModA A} (f : X ⟶ Y) [Epi f] (I : Type u) :
    Epi (Limits.Sigma.map fun _ : I => f) := by
  rw [Preadditive.epi_iff_cancel_zero]
  intro Z g hg
  apply Sigma.hom_ext
  intro i
  rw [Limits.comp_zero, ← cancel_epi f, Limits.comp_zero]
  have hmap : Sigma.ι (fun _ : I => X) i ≫ (Limits.Sigma.map fun _ : I => f) =
      f ≫ Sigma.ι (fun _ : I => Y) i := by
    simp [Limits.Sigma.map]
  have := congrArg (fun h : (∐ fun _ : I => X) ⟶ Z => Sigma.ι (fun _ : I => X) i ≫ h) hg
  rw [← Category.assoc, hmap, Category.assoc, Limits.comp_zero] at this
  exact this

lemma coprod_exact_of_exact {A : Type u} [Ring A] {X Y Z : ModA A}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0) (hEx : (ShortComplex.mk f g hfg).Exact) (I : Type u) :
    (ShortComplex.mk (Limits.Sigma.map fun _ : I => f) (Limits.Sigma.map fun _ : I => g) (by
      apply Sigma.hom_ext; intro i
      have h1 : Sigma.ι (fun _ : I => X) i ≫ (Limits.Sigma.map fun _ : I => f) =
          f ≫ Sigma.ι (fun _ : I => Y) i := by simp [Limits.Sigma.map]
      have h2 : Sigma.ι (fun _ : I => Y) i ≫ (Limits.Sigma.map fun _ : I => g) =
          g ≫ Sigma.ι (fun _ : I => Z) i := by simp [Limits.Sigma.map]
      rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc, hfg, Limits.zero_comp, Limits.comp_zero])).Exact := by
  classical
  rw [ShortComplex.moduleCat_exact_iff]
  intro y hy
  let eX := ModuleCat.coprodIsoDirectSum (fun _ : I => X)
  let eY := ModuleCat.coprodIsoDirectSum (fun _ : I => Y)
  let eZ := ModuleCat.coprodIsoDirectSum (fun _ : I => Z)
  let d : DirectSum I (fun _ => Y) := eY.hom y
  have hy' : eY.inv d = y := by
    have := congrArg (fun h : (∐ fun _ : I => Y) ⟶ (∐ fun _ : I => Y) => h y) eY.hom_inv_id
    simpa [d] using this
  have hcomp : ∀ i : I, g (d i) = 0 := by
    intro i
    have h0 := sigma_map_directSum_apply g I d i
    rw [hy', hy, map_zero] at h0
    exact h0.symm
  have hpre : ∀ i : I, ∃ v : X, f v = d i ∧ (d i = 0 → v = 0) := by
    intro i
    by_cases hdi : d i = 0
    · exact ⟨0, by simp [hdi], fun _ => rfl⟩
    · obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).1 hEx (d i) (hcomp i)
      exact ⟨v, hv, fun h => absurd h hdi⟩
  choose v hv hv0 using hpre
  let dX : DirectSum I (fun _ => X) := DFinsupp.mk d.support (fun i => v i)
  refine ⟨eX.inv dX, ?_⟩
  apply (ModuleCat.mono_iff_injective eY.hom).1 inferInstance
  ext i
  rw [sigma_map_directSum_apply f I dX i]
  change f (if i ∈ d.support then v i else 0) = d i
  by_cases hi : i ∈ d.support
  · simp [hi, hv i]
  · simp only [hi, ↓reduceIte, map_zero]
    exact (DFinsupp.notMem_support_iff.1 hi).symm

-- Bongartz pushout construction (used for tilting (T3), Theorem 3.1, and Theorem 3.15!)

lemma bongartz_pushout {A : Type u} [Ring A] {T P₁ P₀ : ModA A} (σ : P₁ ⟶ P₀)
    (hT : IsPartialSiltingWrt T σ) :
    ∃ (I : Type u) (M : ModA A) (φ : regMod A ⟶ M) (π : M ⟶ (∐ fun _ : I => T))
      (h : φ ≫ π = 0) (ψ : (∐ fun _ : I => P₁) ⟶ regMod A)
      (ψ₁ : (∐ fun _ : I => P₀) ⟶ M),
      (ShortComplex.mk φ π h).Exact ∧ Epi π ∧
      InDSigma σ M ∧ IsLeftApprox (InDSigma σ) φ ∧
      ψ ≫ φ = (Limits.Sigma.map fun _ : I => σ) ≫ ψ₁ ∧
      (Mono σ → Mono φ) ∧
      ∃ (β : (∐ fun _ : I => P₁) ⟶ (regMod A ⊞ (∐ fun _ : I => P₀))),
        IsProjPres β M ∧ (∀ X, InDSigma σ X → InDSigma β X) := by
  rcases hT with ⟨⟨hP₁, hP₀, p, hσp, hExσ, hEpip⟩, hTors, hTD⟩
  haveI := hP₁
  haveI := hP₀
  haveI := hEpip
  let I : Type u := P₁ ⟶ regMod A
  let P₁I : ModA A := ∐ fun _ : I => P₁
  let P₀I : ModA A := ∐ fun _ : I => P₀
  let TI : ModA A := ∐ fun _ : I => T
  let σI : P₁I ⟶ P₀I := Limits.Sigma.map fun _ : I => σ
  let pI : P₀I ⟶ TI := Limits.Sigma.map fun _ : I => p
  let ψ : P₁I ⟶ regMod A := Sigma.desc fun h => h
  have hσIpI : σI ≫ pI = 0 := by
    apply Sigma.hom_ext
    intro i
    have h1 : Sigma.ι (fun _ : I => P₁) i ≫ σI = σ ≫ Sigma.ι (fun _ : I => P₀) i := by
      simp [σI, Limits.Sigma.map]
    have h2 : Sigma.ι (fun _ : I => P₀) i ≫ pI = p ≫ Sigma.ι (fun _ : I => T) i := by
      simp [pI, Limits.Sigma.map]
    rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc, hσp, Limits.zero_comp, Limits.comp_zero]
  have hpI_epi : Epi pI := coprod_epi_of_epi p I
  have hExI : (ShortComplex.mk σI pI hσIpI).Exact := coprod_exact_of_exact σ p hσp hExσ I
  let M : ModA A := pushoutObj ψ σI
  let φ : regMod A ⟶ M := pushoutInl ψ σI
  let ψ₁ : P₀I ⟶ M := pushoutInr ψ σI
  let π : M ⟶ TI := pushoutCokerMap ψ σI pI hσIpI
  have hφπ : φ ≫ π = 0 := pushoutInl_cokerMap ψ σI pI hσIpI
  have hπ_epi : Epi π := pushoutCoker_epi ψ σI pI hσIpI
  have hExM : (ShortComplex.mk φ π hφπ).Exact := pushoutCoker_exact ψ σI pI hσIpI hExI
  have hTI_D : InDSigma σ TI := isTorsionClass_closed_coprod hTors (fun _ => T) (fun _ => hTD)
  have hM_D : InDSigma σ M := by
    intro g
    obtain ⟨g₁, hg₁⟩ := hTI_D (g ≫ π)
    let g₂ : P₀ ⟶ M := Projective.factorThru g₁ π
    have hg₂π : g₂ ≫ π = g₁ := Projective.factorThru_comp g₁ π
    have hdiffπ : (σ ≫ g₂ - g) ≫ π = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, hg₂π, hg₁, sub_self]
    have him : ∀ x : P₁, ∃ a : regMod A, φ a = (σ ≫ g₂ - g) x := by
      intro x
      exact (ShortComplex.moduleCat_exact_iff _).1 hExM ((σ ≫ g₂ - g) x)
        (congrArg (fun h : P₁ ⟶ TI => h x) hdiffπ)
    let imφ : ModA A := ModuleCat.of Aᵐᵒᵖ (LinearMap.range φ.hom)
    let φsurj : regMod A ⟶ imφ := ModuleCat.ofHom φ.hom.rangeRestrict
    haveI : Epi φsurj :=
      (ModuleCat.epi_iff_surjective φsurj).2 (LinearMap.surjective_rangeRestrict φ.hom)
    let d_to_im : P₁ ⟶ imφ := ModuleCat.ofHom
      ((σ ≫ g₂ - g).hom.codRestrict (LinearMap.range φ.hom) (fun x => him x))
    let h_map : P₁ ⟶ regMod A := Projective.factorThru d_to_im φsurj
    have hhφ : h_map ≫ φ = σ ≫ g₂ - g := by
      ext x
      have h1 : φsurj (h_map x) = d_to_im x :=
        congrArg (fun u : P₁ ⟶ imφ => u x) (Projective.factorThru_comp d_to_im φsurj)
      exact congrArg Subtype.val h1
    have hψ_comp : Sigma.ι (fun _ : I => P₁) h_map ≫ ψ = h_map := by simp [ψ]
    have hpush : h_map ≫ φ = σ ≫ (Sigma.ι (fun _ : I => P₀) h_map ≫ ψ₁) := by
      have hισ : Sigma.ι (fun _ : I => P₁) h_map ≫ σI = σ ≫ Sigma.ι (fun _ : I => P₀) h_map := by
        simp [σI, Limits.Sigma.map]
      calc h_map ≫ φ = (Sigma.ι (fun _ : I => P₁) h_map ≫ ψ) ≫ φ := by rw [hψ_comp]
        _ = Sigma.ι (fun _ : I => P₁) h_map ≫ (ψ ≫ φ) := Category.assoc _ _ _
        _ = Sigma.ι (fun _ : I => P₁) h_map ≫ (σI ≫ ψ₁) := by rw [pushout_comm ψ σI]
        _ = (Sigma.ι (fun _ : I => P₁) h_map ≫ σI) ≫ ψ₁ := (Category.assoc _ _ _).symm
        _ = (σ ≫ Sigma.ι (fun _ : I => P₀) h_map) ≫ ψ₁ := by rw [hισ]
        _ = σ ≫ (Sigma.ι (fun _ : I => P₀) h_map ≫ ψ₁) := Category.assoc _ _ _
    refine ⟨g₂ - Sigma.ι (fun _ : I => P₀) h_map ≫ ψ₁, ?_⟩
    rw [Preadditive.comp_sub, ← hpush, hhφ, sub_sub_cancel]
  have hφ_approx : IsLeftApprox (InDSigma σ) φ := by
    refine ⟨hM_D, ?_⟩
    intro X hX u
    have hcomp : ∀ i : I, ∃ v_i : P₀ ⟶ X, σ ≫ v_i = i ≫ u := fun i => hX (i ≫ u)
    choose v hv using hcomp
    have hcomm : ψ ≫ u = σI ≫ Sigma.desc v := by
      apply Sigma.hom_ext
      intro i
      have hισ : Sigma.ι (fun _ : I => P₁) i ≫ σI = σ ≫ Sigma.ι (fun _ : I => P₀) i := by
        simp [σI, Limits.Sigma.map]
      calc Sigma.ι (fun _ : I => P₁) i ≫ ψ ≫ u = (Sigma.ι (fun _ : I => P₁) i ≫ ψ) ≫ u := (Category.assoc _ _ _).symm
        _ = i ≫ u := by simp [ψ]
        _ = σ ≫ v i := (hv i).symm
        _ = σ ≫ Sigma.ι (fun _ : I => P₀) i ≫ Sigma.desc v := by simp
        _ = (σ ≫ Sigma.ι (fun _ : I => P₀) i) ≫ Sigma.desc v := (Category.assoc _ _ _).symm
        _ = (Sigma.ι (fun _ : I => P₁) i ≫ σI) ≫ Sigma.desc v := by rw [← hισ]
        _ = Sigma.ι (fun _ : I => P₁) i ≫ σI ≫ Sigma.desc v := Category.assoc _ _ _
    exact ⟨pushoutDesc ψ σI u (Sigma.desc v) hcomm, pushoutInl_desc ψ σI u (Sigma.desc v) hcomm⟩
  have hmono : Mono σ → Mono φ := by
    intro hσm
    haveI := hσm
    haveI : Mono σI := coprod_mono_of_mono σ I
    exact pushoutInl_mono ψ σI
  -- Also construct projective presentation β : P₁I ⟶ regMod A ⊞ P₀I of M
  let β : P₁I ⟶ (regMod A ⊞ P₀I) := biprod.lift ψ (-σI)
  let qM : (regMod A ⊞ P₀I) ⟶ M := biprod.desc φ ψ₁
  have hβqM : β ≫ qM = 0 := by
    simp only [β, qM, φ, ψ₁, biprod.lift_desc, Preadditive.neg_comp, pushout_comm ψ σI, add_neg_cancel]
  have hβ_pres : IsProjPres β M := by
    haveI : Projective P₁I := inferInstance
    haveI : Projective P₀I := inferInstance
    haveI : Projective (regMod A ⊞ P₀I) := inferInstance
    refine ⟨inferInstance, inferInstance, qM, hβqM, ?_, ?_⟩
    · rw [ShortComplex.moduleCat_exact_iff]
      intro z hz
      let eB := ModuleCat.biprodIsoProd (regMod A) P₀I
      let pair := eB.hom z
      have hq_eq : qM = eB.hom ≫ ModuleCat.ofHom (pushoutRel ψ σI).mkQ := by
        apply biprod.hom_ext'
        · apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro a
          have hl : biprod.inl ≫ eB.hom = ModuleCat.ofHom (LinearMap.inl Aᵐᵒᵖ (regMod A) P₀I) := by
            rw [← cancel_mono eB.inv, Category.assoc, eB.hom_inv_id, Category.comp_id]
            apply biprod.hom_ext
            · simp [eB, ModuleCat.biprodIsoProd_inv_comp_fst]; rfl
            · simp [eB, ModuleCat.biprodIsoProd_inv_comp_snd]; rfl
          have h1 : (biprod.inl ≫ eB.hom) a = (a, (0 : P₀I)) := congrArg (fun h => h a) hl
          have hqL : (biprod.inl ≫ qM) a = φ a := congrArg (fun h => h a) (biprod.inl_desc φ ψ₁)
          change (biprod.inl ≫ qM) a = (pushoutRel ψ σI).mkQ ((biprod.inl ≫ eB.hom) a)
          rw [hqL, h1]; rfl
        · apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro b
          have hr : biprod.inr ≫ eB.hom = ModuleCat.ofHom (LinearMap.inr Aᵐᵒᵖ (regMod A) P₀I) := by
            rw [← cancel_mono eB.inv, Category.assoc, eB.hom_inv_id, Category.comp_id]
            apply biprod.hom_ext
            · simp [eB, ModuleCat.biprodIsoProd_inv_comp_fst]; rfl
            · simp [eB, ModuleCat.biprodIsoProd_inv_comp_snd]; rfl
          have h1 : (biprod.inr ≫ eB.hom) b = ((0 : regMod A), b) := congrArg (fun h => h b) hr
          have hqR : (biprod.inr ≫ qM) b = ψ₁ b := congrArg (fun h => h b) (biprod.inr_desc φ ψ₁)
          change (biprod.inr ≫ qM) b = (pushoutRel ψ σI).mkQ ((biprod.inr ≫ eB.hom) b)
          rw [hqR, h1]; rfl
      have hpair0 : (pushoutRel ψ σI).mkQ pair = 0 := by
        have := congrArg (fun h : (regMod A ⊞ P₀I) ⟶ M => h z) hq_eq
        rw [hz] at this
        exact this.symm
      obtain ⟨k, hk⟩ := (Submodule.Quotient.mk_eq_zero _).1 hpair0
      refine ⟨k, ?_⟩
      apply (ModuleCat.mono_iff_injective eB.hom).1 inferInstance
      have hβeB : β ≫ eB.hom = ModuleCat.ofHom (ψ.hom.prod (-σI.hom)) := by
        rw [← cancel_mono eB.inv, Category.assoc, eB.hom_inv_id, Category.comp_id]
        apply biprod.hom_ext
        · simp [β, eB, ModuleCat.biprodIsoProd_inv_comp_fst]; rfl
        · simp [β, eB, ModuleCat.biprodIsoProd_inv_comp_snd]; rfl
      have h1 : eB.hom (β k) = (ψ k, -(σI k)) := congrArg (fun h => h k) hβeB
      rw [h1]
      exact hk
    · rw [ModuleCat.epi_iff_surjective]
      intro m
      obtain ⟨⟨a, b⟩, rfl⟩ := Submodule.mkQ_surjective (pushoutRel ψ σI) m
      refine ⟨(biprod.inl : regMod A ⟶ regMod A ⊞ P₀I) a + (biprod.inr : P₀I ⟶ regMod A ⊞ P₀I) b, ?_⟩
      rw [map_add]
      have h1 : qM ((biprod.inl : regMod A ⟶ regMod A ⊞ P₀I) a) = φ a :=
        congrArg (fun h => h a) (biprod.inl_desc φ ψ₁)
      have h2 : qM ((biprod.inr : P₀I ⟶ regMod A ⊞ P₀I) b) = ψ₁ b :=
        congrArg (fun h => h b) (biprod.inr_desc φ ψ₁)
      rw [h1, h2]
      change (pushoutRel ψ σI).mkQ (a, 0) + (pushoutRel ψ σI).mkQ (0, b) = (pushoutRel ψ σI).mkQ (a, b)
      rw [← map_add]
      simp
  have hDβ : ∀ X, InDSigma σ X → InDSigma β X := by
    intro X hX f
    have hcomp : ∀ i : I, ∃ g_i : P₀ ⟶ X, σ ≫ g_i = Sigma.ι (fun _ : I => P₁) i ≫ f :=
      fun i => hX (Sigma.ι (fun _ : I => P₁) i ≫ f)
    choose g hg using hcomp
    refine ⟨biprod.desc 0 (-Sigma.desc g), ?_⟩
    simp only [β, biprod.lift_desc, Limits.comp_zero, zero_add, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
    apply Sigma.hom_ext
    intro i
    simpa [σI] using hg i
  exact ⟨I, M, φ, π, hφπ, ψ, ψ₁, hExM, hπ_epi, hM_D, hφ_approx, pushout_comm ψ σI, hmono, β, hβ_pres, hDβ⟩

-- Tilting modules satisfy (T1) and (T3)

lemma tilting_has_pdim_le_one {A : Type u} [Ring A] {T : ModA A} (hT : IsTilting T) :
    HasProjDimLeOne T := by
  let P₀ : ModA A := Projective.over T
  let p : P₀ ⟶ T := Projective.π T
  let K : ModA A := kernel p
  let iK : K ⟶ P₀ := kernel.ι p
  have hS : (ShortComplex.mk iK p (kernel.condition p)).ShortExact := {
    exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)
    mono_f := inferInstance
    epi_g := inferInstance }
  have hKproj : Projective K := by
    rw [projective_iff_inPerpOne_all]
    intro M
    let E : ModA A := Injective.under M
    let iM : M ⟶ E := Injective.ι M
    let C : ModA A := cokernel iM
    let pC : E ⟶ C := cokernel.π iM
    have hEC : (ShortComplex.mk iM pC (cokernel.condition iM)).ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel iM)
      mono_f := inferInstance
      epi_g := inferInstance }
    have hEgen : InGen T E := (hT E).2 (inPerpOne_of_injective T E)
    have hCgen : InGen T C := inGen_of_epi hEgen pC
    have hTC : InPerpOne T C := (hT C).1 hCgen
    exact inPerpOne_of_ext2_dimshift hS hEC hTC
  exact ⟨K, P₀, iK, p, kernel.condition p, hKproj, inferInstance, hS⟩

lemma tilting_is_quasitilting {A : Type u} [Ring A] {T : ModA A} (hT : IsTilting T) :
    IsQuasitilting T := by
  have hsub_all : ∀ M : ModA A, InSubmodules (InGen T) M := by
    intro M
    let E : ModA A := Injective.under M
    exact ⟨E, Injective.ι M, (hT E).2 (inPerpOne_of_injective T E), inferInstance⟩
  have h3 : ∀ M, InGen T M ↔ (InSubmodules (InGen T) M ∧ InPerpOne T M) :=
    fun M => ⟨fun h => ⟨hsub_all M, (hT M).1 h⟩, fun ⟨_, hp⟩ => (hT M).2 hp⟩
  exact (prove_claim_3 A T).1.2 ((prove_claim_3 A T).2.2 h3)

lemma tilting_has_T3 {A : Type u} [Ring A] {T : ModA A} (hT : IsTilting T) :
    ∃ (T₀ T₁ : ModA A) (φ : regMod A ⟶ T₀) (π : T₀ ⟶ T₁) (h : φ ≫ π = 0),
      InAdd T T₀ ∧ InAdd T T₁ ∧ (ShortComplex.mk φ π h).ShortExact ∧
      IsLeftApprox (InGen T) φ := by
  obtain ⟨P₁, P₀, σ, p, hσp, hP₁, hP₀, hS⟩ := tilting_has_pdim_le_one hT
  haveI := hP₁
  haveI := hP₀
  haveI := hS.mono_f
  have hpres : IsProjPres σ T := ⟨hP₁, hP₀, p, hσp, hS.exact, hS.epi_g⟩
  have hD_eq : ∀ X, InDSigma σ X ↔ InGen T X := fun X =>
    (inDSigma_eq_inPerpOne_of_mono σ hpres X).trans (hT X).symm
  have hTorsGen : IsTorsionClass (InGen T) :=
    ⟨InRightHomOrth T, prove_claim_1 A T (fun M hM => (hT M).1 hM)⟩
  have hTorsD : IsTorsionClass (InDSigma σ) := by
    have : InDSigma σ = InGen T := funext fun X => propext (hD_eq X)
    rwa [this]
  have hPS : IsPartialSiltingWrt T σ := ⟨hpres, hTorsD, (hD_eq T).2 (inGen_self T)⟩
  obtain ⟨I, M, φ, π, hφπ, _, _, hExM, hπ_epi, hMD, hφapprox, _, hmono, _⟩ :=
    bongartz_pushout σ hPS
  haveI : Mono φ := hmono hS.mono_f
  have hSM : (ShortComplex.mk φ π hφπ).ShortExact := ⟨hExM⟩
  have hMgen : InGen T M := (hD_eq M).1 hMD
  have hMext : IsExtProjectiveIn M (InGen T) := by
    refine ⟨hMgen, fun X hX => ?_⟩
    exact inPerpOne_ext_left hSM (inPerpOne_of_projective (regMod A) X)
      (inPerpOne_coprod_left I ((hT X).1 hX))
  have hMadd : InAdd T M := (prove_claim_7 A T (tilting_is_quasitilting hT) M).2 hMext
  have hφapprox' : IsLeftApprox (InGen T) φ :=
    ⟨hMgen, fun X hX f => hφapprox.2 X ((hD_eq X).2 hX) f⟩
  exact ⟨M, ∐ fun _ : I => T, φ, π, hφπ, hMadd, inAdd_coprod T I, hSM, hφapprox'⟩

lemma biprod_shortExact {A : Type u} [Ring A] (B Q : ModA A) :
    (ShortComplex.mk (biprod.inl : B ⟶ B ⊞ Q) (biprod.snd : B ⊞ Q ⟶ Q) (by simp)).ShortExact := {
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    refine ⟨(biprod.fst : B ⊞ Q ⟶ B) x, ?_⟩
    have htot := congrArg (fun h : B ⊞ Q ⟶ B ⊞ Q => h x) (biprod.total (X := B) (Y := Q))
    change (biprod.inl : B ⟶ B ⊞ Q) ((biprod.fst : B ⊞ Q ⟶ B) x) +
        (biprod.inr : Q ⟶ B ⊞ Q) ((biprod.snd : B ⊞ Q ⟶ Q) x) = x at htot
    rw [show (biprod.snd : B ⊞ Q ⟶ Q) x = 0 from hx, map_zero, add_zero] at htot
    exact htot
  mono_f := inferInstance
  epi_g := inferInstance }

-- Claim 2: Theorem 3.1 (ATT characterization of tilting torsion classes)

def claim_2 : Prop :=
  ∀ (A : Type u) [Ring A] (C : ModA A → Prop),
    IsTorsionClass C →
    ((∃ T : ModA A, IsTilting T ∧ ∀ M, C M ↔ InGen T M) ↔
      ∀ M : ModA A, HasSpecialPreenvelope C M)

theorem prove_claim_2 : claim_2 := by
  intro A _ C hTors
  constructor
  · rintro ⟨T, hT, hCT⟩ M
    obtain ⟨T₀, T₁, φ, π, hφπ, hT₀, hT₁, hS, _⟩ := tilting_has_T3 hT
    obtain ⟨I, pM, hpM⟩ := epi_from_coprod_regMod M
    let AI : ModA A := ∐ fun _ : I => regMod A
    let T₀I : ModA A := ∐ fun _ : I => T₀
    let T₁I : ModA A := ∐ fun _ : I => T₁
    let φI : AI ⟶ T₀I := Limits.Sigma.map fun _ : I => φ
    let πI : T₀I ⟶ T₁I := Limits.Sigma.map fun _ : I => π
    have hφIπI : φI ≫ πI = 0 := by
      apply Sigma.hom_ext; intro i
      have h1 : Sigma.ι (fun _ : I => regMod A) i ≫ φI = φ ≫ Sigma.ι (fun _ : I => T₀) i := by
        simp [φI, Limits.Sigma.map]
      have h2 : Sigma.ι (fun _ : I => T₀) i ≫ πI = π ≫ Sigma.ι (fun _ : I => T₁) i := by
        simp [πI, Limits.Sigma.map]
      rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc, hφπ, Limits.zero_comp, Limits.comp_zero]
    haveI : Mono φ := hS.mono_f
    haveI : Epi π := hS.epi_g
    haveI : Mono φI := coprod_mono_of_mono φ I
    haveI : Epi πI := coprod_epi_of_epi π I
    have hExI : (ShortComplex.mk φI πI hφIπI).Exact := coprod_exact_of_exact φ π hφπ hS.exact I
    let B : ModA A := pushoutObj pM φI
    let φM : M ⟶ B := pushoutInl pM φI
    let πM : B ⟶ T₁I := pushoutCokerMap pM φI πI hφIπI
    have hSM : (ShortComplex.mk φM πM (pushoutInl_cokerMap pM φI πI hφIπI)).ShortExact := {
      exact := pushoutCoker_exact pM φI πI hφIπI hExI
      mono_f := pushoutInl_mono pM φI
      epi_g := pushoutCoker_epi pM φI πI hφIπI }
    haveI : Epi (pushoutInr pM φI) := pushoutInr_epi pM φI
    have hB_C : C B := by
      rw [hCT]
      exact inGen_of_epi (inGen_coprod (fun _ : I => T₀) (fun _ => inGen_of_inAdd hT₀)) (pushoutInr pM φI)
    have hT₁I_perp : ∀ X, C X → InPerpOne T₁I X := fun X hX =>
      inPerpOne_coprod_left I (inPerpOne_inAdd_left hT₁ ((hT X).1 ((hCT X).1 hX)))
    exact ⟨B, T₁I, φM, πM, pushoutInl_cokerMap pM φI πI hφIπI, hSM, hB_C, hT₁I_perp⟩
  · intro hpre
    obtain ⟨B, Q, φ, π, hφπ, hS, hBC, hQperp⟩ := hpre (regMod A)
    haveI : Epi π := hS.epi_g
    have hQC : C Q := isTorsionClass_closed_epi hTors hBC π
    let T : ModA A := B ⊞ Q
    have hTC : C T := isTorsionClass_closed_ext hTors (biprod_shortExact B Q) hBC hQC
    have hCT : ∀ M, C M ↔ InGen T M := by
      intro M
      constructor
      · intro hMC
        obtain ⟨I, pM, hpM⟩ := epi_from_coprod_regMod M
        have hcomp : ∀ i : I, ∃ g_i : B ⟶ M, φ ≫ g_i = Sigma.ι (fun _ : I => regMod A) i ≫ pM := by
          intro i
          have h0 : hS.extClass.comp (Abelian.Ext.mk₀ (Sigma.ι (fun _ : I => regMod A) i ≫ pM)) (add_zero 1) = 0 :=
            hQperp M hMC _
          obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS M
            (Abelian.Ext.mk₀ (Sigma.ι (fun _ : I => regMod A) i ≫ pM)) (add_zero 1) h0
          obtain ⟨g, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x₂
          refine ⟨g, ?_⟩
          have h1 : Abelian.Ext.mk₀ (φ ≫ g) = Abelian.Ext.mk₀ (Sigma.ι (fun _ : I => regMod A) i ≫ pM) := by
            simpa [Abelian.Ext.mk₀_comp_mk₀] using hx₂
          exact Abelian.Ext.homEquiv₀.symm.injective h1
        choose g hg using hcomp
        have hfac : (Limits.Sigma.map fun _ : I => φ) ≫ Sigma.desc g = pM := by
          apply Sigma.hom_ext; intro i; simpa using hg i
        have hdg_epi : Epi (Sigma.desc g) := epi_of_epi_fac hfac
        have hBgen : InGen T B := inGen_of_inAdd (inAdd_of_isDirectSummand ⟨biprod.inl, biprod.fst, by simp⟩ (inAdd_self T))
        exact inGen_of_epi (inGen_coprod (fun _ : I => B) (fun _ => hBgen)) (Sigma.desc g)
      · intro hMgen
        rcases (inGen_iff_exists_coprod T M).1 hMgen with ⟨I, f, hf⟩
        exact isTorsionClass_closed_epi hTors (isTorsionClass_closed_coprod hTors (fun _ : I => T) (fun _ => hTC)) f
    refine ⟨T, ?_, hCT⟩
    intro M
    constructor
    · intro hMgen
      have hMC : C M := (hCT M).2 hMgen
      have hBperp : InPerpOne B M :=
        inPerpOne_ext_left hS (inPerpOne_of_projective (regMod A) M) (hQperp M hMC)
      exact inPerpOne_ext_left (biprod_shortExact B Q) hBperp (hQperp M hMC)
    · intro hMperp
      have hQM : InPerpOne Q M :=
        inPerpOne_of_isDirectSummand_left ⟨biprod.inr, biprod.snd, by simp⟩ hMperp
      obtain ⟨I, pM, hpM⟩ := epi_from_coprod_regMod M
      have hcomp : ∀ i : I, ∃ g_i : B ⟶ M, φ ≫ g_i = Sigma.ι (fun _ : I => regMod A) i ≫ pM := by
        intro i
        have h0 : hS.extClass.comp (Abelian.Ext.mk₀ (Sigma.ι (fun _ : I => regMod A) i ≫ pM)) (add_zero 1) = 0 :=
          hQM _
        obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS M
          (Abelian.Ext.mk₀ (Sigma.ι (fun _ : I => regMod A) i ≫ pM)) (add_zero 1) h0
        obtain ⟨g, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x₂
        refine ⟨g, ?_⟩
        have h1 : Abelian.Ext.mk₀ (φ ≫ g) = Abelian.Ext.mk₀ (Sigma.ι (fun _ : I => regMod A) i ≫ pM) := by
          simpa [Abelian.Ext.mk₀_comp_mk₀] using hx₂
        exact Abelian.Ext.homEquiv₀.symm.injective h1
      choose g hg using hcomp
      have hfac : (Limits.Sigma.map fun _ : I => φ) ≫ Sigma.desc g = pM := by
        apply Sigma.hom_ext; intro i; simpa using hg i
      have hdg_epi : Epi (Sigma.desc g) := epi_of_epi_fac hfac
      have hBgen : InGen T B := inGen_of_inAdd (inAdd_of_isDirectSummand ⟨biprod.inl, biprod.fst, by simp⟩ (inAdd_self T))
      exact inGen_of_epi (inGen_coprod (fun _ : I => B) (fun _ => hBgen)) (Sigma.desc g)

-- Quotient ring A / Ann(T) transfer helpers (for Lemma 3.4, Prop 3.5, Thm 3.6, Prop 3.13)

def quotMap {A : Type u} [Ring A] (T : ModA A) : A →+* QuotAnn T :=
  (annIdeal T).ringCon.mk'

def quotMapOp {A : Type u} [Ring A] (T : ModA A) : Aᵐᵒᵖ →+* (QuotAnn T)ᵐᵒᵖ where
  toFun r := MulOpposite.op (quotMap T (MulOpposite.unop r))
  map_one' := by simp [quotMap]
  map_mul' x y := by
    change MulOpposite.op (quotMap T (MulOpposite.unop y * MulOpposite.unop x)) = _
    rw [map_mul, MulOpposite.op_mul]
  map_zero' := by simp [quotMap]
  map_add' x y := by
    change MulOpposite.op (quotMap T (MulOpposite.unop x + MulOpposite.unop y)) = _
    rw [map_add, MulOpposite.op_add]

lemma quotMapOp_surjective {A : Type u} [Ring A] (T : ModA A) :
    Function.Surjective (quotMapOp T) := by
  intro q
  induction q using MulOpposite.rec' with | h q =>
  induction q using Quotient.inductionOn' with | h a =>
  exact ⟨MulOpposite.op a, rfl⟩

def IsAnnihilatedBy {A : Type u} [Ring A] (T M : ModA A) : Prop :=
  ∀ a ∈ annIdeal T, ∀ m : M, MulOpposite.op a • m = 0

def restrictFromQuot {A : Type u} [Ring A] (T : ModA A) (M : ModA (QuotAnn T)) : ModA A :=
  let _ := Module.compHom M (quotMapOp T)
  ModuleCat.of Aᵐᵒᵖ M

def restrictHom {A : Type u} [Ring A] (T : ModA A) {M N : ModA (QuotAnn T)} (f : M ⟶ N) :
    restrictFromQuot T M ⟶ restrictFromQuot T N :=
  ModuleCat.ofHom (X := restrictFromQuot T M) (Y := restrictFromQuot T N)
    { toFun := fun (m : M) => (f m : N)
      map_add' := fun (x y : M) => map_add f.hom x y
      map_smul' := fun r (m : M) => map_smul f.hom (quotMapOp T r) m }

lemma mono_comp3 {A : Type u} [Ring A] {W X Y Z : ModA A}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) [Mono f] [Mono g] [Mono h] : Mono (f ≫ g ≫ h) :=
  letI : Mono (g ≫ h) := mono_comp g h
  mono_comp f (g ≫ h)

lemma epi_comp3 {A : Type u} [Ring A] {W X Y Z : ModA A}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) [Epi f] [Epi g] [Epi h] : Epi (f ≫ g ≫ h) :=
  letI : Epi (g ≫ h) := epi_comp g h
  epi_comp f (g ≫ h)

def unrestrictHom {A : Type u} [Ring A] (T : ModA A) {M N : ModA (QuotAnn T)}
    (f : restrictFromQuot T M ⟶ restrictFromQuot T N) : M ⟶ N :=
  ModuleCat.ofHom (X := M) (Y := N)
    { toFun := fun (m : M) => (f (m : restrictFromQuot T M) : N)
      map_add' := fun (x y : M) => map_add f.hom (x : restrictFromQuot T M) (y : restrictFromQuot T M)
      map_smul' := fun q (m : M) => by
        obtain ⟨r, rfl⟩ := quotMapOp_surjective T q
        exact f.hom.map_smul' r m }

lemma restrictHom_unrestrictHom {A : Type u} [Ring A] (T : ModA A) {M N : ModA (QuotAnn T)}
    (f : restrictFromQuot T M ⟶ restrictFromQuot T N) :
    restrictHom T (unrestrictHom T f) = f := by
  ext m; rfl

lemma unrestrictHom_restrictHom {A : Type u} [Ring A] (T : ModA A) {M N : ModA (QuotAnn T)}
    (f : M ⟶ N) :
    unrestrictHom T (restrictHom T f) = f := by
  ext m; rfl

lemma restrictHom_id {A : Type u} [Ring A] (T : ModA A) (M : ModA (QuotAnn T)) :
    restrictHom T (𝟙 M) = 𝟙 (restrictFromQuot T M) := by
  ext m; rfl

lemma restrictHom_comp {A : Type u} [Ring A] (T : ModA A) {M N K : ModA (QuotAnn T)}
    (f : M ⟶ N) (g : N ⟶ K) :
    restrictHom T (f ≫ g) = restrictHom T f ≫ restrictHom T g := by
  ext m; rfl

lemma restrictFromQuot_annihilated {A : Type u} [Ring A] (T : ModA A) (M : ModA (QuotAnn T)) :
    IsAnnihilatedBy T (restrictFromQuot T M) := by
  intro a ha m
  let m' : M := m
  change MulOpposite.op (quotMap T a) • m' = 0
  have h0 : quotMap T a = 0 := Quotient.sound' ((annIdeal T).mem_iff a |>.1 ha)
  rw [h0, MulOpposite.op_zero, zero_smul]

def liftModToEndOp {A : Type u} [Ring A] (T M : ModA A) (hM : IsAnnihilatedBy T M) :
    QuotAnn T →+* (AddMonoid.End M)ᵐᵒᵖ :=
  RingCon.lift (annIdeal T).ringCon
    { toFun := fun a => MulOpposite.op (Module.toAddMonoidEnd Aᵐᵒᵖ M (MulOpposite.op a))
      map_one' := by simp
      map_mul' := fun x y => by simp [MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun x y => by simp [MulOpposite.op_add] }
    (fun {x y} hxy => by
      have hsub : x - y ∈ annIdeal T := ((annIdeal T).rel_iff x y).1 hxy
      change MulOpposite.op (Module.toAddMonoidEnd Aᵐᵒᵖ M (MulOpposite.op x)) =
        MulOpposite.op (Module.toAddMonoidEnd Aᵐᵒᵖ M (MulOpposite.op y))
      congr 1
      ext m
      have h0 : MulOpposite.op (x - y) • m = 0 := hM (x - y) hsub m
      rw [MulOpposite.op_sub, sub_smul, sub_eq_zero] at h0
      exact h0)

def liftToQuotModule {A : Type u} [Ring A] (T M : ModA A) (hM : IsAnnihilatedBy T M) :
    Module (QuotAnn T)ᵐᵒᵖ M :=
  Module.compHom (R := AddMonoid.End M) M
    { toFun := fun q => MulOpposite.unop (liftModToEndOp T M hM (MulOpposite.unop q))
      map_one' := by simp
      map_mul' := fun x y => by
        change MulOpposite.unop (liftModToEndOp T M hM (MulOpposite.unop y * MulOpposite.unop x)) = _
        rw [map_mul, MulOpposite.unop_mul]
      map_zero' := by simp
      map_add' := fun x y => by simp }

def liftToQuot {A : Type u} [Ring A] (T M : ModA A) (hM : IsAnnihilatedBy T M) : ModA (QuotAnn T) :=
  let _ := liftToQuotModule T M hM
  ModuleCat.of (QuotAnn T)ᵐᵒᵖ M

def restrictLiftIso {A : Type u} [Ring A] (T M : ModA A) (hM : IsAnnihilatedBy T M) :
    restrictFromQuot T (liftToQuot T M hM) ≅ M where
  hom := ModuleCat.ofHom (X := restrictFromQuot T (liftToQuot T M hM)) (Y := M)
    { toFun := fun (m : M) => m
      map_add' := fun _ _ => rfl
      map_smul' := fun r m => by
        induction r using MulOpposite.rec' with | h a =>
        rfl }
  inv := ModuleCat.ofHom (X := M) (Y := restrictFromQuot T (liftToQuot T M hM))
    { toFun := fun (m : M) => m
      map_add' := fun _ _ => rfl
      map_smul' := fun r m => by
        induction r using MulOpposite.rec' with | h a =>
        rfl }
  hom_inv_id := by ext m; rfl
  inv_hom_id := by ext m; rfl

def restrictModOverQuotIso {A : Type u} [Ring A] (T : ModA A) :
    restrictFromQuot T (modOverQuot T) ≅ T where
  hom := ModuleCat.ofHom (X := restrictFromQuot T (modOverQuot T)) (Y := T)
    { toFun := fun (t : T) => t
      map_add' := fun _ _ => rfl
      map_smul' := fun r t => by
        induction r using MulOpposite.rec' with | h a =>
        rfl }
  inv := ModuleCat.ofHom (X := T) (Y := restrictFromQuot T (modOverQuot T))
    { toFun := fun (t : T) => t
      map_add' := fun _ _ => rfl
      map_smul' := fun r t => by
        induction r using MulOpposite.rec' with | h a =>
        rfl }
  hom_inv_id := by ext t; rfl
  inv_hom_id := by ext t; rfl

lemma isAnnihilatedBy_self {A : Type u} [Ring A] (T : ModA A) : IsAnnihilatedBy T T :=
  fun a ha t => by simpa using ha t

lemma isAnnihilatedBy_of_epi {A : Type u} [Ring A] {T M N : ModA A}
    (hM : IsAnnihilatedBy T M) (f : M ⟶ N) [Epi f] : IsAnnihilatedBy T N := by
  intro a ha n
  obtain ⟨m, rfl⟩ := ((ModuleCat.epi_iff_surjective f).1 inferInstance) n
  change MulOpposite.op a • f.hom m = 0
  rw [← f.hom.map_smul (MulOpposite.op a) m, hM a ha m, f.hom.map_zero]

lemma isAnnihilatedBy_coprod {A : Type u} [Ring A] {T : ModA A} {I : Type u}
    (X : I → ModA A) (hX : ∀ i, IsAnnihilatedBy T (X i)) : IsAnnihilatedBy T (∐ X) := by
  let copX : ModA A := ∐ X
  let S : Submodule Aᵐᵒᵖ copX := {
    carrier := {y | ∀ a ∈ annIdeal T, MulOpposite.op a • y = 0}
    zero_mem' := fun a _ => smul_zero _
    add_mem' := fun {y₁ y₂} h₁ h₂ a ha => by rw [smul_add, h₁ a ha, h₂ a ha, add_zero]
    smul_mem' := fun r y hy a ha => by
      induction r using MulOpposite.rec' with | h b =>
      have hba : b * a ∈ annIdeal T := (annIdeal T).mul_mem_left b a ha
      have hmul : MulOpposite.op a • (MulOpposite.op b • y) = MulOpposite.op (b * a) • y := by
        rw [MulOpposite.op_mul, mul_smul]
      rw [hmul, hy (b * a) hba] }
  have hQ0 : (ModuleCat.ofHom S.mkQ : copX ⟶ ModuleCat.of Aᵐᵒᵖ (copX ⧸ S)) = 0 := by
    apply Sigma.hom_ext
    intro i
    ext x
    change S.mkQ (Sigma.ι X i x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    intro a ha
    have h1 : MulOpposite.op a • (Sigma.ι X i x) = Sigma.ι X i (MulOpposite.op a • x) :=
      ((Sigma.ι X i).hom.map_smul (MulOpposite.op a) x).symm
    rw [h1, hX i a ha x, (Sigma.ι X i).hom.map_zero]
  intro a ha y
  have hy0 : S.mkQ y = 0 := congrArg (fun h : copX ⟶ ModuleCat.of Aᵐᵒᵖ (copX ⧸ S) => h y) hQ0
  exact ((Submodule.Quotient.mk_eq_zero S).1 hy0) a ha

lemma isAnnihilatedBy_inGen {A : Type u} [Ring A] {T M : ModA A} (hM : InGen T M) :
    IsAnnihilatedBy T M := by
  rcases (inGen_iff_exists_coprod T M).1 hM with ⟨I, f, hf⟩
  exact isAnnihilatedBy_of_epi (isAnnihilatedBy_coprod (fun _ : I => T) (fun _ => isAnnihilatedBy_self T)) f

noncomputable def restrictCoprodIso {A : Type u} [Ring A] (T : ModA A) {I : Type u}
    (X : I → ModA (QuotAnn T)) :
    (∐ fun i : I => restrictFromQuot T (X i)) ≅ restrictFromQuot T (∐ X) := by
  let Y : ModA A := ∐ fun i : I => restrictFromQuot T (X i)
  have hY : IsAnnihilatedBy T Y :=
    isAnnihilatedBy_coprod _ (fun i => restrictFromQuot_annihilated T (X i))
  let Yq : ModA (QuotAnn T) := liftToQuot T Y hY
  let eY : restrictFromQuot T Yq ≅ Y := restrictLiftIso T Y hY
  let toMap : Y ⟶ restrictFromQuot T (∐ X) :=
    Sigma.desc fun i => restrictHom T (Sigma.ι X i)
  let invQ : (∐ X) ⟶ Yq :=
    Sigma.desc fun i => unrestrictHom T (Sigma.ι (fun j => restrictFromQuot T (X j)) i ≫ eY.inv)
  let invMap : restrictFromQuot T (∐ X) ⟶ Y := restrictHom T invQ ≫ eY.hom
  refine { hom := toMap, inv := invMap, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply Sigma.hom_ext
    intro i
    have h1 : Sigma.ι (fun j => restrictFromQuot T (X j)) i ≫ toMap = restrictHom T (Sigma.ι X i) := by
      simp [toMap]
    calc Sigma.ι (fun j => restrictFromQuot T (X j)) i ≫ toMap ≫ invMap
        = (Sigma.ι (fun j => restrictFromQuot T (X j)) i ≫ toMap) ≫ invMap := (Category.assoc _ _ _).symm
      _ = restrictHom T (Sigma.ι X i) ≫ restrictHom T invQ ≫ eY.hom := by rw [h1]
      _ = (restrictHom T (Sigma.ι X i) ≫ restrictHom T invQ) ≫ eY.hom := (Category.assoc _ _ _).symm
      _ = restrictHom T (Sigma.ι X i ≫ invQ) ≫ eY.hom := by rw [← restrictHom_comp]
      _ = restrictHom T (unrestrictHom T (Sigma.ι (fun j => restrictFromQuot T (X j)) i ≫ eY.inv)) ≫ eY.hom := by
          simp [invQ]
      _ = (Sigma.ι (fun j => restrictFromQuot T (X j)) i ≫ eY.inv) ≫ eY.hom := by rw [restrictHom_unrestrictHom]
      _ = Sigma.ι (fun j => restrictFromQuot T (X j)) i ≫ 𝟙 Y := by rw [Category.assoc, eY.inv_hom_id]
  · rw [← restrictHom_id]
    have hcomp : invMap ≫ toMap = restrictHom T (invQ ≫ unrestrictHom T (eY.hom ≫ toMap)) := by
      rw [restrictHom_comp, restrictHom_unrestrictHom, Category.assoc]
    rw [hcomp]
    congr 1
    apply Sigma.hom_ext
    intro i
    rw [← unrestrictHom_restrictHom T (Sigma.ι X i ≫ _), ← unrestrictHom_restrictHom T (Sigma.ι X i ≫ 𝟙 _)]
    congr 1
    simp only [restrictHom_comp, restrictHom_id, Category.comp_id]
    have h1 : restrictHom T (Sigma.ι X i) ≫ restrictHom T invQ =
        Sigma.ι (fun j => restrictFromQuot T (X j)) i ≫ eY.inv := by
      rw [← restrictHom_comp]
      simp [invQ, restrictHom_unrestrictHom]
    rw [← Category.assoc, h1, Category.assoc, restrictHom_unrestrictHom, eY.inv_hom_id_assoc]
    simp [toMap]

lemma restrictHom_epi_iff {A : Type u} [Ring A] (T : ModA A) {M N : ModA (QuotAnn T)} (f : M ⟶ N) :
    Epi (restrictHom T f) ↔ Epi f := by
  rw [ModuleCat.epi_iff_surjective, ModuleCat.epi_iff_surjective]
  rfl

lemma restrictHom_mono_iff {A : Type u} [Ring A] (T : ModA A) {M N : ModA (QuotAnn T)} (f : M ⟶ N) :
    Mono (restrictHom T f) ↔ Mono f := by
  rw [ModuleCat.mono_iff_injective, ModuleCat.mono_iff_injective]
  rfl

lemma restrictHom_exact_iff {A : Type u} [Ring A] (T : ModA A) {X Y Z : ModA (QuotAnn T)}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0) :
    (ShortComplex.mk (restrictHom T f) (restrictHom T g) (by
      rw [← restrictHom_comp, hfg]; ext; rfl)).Exact ↔ (ShortComplex.mk f g hfg).Exact := by
  rw [ShortComplex.moduleCat_exact_iff, ShortComplex.moduleCat_exact_iff]
  rfl

lemma inAdd_quot_iff {A : Type u} [Ring A] (T : ModA A) (M : ModA (QuotAnn T)) :
    InAdd (modOverQuot T) M ↔ InAdd T (restrictFromQuot T M) := by
  let eT := restrictModOverQuotIso T
  constructor
  · rintro ⟨I, i, p, hip⟩
    let eCop : (∐ fun _ : I => T) ≅ restrictFromQuot T (∐ fun _ : I => modOverQuot T) :=
      (Limits.Sigma.mapIso fun _ : I => eT.symm) ≪≫ restrictCoprodIso T (fun _ : I => modOverQuot T)
    refine ⟨I, restrictHom T i ≫ eCop.inv, eCop.hom ≫ restrictHom T p, ?_⟩
    rw [Category.assoc, eCop.inv_hom_id_assoc, ← restrictHom_comp, hip, restrictHom_id]
  · rintro ⟨I, i, p, hip⟩
    let eCop : (∐ fun _ : I => T) ≅ restrictFromQuot T (∐ fun _ : I => modOverQuot T) :=
      (Limits.Sigma.mapIso fun _ : I => eT.symm) ≪≫ restrictCoprodIso T (fun _ : I => modOverQuot T)
    refine ⟨I, unrestrictHom T (i ≫ eCop.hom), unrestrictHom T (eCop.inv ≫ p), ?_⟩
    rw [← unrestrictHom_restrictHom T (_ ≫ _), ← unrestrictHom_restrictHom T (𝟙 M)]
    congr 1
    rw [restrictHom_comp, restrictHom_unrestrictHom, restrictHom_unrestrictHom,
      Category.assoc, eCop.hom_inv_id_assoc, hip, restrictHom_id]

lemma inGen_quot_iff {A : Type u} [Ring A] (T : ModA A) (M : ModA (QuotAnn T)) :
    InGen (modOverQuot T) M ↔ InGen T (restrictFromQuot T M) := by
  let eT := restrictModOverQuotIso T
  rw [inGen_iff_exists_coprod, inGen_iff_exists_coprod]
  constructor
  · rintro ⟨I, f, hf⟩
    let eCop : (∐ fun _ : I => T) ≅ restrictFromQuot T (∐ fun _ : I => modOverQuot T) :=
      (Limits.Sigma.mapIso fun _ : I => eT.symm) ≪≫ restrictCoprodIso T (fun _ : I => modOverQuot T)
    haveI : Epi (restrictHom T f) := (restrictHom_epi_iff T f).2 hf
    exact ⟨I, eCop.hom ≫ restrictHom T f, epi_comp _ _⟩
  · rintro ⟨I, f, hf⟩
    let eCop : (∐ fun _ : I => T) ≅ restrictFromQuot T (∐ fun _ : I => modOverQuot T) :=
      (Limits.Sigma.mapIso fun _ : I => eT.symm) ≪≫ restrictCoprodIso T (fun _ : I => modOverQuot T)
    refine ⟨I, unrestrictHom T (eCop.inv ≫ f), ?_⟩
    rw [← restrictHom_epi_iff T, restrictHom_unrestrictHom]
    exact epi_comp _ _

lemma inPres_quot_iff {A : Type u} [Ring A] (T : ModA A) (M : ModA (QuotAnn T)) :
    InPres (modOverQuot T) M ↔ InPres T (restrictFromQuot T M) := by
  constructor
  · rintro ⟨T₁, T₀, f, g, hfg, hT₁, hT₀, hEx, hEpi⟩
    refine ⟨restrictFromQuot T T₁, restrictFromQuot T T₀, restrictHom T f, restrictHom T g,
      by rw [← restrictHom_comp, hfg]; ext; rfl,
      (inAdd_quot_iff T T₁).1 hT₁, (inAdd_quot_iff T T₀).1 hT₀,
      (restrictHom_exact_iff T f g hfg).2 hEx, (restrictHom_epi_iff T g).2 hEpi⟩
  · rintro ⟨T₁, T₀, f, g, hfg, hT₁, hT₀, hEx, hEpi⟩
    have hA₁ : IsAnnihilatedBy T T₁ := isAnnihilatedBy_inGen (inGen_of_inAdd hT₁)
    have hA₀ : IsAnnihilatedBy T T₀ := isAnnihilatedBy_inGen (inGen_of_inAdd hT₀)
    let T₁q := liftToQuot T T₁ hA₁
    let T₀q := liftToQuot T T₀ hA₀
    let e₁ := restrictLiftIso T T₁ hA₁
    let e₀ := restrictLiftIso T T₀ hA₀
    let fq : T₁q ⟶ T₀q := unrestrictHom T (e₁.hom ≫ f ≫ e₀.inv)
    let gq : T₀q ⟶ M := unrestrictHom T (e₀.hom ≫ g)
    have hfgq : fq ≫ gq = 0 := by
      apply (show Function.Injective (restrictHom T (M := T₁q) (N := M)) from
        fun u v h => by rw [← unrestrictHom_restrictHom T u, ← unrestrictHom_restrictHom T v, h])
      rw [restrictHom_comp, restrictHom_unrestrictHom, restrictHom_unrestrictHom]
      simp [Category.assoc, e₀.inv_hom_id_assoc, hfg]
      ext; rfl
    refine ⟨T₁q, T₀q, fq, gq, hfgq, ?_, ?_, ?_, ?_⟩
    · rw [inAdd_quot_iff]; exact inAdd_of_iso e₁ hT₁
    · rw [inAdd_quot_iff]; exact inAdd_of_iso e₀ hT₀
    · rw [← restrictHom_exact_iff T fq gq hfgq]
      rw [ShortComplex.moduleCat_exact_iff] at hEx ⊢
      intro x hx
      have hgx : g (e₀.hom x) = 0 := hx
      obtain ⟨y, hy⟩ := hEx (e₀.hom x) hgx
      refine ⟨e₁.inv y, ?_⟩
      change e₀.inv (f (e₁.hom (e₁.inv y))) = x
      have h1 : e₁.hom (e₁.inv y) = y := congrArg (fun h : T₁ ⟶ T₁ => h y) e₁.inv_hom_id
      rw [h1, hy]
      exact congrArg (fun h : restrictFromQuot T T₀q ⟶ restrictFromQuot T T₀q => h x) e₀.hom_inv_id
    · rw [← restrictHom_epi_iff T gq, restrictHom_unrestrictHom]
      exact epi_comp _ _

lemma isStarModule_quot_iff {A : Type u} [Ring A] (T : ModA A) :
    IsStarModule (modOverQuot T) ↔ IsStarModule T := by
  let eT := restrictModOverQuotIso T
  constructor
  · rintro ⟨hgp, hex⟩
    constructor
    · intro M
      constructor
      · intro hM
        have hAM := isAnnihilatedBy_inGen hM
        let Mq := liftToQuot T M hAM
        let eM := restrictLiftIso T M hAM
        have hMq : InGen (modOverQuot T) Mq := (inGen_quot_iff T Mq).2 (inGen_of_iso eM.symm hM)
        have hP : InPres T (restrictFromQuot T Mq) := (inPres_quot_iff T Mq).1 ((hgp Mq).1 hMq)
        rcases hP with ⟨T₁, T₀, f, g, hfg, hT₁, hT₀, hEx, hEpi⟩
        refine ⟨T₁, T₀, f, g ≫ eM.hom, by rw [reassoc_of% hfg, Limits.zero_comp], hT₁, hT₀, ?_, epi_comp _ _⟩
        rw [ShortComplex.moduleCat_exact_iff] at hEx ⊢
        intro x hx
        have hgx : g x = 0 := (ModuleCat.mono_iff_injective eM.hom).1 inferInstance (by simpa using hx)
        exact hEx x hgx
      · exact inPres_le_inGen
    · intro S hS h1 h2 h3 f
      have hA₁ := isAnnihilatedBy_inGen h1
      have hA₂ := isAnnihilatedBy_inGen h2
      have hA₃ := isAnnihilatedBy_inGen h3
      let X₁q := liftToQuot T S.X₁ hA₁
      let X₂q := liftToQuot T S.X₂ hA₂
      let X₃q := liftToQuot T S.X₃ hA₃
      let e₁ := restrictLiftIso T S.X₁ hA₁
      let e₂ := restrictLiftIso T S.X₂ hA₂
      let e₃ := restrictLiftIso T S.X₃ hA₃
      let fq : X₁q ⟶ X₂q := unrestrictHom T (e₁.hom ≫ S.f ≫ e₂.inv)
      let gq : X₂q ⟶ X₃q := unrestrictHom T (e₂.hom ≫ S.g ≫ e₃.inv)
      have hfgq : fq ≫ gq = 0 := by
        apply (show Function.Injective (restrictHom T (M := X₁q) (N := X₃q)) from
          fun u v h => by rw [← unrestrictHom_restrictHom T u, ← unrestrictHom_restrictHom T v, h])
        rw [restrictHom_comp, restrictHom_unrestrictHom, restrictHom_unrestrictHom]
        simp [Category.assoc, e₂.inv_hom_id_assoc, S.zero_assoc]
        ext; rfl
      have hSq : (ShortComplex.mk fq gq hfgq).ShortExact := {
        exact := by
          rw [← restrictHom_exact_iff T fq gq hfgq, ShortComplex.moduleCat_exact_iff]
          intro x hx
          have hgx : S.g (e₂.hom x) = 0 :=
            (ModuleCat.mono_iff_injective e₃.inv).1 inferInstance (by simpa [gq, restrictHom_unrestrictHom] using hx)
          obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS.exact (e₂.hom x) hgx
          refine ⟨e₁.inv y, ?_⟩
          change e₂.inv (S.f (e₁.hom (e₁.inv y))) = x
          have h1' : e₁.hom (e₁.inv y) = y := congrArg (fun h : S.X₁ ⟶ S.X₁ => h y) e₁.inv_hom_id
          rw [h1', hy]
          exact congrArg (fun h : restrictFromQuot T X₂q ⟶ restrictFromQuot T X₂q => h x) e₂.hom_inv_id
        mono_f := by
          rw [← restrictHom_mono_iff T fq, restrictHom_unrestrictHom]
          haveI := hS.mono_f
          exact mono_comp3 _ _ _
        epi_g := by
          rw [← restrictHom_epi_iff T gq, restrictHom_unrestrictHom]
          haveI := hS.epi_g
          exact epi_comp3 _ _ _ }
      let f' : modOverQuot T ⟶ X₃q := unrestrictHom T (eT.hom ≫ f ≫ e₃.inv)
      obtain ⟨g', hg'⟩ := hex (ShortComplex.mk fq gq hfgq) hSq
        ((inGen_quot_iff T X₁q).2 (inGen_of_iso e₁.symm h1))
        ((inGen_quot_iff T X₂q).2 (inGen_of_iso e₂.symm h2))
        ((inGen_quot_iff T X₃q).2 (inGen_of_iso e₃.symm h3)) f'
      refine ⟨eT.inv ≫ restrictHom T g' ≫ e₂.hom, ?_⟩
      have hcomp := congrArg (restrictHom T) hg'
      rw [restrictHom_comp, restrictHom_unrestrictHom, restrictHom_unrestrictHom] at hcomp
      calc (eT.inv ≫ restrictHom T g' ≫ e₂.hom) ≫ S.g
          = eT.inv ≫ (restrictHom T g' ≫ e₂.hom ≫ S.g ≫ e₃.inv) ≫ e₃.hom := by simp [Category.assoc]
        _ = eT.inv ≫ (eT.hom ≫ f ≫ e₃.inv) ≫ e₃.hom := by rw [hcomp]
        _ = f := by simp [Category.assoc]
  · rintro ⟨hgp, hex⟩
    constructor
    · intro M
      rw [inGen_quot_iff, inPres_quot_iff]
      exact hgp (restrictFromQuot T M)
    · intro S hS h1 h2 h3 f
      let S' : ShortComplex (ModA A) := ShortComplex.mk (restrictHom T S.f) (restrictHom T S.g) (by
        rw [← restrictHom_comp, S.zero]; ext; rfl)
      have hS' : S'.ShortExact := {
        exact := (restrictHom_exact_iff T S.f S.g S.zero).2 hS.exact
        mono_f := (restrictHom_mono_iff T S.f).2 hS.mono_f
        epi_g := (restrictHom_epi_iff T S.g).2 hS.epi_g }
      obtain ⟨g, hg⟩ := hex S' hS' ((inGen_quot_iff T S.X₁).1 h1) ((inGen_quot_iff T S.X₂).1 h2)
        ((inGen_quot_iff T S.X₃).1 h3) (eT.inv ≫ restrictHom T f)
      refine ⟨unrestrictHom T (eT.hom ≫ g), ?_⟩
      apply (show Function.Injective (restrictHom T (M := modOverQuot T) (N := S.X₃)) from
        fun u v h => by rw [← unrestrictHom_restrictHom T u, ← unrestrictHom_restrictHom T v, h])
      rw [restrictHom_comp, restrictHom_unrestrictHom, Category.assoc]
      change eT.hom ≫ g ≫ S'.g = restrictHom T f
      rw [hg, eT.hom_inv_id_assoc]

lemma isFinendo_quot_iff {A : Type u} [Ring A] (T : ModA A) :
    IsFinendo (modOverQuot T) ↔ IsFinendo T := by
  let eT := restrictModOverQuotIso T
  have hequiv : ∀ (S : Finset T),
      Submodule.span (Module.End (QuotAnn T)ᵐᵒᵖ (modOverQuot T)) (S : Set (modOverQuot T)) = ⊤ ↔
      Submodule.span (Module.End Aᵐᵒᵖ T) (S : Set T) = ⊤ := by
    intro S
    have hmem : ∀ (t : T),
        (t : modOverQuot T) ∈ Submodule.span (Module.End (QuotAnn T)ᵐᵒᵖ (modOverQuot T)) (S : Set (modOverQuot T)) ↔
        t ∈ Submodule.span (Module.End Aᵐᵒᵖ T) (S : Set T) := by
      intro t
      rw [Submodule.mem_span_finset, Submodule.mem_span_finset]
      constructor
      · rintro ⟨c, hsupp, hc⟩
        refine ⟨fun s => (eT.inv ≫ restrictHom T (ModuleCat.ofHom (X := modOverQuot T) (Y := modOverQuot T) (c s)) ≫ eT.hom).hom, ?_, hc⟩
        intro s hs
        apply hsupp
        intro h0
        apply hs
        ext x
        change c s x = 0
        rw [h0]
        rfl
      · rintro ⟨c, hsupp, hc⟩
        refine ⟨fun s => (unrestrictHom T (eT.hom ≫ ModuleCat.ofHom (X := T) (Y := T) (c s) ≫ eT.inv)).hom, ?_, hc⟩
        intro s hs
        apply hsupp
        intro h0
        apply hs
        ext x
        change c s x = 0
        rw [h0]
        rfl
    constructor
    · intro h
      rw [Submodule.eq_top_iff'] at h ⊢
      intro t; exact (hmem t).1 (h t)
    · intro h
      rw [Submodule.eq_top_iff'] at h ⊢
      intro t; exact (hmem t).2 (h t)
  constructor
  · intro h
    obtain ⟨S, hS⟩ := h.fg_top
    exact ⟨⟨S, (hequiv S).1 hS⟩⟩
  · intro h
    obtain ⟨S, hS⟩ := h.fg_top
    exact ⟨⟨S, (hequiv S).2 hS⟩⟩

lemma isFaithful_modOverQuot {A : Type u} [Ring A] (T : ModA A) :
    IsFaithful (modOverQuot T) := by
  rw [IsFaithful, eq_bot_iff]
  intro q hq
  induction q using Quotient.inductionOn with | h a =>
  have ha : a ∈ annIdeal T := by
    intro t
    exact hq t
  have hq0 : Quotient.mk (annIdeal T).ringCon.toSetoid a = (0 : QuotAnn T) :=
    Quotient.sound ((annIdeal T).mem_iff a |>.1 ha)
  rw [hq0]
  exact (⊥ : TwoSidedIdeal (QuotAnn T)).zero_mem

lemma inPerpOne_quot_of_inPerpOne {A : Type u} [Ring A] {T : ModA A}
    {M N : ModA (QuotAnn T)} (h : InPerpOne (restrictFromQuot T M) (restrictFromQuot T N)) :
    InPerpOne M N := by
  apply ext1_eq_zero_of_ses_split'
  intro E f g hfg hS
  let S' : ShortComplex (ModA A) := ShortComplex.mk (restrictHom T f) (restrictHom T g) (by
    rw [← restrictHom_comp, hfg]; ext; rfl)
  have hS' : S'.ShortExact := {
    exact := (restrictHom_exact_iff T f g hfg).2 hS.exact
    mono_f := (restrictHom_mono_iff T f).2 hS.mono_f
    epi_g := (restrictHom_epi_iff T g).2 hS.epi_g }
  obtain ⟨s, hs⟩ := ses_splits_of_inPerpOne hS' h
  refine ⟨unrestrictHom T s, ?_⟩
  apply (show Function.Injective (restrictHom T (M := M) (N := M)) from
    fun u v h => by rw [← unrestrictHom_restrictHom T u, ← unrestrictHom_restrictHom T v, h])
  rw [restrictHom_comp, restrictHom_unrestrictHom, restrictHom_id]
  exact hs

-- Faithful finendo *-module is tilting, and tilting is finendo

lemma isFinendo_of_leftApprox_regMod {A : Type u} [Ring A] {T T₀ : ModA A}
    (hT₀ : InAdd T T₀) (φ : regMod A ⟶ T₀) (happrox : IsLeftApprox (InGen T) φ) :
    IsFinendo T := by
  classical
  rcases hT₀ with ⟨I, i, p, hip⟩
  let eCop := ModuleCat.coprodIsoDirectSum (fun _ : I => T)
  let x : DirectSum I (fun _ => T) := eCop.hom (i (φ (1 : Aᵐᵒᵖ)))
  let S : Finset T := x.support.image (fun j => x j)
  refine ⟨⟨S, ?_⟩⟩
  rw [Submodule.eq_top_iff']
  intro t
  rw [Submodule.mem_span_finset]
  obtain ⟨ft, hft⟩ := hom_regMod_of_elem (A := A) t
  obtain ⟨g, hg⟩ := happrox.2 T (inGen_self T) ft
  -- Extend g : T₀ ⟶ T to p ≫ g : ∐ T ⟶ T
  let G : ModuleCat.of Aᵐᵒᵖ (DirectSum I (fun _ => T)) ⟶ T := eCop.inv ≫ p ≫ g
  have hGt : G x = t := by
    have hx : eCop.inv x = i (φ (1 : Aᵐᵒᵖ)) := by
      have := congrArg (fun h : (∐ fun _ : I => T) ⟶ (∐ fun _ : I => T) => h (i (φ (1 : Aᵐᵒᵖ)))) eCop.hom_inv_id
      simpa [x] using this
    change g (p (eCop.inv x)) = t
    rw [hx]
    have hpi : p (i (φ (1 : Aᵐᵒᵖ))) = φ (1 : Aᵐᵒᵖ) :=
      congrArg (fun h : T₀ ⟶ T₀ => h (φ (1 : Aᵐᵒᵖ))) hip
    rw [hpi]
    have hg1 : g (φ (1 : Aᵐᵒᵖ)) = ft (1 : Aᵐᵒᵖ) := congrArg (fun h : regMod A ⟶ T => h (1 : Aᵐᵒᵖ)) hg
    rw [hg1, hft]
  have hxsum : x = ∑ j ∈ x.support, DirectSum.of (fun _ : I => T) j (x j) :=
    (DirectSum.sum_support_of x).symm
  have htsum : t = ∑ j ∈ x.support, (ModuleCat.ofHom (DirectSum.lof Aᵐᵒᵖ I (fun _ => T) j) ≫ G) (x j) := by
    calc t = G.hom x := hGt.symm
      _ = G.hom (∑ j ∈ x.support, DirectSum.of (fun _ : I => T) j (x j)) := congrArg G.hom hxsum
      _ = ∑ j ∈ x.support, G.hom (DirectSum.of (fun _ : I => T) j (x j)) := map_sum G.hom _ _
      _ = ∑ j ∈ x.support, (ModuleCat.ofHom (DirectSum.lof Aᵐᵒᵖ I (fun _ => T) j) ≫ G) (x j) := by
          apply Finset.sum_congr rfl; intro j _; rfl
  -- Collapse sum over x.support into sum over S = x.support.image (fun j => x j)
  let coeff : T → Module.End Aᵐᵒᵖ T := fun s =>
    ∑ j ∈ x.support.filter (fun j => x j = s),
      (ModuleCat.ofHom (DirectSum.lof Aᵐᵒᵖ I (fun _ => T) j) ≫ G).hom
  refine ⟨coeff, ?_, ?_⟩
  · intro s hs
    simp only [Function.mem_support, ne_eq, coeff] at hs
    have hne : (x.support.filter (fun j => x j = s)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      exact hs (by rw [hempty, Finset.sum_empty])
    obtain ⟨j, hj⟩ := hne
    rw [Finset.mem_filter] at hj
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, hj.1, hj.2⟩)
  · rw [htsum]
    calc ∑ s ∈ S, coeff s • s
        = ∑ s ∈ x.support.image (fun j => x j),
            (∑ j ∈ x.support.filter (fun j => x j = s),
              (ModuleCat.ofHom (DirectSum.lof Aᵐᵒᵖ I (fun _ => T) j) ≫ G).hom) s := rfl
      _ = ∑ s ∈ x.support.image (fun j => x j),
            ∑ j ∈ x.support.filter (fun j => x j = s),
              (ModuleCat.ofHom (DirectSum.lof Aᵐᵒᵖ I (fun _ => T) j) ≫ G) (x j) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [LinearMap.sum_apply]
          apply Finset.sum_congr rfl
          intro j hj
          rw [(Finset.mem_filter.1 hj).2]
      _ = ∑ j ∈ x.support, (ModuleCat.ofHom (DirectSum.lof Aᵐᵒᵖ I (fun _ => T) j) ≫ G) (x j) :=
          Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem _ hj) _

lemma faithful_finendo_star_is_tilting {A : Type u} [Ring A] {T : ModA A}
    (hfaith : IsFaithful T) (hfin : IsFinendo T) (hstar : IsStarModule T) :
    IsTilting T := by
  classical
  obtain ⟨S, hS⟩ := hfin.fg_top
  -- Construct monomorphism regMod A ⟶ ∐ (fun _ : S => T)
  let TS : ModA A := ModuleCat.of Aᵐᵒᵖ (S → T)
  let evalMap : regMod A ⟶ TS := ModuleCat.ofHom
    { toFun := fun r s => r • s.1
      map_add' := fun r₁ r₂ => by funext s; exact add_smul r₁ r₂ s.1
      map_smul' := fun r₁ r₂ => by
        funext s
        change (r₁ * r₂) • s.1 = r₁ • (r₂ • s.1)
        exact mul_smul r₁ r₂ s.1 }
  have heval_mono : Mono evalMap := by
    rw [ModuleCat.mono_iff_injective]
    intro r₁ r₂ h
    induction r₁ using MulOpposite.rec' with | h a₁ =>
    induction r₂ using MulOpposite.rec' with | h a₂ =>
    have hdiff : a₁ - a₂ ∈ annIdeal T := by
      intro t
      simp only [sub_zero]
      have ht : t ∈ Submodule.span (Module.End Aᵐᵒᵖ T) (S : Set T) := by rw [hS]; trivial
      obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.1 ht
      rw [Finset.smul_sum]
      apply Finset.sum_eq_zero
      intro s hs
      have hcs : MulOpposite.op (a₁ - a₂) • (c s s) = (c s) (MulOpposite.op (a₁ - a₂) • s) :=
        ((c s).map_smul (MulOpposite.op (a₁ - a₂)) s).symm
      rw [Module.End.smul_def, hcs, MulOpposite.op_sub, sub_smul]
      have hsEq : MulOpposite.op a₁ • s = MulOpposite.op a₂ • s := congrFun h ⟨s, hs⟩
      rw [hsEq, sub_self, map_zero]
    rw [hfaith] at hdiff
    have ha0 : a₁ - a₂ = 0 := hdiff
    rw [sub_eq_zero.1 ha0]
  have hTS_gen : InGen T TS := by
    rw [inGen_iff_exists_coprod]
    let πTS : ModuleCat.of Aᵐᵒᵖ (DirectSum (ULift S) (fun _ => T)) ⟶ TS :=
      ModuleCat.ofHom
        { toFun := fun d s => d (ULift.up s)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    haveI : Epi πTS := by
      rw [ModuleCat.epi_iff_surjective]
      intro f
      refine ⟨∑ s ∈ S.attach, DirectSum.of (fun _ : ULift S => T) (ULift.up s) (f s), ?_⟩
      funext s
      change (DirectSum.component Aᵐᵒᵖ (ULift S) (fun _ => T) (ULift.up s))
        (∑ s' ∈ S.attach, DirectSum.of (fun _ : ULift S => T) (ULift.up s') (f s')) = f s
      rw [map_sum, Finset.sum_eq_single s]
      · change (DirectSum.of (fun _ : ULift S => T) (ULift.up s) (f s)) (ULift.up s) = f s
        exact DFinsupp.single_eq_same
      · intro s' _ hne
        change (DirectSum.of (fun _ : ULift S => T) (ULift.up s') (f s')) (ULift.up s) = 0
        exact DFinsupp.single_eq_of_ne (fun heq => hne (ULift.up.inj heq.symm))
      · intro h; exact absurd (Finset.mem_attach S s) h
    exact ⟨ULift S, (ModuleCat.coprodIsoDirectSum (fun _ : ULift S => T)).hom ≫ πTS, epi_comp _ _⟩
  have hinj_gen : ∀ (E : ModA A), Injective E → InGen T E := by
    intro E hE
    obtain ⟨I, pE, hpE⟩ := epi_from_coprod_regMod E
    let TSI : ModA A := ∐ fun _ : I => TS
    haveI : Mono (Limits.Sigma.map fun _ : I => evalMap) := coprod_mono_of_mono evalMap I
    let extMap : TSI ⟶ E := Injective.factorThru pE (Limits.Sigma.map fun _ : I => evalMap)
    have hfac : (Limits.Sigma.map fun _ : I => evalMap) ≫ extMap = pE :=
      Injective.comp_factorThru pE (Limits.Sigma.map fun _ : I => evalMap)
    haveI : Epi extMap := epi_of_epi_fac hfac
    exact inGen_of_epi (inGen_coprod (fun _ : I => TS) (fun _ => hTS_gen)) extMap
  have hperp : ∀ M, InGen T M → InPerpOne T M := by
    intro M hM
    let E : ModA A := Injective.under M
    let iM : M ⟶ E := Injective.ι M
    let C : ModA A := cokernel iM
    let pC : E ⟶ C := cokernel.π iM
    have hEC : (ShortComplex.mk iM pC (cokernel.condition iM)).ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel iM)
      mono_f := inferInstance
      epi_g := inferInstance }
    have hEgen : InGen T E := hinj_gen E inferInstance
    have hCgen : InGen T C := inGen_of_epi hEgen pC
    intro e
    have h0 : e.comp (Abelian.Ext.mk₀ iM) (add_zero 1) = 0 := Abelian.Ext.eq_zero_of_injective _
    obtain ⟨x₃, hx₃⟩ := Abelian.Ext.covariant_sequence_exact₁ (X := T) hEC e h0 (zero_add 1)
    obtain ⟨f, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x₃
    change (Abelian.Ext.mk₀ f).comp hEC.extClass (zero_add 1) = e at hx₃
    obtain ⟨g, hg⟩ := hstar.2 (ShortComplex.mk iM pC (cokernel.condition iM)) hEC hM hEgen hCgen f
    rw [← hx₃, ← hg, ← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc_of_second_deg_zero]
    have hc : (Abelian.Ext.mk₀ pC).comp hEC.extClass (zero_add 1) = 0 := hEC.comp_extClass
    rw [hc, Abelian.Ext.comp_zero]
  have hTors : IsTorsionClass (InGen T) := ⟨InRightHomOrth T, prove_claim_1 A T hperp⟩
  have h3 := (prove_claim_3 A T).2.1 ((prove_claim_3 A T).1.1 ⟨hstar, hTors⟩)
  intro M
  have hsub : InSubmodules (InGen T) M :=
    ⟨Injective.under M, Injective.ι M, hinj_gen (Injective.under M) inferInstance, inferInstance⟩
  exact ⟨fun h => ((h3 M).1 h).2, fun h => (h3 M).2 ⟨hsub, h⟩⟩

-- Claim 4: Lemma 3.4 (finendo *-module iff tilting A/Ann(T)-module)

def claim_4 : Prop :=
  ∀ (A : Type u) [Ring A] (T : ModA A),
    (IsFinendo T ∧ IsStarModule T) ↔ IsTilting (modOverQuot T)

theorem prove_claim_4 : claim_4 := by
  intro A _ T
  constructor
  · rintro ⟨hfin, hstar⟩
    exact faithful_finendo_star_is_tilting (isFaithful_modOverQuot T)
      ((isFinendo_quot_iff T).2 hfin) ((isStarModule_quot_iff T).2 hstar)
  · intro htilt
    obtain ⟨T₀, _, φ, _, _, hT₀, _, _, happrox⟩ := tilting_has_T3 htilt
    have hfinQ : IsFinendo (modOverQuot T) := isFinendo_of_leftApprox_regMod hT₀ φ happrox
    have hstarQ : IsStarModule (modOverQuot T) := (tilting_is_quasitilting htilt).1
    exact ⟨(isFinendo_quot_iff T).1 hfinQ, (isStarModule_quot_iff T).1 hstarQ⟩

-- Claim 5: Proposition 3.5 (characterization of finendo quasitilting modules)

def claim_5 : Prop :=
  ∀ (A : Type u) [Ring A] (T : ModA A),
    (IsFinendo T ∧ IsQuasitilting T) ↔
    (IsExtProjectiveIn T (InGen T) ∧
      ∃ (T₀ T₁ : ModA A) (φ : regMod A ⟶ T₀) (π : T₀ ⟶ T₁) (h : φ ≫ π = 0),
        InAdd T T₀ ∧ InAdd T T₁ ∧ (ShortComplex.mk φ π h).Exact ∧ Epi π ∧
        IsLeftApprox (InGen T) φ)

theorem prove_claim_5 : claim_5 := by
  intro A _ T
  constructor
  · rintro ⟨hfin, hqt⟩
    have hExt : IsExtProjectiveIn T (InGen T) := ((prove_claim_3 A T).1.1 hqt).2
    have htilt : IsTilting (modOverQuot T) := (prove_claim_4 A T).1 ⟨hfin, hqt.1⟩
    obtain ⟨T₀q, T₁q, φbar, πbar, hbar, hT₀q, hT₁q, hSbar, happroxBar⟩ := tilting_has_T3 htilt
    let T₀ : ModA A := restrictFromQuot T T₀q
    let T₁ : ModA A := restrictFromQuot T T₁q
    let projA : regMod A ⟶ restrictFromQuot T (regMod (QuotAnn T)) :=
      ModuleCat.ofHom (X := regMod A) (Y := restrictFromQuot T (regMod (QuotAnn T)))
        { toFun := fun (r : Aᵐᵒᵖ) => (quotMapOp T r : (QuotAnn T)ᵐᵒᵖ)
          map_add' := fun (x y : Aᵐᵒᵖ) => map_add (quotMapOp T) x y
          map_smul' := fun (r x : Aᵐᵒᵖ) => map_mul (quotMapOp T) r x }
    have hprojA_epi : Epi projA := (ModuleCat.epi_iff_surjective projA).2 (quotMapOp_surjective T)
    let φ : regMod A ⟶ T₀ := projA ≫ restrictHom T φbar
    let π : T₀ ⟶ T₁ := restrictHom T πbar
    have hφπ : φ ≫ π = 0 := by
      rw [Category.assoc, ← restrictHom_comp, hbar]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      rfl
    refine ⟨hExt, T₀, T₁, φ, π, hφπ, (inAdd_quot_iff T T₀q).1 hT₀q, (inAdd_quot_iff T T₁q).1 hT₁q, ?_, ?_, ?_⟩
    · have hExBar := (restrictHom_exact_iff T φbar πbar hbar).2 hSbar.exact
      rw [ShortComplex.moduleCat_exact_iff] at hExBar ⊢
      intro x hx
      obtain ⟨y, hy⟩ := hExBar x hx
      obtain ⟨r, rfl⟩ := ((ModuleCat.epi_iff_surjective projA).1 hprojA_epi) y
      exact ⟨r, hy⟩
    · exact (restrictHom_epi_iff T πbar).2 hSbar.epi_g
    · refine ⟨inGen_of_inAdd ((inAdd_quot_iff T T₀q).1 hT₀q), ?_⟩
      intro X hX f
      have hAX : IsAnnihilatedBy T X := isAnnihilatedBy_inGen hX
      let Xq := liftToQuot T X hAX
      let eX := restrictLiftIso T X hAX
      have hXq : InGen (modOverQuot T) Xq := (inGen_quot_iff T Xq).2 (inGen_of_iso eX.symm hX)
      let x₀ : Xq := eX.inv (f (1 : Aᵐᵒᵖ))
      let fbar : regMod (QuotAnn T) ⟶ Xq := homFromRegMod x₀
      have hproj_f : projA ≫ restrictHom T fbar = f ≫ eX.inv := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        change (quotMapOp T (1 : Aᵐᵒᵖ) • x₀ : Xq) = x₀
        rw [map_one, one_smul]
      obtain ⟨gbar, hgbar⟩ := happroxBar.2 Xq hXq fbar
      refine ⟨restrictHom T gbar ≫ eX.hom, ?_⟩
      calc φ ≫ restrictHom T gbar ≫ eX.hom
          = projA ≫ (restrictHom T φbar ≫ restrictHom T gbar) ≫ eX.hom := by simp [φ, Category.assoc]
        _ = projA ≫ restrictHom T (φbar ≫ gbar) ≫ eX.hom := by rw [restrictHom_comp]
        _ = (projA ≫ restrictHom T fbar) ≫ eX.hom := by rw [hgbar, Category.assoc]
        _ = (f ≫ eX.inv) ≫ eX.hom := by rw [hproj_f]
        _ = f := by rw [Category.assoc, eX.inv_hom_id, Category.comp_id]
  · rintro ⟨hExt, T₀, T₁, φ, π, hφπ, hT₀, hT₁, hEx, hEpi, happrox⟩
    have hTors : IsTorsionClass (InGen T) := ⟨InRightHomOrth T, prove_claim_1 A T hExt.2⟩
    have hA₀ : IsAnnihilatedBy T T₀ := isAnnihilatedBy_inGen (inGen_of_inAdd hT₀)
    have hA₁ : IsAnnihilatedBy T T₁ := isAnnihilatedBy_inGen (inGen_of_inAdd hT₁)
    let T₀q := liftToQuot T T₀ hA₀
    let T₁q := liftToQuot T T₁ hA₁
    let e₀ := restrictLiftIso T T₀ hA₀
    let e₁ := restrictLiftIso T T₁ hA₁
    -- Show ker(φ) = Ann(T)
    have hker_eq : ∀ a : A, φ (MulOpposite.op a) = 0 ↔ a ∈ annIdeal T := by
      intro a
      constructor
      · intro h0 t
        simp only [sub_zero]
        obtain ⟨ft, hft⟩ := hom_regMod_of_elem (A := A) t
        obtain ⟨g, hg⟩ := happrox.2 T (inGen_self T) ft
        have hft_a : ft (MulOpposite.op a) = MulOpposite.op a • t := by
          have : MulOpposite.op a = MulOpposite.op a • (1 : Aᵐᵒᵖ) := by simp
          calc ft (MulOpposite.op a) = ft (MulOpposite.op a • (1 : Aᵐᵒᵖ)) := by rw [← this]
            _ = MulOpposite.op a • ft (1 : Aᵐᵒᵖ) := map_smul _ _ _
            _ = MulOpposite.op a • t := by rw [hft]
        rw [← hft_a]
        have hga : g (φ (MulOpposite.op a)) = ft (MulOpposite.op a) :=
          congrArg (fun h : regMod A ⟶ T => h (MulOpposite.op a)) hg
        rw [← hga, h0, map_zero]
      · intro ha
        have h1 : MulOpposite.op a = MulOpposite.op a • (1 : Aᵐᵒᵖ) := by simp
        calc φ (MulOpposite.op a) = φ (MulOpposite.op a • (1 : Aᵐᵒᵖ)) := by rw [← h1]
          _ = MulOpposite.op a • φ (1 : Aᵐᵒᵖ) := map_smul _ _ _
          _ = 0 := hA₀ a ha _
    -- Induced short exact sequence 0 → A/Ann(T) → T₀q → T₁q → 0
    let y₀ : T₀q := e₀.inv (φ (1 : Aᵐᵒᵖ))
    let φbar : regMod (QuotAnn T) ⟶ T₀q := homFromRegMod y₀
    let πbar : T₀q ⟶ T₁q := unrestrictHom T (e₀.hom ≫ π ≫ e₁.inv)
    have hφbar_apply : ∀ a : A, e₀.hom (φbar (MulOpposite.op (quotMap T a))) = φ (MulOpposite.op a) := by
      intro a
      have h1 : MulOpposite.op a = MulOpposite.op a • (1 : Aᵐᵒᵖ) := by simp
      have h2 : e₀.hom (MulOpposite.op (quotMap T a) • y₀) =
          MulOpposite.op a • e₀.hom (e₀.inv (φ (1 : Aᵐᵒᵖ))) := e₀.hom.hom.map_smul (MulOpposite.op a) _
      change e₀.hom (MulOpposite.op (quotMap T a) • y₀) = φ (MulOpposite.op a)
      rw [h2]
      have h3 : e₀.hom (e₀.inv (φ (1 : Aᵐᵒᵖ))) = φ (1 : Aᵐᵒᵖ) :=
        congrArg (fun h : T₀ ⟶ T₀ => h (φ (1 : Aᵐᵒᵖ))) e₀.inv_hom_id
      rw [h3, ← map_smul, ← h1]
    have hφπbar : φbar ≫ πbar = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change e₁.inv (π (e₀.hom (φbar (MulOpposite.op (quotMap T 1))))) = 0
      rw [hφbar_apply 1]
      have h0 : π (φ (MulOpposite.op 1)) = 0 := congrArg (fun h : regMod A ⟶ T₁ => h (MulOpposite.op 1)) hφπ
      rw [h0, map_zero]
    have hSbar : (ShortComplex.mk φbar πbar hφπbar).ShortExact := {
      exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        have hπx : π (e₀.hom x) = 0 := by
          apply (ModuleCat.mono_iff_injective e₁.inv).1 inferInstance
          rw [map_zero]
          exact hx
        obtain ⟨r, hr⟩ := (ShortComplex.moduleCat_exact_iff _).1 hEx (e₀.hom x) hπx
        induction r using MulOpposite.rec' with | h a =>
        refine ⟨MulOpposite.op (quotMap T a), ?_⟩
        apply (ModuleCat.mono_iff_injective e₀.hom).1 inferInstance
        rw [hφbar_apply a, hr]
      mono_f := by
        rw [ModuleCat.mono_iff_injective]
        intro q₁ q₂ hq
        obtain ⟨r₁, rfl⟩ := quotMapOp_surjective T q₁
        obtain ⟨r₂, rfl⟩ := quotMapOp_surjective T q₂
        induction r₁ using MulOpposite.rec' with | h a₁ =>
        induction r₂ using MulOpposite.rec' with | h a₂ =>
        have hq' : φbar (MulOpposite.op (quotMap T a₁)) = φbar (MulOpposite.op (quotMap T a₂)) := hq
        have hdiff0 : φ (MulOpposite.op (a₁ - a₂)) = 0 := by
          rw [MulOpposite.op_sub, map_sub, ← hφbar_apply a₁, ← hφbar_apply a₂, hq', sub_self]
        have ha : a₁ - a₂ ∈ annIdeal T := (hker_eq (a₁ - a₂)).1 hdiff0
        have hrel : (annIdeal T).ringCon a₁ a₂ := ((annIdeal T).rel_iff a₁ a₂).2 ha
        have hqeq : quotMap T a₁ = quotMap T a₂ := Quotient.sound' hrel
        exact congrArg MulOpposite.op hqeq
      epi_g := by
        rw [← restrictHom_epi_iff T πbar, restrictHom_unrestrictHom]
        exact epi_comp3 _ _ _ }
    have htilt : IsTilting (modOverQuot T) := by
      intro X
      constructor
      · intro hX
        apply inPerpOne_quot_of_inPerpOne
        exact inPerpOne_of_iso_left (restrictModOverQuotIso T).symm
          (hExt.2 (restrictFromQuot T X) ((inGen_quot_iff T X).1 hX))
      · intro hXperp
        have hT₁q_add : InAdd (modOverQuot T) T₁q := (inAdd_quot_iff T T₁q).2 (inAdd_of_iso e₁ hT₁)
        have hT₀q_add : InAdd (modOverQuot T) T₀q := (inAdd_quot_iff T T₀q).2 (inAdd_of_iso e₀ hT₀)
        have hT₁q_perp : InPerpOne T₁q X := inPerpOne_inAdd_left hT₁q_add hXperp
        obtain ⟨I, pX, hpX⟩ := epi_from_coprod_regMod X
        have hcomp : ∀ i : I, ∃ g_i : T₀q ⟶ X, φbar ≫ g_i = Sigma.ι (fun _ : I => regMod (QuotAnn T)) i ≫ pX := by
          intro i
          have h0 : hSbar.extClass.comp (Abelian.Ext.mk₀ (Sigma.ι (fun _ : I => regMod (QuotAnn T)) i ≫ pX))
              (add_zero 1) = 0 := hT₁q_perp _
          obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hSbar X
            (Abelian.Ext.mk₀ (Sigma.ι (fun _ : I => regMod (QuotAnn T)) i ≫ pX)) (add_zero 1) h0
          obtain ⟨g, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x₂
          refine ⟨g, ?_⟩
          have h1 : Abelian.Ext.mk₀ (φbar ≫ g) =
              Abelian.Ext.mk₀ (Sigma.ι (fun _ : I => regMod (QuotAnn T)) i ≫ pX) := by
            simpa [Abelian.Ext.mk₀_comp_mk₀] using hx₂
          exact Abelian.Ext.homEquiv₀.symm.injective h1
        choose g hg using hcomp
        have hfac : (Limits.Sigma.map fun _ : I => φbar) ≫ Sigma.desc g = pX := by
          apply Sigma.hom_ext
          intro i
          have h1 : Sigma.ι (fun _ : I => regMod (QuotAnn T)) i ≫ (Limits.Sigma.map fun _ : I => φbar) =
              φbar ≫ Sigma.ι (fun _ : I => T₀q) i := by simp [Limits.Sigma.map]
          rw [← Category.assoc, h1, Category.assoc]
          simpa using hg i
        haveI : Epi (Sigma.desc g) := epi_of_epi_fac hfac
        exact inGen_of_epi (inGen_coprod (fun _ : I => T₀q) (fun _ => inGen_of_inAdd hT₀q_add)) (Sigma.desc g)
    obtain ⟨hfin, hstar⟩ := (prove_claim_4 A T).2 htilt
    exact ⟨hfin, hstar, hTors⟩

-- Claim 6: Theorem 3.6 (classification of torsion classes with left approximations with Ext-projective cokernel)

def claim_6 : Prop :=
  ∀ (A : Type u) [Ring A] (C : ModA A → Prop),
    IsTorsionClass C →
    ((∀ M : ModA A, ∃ (B Q : ModA A) (φ : M ⟶ B) (π : B ⟶ Q) (h : φ ≫ π = 0),
        (ShortComplex.mk φ π h).Exact ∧ Epi π ∧
        IsLeftApprox C φ ∧ IsExtProjectiveIn Q C) ↔
      ∃ T : ModA A, IsFinendo T ∧ IsQuasitilting T ∧ ∀ M, C M ↔ InGen T M)

theorem prove_claim_6 : claim_6 := by
  intro A _ C hTors
  constructor
  · intro happroxAll
    obtain ⟨B, Q, φ, π, hφπ, hEx, hEpi, hφapprox, hQext⟩ := happroxAll (regMod A)
    let T : ModA A := B ⊞ Q
    have hTC : C T := isTorsionClass_closed_ext hTors (biprod_shortExact B Q) hφapprox.1 hQext.1
    have hCT : ∀ M, C M ↔ InGen T M := by
      intro M
      constructor
      · intro hMC
        obtain ⟨I, pM, hpM⟩ := epi_from_coprod_regMod M
        have hcomp : ∀ i : I, ∃ g_i : B ⟶ M, φ ≫ g_i = Sigma.ι (fun _ : I => regMod A) i ≫ pM :=
          fun i => hφapprox.2 M hMC (Sigma.ι (fun _ : I => regMod A) i ≫ pM)
        choose g hg using hcomp
        have hfac : (Limits.Sigma.map fun _ : I => φ) ≫ Sigma.desc g = pM := by
          apply Sigma.hom_ext; intro i
          have h1 : Sigma.ι (fun _ : I => regMod A) i ≫ (Limits.Sigma.map fun _ : I => φ) =
              φ ≫ Sigma.ι (fun _ : I => B) i := by simp [Limits.Sigma.map]
          rw [← Category.assoc, h1, Category.assoc]
          simpa using hg i
        haveI : Epi (Sigma.desc g) := epi_of_epi_fac hfac
        have hBgen : InGen T B := inGen_of_inAdd (inAdd_of_isDirectSummand ⟨biprod.inl, biprod.fst, by simp⟩ (inAdd_self T))
        exact inGen_of_epi (inGen_coprod (fun _ : I => B) (fun _ => hBgen)) (Sigma.desc g)
      · intro hMgen
        rcases (inGen_iff_exists_coprod T M).1 hMgen with ⟨I, f, hf⟩
        exact isTorsionClass_closed_epi hTors (isTorsionClass_closed_coprod hTors (fun _ : I => T) (fun _ => hTC)) f
    -- Show B is Ext-projective in Gen(T) = C via A/Ann(T)
    have hAB : IsAnnihilatedBy T B := isAnnihilatedBy_inGen ((hCT B).1 hφapprox.1)
    have hAQ : IsAnnihilatedBy T Q := isAnnihilatedBy_inGen ((hCT Q).1 hQext.1)
    let Bq := liftToQuot T B hAB
    let Qq := liftToQuot T Q hAQ
    let eB := restrictLiftIso T B hAB
    let eQ := restrictLiftIso T Q hAQ
    have hker_eq : ∀ a : A, φ (MulOpposite.op a) = 0 ↔ a ∈ annIdeal T := by
      intro a
      constructor
      · intro h0 t
        simp only [sub_zero]
        obtain ⟨ft, hft⟩ := hom_regMod_of_elem (A := A) t
        obtain ⟨g, hg⟩ := hφapprox.2 T hTC ft
        have hft_a : ft (MulOpposite.op a) = MulOpposite.op a • t := by
          have : MulOpposite.op a = MulOpposite.op a • (1 : Aᵐᵒᵖ) := by simp
          calc ft (MulOpposite.op a) = ft (MulOpposite.op a • (1 : Aᵐᵒᵖ)) := by rw [← this]
            _ = MulOpposite.op a • ft (1 : Aᵐᵒᵖ) := map_smul _ _ _
            _ = MulOpposite.op a • t := by rw [hft]
        rw [← hft_a]
        have hga : g (φ (MulOpposite.op a)) = ft (MulOpposite.op a) :=
          congrArg (fun h : regMod A ⟶ T => h (MulOpposite.op a)) hg
        rw [← hga, h0, map_zero]
      · intro ha
        have h1 : MulOpposite.op a = MulOpposite.op a • (1 : Aᵐᵒᵖ) := by simp
        calc φ (MulOpposite.op a) = φ (MulOpposite.op a • (1 : Aᵐᵒᵖ)) := by rw [← h1]
          _ = MulOpposite.op a • φ (1 : Aᵐᵒᵖ) := map_smul _ _ _
          _ = 0 := hAB a ha _
    let b₀ : Bq := eB.inv (φ (1 : Aᵐᵒᵖ))
    let φbar : regMod (QuotAnn T) ⟶ Bq := homFromRegMod b₀
    let πbar : Bq ⟶ Qq := unrestrictHom T (eB.hom ≫ π ≫ eQ.inv)
    have hφbar_apply : ∀ a : A, eB.hom (φbar (MulOpposite.op (quotMap T a))) = φ (MulOpposite.op a) := by
      intro a
      have h1 : MulOpposite.op a = MulOpposite.op a • (1 : Aᵐᵒᵖ) := by simp
      have h2 : eB.hom (MulOpposite.op (quotMap T a) • b₀) =
          MulOpposite.op a • eB.hom (eB.inv (φ (1 : Aᵐᵒᵖ))) := eB.hom.hom.map_smul (MulOpposite.op a) _
      change eB.hom (MulOpposite.op (quotMap T a) • b₀) = φ (MulOpposite.op a)
      rw [h2]
      have h3 : eB.hom (eB.inv (φ (1 : Aᵐᵒᵖ))) = φ (1 : Aᵐᵒᵖ) :=
        congrArg (fun h : B ⟶ B => h (φ (1 : Aᵐᵒᵖ))) eB.inv_hom_id
      rw [h3, ← map_smul, ← h1]
    have hφπbar : φbar ≫ πbar = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change eQ.inv (π (eB.hom (φbar (MulOpposite.op (quotMap T 1))))) = 0
      rw [hφbar_apply 1]
      have h0 : π (φ (MulOpposite.op 1)) = 0 := congrArg (fun h : regMod A ⟶ Q => h (MulOpposite.op 1)) hφπ
      rw [h0, map_zero]
    have hSbar : (ShortComplex.mk φbar πbar hφπbar).ShortExact := {
      exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        have hπx : π (eB.hom x) = 0 := by
          apply (ModuleCat.mono_iff_injective eQ.inv).1 inferInstance
          rw [map_zero]
          exact hx
        obtain ⟨r, hr⟩ := (ShortComplex.moduleCat_exact_iff _).1 hEx (eB.hom x) hπx
        induction r using MulOpposite.rec' with | h a =>
        refine ⟨MulOpposite.op (quotMap T a), ?_⟩
        apply (ModuleCat.mono_iff_injective eB.hom).1 inferInstance
        rw [hφbar_apply a, hr]
      mono_f := by
        rw [ModuleCat.mono_iff_injective]
        intro q₁ q₂ hq
        obtain ⟨r₁, rfl⟩ := quotMapOp_surjective T q₁
        obtain ⟨r₂, rfl⟩ := quotMapOp_surjective T q₂
        induction r₁ using MulOpposite.rec' with | h a₁ =>
        induction r₂ using MulOpposite.rec' with | h a₂ =>
        have hq' : φbar (MulOpposite.op (quotMap T a₁)) = φbar (MulOpposite.op (quotMap T a₂)) := hq
        have hdiff0 : φ (MulOpposite.op (a₁ - a₂)) = 0 := by
          rw [MulOpposite.op_sub, map_sub, ← hφbar_apply a₁, ← hφbar_apply a₂, hq', sub_self]
        have ha : a₁ - a₂ ∈ annIdeal T := (hker_eq (a₁ - a₂)).1 hdiff0
        have hrel : (annIdeal T).ringCon a₁ a₂ := ((annIdeal T).rel_iff a₁ a₂).2 ha
        exact congrArg MulOpposite.op (Quotient.sound' hrel)
      epi_g := by
        rw [← restrictHom_epi_iff T πbar, restrictHom_unrestrictHom]
        exact epi_comp3 _ _ _ }
    have hBext : ∀ M, InGen T M → InPerpOne B M := by
      intro M hM
      apply ext1_eq_zero_of_ses_split'
      intro N f g hfg hS
      have hNC : C N := isTorsionClass_closed_ext hTors hS ((hCT M).2 hM) hφapprox.1
      have hAM := isAnnihilatedBy_inGen hM
      have hAN := isAnnihilatedBy_inGen ((hCT N).1 hNC)
      let Mq := liftToQuot T M hAM
      let Nq := liftToQuot T N hAN
      let eM := restrictLiftIso T M hAM
      let eN := restrictLiftIso T N hAN
      let fq : Mq ⟶ Nq := unrestrictHom T (eM.hom ≫ f ≫ eN.inv)
      let gq : Nq ⟶ Bq := unrestrictHom T (eN.hom ≫ g ≫ eB.inv)
      have hfgq : fq ≫ gq = 0 := by
        apply (show Function.Injective (restrictHom T (M := Mq) (N := Bq)) from
          fun u v h => by rw [← unrestrictHom_restrictHom T u, ← unrestrictHom_restrictHom T v, h])
        rw [restrictHom_comp, restrictHom_unrestrictHom, restrictHom_unrestrictHom]
        calc eM.hom ≫ (f ≫ eN.inv) ≫ eN.hom ≫ g ≫ eB.inv
            = eM.hom ≫ f ≫ (eN.inv ≫ eN.hom) ≫ g ≫ eB.inv := by simp [Category.assoc]
          _ = eM.hom ≫ (f ≫ g) ≫ eB.inv := by simp [Category.assoc]
          _ = 0 := by rw [hfg, Limits.zero_comp, Limits.comp_zero]
          _ = restrictHom T (0 : Mq ⟶ Bq) := by ext; rfl
      have hSq : (ShortComplex.mk fq gq hfgq).ShortExact := {
        exact := by
          rw [← restrictHom_exact_iff T fq gq hfgq, ShortComplex.moduleCat_exact_iff]
          intro x hx
          have hgx : g (eN.hom x) = 0 :=
            (ModuleCat.mono_iff_injective eB.inv).1 inferInstance (by simpa [gq, restrictHom_unrestrictHom] using hx)
          obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS.exact (eN.hom x) hgx
          refine ⟨eM.inv y, ?_⟩
          change eN.inv (f (eM.hom (eM.inv y))) = x
          have h1' : eM.hom (eM.inv y) = y := congrArg (fun h : M ⟶ M => h y) eM.inv_hom_id
          rw [h1', hy]
          exact congrArg (fun h : restrictFromQuot T Nq ⟶ restrictFromQuot T Nq => h x) eN.hom_inv_id
        mono_f := by
          rw [← restrictHom_mono_iff T fq, restrictHom_unrestrictHom]
          haveI := hS.mono_f
          exact mono_comp3 _ _ _
        epi_g := by
          rw [← restrictHom_epi_iff T gq, restrictHom_unrestrictHom]
          haveI := hS.epi_g
          exact epi_comp3 _ _ _ }
      have hQqM : InPerpOne Qq Mq := inPerpOne_quot_of_inPerpOne
        (inPerpOne_of_iso_left eQ.symm (inPerpOne_of_iso_right eM.symm (hQext.2 M ((hCT M).2 hM))))
      have hBqM : InPerpOne Bq Mq :=
        inPerpOne_ext_left hSbar (inPerpOne_of_projective (regMod (QuotAnn T)) Mq) hQqM
      obtain ⟨sq, hsq⟩ := ses_splits_of_inPerpOne hSq hBqM
      refine ⟨eB.inv ≫ restrictHom T sq ≫ eN.hom, ?_⟩
      have hcomp := congrArg (restrictHom T) hsq
      rw [restrictHom_comp, restrictHom_unrestrictHom, restrictHom_id] at hcomp
      calc (eB.inv ≫ restrictHom T sq ≫ eN.hom) ≫ g
          = eB.inv ≫ (restrictHom T sq ≫ eN.hom ≫ g ≫ eB.inv) ≫ eB.hom := by
              simp only [Category.assoc, eB.inv_hom_id, Category.comp_id]
        _ = eB.inv ≫ 𝟙 (restrictFromQuot T Bq) ≫ eB.hom := by rw [hcomp]
        _ = 𝟙 B := by rw [Category.id_comp, eB.inv_hom_id]
    have hText : IsExtProjectiveIn T (InGen T) := by
      refine ⟨inGen_self T, fun M hM => ?_⟩
      exact inPerpOne_ext_left (biprod_shortExact B Q) (hBext M hM) (hQext.2 M ((hCT M).2 hM))
    have hBadd : InAdd T B := inAdd_of_isDirectSummand ⟨biprod.inl, biprod.fst, by simp⟩ (inAdd_self T)
    have hQadd : InAdd T Q := inAdd_of_isDirectSummand ⟨biprod.inr, biprod.snd, by simp⟩ (inAdd_self T)
    have hφapprox' : IsLeftApprox (InGen T) φ :=
      ⟨(hCT B).1 hφapprox.1, fun X hX f => hφapprox.2 X ((hCT X).2 hX) f⟩
    obtain ⟨hfin, hqt⟩ := (prove_claim_5 A T).2 ⟨hText, B, Q, φ, π, hφπ, hBadd, hQadd, hEx, hEpi, hφapprox'⟩
    exact ⟨T, hfin, hqt, hCT⟩
  · rintro ⟨T, hfin, hqt, hCT⟩ M
    obtain ⟨hExt, T₀, T₁, φ, π, hφπ, hT₀, hT₁, hEx, hEpi, happrox⟩ := (prove_claim_5 A T).1 ⟨hfin, hqt⟩
    obtain ⟨I, pM, hpM⟩ := epi_from_coprod_regMod M
    let AI : ModA A := ∐ fun _ : I => regMod A
    let T₀I : ModA A := ∐ fun _ : I => T₀
    let T₁I : ModA A := ∐ fun _ : I => T₁
    let φI : AI ⟶ T₀I := Limits.Sigma.map fun _ : I => φ
    let πI : T₀I ⟶ T₁I := Limits.Sigma.map fun _ : I => π
    have hφIπI : φI ≫ πI = 0 := by
      apply Sigma.hom_ext; intro i
      have h1 : Sigma.ι (fun _ : I => regMod A) i ≫ φI = φ ≫ Sigma.ι (fun _ : I => T₀) i := by
        simp [φI, Limits.Sigma.map]
      have h2 : Sigma.ι (fun _ : I => T₀) i ≫ πI = π ≫ Sigma.ι (fun _ : I => T₁) i := by
        simp [πI, Limits.Sigma.map]
      rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc, hφπ, Limits.zero_comp, Limits.comp_zero]
    haveI : Epi πI := coprod_epi_of_epi π I
    have hExI : (ShortComplex.mk φI πI hφIπI).Exact := coprod_exact_of_exact φ π hφπ hEx I
    let B : ModA A := pushoutObj pM φI
    let φM : M ⟶ B := pushoutInl pM φI
    let πM : B ⟶ T₁I := pushoutCokerMap pM φI πI hφIπI
    haveI : Epi (pushoutInr pM φI) := pushoutInr_epi pM φI
    have hB_C : C B := by
      rw [hCT]
      exact inGen_of_epi (inGen_coprod (fun _ : I => T₀) (fun _ => inGen_of_inAdd hT₀)) (pushoutInr pM φI)
    have hφM_approx : IsLeftApprox C φM := by
      refine ⟨hB_C, ?_⟩
      intro X hXC f
      have hXgen : InGen T X := (hCT X).1 hXC
      have hcomp : ∀ i : I, ∃ g_i : T₀ ⟶ X, φ ≫ g_i = Sigma.ι (fun _ : I => regMod A) i ≫ pM ≫ f :=
        fun i => happrox.2 X hXgen (Sigma.ι (fun _ : I => regMod A) i ≫ pM ≫ f)
      choose g hg using hcomp
      have hcomm : pM ≫ f = φI ≫ Sigma.desc g := by
        apply Sigma.hom_ext; intro i
        have h1 : Sigma.ι (fun _ : I => regMod A) i ≫ φI = φ ≫ Sigma.ι (fun _ : I => T₀) i := by
          simp [φI, Limits.Sigma.map]
        calc Sigma.ι (fun _ : I => regMod A) i ≫ pM ≫ f
            = φ ≫ g i := (hg i).symm
          _ = φ ≫ Sigma.ι (fun _ : I => T₀) i ≫ Sigma.desc g := by simp
          _ = (φ ≫ Sigma.ι (fun _ : I => T₀) i) ≫ Sigma.desc g := (Category.assoc _ _ _).symm
          _ = (Sigma.ι (fun _ : I => regMod A) i ≫ φI) ≫ Sigma.desc g := by rw [← h1]
          _ = Sigma.ι (fun _ : I => regMod A) i ≫ φI ≫ Sigma.desc g := Category.assoc _ _ _
      exact ⟨pushoutDesc pM φI f (Sigma.desc g) hcomm, pushoutInl_desc pM φI f (Sigma.desc g) hcomm⟩
    have hT₁I_ext : IsExtProjectiveIn T₁I C := by
      refine ⟨(hCT T₁I).2 (inGen_coprod (fun _ : I => T₁) (fun _ => inGen_of_inAdd hT₁)), ?_⟩
      intro X hXC
      exact inPerpOne_coprod_left I (inPerpOne_inAdd_left hT₁ (hExt.2 X ((hCT X).1 hXC)))
    exact ⟨B, T₁I, φM, πM, pushoutInl_cokerMap pM φI πI hφIπI,
      pushoutCoker_exact pM φI πI hφIπI hExI, pushoutCoker_epi pM φI πI hφIπI,
      hφM_approx, hT₁I_ext⟩

-- Claim 8: Corollary 3.8 (bijection between equivalence classes of finendo quasitilting modules and torsion classes)

def finendoQuasitiltingSetoid (A : Type u) [Ring A] :
    Setoid { T : ModA A // IsFinendo T ∧ IsQuasitilting T } where
  r T₁ T₂ := ∀ M : ModA A, InAdd T₁.1 M ↔ InAdd T₂.1 M
  iseqv := ⟨fun _ _ => Iff.rfl, fun h M => (h M).symm, fun h₁ h₂ M => (h₁ M).trans (h₂ M)⟩

def claim_8 : Prop :=
  ∀ (A : Type u) [Ring A],
    Nonempty
      (Quotient (finendoQuasitiltingSetoid A) ≃
        { C : ModA A → Prop // IsTorsionClass C ∧
          ∀ M : ModA A, ∃ (B Q : ModA A) (φ : M ⟶ B) (π : B ⟶ Q) (h : φ ≫ π = 0),
            (ShortComplex.mk φ π h).Exact ∧ Epi π ∧
            IsLeftApprox C φ ∧ IsExtProjectiveIn Q C })

theorem prove_claim_8 : claim_8 := by
  intro A _
  let F : Quotient (finendoQuasitiltingSetoid A) →
      { C : ModA A → Prop // IsTorsionClass C ∧
        ∀ M : ModA A, ∃ (B Q : ModA A) (φ : M ⟶ B) (π : B ⟶ Q) (h : φ ≫ π = 0),
          (ShortComplex.mk φ π h).Exact ∧ Epi π ∧
          IsLeftApprox C φ ∧ IsExtProjectiveIn Q C } :=
    Quotient.lift
      (fun T => ⟨InGen T.1, T.2.2.2,
        (prove_claim_6 A (InGen T.1) T.2.2.2).2 ⟨T.1, T.2.1, T.2.2, fun _ => Iff.rfl⟩⟩)
      (fun T₁ T₂ h12 => by
        apply Subtype.ext
        funext M
        apply propext
        constructor
        · rintro ⟨X, hX, f, hf⟩
          exact ⟨X, (h12 X).1 hX, f, hf⟩
        · rintro ⟨X, hX, f, hf⟩
          exact ⟨X, (h12 X).2 hX, f, hf⟩)
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn' with | h T₁ =>
    induction q₂ using Quotient.inductionOn' with | h T₂ =>
    apply Quotient.sound
    intro M
    have hGenEq : InGen T₁.1 = InGen T₂.1 := congrArg Subtype.val hq
    rw [prove_claim_7 A T₁.1 T₁.2.2 M, prove_claim_7 A T₂.1 T₂.2.2 M, hGenEq]
  · rintro ⟨C, hTors, happrox⟩
    obtain ⟨T, hfin, hqt, hCT⟩ := (prove_claim_6 A C hTors).1 happrox
    refine ⟨Quotient.mk (finendoQuasitiltingSetoid A) ⟨T, hfin, hqt⟩, ?_⟩
    apply Subtype.ext
    funext M
    exact propext (hCT M).symm

-- Helpers for Lemma 3.9(1) and (2)

lemma inDSigma_closed_epi {A : Type u} [Ring A] {P₁ P₀ : ModA A} [Projective P₁]
    (σ : P₁ ⟶ P₀) {X Y : ModA A} (hX : InDSigma σ X) (p : X ⟶ Y) [Epi p] : InDSigma σ Y := by
  intro f
  let f' : P₁ ⟶ X := Projective.factorThru f p
  obtain ⟨g, hg⟩ := hX f'
  refine ⟨g ≫ p, ?_⟩
  rw [← Category.assoc, hg, Projective.factorThru_comp]

lemma inDSigma_closed_ext {A : Type u} [Ring A] {P₁ P₀ : ModA A} [Projective P₀]
    (σ : P₁ ⟶ P₀) {S : ShortComplex (ModA A)} (hS : S.ShortExact)
    (h1 : InDSigma σ S.X₁) (h3 : InDSigma σ S.X₃) : InDSigma σ S.X₂ := by
  haveI := hS.epi_g
  intro f
  obtain ⟨h, hh⟩ := h3 (f ≫ S.g)
  let h' : P₀ ⟶ S.X₂ := Projective.factorThru h S.g
  have hh' : h' ≫ S.g = h := Projective.factorThru_comp h S.g
  have hdiff : (f - σ ≫ h') ≫ S.g = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, hh', hh, sub_self]
  have hk_ex : ∀ x : P₁, ∃ y : S.X₁, S.f y = (f - σ ≫ h') x := by
    intro x
    exact (ShortComplex.moduleCat_exact_iff _).1 hS.exact ((f - σ ≫ h') x)
      (congrArg (fun u : P₁ ⟶ S.X₃ => u x) hdiff)
  let k : P₁ ⟶ S.X₁ := ModuleCat.ofHom
    { toFun := fun x => Classical.choose (hk_ex x)
      map_add' := fun x₁ x₂ => by
        apply (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
        calc S.f (Classical.choose (hk_ex (x₁ + x₂)))
            = (f - σ ≫ h') (x₁ + x₂) := Classical.choose_spec (hk_ex (x₁ + x₂))
          _ = (f - σ ≫ h') x₁ + (f - σ ≫ h') x₂ := map_add _ _ _
          _ = S.f (Classical.choose (hk_ex x₁)) + S.f (Classical.choose (hk_ex x₂)) := by
              rw [Classical.choose_spec (hk_ex x₁), Classical.choose_spec (hk_ex x₂)]
          _ = S.f (Classical.choose (hk_ex x₁) + Classical.choose (hk_ex x₂)) := (map_add _ _ _).symm
      map_smul' := fun r x => by
        apply (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
        calc S.f (Classical.choose (hk_ex (r • x)))
            = (f - σ ≫ h') (r • x) := Classical.choose_spec (hk_ex (r • x))
          _ = r • (f - σ ≫ h') x := map_smul _ _ _
          _ = r • S.f (Classical.choose (hk_ex x)) := by rw [Classical.choose_spec (hk_ex x)]
          _ = S.f (r • Classical.choose (hk_ex x)) := (map_smul _ _ _).symm }
  have hkf : k ≫ S.f = f - σ ≫ h' := by
    ext x
    exact Classical.choose_spec (hk_ex x)
  obtain ⟨g, hg⟩ := h1 k
  refine ⟨h' + g ≫ S.f, ?_⟩
  rw [Preadditive.comp_add, ← Category.assoc, hg, hkf, add_sub_cancel]

lemma inDSigma_closed_prod {A : Type u} [Ring A] {P₁ P₀ : ModA A}
    (σ : P₁ ⟶ P₀) {I : Type u} (X : I → ModA A) (hX : ∀ i, InDSigma σ (X i)) :
    InDSigma σ (∏ᶜ X) := by
  intro f
  have hcomp : ∀ i : I, ∃ g_i : P₀ ⟶ X i, σ ≫ g_i = f ≫ Pi.π X i :=
    fun i => hX i (f ≫ Pi.π X i)
  choose g hg using hcomp
  refine ⟨Pi.lift g, ?_⟩
  apply Pi.hom_ext
  intro i
  simpa using hg i

lemma inDSigma_le_inPerpOne {A : Type u} [Ring A] {P₁ P₀ T : ModA A}
    (σ : P₁ ⟶ P₀) (hσ : IsProjPres σ T) {X : ModA A} (hX : InDSigma σ X) :
    InPerpOne T X := by
  rcases hσ with ⟨_, hP₀, p, hσp, hEx, hEpi⟩
  haveI := hP₀
  let imσ : ModA A := ModuleCat.of Aᵐᵒᵖ (LinearMap.range σ.hom)
  let π : P₁ ⟶ imσ := ModuleCat.ofHom σ.hom.rangeRestrict
  let i : imσ ⟶ P₀ := ModuleCat.ofHom (LinearMap.range σ.hom).subtype
  have hπi : π ≫ i = σ := by ext x; rfl
  have hπ_epi : Epi π := (ModuleCat.epi_iff_surjective π).2 (LinearMap.surjective_rangeRestrict σ.hom)
  have hip : i ≫ p = 0 := by
    rw [← cancel_epi π, ← Category.assoc, hπi, hσp, Limits.comp_zero]
  have hS : (ShortComplex.mk i p hip).ShortExact := {
    exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro y hy
      obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1 hEx y hy
      exact ⟨⟨y, ⟨x, hx⟩⟩, rfl⟩
    mono_f := (ModuleCat.mono_iff_injective i).2 Subtype.val_injective
    epi_g := hEpi }
  rw [inPerpOne_iff_hom_surj_of_proj_ses i p hip hS]
  intro f
  obtain ⟨g, hg⟩ := hX (π ≫ f)
  refine ⟨g, ?_⟩
  rw [← cancel_epi π, ← Category.assoc, hπi, hg]

-- Claim 10: Proposition 3.12 (Tilting vs silting with monomorphic presentation / sincere)

def claim_10 : Prop :=
  ∀ (A : Type u) [Ring A] (T : ModA A),
    (IsTilting T ↔ ∃ (P₁ P₀ : ModA A) (σ : P₁ ⟶ P₀), Mono σ ∧ IsSiltingWrt T σ) ∧
    (IsPartialTilting T ↔ ∃ (P₁ P₀ : ModA A) (σ : P₁ ⟶ P₀), Mono σ ∧ IsPartialSiltingWrt T σ) ∧
    (HasProjDimLeOne T → (IsTilting T ↔ (IsSincere T ∧ IsSilting T)))

lemma schanuel_im_projective {A : Type u} [Ring A] {T P₁ P₀ : ModA A}
    (hpdim : HasProjDimLeOne T) {σ : P₁ ⟶ P₀} (hσ : IsProjPres σ T) :
    Projective (ModuleCat.of Aᵐᵒᵖ (LinearMap.range σ.hom)) := by
  rcases hpdim with ⟨Q₁, Q₀, f, q, hfq, hQ₁, hQ₀, hSQ⟩
  rcases hσ with ⟨_, hP₀, p, hσp, hExσ, hEpip⟩
  haveI := hQ₁
  haveI := hQ₀
  haveI := hP₀
  haveI := hSQ.epi_g
  haveI := hEpip
  let E : ModA A := pullbackObj q p
  let fst : E ⟶ Q₀ := pullbackFst q p
  let snd : E ⟶ P₀ := pullbackSnd q p
  have hfst_epi : Epi fst := by
    rw [ModuleCat.epi_iff_surjective]
    intro x
    obtain ⟨y, hy⟩ := ((ModuleCat.epi_iff_surjective p).1 hEpip) (q x)
    exact ⟨⟨(x, y), hy.symm⟩, rfl⟩
  have hsnd_epi : Epi snd := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    obtain ⟨x, hx⟩ := ((ModuleCat.epi_iff_surjective q).1 hSQ.epi_g) (p y)
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  -- Show E is projective via splitting of 0 → Q₁ → E → P₀ → 0
  let jQ : Q₁ ⟶ E := ModuleCat.ofHom
    { toFun := fun z => ⟨(f z, 0), by
        change q (f z) = p 0
        rw [map_zero]
        exact congrArg (fun h : Q₁ ⟶ T => h z) hfq⟩
      map_add' := fun z₁ z₂ => by apply Subtype.ext; ext <;> simp
      map_smul' := fun r z => by apply Subtype.ext; ext <;> simp }
  have hjQsnd : jQ ≫ snd = 0 := by ext z; rfl
  have hSE₁ : (ShortComplex.mk jQ snd hjQsnd).ShortExact := {
    exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      rintro ⟨⟨x, y⟩, hxy⟩ hy0
      have hy : y = 0 := hy0
      have hqx : q x = 0 := by
        have : q x = p y := hxy
        rw [hy, map_zero] at this
        exact this
      obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 hSQ.exact x hqx
      refine ⟨z, ?_⟩
      apply Subtype.ext; ext
      · exact hz
      · exact hy.symm
    mono_f := by
      rw [ModuleCat.mono_iff_injective]
      intro z₁ z₂ hz
      exact (ModuleCat.mono_iff_injective f).1 hSQ.mono_f (congrArg (fun e : E => e.1.1) hz)
    epi_g := hsnd_epi }
  have hEproj : Projective E := by
    rw [projective_iff_inPerpOne_all]
    intro M
    exact inPerpOne_ext_left hSE₁ (inPerpOne_of_projective Q₁ M) (inPerpOne_of_projective P₀ M)
  -- Show im(σ) is a direct summand of E via splitting of 0 → im(σ) → E → Q₀ → 0
  let imσ : ModA A := ModuleCat.of Aᵐᵒᵖ (LinearMap.range σ.hom)
  let jI : imσ ⟶ E := ModuleCat.ofHom
    { toFun := fun w => ⟨(0, w.1), by
        change q 0 = p w.1
        rw [map_zero]
        rcases w.2 with ⟨x, hx⟩
        rw [← hx]
        exact (congrArg (fun h : P₁ ⟶ T => h x) hσp).symm⟩
      map_add' := fun _ _ => by apply Subtype.ext; ext <;> simp
      map_smul' := fun _ _ => by apply Subtype.ext; ext <;> simp }
  have hjIfst : jI ≫ fst = 0 := by ext w; rfl
  have hSE₂ : (ShortComplex.mk jI fst hjIfst).ShortExact := {
    exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      rintro ⟨⟨x, y⟩, hxy⟩ hx0
      have hx : x = 0 := hx0
      have hpy : p y = 0 := by
        have : q x = p y := hxy
        rw [hx, map_zero] at this
        exact this.symm
      obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 hExσ y hpy
      refine ⟨⟨y, ⟨z, hz⟩⟩, ?_⟩
      apply Subtype.ext; ext
      · exact hx.symm
      · rfl
    mono_f := by
      rw [ModuleCat.mono_iff_injective]
      intro w₁ w₂ hw
      exact Subtype.ext (congrArg (fun e : E => e.1.2) hw)
    epi_g := hfst_epi }
  -- Since Q₀ is projective, hSE₂ splits, so jI has a retraction!
  let s : Q₀ ⟶ E := Projective.factorThru (𝟙 Q₀) fst
  have hs : s ≫ fst = 𝟙 Q₀ := Projective.factorThru_comp (𝟙 Q₀) fst
  have hdiff : ∀ e : E, ∃ w : imσ, jI w = e - s (fst e) := by
    intro e
    apply (ShortComplex.moduleCat_exact_iff _).1 hSE₂.exact
    change fst (e - s (fst e)) = 0
    rw [map_sub]
    have hsf : fst (s (fst e)) = fst e := congrArg (fun h : Q₀ ⟶ Q₀ => h (fst e)) hs
    rw [hsf, sub_self]
  let ret : E ⟶ imσ := ModuleCat.ofHom
    { toFun := fun (e : E) => Classical.choose (hdiff e)
      map_add' := fun (e₁ e₂ : E) => by
        apply (ModuleCat.mono_iff_injective jI).1 hSE₂.mono_f
        calc jI (Classical.choose (hdiff (e₁ + e₂)))
            = (e₁ + e₂) - s (fst (e₁ + e₂)) := Classical.choose_spec (hdiff (e₁ + e₂))
          _ = (e₁ - s (fst e₁)) + (e₂ - s (fst e₂)) := by rw [map_add, map_add]; abel
          _ = jI (Classical.choose (hdiff e₁)) + jI (Classical.choose (hdiff e₂)) := by
              rw [Classical.choose_spec (hdiff e₁), Classical.choose_spec (hdiff e₂)]
          _ = jI (Classical.choose (hdiff e₁) + Classical.choose (hdiff e₂)) := (map_add _ _ _).symm
      map_smul' := fun r (e : E) => by
        apply (ModuleCat.mono_iff_injective jI).1 hSE₂.mono_f
        calc jI (Classical.choose (hdiff (r • e)))
            = r • e - s (fst (r • e)) := Classical.choose_spec (hdiff (r • e))
          _ = r • (e - s (fst e)) := by rw [map_smul, map_smul, smul_sub]
          _ = r • jI (Classical.choose (hdiff e)) := by rw [Classical.choose_spec (hdiff e)]
          _ = jI (r • Classical.choose (hdiff e)) := (map_smul _ _ _).symm }
  have hret : jI ≫ ret = 𝟙 imσ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    apply (ModuleCat.mono_iff_injective jI).1 hSE₂.mono_f
    change jI (Classical.choose (hdiff (jI w))) = jI w
    rw [Classical.choose_spec (hdiff (jI w))]
    have h0 : fst (jI w) = 0 := congrArg (fun h : imσ ⟶ Q₀ => h w) hjIfst
    rw [h0, map_zero, sub_zero]
  exact projective_of_isDirectSummand ⟨jI, ret, hret⟩

theorem prove_claim_10 : claim_10 := by
  intro A _ T
  have hpart1_pt : IsPartialTilting T ↔
      ∃ (P₁ P₀ : ModA A) (σ : P₁ ⟶ P₀), Mono σ ∧ IsPartialSiltingWrt T σ := by
    constructor
    · rintro ⟨hTors, hTT⟩
      -- (PT1) implies pdim(T) ≤ 1
      let P₀ : ModA A := Projective.over T
      let p : P₀ ⟶ T := Projective.π T
      let K : ModA A := kernel p
      let iK : K ⟶ P₀ := kernel.ι p
      have hS : (ShortComplex.mk iK p (kernel.condition p)).ShortExact := {
        exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)
        mono_f := inferInstance
        epi_g := inferInstance }
      have hKproj : Projective K := by
        rw [projective_iff_inPerpOne_all]
        intro M
        let E : ModA A := Injective.under M
        let iM : M ⟶ E := Injective.ι M
        let C : ModA A := cokernel iM
        let pC : E ⟶ C := cokernel.π iM
        have hEC : (ShortComplex.mk iM pC (cokernel.condition iM)).ShortExact := {
          exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel iM)
          mono_f := inferInstance
          epi_g := inferInstance }
        have hTC : InPerpOne T C := isTorsionClass_closed_epi hTors (inPerpOne_of_injective T E) pC
        exact inPerpOne_of_ext2_dimshift hS hEC hTC
      have hpres : IsProjPres iK T := ⟨hKproj, inferInstance, p, kernel.condition p, hS.exact, inferInstance⟩
      have hDeq : InDSigma iK = InPerpOne T := funext fun X => propext (inDSigma_eq_inPerpOne_of_mono iK hpres X)
      exact ⟨K, P₀, iK, inferInstance, hpres, by rwa [hDeq], by rw [hDeq]; exact hTT⟩
    · rintro ⟨P₁, P₀, σ, hmono, hpres, hTors, hTD⟩
      have hDeq : InDSigma σ = InPerpOne T := funext fun X => propext (inDSigma_eq_inPerpOne_of_mono σ hpres X)
      exact ⟨by rwa [← hDeq], by rwa [← hDeq]⟩
  have hpart1_t : IsTilting T ↔
      ∃ (P₁ P₀ : ModA A) (σ : P₁ ⟶ P₀), Mono σ ∧ IsSiltingWrt T σ := by
    constructor
    · intro hT
      have hTors : IsTorsionClass (InPerpOne T) := by
        have hEq : InPerpOne T = InGen T := funext fun X => propext (hT X).symm
        rw [hEq]
        exact ⟨InRightHomOrth T, prove_claim_1 A T (fun M hM => (hT M).1 hM)⟩
      obtain ⟨P₁, P₀, σ, hmono, hpres, _, _⟩ := hpart1_pt.1 ⟨hTors, (hT T).1 (inGen_self T)⟩
      refine ⟨P₁, P₀, σ, hmono, hpres, fun M => ?_⟩
      rw [inDSigma_eq_inPerpOne_of_mono σ hpres M]
      exact hT M
    · rintro ⟨P₁, P₀, σ, hmono, hpres, hGD⟩ M
      rw [← inDSigma_eq_inPerpOne_of_mono σ hpres M]
      exact hGD M
  refine ⟨hpart1_t, hpart1_pt, ?_⟩
  intro hpdim
  constructor
  · intro hT
    obtain ⟨P₁, P₀, σ, _, hSilt⟩ := hpart1_t.1 hT
    refine ⟨?_, P₁, P₀, σ, hSilt⟩
    -- Tilting implies sincere via (T3) : 0 → A → T₀ → T₁ → 0
    obtain ⟨T₀, _, φ, _, _, hT₀, _, hSφ, _⟩ := tilting_has_T3 hT
    rcases hT₀ with ⟨J, iT, pT, hiT⟩
    haveI : Mono iT := mono_of_mono_fac hiT
    haveI : Mono φ := hSφ.mono_f
    intro P hP hPnz
    obtain ⟨I, pP, hpP⟩ := epi_from_coprod_regMod P
    let sP : P ⟶ (∐ fun _ : I => regMod A) := Projective.factorThru (𝟙 P) pP
    have hsP : sP ≫ pP = 𝟙 P := Projective.factorThru_comp (𝟙 P) pP
    haveI : Mono sP := mono_of_mono_fac hsP
    haveI : Mono (φ ≫ iT) := mono_comp φ iT
    haveI : Mono (Limits.Sigma.map fun _ : I => (φ ≫ iT)) := coprod_mono_of_mono (φ ≫ iT) I
    let TJ : ModA A := ∐ fun _ : J => T
    let emb : P ⟶ ∐ fun _ : I => TJ := sP ≫ Limits.Sigma.map fun _ : I => (φ ≫ iT)
    have hemb_mono : Mono emb := mono_comp _ _
    have hex : ∃ x : P, x ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hPnz
      rw [IsZero.iff_id_eq_zero]
      ext x
      exact hall x
    obtain ⟨x, hx⟩ := hex
    have hemx : emb x ≠ 0 := fun h0 => hx ((ModuleCat.mono_iff_injective emb).1 hemb_mono (by rw [map_zero]; exact h0))
    classical
    let eI := ModuleCat.coprodIsoDirectSum (fun _ : I => TJ)
    let y : DirectSum I (fun _ => TJ) := eI.hom (emb x)
    have hy0 : y ≠ 0 := fun h0 => hemx ((ModuleCat.mono_iff_injective eI.hom).1 inferInstance (by rw [map_zero]; exact h0))
    have hexI : ∃ i : I, y i ≠ 0 := by
      by_contra hall; push_neg at hall; apply hy0; ext i; exact hall i
    obtain ⟨i, hi⟩ := hexI
    let eJ := ModuleCat.coprodIsoDirectSum (fun _ : J => T)
    let z : DirectSum J (fun _ => T) := eJ.hom (y i)
    have hz0 : z ≠ 0 := fun h0 => hi ((ModuleCat.mono_iff_injective eJ.hom).1 inferInstance (by rw [map_zero]; exact h0))
    have hexJ : ∃ j : J, z j ≠ 0 := by
      by_contra hall; push_neg at hall; apply hz0; ext j; exact hall j
    obtain ⟨j, hj⟩ := hexJ
    let projI : ModuleCat.of Aᵐᵒᵖ (DirectSum I (fun _ => TJ)) ⟶ TJ :=
      ModuleCat.ofHom (DirectSum.component Aᵐᵒᵖ I (fun _ => TJ) i)
    let projJ : ModuleCat.of Aᵐᵒᵖ (DirectSum J (fun _ => T)) ⟶ T :=
      ModuleCat.ofHom (DirectSum.component Aᵐᵒᵖ J (fun _ => T) j)
    refine ⟨emb ≫ eI.hom ≫ projI ≫ eJ.hom ≫ projJ, ?_⟩
    intro hzero
    have hzx : (emb ≫ eI.hom ≫ projI ≫ eJ.hom ≫ projJ) x = 0 := congrArg (fun h : P ⟶ T => h x) hzero
    exact hj hzx
  · rintro ⟨hsinc, P₁, P₀, σ, hpres, hGD⟩
    haveI := hpres.1
    haveI := hpres.2.1
    have himProj : Projective (ModuleCat.of Aᵐᵒᵖ (LinearMap.range σ.hom)) :=
      schanuel_im_projective hpdim hpres
    let imσ : ModA A := ModuleCat.of Aᵐᵒᵖ (LinearMap.range σ.hom)
    let K : ModA A := ModuleCat.of Aᵐᵒᵖ (LinearMap.ker σ.hom)
    let jK : K ⟶ P₁ := ModuleCat.ofHom (LinearMap.ker σ.hom).subtype
    let πσ : P₁ ⟶ imσ := ModuleCat.ofHom σ.hom.rangeRestrict
    have hπσ_epi : Epi πσ := (ModuleCat.epi_iff_surjective πσ).2 (LinearMap.surjective_rangeRestrict σ.hom)
    have hjπ : jK ≫ πσ = 0 := by ext x; exact x.2
    have hSK : (ShortComplex.mk jK πσ hjπ).ShortExact := {
      exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        exact ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩
      mono_f := (ModuleCat.mono_iff_injective jK).2 Subtype.val_injective
      epi_g := hπσ_epi }
    -- Since imσ is projective, hSK splits so K is a direct summand of P₁
    let s : imσ ⟶ P₁ := Projective.factorThru (𝟙 imσ) πσ
    have hs : s ≫ πσ = 𝟙 imσ := Projective.factorThru_comp (𝟙 imσ) πσ
    have hdiff : ∀ x : P₁, ∃ k : K, jK k = x - s (πσ x) := by
      intro x
      apply (ShortComplex.moduleCat_exact_iff _).1 hSK.exact
      change πσ (x - s (πσ x)) = 0
      rw [map_sub]
      have hsp : πσ (s (πσ x)) = πσ x := congrArg (fun h : imσ ⟶ imσ => h (πσ x)) hs
      rw [hsp, sub_self]
    let ret : P₁ ⟶ K := ModuleCat.ofHom
      { toFun := fun x => Classical.choose (hdiff x)
        map_add' := fun x₁ x₂ => by
          apply (ModuleCat.mono_iff_injective jK).1 hSK.mono_f
          calc jK (Classical.choose (hdiff (x₁ + x₂)))
              = (x₁ + x₂) - s (πσ (x₁ + x₂)) := Classical.choose_spec (hdiff (x₁ + x₂))
            _ = (x₁ - s (πσ x₁)) + (x₂ - s (πσ x₂)) := by rw [map_add, map_add]; abel
            _ = jK (Classical.choose (hdiff x₁)) + jK (Classical.choose (hdiff x₂)) := by
                rw [Classical.choose_spec (hdiff x₁), Classical.choose_spec (hdiff x₂)]
            _ = jK (Classical.choose (hdiff x₁) + Classical.choose (hdiff x₂)) := (map_add _ _ _).symm
        map_smul' := fun r x => by
          apply (ModuleCat.mono_iff_injective jK).1 hSK.mono_f
          calc jK (Classical.choose (hdiff (r • x)))
              = r • x - s (πσ (r • x)) := Classical.choose_spec (hdiff (r • x))
            _ = r • (x - s (πσ x)) := by rw [map_smul, map_smul, smul_sub]
            _ = r • jK (Classical.choose (hdiff x)) := by rw [Classical.choose_spec (hdiff x)]
            _ = jK (r • Classical.choose (hdiff x)) := (map_smul _ _ _).symm }
    have hret : jK ≫ ret = 𝟙 K := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro k
      apply (ModuleCat.mono_iff_injective jK).1 hSK.mono_f
      change jK (Classical.choose (hdiff (jK k))) = jK k
      rw [Classical.choose_spec (hdiff (jK k))]
      have h0 : πσ (jK k) = 0 := congrArg (fun h : K ⟶ imσ => h k) hjπ
      rw [h0, map_zero, sub_zero]
    have hKproj : Projective K := projective_of_isDirectSummand ⟨jK, ret, hret⟩
    have hKzero : IsZero K := by
      by_contra hKnz
      obtain ⟨f, hf⟩ := hsinc K hKproj hKnz
      have hTD : InDSigma σ T := (hGD T).1 (inGen_self T)
      obtain ⟨g, hg⟩ := hTD (ret ≫ f)
      apply hf
      calc f = (jK ≫ ret) ≫ f := by rw [hret, Category.id_comp]
        _ = jK ≫ (ret ≫ f) := Category.assoc _ _ _
        _ = jK ≫ (σ ≫ g) := by rw [hg]
        _ = (jK ≫ σ) ≫ g := (Category.assoc _ _ _).symm
        _ = 0 ≫ g := by congr 1; ext k; exact k.2
        _ = 0 := Limits.zero_comp
    have hσmono : Mono σ := by
      rw [ModuleCat.mono_iff_injective]
      intro x₁ x₂ h
      have hker : x₁ - x₂ ∈ LinearMap.ker σ.hom := by change σ (x₁ - x₂) = 0; rw [map_sub, h, sub_self]
      have hk0 : x₁ - x₂ = 0 := by
        have heq : homFromRegMod (M := K) ⟨x₁ - x₂, hker⟩ = 0 := hKzero.eq_of_tgt _ 0
        have h1 := congrArg (fun u : regMod A ⟶ K => (u (1 : Aᵐᵒᵖ)).1) heq
        simpa [homFromRegMod] using h1
      exact sub_eq_zero.1 hk0
    exact hpart1_t.2 ⟨P₁, P₀, σ, hσmono, hpres, hGD⟩

-- Claim 11: Proposition 3.13 (Silting => finendo quasitilting; tilting <=> faithful silting <=> faithful finendo quasitilting)

def claim_11 : Prop :=
  ∀ (A : Type u) [Ring A] (T : ModA A),
    (IsSilting T → (IsFinendo T ∧ IsQuasitilting T)) ∧
    (IsTilting T ↔ (IsFaithful T ∧ IsSilting T)) ∧
    (IsTilting T ↔ (IsFaithful T ∧ IsFinendo T ∧ IsQuasitilting T))

lemma isFinendo_of_gen_closed_prod {A : Type u} [Ring A] {T : ModA A}
    (hprod : InGen T (∏ᶜ fun _ : T => T)) : IsFinendo T := by
  classical
  let prodT : ModA A := ∏ᶜ fun _ : T => T
  rcases (inGen_iff_exists_coprod T prodT).1 hprod with ⟨I, p, hp⟩
  let eCop := ModuleCat.coprodIsoDirectSum (fun _ : I => T)
  let ePi := ModuleCat.piIsoPi (fun _ : T => T)
  let diag : prodT := ePi.inv (fun t : T => t)
  obtain ⟨x₀, hx₀⟩ := ((ModuleCat.epi_iff_surjective p).1 hp) diag
  let x : DirectSum I (fun _ => T) := eCop.hom x₀
  let S : Finset T := x.support.image (fun j => x j)
  refine ⟨⟨S, ?_⟩⟩
  rw [Submodule.eq_top_iff']
  intro t
  rw [Submodule.mem_span_finset]
  let πt : (∏ᶜ fun _ : T => T) ⟶ T := Pi.π (fun _ : T => T) t
  let G : ModuleCat.of Aᵐᵒᵖ (DirectSum I (fun _ => T)) ⟶ T := eCop.inv ≫ p ≫ πt
  have hGt : G x = t := by
    have hx' : eCop.inv x = x₀ := by
      have := congrArg (fun h : (∐ fun _ : I => T) ⟶ (∐ fun _ : I => T) => h x₀) eCop.hom_inv_id
      simpa [x] using this
    change πt (p (eCop.inv x)) = t
    rw [hx', hx₀]
    have hpi : (ePi.inv ≫ πt) (fun s : T => s) = t := by
      rw [ModuleCat.piIsoPi_inv_kernel_ι]
      rfl
    exact hpi
  have hxsum : x = ∑ j ∈ x.support, DirectSum.of (fun _ : I => T) j (x j) :=
    (DirectSum.sum_support_of x).symm
  have htsum : t = ∑ j ∈ x.support, (ModuleCat.ofHom (DirectSum.lof Aᵐᵒᵖ I (fun _ => T) j) ≫ G) (x j) := by
    calc t = G.hom x := hGt.symm
      _ = G.hom (∑ j ∈ x.support, DirectSum.of (fun _ : I => T) j (x j)) := congrArg G.hom hxsum
      _ = ∑ j ∈ x.support, G.hom (DirectSum.of (fun _ : I => T) j (x j)) := map_sum G.hom _ _
      _ = ∑ j ∈ x.support, (ModuleCat.ofHom (DirectSum.lof Aᵐᵒᵖ I (fun _ => T) j) ≫ G) (x j) := by
          apply Finset.sum_congr rfl; intro j _; rfl
  let coeff : T → Module.End Aᵐᵒᵖ T := fun s =>
    ∑ j ∈ x.support.filter (fun j => x j = s),
      (ModuleCat.ofHom (DirectSum.lof Aᵐᵒᵖ I (fun _ => T) j) ≫ G).hom
  refine ⟨coeff, ?_, ?_⟩
  · intro s hs
    simp only [Function.mem_support, ne_eq, coeff] at hs
    have hne : (x.support.filter (fun j => x j = s)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      exact hs (by rw [hempty, Finset.sum_empty])
    obtain ⟨j, hj⟩ := hne
    rw [Finset.mem_filter] at hj
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, hj.1, hj.2⟩)
  · rw [htsum]
    calc ∑ s ∈ S, coeff s • s
        = ∑ s ∈ x.support.image (fun j => x j),
            (∑ j ∈ x.support.filter (fun j => x j = s),
              (ModuleCat.ofHom (DirectSum.lof Aᵐᵒᵖ I (fun _ => T) j) ≫ G).hom) s := rfl
      _ = ∑ s ∈ x.support.image (fun j => x j),
            ∑ j ∈ x.support.filter (fun j => x j = s),
              (ModuleCat.ofHom (DirectSum.lof Aᵐᵒᵖ I (fun _ => T) j) ≫ G) (x j) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [LinearMap.sum_apply]
          apply Finset.sum_congr rfl
          intro j hj
          rw [(Finset.mem_filter.1 hj).2]
      _ = ∑ j ∈ x.support, (ModuleCat.ofHom (DirectSum.lof Aᵐᵒᵖ I (fun _ => T) j) ≫ G) (x j) :=
          Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem _ hj) _

theorem prove_claim_11 : claim_11 := by
  intro A _ T
  have h1 : IsSilting T → (IsFinendo T ∧ IsQuasitilting T) := by
    rintro ⟨P₁, P₀, σ, hpres, hGD⟩
    have hfin : IsFinendo T := by
      apply isFinendo_of_gen_closed_prod
      rw [hGD]
      exact inDSigma_closed_prod σ (fun _ : T => T) (fun _ => (hGD T).1 (inGen_self T))
    have hperp : ∀ M, InGen T M → InPerpOne T M :=
      fun M hM => inDSigma_le_inPerpOne σ hpres ((hGD M).1 hM)
    have hpg : ∀ M, InPres T M ↔ InGen T M := by
      intro M
      refine ⟨inPres_le_inGen, fun hM => ?_⟩
      let I := T ⟶ M
      let Tcop : ModA A := ∐ fun _ : I => T
      let u : Tcop ⟶ M := Sigma.desc fun f => f
      have hu : Epi u := (inGen_iff_universal_epi T M).1 hM
      let K : ModA A := ModuleCat.of Aᵐᵒᵖ (LinearMap.ker u.hom)
      let k : K ⟶ Tcop := ModuleCat.ofHom (LinearMap.ker u.hom).subtype
      have hku : k ≫ u = 0 := by ext x; exact x.2
      have hSu : (ShortComplex.mk k u hku).ShortExact := {
        exact := by
          rw [ShortComplex.moduleCat_exact_iff]
          intro x hx; exact ⟨⟨x, hx⟩, rfl⟩
        mono_f := (ModuleCat.mono_iff_injective k).2 Subtype.val_injective
        epi_g := hu }
      have hK_D : InDSigma σ K := by
        rcases hpres with ⟨_, _, π, hσπ, hExσ, hEpiπ⟩
        intro f
        have hTcop_D : InDSigma σ Tcop := (hGD Tcop).1 (inGen_of_inAdd (inAdd_coprod T I))
        obtain ⟨g, hg⟩ := hTcop_D (f ≫ k)
        have hgu0 : σ ≫ (g ≫ u) = 0 := by
          rw [← Category.assoc, hg, Category.assoc, hku, Limits.comp_zero]
        -- Since P₁ → P₀ → T → 0 is exact, g ≫ u factors through π : P₀ ↠ T
        have hker : LinearMap.ker π.hom ≤ LinearMap.ker (g ≫ u).hom := by
          rw [← hExσ.moduleCat_range_eq_ker]
          rintro _ ⟨x, rfl⟩
          exact congrArg (fun h : P₁ ⟶ M => h x) hgu0
        let h : T ⟶ M := ModuleCat.ofHom
          { toFun := fun t => (g ≫ u) (Classical.choose ((ModuleCat.epi_iff_surjective π).1 hEpiπ t))
            map_add' := fun t₁ t₂ => by
              have h1 := Classical.choose_spec ((ModuleCat.epi_iff_surjective π).1 hEpiπ t₁)
              have h2 := Classical.choose_spec ((ModuleCat.epi_iff_surjective π).1 hEpiπ t₂)
              have h12 := Classical.choose_spec ((ModuleCat.epi_iff_surjective π).1 hEpiπ (t₁ + t₂))
              have hdiff : Classical.choose ((ModuleCat.epi_iff_surjective π).1 hEpiπ (t₁ + t₂)) -
                  (Classical.choose ((ModuleCat.epi_iff_surjective π).1 hEpiπ t₁) +
                   Classical.choose ((ModuleCat.epi_iff_surjective π).1 hEpiπ t₂)) ∈ LinearMap.ker π.hom := by
                change π _ = 0; simp [h1, h2, h12]
              have h0 : (g ≫ u) _ = 0 := hker hdiff
              simpa [sub_eq_zero] using h0
            map_smul' := fun r t => by
              have h1 := Classical.choose_spec ((ModuleCat.epi_iff_surjective π).1 hEpiπ t)
              have hr := Classical.choose_spec ((ModuleCat.epi_iff_surjective π).1 hEpiπ (r • t))
              have hdiff : Classical.choose ((ModuleCat.epi_iff_surjective π).1 hEpiπ (r • t)) -
                  r • Classical.choose ((ModuleCat.epi_iff_surjective π).1 hEpiπ t) ∈ LinearMap.ker π.hom := by
                change π _ = 0; simp [h1, hr]
              have h0 : (g ≫ u) _ = 0 := hker hdiff
              simpa [sub_eq_zero] using h0 }
        have hπh : π ≫ h = g ≫ u := by
          ext y
          have hy := Classical.choose_spec ((ModuleCat.epi_iff_surjective π).1 hEpiπ (π y))
          have hdiff : Classical.choose ((ModuleCat.epi_iff_surjective π).1 hEpiπ (π y)) - y ∈ LinearMap.ker π.hom := by
            change π _ = 0; simp [hy]
          have h0 : (g ≫ u) _ = 0 := hker hdiff
          change (g ≫ u) (Classical.choose ((ModuleCat.epi_iff_surjective π).1 hEpiπ (π y))) = (g ≫ u) y
          simpa [sub_eq_zero] using h0
        let htilde : T ⟶ Tcop := Sigma.ι (fun _ : I => T) h
        have hhu : htilde ≫ u = h := by simp [htilde, u]
        have hdiffu : (g - π ≫ htilde) ≫ u = 0 := by
          rw [Preadditive.sub_comp, Category.assoc, hhu, hπh, sub_self]
        let gtilde : P₀ ⟶ K := ModuleCat.ofHom
          ((g - π ≫ htilde).hom.codRestrict (LinearMap.ker u.hom) (fun y => congrArg (fun z : P₀ ⟶ M => z y) hdiffu))
        refine ⟨gtilde, ?_⟩
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply (ModuleCat.mono_iff_injective k).1 hSu.mono_f
        change k (gtilde (σ x)) = k (f x)
        have hgk : gtilde ≫ k = g - π ≫ htilde := by ext y; rfl
        have h1' : (σ ≫ gtilde) ≫ k = f ≫ k := by
          rw [Category.assoc, hgk, Preadditive.comp_sub, hg, ← Category.assoc, hσπ, Limits.zero_comp, sub_zero]
        exact congrArg (fun z : P₁ ⟶ Tcop => z x) h1'
      exact inPres_of_ses_ker_inGen (inAdd_coprod T I) ((hGD K).2 hK_D) k u hku hSu.exact hu
    exact ⟨hfin, (prove_claim_3 A T).1.2 ⟨hpg, inGen_self T, hperp⟩⟩
  have hfaith_of_tilt : IsTilting T → IsFaithful T := by
    intro hT
    obtain ⟨T₀, _, φ, _, _, hT₀, _, hSφ, _⟩ := tilting_has_T3 hT
    have hA₀ : IsAnnihilatedBy T T₀ := isAnnihilatedBy_inGen (inGen_of_inAdd hT₀)
    rw [IsFaithful, eq_bot_iff]
    intro a ha
    have hφ0 : φ (MulOpposite.op a) = 0 := by
      have h1 : MulOpposite.op a = MulOpposite.op a • (1 : Aᵐᵒᵖ) := by simp
      calc φ (MulOpposite.op a) = φ (MulOpposite.op a • (1 : Aᵐᵒᵖ)) := by rw [← h1]
        _ = MulOpposite.op a • φ (1 : Aᵐᵒᵖ) := map_smul _ _ _
        _ = 0 := hA₀ a ha _
    have ha0 : MulOpposite.op a = 0 := (ModuleCat.mono_iff_injective φ).1 hSφ.mono_f (by rw [map_zero]; exact hφ0)
    have : a = 0 := MulOpposite.op_injective ha0
    rw [this]
    exact (⊥ : TwoSidedIdeal A).zero_mem
  have h2 : IsTilting T ↔ (IsFaithful T ∧ IsSilting T) := by
    constructor
    · intro hT
      obtain ⟨P₁, P₀, σ, _, hSilt⟩ := (prove_claim_10 A T).1.1 hT
      exact ⟨hfaith_of_tilt hT, P₁, P₀, σ, hSilt⟩
    · rintro ⟨hfaith, hSilt⟩
      obtain ⟨hfin, hqt⟩ := h1 hSilt
      exact faithful_finendo_star_is_tilting hfaith hfin hqt.1
  have h3 : IsTilting T ↔ (IsFaithful T ∧ IsFinendo T ∧ IsQuasitilting T) := by
    constructor
    · intro hT
      obtain ⟨hfaith, hSilt⟩ := h2.1 hT
      exact ⟨hfaith, h1 hSilt⟩
    · rintro ⟨hfaith, hfin, hqt⟩
      exact faithful_finendo_star_is_tilting hfaith hfin hqt.1
  exact ⟨h1, h2, h3⟩

-- Claim 12: Proposition 3.14 (S3 characterization of silting modules)

def claim_12 : Prop :=
  ∀ (A : Type u) [Ring A] (T P₁ P₀ : ModA A) (σ : P₁ ⟶ P₀),
    IsProjPres σ T →
    (IsSiltingWrt T σ ↔
      (IsPartialSiltingWrt T σ ∧
        ∃ (T₀ T₁ : ModA A) (φ : regMod A ⟶ T₀) (π : T₀ ⟶ T₁) (h : φ ≫ π = 0),
          InAdd T T₀ ∧ InAdd T T₁ ∧ (ShortComplex.mk φ π h).Exact ∧ Epi π ∧
          IsLeftApprox (InDSigma σ) φ))

theorem prove_claim_12 : claim_12 := by
  intro A _ T P₁ P₀ σ hpres
  constructor
  · intro hSilt
    obtain ⟨hfin, hqt⟩ := (prove_claim_11 A T).1 ⟨P₁, P₀, σ, hSilt⟩
    obtain ⟨_, T₀, T₁, φ, π, hφπ, hT₀, hT₁, hEx, hEpi, happrox⟩ := (prove_claim_5 A T).1 ⟨hfin, hqt⟩
    have hEq : InDSigma σ = InGen T := funext fun M => propext (hSilt.2 M).symm
    have hPS : IsPartialSiltingWrt T σ :=
      ⟨hpres, by rw [hEq]; exact hqt.2, (hSilt.2 T).1 (inGen_self T)⟩
    have happrox' : IsLeftApprox (InDSigma σ) φ := by rwa [hEq]
    exact ⟨hPS, T₀, T₁, φ, π, hφπ, hT₀, hT₁, hEx, hEpi, happrox'⟩
  · rintro ⟨⟨_, hTors, hTD⟩, T₀, T₁, φ, π, hφπ, hT₀, hT₁, hEx, hEpi, happrox⟩
    refine ⟨hpres, fun M => ⟨?_, ?_⟩⟩
    · intro hM
      rcases (inGen_iff_exists_coprod T M).1 hM with ⟨I, f, hf⟩
      exact isTorsionClass_closed_epi hTors (isTorsionClass_closed_coprod hTors (fun _ : I => T) (fun _ => hTD)) f
    · intro hMD
      obtain ⟨I, pM, hpM⟩ := epi_from_coprod_regMod M
      have hcomp : ∀ i : I, ∃ g_i : T₀ ⟶ M, φ ≫ g_i = Sigma.ι (fun _ : I => regMod A) i ≫ pM :=
        fun i => happrox.2 M hMD (Sigma.ι (fun _ : I => regMod A) i ≫ pM)
      choose g hg using hcomp
      have hfac : (Limits.Sigma.map fun _ : I => φ) ≫ Sigma.desc g = pM := by
        apply Sigma.hom_ext; intro i
        have h1 : Sigma.ι (fun _ : I => regMod A) i ≫ (Limits.Sigma.map fun _ : I => φ) =
            φ ≫ Sigma.ι (fun _ : I => T₀) i := by simp [Limits.Sigma.map]
        rw [← Category.assoc, h1, Category.assoc]
        simpa using hg i
      haveI : Epi (Sigma.desc g) := epi_of_epi_fac hfac
      exact inGen_of_epi (inGen_coprod (fun _ : I => T₀) (fun _ => inGen_of_inAdd hT₀)) (Sigma.desc g)

-- Claim 13: Theorem 3.15 (Bongartz complement)

def claim_13 : Prop :=
  ∀ (A : Type u) [Ring A] (T P₁ P₀ : ModA A) (σ : P₁ ⟶ P₀),
    IsPartialSiltingWrt T σ →
    ∃ (M : ModA A), IsSilting (T ⊞ M) ∧ ∀ (X : ModA A), InGen (T ⊞ M) X ↔ InDSigma σ X

theorem prove_claim_13 : claim_13 := by
  intro A _ T P₁ P₀ σ hPS
  obtain ⟨I, M, φ, π, hφπ, _, _, hExM, hπ_epi, hMD, hφapprox, _, _, β, hβpres, hDβ⟩ :=
    bongartz_pushout σ hPS
  let P₁I : ModA A := ∐ fun _ : I => P₁
  let Q₀ : ModA A := regMod A ⊞ (∐ fun _ : I => P₀)
  let γ : (P₁ ⊞ P₁I) ⟶ (P₀ ⊞ Q₀) := biprod.map σ β
  have hγpres : IsProjPres γ (T ⊞ M) := by
    rcases hPS.1 with ⟨hP₁, hP₀, pT, hσp, hExσ, hEpipT⟩
    rcases hβpres with ⟨hP₁I, hQ₀, pM, hβp, hExβ, hEpipM⟩
    haveI := hP₁; haveI := hP₀; haveI := hP₁I; haveI := hQ₀
    haveI := hEpipT; haveI := hEpipM
    let p : (P₀ ⊞ Q₀) ⟶ (T ⊞ M) := biprod.map pT pM
    have hγp : γ ≫ p = 0 := by
      dsimp only [γ, p]
      apply biprod.hom_ext'
      · rw [biprod.inl_map_assoc, biprod.inl_map, ← Category.assoc, hσp, Limits.zero_comp, Limits.comp_zero]
      · rw [biprod.inr_map_assoc, biprod.inr_map, ← Category.assoc, hβp, Limits.zero_comp, Limits.comp_zero]
    refine ⟨inferInstance, inferInstance, p, hγp, ?_, ?_⟩
    · rw [ShortComplex.moduleCat_exact_iff]
      intro z hz
      have hz1 : pT ((biprod.fst : P₀ ⊞ Q₀ ⟶ P₀) z) = 0 := by
        have h1 : (p ≫ (biprod.fst : T ⊞ M ⟶ T)) z = 0 := by
          change (biprod.fst : T ⊞ M ⟶ T) (p z) = 0
          rw [hz, map_zero]
        have h2 : p ≫ (biprod.fst : T ⊞ M ⟶ T) = (biprod.fst : P₀ ⊞ Q₀ ⟶ P₀) ≫ pT := by simp [p]
        rw [h2] at h1
        exact h1
      have hz2 : pM ((biprod.snd : P₀ ⊞ Q₀ ⟶ Q₀) z) = 0 := by
        have h1 : (p ≫ (biprod.snd : T ⊞ M ⟶ M)) z = 0 := by
          change (biprod.snd : T ⊞ M ⟶ M) (p z) = 0
          rw [hz, map_zero]
        have h2 : p ≫ (biprod.snd : T ⊞ M ⟶ M) = (biprod.snd : P₀ ⊞ Q₀ ⟶ Q₀) ≫ pM := by simp [p]
        rw [h2] at h1
        exact h1
      obtain ⟨x₁, hx₁⟩ := (ShortComplex.moduleCat_exact_iff _).1 hExσ _ hz1
      obtain ⟨x₂, hx₂⟩ := (ShortComplex.moduleCat_exact_iff _).1 hExβ _ hz2
      refine ⟨(biprod.inl : P₁ ⟶ P₁ ⊞ P₁I) x₁ + (biprod.inr : P₁I ⟶ P₁ ⊞ P₁I) x₂, ?_⟩
      have htot := congrArg (fun h : P₀ ⊞ Q₀ ⟶ P₀ ⊞ Q₀ => h z) (biprod.total (X := P₀) (Y := Q₀))
      rw [map_add]
      have hl : γ ((biprod.inl : P₁ ⟶ P₁ ⊞ P₁I) x₁) = (biprod.inl : P₀ ⟶ P₀ ⊞ Q₀) (σ x₁) :=
        congrArg (fun h : P₁ ⟶ P₀ ⊞ Q₀ => h x₁) (biprod.inl_map σ β)
      have hr : γ ((biprod.inr : P₁I ⟶ P₁ ⊞ P₁I) x₂) = (biprod.inr : Q₀ ⟶ P₀ ⊞ Q₀) (β x₂) :=
        congrArg (fun h : P₁I ⟶ P₀ ⊞ Q₀ => h x₂) (biprod.inr_map σ β)
      rw [hl, hr, hx₁, hx₂]
      exact htot
    · rw [Preadditive.epi_iff_cancel_zero]
      intro Z g hg
      apply biprod.hom_ext'
      · rw [Limits.comp_zero, ← cancel_epi pT, Limits.comp_zero]
        have := congrArg (fun h : P₀ ⊞ Q₀ ⟶ Z => (biprod.inl : P₀ ⟶ P₀ ⊞ Q₀) ≫ h) hg
        simpa [p] using this
      · rw [Limits.comp_zero, ← cancel_epi pM, Limits.comp_zero]
        have := congrArg (fun h : P₀ ⊞ Q₀ ⟶ Z => (biprod.inr : Q₀ ⟶ P₀ ⊞ Q₀) ≫ h) hg
        simpa [p] using this
  have hDγ_eq : ∀ X, InDSigma γ X ↔ InDSigma σ X := by
    intro X
    constructor
    · intro hX f
      obtain ⟨g, hg⟩ := hX ((biprod.fst : P₁ ⊞ P₁I ⟶ P₁) ≫ f)
      refine ⟨(biprod.inl : P₀ ⟶ P₀ ⊞ Q₀) ≫ g, ?_⟩
      calc σ ≫ (biprod.inl : P₀ ⟶ P₀ ⊞ Q₀) ≫ g
          = ((biprod.inl : P₁ ⟶ P₁ ⊞ P₁I) ≫ γ) ≫ g := by simp [γ]
        _ = (biprod.inl : P₁ ⟶ P₁ ⊞ P₁I) ≫ (γ ≫ g) := Category.assoc _ _ _
        _ = (biprod.inl : P₁ ⟶ P₁ ⊞ P₁I) ≫ (biprod.fst : P₁ ⊞ P₁I ⟶ P₁) ≫ f := by rw [hg]
        _ = f := by simp
    · intro hX f
      obtain ⟨g₁, hg₁⟩ := hX ((biprod.inl : P₁ ⟶ P₁ ⊞ P₁I) ≫ f)
      obtain ⟨g₂, hg₂⟩ := hDβ X hX ((biprod.inr : P₁I ⟶ P₁ ⊞ P₁I) ≫ f)
      refine ⟨biprod.desc g₁ g₂, ?_⟩
      apply biprod.hom_ext'
      · simp [γ, hg₁]
      · simp [γ, hg₂]
  have hDγ_eq_fn : InDSigma γ = InDSigma σ := funext fun X => propext (hDγ_eq X)
  have hTbar_D : InDSigma γ (T ⊞ M) := by
    rw [hDγ_eq_fn]
    exact isTorsionClass_closed_ext hPS.2.1 (biprod_shortExact T M) hPS.2.2 hMD
  have hTbar_PS : IsPartialSiltingWrt (T ⊞ M) γ :=
    ⟨hγpres, by rw [hDγ_eq_fn]; exact hPS.2.1, hTbar_D⟩
  have hMadd : InAdd (T ⊞ M) M := inAdd_of_isDirectSummand ⟨biprod.inr, biprod.snd, by simp⟩ (inAdd_self (T ⊞ M))
  have hTadd : InAdd (T ⊞ M) T := inAdd_of_isDirectSummand ⟨biprod.inl, biprod.fst, by simp⟩ (inAdd_self (T ⊞ M))
  have hTIadd : InAdd (T ⊞ M) (∐ fun _ : I => T) := inAdd_coprod_family (fun _ : I => T) (fun _ => hTadd)
  have hφapprox' : IsLeftApprox (InDSigma γ) φ := by rwa [hDγ_eq_fn]
  have hSilt : IsSiltingWrt (T ⊞ M) γ :=
    (prove_claim_12 A (T ⊞ M) (P₁ ⊞ P₁I) (P₀ ⊞ Q₀) γ hγpres).2
      ⟨hTbar_PS, M, ∐ fun _ : I => T, φ, π, hφπ, hMadd, hTIadd, hExM, hπ_epi, hφapprox'⟩
  refine ⟨M, ⟨P₁ ⊞ P₁I, P₀ ⊞ Q₀, γ, hSilt⟩, fun X => ?_⟩
  rw [hSilt.2 X, hDγ_eq X]

-- Two-term complexes of projectives and derived category Hom helpers (Lemma 3.9(3) and Lemma 4.8(1)-(2))

def twoTermComplex {A : Type u} [Ring A] {P₁ P₀ : ModA A} (σ : P₁ ⟶ P₀) :
    CochainComplex (ModA A) ℤ where
  X
    | Int.negSucc 0 => P₁
    | Int.ofNat 0 => P₀
    | _ => ModuleCat.of Aᵐᵒᵖ PUnit.{u + 1}
  d
    | Int.negSucc 0, Int.ofNat 0 => σ
    | _, _ => 0
  shape i j h := by
    match i, j with
    | Int.negSucc 0, Int.ofNat 0 => exfalso; apply h; change (-1 : ℤ) + 1 = 0; omega
    | Int.negSucc 0, Int.ofNat (_ + 1) => rfl
    | Int.negSucc 0, Int.negSucc _ => rfl
    | Int.ofNat _, _ => rfl
    | Int.negSucc (_ + 1), _ => rfl
  d_comp_d' i j k hij hjk := by
    match i, j, k with
    | Int.negSucc 0, Int.ofNat 0, _ => exact Limits.comp_zero
    | Int.negSucc 0, Int.ofNat (_ + 1), _ => exact Limits.zero_comp
    | Int.negSucc 0, Int.negSucc _, _ => exact Limits.zero_comp
    | Int.ofNat _, _, _ => exact Limits.zero_comp
    | Int.negSucc (_ + 1), _, _ => exact Limits.zero_comp

lemma isZero_punitMod {A : Type u} [Ring A] : IsZero (ModuleCat.of Aᵐᵒᵖ PUnit.{u + 1}) := by
  rw [IsZero.iff_id_eq_zero]
  ext x

lemma projective_punitMod {A : Type u} [Ring A] : Projective (ModuleCat.of Aᵐᵒᵖ PUnit.{u + 1}) := by
  rw [projective_iff_inPerpOne_all]
  intro M
  apply ext1_eq_zero_of_ses_split'
  intro N f g hfg hS
  exact ⟨0, isZero_punitMod.eq_of_src _ _⟩

lemma twoTermComplex_isZero_of_ne {A : Type u} [Ring A] {P₁ P₀ : ModA A} (σ : P₁ ⟶ P₀)
    (i : ℤ) (h1 : i ≠ -1) (h2 : i ≠ 0) : IsZero ((twoTermComplex σ).X i) := by
  match i with
  | Int.negSucc 0 => exact absurd rfl h1
  | Int.ofNat 0 => exact absurd rfl h2
  | Int.ofNat (_ + 1) => exact isZero_punitMod
  | Int.negSucc (_ + 1) => exact isZero_punitMod

lemma twoTermComplex_isStrictlyLE {A : Type u} [Ring A] {P₁ P₀ : ModA A} (σ : P₁ ⟶ P₀) :
    (twoTermComplex σ).IsStrictlyLE 0 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact twoTermComplex_isZero_of_ne σ i (by omega) (by omega)

lemma twoTermComplex_isKProjective {A : Type u} [Ring A] {P₁ P₀ : ModA A}
    [Projective P₁] [Projective P₀] (σ : P₁ ⟶ P₀) :
    (twoTermComplex σ).IsKProjective := by
  haveI : (twoTermComplex σ).IsStrictlyLE 0 := twoTermComplex_isStrictlyLE σ
  haveI : ∀ n : ℤ, Projective ((twoTermComplex σ).X n) := by
    intro n
    match n with
    | Int.negSucc 0 => exact ‹Projective P₁›
    | Int.ofNat 0 => exact ‹Projective P₀›
    | Int.ofNat (_ + 1) => exact projective_punitMod
    | Int.negSucc (_ + 1) => exact projective_punitMod
  exact CochainComplex.isKProjective_of_projective (twoTermComplex σ) 0

def DerivedHomShiftZero {A : Type u} [Ring A] [HasDerivedCategory (ModA A)]
    (X Y : DerivedCategory (ModA A)) (n : ℤ) : Prop :=
  ∀ (φ : X ⟶ Y⟦n⟧), φ = 0

lemma derivedHomShiftZero_iff_nullHomotopic {A : Type u} [Ring A]
    [HasDerivedCategory (ModA A)]
    {K L : CochainComplex (ModA A) ℤ} [K.IsKProjective] (n : ℤ) :
    DerivedHomShiftZero (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) n ↔
      ∀ (f : K ⟶ L⟦n⟧), Nonempty (Homotopy f 0) := by
  let qK := (HomotopyCategory.quotient (ModA A) (ComplexShape.up ℤ)).obj K
  let qLn := (HomotopyCategory.quotient (ModA A) (ComplexShape.up ℤ)).obj (L⟦n⟧)
  let eL : (DerivedCategory.Q.obj L)⟦n⟧ ≅ DerivedCategory.Q.obj (L⟦n⟧) :=
    (DerivedCategory.Q.commShiftIso n).symm.app L
  let eK : DerivedCategory.Qh.obj qK ≅ DerivedCategory.Q.obj K :=
    (DerivedCategory.quotientCompQhIso (ModA A)).app K
  let eLn : DerivedCategory.Qh.obj qLn ≅ DerivedCategory.Q.obj (L⟦n⟧) :=
    (DerivedCategory.quotientCompQhIso (ModA A)).app (L⟦n⟧)
  have hbij := CochainComplex.IsKProjective.Qh_map_bijective (C := ModA A) K qLn
  constructor
  · intro h f
    rw [← HomotopyCategory.quotient_map_eq_zero_iff]
    apply hbij.1
    rw [Functor.map_zero]
    have hφ : eK.inv ≫ DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map f) ≫ eLn.hom ≫ eL.inv = 0 :=
      h _
    have h1 : DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map f) = 0 := by
      rw [← cancel_epi eK.inv, ← cancel_mono eLn.hom, ← cancel_mono eL.inv]
      simpa [Category.assoc] using hφ
    exact h1
  · intro h φ
    obtain ⟨ψ, hψ⟩ := hbij.2 (eK.hom ≫ φ ≫ eL.hom ≫ eLn.inv)
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient (ModA A) (ComplexShape.up ℤ)).map_surjective ψ
    have hf0 : (HomotopyCategory.quotient (ModA A) (ComplexShape.up ℤ)).map f = 0 :=
      (HomotopyCategory.quotient_map_eq_zero_iff f).2 (h f)
    rw [hf0, Functor.map_zero] at hψ
    rw [← cancel_epi eK.hom, ← cancel_mono eL.hom, ← cancel_mono eLn.inv]
    simpa [Category.assoc] using hψ.symm

lemma inDSigma_of_iso {A : Type u} [Ring A] {P₁ P₀ X Y : ModA A} (σ : P₁ ⟶ P₀)
    (e : X ≅ Y) (hX : InDSigma σ X) : InDSigma σ Y := by
  intro f
  obtain ⟨g, hg⟩ := hX (f ≫ e.inv)
  refine ⟨g ≫ e.hom, ?_⟩
  rw [← Category.assoc, hg, Category.assoc, e.inv_hom_id, Category.comp_id]

lemma inRightHomOrth_of_iso {A : Type u} [Ring A] {T X Y : ModA A}
    (e : X ≅ Y) (hX : InRightHomOrth T X) : InRightHomOrth T Y := by
  intro f
  rw [← cancel_mono e.inv, Limits.zero_comp]
  exact hX (f ≫ e.inv)

lemma isStrictlyLE_homology0_exact {A : Type u} [Ring A] (K : CochainComplex (ModA A) ℤ)
    [K.IsStrictlyLE 0] :
    ∃ (π : K.X 0 ⟶ K.homology 0) (h : K.d (-1) 0 ≫ π = 0),
      (ShortComplex.mk (K.d (-1) 0) π h).Exact ∧ Epi π := by
  have h01 : K.d 0 1 = 0 := (K.isZero_of_isStrictlyLE 0 1 (by omega)).eq_of_tgt _ _
  let eCyc : K.cycles 0 ≅ K.X 0 := K.iCyclesIso 0 1 (by simp) h01
  let π : K.X 0 ⟶ K.homology 0 := eCyc.inv ≫ K.homologyπ 0
  have hcomp : K.d (-1) 0 ≫ π = 0 := by
    have hto : K.d (-1) 0 ≫ eCyc.inv = K.toCycles (-1) 0 := by
      rw [← cancel_mono eCyc.hom, Category.assoc, eCyc.inv_hom_id, Category.comp_id]
      exact (K.toCycles_i (-1) 0).symm
    rw [← Category.assoc, hto]
    exact HomologicalComplex.toCycles_comp_homologyπ K (-1) 0
  refine ⟨π, hcomp, ?_, epi_comp _ _⟩
  let S0 : ShortComplex (ModA A) := K.sc' (-1) 0 1
  have hS0_d : S0.f = K.d (-1) 0 := rfl
  have hS0_g : S0.g = K.d 0 1 := rfl
  have hEx0 : (ShortComplex.mk (K.toCycles (-1) 0) (K.homologyπ 0)
      (HomologicalComplex.toCycles_comp_homologyπ K (-1) 0)).Exact := by
    have hH := K.homologyIsCokernel 0
    -- Use ShortComplex.moduleCatLeftHomologyData on S0!
    rw [ShortComplex.moduleCat_exact_iff]
    intro c hc
    let eH : K.homology 0 ≅ (K.sc 0).homology := Iso.refl _
    let eData := (K.sc 0).moduleCatLeftHomologyData
    let eCyc' : K.cycles 0 ≅ eData.K := (K.sc 0).moduleCatCyclesIso
    let eH' : K.homology 0 ≅ eData.H := eData.homologyIso
    have hπH : K.homologyπ 0 ≫ eH'.hom = eCyc'.hom ≫ eData.π :=
      eData.homologyπ_comp_homologyIso_hom
    have h0 : eData.π (eCyc'.hom c) = 0 := by
      have h1 := congrArg (fun u : K.cycles 0 ⟶ eData.H => u c) hπH
      change eH'.hom (K.homologyπ 0 c) = eData.π (eCyc'.hom c) at h1
      rw [hc, map_zero] at h1
      exact h1.symm
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
    have hprev : K.xPrev 0 = K.X (-1) := by
      simp [HomologicalComplex.xPrev]
    refine ⟨eqToHom hprev x, ?_⟩
    apply (ModuleCat.mono_iff_injective eCyc'.hom).1 inferInstance
    have hto' : K.toCycles (-1) 0 ≫ eCyc'.hom = eqToHom hprev.symm ≫ eData.f' := by
      have hsc : (K.sc 0).toCycles ≫ eCyc'.hom = eData.f' := ShortComplex.toCycles_moduleCatCyclesIso_hom (K.sc 0)
      rw [← hsc, ← Category.assoc, cancel_mono eCyc'.hom]
      apply (cancel_mono (K.sc 0).iCycles).1
      simp only [Category.assoc, ShortComplex.toCycles_i]
      have h1 : K.toCycles (-1) 0 ≫ (K.sc 0).iCycles = K.d (-1) 0 := K.toCycles_i (-1) 0
      rw [h1]
      change K.d (-1) 0 = eqToHom hprev.symm ≫ K.dTo 0
      simp [HomologicalComplex.dTo]
    have h2 := congrArg (fun u : K.X (-1) ⟶ eData.K => u (eqToHom hprev x)) hto'
    change eCyc'.hom (K.toCycles (-1) 0 (eqToHom hprev x)) =
      eData.f' (eqToHom hprev.symm (eqToHom hprev x)) at h2
    have h3 : eqToHom hprev.symm (eqToHom hprev x) = x :=
      congrArg (fun u : K.xPrev 0 ⟶ K.xPrev 0 => u x) (eqToHom_trans hprev hprev.symm)
    rw [h2, h3]
    exact hx
  rw [ShortComplex.moduleCat_exact_iff] at hEx0 ⊢
  intro y hy
  obtain ⟨x, hx⟩ := hEx0 (eCyc.inv y) hy
  refine ⟨x, ?_⟩
  have hto : K.d (-1) 0 ≫ eCyc.inv = K.toCycles (-1) 0 := by
    rw [← cancel_mono eCyc.hom, Category.assoc, eCyc.inv_hom_id, Category.comp_id]
    exact (K.toCycles_i (-1) 0).symm
  apply (ModuleCat.mono_iff_injective eCyc.inv).1 inferInstance
  have h1 : eCyc.inv (K.d (-1) 0 x) = K.toCycles (-1) 0 x :=
    congrArg (fun u : K.X (-1) ⟶ K.cycles 0 => u x) hto
  rw [h1, hx]

lemma isStrictlyGE_homology0_exact {A : Type u} [Ring A] (K : CochainComplex (ModA A) ℤ)
    [K.IsStrictlyGE 0] :
    ∃ (ι : K.homology 0 ⟶ K.X 0) (h : ι ≫ K.d 0 1 = 0),
      (ShortComplex.mk ι (K.d 0 1) h).Exact ∧ Mono ι := by
  have hm10 : K.d (-1) 0 = 0 := (K.isZero_of_isStrictlyGE 0 (-1) (by omega)).eq_of_src _ _
  let eOp : K.X 0 ≅ K.opcycles 0 := K.pOpcyclesIso (-1) 0 (by simp) hm10
  let ι : K.homology 0 ⟶ K.X 0 := K.homologyι 0 ≫ eOp.inv
  have hcomp : ι ≫ K.d 0 1 = 0 := by
    have hfr : eOp.inv ≫ K.d 0 1 = K.fromOpcycles 0 1 := by
      rw [← cancel_epi eOp.hom, eOp.hom_inv_id_assoc]
      exact (K.p_fromOpcycles 0 1).symm
    rw [Category.assoc, hfr]
    exact HomologicalComplex.homologyι_comp_fromOpcycles K 0 1
  refine ⟨ι, hcomp, ?_, mono_comp _ _⟩
  let eData := (K.sc 0).moduleCatLeftHomologyData
  let eCyc' : K.cycles 0 ≅ eData.K := (K.sc 0).moduleCatCyclesIso
  let eH' : K.homology 0 ≅ eData.H := eData.homologyIso
  have hf'0 : eData.f' = 0 := by
    rw [← cancel_mono eData.i, Limits.zero_comp]
    have h1 : eData.f' ≫ eData.i = (K.sc 0).f := eData.f'_i
    rw [h1]
    exact (K.isZero_of_isStrictlyGE 0 ((ComplexShape.up ℤ).prev 0) (by simp)).eq_of_src _ _
  have hπ_iso : IsIso eData.π := by
    have hmono : Mono eData.π := by
      rw [ModuleCat.mono_iff_injective]
      intro a b hab
      rw [← sub_eq_zero]
      have h0 : eData.π (a - b) = 0 := by rw [map_sub, hab, sub_self]
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
      change eData.f' x = a - b at hx
      have hx0 : eData.f' x = 0 := congrArg (fun u : (K.sc 0).X₁ ⟶ eData.K => u x) hf'0
      rw [← hx, hx0]
    have hepi : Epi eData.π := (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
    exact isIso_of_mono_of_epi eData.π
  have hι_eq : ι = K.homologyι 0 ≫ eOp.inv := rfl
  -- Note: K.homologyπ 0 ≫ K.homologyι 0 ≫ eOp.inv = K.iCycles 0!
  have hπ_ι : K.homologyπ 0 ≫ ι = K.iCycles 0 := by
    rw [← cancel_mono eOp.hom, Category.assoc, Category.assoc, eOp.inv_hom_id, Category.comp_id]
    exact K.homology_π_ι 0
  rw [ShortComplex.moduleCat_exact_iff]
  intro y hy
  have hyker : y ∈ LinearMap.ker (K.sc 0).g.hom := by
    change (K.sc 0).g y = 0
    have hnext : K.X 1 = K.xNext 0 := by simp [HomologicalComplex.xNext]
    have hg : (K.sc 0).g = K.d 0 1 ≫ eqToHom hnext := by
      simp [HomologicalComplex.dFrom]
    rw [hg]
    change (eqToHom hnext) (K.d 0 1 y) = 0
    rw [hy, map_zero]
  let c : K.cycles 0 := eCyc'.inv ⟨y, hyker⟩
  refine ⟨K.homologyπ 0 c, ?_⟩
  have h1 := congrArg (fun u : K.cycles 0 ⟶ K.X 0 => u c) hπ_ι
  change ι (K.homologyπ 0 c) = K.iCycles 0 c at h1
  rw [h1]
  have h2 : eCyc'.inv ≫ K.iCycles 0 = eData.i := ShortComplex.moduleCatCyclesIso_inv_iCycles (K.sc 0)
  have h3 := congrArg (fun u : eData.K ⟶ K.X 0 => u ⟨y, hyker⟩) h2
  exact h3

lemma twoTermComplex_homology0_iso {A : Type u} [Ring A] {P₁ P₀ T : ModA A}
    (σ : P₁ ⟶ P₀) (p : P₀ ⟶ T) (hσp : σ ≫ p = 0)
    (hEx : (ShortComplex.mk σ p hσp).Exact) (hEpi : Epi p) :
    Nonempty ((twoTermComplex σ).homology 0 ≅ T) := by
  haveI : (twoTermComplex σ).IsStrictlyLE 0 := twoTermComplex_isStrictlyLE σ
  obtain ⟨π₀, hπ₀, hExπ₀, hEpiπ₀⟩ := isStrictlyLE_homology0_exact (twoTermComplex σ)
  let π : P₀ ⟶ (twoTermComplex σ).homology 0 := π₀
  have hEpiπ : Epi π := hEpiπ₀
  haveI := hEpi
  haveI := hEpiπ
  have hker_eq : LinearMap.ker p.hom = LinearMap.ker π.hom := by
    rw [← hEx.moduleCat_range_eq_ker]
    have h2 := hExπ₀.moduleCat_range_eq_ker
    change LinearMap.range σ.hom = LinearMap.ker π.hom at h2
    exact h2
  have hfac1 : ∃ f : (twoTermComplex σ).homology 0 ⟶ T, π ≫ f = p := by
    refine ⟨ModuleCat.ofHom
      { toFun := fun z => p (Classical.choose ((ModuleCat.epi_iff_surjective π).1 hEpiπ z))
        map_add' := fun z₁ z₂ => by
          have h1 := Classical.choose_spec ((ModuleCat.epi_iff_surjective π).1 hEpiπ z₁)
          have h2 := Classical.choose_spec ((ModuleCat.epi_iff_surjective π).1 hEpiπ z₂)
          have h12 := Classical.choose_spec ((ModuleCat.epi_iff_surjective π).1 hEpiπ (z₁ + z₂))
          have hmem : Classical.choose ((ModuleCat.epi_iff_surjective π).1 hEpiπ (z₁ + z₂)) -
              (Classical.choose ((ModuleCat.epi_iff_surjective π).1 hEpiπ z₁) +
               Classical.choose ((ModuleCat.epi_iff_surjective π).1 hEpiπ z₂)) ∈ LinearMap.ker p.hom := by
            rw [hker_eq]
            change π.hom _ = 0
            rw [map_sub, map_add]
            change π _ - (π _ + π _) = 0
            rw [h1, h2, h12]
            exact sub_self _
          have h0 : p.hom _ = 0 := hmem
          rw [map_sub, map_add, sub_eq_zero] at h0
          exact h0
        map_smul' := fun r z => by
          have h1 := Classical.choose_spec ((ModuleCat.epi_iff_surjective π).1 hEpiπ z)
          have hr := Classical.choose_spec ((ModuleCat.epi_iff_surjective π).1 hEpiπ (r • z))
          have hmem : Classical.choose ((ModuleCat.epi_iff_surjective π).1 hEpiπ (r • z)) -
              r • Classical.choose ((ModuleCat.epi_iff_surjective π).1 hEpiπ z) ∈ LinearMap.ker p.hom := by
            rw [hker_eq]
            change π.hom _ = 0
            rw [map_sub, map_smul]
            change π _ - r • π _ = 0
            rw [h1, hr]
            exact sub_self _
          have h0 : p.hom _ = 0 := hmem
          rw [map_sub, map_smul, sub_eq_zero] at h0
          exact h0 }, ?_⟩
    ext y
    have hy := Classical.choose_spec ((ModuleCat.epi_iff_surjective π).1 hEpiπ (π y))
    have hmem : Classical.choose ((ModuleCat.epi_iff_surjective π).1 hEpiπ (π y)) - y ∈ LinearMap.ker p.hom := by
      rw [hker_eq]
      change π.hom _ = 0
      rw [map_sub]
      change π _ - π y = 0
      rw [hy, sub_self]
    have h0 : p.hom _ = 0 := hmem
    change p.hom (Classical.choose ((ModuleCat.epi_iff_surjective π).1 hEpiπ (π y))) = p.hom y
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hfac2 : ∃ g : T ⟶ (twoTermComplex σ).homology 0, p ≫ g = π := by
    refine ⟨ModuleCat.ofHom
      { toFun := fun t => π (Classical.choose ((ModuleCat.epi_iff_surjective p).1 hEpi t))
        map_add' := fun t₁ t₂ => by
          have h1 := Classical.choose_spec ((ModuleCat.epi_iff_surjective p).1 hEpi t₁)
          have h2 := Classical.choose_spec ((ModuleCat.epi_iff_surjective p).1 hEpi t₂)
          have h12 := Classical.choose_spec ((ModuleCat.epi_iff_surjective p).1 hEpi (t₁ + t₂))
          have hmem : Classical.choose ((ModuleCat.epi_iff_surjective p).1 hEpi (t₁ + t₂)) -
              (Classical.choose ((ModuleCat.epi_iff_surjective p).1 hEpi t₁) +
               Classical.choose ((ModuleCat.epi_iff_surjective p).1 hEpi t₂)) ∈ LinearMap.ker π.hom := by
            rw [← hker_eq]
            change p.hom _ = 0
            rw [map_sub, map_add]
            change p _ - (p _ + p _) = 0
            rw [h1, h2, h12, sub_self]
          have h0 : π.hom _ = 0 := hmem
          rw [map_sub, map_add, sub_eq_zero] at h0
          exact h0
        map_smul' := fun r t => by
          have h1 := Classical.choose_spec ((ModuleCat.epi_iff_surjective p).1 hEpi t)
          have hr := Classical.choose_spec ((ModuleCat.epi_iff_surjective p).1 hEpi (r • t))
          have hmem : Classical.choose ((ModuleCat.epi_iff_surjective p).1 hEpi (r • t)) -
              r • Classical.choose ((ModuleCat.epi_iff_surjective p).1 hEpi t) ∈ LinearMap.ker π.hom := by
            rw [← hker_eq]
            change p.hom _ = 0
            rw [map_sub, map_smul]
            change p _ - r • p _ = 0
            rw [h1, hr, sub_self]
          have h0 : π.hom _ = 0 := hmem
          rw [map_sub, map_smul, sub_eq_zero] at h0
          exact h0 }, ?_⟩
    ext y
    have hy := Classical.choose_spec ((ModuleCat.epi_iff_surjective p).1 hEpi (p y))
    have hmem : Classical.choose ((ModuleCat.epi_iff_surjective p).1 hEpi (p y)) - y ∈ LinearMap.ker π.hom := by
      rw [← hker_eq]
      change p.hom _ = 0
      rw [map_sub]
      change p _ - p y = 0
      rw [hy, sub_self]
    have h0 : π.hom _ = 0 := hmem
    change π.hom (Classical.choose ((ModuleCat.epi_iff_surjective p).1 hEpi (p y))) = π.hom y
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  rcases hfac1 with ⟨f, hf⟩
  rcases hfac2 with ⟨g, hg⟩
  refine ⟨{ hom := f, inv := g, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · rw [← cancel_epi π, ← Category.assoc, hf, hg, Category.comp_id]
  · rw [← cancel_epi p, ← Category.assoc, hg, hf, Category.comp_id]

-- Core K-projective computations for Lemma 3.9(3) and Lemma 4.8(1)-(2)

lemma nullHomotopic_shift1_iff_inDSigma {A : Type u} [Ring A] {P₁ P₀ : ModA A}
    [Projective P₁] [Projective P₀] (σ : P₁ ⟶ P₀) (K : CochainComplex (ModA A) ℤ)
    [K.IsStrictlyLE 0] :
    (∀ f : twoTermComplex σ ⟶ K⟦(1 : ℤ)⟧, Nonempty (Homotopy f 0)) ↔
      InDSigma σ (K.homology 0) := by
  obtain ⟨π, hπ, hExπ, hEpiπ⟩ := isStrictlyLE_homology0_exact K
  haveI := hEpiπ
  have hX1 : (twoTermComplex σ).X (-1) = P₁ := rfl
  have hX0 : (twoTermComplex σ).X 0 = P₀ := rfl
  let eX1 : (twoTermComplex σ).X (-1) ≅ P₁ := eqToIso hX1
  let eX0 : (twoTermComplex σ).X 0 ≅ P₀ := eqToIso hX0
  have hdσ' : eX1.inv ≫ (twoTermComplex σ).d (-1) 0 = σ ≫ eX0.inv := by
    ext x
    rfl
  constructor
  · intro hall h
    let f0 : P₁ ⟶ K.X 0 := Projective.factorThru h π
    have hf0 : f0 ≫ π = h := Projective.factorThru_comp h π
    let e0 : K.X 0 ≅ (K⟦(1 : ℤ)⟧).X (-1) := eqToIso (by change K.X 0 = K.X ((-1 : ℤ) + 1); rw [neg_add_cancel])
    let em1 : K.X (-1) ≅ (K⟦(1 : ℤ)⟧).X (-2) := eqToIso (by change K.X (-1) = K.X ((-2 : ℤ) + 1); congr 1)
    let f : twoTermComplex σ ⟶ K⟦(1 : ℤ)⟧ := {
      f := fun i =>
        if hi : i = -1 then
          eqToHom (by rw [hi, hX1]) ≫ f0 ≫ e0.hom ≫ eqToHom (by rw [hi])
        else 0
      comm' := fun i j hij => by
        change i + 1 = j at hij
        by_cases hi : i = -1
        · subst hi
          have hj : j = 0 := by omega
          subst hj
          apply (K.isZero_of_isStrictlyLE 0 (0 + 1) (by omega)).eq_of_tgt
        · by_cases hj : j = -1
          · subst hj
            exact (twoTermComplex_isZero_of_ne σ i hi (by omega)).eq_of_src _ _
          · simp [hi, hj] }
    obtain ⟨H⟩ := hall f
    have hcomm := H.comm (-1)
    rw [dNext_eq H.hom (i := -1) (i' := 0) (by simp),
        prevD_eq H.hom (j := -1) (j' := -2) (by simp)] at hcomm
    let fm1 : P₁ ⟶ (K⟦(1 : ℤ)⟧).X (-1) := eX1.inv ≫ f.f (-1)
    have hf1 : fm1 = f0 ≫ e0.hom := by
      dsimp only [fm1, f, eX1]
      rw [dif_pos rfl]
      simp [eqToIso]
    let H0 : P₀ ⟶ (K⟦(1 : ℤ)⟧).X (-1) := eX0.inv ≫ H.hom 0 (-1)
    let Hm1 : P₁ ⟶ (K⟦(1 : ℤ)⟧).X (-2) := eX1.inv ≫ H.hom (-1) (-2)
    let s₀ : P₀ ⟶ K.X 0 := H0 ≫ e0.inv
    let s₁ : P₁ ⟶ K.X (-1) := Hm1 ≫ em1.inv
    refine ⟨s₀ ≫ π, ?_⟩
    rw [← hf0]
    have hrel : f0 = σ ≫ s₀ + s₁ ≫ (-K.d (-1) 0) := by
      have hc := congrArg (fun u : (twoTermComplex σ).X (-1) ⟶ (K⟦(1 : ℤ)⟧).X (-1) =>
        eX1.inv ≫ u ≫ e0.inv) hcomm
      have hShiftD : (K⟦(1 : ℤ)⟧).d (-2) (-1) = em1.inv ≫ (-K.d (-1) 0) ≫ e0.hom := by
        change (-1 : ℤ) • K.d ((-2 : ℤ) + 1) ((-1 : ℤ) + 1) = _
        simp [em1, e0]
      have hLHS : eX1.inv ≫ f.f (-1) ≫ e0.inv = f0 := by
        rw [← Category.assoc]
        change fm1 ≫ e0.inv = f0
        rw [hf1, Category.assoc, e0.hom_inv_id, Category.comp_id]
      rw [hLHS, HomologicalComplex.zero_f_apply, add_zero, Preadditive.add_comp, Preadditive.comp_add,
        hShiftD] at hc
      have h1 : eX1.inv ≫ ((twoTermComplex σ).d (-1) 0 ≫ H.hom 0 (-1)) ≫ e0.inv = σ ≫ s₀ := by
        rw [← Category.assoc, ← Category.assoc, hdσ']
        simp only [s₀, H0, Category.assoc]
      have h2 : eX1.inv ≫ (H.hom (-1) (-2) ≫ em1.inv ≫ (-K.d (-1) 0) ≫ e0.hom) ≫ e0.inv =
          s₁ ≫ (-K.d (-1) 0) := by
        simp only [s₁, Hm1, Category.assoc, e0.hom_inv_id, Category.comp_id]
      rw [h1, h2] at hc
      exact hc
    simp only [hrel, Preadditive.add_comp, Category.assoc, Preadditive.neg_comp, hπ,
      neg_zero, Limits.comp_zero, add_zero]
  · intro hD f
    let e0 : K.X 0 ≅ (K⟦(1 : ℤ)⟧).X (-1) := eqToIso (by change K.X 0 = K.X ((-1 : ℤ) + 1); rw [neg_add_cancel])
    let em1 : K.X (-1) ≅ (K⟦(1 : ℤ)⟧).X (-2) := eqToIso (by change K.X (-1) = K.X ((-2 : ℤ) + 1); congr 1)
    let fm1 : P₁ ⟶ (K⟦(1 : ℤ)⟧).X (-1) := eX1.inv ≫ f.f (-1)
    let f0 : P₁ ⟶ K.X 0 := fm1 ≫ e0.inv
    obtain ⟨h, hh⟩ := hD (f0 ≫ π)
    let s₀ : P₀ ⟶ K.X 0 := Projective.factorThru h π
    have hs₀ : s₀ ≫ π = h := Projective.factorThru_comp h π
    have hdiffπ : (f0 - σ ≫ s₀) ≫ π = 0 := by
      rw [Preadditive.sub_comp, Category.assoc σ s₀ π, hs₀, hh, sub_self]
    let imd : ModA A := ModuleCat.of Aᵐᵒᵖ (LinearMap.range (K.d (-1) 0).hom)
    let dsurj : K.X (-1) ⟶ imd := ModuleCat.ofHom (K.d (-1) 0).hom.rangeRestrict
    haveI : Epi dsurj := (ModuleCat.epi_iff_surjective dsurj).2 (LinearMap.surjective_rangeRestrict _)
    let diff_to_im : P₁ ⟶ imd := ModuleCat.ofHom
      ((f0 - σ ≫ s₀).hom.codRestrict (LinearMap.range (K.d (-1) 0).hom) (fun x =>
        (ShortComplex.moduleCat_exact_iff _).1 hExπ ((f0 - σ ≫ s₀) x)
          (congrArg (fun u : P₁ ⟶ K.homology 0 => u x) hdiffπ)))
    let s₁ : P₁ ⟶ K.X (-1) := Projective.factorThru diff_to_im dsurj
    have hs₁ : s₁ ≫ K.d (-1) 0 = f0 - σ ≫ s₀ := by
      ext x
      have h1 := congrArg (fun u : P₁ ⟶ imd => u x) (Projective.factorThru_comp diff_to_im dsurj)
      exact congrArg Subtype.val h1
    let hfn : ∀ i j : ℤ, (twoTermComplex σ).X i ⟶ (K⟦(1 : ℤ)⟧).X j := fun i j =>
      if hij : i = 0 ∧ j = -1 then
        eqToHom (by rw [hij.1, hX0]) ≫ s₀ ≫ e0.hom ≫ eqToHom (by rw [hij.2])
      else if hij2 : i = -1 ∧ j = -2 then
        eqToHom (by rw [hij2.1, hX1]) ≫ (-s₁) ≫ em1.hom ≫ eqToHom (by rw [hij2.2])
      else 0
    have hh0 : eX0.inv ≫ hfn 0 (-1) = s₀ ≫ e0.hom := by
      dsimp only [hfn, eX0]
      rw [dif_pos (⟨rfl, rfl⟩ : (0 : ℤ) = 0 ∧ (-1 : ℤ) = -1)]
      simp [eqToIso]
    have hh1 : eX1.inv ≫ hfn (-1) (-2) = (-s₁) ≫ em1.hom := by
      have hne : ¬ ((-1 : ℤ) = 0 ∧ (-2 : ℤ) = -1) := by omega
      dsimp only [hfn, eX1]
      rw [dif_neg hne, dif_pos (⟨rfl, rfl⟩ : (-1 : ℤ) = -1 ∧ (-2 : ℤ) = -2)]
      simp [eqToIso]
    refine ⟨{
      hom := hfn
      zero := fun i j hrel => by
        dsimp only [hfn]
        by_cases h1 : i = 0 ∧ j = -1
        · exfalso; apply hrel; change j + 1 = i; omega
        · by_cases h2 : i = -1 ∧ j = -2
          · exfalso; apply hrel; change j + 1 = i; omega
          · rw [dif_neg h1, dif_neg h2]
      comm := fun i => by
        by_cases hi : i = -1
        · subst hi
          rw [dNext_eq hfn (i := -1) (i' := 0) (by simp),
              prevD_eq hfn (j := -1) (j' := -2) (by simp)]
          have hShiftD : (K⟦(1 : ℤ)⟧).d (-2) (-1) = em1.inv ≫ (-K.d (-1) 0) ≫ e0.hom := by
            change (-1 : ℤ) • K.d ((-2 : ℤ) + 1) ((-1 : ℤ) + 1) = _
            simp [em1, e0]
          apply (cancel_epi eX1.inv).1
          rw [HomologicalComplex.zero_f_apply, add_zero, Preadditive.comp_add,
            ← Category.assoc eX1.inv, hdσ', Category.assoc, hh0,
            ← Category.assoc eX1.inv, hh1, hShiftD]
          have h1 : eX1.inv ≫ f.f (-1) = f0 ≫ e0.hom := by
            dsimp only [f0, fm1]
            rw [Category.assoc, e0.inv_hom_id, Category.comp_id]
          rw [h1]
          simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.assoc,
            em1.hom_inv_id_assoc]
          rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, hs₁, add_sub_cancel]
        · by_cases hi0 : i = 0
          · subst hi0
            exact (K.isZero_of_isStrictlyLE 0 (0 + 1) (by omega)).eq_of_tgt _ _
          · exact (twoTermComplex_isZero_of_ne σ i hi hi0).eq_of_src _ _ }⟩

lemma nullHomotopic_shift_gt1_of_isStrictlyLE {A : Type u} [Ring A] {P₁ P₀ : ModA A}
    (σ : P₁ ⟶ P₀) (K : CochainComplex (ModA A) ℤ) [K.IsStrictlyLE 0] (n : ℤ) (hn : 1 < n)
    (f : twoTermComplex σ ⟶ K⟦n⟧) : Nonempty (Homotopy f 0) := by
  have hf0 : f = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi1 : i = -1
    · subst hi1
      exact (K.isZero_of_isStrictlyLE 0 (-1 + n) (by omega)).eq_of_tgt _ _
    · by_cases hi0 : i = 0
      · subst hi0
        exact (K.isZero_of_isStrictlyLE 0 (0 + n) (by omega)).eq_of_tgt _ _
      · exact (twoTermComplex_isZero_of_ne σ i hi1 hi0).eq_of_src _ _
  exact ⟨Homotopy.ofEq hf0⟩

lemma nullHomotopic_shift0_iff_inRightHomOrth {A : Type u} [Ring A] {P₁ P₀ T : ModA A}
    (σ : P₁ ⟶ P₀) (p : P₀ ⟶ T) (hσp : σ ≫ p = 0)
    (hEx : (ShortComplex.mk σ p hσp).Exact) (hEpi : Epi p)
    (K : CochainComplex (ModA A) ℤ) [K.IsStrictlyGE 0] :
    (∀ f : twoTermComplex σ ⟶ K⟦(0 : ℤ)⟧, Nonempty (Homotopy f 0)) ↔
      InRightHomOrth T (K.homology 0) := by
  obtain ⟨ι, hι, hExι, hMonoι⟩ := isStrictlyGE_homology0_exact K
  haveI := hMonoι
  let e0 : K.X 0 ≅ (K⟦(0 : ℤ)⟧).X 0 := eqToIso (by change K.X 0 = K.X (0 + 0); simp)
  have hdσ : (twoTermComplex σ).d (-1) 0 = σ := rfl
  constructor
  · intro hall g
    let g0 : P₀ ⟶ K.X 0 := p ≫ g ≫ ι
    let f : twoTermComplex σ ⟶ K⟦(0 : ℤ)⟧ := {
      f := fun i =>
        if hi : i = 0 then
          eqToHom (by subst hi; rfl) ≫ g0 ≫ e0.hom ≫ eqToHom (by subst hi; rfl)
        else 0
      comm' := fun i j hij => by
        change i + 1 = j at hij
        by_cases hi : i = 0
        · subst hi
          have hj : j = 1 := by omega
          subst hj
          have h10 : ¬ ((1 : ℤ) = 0) := by omega
          have hd01 : (K⟦(0 : ℤ)⟧).d 0 1 = e0.inv ≫ K.d 0 1 ≫ eqToHom (by change K.X 1 = K.X (1 + 0); simp) := by
            change (1 : ℤ) • K.d (0 + 0) (1 + 0) = _
            simp [e0]
          rw [dif_pos rfl, dif_neg h10]
          change (eqToHom _ ≫ g0 ≫ e0.hom ≫ eqToHom _) ≫ (K⟦(0 : ℤ)⟧).d 0 1 = 0 ≫ 0
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id, hd01,
            Category.assoc, e0.hom_inv_id_assoc, g0, hι, Limits.comp_zero, Limits.zero_comp]
        · by_cases hj : j = 0
          · subst hj
            have hi1 : i = -1 := by omega
            subst hi1
            have hm10 : ¬ ((-1 : ℤ) = 0) := by omega
            rw [dif_pos rfl, dif_neg hm10]
            change (0 : P₁ ⟶ (K⟦(0 : ℤ)⟧).X (-1)) ≫ (K⟦(0 : ℤ)⟧).d (-1) 0 =
              σ ≫ (eqToHom rfl ≫ g0 ≫ e0.hom ≫ eqToHom rfl)
            rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Limits.zero_comp]
            dsimp only [g0]
            rw [← Category.assoc, ← Category.assoc, hσp, Limits.zero_comp, Limits.zero_comp]
          · simp [hi, hj] }
    obtain ⟨H⟩ := hall f
    have hcomm := H.comm 0
    rw [dNext_eq H.hom (i := 0) (i' := 1) (by simp),
        prevD_eq H.hom (j := 0) (j' := -1) (by simp)] at hcomm
    have h1 : H.hom 1 0 = 0 :=
      (twoTermComplex_isZero_of_ne σ 1 (by omega) (by omega)).eq_of_src _ _
    have h2 : H.hom 0 (-1) = 0 :=
      (K.isZero_of_isStrictlyGE 0 ((-1 : ℤ) + 0) (by omega)).eq_of_tgt _ _
    rw [h1, h2, Limits.comp_zero, Limits.zero_comp, add_zero, HomologicalComplex.zero_f_apply, add_zero] at hcomm
    have hf0 : g0 ≫ e0.hom = 0 := by simpa [f] using hcomm
    rw [← cancel_epi p, ← cancel_mono ι, Limits.comp_zero, Limits.zero_comp]
    rw [← cancel_mono e0.hom, Limits.zero_comp]
    exact hf0
  · intro horth f
    have hf0 : f = 0 := by
      apply HomologicalComplex.hom_ext
      intro i
      by_cases hi : i = 0
      · subst hi
        let f0 : P₀ ⟶ K.X 0 := f.f 0 ≫ e0.inv
        have hσf0 : σ ≫ f0 = 0 := by
          have hc := f.comm (-1) 0
          have hm1 : f.f (-1) = 0 :=
            (K.isZero_of_isStrictlyGE 0 ((-1 : ℤ) + 0) (by omega)).eq_of_tgt _ _
          rw [hm1, Limits.zero_comp] at hc
          have hc' : (twoTermComplex σ).d (-1) 0 ≫ f.f 0 = 0 := hc.symm
          change (twoTermComplex σ).d (-1) 0 ≫ f.f 0 ≫ e0.inv = 0
          rw [← Category.assoc, hc', Limits.zero_comp]
        have hf0d : f0 ≫ K.d 0 1 = 0 := by
          have hc := f.comm 0 1
          have hd01 : (twoTermComplex σ).d 0 1 = 0 := rfl
          rw [hd01, Limits.zero_comp] at hc
          let e1 : K.X 1 ≅ (K⟦(0 : ℤ)⟧).X 1 := eqToIso (by change K.X 1 = K.X (1 + 0); simp)
          have hShiftD : (K⟦(0 : ℤ)⟧).d 0 1 = e0.inv ≫ K.d 0 1 ≫ e1.hom := by
            change (1 : ℤ) • K.d (0 + 0) (1 + 0) = _
            simp [e0, e1]
          rw [hShiftD] at hc
          have h1 := congrArg (fun u : (twoTermComplex σ).X 0 ⟶ (K⟦(0 : ℤ)⟧).X 1 => u ≫ e1.inv) hc
          change (f.f 0 ≫ e0.inv ≫ K.d 0 1 ≫ e1.hom) ≫ e1.inv = 0 ≫ e1.inv at h1
          rw [Limits.zero_comp] at h1
          have h2 : (f.f 0 ≫ e0.inv ≫ K.d 0 1 ≫ e1.hom) ≫ e1.inv = f0 ≫ K.d 0 1 := by
            change ((f.f 0 : P₀ ⟶ _) ≫ e0.inv ≫ K.d 0 1 ≫ e1.hom) ≫ e1.inv = (f.f 0 : P₀ ⟶ _) ≫ e0.inv ≫ K.d 0 1
            simp only [Category.assoc, e1.hom_inv_id, Category.comp_id]
          rw [h2] at h1
          exact h1
        -- Factor f0 through ι : K.homology 0 ↪ K.X 0 and through p : P₀ ↠ T
        have hlift : ∀ y : P₀, ∃ z : K.homology 0, ι z = f0 y := fun y =>
          (ShortComplex.moduleCat_exact_iff _).1 hExι (f0 y)
            (congrArg (fun u : P₀ ⟶ K.X 1 => u y) hf0d)
        let fH : P₀ ⟶ K.homology 0 := ModuleCat.ofHom
          { toFun := fun y => Classical.choose (hlift y)
            map_add' := fun y₁ y₂ => by
              apply (ModuleCat.mono_iff_injective ι).1 hMonoι
              calc ι (Classical.choose (hlift (y₁ + y₂)))
                  = f0 (y₁ + y₂) := Classical.choose_spec (hlift (y₁ + y₂))
                _ = f0 y₁ + f0 y₂ := map_add _ _ _
                _ = ι (Classical.choose (hlift y₁)) + ι (Classical.choose (hlift y₂)) := by
                    rw [Classical.choose_spec (hlift y₁), Classical.choose_spec (hlift y₂)]
                _ = ι (Classical.choose (hlift y₁) + Classical.choose (hlift y₂)) := (map_add _ _ _).symm
            map_smul' := fun r y => by
              apply (ModuleCat.mono_iff_injective ι).1 hMonoι
              calc ι (Classical.choose (hlift (r • y)))
                  = f0 (r • y) := Classical.choose_spec (hlift (r • y))
                _ = r • f0 y := map_smul _ _ _
                _ = r • ι (Classical.choose (hlift y)) := by rw [Classical.choose_spec (hlift y)]
                _ = ι (r • Classical.choose (hlift y)) := (map_smul _ _ _).symm }
        have hfHι : fH ≫ ι = f0 := by ext y; exact Classical.choose_spec (hlift y)
        have hσfH : σ ≫ fH = 0 := by
          rw [← cancel_mono ι, Category.assoc, hfHι, hσf0, Limits.zero_comp]
        have hker : LinearMap.ker p.hom ≤ LinearMap.ker fH.hom := by
          rw [← hEx.moduleCat_range_eq_ker]
          rintro _ ⟨x, rfl⟩
          exact congrArg (fun u : P₁ ⟶ K.homology 0 => u x) hσfH
        let g : T ⟶ K.homology 0 := ModuleCat.ofHom
          { toFun := fun t => fH (Classical.choose ((ModuleCat.epi_iff_surjective p).1 hEpi t))
            map_add' := fun t₁ t₂ => by
              have h1 := Classical.choose_spec ((ModuleCat.epi_iff_surjective p).1 hEpi t₁)
              have h2 := Classical.choose_spec ((ModuleCat.epi_iff_surjective p).1 hEpi t₂)
              have h12 := Classical.choose_spec ((ModuleCat.epi_iff_surjective p).1 hEpi (t₁ + t₂))
              have hmem : Classical.choose ((ModuleCat.epi_iff_surjective p).1 hEpi (t₁ + t₂)) -
                  (Classical.choose ((ModuleCat.epi_iff_surjective p).1 hEpi t₁) +
                   Classical.choose ((ModuleCat.epi_iff_surjective p).1 hEpi t₂)) ∈ LinearMap.ker p.hom := by
                change p _ = 0; simp [h1, h2, h12]
              have h0 : fH _ = 0 := hker hmem
              rw [map_sub, map_add, sub_eq_zero] at h0
              exact h0
            map_smul' := fun r t => by
              have h1 := Classical.choose_spec ((ModuleCat.epi_iff_surjective p).1 hEpi t)
              have hr := Classical.choose_spec ((ModuleCat.epi_iff_surjective p).1 hEpi (r • t))
              have hmem : Classical.choose ((ModuleCat.epi_iff_surjective p).1 hEpi (r • t)) -
                  r • Classical.choose ((ModuleCat.epi_iff_surjective p).1 hEpi t) ∈ LinearMap.ker p.hom := by
                change p _ = 0; simp [h1, hr]
              have h0 : fH _ = 0 := hker hmem
              rw [map_sub, map_smul, sub_eq_zero] at h0
              exact h0 }
        have hpg : p ≫ g = fH := by
          ext y
          have hy := Classical.choose_spec ((ModuleCat.epi_iff_surjective p).1 hEpi (p y))
          have hmem : Classical.choose ((ModuleCat.epi_iff_surjective p).1 hEpi (p y)) - y ∈ LinearMap.ker p.hom := by
            change p _ = 0; simp [hy]
          have h0 : fH _ = 0 := hker hmem
          change fH (Classical.choose ((ModuleCat.epi_iff_surjective p).1 hEpi (p y))) = fH y
          rw [map_sub, sub_eq_zero] at h0
          exact h0
        have hg0 : g = 0 := horth g
        have hf00 : f0 = 0 := by rw [← hfHι, ← hpg, hg0, Limits.comp_zero, Limits.zero_comp]
        rw [HomologicalComplex.zero_f_apply, ← cancel_mono e0.inv, Limits.zero_comp]
        exact hf00
      · by_cases hi1 : i = -1
        · subst hi1
          exact (K.isZero_of_isStrictlyGE 0 ((-1 : ℤ) + 0) (by omega)).eq_of_tgt _ _
        · exact (twoTermComplex_isZero_of_ne σ i hi1 hi).eq_of_src _ _
    exact ⟨Homotopy.ofEq hf0⟩

lemma nullHomotopic_shift_lt0_of_isStrictlyGE {A : Type u} [Ring A] {P₁ P₀ : ModA A}
    (σ : P₁ ⟶ P₀) (K : CochainComplex (ModA A) ℤ) [K.IsStrictlyGE 0] (n : ℤ) (hn : n < 0)
    (f : twoTermComplex σ ⟶ K⟦n⟧) : Nonempty (Homotopy f 0) := by
  have hf0 : f = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi1 : i = -1
    · subst hi1
      exact (K.isZero_of_isStrictlyGE 0 (-1 + n) (by omega)).eq_of_tgt _ _
    · by_cases hi0 : i = 0
      · subst hi0
        exact (K.isZero_of_isStrictlyGE 0 (0 + n) (by omega)).eq_of_tgt _ _
      · exact (twoTermComplex_isZero_of_ne σ i hi1 hi0).eq_of_src _ _
  exact ⟨Homotopy.ofEq hf0⟩

-- Claim 9: Lemma 3.9 (Properties of D_σ, parts (1), (2), and (3))

def claim_9 : Prop :=
  ∀ (A : Type u) [Ring A] (P₁ P₀ T : ModA A) (σ : P₁ ⟶ P₀),
    IsProjPres σ T →
    (∀ (X Y : ModA A) (p : X ⟶ Y), Epi p → InDSigma σ X → InDSigma σ Y) ∧
    (∀ (S : ShortComplex (ModA A)), S.ShortExact →
      InDSigma σ S.X₁ → InDSigma σ S.X₃ → InDSigma σ S.X₂) ∧
    (∀ (I : Type u) (X : I → ModA A), (∀ i, InDSigma σ (X i)) → InDSigma σ (∏ᶜ X)) ∧
    (∀ (X : ModA A), InDSigma σ X → InPerpOne T X) ∧
    (∀ (X : ModA A),
      letI : HasDerivedCategory (ModA A) := HasDerivedCategory.standard _
      (InDSigma σ X ↔ ∃ (Q₁ Q₀ : ModA A) (ω : Q₁ ⟶ Q₀), IsProjPres ω X ∧
        DerivedHomShiftZero (DerivedCategory.Q.obj (twoTermComplex σ))
          (DerivedCategory.Q.obj (twoTermComplex ω)) 1) ∧
      (InDSigma σ X ↔ ∀ (Q₁ Q₀ : ModA A) (ω : Q₁ ⟶ Q₀), IsProjPres ω X →
        DerivedHomShiftZero (DerivedCategory.Q.obj (twoTermComplex σ))
          (DerivedCategory.Q.obj (twoTermComplex ω)) 1))

theorem prove_claim_9 : claim_9 := by
  intro A _ P₁ P₀ T σ hpres
  haveI := hpres.1
  haveI := hpres.2.1
  refine ⟨fun X Y p hp hX => inDSigma_closed_epi σ hX p,
    fun S hS h1 h3 => inDSigma_closed_ext σ hS h1 h3,
    fun I X hX => inDSigma_closed_prod σ X hX,
    fun X hX => inDSigma_le_inPerpOne σ hpres hX, ?_⟩
  intro X
  letI : HasDerivedCategory (ModA A) := HasDerivedCategory.standard _
  haveI : (twoTermComplex σ).IsKProjective := twoTermComplex_isKProjective σ
  have hiff_any : ∀ (Q₁ Q₀ : ModA A) (ω : Q₁ ⟶ Q₀), IsProjPres ω X →
      (InDSigma σ X ↔ DerivedHomShiftZero (DerivedCategory.Q.obj (twoTermComplex σ))
        (DerivedCategory.Q.obj (twoTermComplex ω)) 1) := by
    intro Q₁ Q₀ ω hω
    rcases hω with ⟨_, _, pX, hωp, hExω, hEpiω⟩
    haveI : (twoTermComplex ω).IsStrictlyLE 0 := twoTermComplex_isStrictlyLE ω
    obtain ⟨e⟩ := twoTermComplex_homology0_iso ω pX hωp hExω hEpiω
    rw [derivedHomShiftZero_iff_nullHomotopic, nullHomotopic_shift1_iff_inDSigma]
    exact ⟨fun h => inDSigma_of_iso σ e.symm h, fun h => inDSigma_of_iso σ e h⟩
  have hex_pres : ∃ (Q₁ Q₀ : ModA A) (ω : Q₁ ⟶ Q₀), IsProjPres ω X := by
    let Q₀ : ModA A := Projective.over X
    let pX : Q₀ ⟶ X := Projective.π X
    let K : ModA A := kernel pX
    let Q₁ : ModA A := Projective.over K
    let ω : Q₁ ⟶ Q₀ := Projective.π K ≫ kernel.ι pX
    have hωp : ω ≫ pX = 0 := by simp [ω]
    refine ⟨Q₁, Q₀, ω, inferInstance, inferInstance, pX, hωp, ?_, inferInstance⟩
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    have hExK := ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (kernel.ι pX) pX (kernel.condition pX))
      (kernelIsKernel pX)
    obtain ⟨k, hk⟩ := (ShortComplex.moduleCat_exact_iff _).1 hExK y hy
    obtain ⟨q, hq⟩ := ((ModuleCat.epi_iff_surjective (Projective.π K)).1 inferInstance) k
    refine ⟨q, ?_⟩
    change kernel.ι pX (Projective.π K q) = y
    rw [hq, hk]
  constructor
  · constructor
    · intro hX
      obtain ⟨Q₁, Q₀, ω, hω⟩ := hex_pres
      exact ⟨Q₁, Q₀, ω, hω, (hiff_any Q₁ Q₀ ω hω).1 hX⟩
    · rintro ⟨Q₁, Q₀, ω, hω, hzero⟩
      exact (hiff_any Q₁ Q₀ ω hω).2 hzero
  · constructor
    · intro hX Q₁ Q₀ ω hω
      exact (hiff_any Q₁ Q₀ ω hω).1 hX
    · intro hall
      obtain ⟨Q₁, Q₀, ω, hω⟩ := hex_pres
      exact (hiff_any Q₁ Q₀ ω hω).2 (hall Q₁ Q₀ ω hω)

-- Claim 14: Lemma 4.8(1)

def claim_14 : Prop :=
  ∀ (A : Type u) [Ring A] (P₁ P₀ : ModA A) (σ : P₁ ⟶ P₀),
    Projective P₁ → Projective P₀ →
    letI : HasDerivedCategory (ModA A) := HasDerivedCategory.standard _
    (∀ (X : DerivedCategory (ModA A)), X.IsLE 0 →
      ((∀ i : ℤ, 0 < i → DerivedHomShiftZero (DerivedCategory.Q.obj (twoTermComplex σ)) X i) ↔
        InDSigma σ ((DerivedCategory.homologyFunctor (ModA A) 0).obj X))) ∧
    (∀ (M : ModA A),
      InDSigma σ M ↔
        ∀ i : ℤ, 0 < i →
          DerivedHomShiftZero (DerivedCategory.Q.obj (twoTermComplex σ))
            ((DerivedCategory.singleFunctor (ModA A) 0).obj M) i)

theorem prove_claim_14 : claim_14 := by
  intro A _ P₁ P₀ σ hP₁ hP₀
  letI : HasDerivedCategory (ModA A) := HasDerivedCategory.standard _
  haveI : (twoTermComplex σ).IsKProjective := twoTermComplex_isKProjective σ
  have hpart1 : ∀ (X : DerivedCategory (ModA A)), X.IsLE 0 →
      ((∀ i : ℤ, 0 < i → DerivedHomShiftZero (DerivedCategory.Q.obj (twoTermComplex σ)) X i) ↔
        InDSigma σ ((DerivedCategory.homologyFunctor (ModA A) 0).obj X)) := by
    intro X hXle
    obtain ⟨K, hK, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE X 0
    haveI := hK
    have eH : (DerivedCategory.homologyFunctor (ModA A) 0).obj X ≅ K.homology 0 :=
      (DerivedCategory.homologyFunctor (ModA A) 0).mapIso e ≪≫
        (DerivedCategory.homologyFunctorFactors (ModA A) 0).app K
    have hshiftIso : ∀ i : ℤ,
        DerivedHomShiftZero (DerivedCategory.Q.obj (twoTermComplex σ)) X i ↔
        DerivedHomShiftZero (DerivedCategory.Q.obj (twoTermComplex σ)) (DerivedCategory.Q.obj K) i := by
      intro i
      let ei : X⟦i⟧ ≅ (DerivedCategory.Q.obj K)⟦i⟧ := (shiftFunctor (DerivedCategory (ModA A)) i).mapIso e
      constructor
      · intro h φ
        rw [← cancel_mono ei.inv, Limits.zero_comp]
        exact h (φ ≫ ei.inv)
      · intro h φ
        rw [← cancel_mono ei.hom, Limits.zero_comp]
        exact h (φ ≫ ei.hom)
    constructor
    · intro hall
      have h1 := (derivedHomShiftZero_iff_nullHomotopic (K := twoTermComplex σ) (L := K) 1).1
        ((hshiftIso 1).1 (hall 1 (by omega)))
      exact inDSigma_of_iso σ eH.symm ((nullHomotopic_shift1_iff_inDSigma σ K).1 h1)
    · intro hD i hi
      rw [hshiftIso i, derivedHomShiftZero_iff_nullHomotopic]
      by_cases hi1 : i = 1
      · subst hi1
        exact (nullHomotopic_shift1_iff_inDSigma σ K).2 (inDSigma_of_iso σ eH hD)
      · exact nullHomotopic_shift_gt1_of_isStrictlyLE σ K i (by omega)
  refine ⟨hpart1, fun M => ?_⟩
  have hH0 : (DerivedCategory.homologyFunctor (ModA A) 0).obj
      ((DerivedCategory.singleFunctor (ModA A) 0).obj M) ≅ M :=
    (DerivedCategory.homologyFunctorFactors (ModA A) 0).app ((CochainComplex.singleFunctor (ModA A) 0).obj M) ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M
  have h1 := hpart1 ((DerivedCategory.singleFunctor (ModA A) 0).obj M) inferInstance
  exact ⟨fun hM => h1.2 (inDSigma_of_iso σ hH0.symm hM), fun h => inDSigma_of_iso σ hH0 (h1.1 h)⟩

-- Claim 15: Lemma 4.8(2)

def claim_15 : Prop :=
  ∀ (A : Type u) [Ring A] (P₁ P₀ : ModA A) (σ : P₁ ⟶ P₀),
    Projective P₁ → Projective P₀ →
    letI : HasDerivedCategory (ModA A) := HasDerivedCategory.standard _
    let T : ModA A := (DerivedCategory.homologyFunctor (ModA A) 0).obj (DerivedCategory.Q.obj (twoTermComplex σ))
    (∀ (X : DerivedCategory (ModA A)), X.IsGE 0 →
      ((∀ i : ℤ, i ≤ 0 → DerivedHomShiftZero (DerivedCategory.Q.obj (twoTermComplex σ)) X i) ↔
        InRightHomOrth T ((DerivedCategory.homologyFunctor (ModA A) 0).obj X))) ∧
    (∀ (M : ModA A),
      InRightHomOrth T M ↔
        ∀ i : ℤ, i ≤ 0 →
          DerivedHomShiftZero (DerivedCategory.Q.obj (twoTermComplex σ))
            ((DerivedCategory.singleFunctor (ModA A) 0).obj M) i)

theorem prove_claim_15 : claim_15 := by
  intro A _ P₁ P₀ σ hP₁ hP₀
  letI : HasDerivedCategory (ModA A) := HasDerivedCategory.standard _
  haveI : (twoTermComplex σ).IsKProjective := twoTermComplex_isKProjective σ
  haveI : (twoTermComplex σ).IsStrictlyLE 0 := twoTermComplex_isStrictlyLE σ
  let T : ModA A := (DerivedCategory.homologyFunctor (ModA A) 0).obj (DerivedCategory.Q.obj (twoTermComplex σ))
  have eT : T ≅ (twoTermComplex σ).homology 0 :=
    (DerivedCategory.homologyFunctorFactors (ModA A) 0).app (twoTermComplex σ)
  obtain ⟨π₀, hπ₀, hEx₀, hEpi₀⟩ := isStrictlyLE_homology0_exact (twoTermComplex σ)
  let π : P₀ ⟶ (twoTermComplex σ).homology 0 := π₀
  have hπ : σ ≫ π = 0 := hπ₀
  haveI : Epi π := hEpi₀
  let p : P₀ ⟶ T := π ≫ eT.inv
  have hσp : σ ≫ p = 0 := by
    dsimp only [p]
    rw [← Category.assoc, hπ, Limits.zero_comp]
  have hExp : (ShortComplex.mk σ p hσp).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    have hπy : π y = 0 :=
      (ModuleCat.mono_iff_injective eT.inv).1 inferInstance (by rw [map_zero]; exact hy)
    exact (ShortComplex.moduleCat_exact_iff _).1 hEx₀ y hπy
  have hEpip : Epi p := epi_comp π eT.inv
  have hpart1 : ∀ (X : DerivedCategory (ModA A)), X.IsGE 0 →
      ((∀ i : ℤ, i ≤ 0 → DerivedHomShiftZero (DerivedCategory.Q.obj (twoTermComplex σ)) X i) ↔
        InRightHomOrth T ((DerivedCategory.homologyFunctor (ModA A) 0).obj X)) := by
    intro X hXge
    obtain ⟨K, hK, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE X 0
    haveI := hK
    have eH : (DerivedCategory.homologyFunctor (ModA A) 0).obj X ≅ K.homology 0 :=
      (DerivedCategory.homologyFunctor (ModA A) 0).mapIso e ≪≫
        (DerivedCategory.homologyFunctorFactors (ModA A) 0).app K
    have hshiftIso : ∀ i : ℤ,
        DerivedHomShiftZero (DerivedCategory.Q.obj (twoTermComplex σ)) X i ↔
        DerivedHomShiftZero (DerivedCategory.Q.obj (twoTermComplex σ)) (DerivedCategory.Q.obj K) i := by
      intro i
      let ei : X⟦i⟧ ≅ (DerivedCategory.Q.obj K)⟦i⟧ := (shiftFunctor (DerivedCategory (ModA A)) i).mapIso e
      constructor
      · intro h φ
        rw [← cancel_mono ei.inv, Limits.zero_comp]
        exact h (φ ≫ ei.inv)
      · intro h φ
        rw [← cancel_mono ei.hom, Limits.zero_comp]
        exact h (φ ≫ ei.hom)
    constructor
    · intro hall
      have h0 := (derivedHomShiftZero_iff_nullHomotopic (K := twoTermComplex σ) (L := K) 0).1
        ((hshiftIso 0).1 (hall 0 (by omega)))
      exact inRightHomOrth_of_iso eH.symm ((nullHomotopic_shift0_iff_inRightHomOrth σ p hσp hExp hEpip K).1 h0)
    · intro horth i hi
      rw [hshiftIso i, derivedHomShiftZero_iff_nullHomotopic]
      by_cases hi0 : i = 0
      · subst hi0
        exact (nullHomotopic_shift0_iff_inRightHomOrth σ p hσp hExp hEpip K).2 (inRightHomOrth_of_iso eH horth)
      · exact nullHomotopic_shift_lt0_of_isStrictlyGE σ K i (by omega)
  refine ⟨hpart1, fun M => ?_⟩
  have hH0 : (DerivedCategory.homologyFunctor (ModA A) 0).obj
      ((DerivedCategory.singleFunctor (ModA A) 0).obj M) ≅ M :=
    (DerivedCategory.homologyFunctorFactors (ModA A) 0).app ((CochainComplex.singleFunctor (ModA A) 0).obj M) ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M
  have h1 := hpart1 ((DerivedCategory.singleFunctor (ModA A) 0).obj M) inferInstance
  exact ⟨fun hM => h1.2 (inRightHomOrth_of_iso hH0.symm hM), fun h => inRightHomOrth_of_iso hH0 (h1.1 h)⟩

end Audit.A2919
