import Mathlib.Algebra.Group.Action.End
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Hom.Defs

set_option autoImplicit false

namespace Audit.A3356

open CategoryTheory CategoryTheory.Limits

universe v u w

def decidableCat (C : Type u) [Category.{v} C] [HasFiniteProducts C]
    [HasFiniteCoproducts C] : Prop :=
  ∀ X : C, ∃ (D : C) (j : D ⟶ X ⨯ X),
    IsIso (coprod.desc (prod.lift (𝟙 X) (𝟙 X)) j)

def distributes (C : Type u) [Category.{v} C] [HasFiniteProducts C]
    [HasFiniteCoproducts C] : Prop :=
  ∀ (X A B P : C) (i : A ⟶ P) (j : B ⟶ P), IsIso (coprod.desc i j) →
    IsIso (coprod.desc (prod.map (𝟙 X) i) (prod.map (𝟙 X) j))

def majority {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    (X : C) (m : X ⨯ (X ⨯ X) ⟶ X) : Prop :=
  ∀ (Z : C) (a b : Z ⟶ X),
    prod.lift a (prod.lift a b) ≫ m = a ∧
    prod.lift a (prod.lift b a) ≫ m = a ∧
    prod.lift b (prod.lift a a) ≫ m = a

def claim_1 : Prop := ∀ (C : Type u) [Category.{v} C] [HasFiniteProducts C]
    [HasFiniteCoproducts C], decidableCat C → distributes C →
    ∀ X : C, ∃ m : X ⨯ (X ⨯ X) ⟶ X, majority X m

theorem prove_claim_1 : claim_1 := by
  intro C _ _ _ dec dist X
  obtain ⟨D,j,h⟩ := dec X
  let δ := prod.lift (𝟙 X) (𝟙 X)
  let L := prod.map (𝟙 X) δ
  let R := prod.map (𝟙 X) j
  let e := coprod.desc L R
  have ie : IsIso e := dist X X D _ δ j h
  let m := inv e ≫ coprod.desc (prod.snd : X ⨯ X ⟶ X) (prod.fst : X ⨯ D ⟶ X)
  have em : e ≫ m = coprod.desc prod.snd prod.fst := by simp [m]
  have lm : L ≫ m = prod.snd := by
    simpa [e] using congrArg (fun f => coprod.inl ≫ f) em
  have rm : R ≫ m = prod.fst := by
    simpa [e] using congrArg (fun f => coprod.inr ≫ f) em
  have diag (Z : C) (a b : Z ⟶ X) : prod.lift b (prod.lift a a) ≫ m = a := by
    have w : prod.lift b a ≫ L = prod.lift b (prod.lift a a) := by
      rw [show L = prod.map (𝟙 X) δ from rfl, prod.lift_map]
      simp [δ,prod.comp_lift]
    rw [← w, Category.assoc, lm, prod.lift_snd]

  have side (a : D ⟶ X) : prod.lift a j ≫ m = a := by
    have w : prod.lift a (𝟙 D) ≫ R = prod.lift a j := by
      rw [show R = prod.map (𝟙 X) j from rfl, prod.lift_map]
      simp
    rw [← w, Category.assoc, rm, prod.lift_fst]
  have agree (p : X ⨯ X ⟶ X) (hp : δ ≫ p = 𝟙 X) :
      prod.lift p (𝟙 (X ⨯ X)) ≫ m = p := by
    have hd : IsIso (coprod.desc δ j) := h
    rw [← cancel_epi (coprod.desc δ j)]
    apply coprod.hom_ext
    · simp only [coprod.inl_desc_assoc, coprod.inl_desc, prod.comp_lift_assoc,
        Category.comp_id, hp]
      exact diag X (𝟙 X) (𝟙 X)
    · simp only [coprod.inr_desc_assoc, coprod.inr_desc, prod.comp_lift_assoc,
        Category.comp_id]
      exact side _
  refine ⟨m, ?_⟩
  intro Z a b
  refine ⟨?_, ?_, diag Z a b⟩
  · have t := agree prod.fst (prod.lift_fst _ _)
    simpa only [prod.comp_lift_assoc, Category.comp_id, prod.lift_fst] using
      congrArg (fun f => prod.lift a b ≫ f) t
  · have t := agree prod.snd (prod.lift_snd _ _)
    simpa only [prod.comp_lift_assoc, Category.comp_id, prod.lift_snd] using
      congrArg (fun f => prod.lift b a ≫ f) t

def claim_2 : Prop := ∀ (G : Type u) [Group G] (m : (G × G × G) →* G),
  (∀ a b : G, m (a,a,b) = a ∧ m (a,b,a) = a ∧ m (b,a,a) = a) → Subsingleton G

theorem prove_claim_2 : claim_2 := by
  intro G _ m h
  have allOne (a b c : G) : m (a,b,c) = 1 := by
    have e : (a,b,c) = (a,1,1) * (1,b,1) * (1,1,c) := by simp
    rw [e, map_mul, map_mul, (h 1 a).2.2, (h 1 b).2.1, (h 1 c).1, one_mul, one_mul]
  have one (a : G) : a = 1 := ((h a 1).1).symm.trans (allOne a a 1)
  exact ⟨fun a b => (one a).trans (one b).symm⟩

def finiteVote {X : Type u} [DecidableEq X] (a b c : X) := if b = c then c else a

def claim_3 : Prop := ∀ (X : Type u) [Finite X] [DecidableEq X] (a b : X),
  finiteVote a a b = a ∧ finiteVote a b a = a ∧ finiteVote b a a = a

theorem prove_claim_3 : claim_3 := by
  intro X _ _ a b
  by_cases h : a = b
  · subst b
    simp [finiteVote]
  · simp [finiteVote,h]


def offDiag (X : Type u) := {p : X × X // p.1 ≠ p.2}

def joinDiag {X : Type u} : X ⊕ offDiag X → X × X
  | .inl x => (x,x)
  | .inr p => p.val

theorem diagBij (X : Type u) : Function.Bijective (joinDiag (X := X)) := by
  constructor
  · intro a b h
    cases a with
    | inl x =>
      cases b with
      | inl y => exact congrArg Sum.inl (congrArg Prod.fst h)
      | inr q =>
        change (x,x) = q.val at h
        exact (q.property (by rw [← h])).elim
    | inr p =>
      cases b with
      | inl y =>
        change p.val = (y,y) at h
        exact (p.property (by rw [h])).elim
      | inr q => exact congrArg Sum.inr (Subtype.ext h)
  · rintro ⟨x,y⟩
    by_cases e : x = y
    · subst y
      exact ⟨.inl x,rfl⟩
    · exact ⟨.inr ⟨(x,y),e⟩,rfl⟩

def claim_4 : Prop := ∀ (G : Type u) [Groupoid.{v} G] (F : G ⥤ Type w),
  (∀ i, Finite (F.obj i)) →
  ∃ (D : G ⥤ Type w) (j : ∀ i, D.obj i → F.obj i × F.obj i),
    (∀ i, Finite (D.obj i)) ∧
    (∀ i, Function.Bijective (Sum.elim (fun x : F.obj i => (x,x)) (j i))) ∧
    (∀ i, Set.range (j i) = {p | p.1 ≠ p.2}) ∧
    ∀ (i k : G) (f : i ⟶ k) (p : D.obj i),
      j k (D.map f p) = Prod.map (F.map f) (F.map f) (j i p)

theorem prove_claim_4 : claim_4 := by
  intro G _ F fin
  have inj {i k : G} (f : i ⟶ k) : Function.Injective (F.map f) := by
    intro x y h
    have t := congrArg (fun z => F.map (inv f) z) h
    simpa using t
  let D : G ⥤ Type _ := {
    obj := fun i => offDiag (F.obj i)
    map := fun f => ↾fun p => ⟨(F.map f p.val.1,F.map f p.val.2),
      fun e => p.property (inj f e)⟩
    map_id := by
      intro i
      ext p; apply Subtype.ext; simp [offDiag]; rfl
    map_comp := by
      intro i k l f g
      ext p; apply Subtype.ext; simp [offDiag]; rfl }
  refine ⟨D,fun _ p => p.val,?_,?_,?_,?_⟩
  · intro i
    let _ := fin i
    change Finite {p : F.obj i × F.obj i // p.1 ≠ p.2}
    infer_instance
  · intro i
    have t : Sum.elim (fun x : F.obj i => (x,x)) (fun p : offDiag (F.obj i) => p.val) =
        joinDiag := by funext a; cases a <;> rfl
    rw [t]
    exact diagBij _
  · intro i
    ext p
    exact ⟨by rintro ⟨x,rfl⟩; exact x.property, fun h => ⟨⟨p,h⟩,rfl⟩⟩
  · intro i k f p
    rfl

def claim_5 : Prop := ∃ (M : Type) (_ : Monoid M) (X : Type) (_ : Finite X)
  (_ : MulAction M X) (m : M) (x y : X), x ≠ y ∧ m • x = m • y

theorem prove_claim_5 : claim_5 := by
  refine ⟨Function.End Bool,inferInstance,Bool,inferInstance,inferInstance,
    (fun _ => false),true,false,by decide,rfl⟩

def claim_6 : Prop := ∀ (R : Type u) [Ring R] (N : Type v) [AddCommGroup N] [Module R N],
  ∃ e : (N × N) →ₗ[R] (N × N), Function.Bijective e ∧ ∀ x : N, e (x,0) = (x,x)

theorem prove_claim_6 : claim_6 := by
  intro R _ N _ _
  let e : (N × N) →ₗ[R] (N × N) := {
    toFun := fun p => (p.1,p.1+p.2)
    map_add' := by intro p q; simp [add_add_add_comm]
    map_smul' := by intro r p; simp [smul_add] }
  refine ⟨e,⟨?_,?_⟩,fun x => by simp [e]⟩
  · rintro ⟨x,y⟩ ⟨z,w⟩ h
    change (x,x+y) = (z,z+w) at h
    obtain ⟨rfl,t⟩ := Prod.mk.inj h
    rw [add_left_cancel t]
  · rintro ⟨x,y⟩
    exact ⟨(x,y-x),by simp [e]⟩


def distributeMap {A B C : Type u} : (A × B) ⊕ (A × C) → A × (B ⊕ C)
  | .inl (a,b) => (a,.inl b)
  | .inr (a,c) => (a,.inr c)

def claim_7 : Prop := ∀ (G : Type u) [Groupoid.{v} G] (A B C : G ⥤ Type w),
  (∀ i, Finite (A.obj i)) → (∀ i, Finite (B.obj i)) → (∀ i, Finite (C.obj i)) →
  (∀ i, Function.Bijective (distributeMap (A := A.obj i) (B := B.obj i) (C := C.obj i))) ∧
  ∀ (i j : G) (f : i ⟶ j) (x : (A.obj i × B.obj i) ⊕ (A.obj i × C.obj i)),
    distributeMap (Sum.map (Prod.map (A.map f) (B.map f)) (Prod.map (A.map f) (C.map f)) x) =
      Prod.map (A.map f) (Sum.map (B.map f) (C.map f)) (distributeMap x)

theorem prove_claim_7 : claim_7 := by
  intro G _ A B C _ _ _
  constructor
  · intro i
    constructor
    · rintro (⟨a,b⟩|⟨a,c⟩) (⟨d,e⟩|⟨d,f⟩) <;> simp [distributeMap]
    · rintro ⟨a,b|c⟩
      · exact ⟨.inl (a,b),rfl⟩
      · exact ⟨.inr (a,c),rfl⟩
  · rintro i j f (⟨a,b⟩|⟨a,c⟩) <;> rfl

end Audit.A3356
