import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Audit.A3056

open scoped Classical

def IsReplete {A : Type} [Ring A] (C : Set (FGModuleCat.{0} A)) : Prop :=
  ∀ {X Y : FGModuleCat.{0} A}, Nonempty (X ≃ₗ[A] Y) → X ∈ C → Y ∈ C

def IsWide {A : Type} [Ring A] (W : Set (FGModuleCat.{0} A)) : Prop :=
  IsReplete W ∧
  (∀ {X : FGModuleCat.{0} A}, Subsingleton X → X ∈ W) ∧
  (∀ {X Y : FGModuleCat.{0} A} (f : X →ₗ[A] Y), X ∈ W → Y ∈ W →
    ∀ (K : FGModuleCat.{0} A), Nonempty (K ≃ₗ[A] LinearMap.ker f) → K ∈ W) ∧
  (∀ {X Y : FGModuleCat.{0} A} (f : X →ₗ[A] Y), X ∈ W → Y ∈ W →
    ∀ (Q : FGModuleCat.{0} A), Nonempty (Q ≃ₗ[A] (Y ⧸ LinearMap.range f)) → Q ∈ W) ∧
  (∀ {X Y Z : FGModuleCat.{0} A} (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z),
    Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
    X ∈ W → Z ∈ W → Y ∈ W)

def IsTorsionClass {A : Type} [Ring A] (T : Set (FGModuleCat.{0} A)) : Prop :=
  IsReplete T ∧
  (∀ {X : FGModuleCat.{0} A}, Subsingleton X → X ∈ T) ∧
  (∀ {X Y : FGModuleCat.{0} A} (p : X →ₗ[A] Y), Function.Surjective p → X ∈ T → Y ∈ T) ∧
  (∀ {X Y Z : FGModuleCat.{0} A} (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z),
    Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
    X ∈ T → Z ∈ T → Y ∈ T)

def genClass {A : Type} [Ring A] (C : Set (FGModuleCat.{0} A)) : Set (FGModuleCat.{0} A) :=
  { X | ∃ (k : ℕ) (M : Fin k → FGModuleCat.{0} A), (∀ i, M i ∈ C) ∧
    ∃ p : (∀ i, M i) →ₗ[A] X, Function.Surjective p }

def filtClass {A : Type} [Ring A] (C : Set (FGModuleCat.{0} A)) : Set (FGModuleCat.{0} A) :=
  { X | ∃ (n : ℕ) (F : Fin (n + 1) → Submodule A X),
    F 0 = ⊥ ∧ F (Fin.last n) = ⊤ ∧
    (∀ i : Fin n, F i.castSucc ≤ F i.succ) ∧
    (∀ i : Fin n, ∃ Q : FGModuleCat.{0} A, Q ∈ C ∧
      Nonempty (Q ≃ₗ[A] (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype))) }

def torsOfWide {A : Type} [Ring A] (W : Set (FGModuleCat.{0} A)) : Set (FGModuleCat.{0} A) :=
  filtClass (genClass W)

def alphaSubcat {A : Type} [Ring A] (T : Set (FGModuleCat.{0} A)) : Set (FGModuleCat.{0} A) :=
  { X | X ∈ T ∧ ∀ (Y : FGModuleCat.{0} A), Y ∈ T → ∀ (g : Y →ₗ[A] X),
    ∀ (K : FGModuleCat.{0} A), Nonempty (K ≃ₗ[A] LinearMap.ker g) → K ∈ T }

/-- Lemma 3.1: T_W = filt(gen(W)) is a torsion class in mod(A). -/
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K]
    (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
    (W : Set (FGModuleCat.{0} A)),
    IsWide W → IsTorsionClass (torsOfWide W)

/-- Lemma 3.2: W is closed for subobjects in T_W. -/
def claim_2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K]
    (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
    (W : Set (FGModuleCat.{0} A)),
    IsWide W →
    ∀ (M X : FGModuleCat.{0} A) (i : X →ₗ[A] M),
      Function.Injective i → M ∈ W → X ∈ torsOfWide W → X ∈ W

/-- Proposition 3.3: W = alpha(T_W), hence W |-> T_W is injective from wide(A) to tors(A). -/
def claim_3 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K]
    (A : Type) [Ring A] [Algebra K A] [Module.Finite K A],
    (∀ (W : Set (FGModuleCat.{0} A)), IsWide W →
      IsTorsionClass (torsOfWide W) ∧ W = alphaSubcat (torsOfWide W)) ∧
    (∀ (W₁ W₂ : Set (FGModuleCat.{0} A)), IsWide W₁ → IsWide W₂ →
      torsOfWide W₁ = torsOfWide W₂ → W₁ = W₂)

/-! Helper lemmas on Noetherian finite-dimensional algebras and filtrations -/

lemma isNoetherianRing_of_finite_algebra (K : Type) [Field K]
    (A : Type) [Ring A] [Algebra K A] [Module.Finite K A] :
    IsNoetherianRing A := by
  show IsNoetherian A A
  refine ⟨fun I => ?_⟩
  have hK : IsNoetherian K A := inferInstance
  have hfg : (I.restrictScalars K).FG := IsNoetherian.noetherian (I.restrictScalars K)
  obtain ⟨s, hs⟩ := hfg
  refine ⟨s, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    have : x ∈ I.restrictScalars K := by rw [← hs]; exact Submodule.subset_span hx
    exact this
  · intro x hx
    have hx' : x ∈ Submodule.span K (s : Set A) := by rw [hs]; exact hx
    exact Submodule.span_subset_span K A (s : Set A) hx'

lemma finite_submodule_of_noetherian {A : Type} [Ring A] [IsNoetherianRing A]
    (M : FGModuleCat.{0} A) (N : Submodule A M) : Module.Finite A N := by
  have : IsNoetherian A M := isNoetherian_of_isNoetherianRing_of_finite A M
  exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)

noncomputable abbrev fgSub {A : Type} [Ring A] [IsNoetherianRing A]
    (M : FGModuleCat.{0} A) (N : Submodule A M) : FGModuleCat.{0} A :=
  letI : Module.Finite A N := finite_submodule_of_noetherian M N
  FGModuleCat.of A N

noncomputable abbrev fgQuot {A : Type} [Ring A]
    (M : FGModuleCat.{0} A) (N : Submodule A M) : FGModuleCat.{0} A :=
  FGModuleCat.of A (M ⧸ N)

noncomputable abbrev fgProd {A : Type} [Ring A]
    (X Y : FGModuleCat.{0} A) : FGModuleCat.{0} A :=
  FGModuleCat.of A (X × Y)

lemma isWide_prod {A : Type} [Ring A] {W : Set (FGModuleCat.{0} A)} (hW : IsWide W)
    {X Y : FGModuleCat.{0} A} (hX : X ∈ W) (hY : Y ∈ W) : fgProd X Y ∈ W := by
  let inlM : X →ₗ[A] fgProd X Y := LinearMap.inl A X Y
  let sndM : fgProd X Y →ₗ[A] Y := LinearMap.snd A X Y
  refine hW.2.2.2.2 inlM sndM LinearMap.inl_injective LinearMap.snd_surjective ?_ hX hY
  ext ⟨x, y⟩
  change (∃ a : X, (a, (0 : Y)) = (x, y)) ↔ y = 0
  exact ⟨fun ⟨_, h⟩ => (congrArg Prod.snd h).symm, fun hy => ⟨x, Prod.ext rfl hy.symm⟩⟩

lemma isWide_pi {A : Type} [Ring A] {W : Set (FGModuleCat.{0} A)} (hW : IsWide W) :
    ∀ (k : ℕ) (M : Fin k → FGModuleCat.{0} A), (∀ i, M i ∈ W) →
      FGModuleCat.of A (∀ i, M i) ∈ W := by
  intro k
  induction k with
  | zero =>
    intro M _
    exact hW.2.1 (inferInstance : Subsingleton (FGModuleCat.of A (∀ i : Fin 0, M i)))
  | succ k ih =>
    intro M hM
    let tail : FGModuleCat.{0} A := FGModuleCat.of A (∀ i : Fin k, M i.succ)
    have htail : tail ∈ W := ih (fun i => M i.succ) (fun i => hM i.succ)
    have hprod : fgProd (M 0) tail ∈ W := isWide_prod hW (hM 0) htail
    let heq0 : (M 0 × (∀ i : Fin k, M i.succ)) ≃ₗ[A] (∀ i : Fin (k + 1), M i) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        map_add' := fun p q => by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [Fin.cons_zero]
          · intro j; simp [Fin.cons_succ]
        map_smul' := fun r p => by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [Fin.cons_zero]
          · intro j; simp [Fin.cons_succ]
        left_inv := fun ⟨a, b⟩ => by
          apply Prod.ext
          · simp [Fin.cons_zero]
          · ext j; simp [Fin.cons_succ]
        right_inv := fun f => by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [Fin.cons_zero]
          · intro j; simp [Fin.cons_succ] }
    exact hW.1 ⟨heq0⟩ hprod

lemma genClass_of_isWide {A : Type} [Ring A] {W : Set (FGModuleCat.{0} A)} (hW : IsWide W)
    {X : FGModuleCat.{0} A} :
    X ∈ genClass W ↔ ∃ M ∈ W, ∃ p : M →ₗ[A] X, Function.Surjective p := by
  constructor
  · rintro ⟨k, M, hM, p, hp⟩
    exact ⟨FGModuleCat.of A (∀ i, M i), isWide_pi hW k M hM, p, hp⟩
  · rintro ⟨M, hM, p, hp⟩
    refine ⟨1, fun _ => M, fun _ => hM, p.comp (LinearMap.proj (0 : Fin 1)), ?_⟩
    intro x
    obtain ⟨m, rfl⟩ := hp x
    exact ⟨fun _ => m, rfl⟩

lemma genClass_quot {A : Type} [Ring A] {C : Set (FGModuleCat.{0} A)}
    {X Y : FGModuleCat.{0} A} (p : X →ₗ[A] Y) (hp : Function.Surjective p)
    (hX : X ∈ genClass C) : Y ∈ genClass C := by
  obtain ⟨k, M, hM, q, hq⟩ := hX
  exact ⟨k, M, hM, p.comp q, hp.comp hq⟩

lemma genClass_replete {A : Type} [Ring A] {C : Set (FGModuleCat.{0} A)} :
    IsReplete (genClass C) := by
  intro X Y ⟨e⟩ hX
  exact genClass_quot e.toLinearMap e.surjective hX

lemma mem_genClass_of_mem {A : Type} [Ring A] {C : Set (FGModuleCat.{0} A)}
    {X : FGModuleCat.{0} A} (hX : X ∈ C) : X ∈ genClass C := by
  refine ⟨1, fun _ => X, fun _ => hX, LinearMap.proj (0 : Fin 1), ?_⟩
  intro x
  exact ⟨fun _ => x, rfl⟩

def hasFiltOfLen {A : Type} [Ring A] (C : Set (FGModuleCat.{0} A))
    (n : ℕ) (X : FGModuleCat.{0} A) : Prop :=
  ∃ F : Fin (n + 1) → Submodule A X,
    F 0 = ⊥ ∧ F (Fin.last n) = ⊤ ∧
    (∀ i : Fin n, F i.castSucc ≤ F i.succ) ∧
    (∀ i : Fin n, ∃ Q : FGModuleCat.{0} A, Q ∈ C ∧
      Nonempty (Q ≃ₗ[A] (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype)))

lemma mem_filtClass_iff {A : Type} [Ring A] (C : Set (FGModuleCat.{0} A))
    (X : FGModuleCat.{0} A) : X ∈ filtClass C ↔ ∃ n, hasFiltOfLen C n X := Iff.rfl

lemma hasFiltOfLen_zero {A : Type} [Ring A] {C : Set (FGModuleCat.{0} A)}
    {X : FGModuleCat.{0} A} (hsub : Subsingleton X) : hasFiltOfLen C 0 X := by
  refine ⟨fun _ => ⊥, rfl, ?_, fun i => i.elim0, fun i => i.elim0⟩
  ext x
  simp [Subsingleton.elim x 0]

lemma hasFiltOfLen_one {A : Type} [Ring A] {C : Set (FGModuleCat.{0} A)}
    {X : FGModuleCat.{0} A} (hX : X ∈ C) : hasFiltOfLen C 1 X := by
  refine ⟨fun i => if i = 0 then ⊥ else ⊤, rfl, by simp, ?_, ?_⟩
  · intro i; fin_cases i; simp
  · intro i
    fin_cases i
    refine ⟨X, hX, ⟨?_⟩⟩
    let e1 : X ≃ₗ[A] (⊤ : Submodule A X) := Submodule.topEquiv.symm
    let e2 : (⊤ : Submodule A X) ≃ₗ[A] ((⊤ : Submodule A X) ⧸ (⊥ : Submodule A X).comap (⊤ : Submodule A X).subtype) :=
      Submodule.quotEquivOfEqBot _ (by
        rw [eq_bot_iff]
        intro x hx
        simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot] at hx
        exact Subtype.ext hx) |>.symm
    exact e1.trans e2

lemma hasFiltOfLen_replete {A : Type} [Ring A] {C : Set (FGModuleCat.{0} A)}
    {n : ℕ} {X Y : FGModuleCat.{0} A} (e : X ≃ₗ[A] Y) (hX : hasFiltOfLen C n X) :
    hasFiltOfLen C n Y := by
  obtain ⟨F, h0, hlast, hmono, hQ⟩ := hX
  refine ⟨fun i => (F i).map e.toLinearMap, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [h0]; simp
  · dsimp only; rw [hlast, Submodule.map_top]; exact LinearMap.range_eq_top.mpr e.surjective
  · intro i; exact Submodule.map_mono (hmono i)
  · intro i
    obtain ⟨Q, hQC, ⟨eQ⟩⟩ := hQ i
    let eSub : F i.succ ≃ₗ[A] (F i.succ).map e.toLinearMap :=
      e.submoduleMap (F i.succ)
    have hmap : ((F i.castSucc).comap (F i.succ).subtype).map eSub.toLinearMap =
        ((F i.castSucc).map e.toLinearMap).comap ((F i.succ).map e.toLinearMap).subtype := by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, eSub]
      constructor
      · rintro ⟨⟨x, hx⟩, hx0, heq⟩
        have hy_eq : e x = y := congrArg Subtype.val heq
        exact ⟨x, hx0, hy_eq⟩
      · rintro ⟨x, hx0, hxy⟩
        have hx1 : x ∈ F i.succ := hmono i hx0
        exact ⟨⟨x, hx1⟩, hx0, Subtype.ext hxy⟩
    exact ⟨Q, hQC, ⟨eQ.trans (Submodule.Quotient.equiv _ _ eSub hmap)⟩⟩

lemma filtClass_replete {A : Type} [Ring A] {C : Set (FGModuleCat.{0} A)} :
    IsReplete (filtClass C) := by
  intro X Y ⟨e⟩ ⟨n, hX⟩
  exact ⟨n, hasFiltOfLen_replete e hX⟩

lemma hasFiltOfLen_ext {A : Type} [Ring A] {C : Set (FGModuleCat.{0} A)}
    {m k : ℕ} {X Y Z : FGModuleCat.{0} A} (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g)
    (hX : hasFiltOfLen C m X) (hZ : hasFiltOfLen C k Z) :
    hasFiltOfLen C (m + k) Y := by
  obtain ⟨FX, hX0, hXlast, hXmono, hXQ⟩ := hX
  obtain ⟨FZ, hZ0, hZlast, hZmono, hZQ⟩ := hZ
  let F : Fin (m + k + 1) → Submodule A Y := fun i =>
    if h : i.val ≤ m then (FX ⟨i.val, by omega⟩).map f
    else (FZ ⟨i.val - m, by omega⟩).comap g
  have hF_le : ∀ i : Fin (m + k + 1), (hi : i.val ≤ m) → F i = (FX ⟨i.val, by omega⟩).map f :=
    fun i hi => by simp [F, hi]
  have hF_ge : ∀ i : Fin (m + k + 1), (hi : m ≤ i.val) → F i = (FZ ⟨i.val - m, by omega⟩).comap g := by
    intro i hi
    by_cases hle : i.val ≤ m
    · have heq : i.val = m := le_antisymm hle hi
      rw [hF_le i hle]
      have h1 : (⟨i.val, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext heq
      have h2 : (⟨i.val - m, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp; omega)
      rw [h1, h2, hXlast, hZ0, Submodule.map_top, hex, Submodule.comap_bot]
    · simp [F, hle]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · rw [hF_le 0 (Nat.zero_le m)]
    change (FX 0).map f = ⊥
    rw [hX0]; simp
  · rw [hF_ge (Fin.last (m + k)) (by simp)]
    have hlast : (⟨(Fin.last (m + k)).val - m, by simp⟩ : Fin (k + 1)) = Fin.last k :=
      Fin.ext (by simp)
    rw [hlast, hZlast]; simp
  · intro i
    by_cases hi : i.val < m
    · rw [hF_le i.castSucc (by simp; omega), hF_le i.succ (by simp; omega)]
      exact Submodule.map_mono (hXmono ⟨i.val, hi⟩)
    · rw [hF_ge i.castSucc (by simp; omega), hF_ge i.succ (by simp; omega)]
      have hidx : (⟨(i.succ : Fin (m + k + 1)).val - m, by simp; omega⟩ : Fin (k + 1)) =
          (⟨i.val - m, by omega⟩ : Fin k).succ := Fin.ext (by simp; omega)
      have hidx0 : (⟨(i.castSucc : Fin (m + k + 1)).val - m, by simp; omega⟩ : Fin (k + 1)) =
          (⟨i.val - m, by omega⟩ : Fin k).castSucc := Fin.ext (by simp)
      rw [hidx, hidx0]
      exact Submodule.comap_mono (hZmono ⟨i.val - m, by omega⟩)
  · intro i
    by_cases hi : i.val < m
    · obtain ⟨Q, hQC, ⟨eQ⟩⟩ := hXQ ⟨i.val, hi⟩
      let i0 : Fin m := ⟨i.val, hi⟩
      have h0eq : F i.castSucc = (FX i0.castSucc).map f := hF_le i.castSucc (by simp; omega)
      have h1eq : F i.succ = (FX i0.succ).map f := hF_le i.succ (by simp; omega)
      let eSub : FX i0.succ ≃ₗ[A] F i.succ :=
        { toFun := fun x => ⟨f x.1, by rw [h1eq]; exact Submodule.mem_map_of_mem x.2⟩
          invFun := fun y =>
            have hy : y.1 ∈ (FX i0.succ).map f := by rw [← h1eq]; exact y.2
            ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
          map_add' := fun a b => Subtype.ext (map_add f a.1 b.1)
          map_smul' := fun r a => Subtype.ext (map_smul f r a.1)
          left_inv := fun a => Subtype.ext (hf (Classical.choose_spec
            (show f a.1 ∈ (FX i0.succ).map f from Submodule.mem_map_of_mem a.2)).2)
          right_inv := fun y =>
            Subtype.ext (Classical.choose_spec (show y.1 ∈ (FX i0.succ).map f by rw [← h1eq]; exact y.2)).2 }
      have hmap : ((FX i0.castSucc).comap (FX i0.succ).subtype).map eSub.toLinearMap =
          (F i.castSucc).comap (F i.succ).subtype := by
        ext ⟨y, hy⟩
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, h0eq,
          Submodule.mem_map, eSub]
        constructor
        · rintro ⟨⟨x, hx⟩, hx0, heq⟩
          have hy_eq : f x = y := congrArg Subtype.val heq
          exact ⟨x, hx0, hy_eq⟩
        · rintro ⟨x, hx0, hxy⟩
          have hx1 : x ∈ FX i0.succ := hXmono i0 hx0
          exact ⟨⟨x, hx1⟩, hx0, Subtype.ext hxy⟩
      exact ⟨Q, hQC, ⟨eQ.trans (Submodule.Quotient.equiv _ _ eSub hmap)⟩⟩
    · let j0 : Fin k := ⟨i.val - m, by omega⟩
      obtain ⟨Q, hQC, ⟨eQ⟩⟩ := hZQ j0
      have h0eq : F i.castSucc = (FZ j0.castSucc).comap g :=
        (hF_ge i.castSucc (by simp; omega)).trans
          (congrArg (fun a => (FZ a).comap g) (Fin.ext (by simp [j0])))
      have h1eq : F i.succ = (FZ j0.succ).comap g :=
        (hF_ge i.succ (by simp; omega)).trans
          (congrArg (fun a => (FZ a).comap g) (Fin.ext (by simp [j0]; omega)))
      let gRes : F i.succ →ₗ[A] FZ j0.succ :=
        { toFun := fun y => ⟨g y.1, (SetLike.ext_iff.mp h1eq y.1).mp y.2⟩
          map_add' := fun a b => Subtype.ext (map_add g a.1 b.1)
          map_smul' := fun r a => Subtype.ext (map_smul g r a.1) }
      have hgRes_surj : Function.Surjective gRes := by
        intro ⟨z, hz⟩
        obtain ⟨y, hy⟩ := hg z
        have hy1 : y ∈ F i.succ := by rw [h1eq, Submodule.mem_comap, hy]; exact hz
        exact ⟨⟨y, hy1⟩, Subtype.ext hy⟩
      let qMap : F i.succ →ₗ[A] (FZ j0.succ ⧸ (FZ j0.castSucc).comap (FZ j0.succ).subtype) :=
        ((FZ j0.castSucc).comap (FZ j0.succ).subtype).mkQ.comp gRes
      have hqSurj : Function.Surjective qMap :=
        (Submodule.mkQ_surjective _).comp hgRes_surj
      have hqKer : LinearMap.ker qMap = (F i.castSucc).comap (F i.succ).subtype := by
        ext ⟨y, hy⟩
        have h1 : ⟨y, hy⟩ ∈ LinearMap.ker qMap ↔ g y ∈ FZ j0.castSucc := by
          change ((FZ j0.castSucc).comap (FZ j0.succ).subtype).mkQ (gRes ⟨y, hy⟩) = 0 ↔ _
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
            Submodule.coe_subtype]
          rfl
        rw [h1, Submodule.mem_comap, Submodule.coe_subtype, h0eq]
        rfl
      exact ⟨Q, hQC, ⟨eQ.trans (((Submodule.quotEquivOfEq _ _ hqKer).symm.trans
        (LinearMap.quotKerEquivOfSurjective qMap hqSurj)).symm)⟩⟩

lemma filtClass_ext {A : Type} [Ring A] {C : Set (FGModuleCat.{0} A)}
    {X Y Z : FGModuleCat.{0} A} (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g)
    (hX : X ∈ filtClass C) (hZ : Z ∈ filtClass C) : Y ∈ filtClass C := by
  obtain ⟨m, hXm⟩ := hX
  obtain ⟨k, hZk⟩ := hZ
  exact ⟨m + k, hasFiltOfLen_ext f g hf hg hex hXm hZk⟩

lemma hasFiltOfLen_succ_split {A : Type} [Ring A] [IsNoetherianRing A]
    {C : Set (FGModuleCat.{0} A)} (hCrep : IsReplete C)
    {n : ℕ} {X : FGModuleCat.{0} A} (hX : hasFiltOfLen C (n + 1) X) :
    ∃ (N : Submodule A X), fgSub X N ∈ C ∧ hasFiltOfLen C n (fgQuot X N) := by
  obtain ⟨F, h0, hlast, hmono, hQ⟩ := hX
  let N : Submodule A X := F 1
  refine ⟨N, ?_, ?_⟩
  · obtain ⟨Q, hQC, ⟨eQ⟩⟩ := hQ 0
    have h0eq : (F (0 : Fin (n + 1)).castSucc).comap (F (0 : Fin (n + 1)).succ).subtype = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      simp only [Fin.castSucc_zero, h0, Submodule.mem_comap, Submodule.coe_subtype,
        Submodule.mem_bot] at hx
      exact Subtype.ext hx
    have h1eq : F (0 : Fin (n + 1)).succ = N := rfl
    let e1 : (F (0 : Fin (n + 1)).succ ⧸ (F (0 : Fin (n + 1)).castSucc).comap (F (0 : Fin (n + 1)).succ).subtype) ≃ₗ[A] fgSub X N :=
      (Submodule.quotEquivOfEqBot _ h0eq).trans (LinearEquiv.ofEq _ _ h1eq)
    exact hCrep ⟨eQ.trans e1⟩ hQC
  · refine ⟨fun i => (F i.succ).map N.mkQ, ?_, ?_, ?_, ?_⟩
    · change (F 1).map N.mkQ = ⊥
      rw [eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero N).mpr hx
    · dsimp only
      have hlast' : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext (by simp)
      rw [hlast', hlast, Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective N)]
    · intro i; exact Submodule.map_mono (hmono i.succ)
    · intro i
      obtain ⟨Q, hQC, ⟨eQ⟩⟩ := hQ i.succ
      have hN_le : N ≤ F i.succ.castSucc := by
        have h1 : ∀ k : ℕ, (hk : k ≤ n + 1) → 1 ≤ k → F 1 ≤ F ⟨k, by omega⟩ := by
          intro k
          induction k with
          | zero => intro _ h1; omega
          | succ k ih =>
            intro hk h1
            by_cases hk0 : k = 0
            · subst hk0; exact le_refl _
            · exact le_trans (ih (by omega) (by omega)) (hmono ⟨k, by omega⟩)
        exact h1 i.succ.castSucc.val (by omega) (by simp)
      let p : F i.succ.succ →ₗ[A] (F i.succ.succ).map N.mkQ :=
        { toFun := fun x => ⟨N.mkQ x.1, Submodule.mem_map_of_mem x.2⟩
          map_add' := fun a b => Subtype.ext (map_add N.mkQ a.1 b.1)
          map_smul' := fun r a => Subtype.ext (map_smul N.mkQ r a.1) }
      have hp_surj : Function.Surjective p := by
        rintro ⟨y, hy⟩
        rw [Submodule.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨⟨x, hx⟩, rfl⟩
      let qMap : F i.succ.succ →ₗ[A]
          ((F i.succ.succ).map N.mkQ ⧸
            ((F i.succ.castSucc).map N.mkQ).comap ((F i.succ.succ).map N.mkQ).subtype) :=
        (((F i.succ.castSucc).map N.mkQ).comap ((F i.succ.succ).map N.mkQ).subtype).mkQ.comp p
      have hqSurj : Function.Surjective qMap := (Submodule.mkQ_surjective _).comp hp_surj
      have hqKer : LinearMap.ker qMap = (F i.succ.castSucc).comap (F i.succ.succ).subtype := by
        ext ⟨x, hx⟩
        have hmem_iff : ⟨x, hx⟩ ∈ LinearMap.ker qMap ↔
            N.mkQ x ∈ (F i.succ.castSucc).map N.mkQ := by
          change (((F i.succ.castSucc).map N.mkQ).comap ((F i.succ.succ).map N.mkQ).subtype).mkQ
            ⟨N.mkQ x, Submodule.mem_map_of_mem hx⟩ = 0 ↔ _
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
            Submodule.coe_subtype]
        rw [hmem_iff, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
        constructor
        · rintro ⟨y, hy, hxy⟩
          have hdiff : x - y ∈ N := by
            rw [← Submodule.Quotient.eq]
            exact hxy.symm
          have hdiff' : x - y ∈ F i.succ.castSucc := hN_le hdiff
          have : x = (x - y) + y := by abel
          change x ∈ F i.succ.castSucc
          rw [this]
          exact Submodule.add_mem _ hdiff' hy
        · intro hx0
          exact ⟨x, hx0, rfl⟩
      exact ⟨Q, hQC, ⟨eQ.trans ((Submodule.quotEquivOfEq _ _ hqKer).symm.trans
        (LinearMap.quotKerEquivOfSurjective qMap hqSurj))⟩⟩

/-! Proof of claim_1 (Lemma 3.1: T_W is a torsion class) -/

lemma torsOfWide_quot {A : Type} [Ring A] [IsNoetherianRing A]
    {W : Set (FGModuleCat.{0} A)} :
    ∀ n : ℕ, ∀ {X Y : FGModuleCat.{0} A} (p : X →ₗ[A] Y), Function.Surjective p →
      hasFiltOfLen (genClass W) n X → Y ∈ torsOfWide W := by
  intro n
  induction n with
  | zero =>
    intro X Y p hp hX
    obtain ⟨F, h0, hlast, _, _⟩ := hX
    have hbot : (⊥ : Submodule A X) = ⊤ := h0.symm.trans hlast
    have hsubX : Subsingleton X := by
      refine ⟨fun a b => ?_⟩
      have ha : a ∈ (⊥ : Submodule A X) := by rw [hbot]; trivial
      have hb : b ∈ (⊥ : Submodule A X) := by rw [hbot]; trivial
      rw [Submodule.mem_bot] at ha hb
      rw [ha, hb]
    have hsubY : Subsingleton Y := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨x, rfl⟩ := hp a
      obtain ⟨y, rfl⟩ := hp b
      rw [Subsingleton.elim x y]
    exact ⟨0, hasFiltOfLen_zero hsubY⟩
  | succ n ih =>
    intro X Y p hp hX
    obtain ⟨N, hN, hQ⟩ := hasFiltOfLen_succ_split genClass_replete hX
    let f : fgSub X N →ₗ[A] Y := p.comp N.subtype
    let imF : FGModuleCat.{0} A := fgSub Y (LinearMap.range f)
    have himF_mem : imF ∈ genClass W := by
      refine genClass_quot f.rangeRestrict (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩) hN
    let cokF : FGModuleCat.{0} A := fgQuot Y (LinearMap.range f)
    let g : fgQuot X N →ₗ[A] cokF :=
      Submodule.liftQ N ((LinearMap.range f).mkQ.comp p) (by
        intro x hx
        exact (Submodule.Quotient.mk_eq_zero (LinearMap.range f)).mpr ⟨⟨x, hx⟩, rfl⟩)
    have hg_surj : Function.Surjective g := by
      intro q
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨x, rfl⟩ := hp y
      exact ⟨N.mkQ x, rfl⟩
    have hcokF_mem : cokF ∈ torsOfWide W := ih g hg_surj hQ
    let subF : imF →ₗ[A] Y := (LinearMap.range f).subtype
    let qF : Y →ₗ[A] cokF := (LinearMap.range f).mkQ
    exact filtClass_ext subF qF
      (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)
      (by
        change LinearMap.range (LinearMap.range f).subtype = LinearMap.ker (LinearMap.range f).mkQ
        rw [Submodule.range_subtype, Submodule.ker_mkQ])
      ⟨1, hasFiltOfLen_one himF_mem⟩ hcokF_mem

theorem prove_claim_1 : claim_1 := by
  intro K _ _ A _ _ _ W hW
  have : IsNoetherianRing A := isNoetherianRing_of_finite_algebra K A
  refine ⟨filtClass_replete, fun hsub => ⟨0, hasFiltOfLen_zero hsub⟩, ?_, ?_⟩
  · intro X Y p hp ⟨n, hXn⟩
    exact torsOfWide_quot n p hp hXn
  · intro X Y Z f g hf hg hex hX hZ
    exact filtClass_ext f g hf hg hex hX hZ

/-! Proof of claim_2 (Lemma 3.2: W is closed for subobjects in T_W) -/

lemma wide_subobject_of_gen {A : Type} [Ring A] [IsNoetherianRing A]
    {W : Set (FGModuleCat.{0} A)} (hW : IsWide W)
    {M X : FGModuleCat.{0} A} (i : X →ₗ[A] M) (hi : Function.Injective i)
    (hM : M ∈ W) (hX : X ∈ genClass W) : X ∈ W := by
  obtain ⟨W', hW', q, hq⟩ := (genClass_of_isWide hW).mp hX
  let f : W' →ₗ[A] M := i.comp q
  let K : FGModuleCat.{0} A := fgSub W' (LinearMap.ker f)
  have hK : K ∈ W := hW.2.2.1 f hW' hM K ⟨LinearEquiv.refl A _⟩
  have hker_eq : LinearMap.ker f = LinearMap.ker q := by
    ext x
    change i (q x) = 0 ↔ q x = 0
    exact ⟨fun h => hi (h.trans (map_zero i).symm), fun h => by rw [h, map_zero]⟩
  let incK : K →ₗ[A] W' := (LinearMap.ker f).subtype
  have hrange : LinearMap.range incK = LinearMap.ker q := by
    change LinearMap.range (LinearMap.ker f).subtype = LinearMap.ker q
    rw [Submodule.range_subtype, hker_eq]
  have hX_iso : (W' ⧸ LinearMap.range incK) ≃ₗ[A] X :=
    (Submodule.quotEquivOfEq _ _ hrange).trans (LinearMap.quotKerEquivOfSurjective q hq)
  exact hW.2.2.2.1 incK hK hW' X ⟨hX_iso.symm⟩

lemma wide_subobject_aux {A : Type} [Ring A] [IsNoetherianRing A]
    {W : Set (FGModuleCat.{0} A)} (hW : IsWide W) :
    ∀ n : ℕ, ∀ {M X : FGModuleCat.{0} A} (i : X →ₗ[A] M), Function.Injective i →
      M ∈ W → hasFiltOfLen (genClass W) n X → X ∈ W := by
  intro n
  induction n with
  | zero =>
    intro M X i _ _ hX
    obtain ⟨F, h0, hlast, _, _⟩ := hX
    have hbot : (⊥ : Submodule A X) = ⊤ := h0.symm.trans hlast
    have hsubX : Subsingleton X := by
      refine ⟨fun a b => ?_⟩
      have ha : a ∈ (⊥ : Submodule A X) := by rw [hbot]; trivial
      have hb : b ∈ (⊥ : Submodule A X) := by rw [hbot]; trivial
      rw [Submodule.mem_bot] at ha hb
      rw [ha, hb]
    exact hW.2.1 hsubX
  | succ n ih =>
    intro M X i hi hM hX
    obtain ⟨N, hN, hQ⟩ := hasFiltOfLen_succ_split genClass_replete hX
    let i1 : fgSub X N →ₗ[A] M := i.comp N.subtype
    have hi1 : Function.Injective i1 := hi.comp (Submodule.injective_subtype N)
    have hN_W : fgSub X N ∈ W := wide_subobject_of_gen hW i1 hi1 hM hN
    let cok1 : FGModuleCat.{0} A := fgQuot M (LinearMap.range i1)
    have hcok1_W : cok1 ∈ W := hW.2.2.2.1 i1 hN_W hM cok1 ⟨LinearEquiv.refl A _⟩
    let j : fgQuot X N →ₗ[A] cok1 :=
      Submodule.liftQ N ((LinearMap.range i1).mkQ.comp i) (by
        intro x hx
        exact (Submodule.Quotient.mk_eq_zero (LinearMap.range i1)).mpr ⟨⟨x, hx⟩, rfl⟩)
    have hj_inj : Function.Injective j := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N q
      change (LinearMap.range i1).mkQ (i x) = 0 at hq
      have hq' : i x ∈ LinearMap.range i1 := (Submodule.Quotient.mk_eq_zero _).mp hq
      obtain ⟨⟨y, hy⟩, hiy⟩ := hq'
      have hxy : y = x := hi hiy
      exact (Submodule.Quotient.mk_eq_zero N).mpr (hxy ▸ hy)
    have hQ_W : fgQuot X N ∈ W := ih j hj_inj hcok1_W hQ
    let incN : fgSub X N →ₗ[A] X := N.subtype
    let qN : X →ₗ[A] fgQuot X N := N.mkQ
    exact hW.2.2.2.2 incN qN (Submodule.injective_subtype N) (Submodule.mkQ_surjective N)
      (by
        change LinearMap.range N.subtype = LinearMap.ker N.mkQ
        rw [Submodule.range_subtype, Submodule.ker_mkQ])
      hN_W hQ_W

theorem prove_claim_2 : claim_2 := by
  intro K _ _ A _ _ _ W hW M X i hi hM ⟨n, hXn⟩
  have : IsNoetherianRing A := isNoetherianRing_of_finite_algebra K A
  exact wide_subobject_aux hW n i hi hM hXn

/-! Proof of claim_3 (Proposition 3.3: W = alpha(T_W) and injectivity) -/

lemma wide_subset_alpha_aux {A : Type} [Ring A] [IsNoetherianRing A]
    {W : Set (FGModuleCat.{0} A)} (hW : IsWide W) :
    ∀ n : ℕ, ∀ {M Y : FGModuleCat.{0} A} (g : Y →ₗ[A] M),
      M ∈ W → hasFiltOfLen (genClass W) n Y → fgSub Y (LinearMap.ker g) ∈ torsOfWide W := by
  intro n
  induction n with
  | zero =>
    intro M Y g _ hY
    obtain ⟨F, h0, hlast, _, _⟩ := hY
    have hbot : (⊥ : Submodule A Y) = ⊤ := h0.symm.trans hlast
    have hsubY : Subsingleton Y := by
      refine ⟨fun a b => ?_⟩
      have ha : a ∈ (⊥ : Submodule A Y) := by rw [hbot]; trivial
      have hb : b ∈ (⊥ : Submodule A Y) := by rw [hbot]; trivial
      rw [Submodule.mem_bot] at ha hb
      rw [ha, hb]
    have hsubK : Subsingleton (fgSub Y (LinearMap.ker g)) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    exact ⟨0, hasFiltOfLen_zero hsubK⟩
  | succ n ih =>
    intro M Y g hM hY
    obtain ⟨N, hN, hQ⟩ := hasFiltOfLen_succ_split genClass_replete hY
    let g1 : fgSub Y N →ₗ[A] M := g.comp N.subtype
    have hker1 : fgSub (fgSub Y N) (LinearMap.ker g1) ∈ torsOfWide W := by
      obtain ⟨W', hW', π, hπ⟩ := (genClass_of_isWide hW).mp hN
      let g' : W' →ₗ[A] M := g1.comp π
      let K' : FGModuleCat.{0} A := fgSub W' (LinearMap.ker g')
      have hK' : K' ∈ W := hW.2.2.1 g' hW' hM K' ⟨LinearEquiv.refl A _⟩
      let π' : K' →ₗ[A] fgSub (fgSub Y N) (LinearMap.ker g1) :=
        { toFun := fun w => ⟨π w.1, w.2⟩
          map_add' := fun a b => Subtype.ext (map_add π a.1 b.1)
          map_smul' := fun r a => Subtype.ext (map_smul π r a.1) }
      have hπ'_surj : Function.Surjective π' := by
        rintro ⟨y, hy⟩
        obtain ⟨w, hw⟩ := hπ y
        have hwker : w ∈ LinearMap.ker g' := by
          simp only [LinearMap.mem_ker, g', LinearMap.comp_apply, hw]
          exact hy
        exact ⟨⟨w, hwker⟩, Subtype.ext hw⟩
      have hmem_gen : fgSub (fgSub Y N) (LinearMap.ker g1) ∈ genClass W :=
        (genClass_of_isWide hW).mpr ⟨K', hK', π', hπ'_surj⟩
      exact ⟨1, hasFiltOfLen_one hmem_gen⟩
    let im1 : FGModuleCat.{0} A := fgSub M (LinearMap.range g1)
    have him1_gen : im1 ∈ genClass W :=
      genClass_quot g1.rangeRestrict (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩) hN
    let incIm : im1 →ₗ[A] M := (LinearMap.range g1).subtype
    have him1_W : im1 ∈ W :=
      wide_subobject_of_gen hW incIm (Submodule.injective_subtype _) hM him1_gen
    let cok1 : FGModuleCat.{0} A := fgQuot M (LinearMap.range g1)
    have hcok1_W : cok1 ∈ W :=
      hW.2.2.2.1 incIm him1_W hM cok1 ⟨Submodule.quotEquivOfEq _ _ (Submodule.range_subtype _).symm⟩
    let gbar : fgQuot Y N →ₗ[A] cok1 :=
      Submodule.liftQ N ((LinearMap.range g1).mkQ.comp g) (by
        intro x hx
        exact (Submodule.Quotient.mk_eq_zero (LinearMap.range g1)).mpr ⟨⟨x, hx⟩, rfl⟩)
    have hker_bar : fgSub (fgQuot Y N) (LinearMap.ker gbar) ∈ torsOfWide W :=
      ih gbar hcok1_W hQ
    let inc : fgSub (fgSub Y N) (LinearMap.ker g1) →ₗ[A] fgSub Y (LinearMap.ker g) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinc_inj : Function.Injective inc := by
      intro a b hab
      have h1 : a.1.1 = b.1.1 := congrArg (fun x : fgSub Y (LinearMap.ker g) => x.1) hab
      exact Subtype.ext (Subtype.ext h1)
    let proj : fgSub Y (LinearMap.ker g) →ₗ[A] fgSub (fgQuot Y N) (LinearMap.ker gbar) :=
      { toFun := fun x => ⟨N.mkQ x.1, by
          change (LinearMap.range g1).mkQ (g x.1) = 0
          rw [x.2, map_zero]⟩
        map_add' := fun a b => Subtype.ext (map_add N.mkQ a.1 b.1)
        map_smul' := fun r a => Subtype.ext (map_smul N.mkQ r a.1) }
    have hproj_surj : Function.Surjective proj := by
      rintro ⟨q, hq⟩
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective N q
      change (LinearMap.range g1).mkQ (g y) = 0 at hq
      have hq' : g y ∈ LinearMap.range g1 := (Submodule.Quotient.mk_eq_zero _).mp hq
      obtain ⟨⟨n0, hn0⟩, hgn0⟩ := hq'
      have hker_diff : y - n0 ∈ LinearMap.ker g := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact hgn0.symm
      refine ⟨⟨y - n0, hker_diff⟩, Subtype.ext ?_⟩
      change N.mkQ (y - n0) = N.mkQ y
      have hn0_zero : N.mkQ n0 = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hn0
      rw [map_sub, hn0_zero, sub_zero]
    have hexact : LinearMap.range inc = LinearMap.ker proj := by
      ext ⟨y, hy⟩
      simp only [LinearMap.mem_range, LinearMap.mem_ker, inc, proj]
      constructor
      · rintro ⟨⟨⟨x, hxN⟩, hxg⟩, hxy⟩
        have hx_eq : x = y := congrArg Subtype.val hxy
        subst hx_eq
        exact Subtype.ext ((Submodule.Quotient.mk_eq_zero N).mpr hxN)
      · intro hq0
        have hyN : y ∈ N := (Submodule.Quotient.mk_eq_zero N).mp (congrArg Subtype.val hq0)
        exact ⟨⟨⟨y, hyN⟩, hy⟩, rfl⟩
    exact filtClass_ext inc proj hinc_inj hproj_surj hexact hker1 hker_bar

lemma alpha_subset_wide_aux {A : Type} [Ring A] [IsNoetherianRing A]
    {W : Set (FGModuleCat.{0} A)} (hW : IsWide W) :
    ∀ n : ℕ, ∀ {X : FGModuleCat.{0} A},
      X ∈ alphaSubcat (torsOfWide W) → hasFiltOfLen (genClass W) n X → X ∈ W := by
  intro n
  induction n with
  | zero =>
    intro X _ hX
    obtain ⟨F, h0, hlast, _, _⟩ := hX
    have hbot : (⊥ : Submodule A X) = ⊤ := h0.symm.trans hlast
    have hsubX : Subsingleton X := by
      refine ⟨fun a b => ?_⟩
      have ha : a ∈ (⊥ : Submodule A X) := by rw [hbot]; trivial
      have hb : b ∈ (⊥ : Submodule A X) := by rw [hbot]; trivial
      rw [Submodule.mem_bot] at ha hb
      rw [ha, hb]
    exact hW.2.1 hsubX
  | succ n ih =>
    intro X hXα hX
    obtain ⟨N, hN_gen, hQ_filt⟩ := hasFiltOfLen_succ_split genClass_replete hX
    have hN_alpha : fgSub X N ∈ alphaSubcat (torsOfWide W) := by
      refine ⟨⟨1, hasFiltOfLen_one hN_gen⟩, fun Y hY g K ⟨eK⟩ => ?_⟩
      let subN : fgSub X N →ₗ[A] X := N.subtype
      have hker_eq : LinearMap.ker (subN.comp g) = LinearMap.ker g := by
        ext y
        change (g y).1 = 0 ↔ g y = 0
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      exact hXα.2 Y hY (subN.comp g) K ⟨eK.trans (LinearEquiv.ofEq _ _ hker_eq.symm)⟩
    have hN_W : fgSub X N ∈ W := by
      obtain ⟨W', hW', π, hπ⟩ := (genClass_of_isWide hW).mp hN_gen
      have hW'_T : W' ∈ torsOfWide W := ⟨1, hasFiltOfLen_one (mem_genClass_of_mem hW')⟩
      let K : FGModuleCat.{0} A := fgSub W' (LinearMap.ker π)
      have hK_T : K ∈ torsOfWide W := hN_alpha.2 W' hW'_T π K ⟨LinearEquiv.refl A _⟩
      obtain ⟨m, hm⟩ := hK_T
      let incK : K →ₗ[A] W' := (LinearMap.ker π).subtype
      have hK_W : K ∈ W :=
        wide_subobject_aux hW m incK (Submodule.injective_subtype _) hW' hm
      have hrange : LinearMap.range incK = LinearMap.ker π := Submodule.range_subtype _
      have hN_iso : (W' ⧸ LinearMap.range incK) ≃ₗ[A] fgSub X N :=
        (Submodule.quotEquivOfEq _ _ hrange).trans (LinearMap.quotKerEquivOfSurjective π hπ)
      exact hW.2.2.2.1 incK hK_W hW' (fgSub X N) ⟨hN_iso.symm⟩
    have hQ_alpha : fgQuot X N ∈ alphaSubcat (torsOfWide W) := by
      refine ⟨⟨n, hQ_filt⟩, fun Y hY g K ⟨eK⟩ => ?_⟩
      let qN : X →ₗ[A] fgQuot X N := N.mkQ
      let fstXY : fgProd X Y →ₗ[A] X := LinearMap.fst A X Y
      let sndXY : fgProd X Y →ₗ[A] Y := LinearMap.snd A X Y
      let pbSub : Submodule A (fgProd X Y) :=
        LinearMap.ker (qN.comp fstXY - g.comp sndXY)
      let P : FGModuleCat.{0} A := fgSub (fgProd X Y) pbSub
      let incN : fgSub X N →ₗ[A] P :=
        { toFun := fun x => ⟨(x.1, 0), by
            change N.mkQ x.1 - g 0 = 0
            rw [map_zero, sub_zero]
            exact (Submodule.Quotient.mk_eq_zero N).mpr x.2⟩
          map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero 0).symm)
          map_smul' := fun r _ => Subtype.ext (Prod.ext rfl (smul_zero r).symm) }
      let prY : P →ₗ[A] Y := sndXY.comp pbSub.subtype
      have hincN_inj : Function.Injective incN := by
        intro a b hab
        exact Subtype.ext (congrArg (fun p : P => p.1.1) hab)
      have hprY_surj : Function.Surjective prY := by
        intro y
        obtain ⟨x, hx⟩ := Submodule.mkQ_surjective N (g y)
        refine ⟨⟨(x, y), ?_⟩, rfl⟩
        change N.mkQ x - g y = 0
        rw [hx, sub_self]
      have hpb_exact : LinearMap.range incN = LinearMap.ker prY := by
        ext ⟨⟨x, y⟩, hxy⟩
        change (∃ a : fgSub X N, incN a = ⟨(x, y), hxy⟩) ↔ y = 0
        constructor
        · rintro ⟨⟨x0, _⟩, h⟩
          exact (congrArg (fun p : P => p.1.2) h).symm
        · intro hy0
          subst hy0
          have hxN : x ∈ N := by
            change N.mkQ x - g 0 = 0 at hxy
            rw [map_zero, sub_zero] at hxy
            exact (Submodule.Quotient.mk_eq_zero N).mp hxy
          exact ⟨⟨x, hxN⟩, rfl⟩
      have hP_T : P ∈ torsOfWide W :=
        filtClass_ext incN prY hincN_inj hprY_surj hpb_exact ⟨1, hasFiltOfLen_one hN_gen⟩ hY
      let prX : P →ₗ[A] X := fstXY.comp pbSub.subtype
      let eKer : LinearMap.ker g ≃ₗ[A] LinearMap.ker prX :=
        { toFun := fun y => ⟨⟨(0, y.1), by
            change N.mkQ 0 - g y.1 = 0
            rw [map_zero, y.2, sub_self]⟩, rfl⟩
          invFun := fun p => ⟨p.1.1.2, by
            have hp0 : p.1.1.1 = 0 := p.2
            have hp_mem : N.mkQ p.1.1.1 - g p.1.1.2 = 0 := p.1.2
            rw [hp0, map_zero, zero_sub, neg_eq_zero] at hp_mem
            exact hp_mem⟩
          map_add' := fun _ _ => Subtype.ext (Subtype.ext (Prod.ext (add_zero 0).symm rfl))
          map_smul' := fun r _ => Subtype.ext (Subtype.ext (Prod.ext (smul_zero r).symm rfl))
          left_inv := fun _ => rfl
          right_inv := fun p => by
            apply Subtype.ext
            apply Subtype.ext
            apply Prod.ext
            · exact p.2.symm
            · rfl }
      exact hXα.2 P hP_T prX K ⟨eK.trans eKer⟩
    have hQ_W : fgQuot X N ∈ W := ih hQ_alpha hQ_filt
    let subN : fgSub X N →ₗ[A] X := N.subtype
    let quotN : X →ₗ[A] fgQuot X N := N.mkQ
    exact hW.2.2.2.2 subN quotN (Submodule.injective_subtype N) (Submodule.mkQ_surjective N)
      (by
        change LinearMap.range N.subtype = LinearMap.ker N.mkQ
        rw [Submodule.range_subtype, Submodule.ker_mkQ])
      hN_W hQ_W

theorem prove_claim_3 : claim_3 := by
  intro K _ _ A _ _ _
  have : IsNoetherianRing A := isNoetherianRing_of_finite_algebra K A
  have hmain : ∀ (W : Set (FGModuleCat.{0} A)), IsWide W → W = alphaSubcat (torsOfWide W) := by
    intro W hW
    ext X
    constructor
    · intro hXW
      refine ⟨⟨1, hasFiltOfLen_one (mem_genClass_of_mem hXW)⟩, fun Y ⟨n, hYn⟩ g K ⟨eK⟩ => ?_⟩
      have hkerT : fgSub Y (LinearMap.ker g) ∈ torsOfWide W :=
        wide_subset_alpha_aux hW n g hXW hYn
      exact filtClass_replete ⟨eK.symm⟩ hkerT
    · intro hXα
      obtain ⟨n, hXn⟩ := hXα.1
      exact alpha_subset_wide_aux hW n hXα hXn
  refine ⟨fun W hW => ⟨prove_claim_1 K A W hW, hmain W hW⟩, fun W₁ W₂ hW₁ hW₂ heq => ?_⟩
  rw [hmain W₁ hW₁, hmain W₂ hW₂, heq]

end Audit.A3056
