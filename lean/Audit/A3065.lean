import Mathlib

set_option autoImplicit false

namespace Audit.A3065

structure FramedRep (n r₁ r₂ r₃ : ℕ) where
  B₁ : Matrix (Fin n) (Fin n) ℂ
  B₂ : Matrix (Fin n) (Fin n) ℂ
  B₃ : Matrix (Fin n) (Fin n) ℂ
  I₁₂ : Matrix (Fin n) (Fin r₃) ℂ
  J₁₂ : Matrix (Fin r₃) (Fin n) ℂ
  I₁₃ : Matrix (Fin n) (Fin r₂) ℂ
  J₁₃ : Matrix (Fin r₂) (Fin n) ℂ
  I₂₃ : Matrix (Fin n) (Fin r₁) ℂ
  J₂₃ : Matrix (Fin r₁) (Fin n) ℂ

def matComm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  A * B - B * A

def mu12 {n r₁ r₂ r₃ : ℕ} (M : FramedRep n r₁ r₂ r₃) : Matrix (Fin n) (Fin n) ℂ :=
  matComm M.B₁ M.B₂ + M.I₁₂ * M.J₁₂

def mu13 {n r₁ r₂ r₃ : ℕ} (M : FramedRep n r₁ r₂ r₃) : Matrix (Fin n) (Fin n) ℂ :=
  matComm M.B₁ M.B₃ + M.I₁₃ * M.J₁₃

def mu23 {n r₁ r₂ r₃ : ℕ} (M : FramedRep n r₁ r₂ r₃) : Matrix (Fin n) (Fin n) ℂ :=
  matComm M.B₂ M.B₃ + M.I₂₃ * M.J₂₃

def trWfr {n r₁ r₂ r₃ : ℕ} (M : FramedRep n r₁ r₂ r₃) : ℂ :=
  Matrix.trace (M.B₃ * mu12 M + M.B₂ * mu13 M + M.B₁ * mu23 M)

def polySpan {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (ops : Set (Module.End ℂ V)) (I : E →ₗ[ℂ] V) : Submodule ℂ V :=
  Submodule.span ℂ {v : V | ∃ f ∈ Algebra.adjoin ℂ ops, ∃ e : E, f (I e) = v}

def IsStable3 {n r₁ r₂ r₃ : ℕ} (M : FramedRep n r₁ r₂ r₃) : Prop :=
  let b₁ := Matrix.toLin' M.B₁
  let b₂ := Matrix.toLin' M.B₂
  let b₃ := Matrix.toLin' M.B₃
  polySpan {b₁, b₂, b₃} (Matrix.toLin' M.I₁₂) ⊔
    polySpan {b₁, b₂, b₃} (Matrix.toLin' M.I₁₃) ⊔
    polySpan {b₁, b₂, b₃} (Matrix.toLin' M.I₂₃) = ⊤

def IsStable2 {n r₁ r₂ r₃ : ℕ} (M : FramedRep n r₁ r₂ r₃) : Prop :=
  let b₁ := Matrix.toLin' M.B₁
  let b₂ := Matrix.toLin' M.B₂
  let b₃ := Matrix.toLin' M.B₃
  polySpan {b₁, b₂} (Matrix.toLin' M.I₁₂) ⊔
    polySpan {b₁, b₃} (Matrix.toLin' M.I₁₃) ⊔
    polySpan {b₂, b₃} (Matrix.toLin' M.I₂₃) = ⊤

def SatisfiesADHM {n r₁ r₂ r₃ : ℕ} (M : FramedRep n r₁ r₂ r₃) : Prop :=
  mu12 M = 0 ∧ mu13 M = 0 ∧ mu23 M = 0 ∧
  M.J₁₂ * M.B₃ = 0 ∧ M.J₁₃ * M.B₂ = 0 ∧ M.J₂₃ * M.B₁ = 0 ∧
  M.B₃ * M.I₁₂ = 0 ∧ M.B₂ * M.I₁₃ = 0 ∧ M.B₁ * M.I₂₃ = 0

def trW3 (n : ℕ)
    (B : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Matrix.trace (B.1 * matComm B.2.1 B.2.2)

structure FramedLinRep (V E₁ E₂ E₃ : Type) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    [AddCommGroup E₃] [Module ℂ E₃] where
  B₁ : V →ₗ[ℂ] V
  B₂ : V →ₗ[ℂ] V
  B₃ : V →ₗ[ℂ] V
  I₁₂ : E₃ →ₗ[ℂ] V
  J₁₂ : V →ₗ[ℂ] E₃
  I₁₃ : E₂ →ₗ[ℂ] V
  J₁₃ : V →ₗ[ℂ] E₂
  I₂₃ : E₁ →ₗ[ℂ] V
  J₂₃ : V →ₗ[ℂ] E₁

def IsLinStable {V E₁ E₂ E₃ : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    [AddCommGroup E₃] [Module ℂ E₃] (M : FramedLinRep V E₁ E₂ E₃) : Prop :=
  polySpan {M.B₁, M.B₂, M.B₃} M.I₁₂ ⊔
    polySpan {M.B₁, M.B₂, M.B₃} M.I₁₃ ⊔
    polySpan {M.B₁, M.B₂, M.B₃} M.I₂₃ = ⊤

def PreservesSub {V E₁ E₂ E₃ : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    [AddCommGroup E₃] [Module ℂ E₃]
    (V₁ : Submodule ℂ V) (E₁₁ : Submodule ℂ E₁) (E₂₁ : Submodule ℂ E₂) (E₃₁ : Submodule ℂ E₃)
    (M : FramedLinRep V E₁ E₂ E₃) : Prop :=
  (∀ v ∈ V₁, M.B₁ v ∈ V₁) ∧ (∀ v ∈ V₁, M.B₂ v ∈ V₁) ∧ (∀ v ∈ V₁, M.B₃ v ∈ V₁) ∧
  (∀ e ∈ E₃₁, M.I₁₂ e ∈ V₁) ∧ (∀ v ∈ V₁, M.J₁₂ v ∈ E₃₁) ∧
  (∀ e ∈ E₂₁, M.I₁₃ e ∈ V₁) ∧ (∀ v ∈ V₁, M.J₁₃ v ∈ E₂₁) ∧
  (∀ e ∈ E₁₁, M.I₂₃ e ∈ V₁) ∧ (∀ v ∈ V₁, M.J₂₃ v ∈ E₁₁)

def subRep {V E₁ E₂ E₃ : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    [AddCommGroup E₃] [Module ℂ E₃]
    {V₁ : Submodule ℂ V} {E₁₁ : Submodule ℂ E₁} {E₂₁ : Submodule ℂ E₂} {E₃₁ : Submodule ℂ E₃}
    {M : FramedLinRep V E₁ E₂ E₃} (h : PreservesSub V₁ E₁₁ E₂₁ E₃₁ M) :
    FramedLinRep V₁ E₁₁ E₂₁ E₃₁ where
  B₁ := M.B₁.restrict h.1
  B₂ := M.B₂.restrict h.2.1
  B₃ := M.B₃.restrict h.2.2.1
  I₁₂ := (M.I₁₂.comp E₃₁.subtype).codRestrict V₁ (fun e => h.2.2.2.1 e.1 e.2)
  J₁₂ := (M.J₁₂.comp V₁.subtype).codRestrict E₃₁ (fun v => h.2.2.2.2.1 v.1 v.2)
  I₁₃ := (M.I₁₃.comp E₂₁.subtype).codRestrict V₁ (fun e => h.2.2.2.2.2.1 e.1 e.2)
  J₁₃ := (M.J₁₃.comp V₁.subtype).codRestrict E₂₁ (fun v => h.2.2.2.2.2.2.1 v.1 v.2)
  I₂₃ := (M.I₂₃.comp E₁₁.subtype).codRestrict V₁ (fun e => h.2.2.2.2.2.2.2.1 e.1 e.2)
  J₂₃ := (M.J₂₃.comp V₁.subtype).codRestrict E₁₁ (fun v => h.2.2.2.2.2.2.2.2 v.1 v.2)

def quotRep {V E₁ E₂ E₃ : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    [AddCommGroup E₃] [Module ℂ E₃]
    {V₁ : Submodule ℂ V} {E₁₁ : Submodule ℂ E₁} {E₂₁ : Submodule ℂ E₂} {E₃₁ : Submodule ℂ E₃}
    {M : FramedLinRep V E₁ E₂ E₃} (h : PreservesSub V₁ E₁₁ E₂₁ E₃₁ M) :
    FramedLinRep (V ⧸ V₁) (E₁ ⧸ E₁₁) (E₂ ⧸ E₂₁) (E₃ ⧸ E₃₁) where
  B₁ := Submodule.mapQ V₁ V₁ M.B₁ (fun v hv => h.1 v hv)
  B₂ := Submodule.mapQ V₁ V₁ M.B₂ (fun v hv => h.2.1 v hv)
  B₃ := Submodule.mapQ V₁ V₁ M.B₃ (fun v hv => h.2.2.1 v hv)
  I₁₂ := Submodule.mapQ E₃₁ V₁ M.I₁₂ (fun e he => h.2.2.2.1 e he)
  J₁₂ := Submodule.mapQ V₁ E₃₁ M.J₁₂ (fun v hv => h.2.2.2.2.1 v hv)
  I₁₃ := Submodule.mapQ E₂₁ V₁ M.I₁₃ (fun e he => h.2.2.2.2.2.1 e he)
  J₁₃ := Submodule.mapQ V₁ E₂₁ M.J₁₃ (fun v hv => h.2.2.2.2.2.2.1 v hv)
  I₂₃ := Submodule.mapQ E₁₁ V₁ M.I₂₃ (fun e he => h.2.2.2.2.2.2.2.1 e he)
  J₂₃ := Submodule.mapQ V₁ E₁₁ M.J₂₃ (fun v hv => h.2.2.2.2.2.2.2.2 v hv)

def adhmD1 {n r₁ r₂ r₃ : ℕ} (M : FramedRep n r₁ r₂ r₃) :
    (Fin n → ℂ) →ₗ[ℂ]
      ((Fin n → ℂ) × (Fin n → ℂ) × (Fin n → ℂ) × (Fin r₁ → ℂ) × (Fin r₂ → ℂ) × (Fin r₃ → ℂ)) where
  toFun v :=
    (Matrix.toLin' M.B₃ v, -(Matrix.toLin' M.B₂ v), Matrix.toLin' M.B₁ v,
      Matrix.toLin' M.J₂₃ v, -(Matrix.toLin' M.J₁₃ v), Matrix.toLin' M.J₁₂ v)
  map_add' u v := by
    simp only [map_add, neg_add, Prod.mk_add_mk]
  map_smul' c v := by
    simp only [map_smul, smul_neg, Prod.smul_mk, RingHom.id_apply]

def adhmD2 {n r₁ r₂ r₃ : ℕ} (M : FramedRep n r₁ r₂ r₃) :
    ((Fin n → ℂ) × (Fin n → ℂ) × (Fin n → ℂ) × (Fin r₁ → ℂ) × (Fin r₂ → ℂ) × (Fin r₃ → ℂ)) →ₗ[ℂ]
      ((Fin n → ℂ) × (Fin n → ℂ) × (Fin n → ℂ) × (Fin r₃ → ℂ) × (Fin r₂ → ℂ) × (Fin r₁ → ℂ)) where
  toFun x :=
    let v₁ := x.1
    let v₂ := x.2.1
    let v₃ := x.2.2.1
    let e₁ := x.2.2.2.1
    let e₂ := x.2.2.2.2.1
    let e₃ := x.2.2.2.2.2
    (Matrix.toLin' M.B₂ v₁ + Matrix.toLin' M.B₃ v₂ + Matrix.toLin' M.I₂₃ e₁,
      -(Matrix.toLin' M.B₁ v₁) + Matrix.toLin' M.B₃ v₃ + Matrix.toLin' M.I₁₃ e₂,
      -(Matrix.toLin' M.B₁ v₂) - Matrix.toLin' M.B₂ v₃ + Matrix.toLin' M.I₁₂ e₃,
      Matrix.toLin' M.J₁₂ v₁,
      Matrix.toLin' M.J₁₃ v₂,
      Matrix.toLin' M.J₂₃ v₃)
  map_add' x y := by
    simp only [map_add, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    exact Prod.ext (by abel) (Prod.ext (by abel) (Prod.ext (by abel) (Prod.ext rfl (Prod.ext rfl rfl))))
  map_smul' c x := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, RingHom.id_apply, smul_add,
      smul_sub, smul_neg]

def adhmD3 {n r₁ r₂ r₃ : ℕ} (M : FramedRep n r₁ r₂ r₃) :
    ((Fin n → ℂ) × (Fin n → ℂ) × (Fin n → ℂ) × (Fin r₃ → ℂ) × (Fin r₂ → ℂ) × (Fin r₁ → ℂ)) →ₗ[ℂ]
      (Fin n → ℂ) where
  toFun x :=
    let w₁ := x.1
    let w₂ := x.2.1
    let w₃ := x.2.2.1
    let f₃ := x.2.2.2.1
    let f₂ := x.2.2.2.2.1
    let f₁ := x.2.2.2.2.2
    Matrix.toLin' M.B₁ w₁ + Matrix.toLin' M.B₂ w₂ + Matrix.toLin' M.B₃ w₃ +
      Matrix.toLin' M.I₁₂ f₃ + Matrix.toLin' M.I₁₃ f₂ + Matrix.toLin' M.I₂₃ f₁
  map_add' x y := by
    simp only [map_add, Prod.fst_add, Prod.snd_add]
    abel
  map_smul' c x := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add]

def claim_1 : Prop :=
  ∀ (n r₁ r₂ r₃ : ℕ) (M : FramedRep n r₁ r₂ r₃),
    (∀ X : Matrix (Fin n) (Fin n) ℂ,
      HasDerivAt (fun t : ℂ => trWfr { M with B₁ := M.B₁ + t • X })
        (Matrix.trace (mu23 M * X)) 0) ∧
    (∀ X : Matrix (Fin n) (Fin n) ℂ,
      HasDerivAt (fun t : ℂ => trWfr { M with B₂ := M.B₂ + t • X })
        (Matrix.trace (mu13 M * X)) 0) ∧
    (∀ X : Matrix (Fin n) (Fin n) ℂ,
      HasDerivAt (fun t : ℂ => trWfr { M with B₃ := M.B₃ + t • X })
        (Matrix.trace (mu12 M * X)) 0) ∧
    (∀ X : Matrix (Fin n) (Fin r₃) ℂ,
      HasDerivAt (fun t : ℂ => trWfr { M with I₁₂ := M.I₁₂ + t • X })
        (Matrix.trace ((M.J₁₂ * M.B₃) * X)) 0) ∧
    (∀ X : Matrix (Fin r₃) (Fin n) ℂ,
      HasDerivAt (fun t : ℂ => trWfr { M with J₁₂ := M.J₁₂ + t • X })
        (Matrix.trace ((M.B₃ * M.I₁₂) * X)) 0) ∧
    (∀ X : Matrix (Fin n) (Fin r₂) ℂ,
      HasDerivAt (fun t : ℂ => trWfr { M with I₁₃ := M.I₁₃ + t • X })
        (Matrix.trace ((M.J₁₃ * M.B₂) * X)) 0) ∧
    (∀ X : Matrix (Fin r₂) (Fin n) ℂ,
      HasDerivAt (fun t : ℂ => trWfr { M with J₁₃ := M.J₁₃ + t • X })
        (Matrix.trace ((M.B₂ * M.I₁₃) * X)) 0) ∧
    (∀ X : Matrix (Fin n) (Fin r₁) ℂ,
      HasDerivAt (fun t : ℂ => trWfr { M with I₂₃ := M.I₂₃ + t • X })
        (Matrix.trace ((M.J₂₃ * M.B₁) * X)) 0) ∧
    (∀ X : Matrix (Fin r₁) (Fin n) ℂ,
      HasDerivAt (fun t : ℂ => trWfr { M with J₂₃ := M.J₂₃ + t • X })
        (Matrix.trace ((M.B₁ * M.I₂₃) * X)) 0)

def claim_2 : Prop :=
  ∀ (n r₁ r₂ r₃ : ℕ) (M : FramedRep n r₁ r₂ r₃),
    SatisfiesADHM M → (IsStable3 M ↔ IsStable2 M)

def claim_3 : Prop :=
  ∀ (n : ℕ)
    (B : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ),
    (∀ X₁ X₂ X₃ : Matrix (Fin n) (Fin n) ℂ,
      HasDerivAt (fun t : ℂ => trW3 n (B.1 + t • X₁, B.2.1 + t • X₂, B.2.2 + t • X₃)) 0 0) ↔
    (matComm B.1 B.2.1 = 0 ∧ matComm B.2.1 B.2.2 = 0 ∧ matComm B.1 B.2.2 = 0)

def claim_4 : Prop :=
  ∀ (V E₁ E₂ E₃ : Type) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    [AddCommGroup E₃] [Module ℂ E₃]
    (M : FramedLinRep V E₁ E₂ E₃),
    (∀ (V₁ : Submodule ℂ V) (E₁₁ : Submodule ℂ E₁) (E₂₁ : Submodule ℂ E₂) (E₃₁ : Submodule ℂ E₃)
      (h : PreservesSub V₁ E₁₁ E₂₁ E₃₁ M),
      ((IsLinStable (subRep h) ∧ IsLinStable (quotRep h)) → IsLinStable M) ∧
      (IsLinStable M → IsLinStable (quotRep h))) ∧
    (∀ (F₁ F₂ : Submodule ℂ V) (E₁₁ E₁₂ : Submodule ℂ E₁)
      (E₂₁ E₂₂ : Submodule ℂ E₂) (E₃₁ E₃₂ : Submodule ℂ E₃),
      F₁ ≤ F₂ → E₁₁ ≤ E₁₂ → E₂₁ ≤ E₂₂ → E₃₁ ≤ E₃₂ →
      ∀ (h₁ : PreservesSub F₁ E₁₁ E₂₁ E₃₁ M) (h₂ : PreservesSub F₂ E₁₂ E₂₂ E₃₂ M),
      let h₁₂ : PreservesSub (F₁.comap F₂.subtype) (E₁₁.comap E₁₂.subtype)
          (E₂₁.comap E₂₂.subtype) (E₃₁.comap E₃₂.subtype) (subRep h₂) :=
        ⟨fun v hv => h₁.1 v.1 hv, fun v hv => h₁.2.1 v.1 hv, fun v hv => h₁.2.2.1 v.1 hv,
         fun e he => h₁.2.2.2.1 e.1 he, fun v hv => h₁.2.2.2.2.1 v.1 hv,
         fun e he => h₁.2.2.2.2.2.1 e.1 he, fun v hv => h₁.2.2.2.2.2.2.1 v.1 hv,
         fun e he => h₁.2.2.2.2.2.2.2.1 e.1 he, fun v hv => h₁.2.2.2.2.2.2.2.2 v.1 hv⟩
      (IsLinStable (subRep h₁) ∧ IsLinStable (quotRep h₁₂) ∧ IsLinStable (quotRep h₂)) →
        IsLinStable M)

def claim_5 : Prop :=
  ∀ (n r₁ r₂ r₃ : ℕ) (M : FramedRep n r₁ r₂ r₃),
    SatisfiesADHM M →
      (adhmD2 M).comp (adhmD1 M) = 0 ∧ (adhmD3 M).comp (adhmD2 M) = 0

def claim_6 : Prop :=
  ∀ (n r₁ r₂ r₃ : ℕ) (M : FramedRep n r₁ r₂ r₃),
    IsStable3 M → Function.Surjective (adhmD3 M)

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  let M : FramedRep 2 0 0 0 :=
    { B₁ := !![0, 1; 0, 0]
      B₂ := 0
      B₃ := !![0, 0; 1, 0]
      I₁₂ := 0
      J₁₂ := 0
      I₁₃ := 0
      J₁₃ := 0
      I₂₃ := 0
      J₂₃ := 0 }
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  have hB2 := (h 2 0 0 0 M).2.1 X
  have hfn : (fun t : ℂ => trWfr { M with B₂ := M.B₂ + t • X }) = (fun t : ℂ => -t) := by
    funext t
    simp [M, X, trWfr, mu12, mu13, mu23, matComm, Matrix.trace, Matrix.diag,
      Fin.sum_univ_two, Matrix.mul_apply]
  have hmu : Matrix.trace (mu13 M * X) = 1 := by
    simp [M, X, mu13, matComm, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]
  rw [hfn, hmu] at hB2
  have hneg : HasDerivAt (fun t : ℂ => -t) (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
  have heq : (1 : ℂ) = -1 := hB2.unique hneg
  norm_num at heq

private theorem polySpan_le_iff {V E : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E]
    (ops : Set (Module.End ℂ V)) (I : E →ₗ[ℂ] V) (W : Submodule ℂ V) :
    (LinearMap.range I ≤ W ∧ ∀ A ∈ ops, ∀ v ∈ W, A v ∈ W) → polySpan ops I ≤ W := by
  rintro ⟨hI, hinv⟩
  rw [polySpan, Submodule.span_le]
  rintro v ⟨f, hf, e, rfl⟩
  have hgen : ∀ g ∈ Algebra.adjoin ℂ ops, ∀ w ∈ W, g w ∈ W := by
    intro g hg
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hg
    · intro A hA w hw
      exact hinv A hA w hw
    · intro c w hw
      change (c • (1 : Module.End ℂ V)) w ∈ W
      simpa using W.smul_mem c hw
    · intro g₁ g₂ _ _ ih₁ ih₂ w hw
      exact W.add_mem (ih₁ w hw) (ih₂ w hw)
    · intro g₁ g₂ _ _ ih₁ ih₂ w hw
      exact ih₁ (g₂ w) (ih₂ w hw)
  exact hgen f hf (I e) (hI ⟨e, rfl⟩)

private def wordSpan {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (ops : Set (Module.End ℂ V)) (I : E →ₗ[ℂ] V) : ℕ → Submodule ℂ V
  | 0 => LinearMap.range I
  | d + 1 => wordSpan ops I d ⊔ ⨆ A : ops, (wordSpan ops I d).map A.1

private theorem wordSpan_le_polySpan {V E : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E]
    (ops : Set (Module.End ℂ V)) (I : E →ₗ[ℂ] V) :
    ∀ d : ℕ, wordSpan ops I d ≤ polySpan ops I
  | 0 => by
      rintro v ⟨e, rfl⟩
      exact Submodule.subset_span ⟨1, (Algebra.adjoin ℂ ops).one_mem, e, rfl⟩
  | d + 1 => by
      refine sup_le (wordSpan_le_polySpan ops I d) ?_
      refine iSup_le fun ⟨A, hA⟩ => ?_
      rintro v ⟨w, hw, rfl⟩
      have hw' : w ∈ polySpan ops I := wordSpan_le_polySpan ops I d hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw'
      · rintro u ⟨f, hf, e, rfl⟩
        exact Submodule.subset_span ⟨A * f, (Algebra.adjoin ℂ ops).mul_mem (Algebra.subset_adjoin hA) hf, e, rfl⟩
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

private theorem polySpan_le_iSup_wordSpan {V E : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E]
    (ops : Set (Module.End ℂ V)) (I : E →ₗ[ℂ] V) :
    polySpan ops I ≤ ⨆ d : ℕ, wordSpan ops I d := by
  apply polySpan_le_iff
  refine ⟨le_iSup (wordSpan ops I) 0, ?_⟩
  intro A hA v hv
  have hchain : Monotone (wordSpan ops I) := by
    intro d₁ d₂ hle
    induction hle with
    | refl => exact le_refl _
    | step _ ih => exact le_trans ih le_sup_left
  have hmem : ∃ d : ℕ, v ∈ wordSpan ops I d := by
    have hdir : Directed (· ≤ ·) (wordSpan ops I) := fun i j =>
      ⟨max i j, hchain (le_max_left i j), hchain (le_max_right i j)⟩
    rwa [Submodule.mem_iSup_of_directed _ hdir] at hv
  rcases hmem with ⟨d, hd⟩
  have hmap : A v ∈ wordSpan ops I (d + 1) :=
    Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨A, hA⟩ ⟨v, hd, rfl⟩)
  exact Submodule.mem_iSup_of_mem (d + 1) hmap

private theorem wordSpan_mono {V E : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E]
    (ops : Set (Module.End ℂ V)) (I : E →ₗ[ℂ] V) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    wordSpan ops I d₁ ≤ wordSpan ops I d₂ := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih le_sup_left

theorem prove_claim_2 : claim_2 := by
  intro n r₁ r₂ r₃ M hADHM
  let b₁ := Matrix.toLin' M.B₁
  let b₂ := Matrix.toLin' M.B₂
  let b₃ := Matrix.toLin' M.B₃
  let i₁₂ := Matrix.toLin' M.I₁₂
  let j₁₂ := Matrix.toLin' M.J₁₂
  let i₁₃ := Matrix.toLin' M.I₁₃
  let j₁₃ := Matrix.toLin' M.J₁₃
  let i₂₃ := Matrix.toLin' M.I₂₃
  let j₂₃ := Matrix.toLin' M.J₂₃
  constructor
  · intro hst3
    let W3 := wordSpan {b₁, b₂} i₁₂
    let W2 := wordSpan {b₁, b₃} i₁₃
    let W1 := wordSpan {b₂, b₃} i₂₃
    let W : ℕ → Submodule ℂ (Fin n → ℂ) := fun d => W3 d ⊔ W2 d ⊔ W1 d
    have hWmono : ∀ {d₁ d₂}, d₁ ≤ d₂ → W d₁ ≤ W d₂ := fun h =>
      sup_le_sup (sup_le_sup (wordSpan_mono _ _ h) (wordSpan_mono _ _ h)) (wordSpan_mono _ _ h)
    have hcomm12 : ∀ v, b₁ (b₂ v) - b₂ (b₁ v) = -(i₁₂ (j₁₂ v)) := by
      intro v
      have h0 : Matrix.toLin' (mu12 M) v = 0 := by rw [hADHM.1]; simp
      simp only [mu12, matComm, map_add, map_sub, Matrix.toLin'_mul, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.comp_apply] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hcomm13 : ∀ v, b₁ (b₃ v) - b₃ (b₁ v) = -(i₁₃ (j₁₃ v)) := by
      intro v
      have h0 : Matrix.toLin' (mu13 M) v = 0 := by rw [hADHM.2.1]; simp
      simp only [mu13, matComm, map_add, map_sub, Matrix.toLin'_mul, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.comp_apply] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hcomm23 : ∀ v, b₂ (b₃ v) - b₃ (b₂ v) = -(i₂₃ (j₂₃ v)) := by
      intro v
      have h0 : Matrix.toLin' (mu23 M) v = 0 := by rw [hADHM.2.2.1]; simp
      simp only [mu23, matComm, map_add, map_sub, Matrix.toLin'_mul, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.comp_apply] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hb3i12 : ∀ e, b₃ (i₁₂ e) = 0 := by
      intro e
      have h0 : Matrix.toLin' (M.B₃ * M.I₁₂) e = 0 := by rw [hADHM.2.2.2.2.2.2.1]; simp
      simpa [b₃, i₁₂, Matrix.toLin'_mul] using h0
    have hb2i13 : ∀ e, b₂ (i₁₃ e) = 0 := by
      intro e
      have h0 : Matrix.toLin' (M.B₂ * M.I₁₃) e = 0 := by rw [hADHM.2.2.2.2.2.2.2.1]; simp
      simpa [b₂, i₁₃, Matrix.toLin'_mul] using h0
    have hb1i23 : ∀ e, b₁ (i₂₃ e) = 0 := by
      intro e
      have h0 : Matrix.toLin' (M.B₁ * M.I₂₃) e = 0 := by rw [hADHM.2.2.2.2.2.2.2.2]; simp
      simpa [b₁, i₂₃, Matrix.toLin'_mul] using h0
    have hind : ∀ d : ℕ,
        (∀ v ∈ W3 d, b₃ v ∈ W d) ∧ (∀ v ∈ W2 d, b₂ v ∈ W d) ∧ (∀ v ∈ W1 d, b₁ v ∈ W d) := by
      intro d
      induction d with
      | zero =>
          refine ⟨?_, ?_, ?_⟩
          · rintro v ⟨e, rfl⟩; rw [hb3i12 e]; exact Submodule.zero_mem _
          · rintro v ⟨e, rfl⟩; rw [hb2i13 e]; exact Submodule.zero_mem _
          · rintro v ⟨e, rfl⟩; rw [hb1i23 e]; exact Submodule.zero_mem _
      | succ d ih =>
          have hb1W : ∀ v ∈ W d, b₁ v ∈ W (d + 1) := by
            intro v hv
            rcases Submodule.mem_sup.mp hv with ⟨u12, hu12, u3, hu3, rfl⟩
            rcases Submodule.mem_sup.mp hu12 with ⟨u1, hu1, u2, hu2, rfl⟩
            rw [map_add, map_add]
            refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
            · exact Submodule.mem_sup_left (Submodule.mem_sup_left
                (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨b₁, Or.inl rfl⟩ ⟨u1, hu1, rfl⟩)))
            · exact Submodule.mem_sup_left (Submodule.mem_sup_right
                (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨b₁, Or.inl rfl⟩ ⟨u2, hu2, rfl⟩)))
            · exact hWmono (Nat.le_succ d) (ih.2.2 u3 hu3)
          have hb2W : ∀ v ∈ W d, b₂ v ∈ W (d + 1) := by
            intro v hv
            rcases Submodule.mem_sup.mp hv with ⟨u12, hu12, u3, hu3, rfl⟩
            rcases Submodule.mem_sup.mp hu12 with ⟨u1, hu1, u2, hu2, rfl⟩
            rw [map_add, map_add]
            refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
            · exact Submodule.mem_sup_left (Submodule.mem_sup_left
                (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨b₂, Or.inr rfl⟩ ⟨u1, hu1, rfl⟩)))
            · exact hWmono (Nat.le_succ d) (ih.2.1 u2 hu2)
            · exact Submodule.mem_sup_right
                (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨b₂, Or.inl rfl⟩ ⟨u3, hu3, rfl⟩))
          have hb3W : ∀ v ∈ W d, b₃ v ∈ W (d + 1) := by
            intro v hv
            rcases Submodule.mem_sup.mp hv with ⟨u12, hu12, u3, hu3, rfl⟩
            rcases Submodule.mem_sup.mp hu12 with ⟨u1, hu1, u2, hu2, rfl⟩
            rw [map_add, map_add]
            refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
            · exact hWmono (Nat.le_succ d) (ih.1 u1 hu1)
            · exact Submodule.mem_sup_left (Submodule.mem_sup_right
                (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨b₃, Or.inr rfl⟩ ⟨u2, hu2, rfl⟩)))
            · exact Submodule.mem_sup_right
                (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨b₃, Or.inr rfl⟩ ⟨u3, hu3, rfl⟩))
          refine ⟨?_, ?_, ?_⟩
          · intro v hv
            rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
            rw [map_add]
            refine Submodule.add_mem _ (hWmono (Nat.le_succ d) (ih.1 u hu)) ?_
            have hle : (⨆ A : ({b₁, b₂} : Set _), (W3 d).map A.1) ≤ (W (d + 1)).comap b₃ := by
              refine iSup_le fun ⟨A, hA⟩ => ?_
              rintro x ⟨y, hy, rfl⟩
              change b₃ (A y) ∈ W (d + 1)
              rcases hA with hA | hA
              · rw [hA]
                have heq : b₃ (b₁ y) = b₁ (b₃ y) + i₁₃ (j₁₃ y) := by
                  have h := hcomm13 y; rw [sub_eq_iff_eq_add] at h; rw [h]; abel
                rw [heq]
                refine Submodule.add_mem _ (hb1W _ (ih.1 y hy)) ?_
                exact hWmono (Nat.zero_le _) (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨j₁₃ y, rfl⟩))
              · rw [hA]
                have heq : b₃ (b₂ y) = b₂ (b₃ y) + i₂₃ (j₂₃ y) := by
                  have h := hcomm23 y; rw [sub_eq_iff_eq_add] at h; rw [h]; abel
                rw [heq]
                refine Submodule.add_mem _ (hb2W _ (ih.1 y hy)) ?_
                exact hWmono (Nat.zero_le _) (Submodule.mem_sup_right ⟨j₂₃ y, rfl⟩)
            exact hle hw
          · intro v hv
            rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
            rw [map_add]
            refine Submodule.add_mem _ (hWmono (Nat.le_succ d) (ih.2.1 u hu)) ?_
            have hle : (⨆ A : ({b₁, b₃} : Set _), (W2 d).map A.1) ≤ (W (d + 1)).comap b₂ := by
              refine iSup_le fun ⟨A, hA⟩ => ?_
              rintro x ⟨y, hy, rfl⟩
              change b₂ (A y) ∈ W (d + 1)
              rcases hA with hA | hA
              · rw [hA]
                have heq : b₂ (b₁ y) = b₁ (b₂ y) + i₁₂ (j₁₂ y) := by
                  have h := hcomm12 y; rw [sub_eq_iff_eq_add] at h; rw [h]; abel
                rw [heq]
                refine Submodule.add_mem _ (hb1W _ (ih.2.1 y hy)) ?_
                exact hWmono (Nat.zero_le _) (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨j₁₂ y, rfl⟩))
              · rw [hA]
                have heq : b₂ (b₃ y) = b₃ (b₂ y) - i₂₃ (j₂₃ y) := by
                  have h := hcomm23 y; rw [sub_eq_iff_eq_add] at h; rw [h]; abel
                rw [heq]
                refine Submodule.sub_mem _ (hb3W _ (ih.2.1 y hy)) ?_
                exact hWmono (Nat.zero_le _) (Submodule.mem_sup_right ⟨j₂₃ y, rfl⟩)
            exact hle hw
          · intro v hv
            rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
            rw [map_add]
            refine Submodule.add_mem _ (hWmono (Nat.le_succ d) (ih.2.2 u hu)) ?_
            have hle : (⨆ A : ({b₂, b₃} : Set _), (W1 d).map A.1) ≤ (W (d + 1)).comap b₁ := by
              refine iSup_le fun ⟨A, hA⟩ => ?_
              rintro x ⟨y, hy, rfl⟩
              change b₁ (A y) ∈ W (d + 1)
              rcases hA with hA | hA
              · rw [hA]
                have heq : b₁ (b₂ y) = b₂ (b₁ y) - i₁₂ (j₁₂ y) := by
                  have h := hcomm12 y; rw [sub_eq_iff_eq_add] at h; rw [h]; abel
                rw [heq]
                refine Submodule.sub_mem _ (hb2W _ (ih.2.2 y hy)) ?_
                exact hWmono (Nat.zero_le _) (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨j₁₂ y, rfl⟩))
              · rw [hA]
                have heq : b₁ (b₃ y) = b₃ (b₁ y) - i₁₃ (j₁₃ y) := by
                  have h := hcomm13 y; rw [sub_eq_iff_eq_add] at h; rw [h]; abel
                rw [heq]
                refine Submodule.sub_mem _ (hb3W _ (ih.2.2 y hy)) ?_
                exact hWmono (Nat.zero_le _) (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨j₁₃ y, rfl⟩))
            exact hle hw
    let S : Submodule ℂ (Fin n → ℂ) :=
      polySpan {b₁, b₂} i₁₂ ⊔ polySpan {b₁, b₃} i₁₃ ⊔ polySpan {b₂, b₃} i₂₃
    have hW_eq_S : (⨆ d : ℕ, W d) = S := by
      apply le_antisymm
      · refine iSup_le fun d => sup_le (sup_le ?_ ?_) ?_
        · exact le_trans (wordSpan_le_polySpan _ _ d) (le_trans le_sup_left le_sup_left)
        · exact le_trans (wordSpan_le_polySpan _ _ d) (le_trans le_sup_right le_sup_left)
        · exact le_trans (wordSpan_le_polySpan _ _ d) le_sup_right
      · refine sup_le (sup_le ?_ ?_) ?_
        · exact le_trans (polySpan_le_iSup_wordSpan _ _) (iSup_mono fun d => le_trans le_sup_left le_sup_left)
        · exact le_trans (polySpan_le_iSup_wordSpan _ _) (iSup_mono fun d => le_trans le_sup_right le_sup_left)
        · exact le_trans (polySpan_le_iSup_wordSpan _ _) (iSup_mono fun d => le_sup_right)
    have hS_inv : ∀ A ∈ ({b₁, b₂, b₃} : Set _), ∀ v ∈ S, A v ∈ S := by
      intro A hA v hv
      rw [← hW_eq_S] at hv ⊢
      have hdir : Directed (· ≤ ·) W := fun i j =>
        ⟨max i j, hWmono (le_max_left i j), hWmono (le_max_right i j)⟩
      rcases (Submodule.mem_iSup_of_directed W hdir).mp hv with ⟨d, hd⟩
      rcases Submodule.mem_sup.mp hd with ⟨u12, hu12, u3, hu3, rfl⟩
      rcases Submodule.mem_sup.mp hu12 with ⟨u1, hu1, u2, hu2, rfl⟩
      refine Submodule.mem_iSup_of_mem (d + 1) ?_
      rw [map_add, map_add]
      rcases hA with hA | hA | hA
      · rw [hA]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨b₁, Or.inl rfl⟩ ⟨u1, hu1, rfl⟩)))
        · exact Submodule.mem_sup_left (Submodule.mem_sup_right
            (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨b₁, Or.inl rfl⟩ ⟨u2, hu2, rfl⟩)))
        · exact hWmono (Nat.le_succ d) ((hind d).2.2 u3 hu3)
      · rw [hA]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨b₂, Or.inr rfl⟩ ⟨u1, hu1, rfl⟩)))
        · exact hWmono (Nat.le_succ d) ((hind d).2.1 u2 hu2)
        · exact Submodule.mem_sup_right
            (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨b₂, Or.inl rfl⟩ ⟨u3, hu3, rfl⟩))
      · rw [hA]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact hWmono (Nat.le_succ d) ((hind d).1 u1 hu1)
        · exact Submodule.mem_sup_left (Submodule.mem_sup_right
            (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨b₃, Or.inr rfl⟩ ⟨u2, hu2, rfl⟩)))
        · exact Submodule.mem_sup_right
            (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨b₃, Or.inr rfl⟩ ⟨u3, hu3, rfl⟩))
    have hle_S : polySpan {b₁, b₂, b₃} i₁₂ ⊔ polySpan {b₁, b₂, b₃} i₁₃ ⊔ polySpan {b₁, b₂, b₃} i₂₃ ≤ S := by
      refine sup_le (sup_le ?_ ?_) ?_
      · exact polySpan_le_iff _ _ S ⟨le_trans (wordSpan_le_polySpan _ _ 0) (le_trans le_sup_left le_sup_left), hS_inv⟩
      · exact polySpan_le_iff _ _ S ⟨le_trans (wordSpan_le_polySpan _ _ 0) (le_trans le_sup_right le_sup_left), hS_inv⟩
      · exact polySpan_le_iff _ _ S ⟨le_trans (wordSpan_le_polySpan _ _ 0) le_sup_right, hS_inv⟩
    rw [hst3] at hle_S
    exact top_unique hle_S
  · intro hst2
    have hle : polySpan {b₁, b₂} i₁₂ ⊔ polySpan {b₁, b₃} i₁₃ ⊔ polySpan {b₂, b₃} i₂₃ ≤
        polySpan {b₁, b₂, b₃} i₁₂ ⊔ polySpan {b₁, b₂, b₃} i₁₃ ⊔ polySpan {b₁, b₂, b₃} i₂₃ := by
      refine sup_le_sup (sup_le_sup ?_ ?_) ?_
      · exact Submodule.span_mono fun v ⟨f, hf, e, hfe⟩ =>
          ⟨f, Algebra.adjoin_mono (by intro x hx; rcases hx with rfl | rfl <;> simp) hf, e, hfe⟩
      · exact Submodule.span_mono fun v ⟨f, hf, e, hfe⟩ =>
          ⟨f, Algebra.adjoin_mono (by intro x hx; rcases hx with rfl | rfl <;> simp) hf, e, hfe⟩
      · exact Submodule.span_mono fun v ⟨f, hf, e, hfe⟩ =>
          ⟨f, Algebra.adjoin_mono (by intro x hx; rcases hx with rfl | rfl <;> simp) hf, e, hfe⟩
    rw [hst2] at hle
    exact top_unique hle

private theorem trW3_deriv (n : ℕ)
    (B₁ B₂ B₃ X₁ X₂ X₃ : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℂ => trW3 n (B₁ + t • X₁, B₂ + t • X₂, B₃ + t • X₃))
      (Matrix.trace (matComm B₂ B₃ * X₁ + matComm B₃ B₁ * X₂ + matComm B₁ B₂ * X₃)) 0 := by
  let c₀ : ℂ := Matrix.trace (B₁ * (B₂ * B₃ - B₃ * B₂))
  let c₁ : ℂ := Matrix.trace (matComm B₂ B₃ * X₁ + matComm B₃ B₁ * X₂ + matComm B₁ B₂ * X₃)
  let c₂ : ℂ := Matrix.trace
    (B₁ * (X₂ * X₃ - X₃ * X₂) + X₁ * (B₂ * X₃ - X₃ * B₂ + X₂ * B₃ - B₃ * X₂))
  let c₃ : ℂ := Matrix.trace (X₁ * (X₂ * X₃ - X₃ * X₂))
  have hpoly : (fun t : ℂ => trW3 n (B₁ + t • X₁, B₂ + t • X₂, B₃ + t • X₃)) =
      (fun t : ℂ => c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) := by
    funext t
    simp only [trW3, matComm, c₀, c₁, c₂, c₃]
    have h1 : Matrix.trace (B₁ * (X₂ * B₃)) = Matrix.trace (B₃ * B₁ * X₂) := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    have h2 : Matrix.trace (B₁ * (B₃ * X₂)) = Matrix.trace (B₁ * B₃ * X₂) := by
      rw [← Matrix.mul_assoc]
    have h3 : Matrix.trace (B₁ * (B₂ * X₃)) = Matrix.trace (B₁ * B₂ * X₃) := by
      rw [← Matrix.mul_assoc]
    have h4 : Matrix.trace (B₁ * (X₃ * B₂)) = Matrix.trace (B₂ * B₁ * X₃) := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    have h5 : Matrix.trace (X₁ * (B₂ * B₃)) = Matrix.trace (B₂ * B₃ * X₁) :=
      Matrix.trace_mul_comm _ _
    have h6 : Matrix.trace (X₁ * (B₃ * B₂)) = Matrix.trace (B₃ * B₂ * X₁) :=
      Matrix.trace_mul_comm _ _
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      h1, h2, h3, h4, h5, h6]
    ring
  rw [hpoly]
  have hd0 : HasDerivAt (fun _ : ℂ => c₀) 0 0 := hasDerivAt_const 0 c₀
  have hd1 : HasDerivAt (fun t : ℂ => c₁ * t) c₁ 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul c₁
  have hd2 : HasDerivAt (fun t : ℂ => c₂ * t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℂ)).const_mul c₂)
  have hd3 : HasDerivAt (fun t : ℂ => c₃ * t ^ 3) 0 0 := by
    simpa using ((hasDerivAt_pow 3 (0 : ℂ)).const_mul c₃)
  have hsum : HasDerivAt (fun t : ℂ => c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) (0 + c₁ + 0 + 0) 0 :=
    ((hd0.add hd1).add hd2).add hd3
  simpa [c₁] using hsum

private theorem eq_zero_of_trace_mul_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ X : Matrix (Fin n) (Fin n) ℂ, Matrix.trace (A * X) = 0) : A = 0 := by
  ext i j
  have h0 := h (Matrix.single j i (1 : ℂ))
  have htr : Matrix.trace (A * Matrix.single j i (1 : ℂ)) = A i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro k _ hk
      apply Finset.sum_eq_zero
      intro l _
      simp [Ne.symm hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [htr] at h0
  exact h0

theorem prove_claim_3 : claim_3 := by
  intro n ⟨B₁, B₂, B₃⟩
  constructor
  · intro hcrit
    have hzero : ∀ X₁ X₂ X₃ : Matrix (Fin n) (Fin n) ℂ,
        Matrix.trace (matComm B₂ B₃ * X₁ + matComm B₃ B₁ * X₂ + matComm B₁ B₂ * X₃) = 0 :=
      fun X₁ X₂ X₃ => (trW3_deriv n B₁ B₂ B₃ X₁ X₂ X₃).unique (hcrit X₁ X₂ X₃)
    have h23 : matComm B₂ B₃ = 0 := eq_zero_of_trace_mul_eq_zero _ fun X => by
      simpa using hzero X 0 0
    have h31 : matComm B₃ B₁ = 0 := eq_zero_of_trace_mul_eq_zero _ fun X => by
      simpa using hzero 0 X 0
    have h12 : matComm B₁ B₂ = 0 := eq_zero_of_trace_mul_eq_zero _ fun X => by
      simpa using hzero 0 0 X
    have h13 : matComm B₁ B₃ = 0 := by
      have : matComm B₁ B₃ = -(matComm B₃ B₁) := by simp [matComm]
      rw [this, h31, neg_zero]
    exact ⟨h12, h23, h13⟩
  · rintro ⟨h12, h23, h13⟩ X₁ X₂ X₃
    have h31 : matComm B₃ B₁ = 0 := by
      have : matComm B₃ B₁ = -(matComm B₁ B₃) := by simp [matComm]
      rw [this, h13, neg_zero]
    have hd := trW3_deriv n B₁ B₂ B₃ X₁ X₂ X₃
    simpa [h12, h23, h31] using hd

private theorem map_polySpan_le {V W E F : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (B₁ B₂ B₃ : V →ₗ[ℂ] V) (C₁ C₂ C₃ : W →ₗ[ℂ] W)
    (I : E →ₗ[ℂ] V) (I' : F →ₗ[ℂ] W)
    (π : V →ₗ[ℂ] W) (ψ : E →ₗ[ℂ] F)
    (h1 : π.comp B₁ = C₁.comp π) (h2 : π.comp B₂ = C₂.comp π) (h3 : π.comp B₃ = C₃.comp π)
    (hI : π.comp I = I'.comp ψ) :
    (polySpan {B₁, B₂, B₃} I).map π ≤ polySpan {C₁, C₂, C₃} I' := by
  rw [Submodule.map_le_iff_le_comap]
  apply polySpan_le_iff
  refine ⟨?_, ?_⟩
  · rintro v ⟨e, rfl⟩
    change π (I e) ∈ polySpan {C₁, C₂, C₃} I'
    have hIe : π (I e) = I' (ψ e) := LinearMap.congr_fun hI e
    rw [hIe]
    exact Submodule.subset_span ⟨1, (Algebra.adjoin ℂ _).one_mem, ψ e, rfl⟩
  · intro A hA v hv
    change π (A v) ∈ polySpan {C₁, C₂, C₃} I'
    have hπv : π v ∈ polySpan {C₁, C₂, C₃} I' := hv
    rcases hA with hA | hA | hA
    · rw [hA, show π (B₁ v) = C₁ (π v) from LinearMap.congr_fun h1 v]
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hπv
      rintro u ⟨f, hf, w, rfl⟩
      exact Submodule.subset_span ⟨C₁ * f, (Algebra.adjoin ℂ _).mul_mem (Algebra.subset_adjoin (Or.inl rfl)) hf, w, rfl⟩
    · rw [hA, show π (B₂ v) = C₂ (π v) from LinearMap.congr_fun h2 v]
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hπv
      rintro u ⟨f, hf, w, rfl⟩
      exact Submodule.subset_span ⟨C₂ * f, (Algebra.adjoin ℂ _).mul_mem (Algebra.subset_adjoin (Or.inr (Or.inl rfl))) hf, w, rfl⟩
    · rw [hA, show π (B₃ v) = C₃ (π v) from LinearMap.congr_fun h3 v]
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hπv
      rintro u ⟨f, hf, w, rfl⟩
      exact Submodule.subset_span ⟨C₃ * f, (Algebra.adjoin ℂ _).mul_mem (Algebra.subset_adjoin (Or.inr (Or.inr rfl))) hf, w, rfl⟩

private theorem polySpan_le_map_of_surj {V W E F : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (B₁ B₂ B₃ : V →ₗ[ℂ] V) (C₁ C₂ C₃ : W →ₗ[ℂ] W)
    (I : E →ₗ[ℂ] V) (I' : F →ₗ[ℂ] W)
    (π : V →ₗ[ℂ] W) (ψ : E →ₗ[ℂ] F) (hψ : Function.Surjective ψ)
    (h1 : π.comp B₁ = C₁.comp π) (h2 : π.comp B₂ = C₂.comp π) (h3 : π.comp B₃ = C₃.comp π)
    (hI : π.comp I = I'.comp ψ) :
    polySpan {C₁, C₂, C₃} I' ≤ (polySpan {B₁, B₂, B₃} I).map π := by
  apply polySpan_le_iff
  refine ⟨?_, ?_⟩
  · rintro w ⟨f, rfl⟩
    rcases hψ f with ⟨e, rfl⟩
    refine ⟨I e, Submodule.subset_span ⟨1, (Algebra.adjoin ℂ _).one_mem, e, rfl⟩, ?_⟩
    exact LinearMap.congr_fun hI e
  · intro A hA w hw
    rcases hw with ⟨v, hv, rfl⟩
    rcases hA with hA | hA | hA
    · rw [hA]
      refine ⟨B₁ v, ?_, (LinearMap.congr_fun h1 v)⟩
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
      rintro u ⟨f, hf, e, rfl⟩
      exact Submodule.subset_span ⟨B₁ * f, (Algebra.adjoin ℂ _).mul_mem (Algebra.subset_adjoin (Or.inl rfl)) hf, e, rfl⟩
    · rw [hA]
      refine ⟨B₂ v, ?_, (LinearMap.congr_fun h2 v)⟩
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
      rintro u ⟨f, hf, e, rfl⟩
      exact Submodule.subset_span ⟨B₂ * f, (Algebra.adjoin ℂ _).mul_mem (Algebra.subset_adjoin (Or.inr (Or.inl rfl))) hf, e, rfl⟩
    · rw [hA]
      refine ⟨B₃ v, ?_, (LinearMap.congr_fun h3 v)⟩
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
      rintro u ⟨f, hf, e, rfl⟩
      exact Submodule.subset_span ⟨B₃ * f, (Algebra.adjoin ℂ _).mul_mem (Algebra.subset_adjoin (Or.inr (Or.inr rfl))) hf, e, rfl⟩

private theorem claim_4_part1 {V E₁ E₂ E₃ : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    [AddCommGroup E₃] [Module ℂ E₃]
    (M : FramedLinRep V E₁ E₂ E₃)
    (V₁ : Submodule ℂ V) (E₁₁ : Submodule ℂ E₁) (E₂₁ : Submodule ℂ E₂) (E₃₁ : Submodule ℂ E₃)
    (h : PreservesSub V₁ E₁₁ E₂₁ E₃₁ M) :
    ((IsLinStable (subRep h) ∧ IsLinStable (quotRep h)) → IsLinStable M) ∧
    (IsLinStable M → IsLinStable (quotRep h)) := by
  let S := polySpan {M.B₁, M.B₂, M.B₃} M.I₁₂ ⊔
    polySpan {M.B₁, M.B₂, M.B₃} M.I₁₃ ⊔
    polySpan {M.B₁, M.B₂, M.B₃} M.I₂₃
  let S₁ := polySpan {(subRep h).B₁, (subRep h).B₂, (subRep h).B₃} (subRep h).I₁₂ ⊔
    polySpan {(subRep h).B₁, (subRep h).B₂, (subRep h).B₃} (subRep h).I₁₃ ⊔
    polySpan {(subRep h).B₁, (subRep h).B₂, (subRep h).B₃} (subRep h).I₂₃
  let S₂ := polySpan {(quotRep h).B₁, (quotRep h).B₂, (quotRep h).B₃} (quotRep h).I₁₂ ⊔
    polySpan {(quotRep h).B₁, (quotRep h).B₂, (quotRep h).B₃} (quotRep h).I₁₃ ⊔
    polySpan {(quotRep h).B₁, (quotRep h).B₂, (quotRep h).B₃} (quotRep h).I₂₃
  have hS1_map : S₁.map V₁.subtype ≤ S := by
    simp only [S₁, S, Submodule.map_sup]
    refine sup_le_sup (sup_le_sup ?_ ?_) ?_
    · exact map_polySpan_le _ _ _ _ _ _ _ _ V₁.subtype E₃₁.subtype
        (by ext v; rfl) (by ext v; rfl) (by ext v; rfl) (by ext e; rfl)
    · exact map_polySpan_le _ _ _ _ _ _ _ _ V₁.subtype E₂₁.subtype
        (by ext v; rfl) (by ext v; rfl) (by ext v; rfl) (by ext e; rfl)
    · exact map_polySpan_le _ _ _ _ _ _ _ _ V₁.subtype E₁₁.subtype
        (by ext v; rfl) (by ext v; rfl) (by ext v; rfl) (by ext e; rfl)
  have hS_quot : S.map (Submodule.mkQ V₁) = S₂ := by
    apply le_antisymm
    · simp only [S, S₂, Submodule.map_sup]
      refine sup_le_sup (sup_le_sup ?_ ?_) ?_
      · exact map_polySpan_le _ _ _ _ _ _ _ _ (Submodule.mkQ V₁) (Submodule.mkQ E₃₁)
          (by ext v; rfl) (by ext v; rfl) (by ext v; rfl) (by ext e; rfl)
      · exact map_polySpan_le _ _ _ _ _ _ _ _ (Submodule.mkQ V₁) (Submodule.mkQ E₂₁)
          (by ext v; rfl) (by ext v; rfl) (by ext v; rfl) (by ext e; rfl)
      · exact map_polySpan_le _ _ _ _ _ _ _ _ (Submodule.mkQ V₁) (Submodule.mkQ E₁₁)
          (by ext v; rfl) (by ext v; rfl) (by ext v; rfl) (by ext e; rfl)
    · simp only [S, S₂, Submodule.map_sup]
      refine sup_le_sup (sup_le_sup ?_ ?_) ?_
      · exact polySpan_le_map_of_surj _ _ _ _ _ _ _ _ (Submodule.mkQ V₁) (Submodule.mkQ E₃₁)
          (Submodule.mkQ_surjective E₃₁) (by ext v; rfl) (by ext v; rfl) (by ext v; rfl) (by ext e; rfl)
      · exact polySpan_le_map_of_surj _ _ _ _ _ _ _ _ (Submodule.mkQ V₁) (Submodule.mkQ E₂₁)
          (Submodule.mkQ_surjective E₂₁) (by ext v; rfl) (by ext v; rfl) (by ext v; rfl) (by ext e; rfl)
      · exact polySpan_le_map_of_surj _ _ _ _ _ _ _ _ (Submodule.mkQ V₁) (Submodule.mkQ E₁₁)
          (Submodule.mkQ_surjective E₁₁) (by ext v; rfl) (by ext v; rfl) (by ext v; rfl) (by ext e; rfl)
  constructor
  · rintro ⟨h1, h2⟩
    change S₁ = ⊤ at h1
    change S₂ = ⊤ at h2
    change S = ⊤
    have hV1_le : V₁ ≤ S := by
      intro v hv
      have : (⟨v, hv⟩ : V₁) ∈ S₁ := by rw [h1]; trivial
      exact hS1_map ⟨⟨v, hv⟩, this, rfl⟩
    rw [eq_top_iff]
    intro v _
    have hqv : Submodule.mkQ V₁ v ∈ S.map (Submodule.mkQ V₁) := by
      rw [hS_quot, h2]; trivial
    rcases hqv with ⟨u, huS, huv⟩
    have hdiff : v - u ∈ V₁ := by
      rw [← Submodule.Quotient.mk_eq_zero V₁, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact huv.symm
    have hv_eq : v = (v - u) + u := by abel
    rw [hv_eq]
    exact S.add_mem (hV1_le hdiff) huS
  · intro hM
    change S = ⊤ at hM
    change S₂ = ⊤
    rw [← hS_quot, hM, Submodule.map_top, Submodule.range_mkQ]

theorem prove_claim_4 : claim_4 := by
  intro V E₁ E₂ E₃ _ _ _ _ _ _ _ _ M
  refine ⟨fun V₁ E₁₁ E₂₁ E₃₁ h => claim_4_part1 M V₁ E₁₁ E₂₁ E₃₁ h, ?_⟩
  intro F₁ F₂ E₁₁ E₁₂ E₂₁ E₂₂ E₃₁ E₃₂ hF hE1 hE2 hE3 h₁ h₂ h₁₂ ⟨hs1, hs12, hs2⟩
  have hs_sub12 : IsLinStable (subRep h₁₂) := by
    let eV : F₁ ≃ₗ[ℂ] (F₁.comap F₂.subtype) :=
      { toFun := fun v => ⟨⟨v.1, hF v.2⟩, v.2⟩
        invFun := fun v => ⟨v.1.1, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let eE1 : E₁₁ ≃ₗ[ℂ] (E₁₁.comap E₁₂.subtype) :=
      { toFun := fun e => ⟨⟨e.1, hE1 e.2⟩, e.2⟩
        invFun := fun e => ⟨e.1.1, e.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let eE2 : E₂₁ ≃ₗ[ℂ] (E₂₁.comap E₂₂.subtype) :=
      { toFun := fun e => ⟨⟨e.1, hE2 e.2⟩, e.2⟩
        invFun := fun e => ⟨e.1.1, e.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let eE3 : E₃₁ ≃ₗ[ℂ] (E₃₁.comap E₃₂.subtype) :=
      { toFun := fun e => ⟨⟨e.1, hE3 e.2⟩, e.2⟩
        invFun := fun e => ⟨e.1.1, e.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hle : (polySpan {(subRep h₁).B₁, (subRep h₁).B₂, (subRep h₁).B₃} (subRep h₁).I₁₂ ⊔
        polySpan {(subRep h₁).B₁, (subRep h₁).B₂, (subRep h₁).B₃} (subRep h₁).I₁₃ ⊔
        polySpan {(subRep h₁).B₁, (subRep h₁).B₂, (subRep h₁).B₃} (subRep h₁).I₂₃).map eV.toLinearMap ≤
        polySpan {(subRep h₁₂).B₁, (subRep h₁₂).B₂, (subRep h₁₂).B₃} (subRep h₁₂).I₁₂ ⊔
        polySpan {(subRep h₁₂).B₁, (subRep h₁₂).B₂, (subRep h₁₂).B₃} (subRep h₁₂).I₁₃ ⊔
        polySpan {(subRep h₁₂).B₁, (subRep h₁₂).B₂, (subRep h₁₂).B₃} (subRep h₁₂).I₂₃ := by
      simp only [Submodule.map_sup]
      refine sup_le_sup (sup_le_sup ?_ ?_) ?_
      · exact map_polySpan_le _ _ _ _ _ _ _ _ eV.toLinearMap eE3.toLinearMap
          (by ext v; rfl) (by ext v; rfl) (by ext v; rfl) (by ext e; rfl)
      · exact map_polySpan_le _ _ _ _ _ _ _ _ eV.toLinearMap eE2.toLinearMap
          (by ext v; rfl) (by ext v; rfl) (by ext v; rfl) (by ext e; rfl)
      · exact map_polySpan_le _ _ _ _ _ _ _ _ eV.toLinearMap eE1.toLinearMap
          (by ext v; rfl) (by ext v; rfl) (by ext v; rfl) (by ext e; rfl)
    rw [hs1, Submodule.map_top, LinearMap.range_eq_top.mpr eV.surjective] at hle
    exact top_unique hle
  have hsF2 : IsLinStable (subRep h₂) :=
    (claim_4_part1 (subRep h₂) _ _ _ _ h₁₂).1 ⟨hs_sub12, hs12⟩
  exact (claim_4_part1 M F₂ E₁₂ E₂₂ E₃₂ h₂).1 ⟨hsF2, hs2⟩

theorem prove_claim_5 : claim_5 := by
  intro n r₁ r₂ r₃ M hADHM
  rcases hADHM with ⟨h12, h13, h23, hj12, hj13, hj23, hi12, hi13, hi23⟩
  constructor
  · apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, adhmD1, adhmD2, LinearMap.coe_mk,
      AddHom.coe_mk]
    apply Prod.ext
    · have h0 : Matrix.toLin' (mu23 M) v = 0 := by rw [h23]; simp
      simp only [mu23, matComm, map_add, map_sub, Matrix.toLin'_mul, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.comp_apply] at h0
      simpa [map_neg, sub_eq_add_neg, add_assoc] using h0
    · apply Prod.ext
      · have h0 : Matrix.toLin' (mu13 M) v = 0 := by rw [h13]; simp
        simp only [mu13, matComm, map_add, map_sub, Matrix.toLin'_mul, LinearMap.add_apply,
          LinearMap.sub_apply, LinearMap.comp_apply] at h0
        have hneg : -(Matrix.toLin' M.B₁ (Matrix.toLin' M.B₃ v) -
            Matrix.toLin' M.B₃ (Matrix.toLin' M.B₁ v) +
            Matrix.toLin' M.I₁₃ (Matrix.toLin' M.J₁₃ v)) = 0 := by
          rw [h0, neg_zero]
        simpa [map_neg, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hneg
      · apply Prod.ext
        · have h0 : Matrix.toLin' (mu12 M) v = 0 := by rw [h12]; simp
          simp only [mu12, matComm, map_add, map_sub, Matrix.toLin'_mul, LinearMap.add_apply,
            LinearMap.sub_apply, LinearMap.comp_apply] at h0
          simpa [map_neg, sub_eq_add_neg, add_assoc] using h0
        · apply Prod.ext
          · have h0 : Matrix.toLin' (M.J₁₂ * M.B₃) v = 0 := by rw [hj12]; simp
            simpa [Matrix.toLin'_mul] using h0
          · apply Prod.ext
            · have h0 : Matrix.toLin' (M.J₁₃ * M.B₂) v = 0 := by rw [hj13]; simp
              have hneg : -(Matrix.toLin' (M.J₁₃ * M.B₂) v) = 0 := by rw [h0, neg_zero]
              simpa [Matrix.toLin'_mul, map_neg] using hneg
            · have h0 : Matrix.toLin' (M.J₂₃ * M.B₁) v = 0 := by rw [hj23]; simp
              simpa [Matrix.toLin'_mul] using h0
  · apply LinearMap.ext
    intro x
    rcases x with ⟨v₁, v₂, v₃, e₁, e₂, e₃⟩
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, adhmD2, adhmD3, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hm12 : Matrix.toLin' (mu12 M) v₁ = 0 := by rw [h12]; simp
    have hm13 : Matrix.toLin' (mu13 M) v₂ = 0 := by rw [h13]; simp
    have hm23 : Matrix.toLin' (mu23 M) v₃ = 0 := by rw [h23]; simp
    have hbi12 : Matrix.toLin' (M.B₃ * M.I₁₂) e₃ = 0 := by rw [hi12]; simp
    have hbi13 : Matrix.toLin' (M.B₂ * M.I₁₃) e₂ = 0 := by rw [hi13]; simp
    have hbi23 : Matrix.toLin' (M.B₁ * M.I₂₃) e₁ = 0 := by rw [hi23]; simp
    simp only [mu12, mu13, mu23, matComm, map_add, map_sub, Matrix.toLin'_mul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.comp_apply] at hm12 hm13 hm23 hbi12 hbi13 hbi23
    have hsum :
        (Matrix.toLin' M.B₁ (Matrix.toLin' M.B₂ v₁) - Matrix.toLin' M.B₂ (Matrix.toLin' M.B₁ v₁) +
          Matrix.toLin' M.I₁₂ (Matrix.toLin' M.J₁₂ v₁)) +
        (Matrix.toLin' M.B₁ (Matrix.toLin' M.B₃ v₂) - Matrix.toLin' M.B₃ (Matrix.toLin' M.B₁ v₂) +
          Matrix.toLin' M.I₁₃ (Matrix.toLin' M.J₁₃ v₂)) +
        (Matrix.toLin' M.B₂ (Matrix.toLin' M.B₃ v₃) - Matrix.toLin' M.B₃ (Matrix.toLin' M.B₂ v₃) +
          Matrix.toLin' M.I₂₃ (Matrix.toLin' M.J₂₃ v₃)) +
        Matrix.toLin' M.B₁ (Matrix.toLin' M.I₂₃ e₁) +
        Matrix.toLin' M.B₂ (Matrix.toLin' M.I₁₃ e₂) +
        Matrix.toLin' M.B₃ (Matrix.toLin' M.I₁₂ e₃) = 0 := by
      rw [hm12, hm13, hm23, hbi23, hbi13, hbi12]
      simp
    simpa [map_add, map_sub, map_neg, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsum

theorem prove_claim_6 : claim_6 := by
  intro n r₁ r₂ r₃ M hst3
  rw [← LinearMap.range_eq_top]
  let R := LinearMap.range (adhmD3 M)
  have hinv : ∀ A ∈ ({Matrix.toLin' M.B₁, Matrix.toLin' M.B₂, Matrix.toLin' M.B₃} : Set _),
      ∀ v ∈ R, A v ∈ R := by
    intro A hA v _
    rcases hA with rfl | rfl | rfl
    · exact ⟨(v, 0, 0, 0, 0, 0), by simp [adhmD3]⟩
    · exact ⟨(0, v, 0, 0, 0, 0), by simp [adhmD3]⟩
    · exact ⟨(0, 0, v, 0, 0, 0), by simp [adhmD3]⟩
  have h12 : LinearMap.range (Matrix.toLin' M.I₁₂) ≤ R := by
    rintro v ⟨e, rfl⟩; exact ⟨(0, 0, 0, e, 0, 0), by simp [adhmD3]⟩
  have h13 : LinearMap.range (Matrix.toLin' M.I₁₃) ≤ R := by
    rintro v ⟨e, rfl⟩; exact ⟨(0, 0, 0, 0, e, 0), by simp [adhmD3]⟩
  have h23 : LinearMap.range (Matrix.toLin' M.I₂₃) ≤ R := by
    rintro v ⟨e, rfl⟩; exact ⟨(0, 0, 0, 0, 0, e), by simp [adhmD3]⟩
  have hle : polySpan {Matrix.toLin' M.B₁, Matrix.toLin' M.B₂, Matrix.toLin' M.B₃} (Matrix.toLin' M.I₁₂) ⊔
      polySpan {Matrix.toLin' M.B₁, Matrix.toLin' M.B₂, Matrix.toLin' M.B₃} (Matrix.toLin' M.I₁₃) ⊔
      polySpan {Matrix.toLin' M.B₁, Matrix.toLin' M.B₂, Matrix.toLin' M.B₃} (Matrix.toLin' M.I₂₃) ≤ R :=
    sup_le (sup_le (polySpan_le_iff _ _ R ⟨h12, hinv⟩) (polySpan_le_iff _ _ R ⟨h13, hinv⟩))
      (polySpan_le_iff _ _ R ⟨h23, hinv⟩)
  rw [hst3] at hle
  exact top_unique hle

end Audit.A3065
