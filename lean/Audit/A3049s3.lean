import Mathlib

set_option autoImplicit false

namespace Audit.A3049s3

def applyFT {k H : Type*} [Field k] [Ring H] [Algebra k H]
    (f : H →ₗ[k] k) (t : H) : TensorProduct k H H →ₗ[k] H :=
  TensorProduct.lift (f.smulRight (Algebra.lmul k H t))

def flipT {k H : Type*} [Field k] [Ring H] [Algebra k H]
    (x : TensorProduct k H H) : TensorProduct k H H :=
  TensorProduct.comm k H H x

def emb12 {k H : Type*} [Field k] [Ring H] [Algebra k H] :
    TensorProduct k H H →ₗ[k] TensorProduct k H (TensorProduct k H H) :=
  TensorProduct.map LinearMap.id ((TensorProduct.mk k H H).flip (1 : H))

def emb13 {k H : Type*} [Field k] [Ring H] [Algebra k H] :
    TensorProduct k H H →ₗ[k] TensorProduct k H (TensorProduct k H H) :=
  TensorProduct.map LinearMap.id ((TensorProduct.mk k H H) (1 : H))

def emb23 {k H : Type*} [Field k] [Ring H] [Algebra k H] :
    TensorProduct k H H →ₗ[k] TensorProduct k H (TensorProduct k H H) :=
  (TensorProduct.assoc k H H H).toLinearMap.comp
    (TensorProduct.map ((TensorProduct.mk k H H) (1 : H)) LinearMap.id)

def claim_1 : Prop :=
  ∀ {k H : Type*} [Field k] [Ring H] [Algebra k H]
    (Δ : H →ₐ[k] TensorProduct k H H) (ε : H →ₐ[k] k) (S : H →ₗ[k] H)
    (R Rinv : TensorProduct k H H) (th : Hˣ),
    R * Rinv = 1 →
    Rinv * R = 1 →
    (∀ x : H, flipT (Δ x) = Rinv * Δ x * R) →
    (TensorProduct.assoc k H H H).toLinearMap
        (TensorProduct.map Δ.toLinearMap LinearMap.id R) =
      emb23 R * emb13 R →
    TensorProduct.map LinearMap.id Δ.toLinearMap R =
      emb12 R * emb13 R →
    (∀ x : H, (th : H) * x = x * (th : H)) →
    ε (th : H) = 1 →
    S (th : H) = (th : H) →
    Δ (th : H) = (flipT Rinv * Rinv) *
      (TensorProduct.tmul k (th : H) (th : H)) →
    Function.Bijective
      (fun f : H →ₗ[k] k => applyFT f (1 : H) (R * flipT R)) →
    ∀ f : H →ₐ[k] k,
      let Bf : Set H := Set.range (fun h => applyFT f.toLinearMap (1 : H) (Δ h))
      let Kval : H := applyFT f.toLinearMap ((th⁻¹ : Hˣ) : H) (R * flipT R)
      ((1 : H) ∈ Bf ∧
        (∀ a b : H, a ∈ Bf → b ∈ Bf → a * b ∈ Bf) ∧
        (∀ (c : k) (a : H), a ∈ Bf → c • a ∈ Bf) ∧
        (∀ b : H, b ∈ Bf → Δ b ∈ Submodule.span k
          {z : TensorProduct k H H | ∃ b' : H, b' ∈ Bf ∧ ∃ h : H,
            z = TensorProduct.tmul k b' h}) ∧
        IsUnit Kval ∧
        (∀ b : H, b ∈ Bf → Kval * b = b * Kval) ∧
        Δ Kval = (TensorProduct.tmul k Kval (1 : H)) * R *
          (TensorProduct.tmul k (1 : H) Kval) * flipT R)

end Audit.A3049s3
