import Mathlib

set_option autoImplicit false

namespace Audit.A2891s2

noncomputable def detPolyAux (p : ℕ) [Fact p.Prime] (T : Type*) (L : Type*) [CommRing T] [Field L] [Algebra (Padic p) T] [Algebra (Padic p) L] (M : Type*) [AddCommGroup M] [Module L M] [Module (TensorProduct (Padic p) T L) M] [SMulCommClass (TensorProduct (Padic p) T L) L M] [Module.Finite L M] (t : TensorProduct (Padic p) T L) : Polynomial L :=
  let f : M →ₗ[L] M :=
    { toFun := fun m => t • m,
      map_add' := fun m₁ m₂ => smul_add t m₁ m₂,
      map_smul' := fun c m => smul_comm t c m }
  let b := Module.finBasis L M
  let A := LinearMap.toMatrix b b f
  Matrix.det (Matrix.of fun i j => (if i = j then (1 : Polynomial L) else 0) - Polynomial.X * Polynomial.C (A i j))

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : Type*) [CommRing T] [Algebra (Padic p) T]
    (L : Type*) [Field L] [Algebra (Padic p) L] [Module.Finite (Padic p) L]
    (M₁ : Type*) [AddCommGroup M₁] [Module L M₁] [Module (TensorProduct (Padic p) T L) M₁]
      [SMulCommClass (TensorProduct (Padic p) T L) L M₁] [Module.Finite L M₁]
    (M₂ : Type*) [AddCommGroup M₂] [Module L M₂] [Module (TensorProduct (Padic p) T L) M₂]
      [SMulCommClass (TensorProduct (Padic p) T L) L M₂] [Module.Finite L M₂],
    (∀ t : T, detPolyAux p T L M₁ (TensorProduct.mk (Padic p) T L t 1) ∣ detPolyAux p T L M₂ (TensorProduct.mk (Padic p) T L t 1)) →
    ∀ t : TensorProduct (Padic p) T L, detPolyAux p T L M₁ t ∣ detPolyAux p T L M₂ t

end Audit.A2891s2
