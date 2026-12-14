import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s16

def claim_1 : Prop :=
  ∀ (Fq : Type*) [Field Fq] [Fintype Fq]
    (Fqn : Type*) [Field Fqn] [Fintype Fqn] [Algebra Fq Fqn]
    (n : ℕ) (hn : 0 < n)
    (hcard : Fintype.card Fqn = Fintype.card Fq ^ n)
    (u : Fq) (hu : u ≠ 0)
    (c : Fq) (hc : c ≠ 1)
    (d : ℕ) (hd : d > 0) (hdv : d ∣ (Fintype.card Fq - 1))
    (φ : Fqn →ₗ[Fq] Fqn)
    (g : Fqn → Fqn),
  let q := Fintype.card Fq
  let qn := Fintype.card Fqn
  let ι := algebraMap Fq Fqn
  let F : Fqn → Fqn := fun x => ι u * φ x + g (x ^ q - x) ^ ((qn - 1) / d)
  let J : Set Fqn := Set.range (fun x : Fqn => x ^ q - x)
  let kerCond : Prop := (LinearMap.ker φ : Set Fqn) ∩ Set.range ι = {0}
  let phiPermJ : Prop := Set.BijOn φ J J
  let isPcN : Prop := ∀ a : Fqn, Function.Bijective (fun x => F (x + a) - ι c * F x)
  let isAPcN : Prop := ∀ a b : Fqn, Set.ncard {x : Fqn | F (x + a) - ι c * F x = b} ≤ 2
  let twoToOne : Prop := Set.ncard ((LinearMap.ker φ : Set Fqn) ∩ Set.range ι) = 2
  (isPcN ↔ (kerCond ∧ phiPermJ)) ∧
  ((∃ m : ℕ, q = 2 ^ m) → twoToOne → phiPermJ → isAPcN)

end Audit.A3475s16
