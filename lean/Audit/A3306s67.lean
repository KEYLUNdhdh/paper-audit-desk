import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s67

noncomputable def IsPrimitiveRootOfUnity (r : Nat) (ζ : ℂ) : Prop :=
  ζ ^ r = 1 ∧ ∀ d : Nat, 0 < d → d < r → ζ ^ d ≠ 1

noncomputable def compositions (r k : Nat) : Finset (Fin r → Fin (k + 1)) :=
  Finset.univ.filter fun f => ∑ x : Fin r, (f x).val = k

noncomputable def lehmerEulerOrderOne (r n : Nat) (ζ : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    ((-1 : ℂ) / r) ^ k *
      ((n + 1).choose (n - k) : ℂ) *
      ∑ f ∈ compositions r k,
        (k.factorial : ℂ) / (∏ x : Fin r, (f x).val.factorial) *
          (∑ j : Fin r, ζ ^ (j.val : Nat) * (f j).val) ^ n

def claim_1 : Prop :=
  ∀ (r n : Nat) (ζ : ℂ),
    0 < r →
    IsPrimitiveRootOfUnity r ζ →
    lehmerEulerOrderOne r n ζ =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℂ) / r) ^ k *
          ((n + 1).choose (n - k) : ℂ) *
          ∑ f ∈ compositions r k,
            (k.factorial : ℂ) / (∏ x : Fin r, (f x).val.factorial) *
              (∑ j : Fin r, ζ ^ (j.val : Nat) * (f j).val) ^ n

end Audit.A3306s67
