import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s71

noncomputable def Wgen (r n α : ℕ) (ζ : ℂ) : ℂ :=
  iteratedDeriv n (fun t : ℂ => ((r : ℂ) / ∑ j ∈ Finset.range r, Complex.exp ((ζ ^ j) * t)) ^ α) 0

def claim_1 : Prop :=
  ∀ r α n : ℕ, ∀ ζ : ℂ, 0 < r → 0 < α → IsPrimitiveRoot ζ r →
    Wgen r n α ζ =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℂ) / (r : ℂ)) ^ k *
        (((α + k - 1).choose k : ℕ) : ℂ) *
        (∑ i ∈ Finset.univ.filter (fun i : Fin r → Fin (k + 1) => ∑ j : Fin r, (i j).val = k),
          ((Nat.factorial k : ℂ) / ∏ j : Fin r, (Nat.factorial (i j).val : ℂ)) *
          (∑ j : Fin r, (ζ ^ (j : ℕ)) * ((i j).val : ℂ)) ^ n) *
        (∑ l ∈ Finset.range (n - k + 1), (((α + k + l - 1).choose l : ℕ) : ℂ))

end Audit.A3306s71
