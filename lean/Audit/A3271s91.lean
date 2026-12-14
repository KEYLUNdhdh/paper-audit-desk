import Mathlib

set_option autoImplicit false

namespace Audit.A3271s91

def mydot {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ i, a i * b i
noncomputable def Chat {n m : ℕ} (x : Fin m → Fin n → ℝ) (y mu u : Fin n → ℝ)
    (hm : (Finset.univ : Finset (Fin m)).Nonempty) (γ : ℝ) : ℝ :=
  Finset.sup' Finset.univ hm (fun j => |mydot (x j) (y - mu - γ • u)|)
def claim_1 : Prop :=
  ∀ (n m : ℕ) (hm : (Finset.univ : Finset (Fin m)).Nonempty)
    (x : Fin m → Fin n → ℝ) (y mu uL uS : Fin n → ℝ)
    (Ahat Bhat : Finset (Fin m)) (hA : Ahat.Nonempty) (hB : Bhat.Nonempty)
    (AhatC BhatC : ℝ),
    Bhat ⊆ Ahat →
    Ahat = Finset.univ.filter (fun j => |mydot (x j) (y - mu)| = Chat x y mu uL hm 0) →
    (∀ j ∈ Ahat, mydot (x j) uL = AhatC) →
    (∀ j ∈ Bhat, mydot (x j) uS = BhatC) →
    BhatC ≠ 0 → deriv (Chat x y mu uS hm) 0 ≠ 0 →
    (∀ v : Fin n → ℝ, Finset.inf' Ahat hA (fun j => |mydot (x j) v|) ≤ BhatC) ∧
    Finset.inf' Ahat hA (fun j => |mydot (x j) uS|) = BhatC ∧
    deriv (Chat x y mu uL hm) 0 / deriv (Chat x y mu uS hm) 0 = AhatC / BhatC

end Audit.A3271s91
