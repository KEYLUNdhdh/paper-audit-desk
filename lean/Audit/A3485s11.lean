import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s11

noncomputable def addExp (n : ℕ) (w : ℤ) (b : ℕ) : ℂ :=
  Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (w : ℂ) * (b : ℂ) / (n : ℂ))

def gcdNatFin : (k : ℕ) → (Fin k → ℕ) → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, f, acc => gcdNatFin k (fun i => f i.succ) (Nat.gcd acc (f 0))

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
  ∀ (χ : MulChar (ZMod n) ℂ) (d : ℕ), d ∣ n →
  ∀ (k : ℕ) (w : Fin k → ℤ), (∀ ℓ, w ℓ = 0) →
    (∑ a : Fin n, ∑ b : Fin k → Fin n,
      ((gcdNatFin k (fun ℓ => (b ℓ).val + 1) (Nat.gcd ((a.val + 1) - 1) n) : ℕ) : ℂ) *
        χ (((a.val + 1 : ℕ) : ZMod n)) *
        ∏ ℓ, addExp n (w ℓ) ((b ℓ).val + 1)) =
    ((Nat.totient n : ℕ) : ℂ) * ∑ e ∈ (n / d).divisors, ((e : ℕ) : ℂ) ^ k

end Audit.A3485s11
