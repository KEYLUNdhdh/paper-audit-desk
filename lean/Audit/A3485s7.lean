import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s7

noncomputable def addExp (n : ℕ) (w : ℤ) (b : ℕ) : ℂ :=
  Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (w : ℂ) * (b : ℂ) / (n : ℂ))

def gcdNatFin : (k : ℕ) → (Fin k → ℕ) → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, f, acc => gcdNatFin k (fun i => f i.succ) (Nat.gcd acc (f 0))

def gcdMain : (m k : ℕ) → (Fin m → ℤ) → (Fin k → ℕ) → ℕ → ℕ
  | 0, k, _, b, acc => gcdNatFin k b acc
  | m + 1, k, f, b, acc => gcdMain m k (fun i => f i.succ) b (Nat.gcd acc (f 0).natAbs)

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
  ∀ (F : ℕ → ℂ) (m k : ℕ) (s : Fin m → ℤ) (w : Fin k → ℤ),
  ∀ (χs : Fin m → MulChar (ZMod n) ℂ) (d : Fin m → ℕ),
    (∀ j, d j ∣ n) →
    (∃ j, 1 < Nat.gcd (s j).natAbs (d j)) →
    (∑ a : Fin m → Fin n, ∑ b : Fin k → Fin n,
      F (gcdMain m k (fun j => ((a j).val : ℤ) + 1 - s j) (fun ℓ => (b ℓ).val + 1) n) *
        (∏ j, χs j ((((a j).val + 1 : ℕ)) : ZMod n)) *
        (∏ ℓ, addExp n (w ℓ) ((b ℓ).val + 1))) = 0

end Audit.A3485s7
