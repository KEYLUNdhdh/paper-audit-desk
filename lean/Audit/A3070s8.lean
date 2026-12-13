import Mathlib

set_option autoImplicit false

namespace Audit.A3070s8

def hasTable3 (q r n1 n2 N1 N2 N0 d1 d2 d : ℕ) (eta : ℕ → ℕ → ℕ → ℚ) (freq : ℚ → ℚ) : Prop :=
  freq 0 = 1 ∧
  freq ((n1 : ℚ) * (n2 : ℚ)) = (q : ℚ) - 1 ∧
  (∀ j : ℕ, j < d2 → freq (((q : ℚ) - 1) * (n1 : ℚ) * (n2 : ℚ) / (q : ℚ) - ((q : ℚ) - 1) * (d2 : ℚ) * (n1 : ℚ) / ((q : ℚ) * (N2 : ℚ)) * eta d2 r j) = ((r : ℚ) - 1) / (d2 : ℚ)) ∧
  (∀ j k : ℕ, j < N2 → k < N2 / d2 → freq (((q : ℚ) - 1) * (n1 : ℚ) * (n2 : ℚ) / (q : ℚ) - ((n1 : ℚ) / (q : ℚ)) * Finset.sum (Finset.range (N2 / d2)) (fun i : ℕ => eta N2 r (N0 * i + j) * eta (N2 / d2) q (i + k))) = (d2 : ℚ) * ((q : ℚ) - 1) * ((r : ℚ) - 1) / ((N2 : ℚ) ^ 2)) ∧
  (∀ j : ℕ, j < d1 → freq (((q : ℚ) - 1) * (n1 : ℚ) * (n2 : ℚ) / (q : ℚ) - ((q : ℚ) - 1) * (d1 : ℚ) * (n2 : ℚ) / ((q : ℚ) * (N1 : ℚ)) * eta d1 r j) = ((r : ℚ) - 1) / (d1 : ℚ)) ∧
  (∀ j k : ℕ, j < N1 → k < N1 / d1 → freq (((q : ℚ) - 1) * (n1 : ℚ) * (n2 : ℚ) / (q : ℚ) - ((n2 : ℚ) / (q : ℚ)) * Finset.sum (Finset.range (N1 / d1)) (fun i : ℕ => eta N1 r (N0 * i + j) * eta (N1 / d1) q (i + k))) = (d1 : ℚ) * ((q : ℚ) - 1) * ((r : ℚ) - 1) / ((N1 : ℚ) ^ 2)) ∧
  (∀ j k : ℕ, j < N2 → k < d → freq (((q : ℚ) - 1) * (n1 : ℚ) * (n2 : ℚ) / (q : ℚ) - ((q : ℚ) - 1) * (d : ℚ) * (d2 : ℚ) / ((q : ℚ) * (N1 : ℚ) * (N2 : ℚ)) * Finset.sum (Finset.range (N2 / d2)) (fun i : ℕ => eta N2 r (N0 * i + j) * eta d r (N0 * i + k))) = (((r : ℚ) - 1) ^ 2) / ((d : ℚ) * (N2 : ℚ))) ∧
  (∀ j k l : ℕ, j < N1 → k < N2 → l < N1 * N2 / (d * d2) → freq (((q : ℚ) - 1) * (n1 : ℚ) * (n2 : ℚ) / (q : ℚ) - (1 / (q : ℚ)) * Finset.sum (Finset.range (N2 / d2)) (fun i : ℕ => eta N2 r (N0 * i + k) * Finset.sum (Finset.range (N1 / d)) (fun ip : ℕ => eta N1 r (N0 * (i + (N2 / d2) * ip) + j) * eta (N1 * N2 / (d * d2)) q (i + (N2 / d2) * ip + l)))) = (d : ℚ) * (d2 : ℚ) * ((q : ℚ) - 1) * (((r : ℚ) - 1) ^ 2) / (((N1 : ℚ) ^ 2) * ((N2 : ℚ) ^ 2)))
def claim_1 : Prop :=
  ∀ (p q s m r n1 n2 N1 N2 N0 d1 d2 d : ℕ) (eta : ℕ → ℕ → ℕ → ℚ) (freq : ℚ → ℚ),
    Nat.Prime p → 0 < s → q = p ^ s → 0 < m → r = q ^ m →
    r - 1 = n1 * N1 → r - 1 = n2 * N2 → Nat.Coprime n1 n2 →
    N0 = (r - 1) / (q - 1) → d1 = Nat.gcd N0 N1 → d2 = Nat.gcd N0 N2 →
    d = Nat.gcd (N0 * N2 / d2) N1 →
    hasTable3 q r n1 n2 N1 N2 N0 d1 d2 d eta freq

end Audit.A3070s8
