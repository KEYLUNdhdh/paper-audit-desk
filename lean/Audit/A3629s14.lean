import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s14

def rowSum (n : ℕ) (Q : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, Q i j
def isSymm (n : ℕ) (Q : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, i < n → j < n → Q i j = Q j i
def isIrred (n : ℕ) (Q : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, i < n → j < n → Relation.ReflTransGen (fun a b => a < n ∧ b < n ∧ a ≠ b ∧ Q a b ≠ 0) i j
def isLoopy (n : ℕ) (Q : ℕ → ℕ → ℝ) : Prop :=
  isSymm n Q ∧ (∀ i j, i < n → j < n → i ≠ j → Q i j ≤ 0) ∧ (∀ i, i < n → 0 ≤ rowSum n Q i) ∧ (∀ i j, i < n → j < n → j ≠ i → - Q i j ≤ Q i i)
def effOf (M : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  M i i + M j j - 2 * M i j
def vecAt (t a : ℕ) : ℝ :=
  if a = t then 1 else 0
def quadForm (M : ℕ → ℕ → ℝ) (k l s t : ℕ) : ℝ :=
  M k s - M k t - M l s + M l t
def claim_1 : Prop :=
  ∀ n m p q : ℕ, ∀ Q Qr Qac invInt Qdag R Qt Qrt invTilde QdagTilde Rt W : ℕ → ℕ → ℝ, ∀ Δ : ℝ,
    2 ≤ m → m < n → p < n - m → q < n - m → p ≠ q →
    isSymm n Q → isIrred n Q → isLoopy n Q →
    (∀ k l, m ≤ k → k < n → m ≤ l → l < n → (∑ t ∈ Finset.Ico m n, Q k t * invInt t l) = (if k = l then 1 else 0) ∧ (∑ t ∈ Finset.Ico m n, invInt k t * Q t l) = (if k = l then 1 else 0)) →
    (∀ i j, i < m → j < m → Qr i j = Q i j - ∑ k ∈ Finset.Ico m n, ∑ l ∈ Finset.Ico m n, Q i k * invInt k l * Q l j) →
    (∀ i c, i < m → m ≤ c → c < n → Qac i c = - ∑ l ∈ Finset.Ico m n, Q i l * invInt l c) →
    (∀ a b, W a b = Δ * (vecAt (m + p) a - vecAt (m + q) a) * (vecAt (m + p) b - vecAt (m + q) b)) →
    (∀ a b, Qt a b = Q a b + W a b) →
    isSymm n Qt → isIrred n Qt → isLoopy n Qt →
    (∀ k l, m ≤ k → k < n → m ≤ l → l < n → (∑ t ∈ Finset.Ico m n, Qt k t * invTilde t l) = (if k = l then 1 else 0) ∧ (∑ t ∈ Finset.Ico m n, invTilde k t * Qt t l) = (if k = l then 1 else 0)) →
    (∀ i j, i < m → j < m → Qrt i j = Qt i j - ∑ k ∈ Finset.Ico m n, ∑ l ∈ Finset.Ico m n, Qt i k * invTilde k l * Qt l j) →
    (∀ i j, i < n → j < n → R i j = effOf Qdag i j) →
    (∀ i j, i < n → j < n → Rt i j = effOf QdagTilde i j) →
    ( ∀ a b, a < m → b < m →
        Qrt a b = Qr a b + (Δ * (∑ c ∈ Finset.Ico m n, Qac a c * (vecAt (m + p) c - vecAt (m + q) c)) * (∑ c ∈ Finset.Ico m n, Qac b c * (vecAt (m + p) c - vecAt (m + q) c))) / (1 + Δ * (invInt (m + p) (m + p) + invInt (m + q) (m + q) - 2 * invInt (m + p) (m + q))) ) ∧
    (0 ≤ invInt (m + p) (m + p) + invInt (m + q) (m + q) - 2 * invInt (m + p) (m + q)) ∧
    ( ∀ k l, k < n → l < n →
        Rt k l = R k l - (Δ / (1 + Δ * R (m + p) (q + m))) * (quadForm Qdag k l (m + p) (m + q)) ^ 2 ∧
        (0 < Δ → Rt k l ≤ R k l) ∧ (Δ < 0 → R k l ≤ Rt k l))

end Audit.A3629s14
