import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s24

def InOverlineLand (k n : ℕ) (a : ℕ → ℤ) : Prop :=
  k ≥ 1 ∧ n ≥ k ∧ (n : ℤ) - a 1 ≥ -1 ∧ (∀ i : ℕ, 1 ≤ i → i < k → a i - a (i + 1) ≥ -1) ∧ a k ≥ 0
def IsMagog (k n : ℕ) (c : ℕ → ℕ → ℕ) : Prop :=
  (∀ i j : ℕ, 1 ≤ i → i ≤ k → 1 ≤ j → j + i ≤ n + 1 → 1 ≤ c i j ∧ c i j ≤ j ∧ (j + 1 + i ≤ n + 1 → c i j ≤ c i (j + 1)) ∧ (i < k → j + (i + 1) ≤ n + 1 → c (i + 1) j ≤ c i j)) ∧ ∀ i j : ℕ, ¬(1 ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ j + i ≤ n + 1) → c i j = 0
noncomputable def Bk (k n : ℕ) (a : ℕ → ℤ) : ℕ :=
  Nat.card { c : ℕ → ℕ → ℕ // IsMagog k n c ∧ ∀ i : ℕ, 1 ≤ i → i ≤ k → (c i (n + 1 - i) : ℤ) = a i }
def deltaZ (x y : ℤ) : ℤ :=
  if x = y then 1 else 0
def claim_1 : Prop :=
  ∀ k : ℕ, k ≥ 1 →
    (∀ n : ℕ, ∀ a : ℕ → ℤ, n > k → n ≥ k ∧ (∀ i : ℕ, 1 ≤ i → i ≤ k → 1 ≤ a i ∧ a i ≤ (n : ℤ) ∧ (i < k → a (i + 1) ≤ a i)) →
      (∑ S ∈ Finset.powerset (Finset.Icc 1 k), (-1 : ℤ) ^ S.card * (Bk k n (fun i : ℕ => if i ∈ S then a i - 1 else a i) : ℤ)) = (Bk k (n - 1) a : ℤ)) ∧
    (∀ n : ℕ, ∀ a : ℕ → ℤ, InOverlineLand k n a → (∀ i : ℕ, 1 ≤ i → i < k → a i - a (i + 1) = -1 → Bk k n a = 0)) ∧
    (∀ n : ℕ, ∀ a : ℕ → ℤ, InOverlineLand k n a → a k = 0 → Bk k n a = 0) ∧
    (∀ n : ℕ, ∀ a : ℕ → ℤ, InOverlineLand k n a → a 1 = (n : ℤ) + 1 → Bk k n a = 0) ∧
    (∀ a : ℕ → ℤ, InOverlineLand k k a → (Bk k k a : ℤ) = (Bk (k - 1) k a : ℤ) * deltaZ (a k) 1) ∧
    (∀ a : ℕ → ℤ, InOverlineLand 1 1 a → (Bk 1 1 a : ℤ) = deltaZ (a 1) 1)

end Audit.A3004s24
