import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s18

open Finset
def gogBar (k : ℕ) (n : ℤ) (a : ℕ → ℤ) : Prop :=
  (k : ℤ) ≤ n ∧ -1 ≤ n - a 0 ∧
    (∀ i : ℕ, i + 1 < k → a (i + 1) ≤ a i) ∧
    (∀ i : ℕ, i < k → (k : ℤ) - 1 - (i : ℤ) ≤ a i) ∧
    (a 0 = n + 1 → a 1 ≤ n) ∧ (n = (k : ℤ) → a 0 = n → a 1 < (k : ℤ))
def gogLand (k : ℕ) (n : ℤ) (a : ℕ → ℤ) : Prop :=
  (k : ℤ) ≤ n ∧ a 0 ≤ n ∧
    (∀ i : ℕ, i + 1 < k → a (i + 1) ≤ a i) ∧
    (∀ i : ℕ, i < k → 1 ≤ a i) ∧
    ∀ i : ℕ, i < k → (k : ℤ) - (i : ℤ) ≤ a i
def pdeSet (k : ℕ) (a : ℕ → ℤ) : Finset ℕ :=
  (Finset.range k).filter
    (fun i => 0 < a i - (if i + 1 < k then a (i + 1) else 0))
def shiftedA (k : ℕ) (a : ℕ → ℤ) : ℕ → ℤ :=
  fun i => if i = 0 then a 0 else min (a (i - 1) - 1) (a i)
def pdeGog (Y : ℕ → ℤ → (ℕ → ℤ) → ℤ) : Prop :=
  ∀ (k : ℕ) (n : ℤ) (a : ℕ → ℤ), n > (k : ℤ) → gogLand k n a →
    (∑ s ∈ (pdeSet k a).powerset,
      (-1 : ℤ) ^ s.card * Y k n (fun i => a i - if i ∈ s then 1 else 0)) =
      Y k (n - 1) (shiftedA k a)
def boundsGog (Y : ℕ → ℤ → (ℕ → ℤ) → ℤ) : Prop :=
  (∀ (k : ℕ) (n : ℤ) (a : ℕ → ℤ) (i : ℕ), gogBar k n a → i < k →
      a i = (k : ℤ) - 1 - (i : ℤ) → Y k n a = 0) ∧
  (∀ (k : ℕ) (n : ℤ) (a : ℕ → ℤ), gogBar k n (Function.update a 0 (n + 1)) →
      Y k n (Function.update a 0 (n + 1)) = 0) ∧
  (∀ (k : ℕ) (a : ℕ → ℤ), Y k (k : ℤ) (Function.update a 0 (k : ℤ)) =
      Y (k - 1) (k : ℤ) a) ∧
  Y 1 1 (fun _ => 1) = 1
def claim_1 : Prop :=
  ∃! Y : ℕ → ℤ → (ℕ → ℤ) → ℤ, pdeGog Y ∧ boundsGog Y

end Audit.A3004s18
