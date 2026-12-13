import Mathlib

set_option autoImplicit false

namespace Audit.A3004s18

def MonoDown (k : ℕ) (a : Fin k → ℤ) : Prop :=
  ∀ i j : Fin k, i ≤ j → a j ≤ a i
def LandGog (k : ℕ) (n : ℤ) (a : Fin k → ℤ) : Prop :=
  (k : ℤ) ≤ n ∧ MonoDown k a ∧
    (∀ i : Fin k, i.val = 0 → a i ≤ n) ∧
    (∀ i : Fin k, i.val + 1 = k → 1 ≤ a i) ∧
    (∀ i : Fin k, (k : ℤ) - (i.val : ℤ) ≤ a i)
def OverGog (k : ℕ) (n : ℤ) (a : Fin k → ℤ) : Prop :=
  (k : ℤ) ≤ n ∧
    (∀ i : Fin k, i.val = 0 → -1 ≤ n - a i) ∧
    MonoDown k a ∧
    (∀ i : Fin k, (k : ℤ) - 1 - (i.val : ℤ) ≤ a i) ∧
    (∀ i j : Fin k, i.val = 0 → a i = n + 1 → j.val = 1 → a j ≤ n) ∧
    (∀ i j : Fin k, n = (k : ℤ) → i.val = 0 → a i = n → j.val = 1 → a j < (k : ℤ))
def NextVal (k : ℕ) (a : Fin k → ℤ) (i : Fin k) : ℤ :=
  if h : i.val + 1 < k then a ⟨i.val + 1, h⟩ else 0
def RhsVec (k : ℕ) (a : Fin k → ℤ) : Fin k → ℤ :=
  fun i => if h : i.val = 0 then a i
    else min (a ⟨i.val - 1, by have hi := i.isLt; omega⟩ - 1) (a i)
def ShiftOpY (k : ℕ) (Y : ∀ k : ℕ, ℤ → (Fin k → ℤ) → ℤ) (n : ℤ) (a : Fin k → ℤ) : ℤ :=
  ∑ S ∈ (Finset.univ.filter (fun i : Fin k => 0 < a i - NextVal k a i)).powerset,
    (-1 : ℤ) ^ S.card * Y k n (fun i => if i ∈ S then a i - 1 else a i)
def TailVec {k : ℕ} (a : Fin k → ℤ) : Fin (k - 1) → ℤ :=
  fun j => a ⟨j.val + 1, by have h := j.isLt; omega⟩
def SatY (Y : ∀ k : ℕ, ℤ → (Fin k → ℤ) → ℤ) : Prop :=
  (∀ (k : ℕ) (n : ℤ) (a : Fin k → ℤ), 1 ≤ k → (k : ℤ) < n → LandGog k n a →
    ShiftOpY k Y n a = Y k (n - 1) (RhsVec k a)) ∧
  (∀ (k : ℕ) (n : ℤ) (a : Fin k → ℤ), OverGog k n a →
    ∀ i : Fin k, a i = (k : ℤ) - ((i.val : ℤ) + 1) → Y k n a = 0) ∧
  (∀ (k : ℕ) (n : ℤ) (a : Fin k → ℤ), OverGog k n a →
    ∀ i : Fin k, i.val = 0 → a i = n + 1 → Y k n a = 0) ∧
  (∀ (k : ℕ) (n : ℤ) (a : Fin k → ℤ), 1 ≤ k → OverGog k n a → n = (k : ℤ) →
    ∀ i : Fin k, i.val = 0 → a i = (k : ℤ) → Y k n a = Y (k - 1) n (TailVec a)) ∧
  (∀ a : Fin 1 → ℤ, a 0 = 1 → Y 1 1 a = 1)
def claim_1 : Prop :=
  ∃ Y : ∀ k : ℕ, ℤ → (Fin k → ℤ) → ℤ, SatY Y ∧
    ∀ Z : ∀ k : ℕ, ℤ → (Fin k → ℤ) → ℤ, SatY Z →
      ∀ (k : ℕ) (n : ℤ) (a : Fin k → ℤ), 1 ≤ k → OverGog k n a → Y k n a = Z k n a

end Audit.A3004s18
