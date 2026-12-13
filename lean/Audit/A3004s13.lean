import Mathlib

set_option autoImplicit false

namespace Audit.A3004s13

def MonoDown (k : ℕ) (a : Fin k → ℤ) : Prop :=
  ∀ i j : Fin k, i ≤ j → a j ≤ a i
def OverMagog (k : ℕ) (n : ℤ) (a : Fin k → ℤ) : Prop :=
  1 ≤ k ∧ (k : ℤ) ≤ n ∧
    (∀ i : Fin k, i.val = 0 → -1 ≤ n - a i) ∧
    (∀ i j : Fin k, j.val = i.val + 1 → -1 ≤ a i - a j) ∧
    (∀ i : Fin k, i.val + 1 = k → 0 ≤ a i)
def MonoRange (k : ℕ) (n : ℤ) (a : Fin k → ℤ) : Prop :=
  (∀ i : Fin k, i.val = 0 → a i ≤ n) ∧ MonoDown k a ∧
    (∀ i : Fin k, i.val + 1 = k → 1 ≤ a i)
def ShiftOp (k : ℕ) (X : ∀ k : ℕ, ℤ → (Fin k → ℤ) → ℤ) (n : ℤ) (a : Fin k → ℤ) : ℤ :=
  ∑ S ∈ Finset.univ.powerset,
    (-1 : ℤ) ^ S.card * X k n (fun i => if i ∈ S then a i - 1 else a i)
def TailVec {k : ℕ} (a : Fin k → ℤ) : Fin (k - 1) → ℤ :=
  fun j => a ⟨j.val + 1, by have h := j.isLt; omega⟩
def SatX (X : ∀ k : ℕ, ℤ → (Fin k → ℤ) → ℤ) : Prop :=
  (∀ (k : ℕ) (n : ℤ) (a : Fin k → ℤ), 1 ≤ k → (k : ℤ) < n → MonoRange k n a →
    ShiftOp k X n a = X k (n - 1) a) ∧
  (∀ (k : ℕ) (n : ℤ) (a : Fin k → ℤ), OverMagog k n a →
    ∀ i j : Fin k, j.val = i.val + 1 → a i - a j = -1 → X k n a = 0) ∧
  (∀ (k : ℕ) (n : ℤ) (a : Fin k → ℤ), OverMagog k n a →
    ∀ i : Fin k, i.val + 1 = k → a i = 0 → X k n a = 0) ∧
  (∀ (k : ℕ) (n : ℤ) (a : Fin k → ℤ), OverMagog k n a →
    ∀ i : Fin k, i.val = 0 → a i = n + 1 → X k n a = 0) ∧
  (∀ (k : ℕ) (n : ℤ) (a : Fin k → ℤ), 1 ≤ k → OverMagog k n a → n = (k : ℤ) →
    ∀ i : Fin k, i.val + 1 = k →
      X k n a = X (k - 1) n (TailVec a) * (if a i = 1 then 1 else 0)) ∧
  (∀ a : Fin 1 → ℤ, OverMagog 1 1 a →
    X 1 1 a = if a 0 = 1 then 1 else 0)
def claim_1 : Prop :=
  ∃ X : ∀ k : ℕ, ℤ → (Fin k → ℤ) → ℤ, SatX X ∧
    ∀ Y : ∀ k : ℕ, ℤ → (Fin k → ℤ) → ℤ, SatX Y →
      ∀ (k : ℕ) (n : ℤ) (a : Fin k → ℤ), 1 ≤ k → OverMagog k n a → X k n a = Y k n a

end Audit.A3004s13
