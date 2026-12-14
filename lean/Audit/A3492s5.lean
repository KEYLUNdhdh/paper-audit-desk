import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3492s5

def IncreasingSeq (T : ℕ) (A : Fin T → ℤ) : Prop :=
  StrictMono A

def NonIncreasingSeq (T : ℕ) (B : Fin T → ℝ) : Prop :=
  ∀ ⦃i j : Fin T⦄, i ≤ j → B j ≤ B i

def ell_1 (T : ℕ) (A : Fin T → ℤ) (B : Fin T → ℝ) : ℝ :=
  ∑ i : Fin T, |(A i : ℝ) - B i|

def ell_2 (T : ℕ) (A : Fin T → ℤ) (B : Fin T → ℝ) : ℝ :=
  ∑ i : Fin T, ((A i : ℝ) - B i) ^ 2

noncomputable def spread (ell : (T : ℕ) → (Fin T → ℤ) → (Fin T → ℝ) → ℝ) (m : ℕ) : ℝ :=
  sInf { (T : ℝ) | 0 < T ∧ ∀ (A : Fin (Nat.floor T) → ℤ) (B : Fin (Nat.floor T) → ℝ),
    IncreasingSeq (Nat.floor T) A → NonIncreasingSeq (Nat.floor T) B →
    m ≤ ell (Nat.floor T) A B }

def claim_1 : Prop :=
  ∀ (m : ℕ) (hm : 0 < m),
    (∀ (S_ell1 : ℝ),
      (S_ell1 = sInf { (T : ℝ) | 0 < T ∧ ∀ (A : Fin (Nat.floor T) → ℤ) (B : Fin (Nat.floor T) → ℝ),
        IncreasingSeq (Nat.floor T) A → NonIncreasingSeq (Nat.floor T) B →
        (m : ℝ) ≤ ell_1 (Nat.floor T) A B }) →
      S_ell1 ≤ Real.sqrt (5 * (m : ℝ))) ∧
    (∀ (S_ell2 : ℝ),
      (S_ell2 = sInf { (T : ℝ) | 0 < T ∧ ∀ (A : Fin (Nat.floor T) → ℤ) (B : Fin (Nat.floor T) → ℝ),
        IncreasingSeq (Nat.floor T) A → NonIncreasingSeq (Nat.floor T) B →
        (m : ℝ) ≤ ell_2 (Nat.floor T) A B }) →
      S_ell2 ≤ (14 * (m : ℝ)) ^ ((1 : ℝ) / 3))

end Audit.A3492s5
