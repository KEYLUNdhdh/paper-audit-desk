import Mathlib

set_option autoImplicit false

namespace Audit.A2920s7

def reps2 (a b n : ℕ) : ℕ :=
  (Finset.filter (fun xy : ℕ × ℕ => a * xy.1 + b * xy.2 = n)
    ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).card

def reps3 (a b c n : ℕ) : ℕ :=
  (Finset.filter (fun xyz : ℕ × ℕ × ℕ => a * xyz.1 + b * xyz.2.1 + c * xyz.2.2 = n)
    ((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))))).card

noncomputable def gp2 (p a b : ℕ) : ℕ :=
  sSup {n : ℕ | reps2 a b n ≤ p}

noncomputable def gp3 (p a b c : ℕ) : ℕ :=
  sSup {n : ℕ | reps3 a b c n ≤ p}

def claim_1 : Prop :=
  ∀ i k p h : ℕ, 3 ≤ i → 3 ≤ k →
    ((p = 3 ∧ h = 4) ∨ (p = 4 ∧ h = 4) ∨ (p = 5 ∧ h = 5) ∨ (p = 6 ∧ h = 5) ∨
    (p = 7 ∧ h = 5) ∨ (p = 8 ∧ h = 5) ∨ (p = 9 ∧ h = 6) ∨ (p = 10 ∧ h = 6) ∨
    (p = 11 ∧ h = 6) ∨ (p = 12 ∧ h = 6) ∨ (p = 13 ∧ h = 6) ∨ (p = 14 ∧ h = 6) ∨
    (p = 15 ∧ h = 7) ∨ (p = 16 ∧ h = 7) ∨ (p = 17 ∧ h = 7) ∨ (p = 18 ∧ h = 7) ∨
    (p = 19 ∧ h = 7) ∨ (p = 20 ∧ h = 7) ∨ (p = 21 ∧ h = 7) ∨ (p = 22 ∧ h = 7) ∨
    (p = 23 ∧ h = 7) ∨ (p = 24 ∧ h = 8)) →
    i + h ≤ k →
    gp3 p (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (i + k)) =
      gp2 p (Nat.fib i) (Nat.fib (i + 2))

end Audit.A2920s7
