import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s17

noncomputable def IsLine (F : Type) [Field F] (l : Set (F × F)) : Prop :=
  ∃ a b c : F, (a ≠ 0 ∨ b ≠ 0) ∧ l = {q : F × F | a * q.1 + b * q.2 = c}

noncomputable def incidences (F : Type) (P : Set (F × F)) (L : Set (Set (F × F))) : ℕ :=
  Set.ncard {pq : (F × F) × Set (F × F) | pq.1 ∈ P ∧ pq.2 ∈ L ∧ pq.1 ∈ pq.2}

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (P : Set (F × F)) (L : Set (Set (F × F))) (m n : ℕ),
    P.Finite → L.Finite → (∀ l ∈ L, IsLine F l) → P.ncard = m → L.ncard = n →
    (n : ℝ) ^ (4 / 11 : ℝ) < (m : ℝ) → (m : ℝ) < (n : ℝ) ^ (7 / 8 : ℝ) →
    (incidences F P L : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) ∧
    (m : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) ≤
      2 * (m : ℝ) ^ (11 / 15 : ℝ) * (n : ℝ) ^ (11 / 15 : ℝ)

end Audit.A3254s17
