import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s10

noncomputable def wtOf {p : ℕ} {K : Type} [Field K] [Algebra (ZMod p) K] (Q : K → ZMod p) (b : K) : ℕ :=
  Nat.card {x : K // x ≠ 0 ∧ Q x = 0 ∧ Algebra.trace (ZMod p) K (b * x) ≠ 0}
noncomputable def claim_1 : Prop :=
  ∀ (p m j t : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K],
    Nat.Prime p → Odd p → 0 < m → Fintype.card K = p ^ m → Module.finrank (ZMod p) K = m →
    ∀ (α c : K), α ≠ 0 → (∀ y : K, y ≠ 0 → ∃ i : ℕ, α ^ i = y) → c = α ^ t → t ≤ p ^ m - 2 →
    1 ≤ j → j ≤ m →
    ¬ (((p ^ Nat.gcd (2 * j) m - 1 : ℕ) : ℤ) ∣ (((p ^ m - 1) / 2 : ℕ) : ℤ) - (t : ℤ) * ((p : ℤ) ^ j - 1)) →
    let Q : K → ZMod p := fun x => Algebra.trace (ZMod p) K (c * x ^ (p ^ j + 1))
    (Odd m →
      Nat.card {x : K // x ≠ 0 ∧ Q x = 0} = p ^ (m - 1) - 1 ∧
      Function.Injective (fun b : K => fun x : {x : K // x ≠ 0 ∧ Q x = 0} => Algebra.trace (ZMod p) K (b * x.1)) ∧
      (∀ b : K, (wtOf Q b : ℤ) = 0 ∨ (wtOf Q b : ℤ) = (p - 1 : ℤ) * ((p : ℤ) ^ (m - 2) - (p : ℤ) ^ ((m - 3) / 2)) ∨ (wtOf Q b : ℤ) = (p - 1 : ℤ) * (p : ℤ) ^ (m - 2) ∨ (wtOf Q b : ℤ) = (p - 1 : ℤ) * ((p : ℤ) ^ (m - 2) + (p : ℤ) ^ ((m - 3) / 2))) ∧
      (Nat.card {b : K // (wtOf Q b : ℤ) = (p - 1 : ℤ) * ((p : ℤ) ^ (m - 2) - (p : ℤ) ^ ((m - 3) / 2))} : ℤ) = (((p - 1) / 2 * (p ^ (m - 1) + p ^ ((m - 1) / 2))) : ℤ) ∧
      (Nat.card {b : K // (wtOf Q b : ℤ) = (p - 1 : ℤ) * (p : ℤ) ^ (m - 2)} : ℤ) = ((p ^ (m - 1) - 1 : ℕ) : ℤ) ∧
      (Nat.card {b : K // (wtOf Q b : ℤ) = (p - 1 : ℤ) * ((p : ℤ) ^ (m - 2) + (p : ℤ) ^ ((m - 3) / 2))} : ℤ) = (((p - 1) / 2 * (p ^ (m - 1) - p ^ ((m - 1) / 2))) : ℤ)) ∧
    (Even m → ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      (Nat.card {x : K // x ≠ 0 ∧ Q x = 0} : ℤ) = (p : ℤ) ^ (m - 1) + ε * (p - 1 : ℤ) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧
      Function.Injective (fun b : K => fun x : {x : K // x ≠ 0 ∧ Q x = 0} => Algebra.trace (ZMod p) K (b * x.1)) ∧
      (∀ b : K, (wtOf Q b : ℤ) = 0 ∨ (wtOf Q b : ℤ) = (p - 1 : ℤ) * (p : ℤ) ^ (m - 2) ∨ (wtOf Q b : ℤ) = (p - 1 : ℤ) * ((p : ℤ) ^ (m - 2) + ε * (p : ℤ) ^ ((m - 2) / 2))) ∧
      (Nat.card {b : K // (wtOf Q b : ℤ) = (p - 1 : ℤ) * (p : ℤ) ^ (m - 2)} : ℤ) = (p : ℤ) ^ (m - 1) + ε * (p - 1 : ℤ) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧
      (Nat.card {b : K // (wtOf Q b : ℤ) = (p - 1 : ℤ) * ((p : ℤ) ^ (m - 2) + ε * (p : ℤ) ^ ((m - 2) / 2))} : ℤ) = (p - 1 : ℤ) * ((p : ℤ) ^ (m - 1) - ε * (p : ℤ) ^ ((m - 2) / 2)))

end Audit.A3140s10
