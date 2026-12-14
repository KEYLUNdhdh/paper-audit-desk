import Mathlib

set_option autoImplicit false

namespace Audit.A3348s104

noncomputable def genChoose (x : ℚ) (k : ℕ) : ℚ :=
  (∏ i ∈ Finset.range k, (x - (i : ℚ))) / (Nat.factorial k : ℚ)
noncomputable def R1fun (p q k : ℕ) : ℚ :=
  -(-1 : ℚ) ^ (k / p) * genChoose ((q : ℚ) / (p : ℚ) - 1) (k / p)
noncomputable def Sfun (F : Type) [Field F] [DecidableEq F] (p q : ℕ) (k : ℤ) (b : F) : ℚ :=
  if b ∈ (Finset.range p).image (fun n : ℕ => (n : F)) then
    ∑ i ∈ (Finset.range (Int.toNat k + 1)).filter (fun i : ℕ => (i : F) = b), R1fun p q i
  else 0
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q : ℕ),
    Nat.Prime p → CharP F p → Fintype.card F = q →
    (∀ (k : ℤ) (b : F), b ∉ (Finset.range p).image (fun n : ℕ => (n : F)) →
      Sfun F p q k b = 0) ∧
    (∀ (k : ℤ) (b : F),
      (∀ m n : ℕ, m < p → n < p → (m : F) * b + (n : F) * (1 : F) = 0 → m = 0 ∧ n = 0) →
      Sfun F p q k ((k : F) - b) = 0)

end Audit.A3348s104
