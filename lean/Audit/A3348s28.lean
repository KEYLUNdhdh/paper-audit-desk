import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s28

open Classical
def fall : ℚ → ℕ → ℚ
  | _, 0 => 1
  | x, n + 1 => fall x n * (x - (n : ℚ))
def gchoose (x : ℚ) (n : ℕ) : ℚ := fall x n / (n.factorial : ℚ)
def R1 (p q k : ℕ) : ℚ := -((-1 : ℚ) ^ (k / p)) * gchoose ((q : ℚ) / (p : ℚ) - 1) (k / p)
noncomputable def Sval (F : Type) [Field F] (p q k : ℕ) (b : F) : ℚ :=
  if h : ∃ t : ℕ, t < p ∧ (t : F) = b then
    ∑ i ∈ Finset.filter (fun i => i % p = Classical.choose h) (Finset.range (k + 1)), R1 p q i
  else 0
noncomputable def deltaval (F : Type) [Field F] (p k : ℕ) (b : F) : ℚ :=
  if h : ∃ t : ℕ, t < p ∧ (t : F) = b then
    if Classical.choose h > k % p then 1 else 0
  else 0
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (p k : ℕ) (b : F),
    Nat.Prime p → CharP F p →
    ((∃ t : ℕ, t < p ∧ (t : F) = b) →
      Sval F p (Fintype.card F) k b =
        -((-1 : ℚ) ^ (k / p)) * gchoose ((Fintype.card F : ℚ) / (p : ℚ) - 2) (k / p)
        + deltaval F p k b * ((-1 : ℚ) ^ (k / p)) * gchoose ((Fintype.card F : ℚ) / (p : ℚ) - 1) (k / p))
    ∧ ((¬ ∃ t : ℕ, t < p ∧ (t : F) = b) → Sval F p (Fintype.card F) k b = 0)

end Audit.A3348s28
