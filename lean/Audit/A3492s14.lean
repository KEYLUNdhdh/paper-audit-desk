import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3492s14

def LossFunction : Type := ∀ (T : ℕ), (Fin T → ℝ) → (Fin T → ℝ) → ℝ

def IncreasingSeq (T : ℕ) (A : Fin T → ℝ) : Prop :=
  ∀ ⦃i j : Fin T⦄, i < j → A i < A j

def NonIncreasingSeq (T : ℕ) (B : Fin T → ℝ) : Prop :=
  ∀ ⦃i j : Fin T⦄, i < j → B j ≤ B i

def SpreadBounded (ell : LossFunction) (S : ℝ → ℝ) : Prop :=
  ∀ (m : ℝ) (T : ℕ), 0 < T → 0 ≤ m → S m ≤ (T : ℝ) →
    ∀ (A : Fin T → ℝ) (B : Fin T → ℝ),
      IncreasingSeq T A → NonIncreasingSeq T B → ell T A B ≥ m

def ConcaveFn (S : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄ (t : ℝ), 0 ≤ t → t ≤ 1 →
    S (t * x + (1 - t) * y) ≥ t * S x + (1 - t) * S y

noncomputable def harmonic (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, 1 / ((j + 1 : ℕ) : ℝ)

def claim_1 : Prop :=
  ∀ (n k : ℕ) (gamma epsilon : ℝ) (ell : LossFunction) (S : ℝ → ℝ),
    0 < n → 0 < k → 0 < gamma → 0 ≤ epsilon →
    SpreadBounded ell S → ConcaveFn S →
    (∀ (cr : ℝ), cr ≥ 0 →
      cr ≤ 2 * min (1 + (1 + gamma) / gamma * S epsilon)
                   (min (gamma * harmonic k) (k : ℝ)))

end Audit.A3492s14
