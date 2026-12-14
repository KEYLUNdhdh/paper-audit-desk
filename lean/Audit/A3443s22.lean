import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s22

def codeVec {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L] (tr : K → L) (θ : K) (n : ℕ) (β : K) : Fin n → L :=
  fun i => tr (β * θ ^ (i : ℕ))
def codeWeight {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L] (tr : K → L) (θ : K) (n : ℕ) (β : K) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => codeVec tr θ n β i ≠ 0)).card
def enumCount {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L] (tr : K → L) (θ : K) (n : ℕ) (w : ℕ) : ℕ :=
  (Finset.univ.filter (fun β : K => codeWeight tr θ n β = w)).card
def codeImageCard {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L] (tr : K → L) (θ : K) (n : ℕ) : ℕ :=
  (Finset.univ.image (codeVec tr θ n)).card
def claim_1 : Prop :=
  ∀ p s q t ℓ d m r j N n : ℕ,
    p.Prime → 0 < s → q = p ^ s → t.Prime → t % 2 = 1 → 0 < ℓ →
    0 ≤ d → d < ℓ →
    q ^ (t ^ d) % (t ^ ℓ) = 1 →
    (∀ k : ℕ, 0 < k → q ^ k % (t ^ ℓ) = 1 → t ^ d ∣ k) →
    m = t ^ d → r = q ^ m → 1 ≤ j → j ≤ ℓ → N = (q ^ m - 1) / t ^ j → n = t ^ j →
    ∀ (K L : Type) [Field K] [Field L] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L],
      Fintype.card K = r → Fintype.card L = q →
      ∀ (tr : K → L) (α θ : K), θ = α ^ N →
        (∀ x : K, x ≠ 0 → ∃ k : ℕ, α ^ k = x) →
        (j ≤ ℓ - d →
          codeImageCard tr θ n = q ^ 1 ∧
          (∀ β : K, codeVec tr θ n β ≠ 0 → codeWeight tr θ n β = t ^ j) ∧
          (∀ w : ℕ, (enumCount tr θ n w : ℝ) =
            if w = 0 then 1 else if w = t ^ j then (q : ℝ) - 1 else 0)) ∧
        (ℓ - d < j →
          codeImageCard tr θ n = q ^ (t ^ (j - (ℓ - d))) ∧
          (∀ w : ℕ, (enumCount tr θ n w : ℝ) =
            ∑ u ∈ Finset.range (t ^ (r - ℓ + d) + 1),
              if w = t ^ (ℓ - d) * u then (Nat.choose (t ^ (j - ℓ + d)) u : ℝ) else 0))

end Audit.A3443s22
