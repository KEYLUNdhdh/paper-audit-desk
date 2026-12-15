import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3782s6

def uVal {K : Type} [Field K] {n : ℕ} (α : Fin n → K) (i : Fin n) : K :=
  ∏ j ∈ Finset.univ \ {i}, (α i - α j)⁻¹

def sigmaVal {K : Type} [Field K] {n : ℕ} (α : Fin n → K) (i : ℕ) : K :=
  (-1 : K) ^ (n - i) * ∑ I ∈ Finset.univ.powersetCard (n - i), ∏ j ∈ I, α j

def twistedEval {K : Type} [Field K] (k t h : ℕ) (η : K) (a : ℕ → K) (x : K) : K :=
  (∑ i ∈ Finset.range k, a i * x ^ i) + η * a h * x ^ (k - 1 + t)

def inTGRS {K : Type} [Field K] {n : ℕ} (k t h : ℕ) (α : Fin n → K) (v : Fin n → K)
    (η : K) (c : Fin n → K) : Prop :=
  ∃ a : ℕ → K, ∀ i : Fin n, c i = v i * twistedEval k t h η a (α i)

def isSelfDual {K : Type} [Field K] {n : ℕ} (k t h : ℕ) (α : Fin n → K) (v : Fin n → K)
    (η : K) : Prop :=
  ∀ c : Fin n → K, inTGRS k t h α v η c ↔
    ∀ d : Fin n → K, inTGRS k t h α v η d → ∑ i : Fin n, c i * d i = 0

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (q n k t h : ℕ),
    q = Fintype.card K →
    (∃ p e : ℕ, Nat.Prime p ∧ e ≠ 0 ∧ q = p ^ e) →
    n = 2 * k → 4 ≤ k → 1 ≤ t → k - 1 + t ≤ n → h < k → k ≤ q →
    ∀ (η : K), η ≠ 0 →
    ∀ (α : Fin n → K), Function.Injective α →
    ∀ (v : Fin n → K), (∀ i : Fin n, v i ≠ 0) →
    ((h + t = k ∧
      (∃ lam : K, lam ≠ 0 ∧ ∀ i : Fin n, v i ^ 2 / uVal α i = lam) ∧
      ((∀ m : ℕ, 1 ≤ m → m ≤ t - 1 → sigmaVal α (n - m) = 0) ∧
        2 - η * sigmaVal α (n - (2 * t - 1)) = 0)) →
      isSelfDual k t h α v η) ∧
    (t ≤ h → isSelfDual k t h α v η →
      h + t = k ∧
      (∃ lam : K, lam ≠ 0 ∧ ∀ i : Fin n, v i ^ 2 / uVal α i = lam) ∧
      ((∀ m : ℕ, 1 ≤ m → m ≤ t - 1 → sigmaVal α (n - m) = 0) ∧
        2 - η * sigmaVal α (n - (2 * t - 1)) = 0))

end Audit.A3782s6
