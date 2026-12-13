import Mathlib

set_option autoImplicit false

namespace Audit.A3070s6

def gaussPeriod {Fr : Type} [Field Fr] [Fintype Fr] [DecidableEq Fr] (ψ : Fr → ℂ) (α : Fr) (N j : ℕ) : ℂ :=
  ∑ t ∈ Finset.range ((Fintype.card Fr - 1) / N), ψ (α ^ (j + N * t))

def claim_1 : Prop :=
  ∀ (p s q m r n₁ n₂ N₁ N₂ N₀ d₁ d₂ d : ℕ) (Fq Fr : Type) [Field Fq] [Field Fr] [Fintype Fq] [Fintype Fr] [DecidableEq Fq] [DecidableEq Fr] [Algebra Fq Fr] (τ : Fr → Fq) (α g₁ g₂ : Fr) (ψ : Fr → ℂ),
    p.Prime →
    0 < s →
    q = p ^ s →
    0 < m →
    r = q ^ m →
    Fintype.card Fq = q →
    Fintype.card Fr = r →
    0 < n₁ →
    0 < n₂ →
    r - 1 = n₁ * N₁ →
    r - 1 = n₂ * N₂ →
    Nat.Coprime n₁ n₂ →
    N₀ = (r - 1) / (q - 1) →
    d₁ = Nat.gcd N₀ N₁ →
    d₂ = Nat.gcd N₀ N₂ →
    d = Nat.gcd (N₀ * N₂ / d₂) N₁ →
    α ≠ 0 →
    (∀ k : ℕ, α ^ k = 1 → (r - 1) ∣ k) →
    g₁ = α ^ N₁ →
    g₂ = α ^ N₂ →
    g₁ ≠ 0 →
    g₂ ≠ 0 →
    g₁ ^ n₁ = 1 →
    g₂ ^ n₂ = 1 →
    (∀ k : ℕ, 0 < k → k < n₁ → g₁ ^ k ≠ 1) →
    (∀ k : ℕ, 0 < k → k < n₂ → g₂ ^ k ≠ 1) →
    (∀ x y : Fr, τ (x + y) = τ x + τ y) →
    (∀ (c : Fq) (x : Fr), τ (c • x) = c • τ x) →
    (∃ x : Fr, τ x ≠ 0) →
    (∀ x y : Fr, ψ (x + y) = ψ x * ψ y) →
    ψ 0 = 1 →
    (∀ x : Fr, ψ x ≠ 0) →
    (∃ x : Fr, ψ x ≠ 1) →
    let η : ℕ → ℕ → ℂ := fun N j => gaussPeriod ψ α N j
    Multiset.map (fun ab : Fr × Fr => ((((Finset.range (n₁ * n₂)).filter (fun i => τ (ab.1 * g₁ ^ i + ab.2 * g₂ ^ i) ≠ 0)).card : ℕ) : ℂ)) Finset.univ.val =
      Multiset.replicate 1 0 +
      (Finset.range d₁).val.bind (fun j => Multiset.replicate ((r - 1) / d₁) (((q : ℂ) - 1) * n₁ * n₂ / q - ((q : ℂ) - 1) * d₁ * n₂ / (q * N₁) * η d₁ j)) +
      (Finset.range d₂).val.bind (fun j => Multiset.replicate ((r - 1) / d₂) (((q : ℂ) - 1) * n₁ * n₂ / q - ((q : ℂ) - 1) * d₂ * n₁ / (q * N₂) * η d₂ j)) +
      (Finset.range N₂).val.bind (fun j => (Finset.range d).val.bind (fun k => Multiset.replicate ((r - 1) ^ 2 / (d * N₂)) (((q : ℂ) - 1) * n₁ * n₂ / q - ((q : ℂ) - 1) * d * d₂ / (q * N₁ * N₂) * ∑ i ∈ Finset.range (N₂ / d₂), η N₂ (N₀ * i + j) * η d (N₀ * i + k))))

end Audit.A3070s6
