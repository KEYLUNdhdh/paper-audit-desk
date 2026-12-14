import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s5

def IsQPolynomial {L : Type} [Field L] (q n : ℕ) (f : L → L) : Prop :=
  ∃ c : ℕ → L, ∀ x : L, f x = ∑ j ∈ Finset.range n, c j * x ^ (q ^ j)

def HCode {L : Type} [Field L] (q k s h : ℕ) (η : L) : Set (L → L) :=
  {f | ∃ a : ℕ → L, f = fun x => (∑ i ∈ Finset.range k, a i * x ^ (q ^ (s * i))) + η * (a 0) ^ (q ^ h) * x ^ (q ^ (s * k))}

def HTransformed {L : Type} [Field L] (q k s h : ℕ) (η : L) (L1 L2 : L → L) (ρ : L ≃+* L) : Set (L → L) :=
  {f | ∃ a : ℕ → L, f = fun x => L1 ((∑ i ∈ Finset.range k, (ρ (a i)) * (L2 x) ^ (q ^ (s * i))) + (ρ η) * ((ρ (a 0)) ^ (q ^ h)) * (L2 x) ^ (q ^ (s * k)))}

def CodesEquiv {L : Type} [Field L] (q n k s t g h : ℕ) (η θ : L) : Prop :=
  ∃ L1 L2 : L → L, IsQPolynomial q n L1 ∧ IsQPolynomial q n L2 ∧ Function.Bijective L1 ∧ Function.Bijective L2 ∧ ∃ ρ : L ≃+* L, HTransformed q k s g η L1 L2 ρ = HCode q k t h θ

def claim_1 : Prop :=
  ∀ (q n k s t g h : ℕ) (K L : Type) [Field K] [Field L] [Fintype K] [Fintype L] [Algebra K L],
    0 < n → 0 < k → 0 < s → 0 < t → 0 < g → 0 < h →
    (∃ p m : ℕ, Nat.Prime p ∧ 0 < m ∧ q = p ^ m) →
    Fintype.card K = q → Fintype.card L = q ^ n →
    Nat.Coprime n s → Nat.Coprime n t → 2 ≤ k → k ≤ n - 2 →
    ∀ η θ : L,
      (∏ i ∈ Finset.range n, η ^ (q ^ (s * i))) ≠ (-1) ^ (n * k) →
      (∏ i ∈ Finset.range n, θ ^ (q ^ (t * i))) ≠ (-1) ^ (n * k) →
      (CodesEquiv q n k s t g h η θ ↔
        ((Int.ModEq (n : ℤ) (s : ℤ) (t : ℤ)) ∧ (Int.ModEq (n : ℤ) (g : ℤ) (h : ℤ)) ∧ ∃ c d : L, c ≠ 0 ∧ d ≠ 0 ∧ ∃ ρ : L ≃+* L, (∀ a : K, ρ (algebraMap K L a) = algebraMap K L a) ∧ ∃ r : ℤ,
          let R := (r % (n : ℤ)).toNat
          θ * c ^ (q ^ h - 1) * d ^ ((↑(q ^ (R + h)) - ↑(q ^ (R + s * k))) : ℤ) = (ρ η) ^ (q ^ R)) ∨
        ((Int.ModEq (n : ℤ) (s : ℤ) (-(t : ℤ))) ∧ (Int.ModEq (n : ℤ) (g : ℤ) (-(h : ℤ))) ∧ ∃ c d : L, c ≠ 0 ∧ d ≠ 0 ∧ ∃ ρ : L ≃+* L, (∀ a : K, ρ (algebraMap K L a) = algebraMap K L a) ∧ ∃ r : ℤ,
          let R := (r % (n : ℤ)).toNat
          c ^ (q ^ g - 1) * d ^ ((↑(q ^ (R + g)) - ↑(q ^ (R + s * k))) : ℤ) = (ρ η) ^ (q ^ R) * θ ^ (q ^ (s * k))))

end Audit.A3075s5
