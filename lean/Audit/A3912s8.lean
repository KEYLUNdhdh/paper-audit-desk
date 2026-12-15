import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s8

noncomputable def chi3 {K : Type} [Field K] (z : ℤ) : K :=
  if z % 3 = 0 then 0 else if z % 3 = 1 then 1 else -1

noncomputable def Gq {K : Type} [Field K] (q : ℕ) (x : K) : K :=
  1 + (3 : K)⁻¹ * ∑ k ∈ Finset.Icc 2 (q - 2),
        (chi3 (k : ℤ) + chi3 (1 - (k : ℤ))) * x ^ (k - 1)
    + (3 : K)⁻¹ * x ^ (q - 2) - (2 : K) * (3 : K)⁻¹ * x ^ (q - 1)

noncomputable def Hq {K : Type} [Field K] (q : ℕ) (x : K) : K :=
  (3 : K)⁻¹ + (3 : K)⁻¹ * ∑ k ∈ Finset.Icc 2 (q - 2),
        (chi3 (k : ℤ) + chi3 (1 - (k : ℤ))) * x ^ (k - 1)
    + (3 : K)⁻¹ * x ^ (q - 2)

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    q % 2 = 1 → q % 3 = 2 →
    ∀ (a : Fin (q - 1) → K), Function.Injective a → (∀ i, a i ≠ 0) →
      (∀ x : K,
        Gq q x - (2 : K) * (3 : K)⁻¹ + (2 : K) * (3 : K)⁻¹ * x ^ (q - 1) = Hq q x) ∧
      Matrix.det (fun (i j : Fin (q - 1)) =>
          (a i * a i - a i * a j + a j * a j)⁻¹)
        = (-1 : K) ^ ((q - 1) / 2) *
          Matrix.det (fun (i j : Fin (q - 1)) => Hq q (a i / a j))

end Audit.A3912s8
