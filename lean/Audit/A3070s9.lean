import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3070s9

noncomputable def canonicalAddChar (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Algebra (ZMod 2) K] : K → ℂ :=
  fun x => Complex.exp (2 * Real.pi * Complex.I * (ZMod.val (Algebra.trace (ZMod 2) K x) : ℂ) / 2)

noncomputable def cyclotomicClass (K : Type) [Field K] [Fintype K] [DecidableEq K] (α : K) (N i : ℕ) : Finset K :=
  (Finset.range ((Fintype.card K - 1) / N)).image (fun k => α ^ (i + N * k))

noncomputable def gaussPeriod (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Algebra (ZMod 2) K]
    (α : K) (N i : ℕ) : ℂ :=
  ∑ x ∈ cyclotomicClass K α N i, canonicalAddChar K x

noncomputable def codeword (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Algebra (ZMod 2) K]
    (g1 g2 : K) (n : ℕ) (a b c : K) : Fin n → ZMod 2 :=
  fun i => Algebra.trace (ZMod 2) K (a * g1 ^ (i : ℕ) + b * g2 ^ (i : ℕ) + c)

noncomputable def codeWords (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Algebra (ZMod 2) K]
    (g1 g2 : K) (n : ℕ) : Finset (Fin n → ZMod 2) :=
  (Finset.univ : Finset (K × K × K)).image (fun t => codeword K g1 g2 n t.1 t.2.1 t.2.2)

noncomputable def hammingWeight {n : ℕ} (v : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

noncomputable def weightCount (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Algebra (ZMod 2) K]
    (g1 g2 : K) (n : ℕ) (w : ℕ) : ℕ :=
  ((codeWords K g1 g2 n).filter (fun v => hammingWeight v = w)).card

noncomputable def claim_1 : Prop :=
  ∀ (m n1 n2 N1 N2 : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Algebra (ZMod 2) K]
    (α : K),
    0 < m →
    Fintype.card K = 2 ^ m →
    orderOf α = Fintype.card K - 1 →
    Fintype.card K - 1 = n1 * N1 →
    Fintype.card K - 1 = n2 * N2 →
    Nat.gcd n1 n2 = 1 →
    let r := Fintype.card K
    let g1 := α ^ N1
    let g2 := α ^ N2
    let n := n1 * n2
    let η1 := fun k => gaussPeriod K α N1 k
    let η2 := fun k => gaussPeriod K α N2 k
    ∀ w : ℕ,
      (weightCount K g1 g2 n w : ℂ) =
      (if (w : ℂ) = 0 then 1 else 0) +
      (if (w : ℂ) = (n : ℂ) then 1 else 0) +
      ∑ k ∈ Finset.range N2,
        (if (w : ℂ) = ((n : ℂ) / 2 - (n1 : ℂ) / 2 * η2 k) then ((r - 1) / N2 : ℕ) else 0) +
      ∑ k ∈ Finset.range N2,
        (if (w : ℂ) = ((n : ℂ) / 2 + (n1 : ℂ) / 2 * η2 k) then ((r - 1) / N2 : ℕ) else 0) +
      ∑ j ∈ Finset.range N1,
        (if (w : ℂ) = ((n : ℂ) / 2 - (n2 : ℂ) / 2 * η1 j) then ((r - 1) / N1 : ℕ) else 0) +
      ∑ j ∈ Finset.range N1,
        (if (w : ℂ) = ((n : ℂ) / 2 + (n2 : ℂ) / 2 * η1 j) then ((r - 1) / N1 : ℕ) else 0) +
      ∑ j ∈ Finset.range N1, ∑ k ∈ Finset.range N2,
        (if (w : ℂ) = ((n : ℂ) / 2 - (1 : ℂ) / 2 * η1 j * η2 k) then ((r - 1) / N2 : ℕ) else 0) +
      ∑ j ∈ Finset.range N1, ∑ k ∈ Finset.range N2,
        (if (w : ℂ) = ((n : ℂ) / 2 + (1 : ℂ) / 2 * η1 j * η2 k) then ((r - 1) / N2 : ℕ) else 0)

end Audit.A3070s9
