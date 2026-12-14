import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s14

def IsPcN (Fq K : Type) [Field Fq] [Field K] [Algebra Fq K] (F : K → K) (c : Fq) : Prop :=
  ∀ a : K, Function.Injective (fun x : K => F (x + a) - algebraMap Fq K c * F x)

def claim_1 : Prop :=
  ∀ (p m n : ℕ), p.Prime → 0 < m → 0 < n →
    ∀ (Fq K : Type) [Field Fq] [Fintype Fq] [Field K] [Fintype K] [Algebra Fq K],
      Fintype.card Fq = p ^ m → CharP Fq p → Module.finrank Fq K = n →
      ∀ u : Fq, u ≠ 0 →
      ∀ g : Polynomial K,
        (∀ x : Fq, ∃ y : Fq, Polynomial.eval (algebraMap Fq K x) g = algebraMap Fq K y) →
        (∀ x y : Fq, Polynomial.eval (algebraMap Fq K x) g =
          Polynomial.eval (algebraMap Fq K y) g → x = y) →
        (∀ y : Fq, ∃ x : Fq, Polynomial.eval (algebraMap Fq K x) g = algebraMap Fq K y) →
        ((∀ c : Fq, c ≠ 1 →
          IsPcN Fq K
            (fun x : K => algebraMap Fq K u * (x ^ (p ^ m) - x) +
              Polynomial.eval (algebraMap Fq K (Algebra.trace Fq K x)) g) c) ↔ ¬ p ∣ n)

end Audit.A3475s14
