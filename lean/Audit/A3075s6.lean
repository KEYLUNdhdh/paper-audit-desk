import Mathlib

set_option autoImplicit false

namespace Audit.A3075s6

def compQ {K : Type} [Field K] {n : ℕ} [NeZero n] (q : ℕ) (c b d : ZMod n → K) : ZMod n → K :=
  fun l => ∑ j, ∑ m, ∑ i, if i + m + j = l then c j * (b m) ^ (q ^ j.val) * (d i) ^ (q ^ (j.val + m.val)) else 0

def monoCoeff {K : Type} [Field K] {n : ℕ} (a : K) (k : ZMod n) : ZMod n → K :=
  fun i => if i = k then a else 0

def supportSet {K : Type} [Field K] {n : ℕ} [NeZero n] (q : ℕ)
    (L1 L2 : ZMod n → K) (ρ : K ≃+* K) (k : ZMod n) : Set (ZMod n) :=
  {i | ∃ a : K, compQ q L1 (fun j => ρ (monoCoeff a k j)) L2 i ≠ 0}

def claim_1 : Prop :=
  ∀ (F K : Type) [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]
    (n : ℕ) [NeZero n],
    0 < n →
    Module.finrank F K = n →
    ∀ L1 L2 : K → K, ∀ c1 c2 : ZMod n → K,
      (∀ x : K, L1 x = ∑ i, c1 i * x ^ ((Fintype.card F) ^ i.val)) →
      (∀ x : K, L2 x = ∑ i, c2 i * x ^ ((Fintype.card F) ^ i.val)) →
      ∀ ρ : K ≃+* K,
        (∀ x : F, ρ (algebraMap F K x) = algebraMap F K x) →
        ∀ k kbar : ℕ, k < n → kbar < n →
          supportSet (Fintype.card F) c1 c2 ρ ((kbar : ZMod n)) =
            (fun i => i + ((kbar : ZMod n) - (k : ZMod n))) ''
              supportSet (Fintype.card F) c1 c2 ρ ((k : ZMod n))

end Audit.A3075s6
