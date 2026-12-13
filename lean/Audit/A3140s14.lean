import Mathlib

set_option autoImplicit false

namespace Audit.A3140s14

noncomputable def trFun (p m : ℕ) [Fact p.Prime] (x : GaloisField p m) : ZMod p :=
  Algebra.trace (ZMod p) (GaloisField p m) x

def DQ (p m : ℕ) [Fact p.Prime] (Q : GaloisField p m → ZMod p) : Set (GaloisField p m) :=
  {x | x ≠ 0 ∧ Q x = 0}

noncomputable def codeSet (p m : ℕ) [Fact p.Prime] (Q : GaloisField p m → ZMod p) :
    Set (↥(DQ p m Q) → ZMod p) :=
  {c | ∃ b : GaloisField p m, ∀ d : ↥(DQ p m Q), c d = trFun p m (b * d.1)}

noncomputable def wtFun (p m : ℕ) [Fact p.Prime] (Q : GaloisField p m → ZMod p)
    (c : ↥(DQ p m Q) → ZMod p) : ℕ :=
  Nat.card {d : ↥(DQ p m Q) // c d ≠ 0}

noncomputable def aWeight (p m : ℕ) [Fact p.Prime] (Q : GaloisField p m → ZMod p) (w : ℕ) : ℕ :=
  Nat.card {c : ↥(DQ p m Q) → ZMod p // c ∈ codeSet p m Q ∧ wtFun p m Q c = w}

noncomputable def uOf (p ℓ : ℕ) [Fact p.Prime] (bseq : ℕ → GaloisField p (2 * ℓ + 1)) (i : ℕ) :
    GaloisField p (2 * ℓ + 1) :=
  if i = 0 then (((p + 1) / 2 : ℕ) : GaloisField p (2 * ℓ + 1))
  else bseq (2 * i % (2 * ℓ + 1))

def claim_1 : Prop :=
  ∀ (p ℓ s : ℕ) [Fact p.Prime], p.Prime → Odd p → 1 ≤ ℓ → 1 ≤ s → s ≤ 2 * ℓ →
    Nat.Coprime s (2 * ℓ + 1) →
    ∀ (bseq : ℕ → GaloisField p (2 * ℓ + 1)) (H Q : GaloisField p (2 * ℓ + 1) → ZMod p),
      bseq 0 = 1 →
      (∀ i : ℕ, i ≤ 2 * ℓ → bseq ((i * s) % (2 * ℓ + 1)) = (-1 : GaloisField p (2 * ℓ + 1)) ^ i) →
      (∀ i : ℕ, 1 ≤ i → i ≤ ℓ → bseq i = bseq (2 * ℓ + 1 - i)) →
      (∀ x : GaloisField p (2 * ℓ + 1),
        H x = trFun p (2 * ℓ + 1)
          (∑ i ∈ Finset.range (ℓ + 1), uOf p ℓ bseq i * x ^ ((p ^ (2 * i) + 1) / 2))) →
      (∀ x : GaloisField p (2 * ℓ + 1), Q x = H (x ^ 2)) →
      Nat.card ↥(DQ p (2 * ℓ + 1) Q) = p ^ (2 * ℓ + 1 - 1) - 1 ∧
      Module.finrank (ZMod p) ↥(Submodule.span (ZMod p) (codeSet p (2 * ℓ + 1) Q)) =
        2 * ℓ + 1 ∧
      Nat.card {w : ℕ // aWeight p (2 * ℓ + 1) Q w ≠ 0 ∧ w ≠ 0} = 3 ∧
      aWeight p (2 * ℓ + 1) Q 0 = 1 ∧
      aWeight p (2 * ℓ + 1) Q ((p - 1) * (p ^ (2 * ℓ + 1 - 2) - p ^ ((2 * ℓ + 1 - 3) / 2))) =
        ((p - 1) / 2) * (p ^ (2 * ℓ + 1 - 1) + p ^ ((2 * ℓ + 1 - 1) / 2)) ∧
      aWeight p (2 * ℓ + 1) Q ((p - 1) * p ^ (2 * ℓ + 1 - 2)) =
        p ^ (2 * ℓ + 1 - 1) - 1 ∧
      aWeight p (2 * ℓ + 1) Q ((p - 1) * (p ^ (2 * ℓ + 1 - 2) + p ^ ((2 * ℓ + 1 - 3) / 2))) =
        ((p - 1) / 2) * (p ^ (2 * ℓ + 1 - 1) - p ^ ((2 * ℓ + 1 - 1) / 2)) ∧
      (∀ w : ℕ, w ≠ 0 →
        w ≠ (p - 1) * (p ^ (2 * ℓ + 1 - 2) - p ^ ((2 * ℓ + 1 - 3) / 2)) →
        w ≠ (p - 1) * p ^ (2 * ℓ + 1 - 2) →
        w ≠ (p - 1) * (p ^ (2 * ℓ + 1 - 2) + p ^ ((2 * ℓ + 1 - 3) / 2)) →
        aWeight p (2 * ℓ + 1) Q w = 0)

end Audit.A3140s14
