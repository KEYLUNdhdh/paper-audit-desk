import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s16

noncomputable def hamW {p : ℕ} {ι : Type} (v : ι → ZMod p) : ℕ :=
  Nat.card {i : ι // v i ≠ 0}

noncomputable def Qfun (p m : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K]
    (c : ℕ → K) (x : K) : ZMod p :=
  ∑ i ∈ Finset.range (m / 2 + 1),
    Algebra.trace (ZMod p) K (c i * x ^ (p ^ i + 1))

noncomputable def omegaC (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

noncomputable def bentPred (p m : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K]
    (c : ℕ → K) : Prop :=
  ∀ b : K,
    ‖∑ x : K,
      omegaC p ^ ((Qfun p m K c x -
        Algebra.trace (ZMod p) K (b * x)).val)‖ =
      (p : ℝ) ^ ((m : ℝ) / 2)

noncomputable def lenDQ (p m : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K]
    (c : ℕ → K) : ℕ :=
  Nat.card {x : K // x ≠ 0 ∧ Qfun p m K c x = 0}

noncomputable def cardCode (p m : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K]
    (c : ℕ → K) : ℕ :=
  Nat.card
    {v : ({x : K // x ≠ 0 ∧ Qfun p m K c x = 0} → ZMod p) //
      ∃ b : K,
        ∀ d : {x : K // x ≠ 0 ∧ Qfun p m K c x = 0},
          Algebra.trace (ZMod p) K (b * d.1) = v d}

noncomputable def Aof (p m : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K]
    (c : ℕ → K) (w : ℕ) : ℕ :=
  Nat.card
    {v : ({x : K // x ≠ 0 ∧ Qfun p m K c x = 0} → ZMod p) //
      (∃ b : K,
        ∀ d : {x : K // x ≠ 0 ∧ Qfun p m K c x = 0},
          Algebra.trace (ZMod p) K (b * d.1) = v d) ∧
      hamW v = w}

def claim_1 : Prop :=
  ∀ (p : ℕ), p.Prime → Odd p →
  ∀ (m : ℕ), 0 < m →
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod p) K] [Module.Finite (ZMod p) K]
    [Module.Free (ZMod p) K],
    Fintype.card K = p ^ m →
  ∀ (c : ℕ → K) (eps : ℤ), (eps = 1 ∨ eps = -1) →
    bentPred p m K c →
    (Odd m →
      lenDQ p m K c = p ^ (m - 1) - 1 ∧
      cardCode p m K c = p ^ m ∧
      Aof p m K c 0 = 1 ∧
      Aof p m K c ((p - 1) * (p ^ (m - 2) - p ^ ((m - 3) / 2))) =
        ((p - 1) / 2) * (p ^ (m - 1) + p ^ ((m - 1) / 2)) ∧
      Aof p m K c ((p - 1) * p ^ (m - 2)) = p ^ (m - 1) - 1 ∧
      Aof p m K c ((p - 1) * (p ^ (m - 2) + p ^ ((m - 3) / 2))) =
        ((p - 1) / 2) * (p ^ (m - 1) - p ^ ((m - 1) / 2)) ∧
      ∀ w : ℕ,
        w ≠ 0 →
        w ≠ (p - 1) * (p ^ (m - 2) - p ^ ((m - 3) / 2)) →
        w ≠ (p - 1) * p ^ (m - 2) →
        w ≠ (p - 1) * (p ^ (m - 2) + p ^ ((m - 3) / 2)) →
        Aof p m K c w = 0) ∧
    (Even m →
      lenDQ p m K c =
        Int.toNat ((p : ℤ) ^ (m - 1) +
          eps * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1) ∧
      cardCode p m K c = p ^ m ∧
      Aof p m K c 0 = 1 ∧
      Aof p m K c ((p - 1) * p ^ (m - 2)) =
        Int.toNat ((p : ℤ) ^ (m - 1) +
          eps * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1) ∧
      Aof p m K c
          (Int.toNat (((p : ℤ) - 1) *
            ((p : ℤ) ^ (m - 2) + eps * (p : ℤ) ^ ((m - 2) / 2)))) =
        Int.toNat (((p : ℤ) - 1) *
          ((p : ℤ) ^ (m - 1) - eps * (p : ℤ) ^ ((m - 2) / 2))) ∧
      ∀ w : ℕ,
        w ≠ 0 →
        w ≠ (p - 1) * p ^ (m - 2) →
        w ≠ Int.toNat (((p : ℤ) - 1) *
            ((p : ℤ) ^ (m - 2) + eps * (p : ℤ) ^ ((m - 2) / 2))) →
        Aof p m K c w = 0)

end Audit.A3140s16
