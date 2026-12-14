import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s5

def isCube {n p : ℕ} (x : Fin n → ZMod p) : Prop :=
  ∀ i, x i = 1 ∨ x i = -1

noncomputable def yProb {n p : ℕ} (mu : ℝ) (y : Fin n → ZMod p) : ℝ :=
  ∏ i, if y i = 0 then 1 - mu else if y i = 1 ∨ y i = -1 then mu / 2 else 0

noncomputable def probX {n p : ℕ} (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  (({x : Fin n → ZMod p | x ∈ V ∧ isCube x} : Set (Fin n → ZMod p)).ncard : ℝ) / (2 : ℝ) ^ n

noncomputable def probY {n p : ℕ} [NeZero p] (mu : ℝ) (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ∑ y : Fin n → ZMod p, Set.indicator {y : Fin n → ZMod p | y ∈ V} (yProb mu) y

noncomputable def probB {n p : ℕ} [NeZero p] (m : ℕ) (mu : ℝ) (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ∑ Y : Fin m → Fin n → ZMod p,
    Set.indicator {Y : Fin m → Fin n → ZMod p | (∀ i, Y i ∈ V) ∧ LinearIndependent (ZMod p) Y}
      (fun Y => ∏ i, yProb mu (Y i)) Y

def isGr {n p : ℕ} (d : ℝ) (V : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  Module.finrank (ZMod p) V = n - 1 ∧
  Submodule.span (ZMod p) {x : Fin n → ZMod p | x ∈ V ∧ isCube x} = V ∧
  (2 : ℝ) ^ (d - 1 / (n : ℝ)) <
    (({x : Fin n → ZMod p | x ∈ V ∧ isCube x} : Set (Fin n → ZMod p)).ncard : ℝ) ∧
  (({x : Fin n → ZMod p | x ∈ V ∧ isCube x} : Set (Fin n → ZMod p)).ncard : ℝ) ≤
    (2 : ℝ) ^ d

def claim_1 : Prop :=
  ∀ eps0 eps1 mu : ℝ,
    0 < eps0 → eps0 < 1 → 0 < eps1 → eps1 < eps0 →
    mu = 1 / 4 - eps0 / 100 → 0 ≤ mu → mu ≤ 1 →
    ∃ err : ℕ → ℝ,
      Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ (n p : ℕ) [NeZero p] (m : ℕ) (d : ℝ) (V : Submodule (ZMod p) (Fin n → ZMod p)),
        Nat.Prime p → 1 ≤ n → (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
        (∃ k : ℕ, n ≤ k ∧ k ≤ n ^ 2 ∧ d = (k : ℝ) / (n : ℝ)) →
        |(m : ℝ) - eps0 * (n : ℝ) / 100| ≤ 1 / 2 →
        (3 / 4 + 2 * eps0) ^ n < (2 : ℝ) ^ (d - (n : ℝ)) →
        (2 : ℝ) ^ (d - (n : ℝ)) < 100 / Real.sqrt (n : ℝ) →
        isGr d V →
        probX V < eps1 * probY mu V →
        (2 : ℝ) ^ (-(err n * (n : ℝ))) * ((2 : ℝ) ^ (d - (n : ℝ)) / eps1) ^ m ≤
          probB m mu V

end Audit.A3562s5
