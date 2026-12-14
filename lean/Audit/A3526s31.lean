import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s31

noncomputable def phiA (k i : ℕ) (c : ℝ) : ℝ :=
  ((Nat.choose k (i + 1) : ℝ) * (i : ℝ) ^ (i + 1) *
    (c * ((k : ℝ) - 1) - (i : ℝ) - 1) ^ (k - i - 1)) /
    (c * ((k : ℝ) - 1)) ^ k

def rhoA (i : ℕ) : ℝ :=
  if i = 1 ∨ i = 2 then 0
  else if i = 3 then 0.6
  else 1

noncomputable def ratioA (k s : ℕ) (c : ℝ) : ℝ :=
  let js := (Finset.range k).filter fun i => 1 ≤ i ∧ i ≤ k - 1
  (js.sum fun i => rhoA i * phiA k i c) /
    (js.sum fun i => ((i + 1 : ℕ) : ℝ) / i * rhoA i * phiA k i c)

noncomputable def consistencyA (k s : ℕ) (c : ℝ) : Prop :=
  let q₁max := s * (c - 1) / (c * (1 - Real.exp (-((k - 1 : ℝ) / (c * (k - 1) - 1)))))
  let q₂max := s * ratioA k s c
  q₁max - q₂max ≥ 0.007 * s

noncomputable def robustnessA (k s : ℕ) (c : ℝ) : Prop :=
  let js := (Finset.range k).filter fun i => 1 ≤ i ∧ i ≤ k - 1
  (js.sum fun i => rhoA i * phiA k i c) ≤
    ((c - 1) * (k : ℝ)) / (c ^ 2 * ((k : ℝ) - 1)) - 0.08

def claim_1 : Prop :=
  ∀ k s : ℕ, 4 ≤ k ∧ k ≤ 10 → 1 ≤ s →
    let c : ℝ := 1.666
    consistencyA k s c ∧ robustnessA k s c

end Audit.A3526s31
