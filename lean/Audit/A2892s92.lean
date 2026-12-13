import Mathlib

set_option autoImplicit false

namespace Audit.A2892s92

structure Matrix5 where
  a : Int
  b : Int
  c : Int
  d : Int

def Gamma05 (m : Matrix5) (n : Int) : Prop :=
  m.a * m.d - m.c * m.b = 1 ∧ n ∣ m.c

def GammaConjugate05 (m : Matrix5) : Prop :=
  m.a * m.d - m.c * m.b = 1 ∧ 24 ∣ m.c ∧ 12 ∣ m.b

def TheoremThreeBound5 (n h k : Int) : ℝ :=
  let d : ℝ := (39 + 8 * k : ℝ)
  ((n : ℝ) ^ 6 * (h : ℝ) ^ 5) * d

def claim_1 : Prop :=
  let n : Int := 24
  let h : Int := 12
  let k : Int := 101
  (∀ m : Matrix5, Gamma05 m 288 → GammaConjugate05 m) ∧
  (∀ m : Matrix5, Gamma05 m 288 →
    (24 ∣ m.c ∧ 12 ∣ m.b)) ∧
  TheoremThreeBound5 n h k / 12 < TheoremThreeBound5 n h k

end Audit.A2892s92
