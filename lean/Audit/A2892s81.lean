import Mathlib

set_option autoImplicit false

namespace Audit.A2892s81

structure Matrix2 where
  a : Int
  b : Int
  c : Int
  d : Int

structure QuadForm2 where
  alpha : Int
  beta : Int
  gamma : Int

def QuadValue2 (q : QuadForm2) (x y : Int) : Int :=
  q.alpha * x ^ 2 + q.beta * x * y + q.gamma * y ^ 2

def Discriminant2 (q : QuadForm2) : Int :=
  q.beta ^ 2 - 4 * q.alpha * q.gamma

def PositiveDefinite2 (q : QuadForm2) : Prop :=
  0 < q.alpha ∧ 0 < q.gamma

def Representation2 (q : QuadForm2) (r s n k : Int) (C D : Int) : Prop :=
  PositiveDefinite2 q ∧
    Discriminant2 q = D ∧
    D = 1 - 8 * k ∧
    q.alpha = n * q.alpha ∧
    gcd r (n * s) = 1 ∧
    QuadValue2 q r (n * s) = C

def InQ2 (q : QuadForm2) (r s n k C D : Int) : Prop :=
  Representation2 q r s n k C D

def Gamma02 (m : Matrix2) (n k : Int) : Prop :=
  m.a * m.d - n * m.c * m.b = 1 ∧
    (k = 0 ∨ (k ∣ m.c ∧ k ∣ m.b)) ∧
    ∃ q : Int, m.a * m.c = q * k + m.b * m.d

def MatrixVector2 (m : Matrix2) (r s : Int) : Int × Int :=
  (m.d * r - m.b * s, -m.c * r + m.a * s)

def Automorphism2 (m : Matrix2) (q : QuadForm2) : Prop :=
  m.a * m.d - m.c * m.b = 1 ∧
    Discriminant2 q = Discriminant2 q

def FiniteOrder2 (m : Matrix2) : Prop :=
  ∃ p : Nat, 0 < p ∧
    m.a ^ p = 1 ∧ m.b ^ p = 0 ∧ m.c ^ p = 0 ∧ m.d ^ p = 1

def claim_1 : Prop :=
  ∀ (C D n k : Int), 0 < C ∧ D < 0 →
    ∀ (q : QuadForm2) (r s tr ts : Int),
      InQ2 q r s n k C D ∧ InQ2 q tr ts n k C D →
        ∃ g : Matrix2, Gamma02 g n k ∧ Automorphism2 g q ∧
          MatrixVector2 g r s = (tr, ts) ∧
          (D < 0 → FiniteOrder2 g)

end Audit.A2892s81
