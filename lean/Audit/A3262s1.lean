import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3262s1

def gradeInt {A : Type} (inC : A → Bool) (a : A) : ℤ :=
  if inC a then 1 else 0
def srcZ {V A : Type} (src : A → V) (p : A × ℤ) : V × ℤ :=
  (src p.1, p.2)
def tgtZ {V A : Type} (tgt : A → V) (inC : A → Bool) (p : A × ℤ) : V × ℤ :=
  (tgt p.1, p.2 - gradeInt inC p.1)
def claim_1 : Prop :=
  ∀ (V A : Type) (src tgt : A → V) (inC : A → Bool) (x : V) (l : ℤ),
    (∃ e : {p : A × ℤ // srcZ src p = (x, l)} ≃ {a : A // src a = x},
      ∀ p, (e p).1 = p.1.1) ∧
    (∃ e : {p : A × ℤ // tgtZ tgt inC p = (x, l)} ≃ {a : A // tgt a = x},
      ∀ p, (e p).1 = p.1.1)

end Audit.A3262s1
