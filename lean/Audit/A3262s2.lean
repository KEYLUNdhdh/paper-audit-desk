import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3262s2

def gradeInt {A : Type} (inC : A → Bool) (a : A) : ℤ :=
  if inC a then 1 else 0
def srcZ {V A : Type} (src : A → V) (p : A × ℤ) : V × ℤ :=
  (src p.1, p.2)
def tgtZ {V A : Type} (tgt : A → V) (inC : A → Bool) (p : A × ℤ) : V × ℤ :=
  (tgt p.1, p.2 - gradeInt inC p.1)
def stepStart {V A : Type} (src tgt : A → V) (s : A × Bool) : V :=
  if s.2 then src s.1 else tgt s.1
def stepEnd {V A : Type} (src tgt : A → V) (s : A × Bool) : V :=
  if s.2 then tgt s.1 else src s.1
inductive IsWalk {V A : Type} (src tgt : A → V) : List (A × Bool) → V → V → Prop where
  | nil (x : V) : IsWalk src tgt [] x x
  | cons {x y z : V} {a : A} {b : Bool} {rest : List (A × Bool)}
      (h1 : stepStart src tgt (a, b) = x) (h2 : stepEnd src tgt (a, b) = y)
      (hr : IsWalk src tgt rest y z) : IsWalk src tgt ((a, b) :: rest) x z
def gradeList {A : Type} (inC : A → Bool) : List (A × Bool) → ℤ
  | [] => 0
  | (a, b) :: r => (if b then gradeInt inC a else -gradeInt inC a) + gradeList inC r
def claim_1 : Prop :=
  ∀ (V A : Type) (src tgt : A → V) (inC : A → Bool)
    (x0 y0 : V) (p : List (A × Bool)) (l0 : ℤ),
    IsWalk src tgt p x0 y0 →
    (∃ yt : V × ℤ, ∃! sz : List ((A × ℤ) × Bool),
      IsWalk (srcZ src) (tgtZ tgt inC) sz (x0, l0) yt ∧
      sz.map (fun s => (s.1.1, s.2)) = p) ∧
    (∀ (sz : List ((A × ℤ) × Bool)) (yt : V × ℤ),
      IsWalk (srcZ src) (tgtZ tgt inC) sz (x0, l0) yt →
      sz.map (fun s => (s.1.1, s.2)) = p → x0 = y0 →
      yt = (x0, l0 - gradeList inC p))

end Audit.A3262s2
