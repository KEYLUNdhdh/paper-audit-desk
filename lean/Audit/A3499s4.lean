import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3499s4

inductive ExtSym (a : Type)
  | hash
  | dollar
  | chr (x : a)

def extLt (a : Type) [LinearOrder a] : ExtSym a → ExtSym a → Prop
  | ExtSym.hash, ExtSym.hash => False
  | ExtSym.hash, _ => True
  | ExtSym.dollar, ExtSym.hash => False
  | ExtSym.dollar, ExtSym.dollar => False
  | ExtSym.dollar, ExtSym.chr _ => True
  | ExtSym.chr _, ExtSym.hash => False
  | ExtSym.chr _, ExtSym.dollar => False
  | ExtSym.chr x, ExtSym.chr y => x < y

def claim_1 : Prop :=
  ∀ (a : Type) [inst : LinearOrder a] [inst2 : Nonempty a] (w : ℕ) (hw : 1 ≤ w)
    (text : List (ExtSym a))
    (S : Set (List (ExtSym a)))
    (h_prefix_free : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ∀ t, t ≠ [] → s' ≠ s ++ t)
    (f : List (ExtSym a) → List (ExtSym a))
    (hf_in_S : ∀ x, f x ∈ S)
    (hf_is_prefix : ∀ x, ∃ t, x = f x ++ t)
    (hf_len : ∀ x, w < (f x).length)
    (h_comparable : ∀ s ∈ S, ∀ s' ∈ S, ∀ u v : List (ExtSym a),
      List.Lex (extLt a) s s' → List.Lex (extLt a) (s ++ u) (s' ++ v))
    (x x' : List (ExtSym a))
    (hx : (w : ℕ) < x.length ∧ ∃ r, text = r ++ x)
    (hx' : (w : ℕ) < x'.length ∧ ∃ r, text = r ++ x')
    (h : List.Lex (extLt a) (f x) (f x')),
    List.Lex (extLt a) x x'

end Audit.A3499s4
