import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3499s1

structure ParsingData where
  alphabet : List Char
  windowSize : Nat
  triggerSet : List (List Char)
  text : List Char
  dictionary : List (List Char)

def IsPrefix (x y : List Char) : Prop :=
  ∃ z, y = x ++ z

def IsProperPrefix (x y : List Char) : Prop :=
  x ≠ y ∧ IsPrefix x y

def IsSuffix (x y : List Char) : Prop :=
  ∃ z, y = z ++ x

def IsProperSuffix (x y : List Char) : Prop :=
  x ≠ y ∧ IsSuffix x y

def IsSubstring (x y : List Char) : Prop :=
  ∃ pre post, y = pre ++ x ++ post

def AllSuffixes : List Char → List (List Char)
  | [] => []
  | x :: xs => (x :: xs) :: AllSuffixes xs

def TerminalDollar (w : Nat) : List Char :=
  List.replicate w '$'

def ExtendedTriggers (p : ParsingData) : List (List Char) :=
  p.triggerSet ++
    [List.cons '#' []] ++
    [TerminalDollar p.windowSize]

def AdmissibleDictionaryEntry (p : ParsingData) (d : List Char) : Prop :=
  IsSubstring d (List.cons '#' (p.text ++ TerminalDollar p.windowSize)) ∧
  (∃! q, q ∈ ExtendedTriggers p ∧ IsProperPrefix q d) ∧
  (∃! q, q ∈ ExtendedTriggers p ∧ IsProperSuffix q d) ∧
  ∀ z, IsSubstring z d → z ∈ ExtendedTriggers p →
    ∀ pfx sfx,
      (pfx ∈ ExtendedTriggers p ∧ IsProperPrefix pfx d) →
      (sfx ∈ ExtendedTriggers p ∧ IsProperSuffix sfx d) →
      z = pfx ∨ z = sfx

def ValidParsing (p : ParsingData) : Prop :=
  (∀ e, e ∈ p.triggerSet →
    e.length = p.windowSize ∧
    ∀ c, c ∈ e → c ∈ p.alphabet) ∧
  (∀ d, d ∈ p.dictionary ↔ AdmissibleDictionaryEntry p d)

def SuffixesLongerThan (w : Nat) : List (List Char) → List (List Char)
  | [] => []
  | d :: ds =>
      (AllSuffixes d).filter (fun s => w < s.length) ++
      SuffixesLongerThan w ds

def S (p : ParsingData) : List (List Char) :=
  SuffixesLongerThan p.windowSize p.dictionary

def PrefixFree (xs : List (List Char)) : Prop :=
  ∀ s, s ∈ xs → ∀ t, t ∈ xs → s ≠ t → ¬ IsPrefix s t

def claim_1 : Prop :=
  ∀ p : ParsingData, ValidParsing p → PrefixFree (S p)

end Audit.A3499s1
