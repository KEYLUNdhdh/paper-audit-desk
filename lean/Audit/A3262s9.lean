import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3262s9

noncomputable def gradeOf {A : Type} (C : Set A) (a : A) : ℤ :=
  by
    classical
    exact if a ∈ C then 1 else 0

def adjChain {A : Type} (R : A → A → Prop) : List A → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => R a b ∧ adjChain R (b :: l)

def isCycle {V A : Type} (s e : A → V) (l : List A) : Prop :=
  l ≠ [] ∧ adjChain (fun a b => e a = s b) l ∧
    ∀ a b, l.head? = some a → l.getLast? = some b → e b = s a

def sufficientlyCyclic {V A : Type} (s e : A → V) (C : Set A) : Prop :=
  ∀ a : A, ∃ l : List A, a ∈ l ∧ isCycle s e l ∧ (l.map (gradeOf C)).sum ≤ 1

def isSourceInQC {V A : Type} (e : A → V) (C : Set A) (x : V) : Prop :=
  ∀ b : A, e b = x → b ∈ C

def isStrictSource {V A : Type} (s e : A → V) (C : Set A) (x : V) : Prop :=
  isSourceInQC e C x ∧ ∀ b : A, s b = x → b ∉ C

def isSinkInQC {V A : Type} (s : A → V) (C : Set A) (x : V) : Prop :=
  ∀ b : A, s b = x → b ∈ C

def isStrictSink {V A : Type} (s e : A → V) (C : Set A) (x : V) : Prop :=
  isSinkInQC s C x ∧ ∀ b : A, e b = x → b ∉ C

def claim_1 : Prop :=
  ∀ (V A : Type) (s e : A → V) (C : Set A),
    sufficientlyCyclic s e C →
      (∀ x : V, isSourceInQC e C x → isStrictSource s e C x) ∧
        (∀ x : V, isSinkInQC s C x → isStrictSink s e C x)

end Audit.A3262s9
