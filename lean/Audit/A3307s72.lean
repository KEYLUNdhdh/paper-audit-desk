import Mathlib

set_option autoImplicit false

namespace Audit.A3307s72

open Filter

def leftProdMem (G : Type) [Group G] (p q : Ultrafilter G) (A : Set G) : Prop :=
  {g : G | {h : G | g * h ∈ A} ∈ q} ∈ p

def rightProdMem (G : Type) [Group G] (p q : Ultrafilter G) (A : Set G) : Prop :=
  {g : G | {h : G | h * g ∈ A} ∈ p} ∈ q

def leftTripleLeft (G : Type) [Group G] (p q r : Ultrafilter G) (A : Set G) : Prop :=
  {b : G | {a : G | {x : G | (b * a) * x ∈ A} ∈ r} ∈ q} ∈ p

def leftTripleRight (G : Type) [Group G] (p q r : Ultrafilter G) (A : Set G) : Prop :=
  {b : G | {c : G | {x : G | c * (b * x) ∈ A} ∈ r} ∈ q} ∈ p

def rightTripleLeft (G : Type) [Group G] (p q r : Ultrafilter G) (A : Set G) : Prop :=
  {b : G | {a : G | {x : G | (x * a) * b ∈ A} ∈ p} ∈ q} ∈ r

def rightTripleRight (G : Type) [Group G] (p q r : Ultrafilter G) (A : Set G) : Prop :=
  {b : G | {c : G | {x : G | x * (c * b) ∈ A} ∈ p} ∈ q} ∈ r

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] (p q r : Ultrafilter G) (A : Set G),
    (leftTripleLeft G p q r A ↔ leftTripleRight G p q r A) ∧
    (rightTripleLeft G p q r A ↔ rightTripleRight G p q r A)

end Audit.A3307s72
