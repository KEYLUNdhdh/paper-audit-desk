import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s72

open Filter Topology
def LeftTrans {G : Type*} [Group G] (g : G) (A : Set G) : Set G :=
  {h : G | g * h ∈ A}
def RightTrans {G : Type*} [Group G] (A : Set G) (g : G) : Set G :=
  {h : G | h * g ∈ A}
def OpL {G : Type*} [Group G] (P Q : Set (Set G)) : Set (Set G) :=
  {A : Set G | {g : G | LeftTrans g A ∈ Q} ∈ P}
def OpR {G : Type*} [Group G] (P Q : Set (Set G)) : Set (Set G) :=
  {A : Set G | {g : G | RightTrans A g ∈ P} ∈ Q}
def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] [Countable G] (p q r : Ultrafilter G),
    OpL (OpL {A : Set G | A ∈ p} {A : Set G | A ∈ q}) {A : Set G | A ∈ r} = OpL {A : Set G | A ∈ p} (OpL {A : Set G | A ∈ q} {A : Set G | A ∈ r}) ∧
    OpR (OpR {A : Set G | A ∈ p} {A : Set G | A ∈ q}) {A : Set G | A ∈ r} = OpR {A : Set G | A ∈ p} (OpR {A : Set G | A ∈ q} {A : Set G | A ∈ r})

end Audit.A3307s72
