import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s22

abbrev V3 : Type := Fin 3 → ZMod 2

def funct (f : V3) : V3 →ₗ[ZMod 2] ZMod 2 :=
  ∑ i : Fin 3, f i • LinearMap.proj i

def Hf (f : V3) : Submodule (ZMod 2) V3 :=
  LinearMap.ker (funct f)

def Cf (f : V3) : Submodule (ZMod 2) V3 :=
  if f = 0 then ⊥ else Hf f

def C0set : Set (Submodule (ZMod 2) V3) :=
  {⊥} ∪ (Hf '' {f : V3 | f ≠ 0})

def boxsumC0 (a b : V3) : V3 :=
  a + b

def claim_1 : Prop :=
  Function.Bijective Cf ∧
  Set.range Cf = C0set ∧
  Cf 0 = ⊥ ∧
  Fintype.card V3 = 8 ∧
  (∀ a b : V3, boxsumC0 a b = boxsumC0 b a) ∧
  (∀ a b c : V3, boxsumC0 (boxsumC0 a b) c = boxsumC0 a (boxsumC0 b c)) ∧
  (∀ a : V3, boxsumC0 a 0 = a ∧ boxsumC0 0 a = a) ∧
  (∀ a : V3, boxsumC0 a a = 0) ∧
  (∀ a b : V3, Cf (boxsumC0 a b) = Cf (a + b)) ∧
  (∀ x : V3, addOrderOf x = 2)

end Audit.A3914s22
