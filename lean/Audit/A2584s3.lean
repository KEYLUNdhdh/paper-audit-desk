import Mathlib

set_option autoImplicit false

namespace Audit.A2584s3

def inUnit (x : ℝ) : Prop := x ∈ Set.Icc (0 : ℝ) 1

def IsTNorm (T : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, inUnit x → inUnit y → inUnit (T x y)) ∧
  (∀ x y : ℝ, inUnit x → inUnit y → T x y = T y x) ∧
  (∀ x y z : ℝ, inUnit x → inUnit y → inUnit z → T x (T y z) = T (T x y) z) ∧
  (∀ x y z : ℝ, inUnit x → inUnit y → inUnit z → y ≤ z → T x y ≤ T x z) ∧
  (∀ x : ℝ, inUnit x → T x 1 = x)

def IsGenPseudoHomogeneous (T F : ℝ → ℝ → ℝ) : Prop :=
  IsTNorm T ∧
  (∀ x y : ℝ, inUnit x → inUnit y → inUnit (F x y)) ∧
  (∀ x y lam : ℝ, inUnit x → inUnit y → inUnit lam →
    T (lam * x) (lam * y) = F lam (T x y))

def TM (x y : ℝ) : ℝ := min x y

def CondTM (T : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, inUnit x → inUnit y → T x y = TM x y

def CondProd (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, inUnit x → inUnit y → F x y = x * y

def CondComm (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, inUnit x → inUnit y → F x y = F y x

def CondBoundary (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x : ℝ, inUnit x → F x 1 = x

def claim_1 : Prop :=
  ∀ T F : ℝ → ℝ → ℝ, IsGenPseudoHomogeneous T F →
    ((CondTM T ↔ CondProd F) ∧ (CondProd F ↔ CondComm F) ∧
      (CondComm F ↔ CondBoundary F))

end Audit.A2584s3
