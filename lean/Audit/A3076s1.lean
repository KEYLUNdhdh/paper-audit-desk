import Mathlib

set_option autoImplicit false

namespace Audit.A3076s1

structure PMF (α : Type*) [Fintype α] [DecidableEq α] where
  toFun : α → ℝ
  nonneg : ∀ x, 0 ≤ toFun x
  sum_to_one : ∑ x, toFun x = 1

def MeasurePreserving {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (f : α → β) (m : PMF α) (n : PMF β) : Prop :=
  ∀ y, n.toFun y = ∑ x, m.toFun x * if f x = y then 1 else 0

def AbsolutelyContinuous {α : Type*} [Fintype α] [DecidableEq α]
    (m n : PMF α) : Prop :=
  ∀ x, n.toFun x = 0 → m.toFun x = 0

noncomputable def RelativeEntropy {α : Type*} [Fintype α] [DecidableEq α]
    (m n : PMF α) : ℝ :=
  ∑ x, if m.toFun x = 0 then 0 else
    m.toFun x * (Real.log (m.toFun x) - Real.log (n.toFun x))

def Coupling {X₁ X₂ X₃ : Type*}
    [Fintype X₁] [DecidableEq X₁]
    [Fintype X₂] [DecidableEq X₂]
    [Fintype X₃] [DecidableEq X₃]
    (ψ₁ : X₁ → X₃) (ψ₂ : X₂ → X₃)
    (μ₁ : PMF X₁) (μ₂ : PMF X₂) (μ₃ : PMF X₃)
    (μ : PMF (X₁ × X₂)) : Prop :=
  MeasurePreserving (fun p : X₁ × X₂ => p.1) μ μ₁ ∧
  MeasurePreserving (fun p : X₁ × X₂ => p.2) μ μ₂ ∧
  ∀ p : X₁ × X₂, ψ₁ p.1 = ψ₂ p.2 ∧ μ₃.toFun (ψ₁ p.1) ≠ 0

noncomputable def claim_1 : Prop :=
  ∀ (X₁ X₂ X₃ : Type)
    [Fintype X₁] [DecidableEq X₁]
    [Fintype X₂] [DecidableEq X₂]
    [Fintype X₃] [DecidableEq X₃]
    (ψ₁ : X₁ → X₃) (ψ₂ : X₂ → X₃)
    (μ₁ : PMF X₁) (μ₂ : PMF X₂) (μ₃ : PMF X₃)
    (ν₁ : PMF X₁) (ν₂ : PMF X₂) (ν₃ : PMF X₃)
    (μ : PMF (X₁ × X₂)) (μ₄ : PMF (X₁ × X₂))
    (ν₄ : PMF (X₁ × X₂)),
    Coupling ψ₁ ψ₂ μ₁ μ₂ μ₃ μ →
    MeasurePreserving (fun p : X₁ × X₂ => p.1) ν₄ ν₁ →
    MeasurePreserving (fun p : X₁ × X₂ => p.2) ν₄ ν₂ →
    (∀ p : X₁ × X₂,
      μ₄.toFun p =
        if μ₃.toFun (ψ₁ p.1) = 0 then 0 else
          μ₁.toFun p.1 * μ₂.toFun p.2 / μ₃.toFun (ψ₁ p.1)) →
    (∀ p : X₁ × X₂,
      ν₄.toFun p =
        if ν₃.toFun (ψ₁ p.1) = 0 then 0 else
          ν₁.toFun p.1 * ν₂.toFun p.2 / ν₃.toFun (ψ₁ p.1)) →
    AbsolutelyContinuous μ ν₄ →
    AbsolutelyContinuous μ₄ ν₄ →
    RelativeEntropy μ ν₄ ≥ RelativeEntropy μ₄ ν₄

end Audit.A3076s1
