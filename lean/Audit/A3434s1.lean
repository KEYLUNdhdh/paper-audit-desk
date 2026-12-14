import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3434s1

noncomputable def ClaimSigmoid (z : ℝ) : ℝ :=
  1 / (1 + Real.exp (-z))

def ClaimPolicy (α β : Type*) := α → β → ℝ

def ClaimIsPolicy {α β : Type*} [Fintype α] [Fintype β]
    (pi : ClaimPolicy α β) : Prop :=
  (∀ x, (∀ y, 0 ≤ pi x y) ∧ ∑ y, pi x y = 1)

def ClaimIsContextDistribution {α : Type*} [Fintype α]
    (rho : α → ℝ) : Prop :=
  (∀ x, 0 ≤ rho x) ∧ ∑ x, rho x = 1

def ClaimIsActionDistribution {β : Type*} [Fintype β]
    (mu : β → ℝ) : Prop :=
  (∀ y, 0 ≤ mu y) ∧ ∑ y, mu y = 1

noncomputable def ClaimKL {α β : Type*} [Fintype α] [Fintype β]
    (pi ref : ClaimPolicy α β) (x : α) : ℝ :=
  ∑ y, pi x y * Real.log (pi x y / ref x y)

noncomputable def ClaimPsiObjective {α β : Type*} [Fintype α] [Fintype β]
    (rho : α → ℝ) (mu ref : ClaimPolicy α β)
    (pstar : β → β → ℝ) (Psi : ℝ → ℝ) (tau : ℝ)
    (pi : ClaimPolicy α β) : ℝ :=
  ∑ x, rho x *
    ((∑ y, pi x y *
      (∑ y', mu x y' * Psi (pstar y y'))) -
      tau * ClaimKL pi ref x)

noncomputable def ClaimRLHFObjective {α β : Type*} [Fintype α] [Fintype β]
    (rho : α → ℝ) (ref : ClaimPolicy α β)
    (r : β → ℝ) (tau : ℝ)
    (pi : ClaimPolicy α β) : ℝ :=
  ∑ x, rho x *
    ((∑ y, pi x y * r y) - tau * ClaimKL pi ref x)

noncomputable def ClaimDPOPopulationLoss {α β : Type*} [Fintype α] [Fintype β]
    (rho : α → ℝ) (mu ref : ClaimPolicy α β)
    (pstar : β → β → ℝ) (tau : ℝ)
    (pi : ClaimPolicy α β) : ℝ :=
  ∑ x, rho x *
    (∑ y, mu x y *
      (∑ y', mu x y' * pstar y y' *
        Real.log (ClaimSigmoid
          (tau * (Real.log (pi x y / pi x y') -
            Real.log (ref x y / ref x y'))))))

def ClaimArgMax {α β : Type*} [Fintype α] [Fintype β]
    (objective : ClaimPolicy α β → ℝ) : Set (ClaimPolicy α β) :=
  {pi | ClaimIsPolicy pi ∧
    ∀ candidate, ClaimIsPolicy candidate →
      objective pi ≥ objective candidate}

def ClaimArgMin {α β : Type*} [Fintype α] [Fintype β]
    (objective : ClaimPolicy α β → ℝ) : Set (ClaimPolicy α β) :=
  {pi | ClaimIsPolicy pi ∧
    ∀ candidate, ClaimIsPolicy candidate →
      objective pi ≤ objective candidate}

def claim_1 : Prop :=
  ∀ (α β : Type*) [Fintype α] [Fintype β]
    (rho : α → ℝ) (mu ref : ClaimPolicy α β)
    (pstar : β → β → ℝ) (Psi : ℝ → ℝ) (r : β → ℝ) (tau : ℝ),
    ClaimIsContextDistribution rho →
    (∀ x, ClaimIsActionDistribution (mu x)) →
    ClaimIsPolicy ref →
    tau > 0 →
    MonotoneOn Psi (Set.Icc 0 1) →
    (∀ q : ℝ, 0 < q → q < 1 →
      Psi q = Real.log (q / (1 - q))) →
    (∀ y y' : β,
      pstar y y' = ClaimSigmoid (r y - r y')) →
    ClaimArgMax (ClaimPsiObjective rho mu ref pstar Psi tau) =
      ClaimArgMax (ClaimRLHFObjective rho ref r tau) ∧
    ClaimArgMin (ClaimDPOPopulationLoss rho mu ref pstar tau) =
      ClaimArgMax (ClaimRLHFObjective rho ref r tau)

end Audit.A3434s1
