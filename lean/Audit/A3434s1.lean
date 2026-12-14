import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3434s1

noncomputable def sigmoid (t : ℝ) : ℝ := 1 / (1 + Real.exp (-t))

noncomputable def kl_div {Y : Type*} [Fintype Y] (p q : Y → ℝ) : ℝ :=
  ∑ y, p y * Real.log (p y / q y)

def is_prob_dist {Y : Type*} [Fintype Y] (p : Y → ℝ) : Prop :=
  (∀ y, 0 ≤ p y) ∧ (∑ y, p y = 1)

def is_argmax {Y : Type*} [Fintype Y] (f : (Y → ℝ) → ℝ) (p : Y → ℝ) : Prop :=
  is_prob_dist p ∧ ∀ q, is_prob_dist q → f q ≤ f p

def is_argmin {Y : Type*} [Fintype Y] (f : (Y → ℝ) → ℝ) (p : Y → ℝ) : Prop :=
  is_prob_dist p ∧ ∀ q, is_prob_dist q → f p ≤ f q

noncomputable def Psi (q : ℝ) : ℝ := Real.log (q / (1 - q))

noncomputable def psi_po_obj {Y : Type*} [Fintype Y]
    (p_star : Y → Y → ℝ) (mu : Y → ℝ) (piref : Y → ℝ) (tau : ℝ) (pol : Y → ℝ) : ℝ :=
  (∑ y, pol y * (∑ y', mu y' * Psi (p_star y y'))) - tau * kl_div pol piref

noncomputable def rlhf_obj {Y : Type*} [Fintype Y]
    (r : Y → ℝ) (piref : Y → ℝ) (tau : ℝ) (pol : Y → ℝ) : ℝ :=
  (∑ y, pol y * r y) - tau * kl_div pol piref

noncomputable def dpo_pop_obj {Y : Type*} [Fintype Y]
    (p_star : Y → Y → ℝ) (mu : Y → ℝ) (piref : Y → ℝ) (tau : ℝ) (pol : Y → ℝ) : ℝ :=
  ∑ y, mu y * (∑ y', mu y' *
    (- p_star y y' * Real.log (sigmoid (tau * Real.log (pol y / pol y') - tau * Real.log (piref y / piref y')))))

def claim_1 : Prop :=
  ∀ (Y : Type*) [Fintype Y] [Nonempty Y]
    (p_star : Y → Y → ℝ)
    (mu piref : Y → ℝ)
    (tau : ℝ)
    (h_mu : is_prob_dist mu)
    (h_piref : is_prob_dist piref)
    (h_piref_pos : ∀ y, 0 < piref y)
    (h_tau : 0 < tau)
    (r : Y → ℝ)
    (h_bt : ∀ y y', p_star y y' = sigmoid (r y - r y')),
  ∀ pol : Y → ℝ,
    (is_argmax (psi_po_obj p_star mu piref tau) pol ↔
     is_argmax (rlhf_obj r piref tau) pol) ∧
    (is_argmax (psi_po_obj p_star mu piref tau) pol ↔
     is_argmin (dpo_pop_obj p_star mu piref tau) pol)

end Audit.A3434s1
