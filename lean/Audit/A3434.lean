import Mathlib

set_option autoImplicit false

namespace Audit.A3434

def IsProbDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def IsPosProbDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 < p a) ∧ ∑ a, p a = 1

def PosProbSet (Y : Type*) [Fintype Y] : Set (Y → ℝ) :=
  {π | IsPosProbDist π}

def SameSupportProbSet {Y : Type*} [Fintype Y] (μ : Y → ℝ) : Set (Y → ℝ) :=
  {π | IsProbDist π ∧ Function.support π = Function.support μ}

def PosPolicySet (X Y : Type*) [Fintype X] [Fintype Y] : Set (X → Y → ℝ) :=
  {π | ∀ x, IsPosProbDist (π x)}

noncomputable def sigmoid (z : ℝ) : ℝ :=
  (1 + Real.exp (-z))⁻¹

noncomputable def psiLogit (q : ℝ) : ℝ :=
  Real.log (q / (1 - q))

noncomputable def klDivFin {Y : Type*} [Fintype Y] (π π_ref : Y → ℝ) : ℝ :=
  ∑ y, π y * Real.log (π y / π_ref y)

noncomputable def rlhfObj {Y : Type*} [Fintype Y]
    (r π_ref : Y → ℝ) (τ : ℝ) (π : Y → ℝ) : ℝ :=
  (∑ y, π y * r y) - τ * klDivFin π π_ref

noncomputable def psiPOObj {Y : Type*} [Fintype Y]
    (Ψ : ℝ → ℝ) (p : Y → Y → ℝ) (μ π_ref : Y → ℝ) (τ : ℝ) (π : Y → ℝ) : ℝ :=
  (∑ y, ∑ y', π y * μ y' * Ψ (p y y')) - τ * klDivFin π π_ref

noncomputable def dpoPopObj {Y : Type*} [Fintype Y]
    (p : Y → Y → ℝ) (μ π_ref : Y → ℝ) (τ : ℝ) (π : Y → ℝ) : ℝ :=
  ∑ y, ∑ y', μ y * μ y' *
    (-(p y y' * Real.log (sigmoid (τ * Real.log (π y / π y') - τ * Real.log (π_ref y / π_ref y')))))

noncomputable def prefAgainst {Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (p : Y → Y → ℝ) (y : Y) : ℝ :=
  ∑ y', μ y' * p y y'

noncomputable def hPolicy {Y : Type*} (π π_ref : Y → ℝ) (y y' : Y) : ℝ :=
  Real.log ((π y * π_ref y') / (π y' * π_ref y))

noncomputable def ipoLoss {Y : Type*} [Fintype Y]
    (μ π_ref : Y → ℝ) (p : Y → Y → ℝ) (τ : ℝ) (π : Y → ℝ) : ℝ :=
  ∑ y, ∑ y', μ y * μ y' *
    (hPolicy π π_ref y y' - (prefAgainst μ p y - prefAgainst μ p y') / τ) ^ 2

noncomputable def ipoPopLoss {Y : Type*} [Fintype Y]
    (μ π_ref : Y → ℝ) (p : Y → Y → ℝ) (τ : ℝ) (π : Y → ℝ) : ℝ :=
  ∑ y, ∑ y', μ y * μ y' *
    (p y y' * (hPolicy π π_ref y y' - τ⁻¹) ^ 2 + (1 - p y y') * (hPolicy π π_ref y y') ^ 2)

noncomputable def softmaxPolicy {Y : Type*} [Fintype Y]
    (π_ref g : Y → ℝ) (τ : ℝ) (y : Y) : ℝ :=
  (π_ref y * Real.exp (τ⁻¹ * g y)) / ∑ y', π_ref y' * Real.exp (τ⁻¹ * g y')

noncomputable def ipoOptPolicy {Y : Type*} [Fintype Y]
    (μ π_ref : Y → ℝ) (p : Y → Y → ℝ) (τ : ℝ) : Y → ℝ :=
  softmaxPolicy π_ref (prefAgainst μ p) τ

noncomputable def btPopLoss {X Y : Type*} [Fintype X] [Fintype Y]
    (ρ : X → ℝ) (μ : X → Y → ℝ) (p : X → Y → Y → ℝ) (r : X → Y → ℝ) : ℝ :=
  -(∑ x, ρ x * ∑ y, ∑ y', μ x y * μ x y' * p x y y' * Real.log (sigmoid (r x y - r x y')))

noncomputable def dpoPopCtxObj {X Y : Type*} [Fintype X] [Fintype Y]
    (ρ : X → ℝ) (μ π_ref : X → Y → ℝ) (p : X → Y → Y → ℝ) (τ : ℝ) (π : X → Y → ℝ) : ℝ :=
  -(∑ x, ρ x * ∑ y, ∑ y', μ x y * μ x y' * p x y y' *
    Real.log (sigmoid (τ * Real.log (π x y / π x y') - τ * Real.log (π_ref x y / π_ref x y'))))

noncomputable def rlhfCtxObj {X Y : Type*} [Fintype X] [Fintype Y]
    (ρ : X → ℝ) (π_ref : X → Y → ℝ) (τ : ℝ) (r : X → Y → ℝ) (π : X → Y → ℝ) : ℝ :=
  ∑ x, ρ x * rlhfObj (r x) (π_ref x) τ (π x)

/-- Proposition 1 (as printed, without assuming Supp(mu) = Supp(pi_ref)) -/
def claim_1 : Prop :=
  ∀ (Y : Type) [Fintype Y] [Nonempty Y] (μ π_ref r : Y → ℝ) (τ : ℝ),
    IsProbDist μ → IsPosProbDist π_ref → 0 < τ →
    let p : Y → Y → ℝ := fun y y' => sigmoid (r y - r y')
    ∀ π ∈ PosProbSet Y,
      (IsMaxOn (psiPOObj psiLogit p μ π_ref τ) (PosProbSet Y) π ↔
        IsMaxOn (rlhfObj r π_ref τ) (PosProbSet Y) π) ∧
      (IsMaxOn (rlhfObj r π_ref τ) (PosProbSet Y) π ↔
        IsMinOn (dpoPopObj p μ π_ref τ) (PosProbSet Y) π)

/-- Proposition 1 (intended, with full support Supp(mu) = Supp(pi_ref) = Y) -/
def claim_2 : Prop :=
  ∀ (Y : Type) [Fintype Y] [Nonempty Y] (μ π_ref r : Y → ℝ) (τ : ℝ),
    IsPosProbDist μ → IsPosProbDist π_ref → 0 < τ →
    let p : Y → Y → ℝ := fun y y' => sigmoid (r y - r y')
    let π_star : Y → ℝ := softmaxPolicy π_ref r τ
    π_star ∈ PosProbSet Y ∧
    ∀ π ∈ PosProbSet Y,
      (IsMaxOn (psiPOObj psiLogit p μ π_ref τ) (PosProbSet Y) π ↔ π = π_star) ∧
      (IsMaxOn (rlhfObj r π_ref τ) (PosProbSet Y) π ↔ π = π_star) ∧
      (IsMinOn (dpoPopObj p μ π_ref τ) (PosProbSet Y) π ↔ π = π_star)

/-- Theorem 2 (Uniqueness of Global/Local Optima for IPO loss) -/
def claim_3 : Prop :=
  ∀ (Y : Type) [Fintype Y] (μ π_ref : Y → ℝ) (p : Y → Y → ℝ) (τ : ℝ),
    IsProbDist μ → IsProbDist π_ref →
    Function.support μ = Function.support π_ref → 0 < τ →
    let PiSet := SameSupportProbSet μ
    let π_star := ipoOptPolicy μ π_ref p τ
    π_star ∈ PiSet ∧
    IsMinOn (ipoLoss μ π_ref p τ) PiSet π_star ∧
    (∀ π ∈ PiSet, IsMinOn (ipoLoss μ π_ref p τ) PiSet π → π = π_star) ∧
    (∀ π ∈ PiSet, IsLocalMinOn (ipoLoss μ π_ref p τ) PiSet π → π = π_star)

/-- Proposition 3 (Equivalence of IPO loss and population sampled IPO loss up to a constant) -/
def claim_4 : Prop :=
  ∀ (Y : Type) [Fintype Y] (μ π_ref : Y → ℝ) (p : Y → Y → ℝ) (τ : ℝ),
    IsProbDist μ → IsProbDist π_ref →
    Function.support μ ⊆ Function.support π_ref →
    (∀ y y', p y y' + p y' y = 1) → 0 < τ →
    ∃ C : ℝ, ∀ π, IsProbDist π → Function.support μ ⊆ Function.support π →
      ipoLoss μ π_ref p τ π = ipoPopLoss μ π_ref p τ π + C

/-- Proposition 4 (as printed with population DPO from proof, without Supp(mu) = Supp(pi_ref)) -/
def claim_5 : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (ρ : X → ℝ) (μ π_ref : X → Y → ℝ) (p : X → Y → Y → ℝ) (τ : ℝ) (r : X → Y → ℝ),
    IsPosProbDist ρ → (∀ x, IsProbDist (μ x)) → (∀ x, IsPosProbDist (π_ref x)) →
    (∀ x y y', 0 ≤ p x y y' ∧ p x y y' + p x y' y = 1) → 0 < τ →
    IsMinOn (btPopLoss ρ μ p) Set.univ r →
    ∀ π ∈ PosPolicySet X Y,
      IsMinOn (dpoPopCtxObj ρ μ π_ref p τ) (PosPolicySet X Y) π ↔
      IsMaxOn (rlhfCtxObj ρ π_ref τ r) (PosPolicySet X Y) π

/-- Proposition 4 (intended, with population DPO and full support on mu) -/
def claim_6 : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (ρ : X → ℝ) (μ π_ref : X → Y → ℝ) (p : X → Y → Y → ℝ) (τ : ℝ) (r : X → Y → ℝ),
    IsPosProbDist ρ → (∀ x, IsPosProbDist (μ x)) → (∀ x, IsPosProbDist (π_ref x)) →
    (∀ x y y', 0 ≤ p x y y' ∧ p x y y' + p x y' y = 1) → 0 < τ →
    IsMinOn (btPopLoss ρ μ p) Set.univ r →
    ∀ π ∈ PosPolicySet X Y,
      IsMinOn (dpoPopCtxObj ρ μ π_ref p τ) (PosPolicySet X Y) π ↔
      IsMaxOn (rlhfCtxObj ρ π_ref τ r) (PosPolicySet X Y) π

theorem sigmoid_pos (z : ℝ) : 0 < sigmoid z := by
  unfold sigmoid
  positivity

theorem sigmoid_lt_one (z : ℝ) : sigmoid z < 1 := by
  unfold sigmoid
  have h : 1 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  exact inv_lt_one_of_one_lt₀ h

theorem one_sub_sigmoid (z : ℝ) : 1 - sigmoid z = sigmoid (-z) := by
  unfold sigmoid
  have h1 : 0 < 1 + Real.exp (-z) := by positivity
  have h2 : 0 < 1 + Real.exp (- -z) := by positivity
  have hexp : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [neg_neg]
  field_simp [h1.ne', h2.ne']
  nlinarith

theorem psiLogit_sigmoid (z : ℝ) : psiLogit (sigmoid z) = z := by
  unfold psiLogit
  rw [one_sub_sigmoid]
  unfold sigmoid
  have h1 : 0 < 1 + Real.exp (-z) := by positivity
  have h2 : 0 < 1 + Real.exp (- -z) := by positivity
  have hexp : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hdiv : (1 + Real.exp (-z))⁻¹ / (1 + Real.exp (- -z))⁻¹ = Real.exp z := by
    rw [neg_neg]
    field_simp [h1.ne', h2.ne']
    nlinarith
  rw [hdiv, Real.log_exp]

theorem neg_log_sigmoid (z : ℝ) : -Real.log (sigmoid z) = Real.log (1 + Real.exp (-z)) := by
  simp [sigmoid]

theorem strict_midpoint_log_one_add_exp (a b : ℝ) (hab : a ≠ b) :
    Real.log (1 + Real.exp ((a + b) / 2)) <
      (Real.log (1 + Real.exp a) + Real.log (1 + Real.exp b)) / 2 := by
  have h1 : 0 < 1 + Real.exp ((a + b) / 2) := by positivity
  have ha : 0 < 1 + Real.exp a := by positivity
  have hb : 0 < 1 + Real.exp b := by positivity
  have hne : Real.exp (a / 2) ≠ Real.exp (b / 2) := by
    intro h
    apply hab
    have := Real.exp_injective h
    linarith
  have hsq : 0 < (Real.exp (a / 2) - Real.exp (b / 2)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have he1 : Real.exp (a / 2) ^ 2 = Real.exp a := by
    rw [sq, ← Real.exp_add]; ring_nf
  have he2 : Real.exp (b / 2) ^ 2 = Real.exp b := by
    rw [sq, ← Real.exp_add]; ring_nf
  have he3 : Real.exp (a / 2) * Real.exp (b / 2) = Real.exp ((a + b) / 2) := by
    rw [← Real.exp_add]; ring_nf
  have he4 : Real.exp ((a + b) / 2) ^ 2 = Real.exp a * Real.exp b := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hlt : (1 + Real.exp ((a + b) / 2)) ^ 2 < (1 + Real.exp a) * (1 + Real.exp b) := by
    nlinarith
  have hlog := Real.log_lt_log (by positivity) hlt
  rw [Real.log_pow, Real.log_mul ha.ne' hb.ne'] at hlog
  push_cast at hlog
  linarith

theorem midpoint_log_one_add_exp_le (a b : ℝ) :
    Real.log (1 + Real.exp ((a + b) / 2)) ≤
      (Real.log (1 + Real.exp a) + Real.log (1 + Real.exp b)) / 2 := by
  by_cases hab : a = b
  · subst hab; ring_nf; exact le_rfl
  · exact le_of_lt (strict_midpoint_log_one_add_exp a b hab)

theorem klDivFin_nonneg {Y : Type*} [Fintype Y] {π q : Y → ℝ}
    (hπ : IsPosProbDist π) (hq : IsPosProbDist q) :
    0 ≤ klDivFin π q := by
  unfold klDivFin
  have hterm : ∀ y, π y - q y ≤ π y * Real.log (π y / q y) := by
    intro y
    have hπy : 0 < π y := hπ.1 y
    have hqy : 0 < q y := hq.1 y
    have hlog := Real.log_le_sub_one_of_pos (div_pos hqy hπy)
    have hinv : Real.log (q y / π y) = -Real.log (π y / q y) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hπy.le
    have hdiv : π y * (q y / π y - 1) = q y - π y := by
      field_simp [hπy.ne']
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hterm y)
  rw [Finset.sum_sub_distrib, hπ.2, hq.2, sub_self] at hsum
  exact hsum

theorem klDivFin_eq_zero_iff {Y : Type*} [Fintype Y] {π q : Y → ℝ}
    (hπ : IsPosProbDist π) (hq : IsPosProbDist q) :
    klDivFin π q = 0 ↔ π = q := by
  constructor
  · intro hzero
    unfold klDivFin at hzero
    have hterm : ∀ y, 0 ≤ π y * Real.log (π y / q y) - (π y - q y) := by
      intro y
      have hπy : 0 < π y := hπ.1 y
      have hqy : 0 < q y := hq.1 y
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqy hπy)
      have hinv : Real.log (q y / π y) = -Real.log (π y / q y) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hπy.le
      have hdiv : π y * (q y / π y - 1) = q y - π y := by
        field_simp [hπy.ne']
      linarith
    have hsum0 : ∑ y : Y, (π y * Real.log (π y / q y) - (π y - q y)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hzero, hπ.2, hq.2]
      ring
    have heach := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hterm y)).mp hsum0
    funext y
    have hy := heach y (Finset.mem_univ y)
    have hπy : 0 < π y := hπ.1 y
    have hqy : 0 < q y := hq.1 y
    by_contra hne
    have hne1 : q y / π y ≠ 1 := by
      intro h
      apply hne
      have := (div_eq_one_iff_eq hπy.ne').mp h
      exact this.symm
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hqy hπy) hne1
    have hinv : Real.log (q y / π y) = -Real.log (π y / q y) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hπy
    have hdiv : π y * (q y / π y - 1) = q y - π y := by
      field_simp [hπy.ne']
    linarith
  · intro heq
    subst heq
    unfold klDivFin
    apply Finset.sum_eq_zero
    intro y _
    have hπy : 0 < π y := hπ.1 y
    rw [div_self hπy.ne', Real.log_one, mul_zero]

theorem softmaxPolicy_isPosProbDist {Y : Type*} [Fintype Y] [Nonempty Y]
    {π_ref : Y → ℝ} (h_ref : IsPosProbDist π_ref) (g : Y → ℝ) (τ : ℝ) :
    IsPosProbDist (softmaxPolicy π_ref g τ) := by
  have hZ : 0 < ∑ y' : Y, π_ref y' * Real.exp (τ⁻¹ * g y') := by
    obtain ⟨y0⟩ := ‹Nonempty Y›
    exact Finset.sum_pos (fun y _ => mul_pos (h_ref.1 y) (Real.exp_pos _)) Finset.univ_nonempty
  constructor
  · intro y
    unfold softmaxPolicy
    exact div_pos (mul_pos (h_ref.1 y) (Real.exp_pos _)) hZ
  · unfold softmaxPolicy
    rw [← Finset.sum_div, div_self hZ.ne']

theorem rlhfObj_eq_sub_kl {Y : Type*} [Fintype Y] [Nonempty Y]
    {π π_ref : Y → ℝ} (hπ : IsPosProbDist π) (h_ref : IsPosProbDist π_ref)
    (r : Y → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    rlhfObj r π_ref τ π =
      τ * Real.log (∑ y, π_ref y * Real.exp (τ⁻¹ * r y)) -
        τ * klDivFin π (softmaxPolicy π_ref r τ) := by
  set Z := ∑ y', π_ref y' * Real.exp (τ⁻¹ * r y') with hZ_def
  have hZ : 0 < Z :=
    Finset.sum_pos (fun y _ => mul_pos (h_ref.1 y) (Real.exp_pos _)) Finset.univ_nonempty
  unfold rlhfObj klDivFin softmaxPolicy
  have hterm : ∀ y, π y * r y - τ * (π y * Real.log (π y / π_ref y)) =
      π y * (τ * Real.log Z) - τ * (π y * Real.log (π y / (π_ref y * Real.exp (τ⁻¹ * r y) / Z))) := by
    intro y
    have hπy := hπ.1 y
    have hry := h_ref.1 y
    have hexp := Real.exp_pos (τ⁻¹ * r y)
    have h1 : Real.log (π y / π_ref y) = Real.log (π y) - Real.log (π_ref y) :=
      Real.log_div hπy.ne' hry.ne'
    have h2 : Real.log (π y / (π_ref y * Real.exp (τ⁻¹ * r y) / Z)) =
        Real.log (π y) - (Real.log (π_ref y) + τ⁻¹ * r y - Real.log Z) := by
      rw [Real.log_div hπy.ne' (div_pos (mul_pos hry hexp) hZ).ne',
          Real.log_div (mul_pos hry hexp).ne' hZ.ne',
          Real.log_mul hry.ne' hexp.ne', Real.log_exp]
    rw [h1, h2]
    field_simp [hτ.ne']
    ring
  calc
    (∑ y, π y * r y) - τ * ∑ y, π y * Real.log (π y / π_ref y)
        = ∑ y, (π y * r y - τ * (π y * Real.log (π y / π_ref y))) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ = ∑ y, (π y * (τ * Real.log Z) -
          τ * (π y * Real.log (π y / (π_ref y * Real.exp (τ⁻¹ * r y) / Z)))) := by
          exact Finset.sum_congr rfl (fun y _ => hterm y)
    _ = (∑ y, π y) * (τ * Real.log Z) -
          τ * ∑ y, π y * Real.log (π y / (π_ref y * Real.exp (τ⁻¹ * r y) / Z)) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = τ * Real.log Z - τ * ∑ y, π y * Real.log (π y / (π_ref y * Real.exp (τ⁻¹ * r y) / Z)) := by
          rw [hπ.2, one_mul]

theorem rlhfObj_isMaxOn_iff {Y : Type*} [Fintype Y] [Nonempty Y]
    {π π_ref : Y → ℝ} (hπ : IsPosProbDist π) (h_ref : IsPosProbDist π_ref)
    (r : Y → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IsMaxOn (rlhfObj r π_ref τ) (PosProbSet Y) π ↔ π = softmaxPolicy π_ref r τ := by
  have hstar : IsPosProbDist (softmaxPolicy π_ref r τ) :=
    softmaxPolicy_isPosProbDist h_ref r τ
  constructor
  · intro hmax
    have hle : rlhfObj r π_ref τ (softmaxPolicy π_ref r τ) ≤ rlhfObj r π_ref τ π :=
      hmax hstar
    rw [rlhfObj_eq_sub_kl hstar h_ref r hτ, rlhfObj_eq_sub_kl hπ h_ref r hτ] at hle
    have hkl0 : klDivFin (softmaxPolicy π_ref r τ) (softmaxPolicy π_ref r τ) = 0 :=
      (klDivFin_eq_zero_iff hstar hstar).mpr rfl
    rw [hkl0] at hle
    have hkl_nonneg : 0 ≤ klDivFin π (softmaxPolicy π_ref r τ) :=
      klDivFin_nonneg hπ hstar
    have hkl_le : klDivFin π (softmaxPolicy π_ref r τ) ≤ 0 := by nlinarith
    have hkl_eq : klDivFin π (softmaxPolicy π_ref r τ) = 0 := le_antisymm hkl_le hkl_nonneg
    exact (klDivFin_eq_zero_iff hπ hstar).mp hkl_eq
  · intro heq
    subst heq
    intro π' hπ'
    show rlhfObj r π_ref τ π' ≤ rlhfObj r π_ref τ (softmaxPolicy π_ref r τ)
    rw [rlhfObj_eq_sub_kl hπ' h_ref r hτ, rlhfObj_eq_sub_kl hstar h_ref r hτ]
    have hkl0 : klDivFin (softmaxPolicy π_ref r τ) (softmaxPolicy π_ref r τ) = 0 :=
      (klDivFin_eq_zero_iff hstar hstar).mpr rfl
    have hkl_nonneg : 0 ≤ klDivFin π' (softmaxPolicy π_ref r τ) :=
      klDivFin_nonneg hπ' hstar
    rw [hkl0]
    nlinarith

theorem sum_prefAgainst_eq_half {Y : Type*} [Fintype Y] {μ : Y → ℝ} {p : Y → Y → ℝ}
    (hμ : IsProbDist μ) (hp : ∀ y y', p y y' + p y' y = 1) :
    ∑ y, μ y * prefAgainst μ p y = 1 / 2 := by
  unfold prefAgainst
  have h1 : ∑ y, μ y * ∑ y', μ y' * p y y' = ∑ y, ∑ y', μ y * μ y' * p y y' := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y' _ => by ring)
  have h2 : ∑ y, ∑ y', μ y * μ y' * p y y' = ∑ y, ∑ y', μ y * μ y' * p y' y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => by ring))
  have h3 : (∑ y, ∑ y', μ y * μ y' * p y y') + (∑ y, ∑ y', μ y * μ y' * p y' y) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ y, (∑ y', μ y * μ y' * p y y') + (∑ y', μ y * μ y' * p y' y) = μ y := by
      intro y
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ y', μ y * μ y' * p y y' + μ y * μ y' * p y' y = μ y * μ y' := by
        intro y'
        have := hp y y'
        calc μ y * μ y' * p y y' + μ y * μ y' * p y' y
            = μ y * μ y' * (p y y' + p y' y) := by ring
          _ = μ y * μ y' * 1 := by rw [this]
          _ = μ y * μ y' := by ring
      rw [Finset.sum_congr rfl (fun y' _ => hterm y'), ← Finset.mul_sum, hμ.2, mul_one]
    rw [Finset.sum_congr rfl (fun y _ => hinner y), hμ.2]
  linarith

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  let μ : Fin 2 → ℝ := ![1, 0]
  let π_ref : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let r : Fin 2 → ℝ := ![0, 0]
  let π : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  have hμ : IsProbDist μ := by
    constructor
    · intro i; fin_cases i <;> norm_num [μ]
    · norm_num [Fin.sum_univ_two, μ]
  have h_ref : IsPosProbDist π_ref := by
    constructor
    · intro i; fin_cases i <;> norm_num [π_ref]
    · norm_num [Fin.sum_univ_two, π_ref]
  have hπ : π ∈ PosProbSet (Fin 2) := by
    constructor
    · intro i; fin_cases i <;> norm_num [π]
    · norm_num [Fin.sum_univ_two, π]
  have hclaim := (h (Fin 2) μ π_ref r 1 hμ h_ref one_pos π hπ).2
  have hdpo : IsMinOn (dpoPopObj (fun y y' => sigmoid (r y - r y')) μ π_ref 1)
      (PosProbSet (Fin 2)) π := by
    intro π' hπ'
    show dpoPopObj (fun y y' => sigmoid (r y - r y')) μ π_ref 1 π ≤
      dpoPopObj (fun y y' => sigmoid (r y - r y')) μ π_ref 1 π'
    have hval : ∀ q ∈ PosProbSet (Fin 2),
        dpoPopObj (fun y y' => sigmoid (r y - r y')) μ π_ref 1 q =
          -(sigmoid 0 * Real.log (sigmoid 0)) := by
      intro q hq
      have hq0 : (q 0) ≠ 0 := (hq.1 0).ne'
      unfold dpoPopObj
      simp [Fin.sum_univ_two, μ, π_ref, r, hq0]
    rw [hval π hπ, hval π' hπ']
  have hmax : IsMaxOn (rlhfObj r π_ref 1) (PosProbSet (Fin 2)) π := hclaim.mpr hdpo
  have heq : π = softmaxPolicy π_ref r 1 := (rlhfObj_isMaxOn_iff hπ h_ref r one_pos).mp hmax
  have h0 := congr_fun heq 0
  unfold softmaxPolicy at h0
  simp [Fin.sum_univ_two, π, π_ref, r] at h0
  norm_num at h0
theorem softmaxPolicy_log_ratio {Y : Type*} [Fintype Y] [Nonempty Y]
    {π π_ref : Y → ℝ} (hπ : IsPosProbDist π) (h_ref : IsPosProbDist π_ref)
    {τ : ℝ} (hτ : 0 < τ) :
    softmaxPolicy π_ref (fun y => τ * Real.log (π y / π_ref y)) τ = π := by
  funext y
  unfold softmaxPolicy
  have hterm : ∀ z, π_ref z * Real.exp (τ⁻¹ * (τ * Real.log (π z / π_ref z))) = π z := by
    intro z
    have hcancel : τ⁻¹ * (τ * Real.log (π z / π_ref z)) = Real.log (π z / π_ref z) := by
      field_simp [hτ.ne']
    rw [hcancel, Real.exp_log (div_pos (hπ.1 z) (h_ref.1 z))]
    field_simp [(h_ref.1 z).ne']
  rw [hterm y, Finset.sum_congr rfl (fun z _ => hterm z), hπ.2, div_one]

theorem softmaxPolicy_log_diff {Y : Type*} [Fintype Y] [Nonempty Y]
    {π_ref : Y → ℝ} (h_ref : IsPosProbDist π_ref) (r : Y → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (y y' : Y) :
    τ * Real.log (softmaxPolicy π_ref r τ y / softmaxPolicy π_ref r τ y') -
      τ * Real.log (π_ref y / π_ref y') = r y - r y' := by
  set Z := ∑ z, π_ref z * Real.exp (τ⁻¹ * r z)
  have hZ : 0 < Z :=
    Finset.sum_pos (fun z _ => mul_pos (h_ref.1 z) (Real.exp_pos _)) Finset.univ_nonempty
  unfold softmaxPolicy
  have hy := h_ref.1 y
  have hy' := h_ref.1 y'
  have hey := Real.exp_pos (τ⁻¹ * r y)
  have hey' := Real.exp_pos (τ⁻¹ * r y')
  have hdiv : (π_ref y * Real.exp (τ⁻¹ * r y) / Z) / (π_ref y' * Real.exp (τ⁻¹ * r y') / Z) =
      (π_ref y / π_ref y') * Real.exp (τ⁻¹ * (r y - r y')) := by
    rw [mul_sub, Real.exp_sub]
    field_simp [hZ.ne', hy'.ne', hey'.ne']
  rw [hdiv, Real.log_mul (div_pos hy hy').ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hτ.ne']
  ring

theorem softmaxPolicy_eq_of_diff_eq {Y : Type*} [Fintype Y] [Nonempty Y]
    {π_ref : Y → ℝ} (h_ref : IsPosProbDist π_ref) {r1 r2 : Y → ℝ} {τ : ℝ}
    (hdiff : ∀ y y', r1 y - r1 y' = r2 y - r2 y') :
    softmaxPolicy π_ref r1 τ = softmaxPolicy π_ref r2 τ := by
  obtain ⟨y0⟩ := ‹Nonempty Y›
  set c := r1 y0 - r2 y0
  have hr : ∀ y, r1 y = r2 y + c := by
    intro y
    have := hdiff y y0
    linarith
  funext y
  unfold softmaxPolicy
  have hexp : ∀ z, π_ref z * Real.exp (τ⁻¹ * r1 z) =
      Real.exp (τ⁻¹ * c) * (π_ref z * Real.exp (τ⁻¹ * r2 z)) := by
    intro z
    rw [hr z, mul_add, Real.exp_add]
    ring
  rw [hexp y, Finset.sum_congr rfl (fun z _ => hexp z), ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

theorem dpoPopCtxObj_softmax_eq_btPopLoss {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (ρ : X → ℝ) (μ π_ref : X → Y → ℝ) (p : X → Y → Y → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (h_ref : ∀ x, IsPosProbDist (π_ref x)) (r : X → Y → ℝ) :
    dpoPopCtxObj ρ μ π_ref p τ (fun x => softmaxPolicy (π_ref x) (r x) τ) =
      btPopLoss ρ μ p r := by
  unfold dpoPopCtxObj btPopLoss
  refine congrArg Neg.neg (Finset.sum_congr rfl fun x _ => congrArg (ρ x * ·) ?_)
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [softmaxPolicy_log_diff (h_ref x) (r x) hτ y y']

theorem dpoPopCtxObj_eq_btPopLoss_log_ratio {X Y : Type*} [Fintype X] [Fintype Y]
    (ρ : X → ℝ) (μ π_ref : X → Y → ℝ) (p : X → Y → Y → ℝ) (τ : ℝ)
    (h_ref : ∀ x, IsPosProbDist (π_ref x)) {π : X → Y → ℝ} (hπ : ∀ x, IsPosProbDist (π x)) :
    dpoPopCtxObj ρ μ π_ref p τ π =
      btPopLoss ρ μ p (fun x y => τ * Real.log (π x y / π_ref x y)) := by
  unfold dpoPopCtxObj btPopLoss
  refine congrArg Neg.neg (Finset.sum_congr rfl fun x _ => congrArg (ρ x * ·) ?_)
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  have h1 := (hπ x).1 y
  have h2 := (hπ x).1 y'
  have h3 := (h_ref x).1 y
  have h4 := (h_ref x).1 y'
  have hlog : τ * Real.log (π x y / π x y') - τ * Real.log (π_ref x y / π_ref x y') =
      τ * Real.log (π x y / π_ref x y) - τ * Real.log (π x y' / π_ref x y') := by
    rw [Real.log_div h1.ne' h2.ne', Real.log_div h3.ne' h4.ne',
        Real.log_div h1.ne' h3.ne', Real.log_div h2.ne' h4.ne']
    ring
  rw [hlog]

theorem btPair_midpoint_le {q1 q2 : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (a b : ℝ) :
    -(q1 * Real.log (sigmoid ((a + b) / 2)) + q2 * Real.log (sigmoid (-((a + b) / 2)))) ≤
      (-(q1 * Real.log (sigmoid a) + q2 * Real.log (sigmoid (-a))) +
       -(q1 * Real.log (sigmoid b) + q2 * Real.log (sigmoid (-b)))) / 2 := by
  have hrew : ∀ t, -(q1 * Real.log (sigmoid t) + q2 * Real.log (sigmoid (-t))) =
      q1 * Real.log (1 + Real.exp (-t)) + q2 * Real.log (1 + Real.exp t) := by
    intro t
    have h1 := neg_log_sigmoid t
    have h2 := neg_log_sigmoid (-t)
    rw [neg_neg] at h2
    calc -(q1 * Real.log (sigmoid t) + q2 * Real.log (sigmoid (-t)))
        = q1 * (-Real.log (sigmoid t)) + q2 * (-Real.log (sigmoid (-t))) := by ring
      _ = q1 * Real.log (1 + Real.exp (-t)) + q2 * Real.log (1 + Real.exp t) := by rw [h1, h2]
  rw [hrew ((a + b) / 2), hrew a, hrew b]
  have hm1 := midpoint_log_one_add_exp_le (-a) (-b)
  have hm2 := midpoint_log_one_add_exp_le a b
  have harg : (-a + -b) / 2 = -((a + b) / 2) := by ring
  rw [harg] at hm1
  have hmul1 := mul_le_mul_of_nonneg_left hm1 hq1
  have hmul2 := mul_le_mul_of_nonneg_left hm2 hq2
  linarith

theorem btPair_midpoint_lt {q1 q2 : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hqsum : q1 + q2 = 1)
    {a b : ℝ} (hab : a ≠ b) :
    -(q1 * Real.log (sigmoid ((a + b) / 2)) + q2 * Real.log (sigmoid (-((a + b) / 2)))) <
      (-(q1 * Real.log (sigmoid a) + q2 * Real.log (sigmoid (-a))) +
       -(q1 * Real.log (sigmoid b) + q2 * Real.log (sigmoid (-b)))) / 2 := by
  have hrew : ∀ t, -(q1 * Real.log (sigmoid t) + q2 * Real.log (sigmoid (-t))) =
      q1 * Real.log (1 + Real.exp (-t)) + q2 * Real.log (1 + Real.exp t) := by
    intro t
    have h1 := neg_log_sigmoid t
    have h2 := neg_log_sigmoid (-t)
    rw [neg_neg] at h2
    calc -(q1 * Real.log (sigmoid t) + q2 * Real.log (sigmoid (-t)))
        = q1 * (-Real.log (sigmoid t)) + q2 * (-Real.log (sigmoid (-t))) := by ring
      _ = q1 * Real.log (1 + Real.exp (-t)) + q2 * Real.log (1 + Real.exp t) := by rw [h1, h2]
  rw [hrew ((a + b) / 2), hrew a, hrew b]
  have hm1 := strict_midpoint_log_one_add_exp (-a) (-b) (by intro h; exact hab (neg_inj.mp h))
  have hm2 := strict_midpoint_log_one_add_exp a b hab
  have harg : (-a + -b) / 2 = -((a + b) / 2) := by ring
  rw [harg] at hm1
  rcases eq_or_lt_of_le hq1 with rfl | hq1_pos
  · have hq2_eq : q2 = 1 := by linarith
    subst hq2_eq
    linarith
  · have hmul1 := mul_lt_mul_of_pos_left hm1 hq1_pos
    have hmul2 := mul_le_mul_of_nonneg_left hm2.le hq2
    linarith

theorem btPopLoss_symm_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (ρ : X → ℝ) (μ : X → Y → ℝ) (p : X → Y → Y → ℝ) (r : X → Y → ℝ) :
    2 * btPopLoss ρ μ p r =
      ∑ x, ρ x * ∑ y, ∑ y', μ x y * μ x y' *
        (-(p x y y' * Real.log (sigmoid (r x y - r x y')) +
           p x y' y * Real.log (sigmoid (-(r x y - r x y'))))) := by
  unfold btPopLoss
  have hswap : ∀ x,
      (∑ y, ∑ y', μ x y * μ x y' * p x y y' * Real.log (sigmoid (r x y - r x y'))) =
      (∑ y, ∑ y', μ x y * μ x y' * p x y' y * Real.log (sigmoid (-(r x y - r x y')))) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => ?_))
    have hsub : r x y' - r x y = -(r x y - r x y') := by ring
    rw [hsub]
    ring
  have hadd : ∀ x,
      -(2 * ∑ y, ∑ y', μ x y * μ x y' * p x y y' * Real.log (sigmoid (r x y - r x y'))) =
      ∑ y, ∑ y', μ x y * μ x y' *
        (-(p x y y' * Real.log (sigmoid (r x y - r x y')) +
           p x y' y * Real.log (sigmoid (-(r x y - r x y'))))) := by
    intro x
    have h2 : 2 * ∑ y, ∑ y', μ x y * μ x y' * p x y y' * Real.log (sigmoid (r x y - r x y')) =
        (∑ y, ∑ y', μ x y * μ x y' * p x y y' * Real.log (sigmoid (r x y - r x y'))) +
        (∑ y, ∑ y', μ x y * μ x y' * p x y' y * Real.log (sigmoid (-(r x y - r x y')))) := by
      rw [← hswap x]; ring
    rw [h2, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun y' _ => by ring)
  calc
    2 * -(∑ x, ρ x * ∑ y, ∑ y', μ x y * μ x y' * p x y y' * Real.log (sigmoid (r x y - r x y')))
        = ∑ x, ρ x * -(2 * ∑ y, ∑ y', μ x y * μ x y' * p x y y' * Real.log (sigmoid (r x y - r x y'))) := by
          rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun x _ => by ring)
    _ = ∑ x, ρ x * ∑ y, ∑ y', μ x y * μ x y' *
          (-(p x y y' * Real.log (sigmoid (r x y - r x y')) +
             p x y' y * Real.log (sigmoid (-(r x y - r x y'))))) := by
          refine Finset.sum_congr rfl (fun x _ => by rw [hadd x])

theorem btPopLoss_min_diff_eq {X Y : Type*} [Fintype X] [Fintype Y]
    {ρ : X → ℝ} {μ : X → Y → ℝ} {p : X → Y → Y → ℝ} {r1 r2 : X → Y → ℝ}
    (hρ : IsPosProbDist ρ) (hμ : ∀ x, IsPosProbDist (μ x))
    (hp : ∀ x y y', 0 ≤ p x y y' ∧ p x y y' + p x y' y = 1)
    (hr1 : IsMinOn (btPopLoss ρ μ p) Set.univ r1)
    (hr2 : IsMinOn (btPopLoss ρ μ p) Set.univ r2) :
    ∀ x y y', r1 x y - r1 x y' = r2 x y - r2 x y' := by
  intro x0 y0 y0'
  by_contra hne
  let rmid : X → Y → ℝ := fun x y => (r1 x y + r2 x y) / 2
  have hmin1 : btPopLoss ρ μ p r1 ≤ btPopLoss ρ μ p rmid := hr1 (Set.mem_univ rmid)
  have hmin2 : btPopLoss ρ μ p r2 ≤ btPopLoss ρ μ p rmid := hr2 (Set.mem_univ rmid)
  have hge : 2 * btPopLoss ρ μ p rmid ≥ btPopLoss ρ μ p r1 + btPopLoss ρ μ p r2 := by linarith
  have hstrict : 2 * btPopLoss ρ μ p rmid < btPopLoss ρ μ p r1 + btPopLoss ρ μ p r2 := by
    have hmul2 : 2 * (2 * btPopLoss ρ μ p rmid) < 2 * (btPopLoss ρ μ p r1 + btPopLoss ρ μ p r2) := by
      rw [mul_add, btPopLoss_symm_eq, btPopLoss_symm_eq, btPopLoss_symm_eq]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x0, Finset.mem_univ x0, ?_⟩
      · have hinner_le : ∀ y, ∑ y', μ x y * μ x y' *
            (-(p x y y' * Real.log (sigmoid (rmid x y - rmid x y')) +
               p x y' y * Real.log (sigmoid (-(rmid x y - rmid x y'))))) ≤
            (∑ y', μ x y * μ x y' *
              (-(p x y y' * Real.log (sigmoid (r1 x y - r1 x y')) +
                 p x y' y * Real.log (sigmoid (-(r1 x y - r1 x y'))))) +
             ∑ y', μ x y * μ x y' *
              (-(p x y y' * Real.log (sigmoid (r2 x y - r2 x y')) +
                 p x y' y * Real.log (sigmoid (-(r2 x y - r2 x y')))))) / 2 := by
          intro y
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_le_sum (fun y' _ => ?_)
          have hmid_eq : rmid x y - rmid x y' = ((r1 x y - r1 x y') + (r2 x y - r2 x y')) / 2 := by
            simp only [rmid]; ring
          rw [hmid_eq]
          have hle := btPair_midpoint_le (hp x y y').1 (hp x y' y).1 (r1 x y - r1 x y') (r2 x y - r2 x y')
          have hw : 0 ≤ μ x y * μ x y' := mul_nonneg ((hμ x).1 y).le ((hμ x).1 y').le
          have := mul_le_mul_of_nonneg_left hle hw
          linarith
        have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hinner_le y)
        rw [← Finset.sum_div, Finset.sum_add_distrib] at hsum_le
        have hρx : 0 ≤ ρ x := (hρ.1 x).le
        have := mul_le_mul_of_nonneg_left hsum_le hρx
        linarith
      · have hinner_le : ∀ y, ∑ y', μ x0 y * μ x0 y' *
            (-(p x0 y y' * Real.log (sigmoid (rmid x0 y - rmid x0 y')) +
               p x0 y' y * Real.log (sigmoid (-(rmid x0 y - rmid x0 y'))))) ≤
            (∑ y', μ x0 y * μ x0 y' *
              (-(p x0 y y' * Real.log (sigmoid (r1 x0 y - r1 x0 y')) +
                 p x0 y' y * Real.log (sigmoid (-(r1 x0 y - r1 x0 y'))))) +
             ∑ y', μ x0 y * μ x0 y' *
              (-(p x0 y y' * Real.log (sigmoid (r2 x0 y - r2 x0 y')) +
                 p x0 y' y * Real.log (sigmoid (-(r2 x0 y - r2 x0 y')))))) / 2 := by
          intro y
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_le_sum (fun y' _ => ?_)
          have hmid_eq : rmid x0 y - rmid x0 y' = ((r1 x0 y - r1 x0 y') + (r2 x0 y - r2 x0 y')) / 2 := by
            simp only [rmid]; ring
          rw [hmid_eq]
          have hle := btPair_midpoint_le (hp x0 y y').1 (hp x0 y' y).1 (r1 x0 y - r1 x0 y') (r2 x0 y - r2 x0 y')
          have hw : 0 ≤ μ x0 y * μ x0 y' := mul_nonneg ((hμ x0).1 y).le ((hμ x0).1 y').le
          have := mul_le_mul_of_nonneg_left hle hw
          linarith
        have hinner_lt : ∑ y', μ x0 y0 * μ x0 y' *
            (-(p x0 y0 y' * Real.log (sigmoid (rmid x0 y0 - rmid x0 y')) +
               p x0 y' y0 * Real.log (sigmoid (-(rmid x0 y0 - rmid x0 y'))))) <
            (∑ y', μ x0 y0 * μ x0 y' *
              (-(p x0 y0 y' * Real.log (sigmoid (r1 x0 y0 - r1 x0 y')) +
                 p x0 y' y0 * Real.log (sigmoid (-(r1 x0 y0 - r1 x0 y'))))) +
             ∑ y', μ x0 y0 * μ x0 y' *
              (-(p x0 y0 y' * Real.log (sigmoid (r2 x0 y0 - r2 x0 y')) +
                 p x0 y' y0 * Real.log (sigmoid (-(r2 x0 y0 - r2 x0 y')))))) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_lt_sum (fun y' _ => ?_) ⟨y0', Finset.mem_univ y0', ?_⟩
          · have hmid_eq : rmid x0 y0 - rmid x0 y' = ((r1 x0 y0 - r1 x0 y') + (r2 x0 y0 - r2 x0 y')) / 2 := by
              simp only [rmid]; ring
            rw [hmid_eq]
            have hle := btPair_midpoint_le (hp x0 y0 y').1 (hp x0 y' y0).1 (r1 x0 y0 - r1 x0 y') (r2 x0 y0 - r2 x0 y')
            have hw : 0 ≤ μ x0 y0 * μ x0 y' := mul_nonneg ((hμ x0).1 y0).le ((hμ x0).1 y').le
            have := mul_le_mul_of_nonneg_left hle hw
            linarith
          · have hmid_eq : rmid x0 y0 - rmid x0 y0' = ((r1 x0 y0 - r1 x0 y0') + (r2 x0 y0 - r2 x0 y0')) / 2 := by
              simp only [rmid]; ring
            rw [hmid_eq]
            have hlt := btPair_midpoint_lt (hp x0 y0 y0').1 (hp x0 y0' y0).1 (hp x0 y0 y0').2 hne
            have hw : 0 < μ x0 y0 * μ x0 y0' := mul_pos ((hμ x0).1 y0) ((hμ x0).1 y0')
            have := mul_lt_mul_of_pos_left hlt hw
            linarith
        have hsum_lt := Finset.sum_lt_sum (s := Finset.univ) (fun y _ => hinner_le y)
          ⟨y0, Finset.mem_univ y0, hinner_lt⟩
        rw [← Finset.sum_div, Finset.sum_add_distrib] at hsum_lt
        have hρx0 : 0 < ρ x0 := hρ.1 x0
        have := mul_lt_mul_of_pos_left hsum_lt hρx0
        linarith
    linarith
  linarith

theorem rlhfCtxObj_isMaxOn_iff {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    {ρ : X → ℝ} (hρ : IsPosProbDist ρ) {π_ref : X → Y → ℝ} (h_ref : ∀ x, IsPosProbDist (π_ref x))
    {τ : ℝ} (hτ : 0 < τ) (r : X → Y → ℝ) {π : X → Y → ℝ} (hπ : π ∈ PosPolicySet X Y) :
    IsMaxOn (rlhfCtxObj ρ π_ref τ r) (PosPolicySet X Y) π ↔
      π = fun x => softmaxPolicy (π_ref x) (r x) τ := by
  let π_star : X → Y → ℝ := fun x => softmaxPolicy (π_ref x) (r x) τ
  have hstar : π_star ∈ PosPolicySet X Y := fun x => softmaxPolicy_isPosProbDist (h_ref x) (r x) τ
  have hle_each : ∀ (q : X → Y → ℝ), q ∈ PosPolicySet X Y → ∀ x,
      rlhfObj (r x) (π_ref x) τ (q x) ≤ rlhfObj (r x) (π_ref x) τ (π_star x) := by
    intro q hq x
    have hmax_x := (rlhfObj_isMaxOn_iff (hstar x) (h_ref x) (r x) hτ).mpr rfl
    exact hmax_x (hq x)
  constructor
  · intro hmax
    have hge : rlhfCtxObj ρ π_ref τ r π_star ≤ rlhfCtxObj ρ π_ref τ r π := hmax hstar
    unfold rlhfCtxObj at hge
    have hdiff_nonneg : ∀ x, 0 ≤ ρ x * (rlhfObj (r x) (π_ref x) τ (π_star x) - rlhfObj (r x) (π_ref x) τ (π x)) := by
      intro x
      exact mul_nonneg (hρ.1 x).le (sub_nonneg.mpr (hle_each π hπ x))
    have hsum_le : ∑ x, ρ x * (rlhfObj (r x) (π_ref x) τ (π_star x) - rlhfObj (r x) (π_ref x) τ (π x)) ≤ 0 := by
      have : ∑ x, ρ x * (rlhfObj (r x) (π_ref x) τ (π_star x) - rlhfObj (r x) (π_ref x) τ (π x)) =
          (∑ x, ρ x * rlhfObj (r x) (π_ref x) τ (π_star x)) - (∑ x, ρ x * rlhfObj (r x) (π_ref x) τ (π x)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun x _ => by ring)
      linarith
    have hsum_eq : ∑ x, ρ x * (rlhfObj (r x) (π_ref x) τ (π_star x) - rlhfObj (r x) (π_ref x) τ (π x)) = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg (fun x _ => hdiff_nonneg x))
    have heach0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hdiff_nonneg x)).mp hsum_eq
    funext x
    have hx := heach0 x (Finset.mem_univ x)
    have hsub0 : rlhfObj (r x) (π_ref x) τ (π_star x) - rlhfObj (r x) (π_ref x) τ (π x) = 0 :=
      (mul_eq_zero.mp hx).resolve_left (hρ.1 x).ne'
    have hmax_x : IsMaxOn (rlhfObj (r x) (π_ref x) τ) (PosProbSet Y) (π x) := by
      intro q hq
      simp only [Set.mem_setOf_eq]
      have h1 := ((rlhfObj_isMaxOn_iff (hstar x) (h_ref x) (r x) hτ).mpr rfl) hq
      simp only [Set.mem_setOf_eq] at h1
      linarith
    exact (rlhfObj_isMaxOn_iff (hπ x) (h_ref x) (r x) hτ).mp hmax_x
  · intro heq
    subst heq
    intro q hq
    simp only [Set.mem_setOf_eq]
    unfold rlhfCtxObj
    exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hle_each q hq x) (hρ.1 x).le)

theorem prove_claim_6 : claim_6 := by
  intro X Y _ _ _ _ ρ μ π_ref p τ r hρ hμ h_ref hp hτ hrmin π hπ
  let π_star : X → Y → ℝ := fun x => softmaxPolicy (π_ref x) (r x) τ
  have hstar : π_star ∈ PosPolicySet X Y := fun x => softmaxPolicy_isPosProbDist (h_ref x) (r x) τ
  rw [rlhfCtxObj_isMaxOn_iff hρ h_ref hτ r hπ]
  constructor
  · intro hdpo
    let r_π : X → Y → ℝ := fun x y => τ * Real.log (π x y / π_ref x y)
    have hrπ_min : IsMinOn (btPopLoss ρ μ p) Set.univ r_π := by
      intro r' _
      simp only [Set.mem_setOf_eq]
      have h1 : btPopLoss ρ μ p r_π = dpoPopCtxObj ρ μ π_ref p τ π :=
        (dpoPopCtxObj_eq_btPopLoss_log_ratio ρ μ π_ref p τ h_ref hπ).symm
      have h2 : btPopLoss ρ μ p r' =
          dpoPopCtxObj ρ μ π_ref p τ (fun x => softmaxPolicy (π_ref x) (r' x) τ) :=
        (dpoPopCtxObj_softmax_eq_btPopLoss ρ μ π_ref p hτ h_ref r').symm
      rw [h1, h2]
      exact hdpo (fun x => softmaxPolicy_isPosProbDist (h_ref x) (r' x) τ)
    have hdiff := btPopLoss_min_diff_eq hρ hμ hp hrπ_min hrmin
    funext x
    have hback := softmaxPolicy_log_ratio (hπ x) (h_ref x) hτ
    have heq_sm := softmaxPolicy_eq_of_diff_eq (h_ref x) (τ := τ) (hdiff x)
    exact hback.symm.trans heq_sm
  · intro heq
    subst heq
    intro q hq
    simp only [Set.mem_setOf_eq]
    rw [dpoPopCtxObj_softmax_eq_btPopLoss ρ μ π_ref p hτ h_ref r,
        dpoPopCtxObj_eq_btPopLoss_log_ratio ρ μ π_ref p τ h_ref hq]
    exact hrmin (Set.mem_univ _)

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  let ρ : Unit → ℝ := fun _ => 1
  let μ : Unit → Fin 2 → ℝ := fun _ => ![1, 0]
  let π_ref : Unit → Fin 2 → ℝ := fun _ => ![1 / 2, 1 / 2]
  let p : Unit → Fin 2 → Fin 2 → ℝ := fun _ _ _ => 1 / 2
  let r : Unit → Fin 2 → ℝ := fun _ _ => 0
  let π : Unit → Fin 2 → ℝ := fun _ => ![1 / 4, 3 / 4]
  have hρ : IsPosProbDist ρ := by
    constructor
    · intro _; norm_num [ρ]
    · simp [ρ]
  have hμ : ∀ x, IsProbDist (μ x) := by
    intro _
    constructor
    · intro i; fin_cases i <;> norm_num [μ]
    · norm_num [Fin.sum_univ_two, μ]
  have h_ref : ∀ x, IsPosProbDist (π_ref x) := by
    intro _
    constructor
    · intro i; fin_cases i <;> norm_num [π_ref]
    · norm_num [Fin.sum_univ_two, π_ref]
  have hp : ∀ x y y', 0 ≤ p x y y' ∧ p x y y' + p x y' y = 1 := by
    intro _ _ _; norm_num [p]
  have hrmin : IsMinOn (btPopLoss ρ μ p) Set.univ r := by
    intro r' _
    simp only [Set.mem_setOf_eq]
    have hval : ∀ f : Unit → Fin 2 → ℝ,
        btPopLoss ρ μ p f = -(1 / 2 * Real.log (sigmoid 0)) := by
      intro f
      unfold btPopLoss
      simp [Fin.sum_univ_two, ρ, μ, p]
    rw [hval r, hval r']
  have hπ : π ∈ PosPolicySet Unit (Fin 2) := by
    intro _
    constructor
    · intro i; fin_cases i <;> norm_num [π]
    · norm_num [Fin.sum_univ_two, π]
  have hiff := h Unit (Fin 2) ρ μ π_ref p 1 r hρ hμ h_ref hp one_pos hrmin π hπ
  have hdpo : IsMinOn (dpoPopCtxObj ρ μ π_ref p 1) (PosPolicySet Unit (Fin 2)) π := by
    intro q hq
    simp only [Set.mem_setOf_eq]
    have hval : ∀ f ∈ PosPolicySet Unit (Fin 2),
        dpoPopCtxObj ρ μ π_ref p 1 f = -(1 / 2 * Real.log (sigmoid 0)) := by
      intro f hf
      have hf0 : f () 0 ≠ 0 := ((hf ()).1 0).ne'
      unfold dpoPopCtxObj
      simp [Fin.sum_univ_two, ρ, μ, π_ref, p, hf0]
    rw [hval π hπ, hval q hq]
  have hmax : IsMaxOn (rlhfCtxObj ρ π_ref 1 r) (PosPolicySet Unit (Fin 2)) π := hiff.mp hdpo
  have heq := (rlhfCtxObj_isMaxOn_iff hρ h_ref one_pos r hπ).mp hmax
  have h0 := congr_fun (congr_fun heq ()) 0
  unfold softmaxPolicy at h0
  simp [Fin.sum_univ_two, π, π_ref, r] at h0
  norm_num at h0

theorem prove_claim_2 : claim_2 := by
  intro Y _ _ μ π_ref r τ hμ h_ref hτ
  dsimp only
  set p : Y → Y → ℝ := fun y y' => sigmoid (r y - r y')
  set π_star : Y → ℝ := softmaxPolicy π_ref r τ
  have hstar : π_star ∈ PosProbSet Y := softmaxPolicy_isPosProbDist h_ref r τ
  refine ⟨hstar, ?_⟩
  intro π hπ
  have hpsi_eq : ∀ q ∈ PosProbSet Y,
      psiPOObj psiLogit p μ π_ref τ q = rlhfObj r π_ref τ q - ∑ y', μ y' * r y' := by
    intro q hq
    unfold psiPOObj rlhfObj
    have hsum : ∑ y, ∑ y', q y * μ y' * psiLogit (p y y') =
        (∑ y, q y * r y) - ∑ y', μ y' * r y' := by
      have hterm : ∀ y, ∑ y', q y * μ y' * psiLogit (p y y') =
          q y * r y - q y * ∑ y', μ y' * r y' := by
        intro y
        have hinner : ∀ y', q y * μ y' * psiLogit (p y y') =
            q y * r y * μ y' - q y * (μ y' * r y') := by
          intro y'
          dsimp only [p]
          rw [psiLogit_sigmoid]
          ring
        rw [Finset.sum_congr rfl (fun y' _ => hinner y'), Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, hμ.2, mul_one]
      rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_sub_distrib,
          ← Finset.sum_mul, hq.2, one_mul]
    rw [hsum]
    ring
  have hpsi_iff : IsMaxOn (psiPOObj psiLogit p μ π_ref τ) (PosProbSet Y) π ↔
      IsMaxOn (rlhfObj r π_ref τ) (PosProbSet Y) π := by
    constructor
    · intro hmax q hq
      simp only [Set.mem_setOf_eq]
      have h := hmax hq
      simp only [Set.mem_setOf_eq] at h
      rw [hpsi_eq q hq, hpsi_eq π hπ] at h
      linarith
    · intro hmax q hq
      simp only [Set.mem_setOf_eq]
      rw [hpsi_eq q hq, hpsi_eq π hπ]
      have h := hmax hq
      simp only [Set.mem_setOf_eq] at h
      linarith
  have hrlhf_iff : IsMaxOn (rlhfObj r π_ref τ) (PosProbSet Y) π ↔ π = π_star :=
    rlhfObj_isMaxOn_iff hπ h_ref r hτ
  have hdpo_iff : IsMinOn (dpoPopObj p μ π_ref τ) (PosProbSet Y) π ↔ π = π_star := by
    let ρ1 : Unit → ℝ := fun _ => 1
    let μ1 : Unit → Y → ℝ := fun _ => μ
    let π_ref1 : Unit → Y → ℝ := fun _ => π_ref
    let p1 : Unit → Y → Y → ℝ := fun _ => p
    let r1 : Unit → Y → ℝ := fun _ => r
    have hρ1 : IsPosProbDist ρ1 := ⟨fun _ => one_pos, by simp [ρ1]⟩
    have hp1 : ∀ x y y', 0 ≤ p1 x y y' ∧ p1 x y y' + p1 x y' y = 1 := by
      intro _ y y'
      refine ⟨(sigmoid_pos _).le, ?_⟩
      dsimp only [p1, p]
      have hsub : r y' - r y = -(r y - r y') := by ring
      rw [hsub, ← one_sub_sigmoid]
      ring
    have hr1_min : IsMinOn (btPopLoss ρ1 μ1 p1) Set.univ r1 := by
      intro r' _
      simp only [Set.mem_setOf_eq]
      have hle2 : 2 * btPopLoss ρ1 μ1 p1 r1 ≤ 2 * btPopLoss ρ1 μ1 p1 r' := by
        rw [btPopLoss_symm_eq, btPopLoss_symm_eq]
        simp only [ρ1, μ1, p1, r1, Finset.univ_unique, Finset.sum_singleton, one_mul]
        refine Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun y' _ => ?_))
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hμ.1 y).le (hμ.1 y').le)
        set a := r y - r y'
        set b := r' () y - r' () y'
        have hp_eq : p y y' = sigmoid a := rfl
        have hp'_eq : p y' y = 1 - sigmoid a := by
          dsimp only [p]
          have hsub : r y' - r y = -a := by ring
          rw [hsub, ← one_sub_sigmoid]
        have hsb_neg : sigmoid (-b) = 1 - sigmoid b := (one_sub_sigmoid b).symm
        have hsa_neg : sigmoid (-a) = 1 - sigmoid a := (one_sub_sigmoid a).symm
        have hdist1 : IsPosProbDist (![sigmoid a, 1 - sigmoid a] : Fin 2 → ℝ) := by
          constructor
          · intro i; fin_cases i
            · simpa using sigmoid_pos a
            · simp; linarith [sigmoid_lt_one a]
          · simp [Fin.sum_univ_two]
        have hdist2 : IsPosProbDist (![sigmoid b, 1 - sigmoid b] : Fin 2 → ℝ) := by
          constructor
          · intro i; fin_cases i
            · simpa using sigmoid_pos b
            · simp; linarith [sigmoid_lt_one b]
          · simp [Fin.sum_univ_two]
        have hkl := klDivFin_nonneg hdist1 hdist2
        unfold klDivFin at hkl
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hkl
        have ha1 : 0 < sigmoid a := sigmoid_pos a
        have ha2 : 0 < 1 - sigmoid a := by linarith [sigmoid_lt_one a]
        have hb1 : 0 < sigmoid b := sigmoid_pos b
        have hb2 : 0 < 1 - sigmoid b := by linarith [sigmoid_lt_one b]
        rw [Real.log_div ha1.ne' hb1.ne', Real.log_div ha2.ne' hb2.ne'] at hkl
        rw [hp_eq, hp'_eq, hsa_neg, hsb_neg]
        linarith
      linarith
    have hdpo_eq : ∀ q : Y → ℝ,
        dpoPopObj p μ π_ref τ q = dpoPopCtxObj ρ1 μ1 π_ref1 p1 τ (fun _ => q) := by
      intro q
      unfold dpoPopObj dpoPopCtxObj
      simp only [ρ1, μ1, π_ref1, p1, Finset.univ_unique, Finset.sum_singleton, one_mul]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun y' _ => by ring)
    have h6 := prove_claim_6 Unit Y ρ1 μ1 π_ref1 p1 τ r1 hρ1 (fun _ => hμ) (fun _ => h_ref)
      hp1 hτ hr1_min (fun _ => π) (fun _ => hπ)
    rw [rlhfCtxObj_isMaxOn_iff hρ1 (fun _ => h_ref) hτ r1 (fun _ => hπ)] at h6
    have hmin_iff : IsMinOn (dpoPopObj p μ π_ref τ) (PosProbSet Y) π ↔
        IsMinOn (dpoPopCtxObj ρ1 μ1 π_ref1 p1 τ) (PosPolicySet Unit Y) (fun _ => π) := by
      constructor
      · intro hmin q hq
        simp only [Set.mem_setOf_eq]
        have hq' : q = fun _ => q () := by funext x; cases x; rfl
        rw [hq', ← hdpo_eq (q ()), ← hdpo_eq π]
        exact hmin (hq ())
      · intro hmin q hq
        simp only [Set.mem_setOf_eq]
        rw [hdpo_eq π, hdpo_eq q]
        exact hmin (fun _ => hq)
    rw [hmin_iff, h6]
    constructor
    · intro h; exact congr_fun h ()
    · intro h; funext _; exact h
  exact ⟨hpsi_iff.trans hrlhf_iff, hrlhf_iff, hdpo_iff⟩

theorem prove_claim_3 : claim_3 := by
  classical
  intro Y _ μ π_ref p τ hμ h_ref hsupp hτ
  dsimp only
  set PiSet := SameSupportProbSet μ
  set g : Y → ℝ := prefAgainst μ p
  set π_star : Y → ℝ := ipoOptPolicy μ π_ref p τ
  have hpos_iff : ∀ {q : Y → ℝ}, IsProbDist q → ∀ y, q y ≠ 0 ↔ 0 < q y := by
    intro q hq y
    exact ⟨fun hne => lt_of_le_of_ne (hq.1 y) hne.symm, fun hlt => hlt.ne'⟩
  have hsupp_iff : ∀ y, μ y ≠ 0 ↔ π_ref y ≠ 0 := by
    intro y
    have := Set.ext_iff.mp hsupp y
    simpa only [Function.mem_support] using this
  have hex_pos : ∃ y0 : Y, 0 < μ y0 := by
    by_contra h
    push_neg at h
    have h0 : ∀ y, μ y = 0 := fun y => le_antisymm (h y) (hμ.1 y)
    have hsum : ∑ y, μ y = 0 := Finset.sum_eq_zero fun y _ => h0 y
    linarith [hμ.2]
  obtain ⟨y0, hy0_pos⟩ := hex_pos
  have hZ_pos : 0 < ∑ y', π_ref y' * Real.exp (τ⁻¹ * g y') := by
    refine Finset.sum_pos' (fun y _ => mul_nonneg (h_ref.1 y) (Real.exp_pos _).le) ?_
    refine ⟨y0, Finset.mem_univ y0, mul_pos ?_ (Real.exp_pos _)⟩
    exact (hpos_iff h_ref y0).mp ((hsupp_iff y0).mp hy0_pos.ne')
  have hstar_prob : IsProbDist π_star := by
    constructor
    · intro y
      unfold π_star ipoOptPolicy softmaxPolicy
      exact div_nonneg (mul_nonneg (h_ref.1 y) (Real.exp_pos _).le) hZ_pos.le
    · unfold π_star ipoOptPolicy softmaxPolicy
      rw [← Finset.sum_div, div_self hZ_pos.ne']
  have hstar_supp : Function.support π_star = Function.support μ := by
    ext y
    simp only [Function.mem_support]
    unfold π_star ipoOptPolicy softmaxPolicy
    rw [div_ne_zero_iff, mul_ne_zero_iff]
    constructor
    · rintro ⟨⟨h1, _⟩, _⟩
      exact (hsupp_iff y).mpr h1
    · intro hμy
      exact ⟨⟨(hsupp_iff y).mp hμy, (Real.exp_pos _).ne'⟩, hZ_pos.ne'⟩
  have hstar_mem : π_star ∈ PiSet := ⟨hstar_prob, hstar_supp⟩
  have hstar_h : ∀ y y', μ y ≠ 0 → μ y' ≠ 0 →
      hPolicy π_star π_ref y y' = (g y - g y') / τ := by
    intro y y' hy hy'
    have hry : 0 < π_ref y := (hpos_iff h_ref y).mp ((hsupp_iff y).mp hy)
    have hry' : 0 < π_ref y' := (hpos_iff h_ref y').mp ((hsupp_iff y').mp hy')
    have hey : 0 < Real.exp (τ⁻¹ * g y) := Real.exp_pos _
    have hey' : 0 < Real.exp (τ⁻¹ * g y') := Real.exp_pos _
    unfold hPolicy π_star ipoOptPolicy softmaxPolicy
    set Z := ∑ z, π_ref z * Real.exp (τ⁻¹ * g z)
    have hdiv : ((π_ref y * Real.exp (τ⁻¹ * g y) / Z) * π_ref y') /
        ((π_ref y' * Real.exp (τ⁻¹ * g y') / Z) * π_ref y) =
        Real.exp ((g y - g y') / τ) := by
      have hexp_sub : Real.exp ((g y - g y') / τ) =
          Real.exp (τ⁻¹ * g y) / Real.exp (τ⁻¹ * g y') := by
        rw [← Real.exp_sub]
        congr 1
        field_simp [hτ.ne']
      rw [hexp_sub]
      field_simp [hZ_pos.ne', hry.ne', hry'.ne', hey'.ne']
    rw [hdiv, Real.log_exp]
  have hloss_nonneg : ∀ q : Y → ℝ, 0 ≤ ipoLoss μ π_ref p τ q := by
    intro q
    unfold ipoLoss
    refine Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun y' _ => ?_))
    exact mul_nonneg (mul_nonneg (hμ.1 y) (hμ.1 y')) (sq_nonneg _)
  have hloss_star : ipoLoss μ π_ref p τ π_star = 0 := by
    unfold ipoLoss
    refine Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero (fun y' _ => ?_))
    by_cases hy : μ y = 0
    · simp [hy]
    · by_cases hy' : μ y' = 0
      · simp [hy']
      · rw [hstar_h y y' hy hy']
        simp [g]
  have hstar_min : IsMinOn (ipoLoss μ π_ref p τ) PiSet π_star := by
    intro q _
    simp only [Set.mem_setOf_eq]
    rw [hloss_star]
    exact hloss_nonneg q
  have huniq_local : ∀ π ∈ PiSet, IsLocalMinOn (ipoLoss μ π_ref p τ) PiSet π → π = π_star := by
    intro π hπ hloc
    have hπ_prob : IsProbDist π := hπ.1
    have hπ_supp : ∀ y, π y ≠ 0 ↔ μ y ≠ 0 := by
      intro y
      have := Set.ext_iff.mp hπ.2 y
      simpa only [Function.mem_support] using this
    have hstar_supp_iff : ∀ y, π_star y ≠ 0 ↔ μ y ≠ 0 := by
      intro y
      have := Set.ext_iff.mp hstar_supp y
      simpa only [Function.mem_support] using this
    let w : ℝ → Y → ℝ := fun t y =>
      if μ y = 0 then 0 else Real.exp ((1 - t) * Real.log (π y) + t * Real.log (π_star y))
    let γ : ℝ → Y → ℝ := fun t y => w t y / ∑ z, w t z
    have hw_nonneg : ∀ t y, 0 ≤ w t y := by
      intro t y
      dsimp only [w]
      split_ifs
      · exact le_rfl
      · exact (Real.exp_pos _).le
    have hW_pos : ∀ t, 0 < ∑ z, w t z := by
      intro t
      refine Finset.sum_pos' (fun z _ => hw_nonneg t z) ?_
      refine ⟨y0, Finset.mem_univ y0, ?_⟩
      dsimp only [w]
      rw [if_neg hy0_pos.ne']
      exact Real.exp_pos _
    have hγ_mem : ∀ t, γ t ∈ PiSet := by
      intro t
      refine ⟨⟨fun y => div_nonneg (hw_nonneg t y) (hW_pos t).le, ?_⟩, ?_⟩
      · dsimp only [γ]
        rw [← Finset.sum_div, div_self (hW_pos t).ne']
      · ext y
        simp only [Function.mem_support, γ, div_ne_zero_iff]
        constructor
        · rintro ⟨hw, _⟩ hμy
          apply hw
          dsimp only [w]
          rw [if_pos hμy]
        · intro hμy
          refine ⟨?_, (hW_pos t).ne'⟩
          dsimp only [w]
          rw [if_neg hμy]
          exact (Real.exp_pos _).ne'
    have hγ0 : γ 0 = π := by
      have hw0 : ∀ y, w 0 y = π y := by
        intro y
        dsimp only [w]
        split_ifs with hμy
        · by_contra hne
          exact ((hπ_supp y).mp (Ne.symm hne)) hμy
        · have hπy : 0 < π y := (hpos_iff hπ_prob y).mp ((hπ_supp y).mpr hμy)
          simp [Real.exp_log hπy]
      funext y
      dsimp only [γ]
      rw [hw0 y, Finset.sum_congr rfl (fun z _ => hw0 z), hπ_prob.2, div_one]
    have hγ_cont : Continuous γ := by
      refine continuous_pi fun y => ?_
      have hw_cont : ∀ z, Continuous (fun t => w t z) := by
        intro z
        dsimp only [w]
        by_cases hz : μ z = 0
        · simp only [if_pos hz]; exact continuous_const
        · simp only [if_neg hz]
          exact Real.continuous_exp.comp
            (((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const))
      exact (hw_cont y).div (continuous_finsetSum _ fun z _ => hw_cont z)
        (fun t => (hW_pos t).ne')
    have hγ_loss : ∀ t, ipoLoss μ π_ref p τ (γ t) = (1 - t) ^ 2 * ipoLoss μ π_ref p τ π := by
      intro t
      unfold ipoLoss
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      by_cases hy : μ y = 0
      · simp [hy]
      · by_cases hy' : μ y' = 0
        · simp [hy']
        · have hπy : 0 < π y := (hpos_iff hπ_prob y).mp ((hπ_supp y).mpr hy)
          have hπy' : 0 < π y' := (hpos_iff hπ_prob y').mp ((hπ_supp y').mpr hy')
          have hsy : 0 < π_star y := (hpos_iff hstar_prob y).mp ((hstar_supp_iff y).mpr hy)
          have hsy' : 0 < π_star y' := (hpos_iff hstar_prob y').mp ((hstar_supp_iff y').mpr hy')
          have hry : 0 < π_ref y := (hpos_iff h_ref y).mp ((hsupp_iff y).mp hy)
          have hry' : 0 < π_ref y' := (hpos_iff h_ref y').mp ((hsupp_iff y').mp hy')
          have hγy : 0 < γ t y := by
            dsimp only [γ, w]
            rw [if_neg hy]
            exact div_pos (Real.exp_pos _) (hW_pos t)
          have hγy' : 0 < γ t y' := by
            dsimp only [γ, w]
            rw [if_neg hy']
            exact div_pos (Real.exp_pos _) (hW_pos t)
          have hlog_γ : hPolicy (γ t) π_ref y y' =
              (1 - t) * hPolicy π π_ref y y' + t * hPolicy π_star π_ref y y' := by
            unfold hPolicy
            rw [Real.log_div (mul_pos hγy hry').ne' (mul_pos hγy' hry).ne',
                Real.log_mul hγy.ne' hry'.ne', Real.log_mul hγy'.ne' hry.ne',
                Real.log_div (mul_pos hπy hry').ne' (mul_pos hπy' hry).ne',
                Real.log_mul hπy.ne' hry'.ne', Real.log_mul hπy'.ne' hry.ne',
                Real.log_div (mul_pos hsy hry').ne' (mul_pos hsy' hry).ne',
                Real.log_mul hsy.ne' hry'.ne', Real.log_mul hsy'.ne' hry.ne']
            have hlγy : Real.log (γ t y) =
                (1 - t) * Real.log (π y) + t * Real.log (π_star y) - Real.log (∑ z, w t z) := by
              dsimp only [γ, w]
              rw [if_neg hy, Real.log_div (Real.exp_pos _).ne' (hW_pos t).ne', Real.log_exp]
            have hlγy' : Real.log (γ t y') =
                (1 - t) * Real.log (π y') + t * Real.log (π_star y') - Real.log (∑ z, w t z) := by
              dsimp only [γ, w]
              rw [if_neg hy', Real.log_div (Real.exp_pos _).ne' (hW_pos t).ne', Real.log_exp]
            rw [hlγy, hlγy']
            ring
          have hdiff : hPolicy (γ t) π_ref y y' - (g y - g y') / τ =
              (1 - t) * (hPolicy π π_ref y y' - (g y - g y') / τ) := by
            rw [hlog_γ, hstar_h y y' hy hy']
            ring
          dsimp only [g] at hdiff
          rw [hdiff]
          ring
    have htend : Filter.Tendsto γ (nhds 0) (nhdsWithin π PiSet) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ ?_
        (Filter.Eventually.of_forall hγ_mem)
      rw [← hγ0]
      exact hγ_cont.continuousAt
    have hev : ∀ᶠ t in nhds (0 : ℝ), ipoLoss μ π_ref p τ π ≤ ipoLoss μ π_ref p τ (γ t) :=
      htend.eventually hloc
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set t0 : ℝ := min (δ / 2) (1 / 2)
    have ht0_pos : 0 < t0 := lt_min (half_pos hδ) (by norm_num)
    have ht0_le : t0 ≤ 1 / 2 := min_le_right _ _
    have ht0_lt : dist t0 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hle_t0 : ipoLoss μ π_ref p τ π ≤ (1 - t0) ^ 2 * ipoLoss μ π_ref p τ π := by
      rw [← hγ_loss t0]
      exact hball ht0_lt
    have hloss_zero : ipoLoss μ π_ref p τ π = 0 := by
      have hsq_lt : (1 - t0) ^ 2 < 1 := by nlinarith
      have hnonneg := hloss_nonneg π
      nlinarith
    have heach0 : ∀ y y', μ y ≠ 0 → μ y' ≠ 0 →
        hPolicy π π_ref y y' = (g y - g y') / τ := by
      unfold ipoLoss at hloss_zero
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
        Finset.sum_nonneg (fun y' _ =>
          mul_nonneg (mul_nonneg (hμ.1 y) (hμ.1 y')) (sq_nonneg _)))).mp hloss_zero
      intro y y' hy hy'
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ =>
        mul_nonneg (mul_nonneg (hμ.1 y) (hμ.1 y')) (sq_nonneg _))).mp (h1 y (Finset.mem_univ y))
      have h3 := h2 y' (Finset.mem_univ y')
      have hmul_ne : μ y * μ y' ≠ 0 := mul_ne_zero hy hy'
      have hsq0 : (hPolicy π π_ref y y' - (g y - g y') / τ) ^ 2 = 0 :=
        (mul_eq_zero.mp h3).resolve_left hmul_ne
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hratio : ∀ y, μ y ≠ 0 → π y / π_star y = π y0 / π_star y0 := by
      intro y hy
      have hπy : 0 < π y := (hpos_iff hπ_prob y).mp ((hπ_supp y).mpr hy)
      have hπy0 : 0 < π y0 := (hpos_iff hπ_prob y0).mp ((hπ_supp y0).mpr hy0_pos.ne')
      have hsy : 0 < π_star y := (hpos_iff hstar_prob y).mp ((hstar_supp_iff y).mpr hy)
      have hsy0 : 0 < π_star y0 := (hpos_iff hstar_prob y0).mp ((hstar_supp_iff y0).mpr hy0_pos.ne')
      have hry : 0 < π_ref y := (hpos_iff h_ref y).mp ((hsupp_iff y).mp hy)
      have hry0 : 0 < π_ref y0 := (hpos_iff h_ref y0).mp ((hsupp_iff y0).mp hy0_pos.ne')
      have heq_h : hPolicy π π_ref y y0 = hPolicy π_star π_ref y y0 := by
        rw [heach0 y y0 hy hy0_pos.ne', hstar_h y y0 hy hy0_pos.ne']
      unfold hPolicy at heq_h
      rw [Real.log_div (mul_pos hπy hry0).ne' (mul_pos hπy0 hry).ne',
          Real.log_mul hπy.ne' hry0.ne', Real.log_mul hπy0.ne' hry.ne',
          Real.log_div (mul_pos hsy hry0).ne' (mul_pos hsy0 hry).ne',
          Real.log_mul hsy.ne' hry0.ne', Real.log_mul hsy0.ne' hry.ne'] at heq_h
      have hlog_eq : Real.log (π y / π_star y) = Real.log (π y0 / π_star y0) := by
        rw [Real.log_div hπy.ne' hsy.ne', Real.log_div hπy0.ne' hsy0.ne']
        linarith
      exact Real.log_injOn_pos (div_pos hπy hsy) (div_pos hπy0 hsy0) hlog_eq
    set c : ℝ := π y0 / π_star y0
    have hmul : ∀ y, π y = c * π_star y := by
      intro y
      by_cases hy : μ y = 0
      · have h1 : π y = 0 := by by_contra hne; exact ((hπ_supp y).mp hne) hy
        have h2 : π_star y = 0 := by by_contra hne; exact ((hstar_supp_iff y).mp hne) hy
        rw [h1, h2, mul_zero]
      · have hsy : 0 < π_star y := (hpos_iff hstar_prob y).mp ((hstar_supp_iff y).mpr hy)
        have hr := hratio y hy
        exact (div_eq_iff hsy.ne').mp hr
    have hc1 : c = 1 := by
      have hsum : ∑ y, π y = c * ∑ y, π_star y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun y _ => hmul y)
      rw [hπ_prob.2, hstar_prob.2, mul_one] at hsum
      exact hsum.symm
    funext y
    rw [hmul y, hc1, one_mul]
  exact ⟨hstar_mem, hstar_min, fun π hπ hmin => huniq_local π hπ hmin.isLocalMinOn, huniq_local⟩

theorem prove_claim_4 : claim_4 := by
  intro Y _ μ π_ref p τ hμ h_ref hsupp_ref hp hτ
  refine ⟨τ⁻¹ ^ 2 * ∑ y, ∑ y', μ y * μ y' *
    ((prefAgainst μ p y - prefAgainst μ p y') ^ 2 - p y y'), ?_⟩
  intro π hπ hsupp_π
  have hpos_iff : ∀ {q : Y → ℝ}, IsProbDist q → ∀ y, q y ≠ 0 ↔ 0 < q y := by
    intro q hq y
    exact ⟨fun hne => lt_of_le_of_ne (hq.1 y) hne.symm, fun hlt => hlt.ne'⟩
  let a : Y → ℝ := fun y => Real.log (π y) - Real.log (π_ref y)
  have hh_eq : ∀ y y', μ y ≠ 0 → μ y' ≠ 0 → hPolicy π π_ref y y' = a y - a y' := by
    intro y y' hy hy'
    have hπy : 0 < π y := (hpos_iff hπ y).mp (hsupp_π hy)
    have hπy' : 0 < π y' := (hpos_iff hπ y').mp (hsupp_π hy')
    have hry : 0 < π_ref y := (hpos_iff h_ref y).mp (hsupp_ref hy)
    have hry' : 0 < π_ref y' := (hpos_iff h_ref y').mp (hsupp_ref hy')
    unfold hPolicy
    rw [Real.log_div (mul_pos hπy hry').ne' (mul_pos hπy' hry).ne',
        Real.log_mul hπy.ne' hry'.ne', Real.log_mul hπy'.ne' hry.ne']
    dsimp only [a]
    ring
  have hcross1 : ∑ y, ∑ y', μ y * μ y' * (a y - a y') * (prefAgainst μ p y - prefAgainst μ p y') =
      2 * (∑ y, μ y * a y * prefAgainst μ p y) - ∑ y, μ y * a y := by
    have hexpand : ∀ y y', μ y * μ y' * (a y - a y') * (prefAgainst μ p y - prefAgainst μ p y') =
        (μ y * a y * prefAgainst μ p y) * μ y' - (μ y * a y) * (μ y' * prefAgainst μ p y') -
        (μ y * prefAgainst μ p y) * (μ y' * a y') + μ y * (μ y' * a y' * prefAgainst μ p y') := by
      intro y y'; ring
    have h1 : ∑ y, ∑ y', μ y * μ y' * (a y - a y') * (prefAgainst μ p y - prefAgainst μ p y') =
        (∑ y, μ y * a y * prefAgainst μ p y) * (∑ y', μ y') -
        (∑ y, μ y * a y) * (∑ y', μ y' * prefAgainst μ p y') -
        (∑ y, μ y * prefAgainst μ p y) * (∑ y', μ y' * a y') +
        (∑ y, μ y) * (∑ y', μ y' * a y' * prefAgainst μ p y') := by
      trans ∑ y, ∑ y',
          ((μ y * a y * prefAgainst μ p y) * μ y' - (μ y * a y) * (μ y' * prefAgainst μ p y') -
           (μ y * prefAgainst μ p y) * (μ y' * a y') + μ y * (μ y' * a y' * prefAgainst μ p y'))
      · exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => hexpand y y'
      · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [h1, hμ.2, sum_prefAgainst_eq_half hμ hp]
    ring
  have hcross2 : ∑ y, ∑ y', μ y * μ y' * (a y - a y') * p y y' =
      2 * (∑ y, μ y * a y * prefAgainst μ p y) - ∑ y, μ y * a y := by
    have hsplit : ∑ y, ∑ y', μ y * μ y' * (a y - a y') * p y y' =
        (∑ y, ∑ y', μ y * a y * (μ y' * p y y')) -
        (∑ y, ∑ y', μ y' * a y' * (μ y * p y y')) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y' _ => by ring
    have hfirst : ∑ y, ∑ y', μ y * a y * (μ y' * p y y') =
        ∑ y, μ y * a y * prefAgainst μ p y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum]
      rfl
    have hsecond : ∑ y, ∑ y', μ y' * a y' * (μ y * p y y') =
        (∑ y, μ y * a y) - ∑ y, μ y * a y * prefAgainst μ p y := by
      rw [Finset.sum_comm]
      have hinner : ∀ y', ∑ y, μ y' * a y' * (μ y * p y y') =
          μ y' * a y' - μ y' * a y' * prefAgainst μ p y' := by
        intro y'
        rw [← Finset.mul_sum]
        have hp_sum : ∑ y, μ y * p y y' = 1 - prefAgainst μ p y' := by
          unfold prefAgainst
          have hsub : ∀ y, μ y * p y y' = μ y - μ y * p y' y := by
            intro y
            have := hp y y'
            calc μ y * p y y' = μ y * (1 - p y' y) := by rw [show p y y' = 1 - p y' y by linarith]
              _ = μ y - μ y * p y' y := by ring
          rw [Finset.sum_congr rfl fun y _ => hsub y, Finset.sum_sub_distrib, hμ.2]
        rw [hp_sum]
        ring
      rw [Finset.sum_congr rfl fun y' _ => hinner y', Finset.sum_sub_distrib]
    rw [hsplit, hfirst, hsecond]
    ring
  have hdiff : ipoLoss μ π_ref p τ π - ipoPopLoss μ π_ref p τ π =
      τ⁻¹ ^ 2 * ∑ y, ∑ y', μ y * μ y' * ((prefAgainst μ p y - prefAgainst μ p y') ^ 2 - p y y') := by
    unfold ipoLoss ipoPopLoss
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ y y',
        μ y * μ y' * (hPolicy π π_ref y y' - (prefAgainst μ p y - prefAgainst μ p y') / τ) ^ 2 -
        μ y * μ y' * (p y y' * (hPolicy π π_ref y y' - τ⁻¹) ^ 2 +
                      (1 - p y y') * (hPolicy π π_ref y y') ^ 2) =
        (-2 * τ⁻¹) * (μ y * μ y' * (a y - a y') * (prefAgainst μ p y - prefAgainst μ p y')) +
        (2 * τ⁻¹) * (μ y * μ y' * (a y - a y') * p y y') +
        τ⁻¹ ^ 2 * (μ y * μ y' * ((prefAgainst μ p y - prefAgainst μ p y') ^ 2 - p y y')) := by
      intro y y'
      by_cases hy : μ y = 0
      · simp [hy]
      · by_cases hy' : μ y' = 0
        · simp [hy']
        · rw [hh_eq y y' hy hy']
          rw [div_eq_mul_inv]
          ring
    have hstep : ∑ y, (∑ y', μ y * μ y' *
          (hPolicy π π_ref y y' - (prefAgainst μ p y - prefAgainst μ p y') / τ) ^ 2 -
          ∑ y', μ y * μ y' * (p y y' * (hPolicy π π_ref y y' - τ⁻¹) ^ 2 +
            (1 - p y y') * (hPolicy π π_ref y y') ^ 2)) =
        (-2 * τ⁻¹) * (∑ y, ∑ y', μ y * μ y' * (a y - a y') * (prefAgainst μ p y - prefAgainst μ p y')) +
        (2 * τ⁻¹) * (∑ y, ∑ y', μ y * μ y' * (a y - a y') * p y y') +
        τ⁻¹ ^ 2 * (∑ y, ∑ y', μ y * μ y' * ((prefAgainst μ p y - prefAgainst μ p y') ^ 2 - p y y')) := by
      trans ∑ y, ∑ y',
          ((-2 * τ⁻¹) * (μ y * μ y' * (a y - a y') * (prefAgainst μ p y - prefAgainst μ p y')) +
           (2 * τ⁻¹) * (μ y * μ y' * (a y - a y') * p y y') +
           τ⁻¹ ^ 2 * (μ y * μ y' * ((prefAgainst μ p y - prefAgainst μ p y') ^ 2 - p y y')))
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y' _ => hterm y y'
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hstep, hcross1, hcross2]
    ring
  linarith

end Audit.A3434
