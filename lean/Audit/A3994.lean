import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3994

open Finset

abbrev MPFun := ℝ → ℝ → ℝ

noncomputable def mpDX (F : MPFun) : MPFun := fun x y => x * deriv (fun t => F t y) x
noncomputable def mpDY (F : MPFun) : MPFun := fun x y => y * deriv (fun t => F x t) y
noncomputable def mpSX (F : MPFun) : MPFun := fun x y => ∫ t in (0:ℝ)..x, F t y / t
noncomputable def mpSY (F : MPFun) : MPFun := fun x y => ∫ t in (0:ℝ)..y, F x t / t

noncomputable def mpW {α : Type} (S : Finset α) (i j : α → ℕ) (c : α → ℝ) : MPFun :=
  fun x y => ∑ e ∈ S, c e * x ^ i e * y ^ j e

noncomputable def mpX (r : ℤ) (F : MPFun) : MPFun :=
  if r < 0 then mpSX^[r.natAbs] F else mpDX^[r.natAbs] F
noncomputable def mpY (r : ℤ) (F : MPFun) : MPFun :=
  if r < 0 then mpSY^[r.natAbs] F else mpDY^[r.natAbs] F

def mpE {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :=
  univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ G.Adj e.1 e.2)

def mpLo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin n × Fin n) :=
  min (G.degree e.1) (G.degree e.2)
def mpHi {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin n × Fin n) :=
  max (G.degree e.1) (G.degree e.2)

noncomputable def mpM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :=
  mpW (mpE G) (mpLo G) (mpHi G) (fun _ => 1)

noncomputable def mpIndex {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : MPFun) := ∑ e ∈ mpE G, f (mpLo G e) (mpHi G e)

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ),
    mpIndex G (fun x y => ∑ a ∈ A, c a * x^a.1 * y^a.2) =
      ∑ a ∈ A, c a * (mpDX^[a.1] (mpDY^[a.2] (mpM G))) 1 1

def claim_2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : ℤ × ℤ → ℝ) (f : MPFun),
    (∀ e ∈ mpE G, HasSum (fun a : ℤ × ℤ =>
      c a * (mpLo G e : ℝ)^a.1 * (mpHi G e : ℝ)^a.2) (f (mpLo G e) (mpHi G e))) →
    HasSum (fun a : ℤ × ℤ => c a * mpX a.1 (mpY a.2 (mpM G)) 1 1) (mpIndex G f)

noncomputable def mpS (h : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, h t / t
noncomputable def mpQJ (b : ℤ) (F : MPFun) : ℝ → ℝ := fun x => x^b * F x x
def mpValid (k : ℕ) (h : ℝ → ℝ) : Prop :=
  ∀ l : ℕ, l < k → IntervalIntegrable (fun t => (mpS^[l] h) t / t) MeasureTheory.volume 0 1

def claim_3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r s k : ℕ) (b : ℤ), 1 ≤ k → b ≠ 0 →
    (∀ e ∈ mpE G, (mpLo G e : ℝ) + mpHi G e + b ≠ 0) →
    let h := mpQJ b (mpDX^[r] (mpDY^[s] (mpM G)))
    mpValid k h ∧ mpIndex G (fun x y => x^r * y^s / (x+y+b)^k) = (mpS^[k] h) 1

theorem mpPos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin n × Fin n) (he : e ∈ mpE G) : 0 < mpLo G e ∧ 0 < mpHi G e := by
  have ha := (mem_filter.mp he).2.2
  exact ⟨lt_min ha.degree_pos_left ha.degree_pos_right,lt_max_of_lt_left ha.degree_pos_left⟩

theorem mpDX_W {α : Type} (S : Finset α) (i j : α → ℕ) (c : α → ℝ) :
    mpDX (mpW S i j c) = mpW S i j (fun e => c e * (i e : ℝ)) := by
  funext x y
  have h := HasDerivAt.fun_sum (u := S)
    (fun e _ => ((hasDerivAt_pow (i e) x).const_mul (c e)).mul_const (y ^ j e))
  dsimp only [mpDX, mpW]
  rw [h.deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e _
  cases i e with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, pow_succ x n]; ring

theorem mpDY_W {α : Type} (S : Finset α) (i j : α → ℕ) (c : α → ℝ) :
    mpDY (mpW S i j c) = mpW S i j (fun e => c e * (j e : ℝ)) := by
  funext x y
  have h := HasDerivAt.fun_sum (u := S)
    (fun e _ => (hasDerivAt_pow (j e) y).const_mul (c e * x ^ i e))
  dsimp only [mpDY, mpW]
  rw [h.deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e _
  cases j e with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, pow_succ y n]; ring

open MeasureTheory in
theorem mpS_monomial (x a : ℝ) (n : ℕ) (hn : 0 < n) :
    IntervalIntegrable (fun t => a * t ^ n / t) volume 0 x ∧
    (∫ t in (0:ℝ)..x, a * t ^ n / t) = a / (n : ℝ) * x ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  -- When x is negative the interval includes zero, so cancel only almost everywhere.
  have he : (fun t : ℝ => a * t ^ (m + 1) / t)
      =ᵐ[volume.restrict (Set.uIoc 0 x)] (fun t => a * t ^ m) := by
    apply ae_restrict_of_ae
    filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
    rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ ht]
  constructor
  · exact (intervalIntegrable_congr_ae he).mpr
      ((continuous_const.mul (continuous_id.pow m)).intervalIntegrable 0 x)
  · rw [intervalIntegral.integral_congr_ae_restrict he, intervalIntegral.integral_const_mul,
      integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, Nat.cast_succ]
    rw [Nat.succ_eq_add_one]
    ring

theorem mpS_sum_pow {α : Type} (S : Finset α) (i : α → ℕ) (a : α → ℝ)
    (hi : ∀ e ∈ S, 0 < i e) (x : ℝ) :
    (∫ t in (0:ℝ)..x, (∑ e ∈ S, a e * t ^ i e) / t) =
      ∑ e ∈ S, a e / (i e : ℝ) * x ^ i e := by
  simp only [Finset.sum_div]
  rw [intervalIntegral.integral_finsetSum (f := fun e t => a e * t ^ i e / t)
    (fun e he => (mpS_monomial x (a e) (i e) (hi e he)).1)]
  exact Finset.sum_congr rfl fun e he => (mpS_monomial x (a e) (i e) (hi e he)).2

theorem mpSX_W {α : Type} (S : Finset α) (i j : α → ℕ) (c : α → ℝ)
    (hi : ∀ e ∈ S, 0 < i e) :
    mpSX (mpW S i j c) = mpW S i j (fun e => c e / (i e : ℝ)) := by
  funext x y
  simpa only [mpSX, mpW, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    mpS_sum_pow S i (fun e => c e * y ^ j e) hi x

theorem mpSY_W {α : Type} (S : Finset α) (i j : α → ℕ) (c : α → ℝ)
    (hj : ∀ e ∈ S, 0 < j e) :
    mpSY (mpW S i j c) = mpW S i j (fun e => c e / (j e : ℝ)) := by
  funext x y
  simpa only [mpSY, mpW, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    mpS_sum_pow S j (fun e => c e * x ^ i e) hj y

theorem mp_singular : ¬ IntervalIntegrable
    (fun t : ℝ => (t ^ (-3 : ℤ) * (t * t)) / t) MeasureTheory.volume 0 1 := by
  intro h
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  have hp : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioo 0 1) := by
    refine h.congr_fun ?_ measurableSet_Ioo
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    change (t ^ (-3 : ℤ) * (t * t)) / t = t ^ (-2 : ℝ)
    calc
      (t ^ (-3 : ℤ) * (t * t)) / t = t ^ (-1 : ℤ) / t := by
        rw [← zpow_two, ← zpow_add₀ ht0, show (-3 : ℤ) + 2 = -1 by decide]
      _ = t ^ (-2 : ℤ) := by
        rw [show (-2 : ℤ) = -1 - 1 by decide, zpow_sub₀ ht0, zpow_one]
      _ = t ^ (-2 : ℝ) := by
        rw [← Real.rpow_intCast]
        norm_num
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 hp
  norm_num at hlt

theorem mpIter {α : Type} (S : Finset α) (i j : α → ℕ)
    (D : MPFun → MPFun) (b : α → ℝ)
    (h : ∀ c, D (mpW S i j c) = mpW S i j (fun e => c e * b e))
    (c : α → ℝ) (r : ℕ) :
    D^[r] (mpW S i j c) = mpW S i j (fun e => c e * b e ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, h]
    simp only [pow_succ, mul_assoc]

theorem mpSigned {α : Type} (S : Finset α) (i j : α → ℕ)
    (D T : MPFun → MPFun) (b : α → ℝ)
    (hd : ∀ c, D (mpW S i j c) = mpW S i j (fun e => c e * b e))
    (ht : ∀ c, T (mpW S i j c) = mpW S i j (fun e => c e / b e))
    (c : α → ℝ) (r : ℤ) :
    (if r < 0 then T^[r.natAbs] (mpW S i j c) else D^[r.natAbs] (mpW S i j c)) =
      mpW S i j (fun e => c e * b e ^ r) := by
  cases r with
  | ofNat n => simpa [not_lt.mpr (Int.natCast_nonneg n)] using mpIter S i j D b hd c n
  | negSucc n =>
    have h := mpIter S i j T (fun e => (b e)⁻¹)
      (fun c => by simpa only [div_eq_mul_inv] using ht c) c (n+1)
    simpa [zpow_negSucc, inv_pow] using h

theorem mpEval {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r s : ℤ) :
    mpX r (mpY s (mpM G)) 1 1 =
      ∑ e ∈ mpE G, (mpLo G e : ℝ)^r * (mpHi G e : ℝ)^s := by
  have hi := fun e he => (mpPos G e he).1
  have hj := fun e he => (mpPos G e he).2
  unfold mpM mpX mpY
  rw [mpSigned _ _ _ mpDY mpSY (fun e => (mpHi G e : ℝ)) (mpDY_W _ _ _)
    (fun c => mpSY_W _ _ _ c hj)]
  rw [mpSigned _ _ _ mpDX mpSX (fun e => (mpLo G e : ℝ)) (mpDX_W _ _ _)
    (fun c => mpSX_W _ _ _ c hi)]
  simp [mpW, mul_comm]

theorem prove_claim_1 : claim_1 := by
  intro n G inst A c
  unfold mpIndex
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro a _
  have h := mpEval G (a.1 : ℤ) (a.2 : ℤ)
  simp [mpX, mpY, not_lt.mpr (Int.natCast_nonneg a.1), not_lt.mpr (Int.natCast_nonneg a.2)] at h
  rw [h, mul_sum]
  simp only [mul_assoc]

theorem prove_claim_2 : claim_2 := by
  intro n G inst c f h
  simp_rw [mpEval, mul_sum, ← mul_assoc]
  exact hasSum_sum h

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  let G : SimpleGraph (Fin 2) := ⊤
  let e : Fin 2 × Fin 2 := (0,1)
  have edges : mpE G = {e} := by decide
  have lo : mpLo G e = 1 := by decide
  have hi : mpHi G e = 1 := by decide
  have nz : ∀ z ∈ mpE G, (mpLo G z : ℝ) + mpHi G z + ((-3:ℤ):ℝ) ≠ 0 := by
    rw [edges]
    intro z hz
    rw [mem_singleton] at hz
    subst z
    norm_num [lo,hi]
  have hInt := (h 2 G 0 0 1 (-3) le_rfl (by decide) nz).1 0 (by decide)
  apply mp_singular
  simpa only [Function.iterate_zero_apply,mpQJ,mpM,mpW,edges,sum_singleton,
    lo,hi,pow_one,one_mul] using hInt

end Audit.A3994
