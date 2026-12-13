import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A2925

noncomputable def eapMap (p q r : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / 3 : ℝ) • (p + q + r) +
    (2 * x / Real.sqrt 3) • ((1 / 2 : ℝ) • (q + r) - p) + y • (r - q)

theorem eapMap_p (p q r : EuclideanSpace ℝ (Fin 2)) :
    eapMap p q r (-Real.sqrt 3 / 3) 0 = p := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have h : 2 * (-Real.sqrt 3 / 3) / Real.sqrt 3 = -2 / 3 := by field_simp
  rw [eapMap, h]
  module

theorem eapMap_center (p q r : EuclideanSpace ℝ (Fin 2)) :
    eapMap p q r 0 0 = (1 / 3 : ℝ) • (p + q + r) := by
  simp [eapMap]

theorem eapMap_q (p q r : EuclideanSpace ℝ (Fin 2)) :
    eapMap p q r (Real.sqrt 3 / 6) (-1 / 2) = q := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have h : 2 * (Real.sqrt 3 / 6) / Real.sqrt 3 = 1 / 3 := by field_simp; norm_num
  rw [eapMap, h]
  module

theorem eapMap_r (p q r : EuclideanSpace ℝ (Fin 2)) :
    eapMap p q r (Real.sqrt 3 / 6) (1 / 2) = r := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have h : 2 * (Real.sqrt 3 / 6) / Real.sqrt 3 = 1 / 3 := by field_simp; norm_num
  rw [eapMap, h]
  module

theorem eapMap_mid (p q r : EuclideanSpace ℝ (Fin 2)) (x y x' y' : ℝ) :
    eapMap p q r ((x+x')/2) ((y+y')/2) =
      (1 / 2 : ℝ) • (eapMap p q r x y + eapMap p q r x' y') := by
  unfold eapMap
  module

theorem eapMap_smul_sq (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

theorem eapMap_dist_sq {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : dist p q = 1) (hpr : dist p r = 1) (hqr : dist q r = 1)
    (x y x' y' : ℝ) :
    dist (eapMap p q r x y) (eapMap p q r x' y') ^ 2 = (x-x')^2 + (y-y')^2 := by
  let v := (1 / 2 : ℝ) • (q + r) - p
  let e := r - q
  have he : ‖e‖ = 1 := by
    rw [dist_comm, dist_eq_norm] at hqr
    exact hqr
  have hu : ‖v - (1 / 2 : ℝ) • e‖ ^ 2 = 1 := by
    rw [show v - (1 / 2 : ℝ) • e = q - p by unfold v e; module,
      ← dist_eq_norm, dist_comm, hpq, one_pow]
  have hw : ‖v + (1 / 2 : ℝ) • e‖ ^ 2 = 1 := by
    rw [show v + (1 / 2 : ℝ) • e = r - p by unfold v e; module,
      ← dist_eq_norm, dist_comm, hpr, one_pow]
  rw [norm_sub_sq_real, real_inner_smul_right, eapMap_smul_sq, he] at hu
  rw [norm_add_sq_real, real_inner_smul_right, eapMap_smul_sq, he] at hw
  have hv : ‖v‖ ^ 2 = 3 / 4 := by linarith
  have hve : inner ℝ v e = 0 := by linarith
  have hdiff : eapMap p q r x y - eapMap p q r x' y' =
      (2 * (x-x') / Real.sqrt 3) • v + (y-y') • e := by
    unfold eapMap v e
    module
  rw [dist_eq_norm, hdiff, norm_add_sq_real, real_inner_smul_left,
    real_inner_smul_right, hve, eapMap_smul_sq, eapMap_smul_sq, he, hv,
    div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

structure EapQ where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

noncomputable def eapQX (q : EapQ) : ℝ := (q.a * Real.sqrt 3 + q.b * Real.sqrt 11) / 12
noncomputable def eapQY (q : EapQ) : ℝ := (q.c + q.d * Real.sqrt 33) / 12

def eapQConst (p q : EapQ) : ℤ :=
  3*(p.a-q.a)^2 + 11*(p.b-q.b)^2 + (p.c-q.c)^2 + 33*(p.d-q.d)^2

def eapQRad (p q : EapQ) : ℤ :=
  (p.a-q.a)*(p.b-q.b) + (p.c-q.c)*(p.d-q.d)

def eapQMid (p q r : EapQ) : Prop :=
  p.a+r.a=2*q.a ∧ p.b+r.b=2*q.b ∧ p.c+r.c=2*q.c ∧ p.d+r.d=2*q.d

instance (p q r : EapQ) : Decidable (eapQMid p q r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem eapQ_dist_eval (p q : EapQ) (k : ℕ)
    (hk : eapQConst p q = 144 * ((k : ℤ)^2)) (hz : eapQRad p q = 0) :
    (eapQX p-eapQX q)^2 + (eapQY p-eapQY q)^2 = (k : ℝ)^2 := by
  let a : ℝ := (p.a : ℝ) - (q.a : ℝ)
  let b : ℝ := (p.b : ℝ) - (q.b : ℝ)
  let c : ℝ := (p.c : ℝ) - (q.c : ℝ)
  let d : ℝ := (p.d : ℝ) - (q.d : ℝ)
  have h0 : 3*a^2 + 11*b^2 + c^2 + 33*d^2 = 144*(k : ℝ)^2 := by
    dsimp [a,b,c,d]
    exact_mod_cast hk
  have h1 : a*b + c*d = 0 := by
    dsimp [a,b,c,d]
    exact_mod_cast hz
  have h3 : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h11 : (Real.sqrt 11)^2 = (11 : ℝ) := Real.sq_sqrt (by norm_num)
  have h33 : (Real.sqrt 33)^2 = (33 : ℝ) := Real.sq_sqrt (by norm_num)
  have hc : Real.sqrt 3 * Real.sqrt 11 = Real.sqrt 33 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hh :
      (eapQX p-eapQX q)^2 + (eapQY p-eapQY q)^2 =
      (a^2 * (Real.sqrt 3)^2 + b^2 * (Real.sqrt 11)^2 + c^2 +
        d^2 * (Real.sqrt 33)^2 + 2*Real.sqrt 3*Real.sqrt 11*(a*b) + 2*Real.sqrt 33*(c*d))/144 := by
    simp only [eapQX, eapQY, a, b, c, d, ← hc]
    ring
  rw [hh, h3, h11, h33]
  have hadd : 2*Real.sqrt 3*Real.sqrt 11*(a*b) + 2*Real.sqrt 33*(c*d)=0 := by
    calc
      _ = 2*(Real.sqrt 3*Real.sqrt 11)*(a*b) + 2*Real.sqrt 33*(c*d) := by ring
      _ = 2*Real.sqrt 33*(a*b+c*d) := by rw [hc]; ring
      _ = 0 := by rw [h1, mul_zero]
  linarith

theorem eapQ_mid_eval (p q r : EapQ) (hm : eapQMid p q r) :
    eapQX q=(eapQX p+eapQX r)/2 ∧ eapQY q=(eapQY p+eapQY r)/2 := by
  obtain ⟨ha,hb,hc,hd⟩ := hm
  have ha' : (p.a:ℝ)+(r.a:ℝ)=2*(q.a:ℝ) := by exact_mod_cast ha
  have hb' : (p.b:ℝ)+(r.b:ℝ)=2*(q.b:ℝ) := by exact_mod_cast hb
  have hc' : (p.c:ℝ)+(r.c:ℝ)=2*(q.c:ℝ) := by exact_mod_cast hc
  have hd' : (p.d:ℝ)+(r.d:ℝ)=2*(q.d:ℝ) := by exact_mod_cast hd
  constructor
  · unfold eapQX
    linear_combination -(Real.sqrt 3)/24 * ha' - (Real.sqrt 11)/24 * hb'
  · unfold eapQY
    linear_combination -hc'/24 - (Real.sqrt 33)/24 * hd'

theorem eapLogicForce0 {a b d v : Bool} (h : ¬ (a = b ∧ b = d))
    (h1 : b = v) (h2 : d = v) : a = !v := by
  cases a <;> cases b <;> cases d <;> cases v <;> simp_all

theorem eapLogicForce1 {a b d v : Bool} (h : ¬ (a = b ∧ b = d))
    (h1 : a = v) (h2 : d = v) : b = !v := by
  cases a <;> cases b <;> cases d <;> cases v <;> simp_all

theorem eapLogicForce2 {a b d v : Bool} (h : ¬ (a = b ∧ b = d))
    (h1 : a = v) (h2 : b = v) : d = !v := by
  cases a <;> cases b <;> cases d <;> cases v <;> simp_all

theorem eapFinCertificate (c : Fin 56 → Bool)
    (p0 : c 0 = true) (p1 : c 1 = true) (p2 : c 2 = false) (p3 : c 3 = false)
    (h1 : ¬ (c 0 = c 8 ∧ c 8 = c 16))
    (h2 : ¬ (c 8 = c 0 ∧ c 0 = c 32))
    (h3 : ¬ (c 0 = c 9 ∧ c 9 = c 48))
    (h4 : ¬ (c 0 = c 16 ∧ c 16 = c 45))
    (h5 : ¬ (c 0 = c 32 ∧ c 32 = c 45))
    (h6 : ¬ (c 0 = c 48 ∧ c 48 = c 50))
    (h7 : ¬ (c 1 = c 4 ∧ c 4 = c 16))
    (h8 : ¬ (c 1 = c 4 ∧ c 4 = c 23))
    (h9 : ¬ (c 4 = c 1 ∧ c 1 = c 24))
    (h10 : ¬ (c 1 = c 5 ∧ c 5 = c 17))
    (h11 : ¬ (c 5 = c 1 ∧ c 1 = c 35))
    (h12 : ¬ (c 1 = c 5 ∧ c 5 = c 48))
    (h13 : ¬ (c 6 = c 1 ∧ c 1 = c 16))
    (h14 : ¬ (c 1 = c 6 ∧ c 6 = c 23))
    (h15 : ¬ (c 1 = c 6 ∧ c 6 = c 24))
    (h16 : ¬ (c 1 = c 7 ∧ c 7 = c 17))
    (h17 : ¬ (c 1 = c 7 ∧ c 7 = c 35))
    (h18 : ¬ (c 7 = c 1 ∧ c 1 = c 48))
    (h19 : ¬ (c 11 = c 1 ∧ c 1 = c 17))
    (h20 : ¬ (c 1 = c 11 ∧ c 11 = c 35))
    (h21 : ¬ (c 1 = c 11 ∧ c 11 = c 48))
    (h22 : ¬ (c 1 = c 16 ∧ c 16 = c 42))
    (h23 : ¬ (c 23 = c 1 ∧ c 1 = c 42))
    (h24 : ¬ (c 1 = c 24 ∧ c 24 = c 42))
    (h25 : ¬ (c 2 = c 13 ∧ c 13 = c 24))
    (h26 : ¬ (c 2 = c 15 ∧ c 15 = c 20))
    (h28 : ¬ (c 15 = c 2 ∧ c 2 = c 39))
    (h29 : ¬ (c 2 = c 17 ∧ c 17 = c 20))
    (h30 : ¬ (c 17 = c 2 ∧ c 2 = c 31))
    (h31 : ¬ (c 2 = c 17 ∧ c 17 = c 39))
    (h32 : ¬ (c 2 = c 24 ∧ c 24 = c 43))
    (h33 : ¬ (c 3 = c 23 ∧ c 23 = c 38))
    (h34 : ¬ (c 3 = c 23 ∧ c 23 = c 47))
    (h35 : ¬ (c 3 = c 35 ∧ c 35 = c 40))
    (h36 : ¬ (c 3 = c 35 ∧ c 35 = c 51))
    (h37 : ¬ (c 3 = c 38 ∧ c 38 = c 54))
    (h38 : ¬ (c 47 = c 3 ∧ c 3 = c 54))
    (h39 : ¬ (c 4 = c 9 ∧ c 9 = c 25))
    (h40 : ¬ (c 9 = c 4 ∧ c 4 = c 53))
    (h41 : ¬ (c 4 = c 25 ∧ c 25 = c 40))
    (h42 : ¬ (c 4 = c 29 ∧ c 29 = c 46))
    (h43 : ¬ (c 4 = c 40 ∧ c 40 = c 53))
    (h44 : ¬ (c 5 = c 8 ∧ c 8 = c 14))
    (h45 : ¬ (c 5 = c 14 ∧ c 14 = c 43))
    (h46 : ¬ (c 5 = c 21 ∧ c 21 = c 36))
    (h47 : ¬ (c 21 = c 5 ∧ c 5 = c 37))
    (h48 : ¬ (c 6 = c 18 ∧ c 18 = c 33))
    (h49 : ¬ (c 6 = c 18 ∧ c 18 = c 39))
    (h50 : ¬ (c 6 = c 18 ∧ c 18 = c 51))
    (h51 : ¬ (c 39 = c 6 ∧ c 6 = c 55))
    (h52 : ¬ (c 6 = c 51 ∧ c 51 = c 55))
    (h53 : ¬ (c 7 = c 13 ∧ c 13 = c 18))
    (h54 : ¬ (c 7 = c 13 ∧ c 13 = c 27))
    (h55 : ¬ (c 13 = c 7 ∧ c 7 = c 53))
    (h56 : ¬ (c 7 = c 18 ∧ c 18 = c 28))
    (h57 : ¬ (c 7 = c 18 ∧ c 18 = c 47))
    (h58 : ¬ (c 27 = c 7 ∧ c 7 = c 47))
    (h59 : ¬ (c 7 = c 47 ∧ c 47 = c 53))
    (h60 : ¬ (c 8 = c 10 ∧ c 10 = c 16))
    (h61 : ¬ (c 8 = c 14 ∧ c 14 = c 12))
    (h62 : ¬ (c 8 = c 16 ∧ c 16 = c 49))
    (h63 : ¬ (c 8 = c 26 ∧ c 26 = c 47))
    (h64 : ¬ (c 8 = c 32 ∧ c 32 = c 49))
    (h65 : ¬ (c 9 = c 25 ∧ c 25 = c 19))
    (h66 : ¬ (c 9 = c 19 ∧ c 19 = c 53))
    (h67 : ¬ (c 9 = c 30 ∧ c 30 = c 48))
    (h68 : ¬ (c 10 = c 20 ∧ c 20 = c 15))
    (h69 : ¬ (c 10 = c 15 ∧ c 15 = c 39))
    (h70 : ¬ (c 10 = c 16 ∧ c 16 = c 45))
    (h71 : ¬ (c 10 = c 17 ∧ c 17 = c 20))
    (h72 : ¬ (c 10 = c 17 ∧ c 17 = c 39))
    (h73 : ¬ (c 11 = c 12 ∧ c 12 = c 41))
    (h74 : ¬ (c 11 = c 25 ∧ c 25 = c 26))
    (h75 : ¬ (c 11 = c 25 ∧ c 25 = c 38))
    (h76 : ¬ (c 11 = c 25 ∧ c 25 = c 45))
    (h77 : ¬ (c 34 = c 11 ∧ c 11 = c 38))
    (h78 : ¬ (c 11 = c 34 ∧ c 34 = c 45))
    (h79 : ¬ (c 11 = c 38 ∧ c 38 = c 55))
    (h80 : ¬ (c 45 = c 11 ∧ c 11 = c 55))
    (h81 : ¬ (c 12 = c 14 ∧ c 14 = c 43))
    (h82 : ¬ (c 12 = c 15 ∧ c 15 = c 44))
    (h83 : ¬ (c 13 = c 18 ∧ c 18 = c 36))
    (h84 : ¬ (c 13 = c 18 ∧ c 18 = c 41))
    (h85 : ¬ (c 27 = c 13 ∧ c 13 = c 41))
    (h86 : ¬ (c 13 = c 36 ∧ c 36 = c 53))
    (h87 : ¬ (c 14 = c 18 ∧ c 18 = c 25))
    (h88 : ¬ (c 14 = c 20 ∧ c 20 = c 42))
    (h89 : ¬ (c 14 = c 20 ∧ c 20 = c 46))
    (h90 : ¬ (c 14 = c 42 ∧ c 42 = c 50))
    (h91 : ¬ (c 46 = c 14 ∧ c 14 = c 50))
    (h92 : ¬ (c 15 = c 44 ∧ c 44 = c 37))
    (h93 : ¬ (c 16 = c 45 ∧ c 45 = c 49))
    (h94 : ¬ (c 18 = c 28 ∧ c 28 = c 36))
    (h95 : ¬ (c 18 = c 28 ∧ c 28 = c 41))
    (h96 : ¬ (c 18 = c 29 ∧ c 29 = c 33))
    (h97 : ¬ (c 18 = c 29 ∧ c 29 = c 39))
    (h98 : ¬ (c 29 = c 18 ∧ c 18 = c 51))
    (h99 : ¬ (c 18 = c 33 ∧ c 33 = c 52))
    (h100 : ¬ (c 18 = c 36 ∧ c 36 = c 47))
    (h101 : ¬ (c 39 = c 18 ∧ c 18 = c 52))
    (h102 : ¬ (c 41 = c 18 ∧ c 18 = c 47))
    (h103 : ¬ (c 18 = c 51 ∧ c 51 = c 52))
    (h104 : ¬ (c 19 = c 25 ∧ c 25 = c 40))
    (h106 : ¬ (c 19 = c 42 ∧ c 42 = c 52))
    (h107 : ¬ (c 20 = c 27 ∧ c 27 = c 42))
    (h108 : ¬ (c 27 = c 20 ∧ c 20 = c 46))
    (h109 : ¬ (c 20 = c 33 ∧ c 33 = c 40))
    (h110 : ¬ (c 20 = c 42 ∧ c 42 = c 34))
    (h111 : ¬ (c 21 = c 25 ∧ c 25 = c 26))
    (h112 : ¬ (c 21 = c 25 ∧ c 25 = c 38))
    (h113 : ¬ (c 21 = c 25 ∧ c 25 = c 45))
    (h114 : ¬ (c 21 = c 38 ∧ c 38 = c 55))
    (h116 : ¬ (c 22 = c 24 ∧ c 24 = c 54))
    (h117 : ¬ (c 22 = c 44 ∧ c 44 = c 46))
    (h118 : ¬ (c 23 = c 30 ∧ c 30 = c 38))
    (h119 : ¬ (c 30 = c 23 ∧ c 23 = c 47))
    (h120 : ¬ (c 24 = c 32 ∧ c 32 = c 54))
    (h122 : ¬ (c 27 = c 42 ∧ c 42 = c 50))
    (h124 : ¬ (c 28 = c 38 ∧ c 38 = c 43))
    (h125 : ¬ (c 30 = c 38 ∧ c 38 = c 54))
    (h127 : ¬ (c 30 = c 48 ∧ c 48 = c 50))
    (h128 : ¬ (c 31 = c 50 ∧ c 50 = c 51))
    (h130 : ¬ (c 34 = c 42 ∧ c 42 = c 50))
    (h132 : ¬ (c 49 = c 35 ∧ c 35 = c 51))
    (h134 : ¬ (c 39 = c 52 ∧ c 52 = c 55))
    : False := by
  cases x17 : c 17
  · have x20 := eapLogicForce2 h29 p2 x17
    have x31 := eapLogicForce2 h30 x17 p2
    have x39 := eapLogicForce2 h31 p2 x17
    cases x18 : c 18
    · cases x6 : c 6
      · have x33 := eapLogicForce2 h48 x6 x18
        have x51 := eapLogicForce2 h50 x6 x18
        have x40 := eapLogicForce2 h109 x20 x33
        have x35 := eapLogicForce1 h35 p3 x40
        have x5 := eapLogicForce0 h11 p1 x35
        have x7 := eapLogicForce1 h17 p1 x35
        have x11 := eapLogicForce1 h20 p1 x35
        have x13 := eapLogicForce1 h53 x7 x18
        have x28 := eapLogicForce2 h56 x7 x18
        have x47 := eapLogicForce2 h57 x7 x18
        have x50 := eapLogicForce1 h128 x31 x51
        have x49 := eapLogicForce0 h132 x35 x51
        cases x42 : c 42
        · have x14 := eapLogicForce0 h90 x42 x50
          have x46 := eapLogicForce2 h89 x14 x20
          have x27 := eapLogicForce0 h122 x42 x50
          have x41 := eapLogicForce2 h85 x27 x13
          have x12 := eapLogicForce1 h73 x11 x41
          have x8 := eapLogicForce0 h61 x14 x12
          have x16 := eapLogicForce1 h62 x8 x49
          have x45 := eapLogicForce2 h4 p0 x16
          have x4 := eapLogicForce1 h7 p1 x16
          have x25 := eapLogicForce1 h41 x4 x40
          have x29 := eapLogicForce1 h42 x4 x46
          have x53 := eapLogicForce2 h43 x4 x40
          have x32 := eapLogicForce1 h64 x8 x49
          have x34 := eapLogicForce1 h78 x11 x45
          have x55 := eapLogicForce2 h80 x45 x11
          have x43 := eapLogicForce2 h81 x12 x14
          have x24 := eapLogicForce1 h32 p2 x43
          have x36 := eapLogicForce1 h86 x13 x53
          have x21 := eapLogicForce1 h46 x5 x36
          have x26 := eapLogicForce2 h111 x21 x25
          have x38 := eapLogicForce2 h112 x21 x25
          have x23 := eapLogicForce1 h33 p3 x38
          have x54 := eapLogicForce2 h37 p3 x38
          have x22 := eapLogicForce0 h116 x24 x54
          have x44 := eapLogicForce1 h117 x22 x46
          have x15 := eapLogicForce1 h82 x12 x44
          have x30 := eapLogicForce0 h119 x23 x47
          exact h120 ⟨x24.trans x32.symm, x32.trans x54.symm⟩
        · have x16 := eapLogicForce1 h22 p1 x42
          have x23 := eapLogicForce0 h23 p1 x42
          have x24 := eapLogicForce1 h24 p1 x42
          have x43 := eapLogicForce2 h32 p2 x24
          have x38 := eapLogicForce2 h33 p3 x23
          have x8 := eapLogicForce0 h62 x16 x49
          have x32 := eapLogicForce2 h2 x8 p0
          have x26 := eapLogicForce1 h63 x8 x47
          have x25 := eapLogicForce1 h74 x11 x26
          have x14 := eapLogicForce0 h88 x20 x42
          have x46 := eapLogicForce0 h91 x14 x50
          have x45 := eapLogicForce1 h93 x16 x49
          have x27 := eapLogicForce1 h107 x20 x42
          have x34 := eapLogicForce2 h110 x20 x42
          have x21 := eapLogicForce0 h112 x25 x38
          have x36 := eapLogicForce2 h46 x5 x21
          have x37 := eapLogicForce2 h47 x21 x5
          have x53 := eapLogicForce2 h86 x13 x36
          have x4 := eapLogicForce0 h43 x40 x53
          have x9 := eapLogicForce1 h39 x4 x25
          have x29 := eapLogicForce1 h42 x4 x46
          have x19 := eapLogicForce1 h66 x9 x53
          have x52 := eapLogicForce2 h106 x19 x42
          have x54 := eapLogicForce2 h120 x24 x32
          exact h124 ⟨x28.trans x38.symm, x38.trans x43.symm⟩
      · have x16 := eapLogicForce2 h13 x6 p1
        have x23 := eapLogicForce2 h14 p1 x6
        have x24 := eapLogicForce2 h15 p1 x6
        have x13 := eapLogicForce1 h25 p2 x24
        have x43 := eapLogicForce2 h32 p2 x24
        have x38 := eapLogicForce2 h33 p3 x23
        have x47 := eapLogicForce2 h34 p3 x23
        have x55 := eapLogicForce2 h51 x39 x6
        have x28 := eapLogicForce0 h124 x38 x43
        have x7 := eapLogicForce0 h56 x18 x28
        have x35 := eapLogicForce2 h17 p1 x7
        have x48 := eapLogicForce2 h18 x7 p1
        have x40 := eapLogicForce2 h35 p3 x35
        have x51 := eapLogicForce2 h36 p3 x35
        have x27 := eapLogicForce2 h54 x7 x13
        have x53 := eapLogicForce2 h55 x13 x7
        have x36 := eapLogicForce2 h94 x18 x28
        have x41 := eapLogicForce2 h95 x18 x28
        have x33 := eapLogicForce1 h109 x20 x40
        have x29 := eapLogicForce1 h96 x18 x33
        have x52 := eapLogicForce2 h99 x18 x33
        have x50 := eapLogicForce1 h128 x31 x51
        have x42 := eapLogicForce1 h122 x27 x50
        have x14 := eapLogicForce0 h88 x20 x42
        have x25 := eapLogicForce2 h87 x14 x18
        have x4 := eapLogicForce0 h41 x25 x40
        have x9 := eapLogicForce0 h40 x4 x53
        have x19 := eapLogicForce2 h65 x9 x25
        have x11 := eapLogicForce0 h75 x25 x38
        have x45 := eapLogicForce0 h80 x11 x55
        have x32 := eapLogicForce1 h5 p0 x45
        have x46 := eapLogicForce0 h91 x14 x50
        have x34 := eapLogicForce2 h110 x20 x42
        have x21 := eapLogicForce0 h112 x25 x38
        have x54 := eapLogicForce2 h120 x24 x32
        have x30 := eapLogicForce0 h125 x38 x54
        exact h127 ⟨x30.trans x48.symm, x48.trans x50.symm⟩
    · have x6 := eapLogicForce0 h49 x18 x39
      have x29 := eapLogicForce1 h97 x18 x39
      have x52 := eapLogicForce2 h101 x39 x18
      cases x42 : c 42
      · have x19 := eapLogicForce0 h106 x42 x52
        cases x7 : c 7
        · cases x47 : c 47
          · have x23 := eapLogicForce1 h34 p3 x47
            have x4 := eapLogicForce1 h8 p1 x23
            have x54 := eapLogicForce2 h38 x47 p3
            have x46 := eapLogicForce2 h42 x4 x29
            have x27 := eapLogicForce0 h58 x7 x47
            have x53 := eapLogicForce2 h59 x7 x47
            have x9 := eapLogicForce0 h66 x19 x53
            have x25 := eapLogicForce2 h39 x4 x9
            have x14 := eapLogicForce0 h87 x18 x25
            have x50 := eapLogicForce2 h90 x14 x42
            have x48 := eapLogicForce1 h6 p0 x50
            have x30 := eapLogicForce1 h67 x9 x48
            have x40 := eapLogicForce2 h104 x19 x25
            have x35 := eapLogicForce1 h35 p3 x40
            have x5 := eapLogicForce0 h11 p1 x35
            have x11 := eapLogicForce1 h20 p1 x35
            have x8 := eapLogicForce1 h44 x5 x14
            have x16 := eapLogicForce2 h1 p0 x8
            have x32 := eapLogicForce2 h2 x8 p0
            have x43 := eapLogicForce2 h45 x5 x14
            exact h108 ⟨x27.trans x20.symm, x20.trans x46.symm⟩
          · have x36 := eapLogicForce1 h100 x18 x47
            have x41 := eapLogicForce0 h102 x18 x47
            cases x13 : c 13
            · have x24 := eapLogicForce2 h25 p2 x13
              have x4 := eapLogicForce0 h9 p1 x24
              have x46 := eapLogicForce2 h42 x4 x29
              have x27 := eapLogicForce2 h54 x7 x13
              have x53 := eapLogicForce2 h55 x13 x7
              have x9 := eapLogicForce0 h66 x19 x53
              have x25 := eapLogicForce2 h39 x4 x9
              have x14 := eapLogicForce0 h87 x18 x25
              have x50 := eapLogicForce2 h90 x14 x42
              have x48 := eapLogicForce1 h6 p0 x50
              have x30 := eapLogicForce1 h67 x9 x48
              have x40 := eapLogicForce2 h104 x19 x25
              have x35 := eapLogicForce1 h35 p3 x40
              have x5 := eapLogicForce0 h11 p1 x35
              have x11 := eapLogicForce1 h20 p1 x35
              have x8 := eapLogicForce1 h44 x5 x14
              have x16 := eapLogicForce2 h1 p0 x8
              have x32 := eapLogicForce2 h2 x8 p0
              have x43 := eapLogicForce2 h45 x5 x14
              have x21 := eapLogicForce1 h46 x5 x36
              have x26 := eapLogicForce1 h63 x8 x47
              have x12 := eapLogicForce1 h73 x11 x41
              exact h108 ⟨x27.trans x20.symm, x20.trans x46.symm⟩
            · cases x27 : c 27
              · have x50 := eapLogicForce2 h122 x27 x42
                have x48 := eapLogicForce1 h6 p0 x50
                have x51 := eapLogicForce2 h128 x31 x50
                have x35 := eapLogicForce1 h36 p3 x51
                have x5 := eapLogicForce0 h11 p1 x35
                have x11 := eapLogicForce1 h20 p1 x35
                have x21 := eapLogicForce1 h46 x5 x36
                have x55 := eapLogicForce2 h52 x6 x51
                have x12 := eapLogicForce1 h73 x11 x41
                have x38 := eapLogicForce1 h114 x21 x55
                have x23 := eapLogicForce1 h33 p3 x38
                have x4 := eapLogicForce1 h8 p1 x23
                have x54 := eapLogicForce2 h37 p3 x38
                have x46 := eapLogicForce2 h42 x4 x29
                have x25 := eapLogicForce1 h75 x11 x38
                have x9 := eapLogicForce0 h65 x25 x19
                have x53 := eapLogicForce2 h40 x9 x4
                have x30 := eapLogicForce1 h67 x9 x48
                have x34 := eapLogicForce0 h77 x11 x38
                have x14 := eapLogicForce0 h87 x18 x25
                have x8 := eapLogicForce1 h44 x5 x14
                have x16 := eapLogicForce2 h1 p0 x8
                have x32 := eapLogicForce2 h2 x8 p0
                have x43 := eapLogicForce2 h45 x5 x14
                have x26 := eapLogicForce1 h63 x8 x47
                have x40 := eapLogicForce2 h104 x19 x25
                have x45 := eapLogicForce2 h113 x21 x25
                have x10 := eapLogicForce0 h70 x16 x45
                have x15 := eapLogicForce2 h68 x10 x20
                have x49 := eapLogicForce2 h93 x16 x45
                exact h119 ⟨x30.trans x23.symm, x23.trans x47.symm⟩
              · have x46 := eapLogicForce2 h108 x27 x20
                have x4 := eapLogicForce0 h42 x29 x46
                have x16 := eapLogicForce2 h7 p1 x4
                have x23 := eapLogicForce2 h8 p1 x4
                have x24 := eapLogicForce2 h9 x4 p1
                have x43 := eapLogicForce2 h32 p2 x24
                have x38 := eapLogicForce2 h33 p3 x23
                have x28 := eapLogicForce0 h124 x38 x43
                cases x11 : c 11
                · have x12 := eapLogicForce1 h73 x11 x41
                  have x14 := eapLogicForce1 h81 x12 x43
                  have x50 := eapLogicForce2 h90 x14 x42
                  have x48 := eapLogicForce1 h6 p0 x50
                  have x51 := eapLogicForce2 h128 x31 x50
                  have x35 := eapLogicForce1 h36 p3 x51
                  have x5 := eapLogicForce0 h11 p1 x35
                  have x8 := eapLogicForce1 h44 x5 x14
                  have x32 := eapLogicForce2 h2 x8 p0
                  have x21 := eapLogicForce1 h46 x5 x36
                  have x55 := eapLogicForce2 h52 x6 x51
                  have x26 := eapLogicForce1 h63 x8 x47
                  have x25 := eapLogicForce1 h74 x11 x26
                  have x9 := eapLogicForce1 h39 x4 x25
                  have x40 := eapLogicForce2 h41 x4 x25
                  have x30 := eapLogicForce1 h67 x9 x48
                  exact h112 ⟨x21.trans x25.symm, x25.trans x38.symm⟩
                · have x35 := eapLogicForce2 h20 p1 x11
                  have x48 := eapLogicForce2 h21 p1 x11
                  have x40 := eapLogicForce2 h35 p3 x35
                  have x51 := eapLogicForce2 h36 p3 x35
                  have x25 := eapLogicForce1 h41 x4 x40
                  have x53 := eapLogicForce2 h43 x4 x40
                  have x34 := eapLogicForce0 h77 x11 x38
                  have x55 := eapLogicForce2 h79 x11 x38
                  have x33 := eapLogicForce1 h109 x20 x40
                  have x50 := eapLogicForce1 h128 x31 x51
                  have x14 := eapLogicForce0 h90 x42 x50
                  have x5 := eapLogicForce0 h45 x14 x43
                  have x21 := eapLogicForce1 h46 x5 x36
                  have x12 := eapLogicForce0 h81 x14 x43
                  have x30 := eapLogicForce0 h127 x48 x50
                  have x54 := eapLogicForce2 h125 x30 x38
                  have x22 := eapLogicForce0 h116 x24 x54
                  have x32 := eapLogicForce1 h120 x24 x54
                  have x8 := eapLogicForce0 h2 p0 x32
                  have x45 := eapLogicForce2 h5 p0 x32
                  have x10 := eapLogicForce1 h60 x8 x16
                  have x49 := eapLogicForce2 h62 x8 x16
                  have x15 := eapLogicForce2 h68 x10 x20
                  have x44 := eapLogicForce2 h82 x12 x15
                  exact h130 ⟨x34.trans x42.symm, x42.trans x50.symm⟩
        · have x35 := eapLogicForce2 h17 p1 x7
          have x48 := eapLogicForce2 h18 x7 p1
          have x40 := eapLogicForce2 h35 p3 x35
          have x51 := eapLogicForce2 h36 p3 x35
          have x13 := eapLogicForce1 h53 x7 x18
          have x24 := eapLogicForce2 h25 p2 x13
          have x4 := eapLogicForce0 h9 p1 x24
          have x46 := eapLogicForce2 h42 x4 x29
          have x28 := eapLogicForce2 h56 x7 x18
          have x47 := eapLogicForce2 h57 x7 x18
          have x23 := eapLogicForce1 h34 p3 x47
          have x54 := eapLogicForce2 h38 x47 p3
          have x14 := eapLogicForce0 h89 x20 x46
          have x50 := eapLogicForce2 h90 x14 x42
          have x25 := eapLogicForce1 h104 x19 x40
          have x9 := eapLogicForce1 h39 x4 x25
          have x53 := eapLogicForce2 h66 x9 x19
          have x36 := eapLogicForce1 h86 x13 x53
          have x27 := eapLogicForce0 h108 x20 x46
          have x41 := eapLogicForce2 h85 x27 x13
          have x33 := eapLogicForce1 h109 x20 x40
          have x22 := eapLogicForce0 h116 x24 x54
          have x32 := eapLogicForce1 h120 x24 x54
          exact h128 ⟨x31.trans x50.symm, x50.trans x51.symm⟩
      · have x16 := eapLogicForce1 h22 p1 x42
        have x23 := eapLogicForce0 h23 p1 x42
        have x24 := eapLogicForce1 h24 p1 x42
        have x13 := eapLogicForce1 h25 p2 x24
        have x43 := eapLogicForce2 h32 p2 x24
        have x38 := eapLogicForce2 h33 p3 x23
        have x47 := eapLogicForce2 h34 p3 x23
        have x7 := eapLogicForce0 h53 x13 x18
        have x36 := eapLogicForce2 h83 x13 x18
        have x41 := eapLogicForce2 h84 x13 x18
        have x14 := eapLogicForce0 h88 x20 x42
        have x27 := eapLogicForce1 h107 x20 x42
        have x34 := eapLogicForce2 h110 x20 x42
        have x28 := eapLogicForce0 h124 x38 x43
        cases x11 : c 11
        · have x12 := eapLogicForce1 h73 x11 x41
          have x45 := eapLogicForce2 h78 x11 x34
          have x32 := eapLogicForce1 h5 p0 x45
          have x54 := eapLogicForce2 h120 x24 x32
          have x30 := eapLogicForce0 h125 x38 x54
          cases x8 : c 8
          · have x5 := eapLogicForce0 h44 x8 x14
            have x35 := eapLogicForce2 h11 x5 p1
            have x48 := eapLogicForce2 h12 p1 x5
            have x40 := eapLogicForce2 h35 p3 x35
            have x51 := eapLogicForce2 h36 p3 x35
            have x10 := eapLogicForce1 h60 x8 x16
            have x49 := eapLogicForce2 h62 x8 x16
            have x9 := eapLogicForce0 h67 x30 x48
            have x15 := eapLogicForce2 h68 x10 x20
            have x33 := eapLogicForce1 h109 x20 x40
            have x50 := eapLogicForce2 h127 x30 x48
            exact h128 ⟨x31.trans x50.symm, x50.trans x51.symm⟩
          · have x26 := eapLogicForce1 h63 x8 x47
            have x25 := eapLogicForce1 h74 x11 x26
            have x21 := eapLogicForce0 h112 x25 x38
            have x5 := eapLogicForce0 h46 x21 x36
            have x35 := eapLogicForce2 h11 x5 p1
            have x48 := eapLogicForce2 h12 p1 x5
            have x40 := eapLogicForce2 h35 p3 x35
            have x51 := eapLogicForce2 h36 p3 x35
            have x4 := eapLogicForce0 h41 x25 x40
            have x46 := eapLogicForce2 h42 x4 x29
            have x9 := eapLogicForce0 h67 x30 x48
            have x19 := eapLogicForce2 h65 x9 x25
            have x33 := eapLogicForce1 h109 x20 x40
            have x50 := eapLogicForce2 h127 x30 x48
            exact h128 ⟨x31.trans x50.symm, x50.trans x51.symm⟩
        · have x35 := eapLogicForce2 h20 p1 x11
          have x48 := eapLogicForce2 h21 p1 x11
          have x40 := eapLogicForce2 h35 p3 x35
          have x51 := eapLogicForce2 h36 p3 x35
          have x25 := eapLogicForce1 h75 x11 x38
          have x55 := eapLogicForce2 h79 x11 x38
          have x33 := eapLogicForce1 h109 x20 x40
          have x50 := eapLogicForce1 h128 x31 x51
          have x46 := eapLogicForce0 h91 x14 x50
          have x30 := eapLogicForce0 h127 x48 x50
          have x54 := eapLogicForce2 h125 x30 x38
          have x22 := eapLogicForce0 h116 x24 x54
          have x44 := eapLogicForce1 h117 x22 x46
          have x32 := eapLogicForce1 h120 x24 x54
          have x8 := eapLogicForce0 h2 p0 x32
          have x45 := eapLogicForce2 h5 p0 x32
          have x5 := eapLogicForce0 h44 x8 x14
          have x10 := eapLogicForce1 h60 x8 x16
          have x12 := eapLogicForce2 h61 x8 x14
          have x49 := eapLogicForce2 h62 x8 x16
          have x15 := eapLogicForce2 h68 x10 x20
          have x37 := eapLogicForce2 h92 x15 x44
          have x21 := eapLogicForce0 h47 x5 x37
          have x26 := eapLogicForce2 h111 x21 x25
          exact h113 ⟨x21.trans x25.symm, x25.trans x45.symm⟩
  · have x5 := eapLogicForce1 h10 p1 x17
    have x7 := eapLogicForce1 h16 p1 x17
    have x11 := eapLogicForce0 h19 p1 x17
    cases x18 : c 18
    · have x13 := eapLogicForce1 h53 x7 x18
      have x28 := eapLogicForce2 h56 x7 x18
      have x47 := eapLogicForce2 h57 x7 x18
      cases x38 : c 38
      · have x23 := eapLogicForce1 h33 p3 x38
        have x4 := eapLogicForce1 h8 p1 x23
        have x6 := eapLogicForce1 h14 p1 x23
        have x42 := eapLogicForce2 h23 x23 p1
        have x54 := eapLogicForce2 h37 p3 x38
        have x33 := eapLogicForce2 h48 x6 x18
        have x39 := eapLogicForce2 h49 x6 x18
        have x51 := eapLogicForce2 h50 x6 x18
        have x10 := eapLogicForce0 h72 x17 x39
        have x25 := eapLogicForce1 h75 x11 x38
        have x34 := eapLogicForce0 h77 x11 x38
        have x55 := eapLogicForce2 h79 x11 x38
        have x30 := eapLogicForce0 h119 x23 x47
        have x52 := eapLogicForce1 h134 x39 x55
        have x19 := eapLogicForce0 h106 x42 x52
        have x9 := eapLogicForce0 h65 x25 x19
        have x53 := eapLogicForce2 h40 x9 x4
        have x48 := eapLogicForce2 h67 x9 x30
        have x50 := eapLogicForce2 h6 p0 x48
        have x36 := eapLogicForce1 h86 x13 x53
        have x21 := eapLogicForce1 h46 x5 x36
        have x14 := eapLogicForce0 h90 x42 x50
        have x40 := eapLogicForce2 h104 x19 x25
        have x35 := eapLogicForce1 h35 p3 x40
        have x26 := eapLogicForce2 h111 x21 x25
        have x45 := eapLogicForce2 h113 x21 x25
        have x16 := eapLogicForce1 h70 x10 x45
        have x8 := eapLogicForce1 h1 p0 x16
        have x27 := eapLogicForce0 h122 x42 x50
        have x41 := eapLogicForce2 h85 x27 x13
        have x12 := eapLogicForce1 h73 x11 x41
        have x43 := eapLogicForce2 h81 x12 x14
        have x24 := eapLogicForce1 h32 p2 x43
        have x22 := eapLogicForce0 h116 x24 x54
        have x32 := eapLogicForce1 h120 x24 x54
        have x49 := eapLogicForce2 h64 x8 x32
        exact h132 ⟨x49.trans x35.symm, x35.trans x51.symm⟩
      · have x43 := eapLogicForce2 h124 x28 x38
        have x24 := eapLogicForce1 h32 p2 x43
        have x4 := eapLogicForce0 h9 p1 x24
        have x6 := eapLogicForce1 h15 p1 x24
        have x42 := eapLogicForce2 h24 p1 x24
        have x14 := eapLogicForce1 h45 x5 x43
        have x33 := eapLogicForce2 h48 x6 x18
        have x39 := eapLogicForce2 h49 x6 x18
        have x51 := eapLogicForce2 h50 x6 x18
        have x10 := eapLogicForce0 h72 x17 x39
        cases x20 : c 20
        · have x15 := eapLogicForce1 h26 p2 x20
          have x27 := eapLogicForce1 h107 x20 x42
          have x41 := eapLogicForce2 h85 x27 x13
          have x12 := eapLogicForce1 h73 x11 x41
          have x8 := eapLogicForce0 h61 x14 x12
          have x16 := eapLogicForce2 h60 x8 x10
          have x45 := eapLogicForce2 h4 p0 x16
          have x25 := eapLogicForce1 h76 x11 x45
          have x34 := eapLogicForce1 h78 x11 x45
          have x55 := eapLogicForce2 h80 x45 x11
          have x44 := eapLogicForce2 h82 x12 x15
          have x21 := eapLogicForce0 h112 x25 x38
          have x36 := eapLogicForce2 h46 x5 x21
          have x37 := eapLogicForce2 h47 x21 x5
          have x53 := eapLogicForce2 h86 x13 x36
          have x9 := eapLogicForce0 h40 x4 x53
          have x48 := eapLogicForce2 h3 p0 x9
          have x40 := eapLogicForce1 h43 x4 x53
          have x19 := eapLogicForce2 h65 x9 x25
          have x52 := eapLogicForce2 h106 x19 x42
          exact h134 ⟨x39.trans x52.symm, x52.trans x55.symm⟩
        · have x46 := eapLogicForce2 h89 x14 x20
          have x29 := eapLogicForce1 h42 x4 x46
          have x40 := eapLogicForce2 h109 x20 x33
          have x35 := eapLogicForce1 h35 p3 x40
          have x25 := eapLogicForce1 h41 x4 x40
          have x53 := eapLogicForce2 h43 x4 x40
          have x36 := eapLogicForce1 h86 x13 x53
          have x21 := eapLogicForce1 h46 x5 x36
          have x26 := eapLogicForce2 h111 x21 x25
          exact h112 ⟨x21.trans x25.symm, x25.trans x38.symm⟩
    · cases x47 : c 47
      · have x23 := eapLogicForce1 h34 p3 x47
        have x4 := eapLogicForce1 h8 p1 x23
        have x6 := eapLogicForce1 h14 p1 x23
        have x42 := eapLogicForce2 h23 x23 p1
        have x54 := eapLogicForce2 h38 x47 p3
        have x27 := eapLogicForce0 h58 x7 x47
        have x53 := eapLogicForce2 h59 x7 x47
        cases x13 : c 13
        · have x24 := eapLogicForce2 h25 p2 x13
          have x22 := eapLogicForce0 h116 x24 x54
          have x32 := eapLogicForce1 h120 x24 x54
          cases x20 : c 20
          · have x15 := eapLogicForce1 h26 p2 x20
            have x14 := eapLogicForce0 h88 x20 x42
            have x25 := eapLogicForce2 h87 x14 x18
            have x9 := eapLogicForce1 h39 x4 x25
            have x48 := eapLogicForce2 h3 p0 x9
            have x40 := eapLogicForce2 h41 x4 x25
            have x19 := eapLogicForce1 h66 x9 x53
            have x26 := eapLogicForce2 h74 x11 x25
            have x38 := eapLogicForce2 h75 x11 x25
            have x45 := eapLogicForce2 h76 x11 x25
            have x16 := eapLogicForce1 h4 p0 x45
            have x52 := eapLogicForce2 h106 x19 x42
            have x33 := eapLogicForce1 h99 x18 x52
            have x39 := eapLogicForce0 h101 x18 x52
            have x55 := eapLogicForce2 h51 x39 x6
            have x51 := eapLogicForce1 h103 x18 x52
            have x35 := eapLogicForce1 h36 p3 x51
            have x34 := eapLogicForce2 h110 x20 x42
            have x21 := eapLogicForce0 h114 x38 x55
            have x36 := eapLogicForce2 h46 x5 x21
            have x37 := eapLogicForce2 h47 x21 x5
            have x44 := eapLogicForce1 h92 x15 x37
            have x28 := eapLogicForce1 h94 x18 x36
            have x46 := eapLogicForce2 h117 x22 x44
            have x50 := eapLogicForce2 h91 x46 x14
            have x30 := eapLogicForce1 h118 x23 x38
            exact h127 ⟨x30.trans x48.symm, x48.trans x50.symm⟩
          · have x10 := eapLogicForce0 h71 x17 x20
            have x46 := eapLogicForce2 h108 x27 x20
            have x29 := eapLogicForce1 h42 x4 x46
            have x33 := eapLogicForce2 h96 x18 x29
            have x39 := eapLogicForce2 h97 x18 x29
            have x15 := eapLogicForce0 h28 p2 x39
            have x55 := eapLogicForce2 h51 x39 x6
            have x51 := eapLogicForce2 h98 x29 x18
            have x35 := eapLogicForce1 h36 p3 x51
            have x44 := eapLogicForce1 h117 x22 x46
            have x12 := eapLogicForce0 h82 x15 x44
            have x41 := eapLogicForce2 h73 x11 x12
            have x37 := eapLogicForce2 h92 x15 x44
            have x21 := eapLogicForce0 h47 x5 x37
            have x28 := eapLogicForce1 h95 x18 x41
            have x38 := eapLogicForce1 h114 x21 x55
            have x25 := eapLogicForce1 h75 x11 x38
            have x34 := eapLogicForce0 h77 x11 x38
            have x14 := eapLogicForce0 h87 x18 x25
            have x8 := eapLogicForce1 h44 x5 x14
            have x16 := eapLogicForce2 h1 p0 x8
            have x43 := eapLogicForce2 h45 x5 x14
            have x45 := eapLogicForce2 h70 x10 x16
            have x50 := eapLogicForce2 h90 x14 x42
            have x48 := eapLogicForce1 h6 p0 x50
            have x26 := eapLogicForce2 h111 x21 x25
            exact h113 ⟨x21.trans x25.symm, x25.trans x45.symm⟩
        · have x36 := eapLogicForce2 h83 x13 x18
          have x21 := eapLogicForce1 h46 x5 x36
          have x41 := eapLogicForce2 h84 x13 x18
          have x12 := eapLogicForce1 h73 x11 x41
          cases x25 : c 25
          · have x9 := eapLogicForce1 h39 x4 x25
            have x48 := eapLogicForce2 h3 p0 x9
            have x40 := eapLogicForce2 h41 x4 x25
            have x19 := eapLogicForce1 h66 x9 x53
            have x26 := eapLogicForce2 h74 x11 x25
            have x38 := eapLogicForce2 h75 x11 x25
            have x45 := eapLogicForce2 h76 x11 x25
            have x16 := eapLogicForce1 h4 p0 x45
            have x32 := eapLogicForce1 h5 p0 x45
            have x52 := eapLogicForce2 h106 x19 x42
            have x33 := eapLogicForce1 h99 x18 x52
            have x39 := eapLogicForce0 h101 x18 x52
            have x15 := eapLogicForce0 h28 p2 x39
            have x55 := eapLogicForce2 h51 x39 x6
            have x44 := eapLogicForce2 h82 x12 x15
            have x51 := eapLogicForce1 h103 x18 x52
            have x35 := eapLogicForce1 h36 p3 x51
            exact h114 ⟨x21.trans x38.symm, x38.trans x55.symm⟩
          · have x14 := eapLogicForce0 h87 x18 x25
            have x8 := eapLogicForce1 h44 x5 x14
            have x16 := eapLogicForce2 h1 p0 x8
            have x32 := eapLogicForce2 h2 x8 p0
            have x43 := eapLogicForce2 h45 x5 x14
            have x20 := eapLogicForce1 h88 x14 x42
            have x10 := eapLogicForce0 h71 x17 x20
            have x45 := eapLogicForce2 h70 x10 x16
            have x50 := eapLogicForce2 h90 x14 x42
            have x48 := eapLogicForce1 h6 p0 x50
            have x46 := eapLogicForce2 h108 x27 x20
            have x29 := eapLogicForce1 h42 x4 x46
            have x33 := eapLogicForce2 h96 x18 x29
            have x39 := eapLogicForce2 h97 x18 x29
            have x15 := eapLogicForce0 h28 p2 x39
            have x55 := eapLogicForce2 h51 x39 x6
            have x44 := eapLogicForce2 h82 x12 x15
            have x51 := eapLogicForce2 h98 x29 x18
            have x35 := eapLogicForce1 h36 p3 x51
            have x26 := eapLogicForce2 h111 x21 x25
            have x38 := eapLogicForce2 h112 x21 x25
            have x34 := eapLogicForce0 h77 x11 x38
            exact h113 ⟨x21.trans x25.symm, x25.trans x45.symm⟩
      · have x36 := eapLogicForce1 h100 x18 x47
        have x21 := eapLogicForce1 h46 x5 x36
        have x41 := eapLogicForce0 h102 x18 x47
        have x12 := eapLogicForce1 h73 x11 x41
        cases x25 : c 25
        · have x26 := eapLogicForce2 h74 x11 x25
          have x8 := eapLogicForce0 h63 x26 x47
          have x14 := eapLogicForce2 h44 x5 x8
          have x38 := eapLogicForce2 h75 x11 x25
          have x45 := eapLogicForce2 h76 x11 x25
          have x16 := eapLogicForce1 h4 p0 x45
          have x32 := eapLogicForce1 h5 p0 x45
          have x10 := eapLogicForce1 h60 x8 x16
          have x49 := eapLogicForce2 h62 x8 x16
          have x20 := eapLogicForce2 h71 x10 x17
          have x15 := eapLogicForce1 h26 p2 x20
          have x39 := eapLogicForce2 h69 x10 x15
          have x43 := eapLogicForce2 h81 x12 x14
          have x24 := eapLogicForce1 h32 p2 x43
          have x4 := eapLogicForce0 h9 p1 x24
          have x6 := eapLogicForce1 h15 p1 x24
          have x42 := eapLogicForce2 h24 p1 x24
          have x9 := eapLogicForce1 h39 x4 x25
          have x48 := eapLogicForce2 h3 p0 x9
          have x40 := eapLogicForce2 h41 x4 x25
          have x55 := eapLogicForce2 h51 x39 x6
          have x44 := eapLogicForce2 h82 x12 x15
          have x27 := eapLogicForce1 h107 x20 x42
          have x34 := eapLogicForce2 h110 x20 x42
          exact h114 ⟨x21.trans x38.symm, x38.trans x55.symm⟩
        · have x14 := eapLogicForce0 h87 x18 x25
          have x8 := eapLogicForce1 h44 x5 x14
          have x16 := eapLogicForce2 h1 p0 x8
          have x32 := eapLogicForce2 h2 x8 p0
          have x43 := eapLogicForce2 h45 x5 x14
          have x26 := eapLogicForce1 h63 x8 x47
          have x38 := eapLogicForce2 h112 x21 x25
          have x23 := eapLogicForce1 h33 p3 x38
          have x4 := eapLogicForce1 h8 p1 x23
          have x6 := eapLogicForce1 h14 p1 x23
          have x42 := eapLogicForce2 h23 x23 p1
          have x54 := eapLogicForce2 h37 p3 x38
          have x34 := eapLogicForce0 h77 x11 x38
          have x55 := eapLogicForce2 h79 x11 x38
          have x20 := eapLogicForce1 h88 x14 x42
          have x10 := eapLogicForce0 h71 x17 x20
          have x45 := eapLogicForce2 h70 x10 x16
          have x50 := eapLogicForce2 h90 x14 x42
          have x48 := eapLogicForce1 h6 p0 x50
          exact h113 ⟨x21.trans x25.symm, x25.trans x45.symm⟩

def eapAP (c : EuclideanSpace ℝ (Fin 2) → Bool) : Prop :=
  ∃ p d, ‖d‖ = 1 ∧ c p = c (p+d) ∧ c (p+d) = c (p+d+d)

def eapEqs (c : EuclideanSpace ℝ (Fin 2) → Bool) : Prop :=
  ∀ (p q r : EuclideanSpace ℝ (Fin 2)),
    (dist p q = 1 ∧ dist p r = 1 ∧ dist q r = 1 ∨
     dist p q = 2 ∧ dist p r = 2 ∧ dist q r = 2) →
      ¬ (c p = c q ∧ c q = c r)

theorem eapGeomForbidAP {c : EuclideanSpace ℝ (Fin 2) → Bool} (hc : ¬ eapAP c)
    {a b d : EuclideanSpace ℝ (Fin 2)} (hm : b=(1/2 : ℝ) • (a+d)) (hu : dist a b = 1) :
    ¬ (c a = c b ∧ c b = c d) := by
  intro hh
  let u := b-a
  have hb : a+u=b := by dsimp [u]; abel
  have hs : b+b=a+d := by
    rw [← two_smul ℝ b, hm, smul_smul]
    norm_num
  have hd : b+u=d := by rw [show b+u=b+b-a by dsimp [u]; abel, hs]; abel
  have hu' : ‖u‖=1 := by simpa [u, dist_comm a b, dist_eq_norm] using hu
  exact hc ⟨a,u,hu',by simpa only [hb,hd] using hh⟩

def eapDistAlg (q q' : EapQ) (v : ℕ) : Prop :=
  eapQConst q q'=144*(v:ℤ)^2 ∧ eapQRad q q'=0

instance (q q' : EapQ) (v : ℕ) : Decidable (eapDistAlg q q' v) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem eapGeomDist {p q r : EuclideanSpace ℝ (Fin 2)} (hpq : dist p q = 1) (hpr : dist p r = 1)
    (hqr : dist q r = 1) {a b : EapQ} {v : ℕ} (hv : eapDistAlg a b v) :
    dist (eapMap p q r (eapQX a) (eapQY a)) (eapMap p q r (eapQX b) (eapQY b)) = (v:ℝ) := by
  have h := eapMap_dist_sq hpq hpr hqr (eapQX a) (eapQY a) (eapQX b) (eapQY b)
  rw [eapQ_dist_eval a b v hv.1 hv.2] at h
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp h

theorem eapGeomCertEq {c : EuclideanSpace ℝ (Fin 2) → Bool} {p q r : EuclideanSpace ℝ (Fin 2)}
    (hn : eapEqs c) (hpq : dist p q = 1) (hpr : dist p r = 1) (hqr : dist q r = 1)
    (a b d : EapQ) (k : ℕ) (hk : k=1 ∨ k=2)
    (hab : eapDistAlg a b k) (had : eapDistAlg a d k) (hbd : eapDistAlg b d k) :
    ¬ (c (eapMap p q r (eapQX a) (eapQY a)) = c (eapMap p q r (eapQX b) (eapQY b)) ∧
       c (eapMap p q r (eapQX b) (eapQY b)) = c (eapMap p q r (eapQX d) (eapQY d))) := by
  apply hn
  have h1 := eapGeomDist hpq hpr hqr hab
  have h2 := eapGeomDist hpq hpr hqr had
  have h3 := eapGeomDist hpq hpr hqr hbd
  rcases hk with h | h
  · exact Or.inl (by simpa only [h, Nat.cast_one] using And.intro h1 (And.intro h2 h3))
  · exact Or.inr (by simpa only [h, Nat.cast_ofNat] using And.intro h1 (And.intro h2 h3))

theorem eapGeomCertAP {c : EuclideanSpace ℝ (Fin 2) → Bool} {p q r : EuclideanSpace ℝ (Fin 2)}
    (hc : ¬ eapAP c) (hpq : dist p q = 1) (hpr : dist p r = 1) (hqr : dist q r = 1)
    (a b d : EapQ) (hu : eapDistAlg a b 1) (hm : eapQMid a b d) :
    ¬ (c (eapMap p q r (eapQX a) (eapQY a)) = c (eapMap p q r (eapQX b) (eapQY b)) ∧
       c (eapMap p q r (eapQX b) (eapQY b)) = c (eapMap p q r (eapQX d) (eapQY d))) := by
  have hh := eapQ_mid_eval a b d hm
  apply eapGeomForbidAP hc
  · rw [hh.1,hh.2]
    exact eapMap_mid p q r _ _ _ _
  · simpa using eapGeomDist hpq hpr hqr hu

def eapQset : Fin 56 → EapQ := ![
  ⟨-4,0,0,0⟩,
  ⟨0,0,0,0⟩,
  ⟨2,0,-6,0⟩,
  ⟨2,0,6,0⟩,
  ⟨-1,-3,3,-1⟩,
  ⟨-1,-3,-3,1⟩,
  ⟨2,0,0,2⟩,
  ⟨2,0,0,-2⟩,
  ⟨-3,-3,-3,-1⟩,
  ⟨-3,-3,3,1⟩,
  ⟨-1,-3,-3,-3⟩,
  ⟨-1,3,3,1⟩,
  ⟨-1,3,-9,1⟩,
  ⟨3,3,-3,-1⟩,
  ⟨-2,0,-6,0⟩,
  ⟨1,3,-9,-1⟩,
  ⟨-2,0,0,-2⟩,
  ⟨1,-3,-3,-1⟩,
  ⟨4,0,0,0⟩,
  ⟨-1,3,9,-1⟩,
  ⟨0,0,-6,-2⟩,
  ⟨-1,-3,9,1⟩,
  ⟨1,3,-15,1⟩,
  ⟨1,-3,3,1⟩,
  ⟨1,3,-3,1⟩,
  ⟨-2,0,6,0⟩,
  ⟨-3,-3,9,-1⟩,
  ⟨1,3,-3,-3⟩,
  ⟨6,0,0,2⟩,
  ⟨5,-3,-3,-1⟩,
  ⟨-1,-3,3,3⟩,
  ⟨3,3,-9,1⟩,
  ⟨-5,3,3,1⟩,
  ⟨6,0,0,-2⟩,
  ⟨-2,6,0,0⟩,
  ⟨1,3,3,-1⟩,
  ⟨5,-3,3,1⟩,
  ⟨-1,-3,-15,1⟩,
  ⟨0,0,6,2⟩,
  ⟨3,-3,-3,1⟩,
  ⟨0,0,6,-2⟩,
  ⟨5,3,-3,1⟩,
  ⟨-1,3,-3,-1⟩,
  ⟨0,0,-6,2⟩,
  ⟨0,0,-12,0⟩,
  ⟨-3,3,3,-1⟩,
  ⟨-1,-3,-9,-1⟩,
  ⟨3,-3,3,-1⟩,
  ⟨-2,0,0,2⟩,
  ⟨-1,3,3,-3⟩,
  ⟨-3,3,-3,1⟩,
  ⟨3,3,3,1⟩,
  ⟨5,3,3,-1⟩,
  ⟨1,-3,3,-3⟩,
  ⟨1,3,9,1⟩,
  ⟨1,3,3,3⟩]

theorem eapCentroidAux (c : EuclideanSpace ℝ (Fin 2) → Bool) (hc : ¬ eapAP c) (hn : eapEqs c)
    {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : dist p q=1) (hpr : dist p r=1) (hqr : dist q r=1)
    (h0 : c p=true) (h2 : c q=false) (h3 : c r=false) :
    c ((1/3 : ℝ) • (p+q+r)) = false := by
  cases hh : c ((1/3 : ℝ) • (p+q+r))
  · rfl
  · exfalso
    let v := fun i => eapMap p q r (eapQX (eapQset i)) (eapQY (eapQset i))
    have v0 : v 0 = p := by
      change eapMap p q r ((-4 * Real.sqrt 3 + 0 * Real.sqrt 11)/12) ((0 + 0 * Real.sqrt 33)/12) = p
      convert eapMap_p p q r using 2 <;> ring
    have v1 : v 1 = (1/3 : ℝ) • (p+q+r) := by
      change eapMap p q r ((0 * Real.sqrt 3 + 0 * Real.sqrt 11)/12) ((0 + 0 * Real.sqrt 33)/12) = _
      simpa using eapMap_center p q r
    have v2 : v 2 = q := by
      change eapMap p q r ((2 * Real.sqrt 3 + 0 * Real.sqrt 11)/12) ((-6 + 0 * Real.sqrt 33)/12) = q
      convert eapMap_q p q r using 2 <;> ring
    have v3 : v 3 = r := by
      change eapMap p q r ((2 * Real.sqrt 3 + 0 * Real.sqrt 11)/12) ((6 + 0 * Real.sqrt 33)/12) = r
      convert eapMap_r p q r using 2 <;> ring
    have ap (a b d : Fin 56) (hu : eapDistAlg (eapQset a) (eapQset b) 1)
        (hm : eapQMid (eapQset a) (eapQset b) (eapQset d)) :
        ¬ (c (v a) = c (v b) ∧ c (v b) = c (v d)) :=
      eapGeomCertAP hc hpq hpr hqr _ _ _ hu hm
    have eq (a b d : Fin 56) (k : ℕ) (hk : k=1 ∨ k=2)
        (hab : eapDistAlg (eapQset a) (eapQset b) k) (had : eapDistAlg (eapQset a) (eapQset d) k)
        (hbd : eapDistAlg (eapQset b) (eapQset d) k) :
        ¬ (c (v a) = c (v b) ∧ c (v b) = c (v d)) :=
      eapGeomCertEq hn hpq hpr hqr _ _ _ k hk hab had hbd
    apply eapFinCertificate (fun i => c (v i))
    · simpa only [v0] using h0
    · simpa only [v1] using hh
    · simpa only [v2] using h2
    · simpa only [v3] using h3
    · exact eq 0 8 16 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 8 0 32 (by decide) (by decide)
    · exact eq 0 9 48 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 0 16 45 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 0 32 45 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 0 48 50 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 1 4 16 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 1 4 23 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 4 1 24 (by decide) (by decide)
    · exact eq 1 5 17 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 5 1 35 (by decide) (by decide)
    · exact eq 1 5 48 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 6 1 16 (by decide) (by decide)
    · exact eq 1 6 23 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 1 6 24 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 1 7 17 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 1 7 35 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 7 1 48 (by decide) (by decide)
    · exact ap 11 1 17 (by decide) (by decide)
    · exact eq 1 11 35 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 1 11 48 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 1 16 42 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 23 1 42 (by decide) (by decide)
    · exact eq 1 24 42 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 2 13 24 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 2 15 20 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 15 2 39 (by decide) (by decide)
    · exact eq 2 17 20 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 17 2 31 (by decide) (by decide)
    · exact eq 2 17 39 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 2 24 43 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 3 23 38 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 3 23 47 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 3 35 40 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 3 35 51 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 3 38 54 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 47 3 54 (by decide) (by decide)
    · exact eq 4 9 25 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 9 4 53 (by decide) (by decide)
    · exact eq 4 25 40 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 4 29 46 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 4 40 53 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 5 8 14 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 5 14 43 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 5 21 36 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 21 5 37 (by decide) (by decide)
    · exact ap 6 18 33 (by decide) (by decide)
    · exact eq 6 18 39 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 6 18 51 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 39 6 55 (by decide) (by decide)
    · exact eq 6 51 55 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 7 13 18 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 7 13 27 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 13 7 53 (by decide) (by decide)
    · exact ap 7 18 28 (by decide) (by decide)
    · exact eq 7 18 47 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 27 7 47 (by decide) (by decide)
    · exact eq 7 47 53 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 8 10 16 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 8 14 12 (by decide) (by decide)
    · exact ap 8 16 49 (by decide) (by decide)
    · exact eq 8 26 47 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 8 32 49 2 (by decide) (by decide) (by decide) (by decide)
    · exact ap 9 25 19 (by decide) (by decide)
    · exact eq 9 19 53 2 (by decide) (by decide) (by decide) (by decide)
    · exact eq 9 30 48 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 10 20 15 (by decide) (by decide)
    · exact eq 10 15 39 2 (by decide) (by decide) (by decide) (by decide)
    · exact ap 10 16 45 (by decide) (by decide)
    · exact eq 10 17 20 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 10 17 39 (by decide) (by decide)
    · exact eq 11 12 41 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 11 25 26 (by decide) (by decide)
    · exact eq 11 25 38 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 11 25 45 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 34 11 38 (by decide) (by decide)
    · exact eq 11 34 45 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 11 38 55 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 45 11 55 (by decide) (by decide)
    · exact eq 12 14 43 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 12 15 44 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 13 18 36 (by decide) (by decide)
    · exact eq 13 18 41 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 27 13 41 (by decide) (by decide)
    · exact eq 13 36 53 2 (by decide) (by decide) (by decide) (by decide)
    · exact eq 14 18 25 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 14 20 42 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 14 20 46 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 14 42 50 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 46 14 50 (by decide) (by decide)
    · exact ap 15 44 37 (by decide) (by decide)
    · exact eq 16 45 49 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 18 28 36 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 18 28 41 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 18 29 33 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 18 29 39 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 29 18 51 (by decide) (by decide)
    · exact eq 18 33 52 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 18 36 47 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 39 18 52 (by decide) (by decide)
    · exact ap 41 18 47 (by decide) (by decide)
    · exact eq 18 51 52 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 19 25 40 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 19 42 52 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 20 27 42 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 27 20 46 (by decide) (by decide)
    · exact eq 20 33 40 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 20 42 34 (by decide) (by decide)
    · exact eq 21 25 26 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 21 25 38 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 21 25 45 (by decide) (by decide)
    · exact ap 21 38 55 (by decide) (by decide)
    · exact ap 22 24 54 (by decide) (by decide)
    · exact ap 22 44 46 (by decide) (by decide)
    · exact eq 23 30 38 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 30 23 47 (by decide) (by decide)
    · exact eq 24 32 54 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 27 42 50 (by decide) (by decide)
    · exact eq 28 38 43 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 30 38 54 (by decide) (by decide)
    · exact ap 30 48 50 (by decide) (by decide)
    · exact eq 31 50 51 1 (by decide) (by decide) (by decide) (by decide)
    · exact eq 34 42 50 1 (by decide) (by decide) (by decide) (by decide)
    · exact ap 49 35 51 (by decide) (by decide)
    · exact eq 39 52 55 2 (by decide) (by decide) (by decide) (by decide)

theorem eapCentroid (c : EuclideanSpace ℝ (Fin 2) → Bool) (hc : ¬ eapAP c) (hn : eapEqs c)
    {p q r : EuclideanSpace ℝ (Fin 2)} (hpq : dist p q=1) (hpr : dist p r=1) (hqr : dist q r=1)
    (hbc : c q=c r) (ha : c p ≠ c q) :
    c ((1/3 : ℝ) • (p+q+r)) = c q := by
  cases hq : c q
  · have hp : c p = true := by cases e : c p <;> simp_all
    exact eapCentroidAux c hc hn hpq hpr hqr hp hq (hbc.symm.trans hq)
  · let s := fun x => !(c x)
    have hs : ¬ eapAP s := by
      intro hh
      obtain ⟨a,d,h,ha,hb⟩ := hh
      exact hc ⟨a,d,h, by simpa [s] using ha,by simpa [s] using hb⟩
    have hs' : eapEqs s := by
      intro a b d h hh
      exact hn a b d h ⟨by simpa [s] using hh.1,by simpa [s] using hh.2⟩
    have hp : c p = false := by cases e : c p <;> simp_all
    have h := eapCentroidAux s hs hs' hpq hpr hqr
      (by simp [s,hp]) (by simp [s,hq]) (by simp [s,hbc.symm.trans hq])
    simpa [s] using h

theorem eapGadgetBase (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≤ b+c) (hbc : b ≤ c+a) (hca : c ≤ a+b) :
    ∃ u w : ℂ, ‖u‖ = a ∧ ‖w-u‖ = b ∧ ‖w‖ = c := by
  let x := (a^2 + c^2 - b^2) / (2*a)
  have hp : 0 < 2*a := by linarith
  have hx : x * (2*a) = a^2 + c^2 - b^2 := div_mul_cancel₀ _ hp.ne'
  have hl : -c ≤ x := by
    apply (le_div_iff₀ hp).mpr
    nlinarith [mul_nonneg (show 0 ≤ c+a-b by linarith) (show 0 ≤ c+a+b by linarith)]
  have hr : x ≤ c := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg (show 0 ≤ b-a+c by linarith) (show 0 ≤ b+a-c by linarith)]
  have hz : 0 ≤ c^2 - x^2 := by
    nlinarith [mul_nonneg (show 0 ≤ c-x by linarith) (show 0 ≤ c+x by linarith)]
  let y := Real.sqrt (c^2 - x^2)
  have hy : y^2 = c^2 - x^2 := Real.sq_sqrt hz
  refine ⟨⟨a,0⟩, ⟨x,y⟩, ?_, ?_, ?_⟩
  · rw [Complex.norm_eq_sqrt_sq_add_sq]
    change Real.sqrt (a^2 + 0^2) = a
    rw [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq ha.le]
  · rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.sub_re, Complex.sub_im]
    change Real.sqrt ((x-a)^2 + (y-0)^2) = b
    rw [show (x-a)^2 + (y-0)^2 = b^2 by linarith, Real.sqrt_sq hb.le]
  · rw [Complex.norm_eq_sqrt_sq_add_sq]
    change Real.sqrt (x^2 + y^2) = c
    rw [show x^2 + y^2 = c^2 by linarith, Real.sqrt_sq hc.le]

theorem eapGadget (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≤ b+c) (hbc : b ≤ c+a) (hca : c ≤ a+b) :
    ∃ A B C D E F G H : ℂ,
      dist A B = a ∧ dist A H = a ∧ dist B H = a ∧ dist D E = a ∧
      dist D F = a ∧ dist E F = a ∧ dist B C = b ∧ dist B D = b ∧
      dist C D = b ∧ dist F G = b ∧ dist F H = b ∧ dist G H = b ∧
      dist A D = c ∧ dist A G = c ∧ dist D G = c ∧ dist C E = c ∧
      dist C H = c ∧ dist E H = c := by
  obtain ⟨u,w,hu,hw,hw'⟩ := eapGadgetBase a b c ha hb hc hab hbc hca
  obtain ⟨v,t,hv,ht,ht'⟩ := eapGadgetBase 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z := t / v
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  have hz : ‖z‖ = 1 := by rw [show z = t / v from rfl, Complex.norm_div, hv, ht', div_one]
  have hz' : ‖1-z‖ = 1 := by
    have hh : 1-z = (v-t)/v := by rw [sub_div, div_self hv0]
    rw [hh, Complex.norm_div, norm_sub_rev, ht, hv, div_one]
  have huw : ‖u-w‖ = b := by rw [norm_sub_rev,hw]
  refine ⟨z*u,u,w,z*u+(1-z)*w,(1-z)*w,(1-z)*(w-u),z*(u-w),0, ?_⟩
  simp only [dist_eq_norm, sub_zero,
    show z*u-u = -((1-z)*u) by ring,
    show z*u+(1-z)*w-(1-z)*w = z*u by ring,
    show z*u+(1-z)*w-(1-z)*(w-u) = u by ring,
    show (1-z)*w-(1-z)*(w-u) = (1-z)*u by ring,
    show u-(z*u+(1-z)*w) = (1-z)*(u-w) by ring,
    show w-(z*u+(1-z)*w) = z*(w-u) by ring,
    show (1-z)*(w-u)-z*(u-w) = w-u by ring,
    show z*u-(z*u+(1-z)*w) = -((1-z)*w) by ring,
    show z*u-z*(u-w) = z*w by ring,
    show z*u+(1-z)*w-z*(u-w) = w by ring,
    show w-(1-z)*w = z*w by ring,
    norm_neg, Complex.norm_mul, hz, hz', hu, hw, hw', huw, one_mul, and_self]

def claim_1 : Prop := ∀ c : EuclideanSpace ℝ (Fin 2) → Bool, eapAP c

theorem eapCountEmbedding {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n),
      ∀ p q, dist (f p) (f q) = a * dist p q := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hm
  subst n
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin (m+2)) := fun p =>
    WithLp.toLp 2 (Fin.cons (p 0) (Fin.cons (p 1) (fun _ : Fin m => (0 : ℝ))))
  refine ⟨fun p => a • g p, ?_⟩
  intro p q
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos ha]
  congr 1
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_two]
  simp [g]

noncomputable def eapCountStripe (p : EuclideanSpace ℝ (Fin 1)) : Bool :=
  decide (⌊p 0⌋ % 2 = 0)

theorem eapCountStripe_ne {p q : EuclideanSpace ℝ (Fin 1)} (h : dist p q = 1) :
    eapCountStripe p ≠ eapCountStripe q := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs,
    abs_of_nonneg dist_nonneg, Real.dist_eq, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at h
  have he : ⌊p 0⌋ = ⌊q 0⌋ + 1 ∨ ⌊q 0⌋ = ⌊p 0⌋ + 1 := by
    rcases h with h | h
    · left
      rw [show p 0 = q 0 + 1 by linarith, Int.floor_add_one]
    · right
      rw [show q 0 = p 0 + 1 by linarith, Int.floor_add_one]
  simp only [eapCountStripe, ne_eq, decide_eq_decide]
  omega

theorem eapCountRigid {n : ℕ} (x y z p q r : EuclideanSpace ℝ (Fin n))
    (h1 : dist x y = dist p q) (h2 : dist y z = dist q r) (h3 : dist x z = dist p r) :
    ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      (∀ a b, dist (f a) (f b) = dist a b) ∧ f x = p ∧ f y = q ∧ f z = r := by
  let L := (Submodule.span ℝ ({(y-x) - (q-p)} : Set (EuclideanSpace ℝ (Fin n)))).orthogonal.reflection
  have hy : L (y-x) = q-p := by
    apply Submodule.reflection_sub
    simpa only [← dist_eq_norm_sub, dist_comm y x, dist_comm q p] using h1
  let w := L (z-x)
  have hw : ‖w‖ = ‖r-p‖ := by
    rw [show w = L (z-x) from rfl, L.norm_map, ← dist_eq_norm_sub, ← dist_eq_norm_sub,
      dist_comm z x, dist_comm r p, h3]
  let M := (Submodule.span ℝ ({w - (r-p)} : Set (EuclideanSpace ℝ (Fin n)))).orthogonal.reflection
  have hz : M w = r-p := Submodule.reflection_sub hw
  have hm : M (q-p) = q-p := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right]
    have hu : ‖(q-p) - w‖ = ‖(q-p) - (r-p)‖ := by
      calc
        _ = ‖L (y-x) - L (z-x)‖ := by rw [hy]
        _ = ‖y-z‖ := by rw [← map_sub, L.norm_map, sub_sub_sub_cancel_right]
        _ = _ := by rw [sub_sub_sub_cancel_right, ← dist_eq_norm_sub, ← dist_eq_norm_sub, h2]
    have hh := congrArg (fun t : ℝ => t^2) hu
    rw [norm_sub_sq_real (q-p) w, norm_sub_sq_real (q-p) (r-p), hw] at hh
    linarith
  refine ⟨fun t => M (L (t-x)) + p, ?_, ?_, ?_, ?_⟩
  · intro a b
    rw [dist_add_right, M.dist_map, L.dist_map, dist_sub_right]
  · simp
  · change M (L (y-x)) + p = q
    rw [hy, hm, sub_add_cancel]
  · change M w + p = r
    rw [hz, sub_add_cancel]

theorem eapCountMid {n : ℕ} {p q r : EuclideanSpace ℝ (Fin n)}
    (hpq : dist p q = 1) (hqr : dist q r = 1) (hpr : dist p r = 2) :
    p + (q-p) + (q-p) = r := by
  have h := parallelogram_law_with_norm ℝ (q-p) (q-r)
  rw [sub_sub_sub_cancel_left, ← dist_eq_norm_sub, ← dist_eq_norm_sub (q) (p),
      ← dist_eq_norm_sub (q) (r), dist_comm r p, dist_comm q p, hpq, hqr, hpr] at h
  have hz : ‖(q-p)+(q-r)‖ = 0 := by nlinarith
  rw [norm_eq_zero] at hz
  apply sub_eq_zero.mp
  rw [← hz]
  abel
def eapCountTriangle {n : ℕ} (C : EuclideanSpace ℝ (Fin n) → Bool) (a b c : ℝ) : Prop :=
  ∃ p q r, dist p q = a ∧ dist q r = b ∧ dist p r = c ∧ C p = C q ∧ C q = C r

def claim_4 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (C : EuclideanSpace ℝ (Fin n) → Bool) (a b c : ℝ),
  0 < a → 0 < b → 0 < c → a ≤ b+c → b ≤ c+a → c ≤ a+b →
  (eapCountTriangle C a b c ↔
    eapCountTriangle C a a a ∨ eapCountTriangle C b b b ∨ eapCountTriangle C c c c)

theorem eapNoEquilateral (he : claim_4) {c : EuclideanSpace ℝ (Fin 2) → Bool}
    (hc : ¬ eapAP c) : ∀ p q r,
    (dist p q = 1 ∧ dist p r = 1 ∧ dist q r = 1 ∨ dist p q = 2 ∧ dist p r = 2 ∧ dist q r = 2) →
      ¬ (c p = c q ∧ c q = c r) := by
  intro p q r h hh
  have htri : eapCountTriangle c 1 1 2 := by
    apply (he 2 le_rfl c 1 1 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).mpr
    rcases h with h | h
    · exact .inl ⟨p,q,r,h.1,h.2.2,h.2.1,hh⟩
    · exact .inr (.inr ⟨p,q,r,h.1,h.2.2,h.2.1,hh⟩)
  obtain ⟨x,y,z,hxy,hyz,hxz,hc₁,hc₂⟩ := htri
  apply hc
  refine ⟨x,y-x,?_,?_,?_⟩
  · rw [← dist_eq_norm_sub, dist_comm, hxy]
  · rwa [add_sub_cancel]
  · rw [eapCountMid hxy hyz hxz, add_sub_cancel]
    exact hc₂

def claim_5 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (C : EuclideanSpace ℝ (Fin n) → Bool) (a x : ℝ),
  0 < a → 1 ≤ x → x ≤ 3 → eapCountTriangle C a (2*a) (x*a)

theorem eapCountScaled {n : ℕ} (ha : claim_1) (hn : 2 ≤ n)
    (C : EuclideanSpace ℝ (Fin n) → Bool) (a : ℝ) (hap : 0 < a) :
    eapCountTriangle C a a (2*a) := by
  obtain ⟨f,hf⟩ := eapCountEmbedding hn a hap
  obtain ⟨p,d,hd,h₁,h₂⟩ := ha (fun t => C (f t))
  have hu (t : EuclideanSpace ℝ (Fin 2)) : dist t (t + d) = 1 := by
    rw [dist_comm, dist_eq_norm_sub, add_sub_cancel_left, hd]
  refine ⟨f p,f (p+d),f (p+d+d),?_,?_,?_,h₁,h₂⟩
  · rw [hf, hu, mul_one]
  · rw [hf, hu, mul_one]
  · rw [hf, dist_comm, dist_eq_norm_sub, add_assoc, add_sub_cancel_left, ← two_smul ℝ,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hd]
    ring

theorem eapCount13 (ha : claim_1) (hb : claim_4) : claim_5 := by
  intro n hn C a x ha' hxmin hxmax
  have ht := eapCountScaled ha hn C a ha'
  have he := (hb n hn C a a (2*a) ha' ha' (by linarith) (by linarith)
    (by linarith) (by linarith)).mp ht
  apply (hb n hn C a (2*a) (x*a) ha' (by linarith) (by nlinarith) (by nlinarith)
    (by nlinarith) (by nlinarith)).mpr
  rcases he with he | he | he
  · exact .inl he
  · exact .inl he
  · exact .inr (.inl he)

def eapCountChoice {n : ℕ} (C : EuclideanSpace ℝ (Fin n) → Bool) : Prop :=
  (∃ p d, ‖d‖ = 1 ∧ C p = true ∧ C (p+d) = true ∧ C (p+d+d) = true) ∨
  (∀ a b, a ≠ b → ∃ t, C (t+a) = false ∧ C (t+b) = false)

def claim_6 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ C : EuclideanSpace ℝ (Fin n) → Bool, eapCountChoice C

theorem refute_claim_6 : ¬ claim_6 := by
  intro hall
  rcases hall 1 le_rfl eapCountStripe with ⟨p,d,hd,h₁,h₂,_⟩ | h
  · have ht : dist p (p+d) = 1 := by
      rw [dist_comm, dist_eq_norm_sub, add_sub_cancel_left, hd]
    exact eapCountStripe_ne ht (h₁.trans h₂.symm)
  · let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    have hu : dist (0 : EuclideanSpace ℝ (Fin 1)) u = 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
      simp [u]
    obtain ⟨t,h₁,h₂⟩ := h 0 u (by intro he; rw [he, dist_self] at hu; norm_num at hu)
    exact eapCountStripe_ne (show dist (t+0) (t+u) = 1 by rw [dist_add_left, hu]) (h₁.trans h₂.symm)

def claim_7 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ C : EuclideanSpace ℝ (Fin n) → Bool, eapCountChoice C

theorem eapCount14 (ha : claim_1) : claim_7 := by
  intro n hn C
  by_cases h : ∀ a b, a ≠ b → ∃ t, C (t+a) = false ∧ C (t+b) = false
  · exact .inr h
  left
  push Not at h
  obtain ⟨a,b,_,h⟩ := h
  obtain ⟨p,q,r,hpq,hqr,hpr,h₁,h₂⟩ := eapCountScaled ha hn (fun t => C (t+a)) 1 (by norm_num)
  rw [mul_one] at hpr
  have ht : ∃ s, C (p+s) = true ∧ C (q+s) = true ∧ C (r+s) = true := by
    by_cases hp : C (p+a) = true
    · exact ⟨a,hp,h₁.symm.trans hp,h₂.symm.trans (h₁.symm.trans hp)⟩
    · have hp' : C (p+a) = false := Bool.eq_false_iff.mpr hp
      refine ⟨b,?_,?_,?_⟩
      · exact Bool.eq_true_of_not_eq_false (h p hp')
      · exact Bool.eq_true_of_not_eq_false (h q (h₁.symm.trans hp'))
      · exact Bool.eq_true_of_not_eq_false (h r (h₂.symm.trans (h₁.symm.trans hp')))
  obtain ⟨s,hs₁,hs₂,hs₃⟩ := ht
  refine ⟨p+s,q-p,?_,hs₁,?_,?_⟩
  · rw [← dist_eq_norm_sub, dist_comm, hpq]
  · rwa [show p+s+(q-p) = q+s by abel]
  · rw [show p+s+(q-p)+(q-p) = p+(q-p)+(q-p)+s by abel, eapCountMid hpq hqr hpr]
    exact hs₃

theorem eapCountTransfer {n : ℕ} (hn : 2 ≤ n)
    {C : EuclideanSpace ℝ (Fin n) → Bool} {a b c : ℝ} (ht : eapCountTriangle C a b c)
    {x y z : ℂ} (hxy : dist x y = a) (hyz : dist y z = b) (hxz : dist x z = c) :
    ∃ f : ℂ → EuclideanSpace ℝ (Fin n),
      (∀ u v, dist (f u) (f v) = dist u v) ∧ C (f x) = C (f y) ∧ C (f y) = C (f z) := by
  obtain ⟨g,hg⟩ := eapCountEmbedding hn 1 (by norm_num)
  let t := fun z : ℂ => g (Complex.orthonormalBasisOneI.repr z)
  have h (u v : ℂ) : dist (t u) (t v) = dist u v := by
    unfold t
    rw [hg, one_mul, Complex.orthonormalBasisOneI.repr.dist_map]
  obtain ⟨p,q,r,h₁,h₂,h₃,k₁,k₂⟩ := ht
  obtain ⟨L,hL,hx,hy,hz⟩ := eapCountRigid (t x) (t y) (t z) p q r
    (by rw [h,hxy,h₁]) (by rw [h,hyz,h₂]) (by rw [h,hxz,h₃])
  refine ⟨fun u => L (t u), fun u v => (hL _ _).trans (h _ _), ?_⟩
  simpa only [hx, hy, hz] using And.intro k₁ k₂

theorem eapCountColors :
    ∀ A B C D E F G H : Bool,
      ((A=B ∧ B=H) ∨ (D=E ∧ E=F) ∨ (B=C ∧ C=D) ∨ (F=G ∧ G=H) ∨
      (A=D ∧ D=G) ∨ (C=E ∧ E=H)) ↔
      ((H=B ∧ B=C) ∨ (A=H ∧ H=G) ∨ (D=F ∧ F=G) ∨ (E=F ∧ F=H) ∨
      (A=B ∧ B=D) ∨ (E=D ∧ D=C)) := by
  intro A B C D E F G H
  cases A <;> cases B <;> cases C <;> cases D <;> cases E <;> cases F <;>
    cases G <;> cases H <;> decide

theorem eapCountRealize {n : ℕ} {col : EuclideanSpace ℝ (Fin n) → Bool} {a b c : ℝ}
    {f : ℂ → EuclideanSpace ℝ (Fin n)} (hf : ∀ u v, dist (f u) (f v) = dist u v)
    {x y z : ℂ} (hxy : dist x y = a) (hyz : dist y z = b) (hxz : dist x z = c)
    (h : col (f x) = col (f y) ∧ col (f y) = col (f z)) : eapCountTriangle col a b c :=
  ⟨f x, f y, f z, (hf _ _).trans hxy, (hf _ _).trans hyz, (hf _ _).trans hxz, h⟩

theorem prove_claim_4 : claim_4 := by
  intro n hn col a b c ha hb hc hab hbc hca
  obtain ⟨A,B,C,D,E,F,G,H,hAB,hAH,hBH,hDE,hDF,hEF,hBC,hBD,hCD,hFG,hFH,hGH,
    hAD,hAG,hDG,hCE,hCH,hEH⟩ := eapGadget a b c ha hb hc hab hbc hca
  have hHB := (dist_comm H B).trans hBH
  have hHC := (dist_comm H C).trans hCH
  have hHG := (dist_comm H G).trans hGH
  have hED := (dist_comm E D).trans hDE
  have hDC := (dist_comm D C).trans hCD
  have hEC := (dist_comm E C).trans hCE
  constructor
  · intro ht
    obtain ⟨f,hf,h⟩ := eapCountTransfer hn ht hHB hBC hHC
    have hc' := (eapCountColors (col (f A)) (col (f B)) (col (f C)) (col (f D))
      (col (f E)) (col (f F)) (col (f G)) (col (f H))).mpr (.inl h)
    rcases hc' with h | h | h | h | h | h
    · exact .inl (eapCountRealize hf hAB hBH hAH h)
    · exact .inl (eapCountRealize hf hDE hEF hDF h)
    · exact .inr (.inl (eapCountRealize hf hBC hCD hBD h))
    · exact .inr (.inl (eapCountRealize hf hFG hGH hFH h))
    · exact .inr (.inr (eapCountRealize hf hAD hDG hAG h))
    · exact .inr (.inr (eapCountRealize hf hCE hEH hCH h))
  · have hs (f : ℂ → EuclideanSpace ℝ (Fin n)) (hf : ∀ u v, dist (f u) (f v) = dist u v)
        (hm : (col (f A) = col (f B) ∧ col (f B) = col (f H)) ∨
          (col (f B) = col (f C) ∧ col (f C) = col (f D)) ∨
          (col (f A) = col (f D) ∧ col (f D) = col (f G))) :
        eapCountTriangle col a b c := by
      have hc' := (eapCountColors (col (f A)) (col (f B)) (col (f C)) (col (f D))
        (col (f E)) (col (f F)) (col (f G)) (col (f H))).mp
          (hm.elim Or.inl (fun H' => H'.elim (fun k => .inr (.inr (.inl k)))
            (fun k => .inr (.inr (.inr (.inr (.inl k)))))))
      rcases hc' with h | h | h | h | h | h
      · exact eapCountRealize hf hHB hBC hHC h
      · exact eapCountRealize hf hAH hHG hAG h
      · exact eapCountRealize hf hDF hFG hDG h
      · exact eapCountRealize hf hEF hFH hEH h
      · exact eapCountRealize hf hAB hBD hAD h
      · exact eapCountRealize hf hED hDC hEC h
    rintro (ht | ht | ht)
    · obtain ⟨f,hf,h⟩ := eapCountTransfer hn ht hAB hBH hAH
      exact hs f hf (.inl h)
    · obtain ⟨f,hf,h⟩ := eapCountTransfer hn ht hBC hCD hBD
      exact hs f hf (.inr (.inl h))
    · obtain ⟨f,hf,h⟩ := eapCountTransfer hn ht hAD hDG hAG
      exact hs f hf (.inr (.inr h))

abbrev EapPlane := EuclideanSpace ℝ (Fin 2)

/-- The two equal steps at 60 degrees in the triangular lattice of mesh 1/√3. -/
def eapFrame (u v : EapPlane) : Prop :=
  ‖u‖ ^ 2 = 1/3 ∧ ‖v‖ ^ 2 = 1/3 ∧ ‖u-v‖ ^ 2 = 1/3

theorem eapSwap {u v : EapPlane} (hf : eapFrame u v) : eapFrame v u :=
  ⟨hf.2.1, hf.1, by rw [norm_sub_rev]; exact hf.2.2⟩

theorem eapMinus {u v : EapPlane} (hf : eapFrame u v) : eapFrame (-u) (-v) :=
  ⟨by rw [norm_neg]; exact hf.1, by rw [norm_neg]; exact hf.2.1,
   by rw [show -u - -v = -(u-v) by abel, norm_neg]; exact hf.2.2⟩

theorem eapTurn {u v : EapPlane} (hf : eapFrame u v) : eapFrame (u-v) u :=
  ⟨hf.2.2, hf.1, by rw [show u-v-u = -v by abel, norm_neg]; exact hf.2.1⟩

theorem eapUnit {u v : EapPlane} (hf : eapFrame u v) : ‖u+v‖ = 1 := by
  obtain ⟨hu,hv,hw⟩ := hf
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [norm_add_sq_real]
  rw [norm_sub_sq_real] at hw
  linarith

/-- Lemma 2.1 together with the absence of a monochromatic unit triangle. -/
def eapGridHyp (c : EapPlane → Bool) : Prop :=
  ∀ a b d : EapPlane, dist a b = 1 → dist a d = 1 → dist b d = 1 →
    c b = c d → c ((1/3 : ℝ) • (a+b+d)) = c b ∧ c a ≠ c b

def eapTriple (w a b d : Bool) : Prop :=
  (b = d → w = b ∧ a ≠ b) ∧ (a = d → w = a ∧ b ≠ a) ∧ (a = b → w = a ∧ d ≠ a)

instance eapTripleDec (w a b d : Bool) : Decidable (eapTriple w a b d) := by
  unfold eapTriple
  infer_instance

theorem eapLocal {c : EapPlane → Bool} (h : eapGridHyp c)
    {u v : EapPlane} (hf : eapFrame u v) (p : EapPlane) :
    eapTriple (c p) (c (p+u)) (c (p-v)) (c (p-(u-v))) := by
  let a := p+u
  let b := p-v
  let d := p-(u-v)
  have hab : dist a b = 1 := by
    rw [dist_eq_norm, show a-b = u+v by dsimp [a,b]; abel]
    exact eapUnit hf
  have had : dist a d = 1 := by
    rw [dist_eq_norm, show a-d = (u-v)+u by dsimp [a,d]; abel]
    exact eapUnit (eapTurn hf)
  have hbd : dist b d = 1 := by
    rw [dist_comm, dist_eq_norm, show d-b = (v-u)+v by dsimp [d,b]; abel]
    exact eapUnit (eapTurn (eapSwap hf))
  have h0 : (1/3 : ℝ) • (a+b+d) = p := by dsimp [a,b,d]; module
  have h1 := h a b d hab had hbd
  have h2 := h b a d (by rwa [dist_comm]) hbd had
  have h3 := h d a b (by rwa [dist_comm]) (by rwa [dist_comm]) hab
  rw [h0] at h1
  rw [show b+a+d = a+b+d by abel, h0] at h2
  rw [show d+a+b = a+b+d by abel, h0] at h3
  exact ⟨h1,h2,h3⟩

theorem eapMirror {c : EapPlane → Bool} (h : eapGridHyp c)
    {u v : EapPlane} (hf : eapFrame u v) (p : EapPlane) :
    eapTriple (c p) (c (p-u)) (c (p+v)) (c (p+(u-v))) := by
  have h0 := eapLocal h (eapMinus hf) p
  rw [← sub_eq_add_neg, sub_neg_eq_add, show -u - -v = -(u-v) by abel,
    sub_neg_eq_add] at h0
  exact h0

theorem eapTripleDiff : ∀ w a b d : Bool, eapTriple w a b d → w ≠ a → b = w ∧ d = w := by
  decide

/-- Propagate a change of color backwards along a grid line using the two
    unit triangles with the same edge and adjacent centroids. -/
theorem eapPropagate {c : EapPlane → Bool} (h : eapGridHyp c)
    {u v : EapPlane} (hf : eapFrame u v) (p : EapPlane) (hne : c p ≠ c (p+u)) :
    c (p-u) = c p ∧ c (p-u-u) ≠ c p := by
  have ⟨hb, hd⟩ := eapTripleDiff _ _ _ _ (eapLocal h hf p) hne
  have h1 := eapMirror h hf (p-u)
  rw [show p-u+v = p-(u-v) by abel, show p-u+(u-v) = p-v by abel] at h1
  have h2 := h1.1 (hd.trans hb.symm)
  rwa [hd] at h2

theorem eapPropagateRev {c : EapPlane → Bool} (h : eapGridHyp c)
    {u v : EapPlane} (hf : eapFrame u v) (p : EapPlane) (hne : c p ≠ c (p-u)) :
    c (p+u) = c p ∧ c (p+u+u) ≠ c p := by
  simpa only [sub_neg_eq_add] using eapPropagate h (eapMinus hf) p
    (by rwa [← sub_eq_add_neg])

def eapAxis (c : EapPlane → Bool) (p u : EapPlane) : Prop :=
  c (p+u) = c p ∧ c (p-u) = c p

theorem eapAxisStep {c : EapPlane → Bool} (h : eapGridHyp c)
    {u v : EapPlane} (hf : eapFrame u v) {p : EapPlane} (ha : eapAxis c p u) :
    eapAxis c (p+u) u ∧ eapAxis c (p-u) u := by
  have h1 := eapPropagate h hf (p+u)
  have h2 := eapPropagateRev h hf (p-u)
  rw [add_sub_cancel_right] at h1
  rw [sub_add_cancel] at h2
  unfold eapAxis at *
  rw [add_sub_cancel_right, sub_add_cancel]
  exact ⟨⟨(not_ne_iff.mp fun hn => (h1 hn).2 (ha.2.trans ha.1.symm)).symm, ha.1.symm⟩,
    ⟨ha.2.symm, (not_ne_iff.mp fun hn => (h2 hn).2 (ha.1.trans ha.2.symm)).symm⟩⟩

theorem eapAxisExists {c : EapPlane → Bool} (h : eapGridHyp c)
    {u v : EapPlane} (hf : eapFrame u v) (p : EapPlane) :
    eapAxis c p u ∨ eapAxis c p v ∨ eapAxis c p (u-v) := by
  have h0 : ∀ w a b d x y z : Bool, eapTriple w a b d → eapTriple w x y z →
      (a = w ∧ x = w) ∨ (y = w ∧ b = w) ∨ (z = w ∧ d = w) := by
    intro w a b d; cases w <;> cases a <;> cases b <;> cases d <;> decide
  exact h0 _ _ _ _ _ _ _ (eapLocal h hf p) (eapMirror h hf p)

theorem eapAcross {c : EapPlane → Bool} (h : eapGridHyp c)
    {u v : EapPlane} (hf : eapFrame u v) {p : EapPlane} (ha : eapAxis c p u) :
    c (p+v) ≠ c (p-v) ∧ c (p+v-u) = c (p+v) ∧ c (p-v+u) = c (p-v) := by
  have h0 : ∀ w b d y z : Bool, eapTriple w w b d → eapTriple w w y z →
      (w ≠ y → b = w) → (w ≠ z → d = w) → y ≠ b ∧ d = y ∧ z = b := by
    intro w b; cases w <;> cases b <;> decide
  have h1 := eapLocal h hf p
  have h2 := eapMirror h hf p
  rw [ha.1] at h1
  rw [ha.2] at h2
  rw [show p+v-u = p-(u-v) by abel, show p-v+u = p+(u-v) by abel]
  exact h0 _ _ _ _ _ h1 h2 (fun hn => (eapPropagate h (eapSwap hf) p hn).1)
    (fun hn => (eapPropagate h (eapTurn hf) p hn).1)

theorem eapAxisCross {c : EapPlane → Bool} (h : eapGridHyp c)
    {u v : EapPlane} (hf : eapFrame u v) {p : EapPlane} (ha : eapAxis c p u) :
    eapAxis c (p+v) u ∧ eapAxis c (p-v) u := by
  obtain ⟨hap,ham⟩ := eapAxisStep h hf ha
  have h1 := (eapAcross h hf hap).2.1
  have h2 := (eapAcross h hf ham).2.2
  rw [show p+u+v-u = p+v by abel, show p+u+v = p+v+u by abel] at h1
  rw [show p-u-v+u = p-v by abel, show p-u-v = p-v-u by abel] at h2
  exact ⟨⟨h1.symm,(eapAcross h hf ha).2.1⟩,⟨(eapAcross h hf ha).2.2,h2.symm⟩⟩

/-- Parallel rows are constant; rows two steps apart have opposite colors.
    These relations fix the pattern up to a translation: the two initial
    row colors determine one of RRBB, RBBR, BBRR, BRRB. -/
def eapBands (c : EapPlane → Bool) (p u v : EapPlane) : Prop :=
  (∀ i j : ℤ, c (p + j • v + i • u) = c (p + j • v)) ∧
  (∀ j : ℤ, c (p + (j+2) • v) ≠ c (p + j • v))

theorem eapBandsFromAxis {c : EapPlane → Bool} (h : eapGridHyp c)
    {u v : EapPlane} (hf : eapFrame u v) {p : EapPlane} (ha : eapAxis c p u) :
    eapBands c p u v := by
  have hrow (j : ℤ) : eapAxis c (p + j • v) u := by
    induction j using Int.inductionOn' (b := 0) with
    | zero => simpa using ha
    | succ i _ ih =>
      rw [add_zsmul, one_zsmul, ← add_assoc]
      exact (eapAxisCross h hf ih).1
    | pred i _ ih =>
      rw [sub_zsmul, one_zsmul, ← add_assoc, ← sub_eq_add_neg]
      exact (eapAxisCross h hf ih).2
  constructor
  · intro i j
    let q := p + j • v
    have hline (k : ℤ) : eapAxis c (q + k • u) u ∧ c (q + k • u) = c q := by
      induction k using Int.inductionOn' (b := 0) with
      | zero => simpa [q] using hrow j
      | succ i _ ih =>
        rw [add_zsmul, one_zsmul, ← add_assoc]
        exact ⟨(eapAxisStep h hf ih.1).1, ih.1.1.trans ih.2⟩
      | pred i _ ih =>
        rw [sub_zsmul, one_zsmul, ← add_assoc, ← sub_eq_add_neg]
        exact ⟨(eapAxisStep h hf ih.1).2, ih.1.2.trans ih.2⟩
    exact (hline i).2
  · intro j
    have hn := (eapAcross h hf (hrow (j+1))).1
    rw [add_zsmul, one_zsmul, ← add_assoc, add_sub_cancel_right] at hn
    rw [show j+2 = j+1+1 by omega, add_zsmul, add_zsmul, one_zsmul,
      ← add_assoc, ← add_assoc]
    exact hn

def eapGridPattern (c : EapPlane → Bool) (p u v : EapPlane) : Prop :=
  eapBands c p u v ∨ eapBands c p v u ∨ eapBands c p (u-v) u

theorem eapGridClassify {c : EapPlane → Bool} (h : eapGridHyp c)
    (p u v : EapPlane) (hf : eapFrame u v) : eapGridPattern c p u v := by
  rcases eapAxisExists h hf p with ha | ha | ha
  · exact Or.inl (eapBandsFromAxis h hf ha)
  · exact Or.inr (Or.inl (eapBandsFromAxis h (eapSwap hf) ha))
  · exact Or.inr (Or.inr (eapBandsFromAxis h (eapTurn hf) ha))

/-- The radius-four grid circle consists of points of the center color (Fig. 7). -/
theorem eapGridFour {c : EapPlane → Bool} {p u v : EapPlane} (hg : eapGridPattern c p u v) :
    c (p + (4:ℤ) • u) = c p := by
  have hh (t : EapPlane) (ht : eapBands c p t u) : c (p + (4:ℤ) • u) = c p := by
    have h0 := ht.2 0
    have h2 := ht.2 2
    norm_num at h0 h2
    have hbool : ∀ a b d : Bool, a ≠ b → d ≠ a → d = b := by decide
    exact hbool _ _ _ h0 h2
  rcases hg with h | h | h
  · simpa using h.1 4 0
  · exact hh _ h
  · exact hh _ h

theorem eapNorm2 (x : EapPlane) : ‖x‖ ^ 2 = (x 0)^2 + (x 1)^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

theorem eapCompleteFrame (u : EapPlane) (hu : ‖u‖ ^ 2 = 1/3) :
    ∃ v : EapPlane, eapFrame u v := by
  let s := Real.sqrt 3
  have hs : s^2 = 3 := Real.sq_sqrt (by norm_num)
  let v : EapPlane := !₂[(u 0 - s*u 1)/2, (u 1 + s*u 0)/2]
  refine ⟨v, hu, ?_, ?_⟩
  · rw [eapNorm2] at hu ⊢
    change ((u 0 - s*u 1)/2)^2 + ((u 1 + s*u 0)/2)^2 = 1/3
    linear_combination hu + ((u 0)^2 + (u 1)^2)/4 * hs
  · rw [eapNorm2] at hu ⊢
    change (u 0 - (u 0 - s*u 1)/2)^2 + (u 1 - (u 1 + s*u 0)/2)^2 = 1/3
    linear_combination hu + ((u 0)^2 + (u 1)^2)/4 * hs

theorem eapCircle {c : EapPlane → Bool}
    (hg : ∀ p u v : EapPlane, eapFrame u v → eapGridPattern c p u v)
    (p : EapPlane) (u : EapPlane) (hu : ‖u‖ ^ 2 = 1/3) : c (p + (4:ℝ) • u) = c p := by
  obtain ⟨v,hf⟩ := eapCompleteFrame u hu
  simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_ofNat] using eapGridFour (hg p u v hf)

/-- Two circles of radius 4/√3 with centers a unit apart meet.  Use the
    same pair of relative vectors again one step farther along the x-axis. -/
theorem eapCirclesMeet : ∃ u v : EapPlane, ‖u‖ ^ 2 = 1/3 ∧ ‖v‖ ^ 2 = 1/3 ∧
    ‖(4:ℝ) • u - (4:ℝ) • v‖ = 1 := by
  let s := Real.sqrt (61/192)
  have hs : s^2 = 61/192 := Real.sq_sqrt (by norm_num)
  let u : EapPlane := !₂[(1:ℝ)/8,s]
  let v : EapPlane := !₂[-(1:ℝ)/8,s]
  refine ⟨u,v,?_,?_,?_⟩
  · rw [eapNorm2]
    change ((1:ℝ)/8)^2 + s^2 = 1/3
    linarith
  · rw [eapNorm2]
    change (-(1:ℝ)/8)^2 + s^2 = 1/3
    linarith
  · apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [eapNorm2]
    change (4 * ((1:ℝ)/8) - 4 * (-1/8))^2 + (4*s - 4*s)^2 = 1^2
    ring

theorem eapGridAP {c : EapPlane → Bool}
    (hg : ∀ p u v : EapPlane, eapFrame u v → eapGridPattern c p u v) :
    ∃ p d, ‖d‖ = 1 ∧ c p = c (p+d) ∧ c (p+d) = c (p+d+d) := by
  obtain ⟨u,v,hu,hv,hd⟩ := eapCirclesMeet
  let d := (4:ℝ) • u - (4:ℝ) • v
  have he (p : EapPlane) : c p = c (p+d) := by
    have h0 := eapCircle hg (p+d) v hv
    rw [show p+d+(4:ℝ) • v = p+(4:ℝ) • u by dsimp [d]; abel] at h0
    exact (eapCircle hg p u hu).symm.trans h0
  exact ⟨0,d,hd,he 0,he (0+d)⟩



def claim_3 : Prop :=
  ∀ c : EapPlane → Bool, ¬ eapAP c →
    ∀ p u v : EapPlane, eapFrame u v → eapGridPattern c p u v

theorem prove_claim_3 : claim_3 := by
  intro c hc
  have hn : eapEqs c := eapNoEquilateral prove_claim_4 hc
  apply eapGridClassify
  intro a b d hab had hbd hbdc
  have hne : c a ≠ c b := fun he => hn a b d (Or.inl ⟨hab,had,hbd⟩) ⟨he,hbdc⟩
  exact ⟨eapCentroid c hc hn hab had hbd hbdc hne,hne⟩

theorem prove_claim_1 : claim_1 := by
  intro c
  by_contra hc
  exact hc (eapGridAP (prove_claim_3 c hc))

def claim_2 : Prop :=
  ∀ (c : EapPlane → Bool) (a : ℝ), 0 < a →
    ∃ p d, ‖d‖ = a ∧ c p = c (p+d) ∧ c (p+d) = c (p+d+d)

theorem prove_claim_2 : claim_2 := by
  intro c a ha
  obtain ⟨p,d,hd,h1,h2⟩ := prove_claim_1 (fun x => c (a • x))
  refine ⟨a • p, a • d, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, hd, mul_one]
  · simpa only [smul_add] using h1
  · simpa only [smul_add] using h2

def claim_8 : Prop :=
  ∀ c : EuclideanSpace ℝ (Fin 2) → Bool, ¬ eapAP c →
    ∀ p q r : EuclideanSpace ℝ (Fin 2),
      dist p q = 1 → dist p r = 1 → dist q r = 1 →
      c q = c r → c p ≠ c q →
      c ((1/3 : ℝ) • (p+q+r)) = c q

theorem prove_claim_8 : claim_8 := by
  intro c hc p q r hpq hpr hqr hbc ha
  exact eapCentroid c hc (eapNoEquilateral prove_claim_4 hc) hpq hpr hqr hbc ha

theorem prove_claim_5 : claim_5 := eapCount13 prove_claim_1 prove_claim_4

theorem prove_claim_7 : claim_7 := eapCount14 prove_claim_1

end Audit.A2925
