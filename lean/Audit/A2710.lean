import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.MetricSpace.Contracting

set_option autoImplicit false

namespace Audit.A2710

open scoped Classical
open Filter Topology
abbrev UVec (n : ℕ) := Fin n → ℝ
abbrev UPlan (n : ℕ) := Fin n → Fin n → ℝ
structure UData (n : ℕ) where
  a : UVec n
  b : UVec n
  cost : UPlan n
  τ : ℝ
  size : 2 ≤ n
  pa : ∀ i, 0 < a i
  pb : ∀ j, 0 < b j
  pc : ∀ i j, 0 ≤ cost i j
  pt : 0 < τ
variable {n : ℕ}
def Uok (X : UPlan n) := ∀ i j, 0 ≤ X i j
noncomputable def Urows (X : UPlan n) (i : Fin n) := ∑ j, X i j
noncomputable def Ucols (X : UPlan n) (j : Fin n) := ∑ i, X i j
noncomputable def Utot (X : UPlan n) := ∑ i, Urows X i
noncomputable def UMass (P : UData n) := (∑ i, P.a i) + ∑ j, P.b j
noncomputable def Ukl (x y : ℝ) := x * Real.log (x/y) - x + y
noncomputable def UK (x y : UVec n) := ∑ i, Ukl (x i) (y i)
noncomputable def Ucost (P : UData n) (X : UPlan n) := ∑ i, ∑ j, P.cost i j * X i j
noncomputable def Uf (P : UData n) (X : UPlan n) :=
  Ucost P X + P.τ * UK (Urows X) P.a + P.τ * UK (Ucols X) P.b
noncomputable def UH (X : UPlan n) := -∑ i, ∑ j, X i j * (Real.log (X i j) - 1)
noncomputable def Ug (P : UData n) (η : ℝ) (X : UPlan n) := Uf P X - η * UH X
def Umin (F : UPlan n → ℝ) (X : UPlan n) := Uok X ∧ ∀ Y, Uok Y → F X ≤ F Y
noncomputable def Us (P : UData n) :=
  UMass P / 2 + 1/2 + 1/(4*Real.log n)
noncomputable def Ut (P : UData n) :=
  (UMass P / 2)*(Real.log (UMass P / 2)+2*Real.log n-1)+Real.log n+5/2
noncomputable def Uu (P : UData n) (ε : ℝ) :=
  max (max (Us P + Ut P) (2*ε)) (max (4*ε*Real.log n/P.τ) (4*ε*UMass P*Real.log n/P.τ))
noncomputable def Unorm (P : UData n) (x : UVec n) :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by have := P.size; omega : 0 < n))) (fun i => |x i|)
noncomputable def UC (P : UData n) := Unorm P (fun i => Unorm P (P.cost i))
noncomputable def Ur (P : UData n) (η : ℝ) :=
  max (Unorm P (fun i => Real.log (P.a i))) (Unorm P (fun i => Real.log (P.b i))) +
    max (Real.log n) (UC P / η - Real.log n)
noncomputable def UB (P : UData n) (η : ℝ) (u v : UVec n) : UPlan n :=
  fun i j => Real.exp (u i / η) * Real.exp (-P.cost i j / η) * Real.exp (v j / η)
noncomputable def Unext (P : UData n) (η : ℝ) (k : ℕ) (w : UVec n × UVec n) :
    UVec n × UVec n :=
  let X := UB P η w.1 w.2
  if k % 2 = 0 then
    (fun i => (w.1 i / η + Real.log (P.a i) - Real.log (Urows X i)) * (η * P.τ / (η + P.τ)),w.2)
  else (w.1,fun j => (w.2 j / η + Real.log (P.b j) - Real.log (Ucols X j)) * (η * P.τ / (η + P.τ)))
noncomputable def Uiter (P : UData n) (η : ℝ) : ℕ → (UVec n × UVec n)
  | 0 => (0,0)
  | k+1 => Unext P η k (Uiter P η k)
noncomputable def Uk (P : UData n) (ε : ℝ) :=
  let η := ε / Uu P ε
  (P.τ * Uu P ε / ε + 1) * (Real.log (8*η*Ur P η) + Real.log (P.τ * (P.τ+1)) + 3*Real.log (Uu P ε / ε))
noncomputable def UX (P : UData n) (η : ℝ) (k : ℕ) :=
  UB P η (Uiter P η k).1 (Uiter P η k).2

lemma Unn {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ Ukl x y := by
  rcases hx.eq_or_lt with h|h
  · simp [Ukl,← h,hy.le]
  have v := Real.log_le_sub_one_of_pos (div_pos hy h)
  rw [Real.log_div hy.ne' h.ne'] at v
  have g := (le_div_iff₀ h).mp (show 1 - Real.log (x/y) ≤ y/x by
    rw [Real.log_div h.ne' hy.ne']; linarith)
  unfold Ukl
  linarith
lemma Urpos {X : UPlan n} (h : Uok X) (i : Fin n) : 0 ≤ Urows X i :=
  Finset.sum_nonneg (fun j _ => h i j)
lemma Ucpos {X : UPlan n} (h : Uok X) (j : Fin n) : 0 ≤ Ucols X j :=
  Finset.sum_nonneg (fun i _ => h i j)
lemma Utpos {X : UPlan n} (h : Uok X) : 0 ≤ Utot X :=
  Finset.sum_nonneg (fun i _ => Urpos h i)
lemma Ueqsum (X : UPlan n) : (∑ j, Ucols X j) = Utot X := by
  simp only [Ucols,Utot,Urows]
  rw [Finset.sum_comm]
lemma Ufpos (P : UData n) {X : UPlan n} (h : Uok X) : 0 ≤ Uf P X := by
  refine add_nonneg (add_nonneg ?_ (mul_nonneg P.pt.le ?_)) (mul_nonneg P.pt.le ?_)
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (P.pc i j) (h i j)
  · exact Finset.sum_nonneg fun i _ => Unn (Urpos h i) (P.pa i)
  · exact Finset.sum_nonneg fun j _ => Unn (Ucpos h j) (P.pb j)



lemma Uln (P : UData n) : 0 < Real.log n :=
  Real.log_pos (by exact_mod_cast (show 1 < n by have := P.size; omega))
lemma Uupos (P : UData n) {ε : ℝ} (e : 0 < ε) : 0 < Uu P ε :=
  (show 0 < 2*ε by positivity).trans_le ((le_max_right ..).trans (le_max_left ..))
def claim_19 : Prop :=
  ∀ (m : ℕ) (P : UData m) (ε : ℝ), 0 < ε →
  let η := ε/Uu P ε
  η ≤ 1/2 ∧ η/P.τ ≤ 1/(4*Real.log m*max 1 (UMass P))
theorem prove_claim_19 : claim_19 := by
  intro m P ε e
  have q := P.pt
  have l := Uln P
  have u := Uupos P e
  constructor
  · rw [div_le_div_iff₀ u (by norm_num : (0:ℝ)<2),one_mul,mul_comm]
    exact (le_max_right ..).trans (le_max_left ..)
  · have b : (0:ℝ) < max 1 (UMass P) := zero_lt_one.trans_le (le_max_left ..)
    rw [show ε/Uu P ε/P.τ = ε/(Uu P ε*P.τ) by field_simp,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    rcases le_total (UMass P) 1 with h|h
    · have t := (div_le_iff₀ q).mp (show 4*ε*Real.log m/P.τ ≤ Uu P ε from
        (le_max_left ..).trans (le_max_right ..))
      rw [max_eq_left h]
      linarith
    · have t := (div_le_iff₀ q).mp (show 4*ε*UMass P*Real.log m/P.τ ≤ Uu P ε from
        (le_max_right ..).trans (le_max_right ..))
      rw [max_eq_right h]
      linarith



def claim_2 : Prop :=
  ∀ (m : ℕ) (P : UData m) (ε : ℝ), 0 < ε → ∀ k : ℕ, 1 + Uk P ε ≤ k →
    ∀ Y, Umin (Uf P) Y →
      Uf P (UX P (ε/Uu P ε) k) ≤
        Ucost P Y + P.τ * UK (Urows Y) P.a + UK (Ucols Y) P.b + ε
def claim_18 : Prop :=
  ∀ (m : ℕ) (P : UData m) (ε : ℝ), 0 < ε → ∀ k : ℕ, 1 + Uk P ε ≤ k →
    ∀ Y, Umin (Uf P) Y →
      Uf P (UX P (ε/Uu P ε) k) - Uf P Y ≤ (ε/Uu P ε)*Us P + (ε/Uu P ε)*Ut P ∧
      (ε/Uu P ε)*Us P + (ε/Uu P ε)*Ut P ≤ ε

noncomputable def Uexample : UData 2 where
  a := fun _ => 2 * Real.exp 2
  b := fun _ => 2 * Real.exp (-2)
  cost := fun _ _ => 0
  τ := 2
  size := by decide
  pa := by intro; positivity
  pb := by intro; positivity
  pc := by intro i j; exact le_rfl
  pt := by norm_num
def Uones : UPlan 2 := fun _ _ => 1
lemma Uslope {x : ℝ} (h : 0 ≤ x) (a : ℝ) :
    Ukl 2 (2*Real.exp a) - a*(x-2) ≤ Ukl x (2*Real.exp a) := by
  have u : Real.log (2/(2*Real.exp a)) = -a := by
    rw [Real.log_div (by norm_num) (by positivity),Real.log_mul (by norm_num) (Real.exp_pos a).ne',Real.log_exp]
    ring
  unfold Ukl
  rw [u]
  rcases h.eq_or_lt with rfl|h
  · linarith
  have t := Unn h.le (show (0:ℝ)<2 by norm_num)
  unfold Ukl at t
  rw [Real.log_div h.ne' (by norm_num)] at t
  rw [Real.log_div h.ne' (by positivity),Real.log_mul (by norm_num) (Real.exp_pos a).ne',Real.log_exp]
  linarith
lemma UonesRows : Urows Uones = (fun _ => 2) := by
  funext i
  norm_num [Urows,Uones]
lemma UonesCols : Ucols Uones = (fun _ => 2) := by
  funext i
  norm_num [Ucols,Uones]
lemma UexampleOpt : Umin (Uf Uexample) Uones := by
  refine ⟨fun i j => zero_le_one,?_⟩
  intro Y h
  have f := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Uslope (Urpos h i) 2)
  have g := Finset.sum_le_sum (s := Finset.univ) (fun j _ => Uslope (Ucpos h j) (-2))
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_sub_distrib] at f g
  rw [Ueqsum] at g
  unfold Utot at g
  unfold Uf UK
  rw [UonesRows,UonesCols]
  have z : ∀ X, Ucost Uexample X = 0 := by intro X; simp [Ucost,Uexample]
  rw [z,z]
  simp only [Uexample]
  linarith
theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  obtain ⟨k,hk⟩ := exists_nat_ge (1+Uk Uexample 1)
  have t := h 2 Uexample 1 zero_lt_one k hk Uones UexampleOpt
  have l := UexampleOpt.2 (UX Uexample (1/Uu Uexample 1) k)
    (fun _ _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le)
  have b : 1 < UK (Ucols Uones) Uexample.b := by
    rw [UonesCols]
    have eq : Real.log (2/(2*Real.exp (-2))) = 2 := by
      rw [Real.log_div (by norm_num) (by positivity),Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
      ring
    simp only [UK,Uexample,Ukl,eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    linarith [Real.exp_pos (-2)]
  have q := l.trans t
  unfold Uf at q
  rw [show Uexample.τ = 2 by rfl] at q
  linarith



def claim_10 : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (X Y : UVec m), (∀ i, 0 < X i) → (∀ i, 0 < Y i) →
  ∀ x y z : ℝ, 0 < x → 0 < y → 0 ≤ z → z < 1/2 →
    (∃ i j, (∀ k, X i / Y i ≤ X k / Y k) ∧ (∀ k, X k / Y k ≤ X j / Y j) ∧
      X i / Y i ≤ (∑ k, X k)/(∑ k, Y k) ∧ (∑ k, X k)/(∑ k, Y k) ≤ X j / Y j) ∧
    Real.exp z ≤ 1 + |z| + |z|^2 ∧
    (∀ δ : ℝ, max (x/y) (y/x) ≤ 1+δ → |x-y| ≤ δ * min x y) ∧
    (1+1/x)^(x+1) ≥ Real.exp 1
theorem prove_claim_10 : claim_10 := by
  intro m hm X Y _ hy x y z px py l r
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨i,_,lo⟩ := Finset.exists_min_image Finset.univ (fun i => X i / Y i) Finset.univ_nonempty
    obtain ⟨j,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => X i / Y i) Finset.univ_nonempty
    have p : 0 < ∑ k, Y k := Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty
    refine ⟨i,j,fun k => lo k (Finset.mem_univ k),fun k => hi k (Finset.mem_univ k),?_,?_⟩
    · rw [le_div_iff₀ p,Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => (le_div_iff₀ (hy k)).mp (lo k hk)
    · rw [div_le_iff₀ p,Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => (div_le_iff₀ (hy k)).mp (hi k hk)
  · rw [abs_of_nonneg l]
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=z) (by rw [abs_of_nonneg l]; linarith))).2]
  · intro δ h
    rcases le_total x y with q|q
    · rw [min_eq_left q,abs_of_nonpos (sub_nonpos.mpr q)]
      linarith [(div_le_iff₀ px).mp (max_le_iff.mp h).2]
    · rw [min_eq_right q,abs_of_nonneg (sub_nonneg.mpr q)]
      linarith [(div_le_iff₀ py).mp (max_le_iff.mp h).1]
  · have a := Real.log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
    rw [Real.log_div px.ne' (by positivity)] at a
    have q := (le_div_iff₀ (show 0 < x+1 by positivity)).mp
      (show Real.log x - Real.log (x+1) + 1 ≤ x/(x+1) by linarith)
    rw [ge_iff_le,Real.rpow_def_of_pos (by positivity),Real.exp_le_exp,
        show 1+1/x = (x+1)/x by field_simp,Real.log_div (by positivity) px.ne']
    linarith

lemma Utotal_at {X : UPlan n} (h : Uok X) (i j : Fin n) : X i j ≤ Utot X := by
  have r : X i j ≤ Urows X i := Finset.single_le_sum (fun k _ => h i k) (Finset.mem_univ j)
  exact r.trans (Finset.single_le_sum (fun k _ => Urpos h k) (Finset.mem_univ i))
lemma Uent1 {x t : ℝ} (l : 0 ≤ x) (h : x ≤ t) :
    x*(Real.log x - 1) ≤ x*(Real.log t - 1) := by
  rcases l.eq_or_lt with rfl|l
  · simp
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.log_le_log l h) _) l.le
lemma Uent2 {x y : ℝ} (l : 0 ≤ x) (p : 0 < y) :
    x * Real.log y - y ≤ x*(Real.log x - 1) := by
  rcases l.eq_or_lt with rfl|l
  · linarith
  have t := Unn l.le p
  unfold Ukl at t
  rw [Real.log_div l.ne' p.ne'] at t
  linarith
def claim_17 : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ X : UPlan m, Uok X →
  let t := Utot X
  t - t*Real.log t ≤ UH X ∧ UH X ≤ 2*t*Real.log m + t - t*Real.log t
theorem prove_claim_17 : claim_17 := by
  intro m hm X h
  dsimp only
  constructor
  · have l := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun j _ => Uent1 (h i j) (Utotal_at h i j)
    simp only [←Finset.sum_mul] at l
    unfold UH
    unfold Utot Urows at *
    linarith
  · rcases (Utpos h).eq_or_lt with u|p
    · have z : ∀ i j, X i j = 0 := fun i j => le_antisymm
        ((Utotal_at h i j).trans u.ge) (h i j)
      simp [UH,z,←u]
    have n0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    let y := Utot X / (m:ℝ)^2
    have l := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun j _ => Uent2 (h i j) (show 0 < y by unfold y; positivity)
    simp only [Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at l
    have e : (m:ℝ)*(m:ℝ)*y = Utot X := by unfold y; field_simp
    have le : Real.log y = Real.log (Utot X) - 2 * Real.log m := by
      unfold y
      rw [Real.log_div p.ne' (by positivity),Real.log_pow]
      norm_num
    rw [e,le] at l
    unfold UH
    unfold Utot Urows at *
    linarith

noncomputable def Uscale (X : UPlan n) (t : ℝ) : UPlan n := fun i j => t * X i j
lemma UKscale (x y : UVec n) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 < y i)
    {t : ℝ} (ht : 0 < t) :
    UK (fun i => t*x i) y = t * UK x y + (1-t)*(∑ i, y i) + t * Real.log t * (∑ i, x i) := by
  unfold UK
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold Ukl
  rcases (hx i).eq_or_lt with h|h
  · rw [←h]
    ring
  rw [mul_div_assoc,Real.log_mul ht.ne' (div_pos h (hy i)).ne']
  ring
lemma UHscale (X : UPlan n) (hx : Uok X) {t : ℝ} (ht : 0 < t) :
    UH (Uscale X t) = t*UH X - t * Real.log t * Utot X := by
  unfold UH Utot Urows Uscale
  rw [mul_neg,sub_eq_add_neg,←neg_add]
  congr 1
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rcases (hx i j).eq_or_lt with h|h
  · rw [←h]; ring
  rw [Real.log_mul ht.ne' h.ne']
  ring
lemma Ugscale (P : UData n) (η : ℝ) (X : UPlan n) (hx : Uok X) {t : ℝ} (ht : 0 < t) :
    Ug P η (Uscale X t) = t * Ug P η X + P.τ*(1-t)*UMass P + (2*P.τ+η)*Utot X*(t*Real.log t) := by
  have r : Urows (Uscale X t) = (fun i => t * Urows X i) := by
    funext i; simp [Urows,Uscale,Finset.mul_sum]
  have c : Ucols (Uscale X t) = (fun i => t * Ucols X i) := by
    funext i; simp [Ucols,Uscale,Finset.mul_sum]
  have w : Ucost P (Uscale X t) = t * Ucost P X := by
    simp only [Ucost,Uscale,Finset.mul_sum,mul_left_comm (P.cost _ _) t]
  unfold Ug Uf
  rw [UHscale _ hx ht,w,r,c,UKscale _ _ (Urpos hx) P.pa ht,UKscale _ _ (Ucpos hx) P.pb ht,Ueqsum]
  unfold UMass Utot
  ring
lemma Ufirst (P : UData n) (η : ℝ) {X : UPlan n} (h : Umin (Ug P η) X) :
    Ug P η X + (2*P.τ + η)*Utot X = P.τ * UMass P := by
  let f := fun t : ℝ => t * Ug P η X + P.τ*(1-t)*UMass P + (2*P.τ+η)*Utot X*(t*Real.log t)
  have hmin : IsLocalMin f 1 := by
    have e : f 1 = Ug P η X := by simp [f]
    filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
    change f 1 ≤ f t
    rw [e,show f t = Ug P η (Uscale X t) from (Ugscale P η X h.1 ht).symm]
    exact h.2 _ (fun i j => mul_nonneg (le_of_lt ht) (h.1 i j))
  have idd := hasDerivAt_id' (1:ℝ)
  have D := ((idd.mul_const (Ug P η X)).add
    (((idd.const_sub 1).const_mul P.τ).mul_const (UMass P))).add
    ((idd.mul (Real.hasDerivAt_log one_ne_zero)).const_mul ((2*P.τ+η)*Utot X))
  have eq := hmin.hasDerivAt_eq_zero D
  rw [Real.log_one] at eq
  linarith
def claim_7 : Prop :=
  ∀ (m : ℕ) (P : UData m) (η : ℝ), 0 < η →
    (∀ X, Umin (Ug P η) X → Ug P η X + (2*P.τ+η)*Utot X = P.τ * UMass P) ∧
    (∀ X, Umin (Uf P) X → Uf P X + 2*P.τ*Utot X = P.τ * UMass P)
theorem prove_claim_7 : claim_7 := by
  intro m P η _
  refine ⟨fun _ hx => Ufirst P η hx,?_⟩
  intro X h
  simpa [Ug] using Ufirst P 0 (X:=X) (by simpa [Umin,Ug] using h)

def claim_8 : Prop :=
  ∀ (m : ℕ) (P : UData m) (η : ℝ), 0 < η → 4*η*Real.log m ≤ P.τ →
  (∀ X, Umin (Ug P η) X → Utot X ≤
    (1/2 + η*Real.log m/(2*P.τ - 2*η*Real.log m))*UMass P + 1/(6*Real.log m)) ∧
  (∀ Y, Umin (Uf P) Y → Utot Y ≤ UMass P / 2)
theorem prove_claim_8 : claim_8 := by
  intro m P η pe he
  obtain ⟨g,f⟩ := prove_claim_7 m P η pe
  constructor
  · intro X hx
    have pos := Utpos hx.1
    have p := Uln P
    have t := P.pt
    have l : Utot X - Utot X * Real.log (Utot X) ≤ 1 := by
      have h := Unn pos (show (0:ℝ)<1 by norm_num)
      simp only [Ukl,div_one] at h
      linarith
    have en : UH X ≤ 2 * Utot X * Real.log m + 1 := by
      linarith only [l,(prove_claim_17 m P.size X hx.1).2]
    have a := g X hx
    unfold Ug at a
    have h : Utot X * (2*P.τ - 2*η*Real.log m) ≤ P.τ*UMass P + η := by
      linarith only [a,Ufpos P hx.1,mul_le_mul_of_nonneg_left en pe.le,mul_nonneg pe.le pos]
    have d : 0 < 2*P.τ - 2*η*Real.log m := by linarith only [he,t]
    have q : η/(2*P.τ - 2*η*Real.log m) ≤ 1/(6*Real.log m) := by
      rw [div_le_div_iff₀ d (by positivity)]
      linarith only [he]
    have r : P.τ*UMass P/(2*P.τ - 2*η*Real.log m) =
        (1/2 + η*Real.log m/(2*P.τ - 2*η*Real.log m))*UMass P := by
      have h0 : 0 < P.τ - η * Real.log m := by linarith only [d]
      field_simp
      ring
    refine ((le_div_iff₀ d).mpr h).trans ?_
    rw [add_div,r]
    exact add_le_add_right q _
  · intro Y hy
    apply le_of_mul_le_mul_left _ P.pt
    linarith only [f Y hy,Ufpos P hy.1]

noncomputable def Umix (a : ℝ) (X Y : UPlan n) : UPlan n :=
  fun i j => a * X i j + (1-a) * Y i j
noncomputable def Ud2 (X Y : UPlan n) := ∑ i, ∑ j, (X i j - Y i j)^2
def claim_12 : Prop :=
  ∀ (m : ℕ) (P : UData m) (η : ℝ), 0 < η → ∃ μ : ℝ, 0 < μ ∧
  ∀ X Y, Uok X → Uok Y → ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
    Ug P η (Umix a X Y) ≤ a * Ug P η X + (1-a) * Ug P η Y - μ/2*a*(1-a)*Ud2 X Y
lemma Uzero (P : UData n) (η : ℝ) :
    Ug P η (0 : UPlan n) = P.τ * UMass P := by
  simp [Ug,Uf,Ucost,Urows,Ucols,UK,Ukl,UH,UMass,mul_add]
theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  obtain ⟨μ,p,c⟩ := h 2 Uexample 1 zero_lt_one
  let t := (40 * Real.log 2 + 1) / μ
  have pl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have pt : 0 < t := by unfold t; positivity
  have g : Uok Uones := fun _ _ => zero_le_one
  have q := c (Uscale Uones (2*t)) 0 (fun i j => mul_nonneg (by positivity) (g i j))
    (fun i j => le_rfl) (1/2) (by norm_num) (by norm_num)
  have l : Umix (1/2) (Uscale Uones (2*t)) 0 = Uscale Uones t := by
    funext i j
    simp [Umix,Uscale]
    ring
  have w : Ud2 (Uscale Uones (2*t)) 0 = 16*t^2 := by
    norm_num [Ud2,Uscale,Uones]
    ring
  rw [l,w, Uzero,Ugscale _ _ _ g pt,Ugscale _ _ _ g (show 0 < 2*t by positivity),
    show Uexample.τ = 2 by rfl,show Utot Uones = 4 by norm_num [Utot,Urows,Uones],
    Real.log_mul (by norm_num) pt.ne'] at q
  have e : μ * t = 40 * Real.log 2 + 1 := by unfold t; field_simp
  linarith only [q,congrArg (fun r => r * t) e, pt,mul_pos pl pt]



noncomputable def UdualSum (t : ℝ) (a u : UVec n) := ∑ i, Real.exp (u i / t) * a i
noncomputable def Uobj (t : ℝ) (a u z : UVec n) := (∑ i, z i * u i) - t * UK z a
def UmaxAt (t : ℝ) (a u : UVec n) (s : ℝ) :=
  (∃ z, (∀ i, 0 ≤ z i) ∧ Uobj t a u z = s) ∧
   ∀ z, (∀ i, 0 ≤ z i) → Uobj t a u z ≤ s
def claim_13 : Prop :=
  ∀ (m : ℕ) (P : UData m) (u v : UVec m),
   UmaxAt P.τ P.a u (P.τ * UdualSum P.τ P.a u - ∑ i, P.a i) ∧
   UmaxAt P.τ P.b v (P.τ * UdualSum P.τ P.b v - ∑ j, P.b j)
theorem refute_claim_13 : ¬ claim_13 := by
  let P : UData 2 := ⟨fun _ => 1,fun _ => 1,fun _ _ => 0,1/2,by decide,
    fun _ => zero_lt_one,fun _ => zero_lt_one,fun _ _ => le_rfl,by norm_num⟩
  intro h
  have a := (h 2 P 0 0).1.2 (fun _ => 1) (fun _ => zero_le_one)
  norm_num [Uobj,UdualSum,UK,Ukl,P] at a
noncomputable def Uconj (t : ℝ) (a u : UVec n) := t * UdualSum t a u - t * ∑ i, a i
lemma UconjMax {t : ℝ} (ht : 0 < t) (a u : UVec n) (ha : ∀ i, 0 < a i) :
    UmaxAt t a u (Uconj t a u) := by
  let z : UVec n := fun i => Real.exp (u i / t) * a i
  have p (i) : 0 < z i := mul_pos (Real.exp_pos _) (ha i)
  constructor
  · refine ⟨z,fun i => (p i).le,?_⟩
    unfold Uobj Uconj UdualSum UK
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have e : Real.log (z i / a i) = u i / t := by
      unfold z; rw [mul_div_cancel_right₀ _ (ha i).ne',Real.log_exp]
    unfold Ukl
    rw [e]
    change z i * u i - t * (z i * (u i / t) - z i + a i) = t * z i - t * a i
    field_simp
    ring
  · intro x hx
    unfold Uobj Uconj UdualSum UK
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    change x i * u i - t * Ukl (x i) (a i) ≤ t * z i - t * a i
    rcases (hx i).eq_or_lt with e|e
    · unfold Ukl
      rw [←e]
      linarith [mul_pos ht (p i)]
    have v := Unn e.le (p i)
    have q : Real.log (z i) = u i / t + Real.log (a i) := by
      unfold z; rw [Real.log_mul (Real.exp_pos _).ne' (ha i).ne',Real.log_exp]
    unfold Ukl at *
    rw [Real.log_div e.ne' (p i).ne',q] at v
    rw [Real.log_div e.ne' (ha i).ne']
    have y := mul_nonneg ht.le v
    field_simp at y
    linarith
noncomputable def Uterm (P : UData n) (η : ℝ) (u v : UVec n) :=
  η * ∑ i, ∑ j, Real.exp ((u i + v j - P.cost i j) / η)
noncomputable def Uh (P : UData n) (η : ℝ) (u v : UVec n) :=
  Uterm P η u v + P.τ * UdualSum P.τ P.a (-u) + P.τ * UdualSum P.τ P.b (-v)
noncomputable def UD (P : UData n) (η : ℝ) (u v : UVec n) :=
  -Uconj P.τ P.a (-u) - Uconj P.τ P.b (-v) - Uterm P η u v
noncomputable def UprintedDual (P : UData n) (η : ℝ) (u v : UVec n) :=
  -(P.τ * UdualSum P.τ P.a (-u) - ∑ i, P.a i) -
   (P.τ * UdualSum P.τ P.b (-v) - ∑ j, P.b j) - Uterm P η u v
def claim_14 : Prop :=
  ∀ (m : ℕ) (P : UData m) (η : ℝ), 0 < η → ∀ u v : UVec m,
    ((∀ w z, UprintedDual P η w z ≤ UprintedDual P η u v) ↔ (∀ w z, Uh P η u v ≤ Uh P η w z)) ∧
    ((∀ w z, UD P η w z ≤ UD P η u v) ↔ (∀ w z, Uh P η u v ≤ Uh P η w z))
theorem prove_claim_14 : claim_14 := by
  intro m P η _ u v
  constructor <;> constructor <;> intro h w z <;> specialize h w z <;> simp only [UprintedDual,UD,Uconj,Uh] at * <;> linarith



def claim_15 : Prop :=
  ∀ α β τ : ℝ, 0 < α → 0 < β → 0 < τ →
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ m (P : UData m), P.τ = τ →
      (∑ i, P.a i) = α → (∑ i, P.b i) = β →
      |Us P| ≤ C ∧ |Ut P| ≤ D * Real.log m
theorem prove_claim_15 : claim_15 := by
  intro a b t ha hb _
  let z := (a+b)/2
  let l := Real.log 2
  let w := z*(Real.log z-1)+5/2
  have pl : 0 < l := Real.log_pos (by norm_num)
  have pz : 0 < z := by unfold z; positivity
  refine ⟨z+1/2+1/(4*l), |w|/l+(a+b+1), by positivity, by positivity,?_⟩
  intro m P _ pa pb
  have g : l ≤ Real.log m := Real.log_le_log (by norm_num) (by exact_mod_cast P.size)
  have r := Uln P
  have e : UMass P = a+b := by rw [UMass,pa,pb]
  constructor
  · rw [Us,e,abs_of_pos (by positivity)]
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (by linarith)) _
  · have f : Ut P = w + (a+b+1) * Real.log m := by
      rw [Ut,e]; unfold w z; ring
    have q : |w| ≤ |w|/l * Real.log m :=
      calc
        _ = |w|/l*l := (div_mul_cancel₀ _ pl.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left g (by positivity)
    rw [f,add_mul (|w|/l)]
    exact (abs_add_le _ _).trans (add_le_add q (abs_of_pos (show 0 < (a+b+1)*Real.log m by positivity)).le)

noncomputable def Uwith (P : UData n) (t : ℝ) (X : UPlan n) :=
  Ucost P X + t * UK (Urows X) P.a + t * UK (Ucols X) P.b
def Ufeasible (P : UData n) (X : UPlan n) :=
  Uok X ∧ Urows X = P.a ∧ Ucols X = P.b
def claim_11 : Prop :=
  ∀ m (P : UData m), (∑ i, P.a i) = (∑ j, P.b j) →
    ∀ Y, Ufeasible P Y → (∀ Z, Ufeasible P Z → Ucost P Y ≤ Ucost P Z) →
      ∀ X : ℝ → UPlan m, (∀ t : ℝ, 0 < t → Umin (Uwith P t) (X t)) →
        Tendsto (fun t => Uwith P t (X t)) atTop (𝓝 (Ucost P Y)) ∧
        (∀ Z : UPlan m, (∀ V ∈ 𝓝 Z, ∀ T : ℝ, ∃ t, T ≤ t ∧ X t ∈ V) →
          Ufeasible P Z ∧ Ucost P Z = Ucost P Y)



abbrev UFamily := ∀ m : ℕ, 2 ≤ m → UData m
def UO (F G : ∀ m : ℕ, 2 ≤ m → ℝ → ℝ) : Prop :=
  ∃ (K : ℝ) (N : ℕ) (δ : ℝ), 0 < K ∧ 0 < δ ∧
    ∀ m (h : 2 ≤ m), N ≤ m → ∀ ε, 0 < ε → ε ≤ δ → F m h ε ≤ K * G m h ε
def Usizes (F : UFamily) (α β τ : ℝ) :=
  0 < α ∧ 0 < β ∧ 0 < τ ∧ ∀ m h, (F m h).τ = τ ∧
    (∑ i, (F m h).a i) = α ∧ (∑ j, (F m h).b j) = β ∧ 0 < UC (F m h)
def Urst (F : UFamily) :=
  UO (fun m h ε => Ur (F m h) (ε / Uu (F m h) ε))
     (fun m h ε => 1/(ε / Uu (F m h) ε) * UC (F m h)) ∧
  UO (fun m h _ => Us (F m h)) (fun _ _ _ => 1) ∧
  UO (fun m h _ => Ut (F m h)) (fun m _ _ => Real.log m)
noncomputable def Ustop (P : UData n) (ε : ℝ) : ℕ :=
  if Uk P ε < 0 then 0 else ⌊Uk P ε⌋₊ + 1
noncomputable def Uwork (F : UFamily) (m : ℕ) (h : 2 ≤ m) (ε : ℝ) : ℝ :=
  (1+(Ustop (F m h) ε : ℝ)) * (m:ℝ)^2
def claim_3 : Prop :=
  ∀ (F : UFamily) α β τ, Usizes F α β τ → Urst F →
    UO (Uwork F) (fun m h ε => τ*(α+β)*(m:ℝ)^2/ε * Real.log m *
      (Real.log (UC (F m h)) + Real.log (Real.log m) + Real.log (1/ε)))
def claim_20 : Prop :=
  ∀ (F : UFamily) α β τ, Usizes F α β τ → Urst F →
    ∃ (d : ℕ) (K : ℝ) (N : ℕ) (δ : ℝ), 0 < K ∧ 0 < δ ∧
      ∀ m (h : 2 ≤ m), N ≤ m → ∀ ε, 0 < ε → ε ≤ δ →
      let P := F m h
      Uwork F m h ε ≤ K*((m:ℝ)^2/ε)*(1 + Real.log m + |Real.log ε|)^d ∧
      ∀ Y, Umin (Uf P) Y → Uf P (UX P (ε/Uu P ε) (Ustop P ε)) ≤
        Ucost P Y + P.τ * UK (Urows Y) P.a + UK (Ucols Y) P.b + ε

def claim_25 : Prop :=
  ∀ a : ∀ m : ℕ, UVec m, ∀ α : ℝ, 0 < α →
  (∀ m, 2 ≤ m → (∀ i, 0 < a m i) ∧ (∑ i, a m i) = α) →
  (∃ κ K : ℝ, 1 ≤ κ ∧ 0 < K ∧ ∃ N : ℕ, ∀ m, 2 ≤ m → N ≤ m →
    ∀ i, a m i ≤ K * ((m:ℝ)^(-κ))) →
  ∃ L : ℝ, 0 < L ∧ ∃ N : ℕ, ∀ m, 2 ≤ m → N ≤ m → ∀ i, |Real.log (a m i)| ≤ L * Real.log m
lemma UlogGrow (L : ℝ) (p : 0 < L) (N : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ N ≤ m ∧ L * Real.log m < (m:ℝ) := by
  have e := Real.isLittleO_log_id_atTop.def (show (0:ℝ) < 1/(2*L) by positivity)
  have f := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually e
  obtain ⟨m,h,h',g⟩ := ((eventually_ge_atTop 2).and ((eventually_ge_atTop N).and f)).exists
  refine ⟨m,h,h',?_⟩
  have u : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  simp only [Real.norm_eq_abs,id_eq,abs_of_pos u] at g
  have w := (le_div_iff₀ (show 0<2*L by positivity)).mp
    (show Real.log m ≤ m/(2*L) by
      rw [div_eq_mul_one_div,mul_comm]
      exact (le_abs_self _).trans g)
  linarith
noncomputable def Uthin (m : ℕ) (i : Fin m) :=
  if i.val = 0 then Real.exp (-(m:ℝ)) else (1 - Real.exp (-(m:ℝ))) / ((m:ℝ)-1)
theorem refute_claim_25 : ¬ claim_25 := by
  have h : ∀ m, 2 ≤ m → (∀ i, 0 < Uthin m i) ∧ (∑ i, Uthin m i) = 1 := by
    intro m hm
    have b : (2:ℝ) ≤ m := by exact_mod_cast hm
    have e : Real.exp (-(m:ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have q : (0:ℝ) < m-1 := by linarith
    constructor
    · intro i
      unfold Uthin
      split
      · exact Real.exp_pos _
      · exact div_pos (by linarith) q
    · let j : Fin m := ⟨0,by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have eq : ∀ i ∈ Finset.univ.erase j, Uthin m i = (1 - Real.exp (-(m:ℝ)))/((m:ℝ)-1) := by
        intro i hi
        exact if_neg (fun g => (Finset.mem_erase.mp hi).1 (Fin.ext g))
      rw [Finset.sum_congr rfl eq,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ j),
         Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one,
         mul_div_cancel₀ _ q.ne',show Uthin m j = Real.exp (-(m:ℝ)) by simp [Uthin,j]]
      ring
  have t : ∀ m, 2 ≤ m → 2 ≤ m → ∀ i, Uthin m i ≤ 2 * (m:ℝ)^(-(1:ℝ)) := by
    intro m hm _ i
    have b : (2:ℝ) ≤ m := by exact_mod_cast hm
    have q : (0:ℝ) < m-1 := by linarith
    have z : (0:ℝ) < m := by linarith
    rw [Real.rpow_neg z.le,Real.rpow_one,← div_eq_mul_inv]
    unfold Uthin
    split
    · rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) z]
      linarith [Real.add_one_le_exp m]
    · rw [div_le_div_iff₀ q z]
      linarith [mul_pos (Real.exp_pos (-(m:ℝ))) z]
  intro c
  obtain ⟨L,p,N,g⟩ := c Uthin 1 zero_lt_one h ⟨1,2,le_rfl,by norm_num,2,t⟩
  obtain ⟨m,u,v,w⟩ := UlogGrow L p N
  have k := g m u v ⟨0,by omega⟩
  simp [Uthin,Real.log_exp] at k
  linarith



def globalEntropyReading : Prop :=
  ∀ α β τ : ℝ, 0 < α → 0 < β → 0 < τ →
  ∀ F : UFamily,
    (∀ m h, (F m h).τ = τ ∧ (∑ i, (F m h).a i) = α ∧ (∑ i, (F m h).b i) = β) →
  ∀ X : ∀ m : ℕ, UPlan m, (∀ m, 2 ≤ m → Uok (X m)) →
  ∀ η : ℕ → ℝ, (∀ m, 2 ≤ m → 0 < η m) →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m, 2 ≤ m → N ≤ m →
      η m * UH (X m) ≤ C * (η m * Real.log m)
noncomputable def Uuniform : UFamily := fun m h =>
  { a := fun _ => 1/(m:ℝ)
    b := fun _ => 1/(m:ℝ)
    cost := fun _ _ => 1
    τ := 1
    size := h
    pa := by intro; have : 0 < m := (by omega); positivity
    pb := by intro; have : 0 < m := (by omega); positivity
    pc := fun _ _ => zero_le_one
    pt := zero_lt_one }
theorem refute_globalEntropyReading : ¬ globalEntropyReading := by
  intro h
  have u : ∀ m h, (Uuniform m h).τ = 1 ∧ (∑ i, (Uuniform m h).a i) = 1 ∧
      (∑ i, (Uuniform m h).b i) = 1 := by
    intro m h
    have p : 0 < m := by omega
    simp [Uuniform,(Nat.cast_ne_zero.mpr p.ne' : (m:ℝ) ≠ 0)]
  obtain ⟨C,p,N,v⟩ := h 1 1 1 zero_lt_one zero_lt_one zero_lt_one Uuniform u
    (fun _ _ _ => 1) (fun _ _ _ _ => zero_le_one)
    (fun m => 1/(m:ℝ)^2) (by intro m hm; have : 0 < m := (by omega); positivity)
  obtain ⟨m,hm,hn,w⟩ := UlogGrow C p N
  have e := v m hm hn
  have g : UH (n:=m) (fun _ _ => 1) = (m:ℝ)^2 := by simp [UH,pow_two]
  rw [g,mul_left_comm C] at e
  have v' := le_of_mul_le_mul_left e (show 0 < 1/(m:ℝ)^2 by have : 0 < m := (by omega); positivity)
  have z : (2:ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

lemma UboundedEntropy {X : UPlan n} (h : Uok X) (hn : 2 ≤ n) {M : ℝ} (w : Utot X ≤ M) :
    UH X ≤ (2*M + 1/Real.log 2)*Real.log n := by
  have p := Unn (Utpos h) (show (0:ℝ)<1 by norm_num)
  simp only [Ukl,div_one] at p
  have l : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have t : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have q : 1 ≤ 1/Real.log 2 * Real.log n := by
    rw [one_div,←div_eq_inv_mul]
    exact (one_le_div t).mpr l
  linarith only [(prove_claim_17 n hn X h).2,p,q,mul_le_mul_of_nonneg_right w (t.le.trans l)]



abbrev UotVec (n : ℕ) := Fin n → ℝ
abbrev UotPlan (n : ℕ) := Fin n → UotVec n
structure Uot (n : ℕ) where
  a : UotVec n
  b : UotVec n
  c : UotPlan n
  t : ℝ
  e : ℝ
  hn : 2 ≤ n
  ha : ∀ i, 0 < a i
  hb : ∀ j, 0 < b j
  hc : ∀ i j, 0 ≤ c i j
  ht : 0 < t
  he : 0 < e

def Uot.flip {n} (p : Uot n) : Uot n :=
  ⟨p.b,p.a,fun i j => p.c j i,p.t,p.e,p.hn,p.hb,p.ha,fun i j => p.hc j i,p.ht,p.he⟩
noncomputable def Uot.K {n} (p : Uot n) (v : UotVec n) (i : Fin n) : ℝ :=
  ∑ j, Real.exp ((v j - p.c i j)/p.e)
noncomputable def Uot.B {n} (p : Uot n) (u v : UotVec n) : UotPlan n :=
  fun i j => Real.exp ((u i + v j - p.c i j)/p.e)
noncomputable def Uot.marg {n} (p : Uot n) (u v : UotVec n) (i : Fin n) : ℝ :=
  ∑ j, p.B u v i j
noncomputable def Uot.h {n} (p : Uot n) (u v : UotVec n) : ℝ :=
  p.e * (∑ i, p.marg u v i) + p.t * (∑ i, Real.exp (- u i / p.t) * p.a i) +
  p.t * (∑ j, Real.exp (- v j / p.t) * p.b j)
def Uot.opt {n} (p : Uot n) (u v : UotVec n) : Prop :=
  ∀ x y, p.h u v ≤ p.h x y
noncomputable def Uot.up {n} (p : Uot n) (u v : UotVec n) : UotVec n :=
  fun i => (u i / p.e + Real.log (p.a i) - Real.log (p.marg u v i)) * (p.e*p.t/(p.e+p.t))
noncomputable def Uot.nextPair {n} (p : Uot n) (k : ℕ) (uv : UotVec n × UotVec n) :=
  if k % 2 = 0 then (p.up uv.1 uv.2,uv.2) else (uv.1,p.flip.up uv.2 uv.1)
noncomputable def Uot.iter {n} (p : Uot n) : ℕ → UotVec n × UotVec n
  | 0 => (0,0)
  | k+1 => p.nextPair k (p.iter k)
noncomputable def Uot.u {n} (p : Uot n) (k : ℕ) := (p.iter k).1
noncomputable def Uot.v {n} (p : Uot n) (k : ℕ) := (p.iter k).2
noncomputable def Uot.D {n} (p : Uot n) (u v : UotVec n) (k : ℕ) :=
  max ‖p.u k-u‖ ‖p.v k-v‖
noncomputable def Uot.R {n} (p : Uot n) : ℝ :=
  max ‖fun i => Real.log (p.a i)‖ ‖fun j => Real.log (p.b j)‖ +
  max (Real.log n) (1/p.e*‖p.c‖ - Real.log n)
noncomputable def Uot.q {n} (p : Uot n) : ℝ := p.t/(p.t+p.e)
noncomputable def Uot.L {n} (p : Uot n) (k : ℕ) := p.t * p.q^k * p.R

def claim_1 : Prop :=
  ∀ n (p : Uot n) u v, p.opt u v → ∀ k, p.D u v (k+1) ≤ p.L k
def claim_4 : Prop :=
  ∀ n (p : Uot n) u v, p.opt u v →
  (∀ i, u i / p.t = Real.log (p.a i) - Real.log (p.marg u v i)) ∧
  (∀ j, v j / p.t = Real.log (p.b j) - Real.log (p.flip.marg v u j))
def claim_5 : Prop :=
  ∀ n (p : Uot n) u v, p.opt u v → ∀ k,
  (∀ i, |Real.log (p.marg u v i / p.marg (p.u k) (p.v k) i) -
    (u i - p.u k i) / p.e| ≤ ‖v - p.v k‖ / p.e) ∧
  (∀ j, |Real.log (p.flip.marg v u j / p.flip.marg (p.v k) (p.u k) j) -
    (v j - p.v k j) / p.e| ≤ ‖u - p.u k‖ / p.e)
def claim_6 : Prop :=
  ∀ n (p : Uot n) u v, p.opt u v → max ‖u‖ ‖v‖ ≤ p.t * p.R
def claim_16 : Prop :=
  ∀ n (p : Uot n) k, if k % 2 = 0 then
    (∀ x, p.h (p.u (k+1)) (p.v k) ≤ p.h x (p.v k)) ∧
    (∀ i, Real.exp (p.u (k+1) i / p.e) * p.K (p.v k) i =
      Real.exp (- p.u (k+1) i / p.t) * p.a i) ∧
    (∀ i, Real.exp (p.u (k+1) i / p.e) * p.marg (p.u k) (p.v k) i =
      Real.exp (p.u k i / p.e) * Real.exp (- p.u (k+1) i / p.t) * p.a i)
  else
    (∀ y, p.h (p.u k) (p.v (k+1)) ≤ p.h (p.u k) y) ∧
    (∀ j, Real.exp (p.v (k+1) j / p.e) * p.flip.marg (p.v k) (p.u k) j =
      Real.exp (p.v k j / p.e) * Real.exp (- p.v (k+1) j / p.t) * p.b j)

lemma Uot.kt {n} (p : Uot n) (v : UotVec n) (i : Fin n) : 0 < p.K v i :=
  Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i,Finset.mem_univ _⟩
lemma Uot.margK {n} (p : Uot n) (u v : UotVec n) (i : Fin n) :
    p.marg u v i = Real.exp (u i/p.e) * p.K v i := by
  unfold Uot.marg Uot.B Uot.K
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [←Real.exp_add];congr 1;ring
lemma Uot.mt {n} (p : Uot n) (u v : UotVec n) (i : Fin n) : 0 < p.marg u v i := by
  rw [p.margK]; exact mul_pos (Real.exp_pos _) (p.kt _ _)
lemma Uot.logMarg {n} (p : Uot n) (u v : UotVec n) (i : Fin n) :
    Real.log (p.marg u v i) = u i / p.e + Real.log (p.K v i) := by
  rw [p.margK,Real.log_mul (Real.exp_pos _).ne' (p.kt _ _).ne',Real.log_exp]
lemma Uot.flipB {n} (p : Uot n) (u v : UotVec n) (i j : Fin n) :
    p.flip.B v u j i = p.B u v i j := by simp only [Uot.flip,Uot.B,add_comm (v j)]
lemma Uot.fliph {n} (p : Uot n) (u v : UotVec n) : p.flip.h v u = p.h u v := by
  have k : ∑ j, p.flip.marg v u j = ∑ i, p.marg u v i := by
    simp only [Uot.marg,p.flipB]
    exact Finset.sum_comm
  rw [Uot.h,Uot.h,k]
  simp only [Uot.flip]
  ring
lemma Uot.flipo {n} (p : Uot n) {u v : UotVec n} (ho : p.opt u v) : p.flip.opt v u := by
  intro x y
  rw [p.fliph,p.fliph]
  exact ho y x
noncomputable def Uot.sol {n} (p : Uot n) (v : UotVec n) : UotVec n :=
  fun i => (Real.log (p.a i) - Real.log (p.K v i)) * (p.e*p.t/(p.e+p.t))
lemma Uot.upSol {n} (p : Uot n) (u v : UotVec n) : p.up u v = p.sol v := by
  funext i
  simp only [Uot.up,Uot.sol,p.logMarg]
  ring
lemma Uot.solEq {n} (p : Uot n) (v : UotVec n) (i : Fin n) :
    p.sol v i/p.e + Real.log (p.K v i) = - p.sol v i/p.t + Real.log (p.a i) := by
  have he := p.he
  have ht := p.ht
  unfold Uot.sol
  field_simp
  ring
lemma Uot.solMarg {n} (p : Uot n) (v : UotVec n) (i : Fin n) :
    p.marg (p.sol v) v i = Real.exp (- p.sol v i/p.t) * p.a i := by
  apply Real.log_injOn_pos (p.mt (p.sol v) v i) (mul_pos (Real.exp_pos _) (p.ha i))
  change Real.log (p.marg (p.sol v) v i) = Real.log (Real.exp (- p.sol v i / p.t) * p.a i)
  rw [p.logMarg,Real.log_mul (Real.exp_pos _).ne' (p.ha _).ne',Real.log_exp]
  exact p.solEq v i

lemma uot_exp_strict {e a x y : ℝ} (he : 0 < e) (ha : 0 < a) (ne : x ≠ y) :
    (x-y)*(Real.exp (y/e)*a) < e*(Real.exp (x/e)*a) - e*(Real.exp (y/e)*a) := by
  have t := Real.add_one_lt_exp (div_ne_zero (sub_ne_zero.mpr ne) he.ne')
  have q := mul_lt_mul_of_pos_right t (mul_pos (Real.exp_pos (y/e)) (mul_pos he ha))
  rw [←mul_assoc (Real.exp ((x-y)/e)) (Real.exp (y/e)) (e*a),←Real.exp_add,show (x-y)/e+y/e=x/e by ring] at q
  have eq : ((x-y)/e+1)*(Real.exp (y/e)*(e*a)) = (x-y)*(Real.exp (y/e)*a) + e*(Real.exp (y/e)*a) := by field_simp
  linarith only [eq,q]
noncomputable def Uot.score {n} (p : Uot n) (u v : UotVec n) (i : Fin n) :=
  p.e * p.marg u v i + p.t * (Real.exp (-u i/p.t) * p.a i)
lemma Uot.solStrict {n} (p : Uot n) (u v : UotVec n) (i : Fin n) (ne : u i ≠ p.sol v i) :
    p.score (p.sol v) v i < p.score u v i := by
  have h1 := uot_exp_strict p.he (p.kt v i) ne
  rw [←p.margK,←p.margK,p.solMarg] at h1
  have h2 := uot_exp_strict p.ht (p.ha i) (show -u i ≠ -(p.sol v i) from fun h => ne (neg_injective h))
  unfold Uot.score
  rw [p.solMarg]
  linarith only [h1,h2]
lemma Uot.hScore {n} (p : Uot n) (u v : UotVec n) :
    p.h u v = (∑ i, p.score u v i) + p.t * (∑ j, Real.exp (-v j/p.t) * p.b j) := by
  simp only [Uot.score,Uot.h,Finset.sum_add_distrib,Finset.mul_sum]
lemma Uot.solLe {n} (p : Uot n) (u v : UotVec n) (i : Fin n) :
    p.score (p.sol v) v i ≤ p.score u v i := by
  by_cases h : u i = p.sol v i
  · simp only [Uot.score,p.margK,h,le_refl]
  · exact (p.solStrict u v i h).le
lemma Uot.solMin {n} (p : Uot n) (v u : UotVec n) : p.h (p.sol v) v ≤ p.h u v := by
  rw [p.hScore,p.hScore]
  exact add_le_add_left (Finset.sum_le_sum (fun i _ => p.solLe u v i)) _
lemma Uot.solFixed {n} (p : Uot n) {u v : UotVec n} (ho : p.opt u v) : u = p.sol v := by
  funext i
  by_contra ne
  have l := ho (p.sol v) v
  rw [p.hScore,p.hScore] at l
  have g := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => p.solLe u v i)
    ⟨i,Finset.mem_univ _,p.solStrict u v i ne⟩
  exact (not_lt_of_ge l) (add_lt_add_left g _)
lemma Uot.logEq {n} (p : Uot n) {u v : UotVec n} (ho : p.opt u v) :
    ∀ i, u i / p.t = Real.log (p.a i) - Real.log (p.marg u v i) := by
  intro i
  rw [p.solFixed ho,p.solMarg,Real.log_mul (Real.exp_pos _).ne' (p.ha _).ne',Real.log_exp]
  ring
theorem prove_claim_4 : claim_4 := by
  intro n p u v h
  exact ⟨p.logEq h,p.flip.logEq (p.flipo h)⟩

lemma Uot.even {n} (p : Uot n) {k} (hk : k % 2 = 0) :
    p.u (k+1) = p.sol (p.v k) ∧ p.v (k+1) = p.v k := by
  simp only [Uot.u,Uot.v,Uot.iter,Uot.nextPair,hk,ite_true,p.upSol,and_self]
lemma Uot.odd {n} (p : Uot n) {k} (hk : k % 2 ≠ 0) :
    p.u (k+1) = p.u k ∧ p.v (k+1) = p.flip.sol (p.u k) := by
  simp only [Uot.u,Uot.v,Uot.iter,Uot.nextPair,hk,ite_false,p.flip.upSol,and_self]
lemma Uot.scale {n} (p : Uot n) (u v : UotVec n) (i : Fin n) :
    Real.exp (p.sol v i / p.e) * p.marg u v i =
    Real.exp (u i / p.e) * Real.exp (- p.sol v i / p.t) * p.a i := by
  rw [mul_assoc,←p.solMarg,p.margK,p.margK]
  ring
theorem prove_claim_16 : claim_16 := by
  intro n p k
  split
  next he =>
    rw [(p.even he).1]
    refine ⟨p.solMin _,?_,p.scale _ _⟩
    intro i
    rw [←p.margK,p.solMarg]
  next ho =>
    rw [(p.odd ho).2]
    refine ⟨?_,p.flip.scale _ _⟩
    intro y
    rw [←p.fliph,←p.fliph _ y]
    exact p.flip.solMin _ _

lemma Uot.logUpper {n} (p : Uot n) (v w : UotVec n) (i : Fin n) :
    Real.log (p.K v i) - Real.log (p.K w i) ≤ ‖v - w‖ / p.e := by
  have h : p.K v i ≤ Real.exp (‖v - w‖ / p.e) * p.K w i := by
    unfold Uot.K
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [←Real.exp_add,←add_div]
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ p.he.le
    have g := norm_le_pi_norm (v-w) j
    rw [Pi.sub_apply, Real.norm_eq_abs] at g
    linarith [(le_abs_self _).trans g]
  have g := Real.log_le_log (p.kt v i) h
  rw [Real.log_mul (Real.exp_pos _).ne' (p.kt _ _).ne',Real.log_exp] at g
  exact sub_le_iff_le_add.mpr g
lemma Uot.logAbs {n} (p : Uot n) (v w : UotVec n) (i : Fin n) :
    |Real.log (p.K v i) - Real.log (p.K w i)| ≤ ‖v - w‖ / p.e := by
  have r := p.logUpper w v i
  rw [norm_sub_rev] at r
  exact abs_le.mpr ⟨by linarith,p.logUpper v w i⟩
lemma Uot.logDist {n} (p : Uot n) (u v x y : UotVec n) (i : Fin n) :
    |Real.log (p.marg u v i / p.marg x y i) - (u i - x i) / p.e| ≤ ‖v-y‖ / p.e := by
  rw [Real.log_div (p.mt _ _ _).ne' (p.mt _ _ _).ne',p.logMarg,p.logMarg]
  convert p.logAbs v y i using 2
  ring
theorem prove_claim_5 : claim_5 := by
  intro n p u v _ k
  exact ⟨p.logDist _ _ _ _,p.flip.logDist _ _ _ _⟩

lemma Uot.logZero {n} (p : Uot n) (i : Fin n) :
    |Real.log (p.K 0 i)| ≤ max (Real.log n) (1/p.e*‖p.c‖ - Real.log n) := by
  have hn : (0:ℝ)<n := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) p.hn
  have h1 : p.K 0 i ≤ (n:ℝ) := calc
    _ ≤ ∑ _ : Fin n, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (by simpa using p.hc i j) p.he.le
    _ = _ := by simp
  have h2 : (n:ℝ)*Real.exp (-(1/p.e*‖p.c‖)) ≤ p.K 0 i := calc
    _ = ∑ _ : Fin n, Real.exp (-(1/p.e*‖p.c‖)) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      apply Real.exp_le_exp.mpr
      rw [Pi.zero_apply, zero_sub,show -(1/p.e*‖p.c‖) = -‖p.c‖/p.e by ring]
      apply div_le_div_of_nonneg_right _ p.he.le
      apply neg_le_neg
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
        (norm_le_pi_norm (p.c i) j).trans (norm_le_pi_norm p.c i))
  have low := Real.log_le_log (mul_pos hn (Real.exp_pos _)) h2
  rw [Real.log_mul hn.ne' (Real.exp_pos _).ne',Real.log_exp] at low
  exact abs_le.mpr ⟨(neg_le_neg (le_max_right _ _)).trans (by linarith),
    (Real.log_le_log (p.kt _ _) h1).trans (le_max_left _ _)⟩

lemma Uot.qp {n} (p : Uot n) : 0 < p.q := div_pos p.ht (add_pos p.ht p.he)
lemma Uot.q1 {n} (p : Uot n) : p.q ≤ 1 := by
  unfold Uot.q
  exact div_le_one_of_le₀ (le_add_of_nonneg_right p.he.le) (add_pos p.ht p.he).le
lemma Uot.contract {n} (p : Uot n) (v w : UotVec n) :
    ‖p.sol v - p.sol w‖ ≤ p.q * ‖v - w‖ := by
  have he := p.he
  have ht := p.ht
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg p.qp.le (norm_nonneg _))).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  have eq : p.sol v i - p.sol w i =
      (Real.log (p.K w i) - Real.log (p.K v i)) * (p.e*p.q) := by
    unfold Uot.sol Uot.q
    rw [add_comm p.t p.e]
    ring
  rw [eq,abs_mul,abs_of_pos (mul_pos he p.qp)]
  have l := p.logAbs w v i
  rw [norm_sub_rev] at l
  refine (mul_le_mul_of_nonneg_right l (mul_pos he p.qp).le).trans_eq ?_
  field_simp
  <;> ring

lemma Uot.flipRle {n} (p : Uot n) : p.flip.R ≤ p.R := by
  have h : ‖p.flip.c‖ ≤ ‖p.c‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    exact (norm_le_pi_norm (p.c j) i).trans (norm_le_pi_norm p.c j)
  unfold Uot.R
  rw [max_comm ‖fun i => Real.log (p.flip.a i)‖]
  exact add_le_add le_rfl (max_le_max le_rfl (sub_le_sub (mul_le_mul_of_nonneg_left h (one_div_pos.mpr p.he).le) le_rfl))
lemma Uot.Rpos {n} (p : Uot n) : 0 < p.R := by
  have hn : (1:ℝ) < n := by exact_mod_cast p.hn
  exact add_pos_of_nonneg_of_pos ((norm_nonneg _).trans (le_max_left _ _))
    ((Real.log_pos hn).trans_le (le_max_left _ _))
lemma Uot.solzero {n} (p : Uot n) : ‖p.sol 0‖ ≤ p.e * p.q * p.R := by
  apply (pi_norm_le_iff_of_nonneg (mul_pos (mul_pos p.he p.qp) p.Rpos).le).mpr
  intro i
  have l : |Real.log (p.a i)| ≤ ‖fun j => Real.log (p.a j)‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun j => Real.log (p.a j)) i
  have h : |Real.log (p.a i) - Real.log (p.K 0 i)| ≤ p.R :=
    (abs_sub _ _).trans (add_le_add (l.trans (le_max_left _ _)) (p.logZero i))
  have e : p.e * p.t / (p.e + p.t) = p.e * p.q := by
    unfold Uot.q
    rw [add_comm p.t p.e]
    ring
  rw [Real.norm_eq_abs,Uot.sol,e,abs_mul,abs_of_pos (mul_pos p.he p.qp),mul_comm _ p.R]
  exact mul_le_mul_of_nonneg_right h (mul_pos p.he p.qp).le
lemma Uot.onebound {n} (p : Uot n) {u v : UotVec n} (ho : p.opt u v) :
    ‖u‖ ≤ p.q * ‖v‖ + p.e * p.q * p.R := by
  have l := p.contract v 0
  rw [sub_zero] at l
  rw [p.solFixed ho]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add l p.solzero)
theorem prove_claim_6 : claim_6 := by
  intro n p u v ho
  have l := p.onebound ho
  have r : ‖v‖ ≤ p.q * ‖u‖ + p.e * p.q * p.R :=
    (p.flip.onebound (p.flipo ho)).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left p.flipRle (mul_pos p.he p.qp).le))
  have h : max ‖u‖ ‖v‖ ≤ p.q * max ‖u‖ ‖v‖ + p.e * p.q * p.R :=
    max_le (l.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) p.qp.le) le_rfl))
      (r.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) p.qp.le) le_rfl))
  unfold Uot.q at h
  have ht := p.ht
  have he := p.he
  field_simp at h
  apply le_of_mul_le_mul_left _ he
  linarith only [h]

lemma Uot.stepCon {n} (p : Uot n) {u v : UotVec n} (ho : p.opt u v) (k : ℕ) :
    if k % 2 = 0 then ‖p.u (k+1)-u‖ ≤ p.q * ‖p.v k-v‖
    else ‖p.v (k+1)-v‖ ≤ p.q * ‖p.u k-u‖ := by
  split
  next he =>
    rw [(p.even he).1,p.solFixed ho]
    exact p.contract _ _
  next hd =>
    rw [(p.odd hd).2,p.flip.solFixed (p.flipo ho)]
    exact p.flip.contract _ _
lemma Uot.Lnext {n} (p : Uot n) (k : ℕ) : p.L (k+1) = p.q * p.L k := by
  unfold Uot.L
  rw [pow_succ]
  ring
lemma Uot.stepBound {n} (p : Uot n) {u v : UotVec n} (ho : p.opt u v) (k : ℕ) :
    if k % 2 = 0 then ‖p.v k - v‖ ≤ p.L k else ‖p.u k - u‖ ≤ p.L k := by
  induction k with
  | zero =>
    change (if (0:ℕ)%2=0 then ‖(0:UotVec n)-v‖ ≤ p.L 0 else ‖(0:UotVec n)-u‖ ≤ p.L 0)
    simpa [Uot.L] using (le_max_right ‖u‖ ‖v‖).trans (prove_claim_6 n p u v ho)
  | succ k ih =>
    have g := p.stepCon ho k
    rw [p.Lnext]
    by_cases hk : k % 2 = 0
    · rw [if_neg (by omega : (k+1)%2 ≠ 0)]
      rw [if_pos hk] at g ih
      exact g.trans (mul_le_mul_of_nonneg_left ih p.qp.le)
    · rw [if_pos (by omega : (k+1)%2 = 0)]
      rw [if_neg hk] at g ih
      exact g.trans (mul_le_mul_of_nonneg_left ih p.qp.le)
theorem prove_claim_1 : claim_1 := by
  intro n p u v ho k
  have h := p.stepBound ho k
  have g := p.stepCon ho k
  unfold Uot.D
  by_cases hk : k%2=0
  · rw [if_pos hk] at h g
    rw [(p.even hk).2]
    exact max_le (g.trans ((mul_le_of_le_one_left (norm_nonneg _) p.q1).trans h)) h
  · rw [if_neg hk] at h g
    rw [(p.odd hk).1]
    exact max_le h (g.trans ((mul_le_of_le_one_left (norm_nonneg _) p.q1).trans h))

def claim_24 : Prop :=
  ∀ n (p : Uot n) u v, p.opt u v → ∀ k : ℕ, k%2=0 →
  (0 < ‖p.u (k+1)-u‖ → (p.t+p.e)/p.t ≤ ‖p.v k-v‖/‖p.u (k+1)-u‖) ∧
  (0 < k → 0 < ‖p.v k-v‖ → (p.t+p.e)/p.t ≤ ‖p.u (k-1)-u‖/‖p.v k-v‖)
lemma Uot.ratio {n} (p : Uot n) {x y : ℝ} (h : y ≤ p.q*x) (hy : 0 < y) :
    (p.t+p.e)/p.t ≤ x / y := by
  have he := p.he
  have ht := p.ht
  unfold Uot.q at h
  field_simp at h ⊢
  linarith
theorem prove_claim_24 : claim_24 := by
  intro n p u v ho k hk
  constructor
  · have h := p.stepCon ho k
    rw [if_pos hk] at h
    exact p.ratio h
  · intro pk
    have h := p.stepCon ho (k-1)
    rw [if_neg (by omega : (k-1)%2 ≠ 0),Nat.sub_add_cancel pk] at h
    exact p.ratio h

noncomputable def Uot.mass {n} (p : Uot n) := (∑ i, p.a i) + ∑ j, p.b j
noncomputable def Uot.S {n} (p : Uot n) := p.mass / 2 + 1/2 + 1/(4 * Real.log n)
noncomputable def Uot.T {n} (p : Uot n) :=
  (p.mass / 2)*(Real.log (p.mass / 2) + 2 * Real.log n - 1) + Real.log n + 5/2
noncomputable def Uot.U {n} (p : Uot n) (ε : ℝ) :=
  max (max (p.S + p.T) (2*ε)) (max (4*ε*Real.log n/p.t) (4*ε*p.mass*Real.log n/p.t))
noncomputable def Uot.cut {n} (p : Uot n) (ε : ℝ) :=
  (p.t * p.U ε / ε + 1) *
   (Real.log (8*p.e*p.R) + Real.log (p.t*(p.t+1)) + 3*Real.log (p.U ε / ε))
noncomputable def Uot.x {n} (p : Uot n) (u v : UotVec n) := ∑ i, p.marg u v i
noncomputable def Uot.xk {n} (p : Uot n) (k : ℕ) := p.x (p.u k) (p.v k)

def claim_9 : Prop :=
  ∀ n (p : Uot n) u v, p.opt u v → ∀ ε, 0 < ε → p.e = ε / p.U ε →
  ∀ k : ℕ, 1 + p.cut ε ≤ (k:ℝ) →
  p.L (k-1) ≤ p.e^2/(8*(p.t+1)) ∧
  |p.xk k - p.x u v| ≤ 3/p.e * p.D u v k * min (p.x u v) (p.xk k) ∧
  p.xk k ≤ p.S
def readerConditionU : Prop :=
  ∀ n (p : Uot n) ε, 0 < ε → p.e = ε / p.U ε →
  p.e ≤ 1/2 ∧ p.e / p.t ≤ 1/(4*Real.log n * max 1 p.mass)
lemma Uot.lnpos {n} (p : Uot n) : 0 < Real.log n := Real.log_pos (by exact_mod_cast p.hn)
lemma Uot.masspos {n} (p : Uot n) : 0 < p.mass := by
  have hf : Finset.univ.Nonempty (α:=Fin n) :=
    ⟨⟨0,by have := p.hn;omega⟩,Finset.mem_univ _⟩
  exact add_pos (Finset.sum_pos (fun i _ => p.ha i) hf) (Finset.sum_pos (fun j _ => p.hb j) hf)
lemma Uot.upos {n} (p : Uot n) {ε} (hε : 0 < ε) : 0 < p.U ε :=
  (mul_pos zero_lt_two hε).trans_le ((le_max_right _ _).trans (le_max_left _ _))
theorem prove_readerConditionU : readerConditionU := by
  intro n p ε he h
  have ht := p.ht
  have hl := p.lnpos
  have hm := p.masspos
  have hu := p.upos he
  have b : 2*ε ≤ p.U ε := (le_max_right _ _).trans (le_max_left _ _)
  rw [h]
  constructor
  · exact (div_le_div_iff₀ hu zero_lt_two).mpr (by linarith)
  · rcases le_total 1 p.mass with l|l
    · rw [max_eq_right l]
      have v : 4*ε*p.mass*Real.log n/p.t ≤ p.U ε :=
        (le_max_right _ _).trans (le_max_right _ _)
      field_simp at v ⊢
      linarith only [v]
    · rw [max_eq_left l,mul_one]
      have v : 4*ε*Real.log n/p.t ≤ p.U ε :=
        (le_max_left _ _).trans (le_max_right _ _)
      field_simp at v ⊢
      linarith only [v]
lemma Uot.cutEq {n} (p : Uot n) {ε} (hε : 0 < ε) (h : p.e = ε / p.U ε) :
    p.cut ε = ((p.t+p.e)/p.e) * Real.log (p.t * p.R/(p.e^2/(8*(p.t+1)))) := by
  have ht := p.ht
  have he := p.he
  have hr := p.Rpos
  have hu := p.upos hε
  unfold Uot.cut
  congr 1
  · rw [h]
    field_simp
    <;> ring
  · have e1 : p.U ε/ε = 1/p.e := by rw [h];field_simp
    rw [e1]
    rw [Real.log_mul (by positivity) hr.ne',Real.log_mul (by norm_num) he.ne',
      Real.log_mul ht.ne' (by positivity), Real.log_div one_ne_zero he.ne',Real.log_one,
      Real.log_div (mul_pos ht hr).ne' (by positivity),Real.log_mul ht.ne' hr.ne',
      Real.log_div (pow_pos he 2).ne' (by positivity),Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    ring
lemma Uot.logq {n} (p : Uot n) : Real.log p.q ≤ -p.e/(p.t+p.e) := by
  have ht := p.ht
  have he := p.he
  exact (Real.log_le_sub_one_of_pos p.qp).trans_eq (by unfold Uot.q; field_simp; ring)
lemma Uot.decay {n} (p : Uot n) {m : ℕ} {z : ℝ} (hz : 0 < z)
    (h : (p.t+p.e)/p.e * Real.log (p.t*p.R/z) ≤ m) : p.L m ≤ z := by
  have ht := p.ht
  have he := p.he
  have hr := p.Rpos
  have hq := p.qp
  have v := mul_le_mul_of_nonneg_left p.logq (Nat.cast_nonneg (α:=ℝ) m)
  have h1 : Real.log (p.t*p.R/z) ≤ (m:ℝ)*(p.e/(p.t+p.e)) := by
    field_simp at h ⊢
    linarith
  unfold Uot.L
  apply (Real.log_le_log_iff (by positivity) hz).mp
  rw [Real.log_mul (by positivity) hr.ne', Real.log_mul ht.ne' (by positivity), Real.log_pow]
  rw [Real.log_div (by positivity) hz.ne',Real.log_mul ht.ne' hr.ne'] at h1
  rw [neg_div] at v
  linarith only [v,h1]

lemma Uot.logLB {n} (p : Uot n) : 1/2 ≤ Real.log n := by
  have h := Real.log_two_gt_d9
  exact (show (1:ℝ)/2 ≤ Real.log 2 by linarith).trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast p.hn))
lemma Uot.small {n} (p : Uot n) {ε} (hε : 0 < ε) (h : p.e = ε / p.U ε) :
    4 * p.e * Real.log n ≤ p.t ∧ 4 * p.e * Real.log n * p.mass ≤ p.t := by
  have he := p.he
  have ht := p.ht
  have hl := p.lnpos
  have hd := (prove_readerConditionU n p ε hε h).2
  have hm : (0:ℝ) < max 1 p.mass := zero_lt_one.trans_le (le_max_left _ _)
  rw [div_le_div_iff₀ ht (by positivity),one_mul] at hd
  constructor
  · have a := mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) p.mass)
      (show 0 ≤ p.e * (4 * Real.log n) by positivity)
    linarith only [a,hd]
  · have a := mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) p.mass)
      (show 0 ≤ p.e * (4 * Real.log n) by positivity)
    linarith only [a,hd]

lemma Uot.cutPos {n} (p : Uot n) {ε} (hε : 0 < ε) (h : p.e = ε / p.U ε) :
    0 < p.cut ε := by
  have ht := p.ht
  have he := p.he
  have h1 : p.e ≤ p.t := by
    nlinarith only [(p.small hε h).1,mul_le_mul_of_nonneg_left p.logLB he.le,he]
  have h2 : 1/2 ≤ p.R :=
    p.logLB.trans ((le_max_left _ _).trans
      (le_add_of_nonneg_left ((norm_nonneg _).trans (le_max_left _ _))))
  rw [p.cutEq hε h]
  apply mul_pos (by positivity)
  apply Real.log_pos
  rw [lt_div_iff₀ (by positivity),one_mul]
  have h3 : p.e^2 / (8*(p.t+1)) < p.t / 2 := by
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [pow_le_pow_left₀ he.le h1 2]
  exact h3.trans_le (by nlinarith only [mul_le_mul_of_nonneg_left h2 ht.le])
lemma uotExp3 {z : ℝ} (hz : 0 ≤ z) (h : z ≤ 1/8) : Real.exp (2*z) ≤ 1 + 3*z := by
  have t := Real.add_one_le_exp (-(2*z))
  rw [Real.exp_neg] at t
  have g : 1-2*z ≤ (Real.exp (2*z))⁻¹ := by linarith
  have f := (le_inv_comm₀ (by linarith : 0<1-2*z) (Real.exp_pos _)).mp g
  apply f.trans
  rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
  nlinarith

lemma Uot.massScale {n} (p : Uot n) (x y u v : UotVec n) (d : ℝ)
    (hd : 0 ≤ d/p.e) (h : d/p.e ≤ 1/8) (a : ‖x-u‖ ≤ d) (b : ‖y-v‖ ≤ d) :
    p.x x y ≤ (1+3*(d/p.e)) * p.x u v := by
  unfold Uot.x Uot.marg
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have ix := (norm_le_pi_norm (x-u) i).trans a
  have jy := (norm_le_pi_norm (y-v) j).trans b
  rw [Pi.sub_apply,Real.norm_eq_abs] at ix jy
  have q : x i + y j - p.c i j ≤ 2*d + (u i + v j - p.c i j) := by
    linarith only [(le_abs_self _).trans ix,(le_abs_self _).trans jy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (uotExp3 hd h) (Real.exp_pos _).le)
  unfold Uot.B
  rw [←Real.exp_add,←mul_div_assoc,←add_div]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right q p.he.le)

lemma Uot.abScale {n} (p : Uot n) (u v : UotVec n) (k : ℕ)
    (h : p.D u v k / p.e ≤ 1/8) :
    |p.xk k - p.x u v| ≤ 3/p.e * p.D u v k * min (p.x u v) (p.xk k) := by
  have a : ‖p.u k-u‖ ≤ p.D u v k := le_max_left _ _
  have b : ‖p.v k-v‖ ≤ p.D u v k := le_max_right _ _
  have hd := div_nonneg ((norm_nonneg _).trans a) p.he.le
  have l := p.massScale _ _ _ _ _ hd h a b
  rw [norm_sub_rev] at a b
  have r := p.massScale _ _ _ _ _ hd h a b
  unfold Uot.xk
  rw [show 3/p.e * p.D u v k = 3*(p.D u v k/p.e) by ring]
  rcases le_total (p.x u v) (p.x (p.u k) (p.v k)) with g|g
  · rw [abs_of_nonneg (sub_nonneg.mpr g),min_eq_left g]
    linarith only [l]
  · rw [abs_of_nonpos (sub_nonpos.mpr g),min_eq_right g]
    linarith only [r]

lemma Uot.massOpt {n} (p : Uot n) {u v : UotVec n} (ho : p.opt u v) :
    p.x u v = ∑ i, Real.exp (-u i/p.t) * p.a i := by
  rw [p.solFixed ho]
  simp only [Uot.x,p.solMarg]
lemma Uot.hOpt {n} (p : Uot n) {u v : UotVec n} (ho : p.opt u v) :
    p.h u v = (p.e + 2*p.t)*p.x u v := by
  have f := p.flip.massOpt (p.flipo ho)
  have e : p.flip.x v u = p.x u v := by
    simp only [Uot.x,Uot.marg,p.flipB];exact Finset.sum_comm
  rw [e] at f
  change p.x u v = ∑ j, Real.exp (-v j/p.t) * p.b j at f
  rw [Uot.h,←p.massOpt ho,←f]
  unfold Uot.x
  ring

lemma Uot.testX {n} (p : Uot n) :
    p.x (fun _ => -p.e*Real.log n) (fun _ => -p.e*Real.log n) ≤ 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) p.hn
  have he := p.he
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, ((n:ℝ)⁻¹ * (n:ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      unfold Uot.B
      rw [←Real.exp_log hn,Real.log_exp]
      rw [←Real.exp_neg,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ he]
      linarith only [p.hc i j]
    _ = 1 := by simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];field_simp
lemma Uot.optUB {n} (p : Uot n) {u v : UotVec n} (ho : p.opt u v) {ε}
    (hε : 0 < ε) (h : p.e = ε / p.U ε) :
    p.x u v ≤ p.mass/2 + 1/4 + 1/(8*Real.log n) := by
  have he := p.he
  have ht := p.ht
  have hl := p.lnpos
  have hm := p.masspos
  obtain ⟨sm,sm'⟩ := p.small hε h
  let a : UotVec n := fun _ => -p.e * Real.log n
  have c : p.h u v ≤ p.e + p.t * Real.exp (p.e*Real.log n/p.t) * p.mass := by
    refine (ho a a).trans ?_
    have e := mul_le_mul_of_nonneg_left p.testX he.le
    rw [mul_one,neg_mul] at e
    unfold Uot.h Uot.mass a
    simp only [neg_mul,neg_neg,←Finset.mul_sum]
    change p.e * p.x _ _ + _ + _ ≤ _
    linarith only [e]
  have et : Real.exp (p.e*Real.log n/p.t) ≤ 1 + 2*(p.e*Real.log n/p.t) := by
    let z := p.e*Real.log n/p.t
    have hz : z ≤ 1/4 := by unfold z;rw [div_le_div_iff₀ ht (by norm_num)];linarith
    have hz' : 0 ≤ z := by unfold z; positivity
    have t := Real.add_one_le_exp (-z)
    rw [Real.exp_neg] at t
    have g : 1-z ≤ (Real.exp z)⁻¹ := by linarith
    have f := (le_inv_comm₀ (by linarith : 0<1-z) (Real.exp_pos _)).mp g
    apply f.trans
    rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
    change 1 ≤ (1+2*z)*(1-z)
    nlinarith
  have l := c.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left et ht.le) hm.le) _)
  rw [p.hOpt ho] at l
  have e : p.t * (1 + 2 * (p.e * Real.log n / p.t)) = p.t + 2 * p.e * Real.log n := by
    field_simp
  rw [e] at l
  have x : 0 ≤ p.x u v := Finset.sum_nonneg (fun i _ => (p.mt _ _ i).le)
  have b : p.e ≤ 2 * p.t * (1/(8*Real.log n)) := by field_simp;linarith only [sm]
  apply le_of_mul_le_mul_left _ (mul_pos zero_lt_two ht)
  linarith only [mul_nonneg he.le x,b,l,sm']

lemma Uot.iterUB {n} (p : Uot n) {u v : UotVec n} (ho : p.opt u v) {ε}
    (hε : 0 < ε) (h : p.e = ε / p.U ε) (k : ℕ)
    (hd : p.D u v k / p.e ≤ p.e/(8*(p.t+1)))
    (h8 : p.D u v k / p.e ≤ 1/8) :
    p.xk k ≤ p.S := by
  have he := p.he
  have ht := p.ht
  have hl := p.lnpos
  have hm := p.masspos
  have hc := (prove_readerConditionU n p ε hε h).1
  have a : ‖p.u k-u‖ ≤ p.D u v k := le_max_left _ _
  have b : ‖p.v k-v‖ ≤ p.D u v k := le_max_right _ _
  have hn := div_nonneg ((norm_nonneg _).trans a) he.le
  have l := p.massScale _ _ _ _ _ hn h8 a b
  have z := mul_le_mul_of_nonneg_left (p.optUB ho hε h) (show 0 ≤ 1+3*(p.D u v k/p.e) by linarith)
  refine l.trans (z.trans ?_)
  have mt : 2*p.e*p.mass ≤ p.t := by
    have w := mul_le_mul_of_nonneg_right p.logLB (mul_pos he hm).le
    linarith only [w,(p.small hε h).2]
  have da : p.D u v k / p.e ≤ 1/16 := by
    refine hd.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have db : p.D u v k / p.e * p.mass ≤ 1/16 := by
    refine (mul_le_mul_of_nonneg_right hd hm.le).trans ?_
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have c : 1 / (4*Real.log n) = 2*(1/(8*Real.log n)) := by ring
  unfold Uot.S
  rw [c]
  have w : (0:ℝ) ≤ 1/(8*Real.log n) := by positivity
  linarith only [da,db,mul_le_mul_of_nonneg_right da w,w]

theorem prove_claim_9 : claim_9 := by
  intro n p u v ho ε hε h k hk
  have ht := p.ht
  have he := p.he
  have kp : 1 ≤ k := by
    have g : (1:ℝ) ≤ k := by linarith only [hk,p.cutPos hε h]
    exact_mod_cast g
  have c : p.cut ε ≤ ((k-1:ℕ):ℝ) := by rw [Nat.cast_sub kp,Nat.cast_one];linarith only [hk]
  rw [p.cutEq hε h] at c
  have dec := p.decay (m:=k-1) (z:=p.e^2/(8*(p.t+1))) (by positivity) c
  have d := prove_claim_1 n p u v ho (k-1)
  rw [Nat.sub_add_cancel kp] at d
  have hd : p.D u v k / p.e ≤ p.e/(8*(p.t+1)) :=
    (div_le_div_of_nonneg_right (d.trans dec) he.le).trans_eq (by field_simp)
  have h8 : p.D u v k / p.e ≤ 1/8 := by
    refine hd.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [(prove_readerConditionU n p ε hε h).1]
  exact ⟨dec,p.abScale _ _ _ h8,p.iterUB ho hε h k hd h8⟩




def Uot.dat {m} (p : Uot m) : UData m :=
  ⟨p.a,p.b,p.c,p.t,p.hn,p.ha,p.hb,p.hc,p.ht⟩
noncomputable def Uot.ref {m} (p : Uot m) (u : UotVec m) : UotVec m :=
  fun i => Real.exp (-u i/p.t) * p.a i
lemma Uot.rt {m} (p : Uot m) (u : UotVec m) (i : Fin m) :
    0 < p.ref u i := mul_pos (Real.exp_pos _) (p.ha i)
lemma Uot.klEq {m} (p : Uot m) (u x : UotVec m) (h : ∀ i, 0 ≤ x i) :
    p.t * UK x p.a = p.t * UK x (p.ref u) + p.t * ∑ i, p.a i -
      p.t * ∑ i, p.ref u i - ∑ i, u i * x i := by
  have t := p.ht
  unfold UK
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold Ukl
  rcases (h i).eq_or_lt with e|e
  · rw [←e];ring
  rw [Real.log_div e.ne' (p.ha _).ne', Real.log_div e.ne' (p.rt _ _).ne']
  unfold Uot.ref
  rw [Real.log_mul (Real.exp_pos _).ne' (p.ha _).ne',Real.log_exp]
  field_simp
  ring
lemma Uot.cellEq {m} (p : Uot m) (u v : UotVec m) (i j : Fin m) {x : ℝ} (hx : 0 ≤ x) :
    p.c i j * x + p.e * (x * (Real.log x-1)) = p.e * Ukl x (p.B u v i j) +
       u i * x + v j * x - p.e * p.B u v i j := by
  have e := p.he
  unfold Ukl Uot.B
  rcases hx.eq_or_lt with z|z
  · rw [←z];ring
  rw [Real.log_div z.ne' (Real.exp_pos _).ne',Real.log_exp]
  field_simp
  ring
lemma Uot.planEq {m} (p : Uot m) (u v : UotVec m) (X : UPlan m) (hx : Uok X) :
    Ucost p.dat X - p.e * UH X =
    p.e * (∑ i, ∑ j, Ukl (X i j) (p.B u v i j)) +
      (∑ i, u i * Urows X i) + (∑ j, v j * Ucols X j) - p.e*p.x u v := by
  unfold Ucost UH Urows Ucols Uot.x Uot.marg
  change (∑ i, ∑ j, p.c i j * X i j) - _ = _
  rw [mul_neg,sub_neg_eq_add]
  have eq : (∑ j, v j * ∑ i, X i j) = ∑ i, ∑ j, v j * X i j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  rw [eq]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    p.cellEq _ _ _ _ (hx i j)
lemma Uot.gap {m} (p : Uot m) (u v : UotVec m) (X : UPlan m) (hx : Uok X) :
    Ug p.dat p.e X + p.h u v = p.t*p.mass +
      p.e * (∑ i, ∑ j, Ukl (X i j) (p.B u v i j)) +
      p.t * UK (Urows X) (p.ref u) + p.t * UK (Ucols X) (p.flip.ref v) := by
  have a := p.klEq u (Urows X) (Urpos hx)
  have b := p.flip.klEq v (Ucols X) (Ucpos hx)
  change p.t * UK (Ucols X) p.b = p.t * UK (Ucols X) (p.flip.ref v) +
    p.t * ∑ i, p.b i - p.t * ∑ i, p.flip.ref v i - ∑ i, v i * Ucols X i at b
  have h : p.h u v = p.e * p.x u v + p.t * ∑ i, p.ref u i + p.t * ∑ i, p.flip.ref v i := rfl
  rw [h]
  unfold Ug Uf Uot.mass
  change Ucost p.dat X + p.t * UK (Urows X) p.a + p.t * UK (Ucols X) p.b - _ + _ = _
  linarith only [p.planEq u v X hx,a,b]
lemma Uot.weak {m} (p : Uot m) (u v : UotVec m) (X : UPlan m) (hx : Uok X) :
    p.t*p.mass ≤ Ug p.dat p.e X + p.h u v := by
  rw [p.gap u v X hx]
  refine le_trans (le_trans (le_add_of_nonneg_right ?_) (le_add_of_nonneg_right ?_)) (le_add_of_nonneg_right ?_)
  · exact mul_nonneg p.he.le (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Unn (hx i j) (Real.exp_pos _))
  · exact mul_nonneg p.ht.le (Finset.sum_nonneg fun i _ => Unn (Urpos hx i) (p.rt _ _))
  · exact mul_nonneg p.ht.le (Finset.sum_nonneg fun j _ => Unn (Ucpos hx j) (p.flip.rt _ _))
lemma Uot.gapB {m} (p : Uot m) (u v : UotVec m) :
    Ug p.dat p.e (p.B u v) + p.h u v = p.t*p.mass +
      p.t * UK (p.marg u v) (p.ref u) + p.t * UK (p.flip.marg v u) (p.flip.ref v) := by
  have c : Ucols (p.B u v) = p.flip.marg v u := by
    funext i
    simp only [Ucols,Uot.marg,p.flipB]
  have z : ∀ i j, Ukl (p.B u v i j) (p.B u v i j) = 0 := by
    intro i j
    simp [Ukl,Uot.B]
  rw [p.gap u v (p.B u v) (fun _ _ => (Real.exp_pos _).le),c]
  simp only [z,Finset.sum_const_zero,mul_zero,add_zero]
  rfl

lemma Uot.station {m} (p : Uot m) (v : UotVec m) :
    UK (p.marg (p.sol v) v) (p.ref (p.sol v)) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [show p.marg (p.sol v) v i = p.ref (p.sol v) i from p.solMarg v i]
  simp [Ukl,(p.rt (p.sol v) i).ne']
lemma Uot.hasOpt {m} (p : Uot m) : ∃ u v, p.opt u v := by
  let F := fun v => p.flip.sol (p.sol v)
  have hh : ContractingWith ⟨p.q,p.qp.le⟩ F := by
    constructor
    · change p.q < 1
      rw [Uot.q,div_lt_one (add_pos p.ht p.he)]
      exact lt_add_of_pos_right _ p.he
    · apply LipschitzWith.of_dist_le_mul
      intro v w
      rw [dist_eq_norm,dist_eq_norm]
      exact (p.flip.contract (p.sol v) (p.sol w)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) p.flip.q1).trans (p.contract v w))
  let v := ContractingWith.fixedPoint F hh
  have hv : p.flip.sol (p.sol v) = v := hh.fixedPoint_isFixedPt
  have eb : UK (p.flip.marg v (p.sol v)) (p.flip.ref v) = 0 := by
    have l := p.flip.station (p.sol v)
    rwa [hv] at l
  refine ⟨p.sol v,v,?_⟩
  intro x y
  have l := p.gapB (p.sol v) v
  rw [p.station,eb,mul_zero,add_zero,add_zero] at l
  have g := p.weak x y (p.B (p.sol v) v) (fun _ _ => (Real.exp_pos _).le)
  linarith only [l,g]

lemma uotResidual {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : d ≤ 1/2)
    (h : |Real.log (x/y)| ≤ d) : Ukl x y ≤ 3*d*x := by
  have a := (abs_le.mp h).1
  have b := (abs_le.mp h).2
  have g : 1 - d ≤ x/y := by
    linarith only [a,Real.log_le_sub_one_of_pos (div_pos hx hy)]
  rw [le_div_iff₀ hy] at g
  have t := mul_le_mul_of_nonneg_left g (show 0 ≤ 1 + 2*d by linarith [(abs_nonneg _).trans h])
  have s : 1 ≤ (1+2*d)*(1-d) := by nlinarith [(abs_nonneg _).trans h]
  have l : y ≤ (1+2*d)*x := by linarith only [mul_le_mul_of_nonneg_right s hy.le,t]
  unfold Ukl
  linarith only [l,mul_le_mul_of_nonneg_left b hx.le]
lemma Uot.residual {m} (p : Uot m) {u v : UotVec m} (ho : p.opt u v) (a b : UotVec m)
    {D : ℝ} (l : ‖a-u‖ ≤ D) (r : ‖b-v‖ ≤ D) (het : 2*p.e ≤ p.t)
    (hd : D ≤ p.e^2 / (8*(p.t+1))) (he2 : p.e ≤ 1/2) :
    p.t*UK (p.marg a b) (p.ref a) ≤ p.e*p.x a b := by
  have he := p.he
  have ht := p.ht
  have dn := (norm_nonneg _).trans l
  let d := 2*(D/p.e) + D/p.t
  have h1 : D/p.t ≤ (D/p.e)/2 := by
    field_simp
    nlinarith
  have hh : D / p.e ≤ p.e / (8*(p.t+1)) := by
    field_simp at hd ⊢
    linarith only [hd]
  have h2 : d ≤ 1/2 := by
    unfold d
    have g : p.e / (8*(p.t+1)) ≤ 1/8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith only [h1,hh,g]
  have h3 : p.t*(3*d) ≤ p.e := by
    have g : p.t*(D/p.e) ≤ p.e/8 := by
      refine (mul_le_mul_of_nonneg_left hh ht.le).trans ?_
      field_simp
      <;> nlinarith
    unfold d
    linarith only [mul_le_mul_of_nonneg_left h1 ht.le,g,he]
  unfold UK Uot.x
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh1 : |a i - u i| ≤ D := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (norm_le_pi_norm (a-u) i).trans l
  have q := p.logDist a b u v i
  have hl : |Real.log (p.marg a b i / p.ref a i)| ≤ d := by
    have hu := p.logEq ho i
    rw [Real.log_div (p.mt _ _ _).ne' (p.mt _ _ _).ne'] at q
    rw [Real.log_div (p.mt _ _ _).ne' (p.rt _ _).ne',Uot.ref,
        Real.log_mul (Real.exp_pos _).ne' (p.ha _).ne',Real.log_exp]
    have qr := abs_le.mp (q.trans (div_le_div_of_nonneg_right r he.le))
    have le := abs_le.mp hh1
    have et := div_le_div_of_nonneg_right le.2 he.le
    have ew := div_le_div_of_nonneg_right le.1 he.le
    have tt := div_le_div_of_nonneg_right le.2 ht.le
    have tw := div_le_div_of_nonneg_right le.1 ht.le
    simp only [sub_div,neg_div] at qr et ew tt tw ⊢
    unfold d
    exact abs_le.mpr ⟨by linarith only [qr.1,ew,tw,hu],by linarith only [qr.2,et,tt,hu]⟩
  have res := uotResidual (p.mt a b i) (p.rt a i) h2 hl
  refine (mul_le_mul_of_nonneg_left res ht.le).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (p.mt _ _ _).le

lemma Uot.gapStep {m} (p : Uot m) (ε : ℝ) (hε : 0 < ε) (h : p.e = ε / p.U ε)
    (k : ℕ) (hk : 1 + p.cut ε ≤ (k:ℝ)) {Y : UPlan m} (hY : Uok Y) :
    Ug p.dat p.e (p.B (p.u k) (p.v k)) - Ug p.dat p.e Y ≤ p.e*p.S ∧ p.xk k ≤ p.S := by
  obtain ⟨u,v,ho⟩ := p.hasOpt
  obtain ⟨hl,_,hs⟩ := prove_claim_9 m p u v ho ε hε h k hk
  have kp : 1 ≤ k := by
    have g : (1:ℝ) ≤ k := by linarith only [hk,p.cutPos hε h]
    exact_mod_cast g
  have hh := (prove_readerConditionU m p ε hε h).1
  have het : 2*p.e ≤ p.t := by
    nlinarith only [mul_le_mul_of_nonneg_left p.logLB p.he.le,(p.small hε h).1]
  have hd := prove_claim_1 m p u v ho (k-1)
  rw [Nat.sub_add_cancel kp] at hd
  have a := (le_max_left _ _).trans hd
  have b := (le_max_right _ _).trans hd
  have g := p.gapB (p.u k) (p.v k)
  have low := p.weak (p.u k) (p.v k) Y hY
  have hi := mul_le_mul_of_nonneg_left hs p.he.le
  unfold Uot.xk at hi
  refine ⟨?_,hs⟩
  by_cases ev : (k-1)%2 = 0
  · have s := p.even ev
    rw [Nat.sub_add_cancel kp] at s
    have z : UK (p.marg (p.u k) (p.v k)) (p.ref (p.u k)) = 0 := by
      rw [s.1,s.2]
      exact p.station _
    have f := p.flip.residual (p.flipo ho) (p.v k) (p.u k) b a het hl hh
    have e : p.flip.x (p.v k) (p.u k) = p.x (p.u k) (p.v k) := by
      simp only [Uot.x,Uot.marg,p.flipB];exact Finset.sum_comm
    rw [e] at f
    change p.t * UK _ _ ≤ p.e * _ at f
    rw [z,mul_zero,add_zero] at g
    linarith only [g,low,hi,f]
  · have s := p.odd ev
    rw [Nat.sub_add_cancel kp] at s
    have z : UK (p.flip.marg (p.v k) (p.u k)) (p.flip.ref (p.v k)) = 0 := by
      rw [s.2,s.1]
      exact p.flip.station _
    have f := p.residual ho (p.u k) (p.v k) a b het hl hh
    rw [z,mul_zero,add_zero] at g
    linarith only [g,low,hi,f]

lemma uotEntropyHelper {x a : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (h : x ≤ a) :
    x * Real.log x - x ≤ a * Real.log a - a + 1 := by
  have nn : 0 ≤ a * Real.log a - a + 1 := by
    simpa [Ukl] using Unn ha.le zero_lt_one
  rcases hx.eq_or_lt with rfl|px
  · simpa using nn
  have g := mul_le_mul_of_nonneg_left (Real.log_le_log px h) px.le
  rcases le_total (Real.log a) 1 with l|l
  · linarith only [g,nn,mul_le_mul_of_nonneg_left l px.le]
  · linarith only [g,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr l)]
lemma Uot.entropy {m} (p : Uot m) {Y X : UPlan m} (hY : Umin (Uf p.dat) Y) (hX : Uok X)
    (hs : Utot X ≤ p.S) : UH X - UH Y ≤ p.T := by
  have hl := p.lnpos
  have hm := p.masspos
  have l := (prove_claim_17 m p.hn Y hY.1).1
  have r := (prove_claim_17 m p.hn X hX).2
  have ha : Utot Y ≤ p.mass/2 := by
    have f := (prove_claim_7 m p.dat p.e p.he).2 Y hY
    change Uf p.dat Y + 2*p.t*Utot Y = p.t*p.mass at f
    apply le_of_mul_le_mul_left _ p.ht
    linarith only [f,Ufpos p.dat hY.1]
  have b := uotEntropyHelper (half_pos hm) (Utpos hY.1) ha
  have q : 0 ≤ Utot X * Real.log (Utot X) - Utot X + 1 := by
    simpa [Ukl] using Unn (Utpos hX) zero_lt_one
  have g := mul_le_mul_of_nonneg_right hs hl.le
  unfold Uot.S at g
  have e : 1/(4*Real.log m)*Real.log m = 1/4 := by field_simp
  unfold Uot.T
  linarith only [l,r,q,g,e,b]

lemma Uot.norm_eq {m} (P : UData m) (x : UVec m) : Unorm P x = ‖x‖ := by
  haveI : Nonempty (Fin m) := ⟨⟨0,by have := P.size;omega⟩⟩
  apply le_antisymm
  · unfold Unorm
    refine Finset.sup'_le _ _ ?_
    intro i _
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  · obtain ⟨j⟩ := ‹Nonempty (Fin m)›
    have l : 0 ≤ Unorm P x := (abs_nonneg _).trans (Finset.le_sup' (f := fun i => |x i|) (Finset.mem_univ j))
    apply (pi_norm_le_iff_of_nonneg l).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact Finset.le_sup' (f := fun j => |x j|) (Finset.mem_univ i)
lemma Uot.matnorm_eq {m} (P : UData m) : UC P = ‖P.cost‖ := by
  haveI : Nonempty (Fin m) := ⟨⟨0,by have := P.size;omega⟩⟩
  simp only [UC,Uot.norm_eq]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      simpa only [norm_norm] using norm_le_pi_norm P.cost i
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      simpa only [norm_norm] using norm_le_pi_norm (fun j => ‖P.cost j‖) i
lemma Uot.cutBridge {m} (p : Uot m) (ε : ℝ) (h : p.e = ε / p.U ε) : Uk p.dat ε = p.cut ε := by
  have l : Ur p.dat p.e = p.R := by
    simp only [Ur,Uot.norm_eq,Uot.matnorm_eq,Uot.dat,Uot.R,div_eq_mul_inv,mul_comm,mul_one,one_mul]
  unfold Uk
  dsimp only
  rw [show ε / Uu p.dat ε = p.e from h.symm,l]
  rfl
lemma Uot.bBridge {m} (p : Uot m) (u v : UotVec m) : UB p.dat p.e u v = p.B u v := by
  funext i j
  unfold UB Uot.B
  rw [←Real.exp_add,←Real.exp_add]
  congr 1
  change u i/p.e + -p.c i j/p.e + v j/p.e = _
  ring
lemma Uot.iterBridge {m} (p : Uot m) (k : ℕ) : Uiter p.dat p.e k = p.iter k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Uiter,ih,Uot.iter,Unext,p.bBridge]
    have l : Ucols (p.B (p.iter k).1 (p.iter k).2) =
        p.flip.marg (p.iter k).2 (p.iter k).1 := by
      funext j
      simp only [Ucols,Uot.marg,p.flipB]
    simp only [l]
    rfl
lemma Uot.xBridge {m} (p : Uot m) (k : ℕ) : UX p.dat p.e k = p.B (p.u k) (p.v k) := by
  rw [UX,p.iterBridge,p.bBridge];rfl
theorem prove_claim_18 : claim_18 := by
  intro m P ε hε k hk Y hY
  let p : Uot m := ⟨P.a,P.b,P.cost,P.τ,ε/Uu P ε,P.size,P.pa,P.pb,P.pc,P.pt,div_pos hε (Uupos P hε)⟩
  have h : p.e = ε / p.U ε := rfl
  change 1 + Uk p.dat ε ≤ k at hk
  rw [p.cutBridge ε h] at hk
  change Umin (Uf p.dat) Y at hY
  obtain ⟨g,s⟩ := p.gapStep ε hε h k hk hY.1
  have b : Uok (p.B (p.u k) (p.v k)) := fun i j => (Real.exp_pos _).le
  have c := p.entropy hY b s
  change Uf p.dat (UX p.dat p.e k) - Uf p.dat Y ≤ p.e*p.S + p.e*p.T ∧ p.e*p.S + p.e*p.T ≤ ε
  rw [p.xBridge]
  constructor
  · unfold Ug at g
    linarith only [g,mul_le_mul_of_nonneg_left c p.he.le]
  · rw [←mul_add,h]
    have v : p.S + p.T ≤ p.U ε := (le_max_left _ _).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left v (div_pos hε (p.upos hε)).le).trans_eq
      (div_mul_cancel₀ _ (p.upos hε).ne')


noncomputable def Usynth (ε : ℝ) :=
  let s := (2+4:ℝ)/2 + 1/2 + 1/(4 * Real.log 100)
  let t := ((2+4:ℝ)/2) * (Real.log ((2+4)/2) + 2 * Real.log 100 - 1) + Real.log 100 + 5/2
  ε / max (max (s+t) (2*ε)) (max (4*ε*Real.log 100/5) (4*ε*(2+4)*Real.log 100/5))
lemma UsynthEq (P : UData 100) (ha : (∑ i, P.a i) = 2) (hb : (∑ i, P.b i) = 4)
    (ht : P.τ = 5) (ε : ℝ) : Usynth ε = ε/Uu P ε := by
  simp only [Usynth,Uu,Us,Ut,UMass,ha,hb,ht,Nat.cast_ofNat]
def claim_27 : Prop :=
  Usynth 1 = (37/10)/100 ∧ Usynth (1/10000) = (37/10)/1000000
lemma UsynthEstimate (ε : ℝ) (e : 0 < ε) : Usynth ε < ε * (365/10000) := by
  have g : (4:ℝ) < Real.log 100 := by
    have z := Real.log_le_log (by positivity : (0:ℝ)<2^6) (by norm_num : (2:ℝ)^6 ≤ 100)
    rw [Real.log_pow] at z
    norm_num at z
    linarith [Real.log_two_gt_d9]
  have a : 0 < Real.log ((2+4)/2) := Real.log_pos (by norm_num)
  have p : 0 < Real.log 100 := by linarith
  have b : 0 < 1/(4*Real.log 100) := by positivity
  let s := (2+4:ℝ)/2 + 1/2 + 1/(4 * Real.log 100)
  let t := ((2+4:ℝ)/2) * (Real.log ((2+4)/2) + 2 * Real.log 100 - 1) + Real.log 100 + 5/2
  let U := max (max (s+t) (2*ε)) (max (4*ε*Real.log 100/5) (4*ε*(2+4)*Real.log 100/5))
  have d : 30 < U := lt_of_lt_of_le (show 30 < s+t by unfold s t; linarith only [a,g,b])
    ((le_max_left ..).trans (le_max_left ..))
  change ε/U < _
  rw [div_lt_iff₀ (by linarith : 0 < U)]
  linarith only [e,mul_lt_mul_of_pos_left d e]
lemma UsynthBoth : Usynth 1 < 365/10000 ∧ Usynth (1/10000) < 365/100000000 := by
  constructor
  · linarith [UsynthEstimate 1 zero_lt_one]
  · linarith [UsynthEstimate (1/10000) (by norm_num)]
theorem refute_claim_27 : ¬ claim_27 := by
  rintro ⟨h,_⟩
  linarith [UsynthBoth.1]

end Audit.A2710
