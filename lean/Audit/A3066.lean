import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A3066

open MeasureTheory

abbrev Score := Set.Icc (0 : ℝ) 1
def valS (p : Score) : ℝ := p.val
def testS (f : Score → ℝ) : Prop := Measurable f ∧ ∀ p, |f p| ≤ 1

structure Law where
  m : Measure Score
  y : Measure Score
  sub : y ≤ m
  prob : IsProbabilityMeasure m
  u : ℝ
  pos : 0 < u
  lt : u < 1
  base : (∫ _ : Score, (1 : ℝ) ∂y) = u
  gap : ℝ
  upper : ∀ f, testS f → (∫ p, f p ∂y) - (∫ p, valS p * f p ∂m) ≤ gap
  attain : ∃ f, testS f ∧ (∫ p, f p ∂y) - (∫ p, valS p * f p ∂m) = gap

noncomputable def avg (h : Law) := ∫ p, valS p ∂h.m
noncomputable def secondS (h : Law) := ∫ p, valS p * valS p ∂h.m
noncomputable def hit (h : Law) := ∫ p, valS p ∂h.y
noncomputable def fp (h : Law) := (avg h - hit h) / (1 - h.u)
noncomputable def fnr (h : Law) := (h.u - hit h) / h.u
structure Price where
  a : ℝ
  b : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  nz : 0 < a ∨ 0 < b

noncomputable def cost (c : Price) (h : Law) := c.a * fp h + c.b * fnr h

theorem scoreTest : testS valS :=
  ⟨measurable_subtype_coe, fun p => by
    change |p.val| ≤ 1
    rw [abs_of_nonneg p.property.1]
    exact p.property.2⟩

theorem dual (h : Law) (f : Score → ℝ) (hf : testS f) :
    |(∫ p, f p ∂h.y) - (∫ p, valS p * f p ∂h.m)| ≤ h.gap := by
  have t := h.upper (fun p => -f p) ⟨hf.1.neg, fun p => by simpa using hf.2 p⟩
  simp only [mul_neg, integral_neg] at t
  exact abs_le.mpr ⟨by linarith, h.upper f hf⟩

theorem balance (h : Law) : |h.u - avg h| ≤ h.gap := by
  have t := dual h (fun _ => 1) ⟨measurable_const, fun _ => by norm_num⟩
  simpa only [mul_one, h.base, avg] using t

theorem zeroGap (h : Law) (e : h.gap = 0) : avg h = h.u ∧ hit h = secondS h := by
  have a := balance h
  have b := dual h valS scoreTest
  rw [e, abs_nonpos_iff, sub_eq_zero] at a b
  exact ⟨a.symm, b⟩

def claim_2 : Prop := ∀ (h : Law) (d : ℝ), h.gap ≤ d →
  |h.u * fnr h - (1-h.u) * fp h| ≤ 2*d

theorem prove_claim_2 : claim_2 := by
  intro h d hd
  have t := balance h
  unfold fnr fp
  rw [mul_div_cancel₀ _ h.pos.ne', mul_div_cancel₀ _ (sub_pos.mpr h.lt).ne',
    sub_sub_sub_cancel_right]
  linarith [abs_nonneg (h.u - avg h)]

def claim_3 : Prop := ∀ h : Law, h.gap = 0 →
  fp h = 1/(1-h.u) * (avg h - secondS h) ∧ fnr h = 1/h.u * (avg h - secondS h)

theorem prove_claim_3 : claim_3 := by
  intro h e
  obtain ⟨a,b⟩ := zeroGap h e
  unfold fp fnr
  rw [a,b]
  constructor <;> ring

def claim_4 : Prop := ∀ h : Law, h.gap = 0 → fnr h = (1-h.u)/h.u * fp h

theorem prove_claim_4 : claim_4 := by
  intro h e
  obtain ⟨a,b⟩ := prove_claim_3 h e
  rw [a,b]
  have u := h.pos
  have v := sub_pos.mpr h.lt
  field_simp

noncomputable def fixedS (u : ℝ) (l : 0 < u) (r : u < 1) (p : Score) : Law where
  m := Measure.dirac p
  y := ENNReal.ofReal u • Measure.dirac p
  sub := by
    intro s
    rw [smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr r.le)
  prob := inferInstance
  u := u
  pos := l
  lt := r
  base := by simp [ENNReal.toReal_ofReal l.le]
  gap := |u - valS p|
  upper := by
    intro f hf
    simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal l.le, smul_eq_mul]
    rw [← sub_mul]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hf.2 p))
  attain := by
    rcases le_total (valS p) u with t|t
    · refine ⟨fun _ => 1, ⟨measurable_const, fun _ => by norm_num⟩, ?_⟩
      simp [ENNReal.toReal_ofReal l.le, abs_of_nonneg (sub_nonneg.mpr t)]
    · refine ⟨fun _ => -1, ⟨measurable_const, fun _ => by norm_num⟩, ?_⟩
      simp [ENNReal.toReal_ofReal l.le, abs_of_nonpos (sub_nonpos.mpr t)]; ring

noncomputable def trivialS (h : Law) := fixedS h.u h.pos h.lt ⟨h.u,h.pos.le,h.lt.le⟩

theorem fixedRates (u : ℝ) (l : 0 < u) (r : u < 1) (p : Score) :
    fp (fixedS u l r p) = p.val ∧ fnr (fixedS u l r p) = 1-p.val := by
  simp only [fp, fnr, avg, hit, fixedS, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal l.le, smul_eq_mul, valS]
  have t := sub_pos.mpr r
  constructor <;> field_simp

theorem trivialRates (h : Law) :
    fp (trivialS h) = h.u ∧ fnr (trivialS h) = 1-h.u :=
  fixedRates _ h.pos h.lt _

theorem trivialGap (h : Law) : (trivialS h).gap = 0 := by
  change |h.u - h.u| = 0
  simp

theorem varianceS (h : Law) : avg h * avg h ≤ secondS h := by
  let _ := h.prob
  have i : Integrable valS h.m :=
    Integrable.of_bound scoreTest.1.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact scoreTest.2 p)
  have j : Integrable (fun p => valS p * valS p) h.m :=
    Integrable.of_bound (scoreTest.1.mul scoreTest.1).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (scoreTest.2 p)).trans (scoreTest.2 p))
  have t := integral_mono ((i.const_mul (2 * avg h)).sub
    (integrable_const (avg h * avg h))) j (fun p => by
      change 2 * avg h * valS p - avg h * avg h ≤ valS p * valS p
      nlinarith [sq_nonneg (valS p - avg h)])
  simp only [Pi.sub_apply, integral_sub (i.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at t
  change 2 * avg h * avg h - avg h * avg h ≤ secondS h at t
  linarith

def claim_5 : Prop := ∀ (h : Law) (c : Price), (trivialS h).gap = 0 ∧
  (h.gap = 0 → cost c h ≤ cost c (trivialS h))

theorem prove_claim_5 : claim_5 := by
  intro h c
  refine ⟨trivialGap h, fun e => ?_⟩
  obtain ⟨a,b⟩ := zeroGap h e
  have t := varianceS h
  rw [a] at t
  unfold cost
  rw [(trivialRates h).1,(trivialRates h).2]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ c.ha
    unfold fp
    rw [a,b,div_le_iff₀ (sub_pos.mpr h.lt)]
    nlinarith
  · apply mul_le_mul_of_nonneg_left _ c.hb
    unfold fnr
    rw [b,div_le_iff₀ h.pos]
    nlinarith

def mixS (h k : Law) (a : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ 1 ∧ k.u = h.u ∧
  ∀ f, testS f →
    (∫ p, f p ∂k.m) = (1-a)*(∫ p, f p ∂h.m) + a*f ⟨h.u,h.pos.le,h.lt.le⟩ ∧
    (∫ p, f p ∂k.y) = (1-a)*(∫ p, f p ∂h.y) + a*h.u*f ⟨h.u,h.pos.le,h.lt.le⟩

def claim_6 : Prop := ∀ (h k : Law) (a : ℝ) (c : Price), mixS h k a →
  cost c k = (1-a)*cost c h + a*cost c (trivialS h)

theorem prove_claim_6 : claim_6 := by
  intro h k a c m
  obtain ⟨x,y⟩ := m.2.2.2 valS scoreTest
  change avg k = (1-a)*avg h + a*h.u at x
  change hit k = (1-a)*hit h + a*h.u*h.u at y
  have p : fp k = (1-a)*fp h + a*h.u := by
    unfold fp
    rw [x,y,m.2.2.1]
    have v := sub_pos.mpr h.lt
    field_simp
    ring
  have n : fnr k = (1-a)*fnr h + a*(1-h.u) := by
    unfold fnr
    rw [y,m.2.2.1]
    have v := h.pos
    field_simp
    ring
  unfold cost
  rw [p,n,(trivialRates h).1,(trivialRates h).2]
  ring

def claim_7 : Prop := ∀ (h k : Law) (c : Price) (d : ℝ), h.u = k.u → h.gap = d →
  fp k < fp h - 4*d/(1-h.u) ∨ fnr k < fnr h - 4*d/h.u →
  cost c k < cost c h ∨ h.gap > d

theorem exampleS (u p : ℝ) (l : 0 < u) (r : u < 1) (a : 0 ≤ p) (b : p ≤ 1) :
    ∃ h : Law, h.u = u ∧ h.gap = |u-p| ∧ fp h = p ∧ fnr h = 1-p :=
  ⟨fixedS u l r ⟨p,a,b⟩, rfl, rfl, fixedRates u l r ⟨p,a,b⟩⟩

theorem refute_claim_7 : ¬ claim_7 := by
  intro H
  obtain ⟨h,u,e,x,y⟩ := exampleS (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨k,v,_,w,z⟩ := exampleS (1/2) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
  let c : Price := ⟨1,1,by norm_num,by norm_num,Or.inl (by norm_num)⟩
  norm_num at e
  have t := H h k c 0 (u.trans v.symm) e
  unfold cost at t
  rw [e,u,x,y,w,z] at t
  norm_num [c] at t

def orderedS (h k : Law) := fp h ≤ fp k ∧ fnr h ≤ fnr k

def claim_8 : Prop := ∀ (h k : Law) (c : Price), h.u = k.u → h.gap = 0 → k.gap = 0 →
  cost c h ≤ cost c k → orderedS h k ∧
  (fp h = fp k ∨ fnr h = fnr k → cost c h = cost c k)

theorem prove_claim_8 : claim_8 := by
  intro h k c u e f t
  let r := (1-k.u)/k.u
  have rp : 0 < r := div_pos (sub_pos.mpr k.lt) k.pos
  have a := prove_claim_4 h e
  rw [u] at a
  have b := prove_claim_4 k f
  have cp : 0 < c.a + c.b*r := by
    rcases c.nz with l|l
    · exact add_pos_of_pos_of_nonneg l (mul_nonneg c.hb rp.le)
    · exact add_pos_of_nonneg_of_pos c.ha (mul_pos l rp)
  have s : fp h ≤ fp k := by
    apply le_of_mul_le_mul_left _ cp
    unfold cost at t
    rw [a,b] at t
    dsimp [r]
    linarith
  refine ⟨⟨s, by rw [a,b]; exact mul_le_mul_of_nonneg_left s rp.le⟩, ?_⟩
  rw [a,b]
  intro eq
  have z : fp h = fp k := eq.elim id (fun m => mul_left_cancel₀ rp.ne' m)
  unfold cost
  rw [a,b,z]

def claim_9 : Prop := ∀ (h k : Law) (a : ℝ), mixS h k a → k.gap ≤ (1-a)*h.gap

theorem prove_claim_9 : claim_9 := by
  intro h k a m
  obtain ⟨f,hf,e⟩ := k.attain
  have g : testS (fun p => valS p * f p) := by
    refine ⟨scoreTest.1.mul hf.1, fun p => ?_⟩
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf.2 p)).trans (scoreTest.2 p)
  rw [← e, (m.2.2.2 f hf).2, (m.2.2.2 _ g).1]
  have t := mul_le_mul_of_nonneg_left (h.upper f hf) (sub_nonneg.mpr m.2.1)
  simp only [valS] at t ⊢
  linarith

def bestS (S : Set Law) (c : Price) (h : Law) :=
  h ∈ S ∧ h.gap = 0 ∧ ∀ k ∈ S, k.u = h.u → k.gap = 0 → cost c h ≤ cost c k

def claim_10 : Prop := ∀ (S T : Set Law) (c d : Price) (h j k : Law) (a : ℝ),
  h.u ≠ j.u → bestS S c h → bestS T d j →
  cost d j ≤ cost c h → cost c h ≤ cost d (trivialS j) →
  cost d (trivialS j) ≠ cost d j →
  a = (cost c h - cost d j)/(cost d (trivialS j) - cost d j) →
  mixS j k a →
  h.gap = 0 ∧ k.gap = 0 ∧ cost c h = cost d k ∧
  ∀ x ∈ S, ∀ y ∈ T, x.u = h.u → y.u = j.u → x.gap = 0 → y.gap = 0 →
    cost c x = cost d y → orderedS h x ∧ orderedS k y

theorem prove_claim_10 : claim_10 := by
  intro S T c d h j k a _ H J _ _ nz ratio m
  have g := prove_claim_9 j k a m
  rw [J.2.1,mul_zero] at g
  have e := le_antisymm g ((abs_nonneg _).trans (balance k))
  have eq : cost c h = cost d k := by
    rw [prove_claim_6 j k a d m]
    have z := (eq_div_iff (sub_ne_zero.mpr nz)).mp ratio
    linarith
  refine ⟨H.2.1,e,eq,?_⟩
  intro x hx y _ ux uy ex ey xy
  have t := H.2.2 x hx ux ex
  exact ⟨(prove_claim_8 h x c ux.symm H.2.1 ex t).1,
    (prove_claim_8 k y d (m.2.2.1.trans uy.symm) e ey (by rw [← eq,← xy]; exact t)).1⟩

structure PairS where
  left : Price
  right : Price

def equalS (c : PairS) (h k : Law) := cost c.left h = cost c.right k
def distinctS (c d : PairS) (h k : Law) :=
  ¬ ∀ x y : Law, x.u = h.u → y.u = k.u → (equalS c x y ↔ equalS d x y)
def perfectS (h : Law) := fp h = 0 ∧ fnr h = 0

def claim_1 : Prop := ∀ (h k : Law) (c d : PairS), h.gap = 0 → k.gap = 0 →
  equalS c h k → h.u ≠ k.u → distinctS c d h k → equalS d h k →
  perfectS h ∧ perfectS k

noncomputable def pA : PairS :=
  ⟨⟨2,0,by norm_num,by norm_num,Or.inl (by norm_num)⟩,
   ⟨1,0,by norm_num,by norm_num,Or.inl (by norm_num)⟩⟩
noncomputable def pB : PairS :=
  ⟨⟨0,1,by norm_num,by norm_num,Or.inr (by norm_num)⟩,
   ⟨0,2,by norm_num,by norm_num,Or.inr (by norm_num)⟩⟩

theorem diffS (h k : Law) : distinctS pA pB h k := by
  intro H
  obtain ⟨x,u,_,a,b⟩ := exampleS h.u 0 h.pos h.lt le_rfl (by norm_num)
  obtain ⟨y,v,_,c,d⟩ := exampleS k.u 0 k.pos k.lt le_rfl (by norm_num)
  have t := H x y u v
  unfold equalS cost at t
  rw [a,b,c,d] at t
  norm_num [pA,pB] at t

theorem factsS : ∃ h k : Law, h.u = 1/3 ∧ k.u = 2/3 ∧ h.gap = 0 ∧ k.gap = 0 ∧
    h.u ≠ k.u ∧ equalS pA h k ∧ equalS pB h k ∧ fp h = 1/3 := by
  obtain ⟨h,u,e,x,y⟩ := exampleS (1/3) (1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨k,v,f,w,z⟩ := exampleS (2/3) (2/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h,k,u,v,by simpa using e,by simpa using f,by rw [u,v]; norm_num,?_,?_,x⟩ <;>
    unfold equalS cost <;> rw [x,y,w,z] <;> norm_num [pA,pB]

theorem refute_claim_1 : ¬ claim_1 := by
  intro H
  obtain ⟨h,k,_,_,a,b,u,c,d,f⟩ := factsS
  have t := (H h k pA pB a b c u (diffS h k) d).1.1
  linarith

def entryS (D : ℕ) (M x : ℝ) : Prop := x ≤ M ∧ ∃ z : ℤ, x * D = z

def matrixS (D : ℕ) (M : ℝ) (h k : Law) (c d : PairS) : Prop :=
  entryS D M 0 ∧ entryS D M 1 ∧
  entryS D M (-(h.u/(1-h.u))) ∧ entryS D M (-(k.u/(1-k.u))) ∧
  entryS D M c.left.a ∧ entryS D M c.left.b ∧
  entryS D M (-c.right.a) ∧ entryS D M (-c.right.b) ∧
  entryS D M d.left.a ∧ entryS D M d.left.b ∧
  entryS D M (-d.right.a) ∧ entryS D M (-d.right.b)

def nearS (c : PairS) (h k : Law) (e : ℝ) :=
  |cost c.left h - cost c.right k| ≤ e

def claim_11 : Prop := ∀ (D : ℕ) (M : ℝ), 0 < D → ∃ L : ℝ,
  ∀ (h k : Law) (c d : PairS) (b e : ℝ), h.u ≠ k.u →
    h.gap ≤ b → k.gap ≤ b → distinctS c d h k →
    nearS c h k e → nearS d h k e → matrixS D M h k c d →
    let B := L * max (max (2*b/(1-h.u)) (2*b/(1-k.u))) e
    fp h ≤ B ∧ fnr h ≤ B ∧ fp k ≤ B ∧ fnr k ≤ B

theorem matExample (h k : Law) (x : h.u = 1/3) (y : k.u = 2/3) : matrixS 2 2 h k pA pB := by
  unfold matrixS
  refine ⟨⟨?_,0,?_⟩,⟨?_,2,?_⟩,⟨?_,-1,?_⟩,⟨?_,-4,?_⟩,
    ⟨?_,4,?_⟩,⟨?_,0,?_⟩,⟨?_,-2,?_⟩,⟨?_,0,?_⟩,
    ⟨?_,0,?_⟩,⟨?_,2,?_⟩,⟨?_,0,?_⟩,⟨?_,-4,?_⟩⟩ <;>
    norm_num [x,y,pA,pB]

theorem refute_claim_11 : ¬ claim_11 := by
  intro H
  obtain ⟨L,l⟩ := H 2 2 (by norm_num)
  obtain ⟨h,k,x,y,a,b,u,c,d,f⟩ := factsS
  unfold equalS at c d
  have t := (l h k pA pB 0 0 u a.le b.le (diffS h k)
    (by simp [nearS,c]) (by simp [nearS,d]) (matExample h k x y)).1
  norm_num [f] at t

def claim_12 : Prop := ∀ (S T : Set Law) (c d : Price) (h j : Law),
  h.u ≠ j.u → bestS S c h → bestS T d j → cost d j ≤ cost c h →
  (∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∃ k ∈ T, mixS j k a) →
  ((∃ x ∈ S, ∃ y ∈ T, x.u = h.u ∧ y.u = j.u ∧ x.gap = 0 ∧ y.gap = 0 ∧
    cost c x = cost d y) ↔ cost c h ≤ cost d (trivialS j))

theorem prove_claim_12 : claim_12 := by
  intro S T c d h j ne H J low mix
  constructor
  · rintro ⟨x,hx,y,_,ux,uy,ex,ey,eq⟩
    have t := (prove_claim_5 y d).2 ey
    have a := H.2.2 x hx ux ex
    rw [eq] at a
    apply a.trans
    apply t.trans
    unfold cost
    rw [(trivialRates y).1,(trivialRates y).2,(trivialRates j).1,(trivialRates j).2,uy]
  · intro high
    rcases (low.trans high).eq_or_lt with z|z
    · exact ⟨h,H.1,j,J.1,rfl,rfl,H.2.1,J.2.1,le_antisymm (high.trans z.ge) low⟩
    let a := (cost c h - cost d j)/(cost d (trivialS j) - cost d j)
    have p := sub_pos.mpr z
    have ap : 0 ≤ a := div_nonneg (sub_nonneg.mpr low) p.le
    have aq : a ≤ 1 := (div_le_one p).mpr (by linarith)
    obtain ⟨k,hk,m⟩ := mix a ap aq
    obtain ⟨eh,ek,eq,_⟩ := prove_claim_10 S T c d h j k a ne H J low high z.ne' rfl m
    exact ⟨h,H.1,k,hk,rfl,m.2.2.1,eh,ek,eq⟩

end Audit.A3066
