import Mathlib.Analysis.Real.Cardinality
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

namespace Audit.A2754

def ValidIntervals {V : Type} (l r : V → ℝ) : Prop :=
  ∀ v, l v ≤ r v

def ProperIntervals {V : Type} (l r : V → ℝ) : Prop :=
  ∀ u v, l u ≤ l v → r v ≤ r u → l u = l v ∧ r u = r v

def GraphIntervals {V : Type} (G : SimpleGraph V) (l r : V → ℝ) : Prop :=
  ValidIntervals l r ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ l u ≤ r v ∧ l v ≤ r u)

def UnitGraph {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ l : V → ℝ, GraphIntervals G l (fun v => l v + 1)

def ClawFreeIntervals {V : Type} (G : SimpleGraph V) : Prop :=
  (∃ l r, GraphIntervals G l r) ∧
    ¬ ∃ c a b d : V, G.Adj c a ∧ G.Adj c b ∧ G.Adj c d ∧
      a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ ¬ G.Adj a b ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d

def ProperGraph {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ l r, GraphIntervals G l r ∧ ProperIntervals l r

def claim_1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    (UnitGraph G ↔ ClawFreeIntervals G) ∧ (ClawFreeIntervals G ↔ ProperGraph G)

def OrderIntervals {V : Type} [PartialOrder V] (l r : V → ℝ) : Prop :=
  ValidIntervals l r ∧ ∀ u v, u < v ↔ r u < l v

def UnitOrder (V : Type) [PartialOrder V] : Prop :=
  ∃ l : V → ℝ, OrderIntervals l (fun v => l v + 1)

def SemiOrder (V : Type) [PartialOrder V] : Prop :=
  ∃ f : V → ℝ, ∀ u v, u < v ↔ f u + 1 < f v

def Incomparable {V : Type} [PartialOrder V] (u v : V) : Prop :=
  ¬ u ≤ v ∧ ¬ v ≤ u

def NoOnePlusThree (V : Type) [PartialOrder V] : Prop :=
  (∃ l r : V → ℝ, OrderIntervals l r) ∧
    ¬ ∃ a b c d : V, a < b ∧ b < c ∧
      Incomparable d a ∧ Incomparable d b ∧ Incomparable d c

def ProperOrder (V : Type) [PartialOrder V] : Prop :=
  ∃ l r : V → ℝ, OrderIntervals l r ∧ ProperIntervals l r

def claim_2 : Prop :=
  ∀ (V : Type) [Finite V] [PartialOrder V],
    (UnitOrder V ↔ SemiOrder V) ∧ (SemiOrder V ↔ NoOnePlusThree V) ∧
      (NoOnePlusThree V ↔ ProperOrder V)


theorem unitGraph_proper {V : Type} {G : SimpleGraph V} (h : UnitGraph G) :
    ProperGraph G := by
  obtain ⟨l, hl⟩ := h
  refine ⟨l, fun v => l v + 1, hl, ?_⟩
  intro u v huv hvu
  have eq : l u = l v := le_antisymm huv (by linarith)
  exact ⟨eq, congrArg (fun x : ℝ => x + 1) eq⟩

theorem properGraph_clawFree {V : Type} {G : SimpleGraph V} (h : ProperGraph G) :
    ClawFreeIntervals G := by
  obtain ⟨l, r, ⟨valid, adj⟩, proper⟩ := h
  refine ⟨⟨l, r, valid, adj⟩, ?_⟩
  rintro ⟨c, a, b, d, hca, hcb, hcd, hab, had, hbd, hnab, hnad, hnbd⟩
  have disjoint {x y : V} (hne : x ≠ y) (hn : ¬ G.Adj x y) :
      r x < l y ∨ r y < l x := by
    by_contra hh
    push Not at hh
    exact hn ((adj x y hne).mpr ⟨hh.2, hh.1⟩)
  have adjacent {x : V} (ha : G.Adj c x) : l c ≤ r x ∧ l x ≤ r c :=
    (adj c x ha.ne).mp ha
  have middle {x y z : V} (hx : G.Adj c x) (hz : G.Adj c z)
      (hxy : r x < l y) (hyz : r y < l z) : False := by
    have left : l c < l y := (adjacent hx).1.trans_lt hxy
    have right : r y < r c := hyz.trans_le (adjacent hz).2
    exact left.ne (proper c y left.le right.le).1
  rcases disjoint hab hnab with ab | ba <;>
    rcases disjoint had hnad with ad | da <;>
    rcases disjoint hbd hnbd with bd | db
  · exact middle hca hcd ab bd
  · exact middle hca hcb ad db
  · exact middle hcd hcb da ab
  · exact middle hcd hcb da ab
  · exact middle hcb hcd ba ad
  · exact middle hcb hcd ba ad
  · exact middle hcb hca bd da
  · exact middle hcd hca db ba

theorem unitOrder_iff_semiOrder (V : Type) [PartialOrder V] :
    UnitOrder V ↔ SemiOrder V := by
  constructor
  · rintro ⟨l, _, h⟩
    exact ⟨l, h⟩
  · rintro ⟨l, h⟩
    exact ⟨l, fun v => by linarith, h⟩

def incomparabilityGraph (V : Type) [PartialOrder V] : SimpleGraph V where
  Adj := Incomparable
  symm := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  loopless := ⟨fun _ h => h.1 le_rfl⟩

theorem orderIntervals_graphIntervals {V : Type} [PartialOrder V]
    {l r : V → ℝ} (h : OrderIntervals l r) :
    GraphIntervals (incomparabilityGraph V) l r := by
  obtain ⟨valid, order⟩ := h
  refine ⟨valid, ?_⟩
  intro u v ne
  change (¬ u ≤ v ∧ ¬ v ≤ u) ↔ _
  have uv : u ≤ v ↔ u < v := ⟨fun h => lt_of_le_of_ne h ne, le_of_lt⟩
  have vu : v ≤ u ↔ v < u := ⟨fun h => lt_of_le_of_ne h ne.symm, le_of_lt⟩
  rw [uv, vu, order, order, not_lt, not_lt]
  exact and_comm

theorem properOrder_noOnePlusThree {V : Type} [PartialOrder V]
    (h : ProperOrder V) : NoOnePlusThree V := by
  obtain ⟨l, r, intervals, proper⟩ := h
  refine ⟨⟨l, r, intervals⟩, ?_⟩
  rintro ⟨a, b, c, d, hab, hbc, hda, hdb, hdc⟩
  have properGraph : ProperGraph (incomparabilityGraph V) :=
    ⟨l, r, orderIntervals_graphIntervals intervals, proper⟩
  exact (properGraph_clawFree properGraph).2
    ⟨d, a, b, c, hda, hdb, hdc, hab.ne, (hab.trans hbc).ne, hbc.ne,
      fun h => h.1 hab.le, fun h => h.1 (hab.trans hbc).le, fun h => h.1 hbc.le⟩

theorem semiOrder_properOrder {V : Type} [PartialOrder V]
    (h : SemiOrder V) : ProperOrder V := by
  obtain ⟨l, hl⟩ := (unitOrder_iff_semiOrder V).mpr h
  refine ⟨l, fun v => l v + 1, hl, ?_⟩
  intro u v huv hvu
  have eq : l u = l v := le_antisymm huv (by linarith)
  exact ⟨eq, congrArg (fun x : ℝ => x + 1) eq⟩

noncomputable def stretchEndpoint (cut oldEnd newEnd x : ℝ) : ℝ :=
  if x ≤ cut then x
  else if x ≤ oldEnd then cut + ((newEnd - cut) / (oldEnd - cut)) * (x - cut)
  else x - oldEnd + newEnd

theorem stretchEndpoint_strictMono {cut oldEnd newEnd : ℝ}
    (hold : cut < oldEnd) (hnew : cut < newEnd) :
    StrictMono (stretchEndpoint cut oldEnd newEnd) := by
  have hm : 0 < (newEnd - cut) / (oldEnd - cut) :=
    div_pos (sub_pos.mpr hnew) (sub_pos.mpr hold)
  have hedge : (newEnd - cut) / (oldEnd - cut) * (oldEnd - cut) = newEnd - cut :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hold.ne.symm)
  intro x y hxy
  unfold stretchEndpoint
  split_ifs with hxc hyc hyo hxo hyc hyo hyc hyo
  all_goals try push Not at *
  all_goals first
    | exact hxy
    | linarith
    | nlinarith [mul_pos hm (sub_pos.mpr hxy)]

theorem nestedIntervals_share_cut {V : Type} {G : SimpleGraph V}
    {l r : V → ℝ} (hr : GraphIntervals G l r)
    (free : ClawFreeIntervals G) {x y : V} (hl : l x ≤ l y) (hh : r y ≤ r x) :
    (∀ z, r z < l x ↔ r z < l y) ∨ (∀ z, r x < l z ↔ r y < l z) := by
  obtain ⟨valid, adj⟩ := hr
  by_cases left : ∀ z, ¬ (l x ≤ r z ∧ r z < l y)
  · exact Or.inl (fun z => ⟨fun h => h.trans_le hl,
      fun h => lt_of_not_ge (fun hn => left z ⟨hn, h⟩)⟩)
  by_cases right : ∀ z, ¬ (r y < l z ∧ l z ≤ r x)
  · exact Or.inr (fun z => ⟨fun h => hh.trans_lt h,
      fun h => lt_of_not_ge (fun hn => right z ⟨h, hn⟩)⟩)
  push Not at left right
  obtain ⟨a, hal, har⟩ := left
  obtain ⟨b, hbl, hbr⟩ := right
  have hxy : x ≠ y := by
    rintro rfl
    linarith
  have hxa : x ≠ a := by
    rintro rfl
    linarith [valid y]
  have hxb : x ≠ b := by
    rintro rfl
    linarith [valid y]
  have hay : a ≠ y := by
    rintro rfl
    exact (not_lt_of_ge (valid a)) har
  have hyb : y ≠ b := by
    rintro rfl
    exact (not_lt_of_ge (valid y)) hbl
  have hab : a ≠ b := by
    rintro rfl
    linarith [valid a, valid y]
  exfalso
  apply free.2
  refine ⟨x, a, y, b, (adj x a hxa).mpr ⟨hal, ?_⟩,
    (adj x y hxy).mpr ⟨hl.trans (valid y), (valid y).trans hh⟩,
    (adj x b hxb).mpr ⟨?_, hbr⟩, hay, hab, hyb, ?_, ?_, ?_⟩
  · linarith [valid a, valid y]
  · linarith [valid b, valid y]
  · exact fun h => (not_lt_of_ge ((adj a y hay).mp h).2) har
  · exact fun h => (not_lt_of_ge ((adj a b hab).mp h).2) (by linarith [valid y])
  · exact fun h => (not_lt_of_ge ((adj y b hyb).mp h).2) hbl

def SameSeparation {V : Type} (l r L R : V → ℝ) : Prop :=
  ∀ u v, R u < L v ↔ r u < l v

theorem SameSeparation.graphIntervals {V : Type} {G : SimpleGraph V}
    {l r L R : V → ℝ} (same : SameSeparation l r L R)
    (rep : GraphIntervals G l r) : GraphIntervals G L R := by
  refine ⟨fun v => le_of_not_gt (fun h => (not_lt_of_ge (rep.1 v)) ((same v v).mp h)), ?_⟩
  intro u v ne
  have lr (a b : V) : L a ≤ R b ↔ l a ≤ r b := by
    simpa only [not_lt] using not_congr (same b a)
  rw [lr, lr]
  exact rep.2 u v ne

theorem SameSeparation.orderIntervals {V : Type} [PartialOrder V]
    {l r L R : V → ℝ} (same : SameSeparation l r L R)
    (rep : OrderIntervals l r) : OrderIntervals L R := by
  refine ⟨fun v => le_of_not_gt (fun h => (not_lt_of_ge (rep.1 v)) ((same v v).mp h)), ?_⟩
  intro u v
  exact (rep.2 u v).trans (same u v).symm

theorem swapLeft_separation {V : Type} [DecidableEq V] {l r : V → ℝ} {x y : V}
    (same : ∀ z, r z < l x ↔ r z < l y) :
    SameSeparation l r (l ∘ Equiv.swap x y) r := by
  intro u v
  change (r u < l (Equiv.swap x y v)) ↔ _
  by_cases hx : v = x
  · subst v
    simpa only [Equiv.swap_apply_left] using (same u).symm
  by_cases hy : v = y
  · subst v
    simpa only [Equiv.swap_apply_right] using same u
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem swapRight_separation {V : Type} [DecidableEq V] {l r : V → ℝ} {x y : V}
    (same : ∀ z, r x < l z ↔ r y < l z) :
    SameSeparation l r l (r ∘ Equiv.swap x y) := by
  intro u v
  change (r (Equiv.swap x y u) < l v) ↔ _
  by_cases hx : u = x
  · subst u
    simpa only [Equiv.swap_apply_left] using (same v).symm
  by_cases hy : u = y
  · subst u
    simpa only [Equiv.swap_apply_right] using same v
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem finite_positive_gap (s : Finset ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ x ∈ s, 0 < x → e < x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨e, he, hgap⟩ := ih
    by_cases ha : 0 < a
    · refine ⟨min e (a / 2), lt_min he (by linarith), ?_⟩
      intro x hx hp
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (min_le_right _ _).trans_lt (by linarith)
      · exact (min_le_left _ _).trans_lt (hgap x hx hp)
    · refine ⟨e, he, ?_⟩
      intro x hx hp
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (ha hp).elim
      · exact hgap x hx hp

theorem separate_endpoints {V : Type} [Finite V] (l r : V → ℝ)
    :
    ∃ L R : V → ℝ, SameSeparation l r L R ∧ Function.Injective L ∧
      Function.Injective R ∧ ∀ u v, L u ≠ R v := by
  classical
  let := Fintype.ofFinite V
  let s : Finset ℝ := Finset.univ.image (fun uv : V × V => (l uv.2 - r uv.1) / 2) ∪
    (Finset.univ.image (fun uv : V × V => l uv.2 - l uv.1) ∪
      Finset.univ.image (fun uv : V × V => r uv.2 - r uv.1))
  obtain ⟨e, he, hg⟩ := finite_positive_gap s
  let D : ℝ := (Fintype.card V : ℝ) + 1
  have hD : 0 < D := by
    dsimp [D]
    positivity
  let t (v : V) : ℝ := e * (((Fintype.equivFin V v).val : ℝ) + 1) / D
  have htpos (v : V) : 0 < t v := by
    dsimp [t]
    positivity
  have htlt (v : V) : t v < e := by
    have hv := (Fintype.equivFin V v).isLt
    have hv' : ((Fintype.equivFin V v).val : ℝ) < Fintype.card V := by exact_mod_cast hv
    dsimp [t, D] at *
    apply (div_lt_iff₀ hD).2
    nlinarith [mul_pos he (sub_pos.mpr hv')]
  have htinj : Function.Injective t := by
    intro u v huv
    apply (Fintype.equivFin V).injective
    apply Fin.ext
    have eq : ((Fintype.equivFin V u).val : ℝ) = (Fintype.equivFin V v).val := by
      dsimp [t] at huv
      have hm := (div_left_inj₀ hD.ne').mp huv
      have hh := (mul_right_inj' he.ne').mp hm
      linarith
    exact_mod_cast eq
  let L (v : V) := l v - e + t v
  let R (v : V) := r v + t v
  have lmono (u v : V) (h : l u < l v) : L u < L v := by
    have mem : l v - l u ∈ s := Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u,v), Finset.mem_univ _, rfl⟩))
    have g := hg _ mem (sub_pos.mpr h)
    dsimp [L]
    linarith [htlt u, htpos v]
  have rmono (u v : V) (h : r u < r v) : R u < R v := by
    have mem : r v - r u ∈ s := Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u,v), Finset.mem_univ _, rfl⟩))
    have g := hg _ mem (sub_pos.mpr h)
    dsimp [R]
    linarith [htlt u, htpos v]
  refine ⟨L, R, ?_, ?_, ?_, ?_⟩
  · intro u v
    constructor
    · intro h
      change r u + t u < l v - e + t v at h
      linarith [htpos u, htlt v]
    · intro h
      have mem : (l v - r u) / 2 ∈ s := Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(u,v), Finset.mem_univ _, rfl⟩)
      have g := hg _ mem (by linarith)
      change r u + t u < l v - e + t v
      linarith [htlt u, htpos v]
  · intro u v huv
    rcases lt_trichotomy (l u) (l v) with h | h | h
    · exact ((lmono u v h).ne huv).elim
    · apply htinj
      dsimp [L] at huv
      linarith
    · exact ((lmono v u h).ne huv.symm).elim
  · intro u v huv
    rcases lt_trichotomy (r u) (r v) with h | h | h
    · exact ((rmono u v h).ne huv).elim
    · apply htinj
      dsimp [R] at huv
      linarith
    · exact ((rmono v u h).ne huv.symm).elim
  · intro u v
    change l u - e + t u ≠ r v + t v
    by_cases h : r v < l u
    · have mem : (l u - r v) / 2 ∈ s := Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(v,u), Finset.mem_univ _, rfl⟩)
      have g := hg _ mem (by linarith)
      exact Ne.symm (ne_of_lt (by linarith [htlt v, htpos u]))
    · exact ne_of_lt (by linarith [le_of_not_gt h, htlt u, htpos v])

open scoped BigOperators

def endpointScore {V : Type} [Fintype V] (l r : V → ℝ) : ℝ :=
  ∑ v, l v * r v

theorem endpointScore_swapLeft {V : Type} [Fintype V] [DecidableEq V]
    {l r : V → ℝ} {x y : V} (hx : l x < l y) (hy : r y < r x) :
    endpointScore l r < endpointScore (l ∘ Equiv.swap x y) r := by
  have ne : x ≠ y := fun h => hx.ne (congrArg l h)
  let s := (Finset.univ : Finset V).erase x
  have hxmem : x ∈ (Finset.univ : Finset V) := Finset.mem_univ _
  have hymem : y ∈ s := Finset.mem_erase.mpr ⟨ne.symm, Finset.mem_univ _⟩
  have splitSum (f : V → ℝ) :
      ∑ v, f v = (∑ v ∈ s.erase y, f v) + f y + f x := by
    rw [Finset.sum_erase_add _ f hymem]
    exact (Finset.sum_erase_add _ f hxmem).symm
  have rest : (∑ v ∈ s.erase y, l v * r v) =
      ∑ v ∈ s.erase y, (l ∘ Equiv.swap x y) v * r v := by
    apply Finset.sum_congr rfl
    intro v hv
    have hvy := (Finset.mem_erase.mp hv).1
    have hvx := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    simp [Equiv.swap_apply_of_ne_of_ne hvx hvy]
  unfold endpointScore
  rw [splitSum, splitSum (fun v => (l ∘ Equiv.swap x y) v * r v), rest]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]

theorem properize_finite {V : Type} [Finite V] {G : SimpleGraph V}
    {l r : V → ℝ} (rep : GraphIntervals G l r) (free : ClawFreeIntervals G) :
    ∃ L R : V → ℝ, SameSeparation l r L R ∧ ProperIntervals L R ∧
      Function.Injective L ∧ Function.Injective R ∧ ∀ v, L v < R v := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨L₀, R₀, hsep, linj, rinj, hwidth⟩ := separate_endpoints l r
  let P := (V ≃ V) × (V ≃ V)
  let Good (p : P) : Prop := SameSeparation L₀ R₀ (L₀ ∘ p.1) (R₀ ∘ p.2)
  let s : Finset P := Finset.univ.filter Good
  have sn : s.Nonempty :=
    ⟨(Equiv.refl V, Equiv.refl V), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => Iff.rfl⟩⟩
  obtain ⟨p, hp, maxp⟩ := s.exists_max_image
    (fun p => endpointScore (L₀ ∘ p.1) (R₀ ∘ p.2)) sn
  let L := L₀ ∘ p.1
  let R := R₀ ∘ p.2
  have good : Good p := (Finset.mem_filter.mp hp).2
  have same : SameSeparation l r L R := fun u v => (good u v).trans (hsep u v)
  have hL : Function.Injective L := linj.comp p.1.injective
  have hR : Function.Injective R := rinj.comp p.2.injective
  have positive (v : V) : L v < R v :=
    lt_of_le_of_ne ((same.graphIntervals rep).1 v) (hwidth (p.1 v) (p.2 v))
  refine ⟨L,R,same,?_,hL,hR,positive⟩
  intro x y hl hr
  by_cases eq : x = y
  · subst y
    simp
  exfalso
  have hx : L x < L y := lt_of_le_of_ne hl (fun h => eq (hL h))
  have hy : R y < R x := lt_of_le_of_ne hr (fun h => eq (hR h).symm)
  rcases nestedIntervals_share_cut (same.graphIntervals rep) free hl hr with lc | rc
  · let q : P := ((Equiv.swap x y).trans p.1, p.2)
    have hq : q ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v =>
      ((swapLeft_separation lc) u v).trans (good u v)⟩
    exact (not_lt_of_ge (maxp q hq)) (endpointScore_swapLeft hx hy)
  · let q : P := (p.1,(Equiv.swap y x).trans p.2)
    have hq : q ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v =>
      ((swapRight_separation (fun z => (rc z).symm)) u v).trans (good u v)⟩
    have increase := endpointScore_swapLeft (l := R) (r := L) hy hx
    simp only [endpointScore, mul_comm (R _), mul_comm ((R ∘ _) _)] at increase
    exact (not_lt_of_ge (maxp q hq)) increase

theorem proper_leftOrder {V : Type} {l r : V → ℝ} (proper : ProperIntervals l r)
    {u v : V} (h : l u < l v) : r u < r v := by
  by_contra hn
  exact h.ne (proper u v h.le (le_of_not_gt hn)).1

theorem stretchEndpoint_fixed {a b c x : ℝ} (h : x ≤ a) :
    stretchEndpoint a b c x = x := by simp [stretchEndpoint, h]

theorem stretchEndpoint_hits {a b c : ℝ} (h : a < b) :
    stretchEndpoint a b c b = c := by
  unfold stretchEndpoint
  rw [ite_eq_right (not_le_of_gt h), ite_eq_left le_rfl,
    div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne.symm)]
  ring

theorem unitize_finite {V : Type} [Finite V] {l r : V → ℝ}
    (hproper : ProperIntervals l r) (hinj : Function.Injective l)
    (hpositive : ∀ v, l v < r v) :
    ∃ L : V → ℝ, SameSeparation l r L (fun v => L v + 1) := by
  classical
  let := Fintype.ofFinite V
  have aux (s : Finset V) :
      ∀ (l r : V → ℝ), ProperIntervals l r → Function.Injective l →
        (∀ v, l v < r v) →
        (∀ u ∉ s, ∀ v ∈ s, l u < l v) →
        (∀ u ∉ s, r u = l u + 1) →
        ∃ L : V → ℝ, SameSeparation l r L (fun v => L v + 1) := by
    refine s.strongInductionOn ?_
    intro s ih l r proper inj positive ordered unit
    by_cases hs : s.Nonempty
    swap
    · refine ⟨l, fun u v => ?_⟩
      rw [unit u (fun h => hs ⟨u,h⟩)]
    obtain ⟨x, hx, minx⟩ := s.exists_min_image l hs
    let cuts : Finset ℝ := insert (l x) ((Finset.univ \ s).image r)
    have nc : cuts.Nonempty := ⟨l x, Finset.mem_insert_self _ _⟩
    let a := cuts.max' nc
    have ax : l x ≤ a := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have earlier (u : V) (hu : u ∉ s) : r u ≤ a :=
      Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩))
    have cutBound : a < r x ∧ a < l x + 1 := by
      have ha : a ∈ cuts := Finset.max'_mem _ _
      rcases Finset.mem_insert.mp ha with eq | hm
      · rw [eq]
        exact ⟨positive x, by linarith⟩
      · obtain ⟨u, hu, eq⟩ := Finset.mem_image.mp hm
        have nu := (Finset.mem_sdiff.mp hu).2
        have hu' := ordered u nu x hx
        rw [← eq]
        exact ⟨proper_leftOrder proper hu', by rw [unit u nu]; linarith⟩
    let f := stretchEndpoint a (r x) (l x + 1)
    have mono : StrictMono f := stretchEndpoint_strictMono cutBound.1 cutBound.2
    let L := f ∘ l
    let R := f ∘ r
    have stillProper : ProperIntervals L R := by
      intro u v hl hr
      obtain ⟨el, er⟩ := proper u v (mono.le_iff_le.mp hl) (mono.le_iff_le.mp hr)
      exact ⟨congrArg f el, congrArg f er⟩
    have pastUnit (u : V) (hu : u ∉ s.erase x) : R u = L u + 1 := by
      by_cases eq : u = x
      · subst u
        change f (r x) = f (l x) + 1
        exact (stretchEndpoint_hits cutBound.1).trans
          (congrArg (fun z : ℝ => z + 1) (stretchEndpoint_fixed ax).symm)
      · have ns : u ∉ s := fun h => hu (Finset.mem_erase.mpr ⟨eq,h⟩)
        have hr := earlier u ns
        have hl := (positive u).le.trans hr
        change f (r u) = f (l u) + 1
        rw [show f (r u) = r u from stretchEndpoint_fixed hr,
          show f (l u) = l u from stretchEndpoint_fixed hl, unit u ns]
    have ordered' : ∀ u ∉ s.erase x, ∀ v ∈ s.erase x, L u < L v := by
      intro u hu v hv
      apply mono
      have mem := Finset.mem_erase.mp hv
      by_cases eq : u = x
      · subst u
        exact lt_of_le_of_ne (minx v mem.2) (fun h => mem.1 (inj h).symm)
      · exact ordered u (fun h => hu (Finset.mem_erase.mpr ⟨eq,h⟩)) v mem.2
    obtain ⟨U, out⟩ := ih (s.erase x) (Finset.erase_ssubset hx) L R
      stillProper (mono.injective.comp inj) (fun v => mono (positive v)) ordered' pastUnit
    exact ⟨U, fun u v => (out u v).trans (mono.lt_iff_lt)⟩
  exact aux Finset.univ l r hproper hinj hpositive (by simp) (by simp)

theorem noOnePlusThree_graph_clawFree {V : Type} [PartialOrder V]
    {l r : V → ℝ} (order : OrderIntervals l r) (h : NoOnePlusThree V) :
    ClawFreeIntervals (incomparabilityGraph V) := by
  classical
  refine ⟨⟨l,r,orderIntervals_graphIntervals order⟩, ?_⟩
  rintro ⟨d,a,b,c,hda,hdb,hdc,hab,hac,hbc,nab,nac,nbc⟩
  have compare {u v : V} (ne : u ≠ v)
      (rel : ¬ (incomparabilityGraph V).Adj u v) : u < v ∨ v < u := by
    change ¬ (¬ u ≤ v ∧ ¬ v ≤ u) at rel
    push Not at rel
    by_cases hu : u ≤ v
    · exact Or.inl (lt_of_le_of_ne hu ne)
    · exact Or.inr (lt_of_le_of_ne (rel hu) ne.symm)
  have forbidden {u v w : V} (huv : u < v) (hvw : v < w)
      (hu : (incomparabilityGraph V).Adj d u)
      (hv : (incomparabilityGraph V).Adj d v)
      (hw : (incomparabilityGraph V).Adj d w) : False :=
    h.2 ⟨u,v,w,d,huv,hvw,hu,hv,hw⟩
  rcases compare hab nab with ab | ba <;>
    rcases compare hac nac with ac | ca <;>
    rcases compare hbc nbc with bc | cb
  · exact forbidden ab bc hda hdb hdc
  · exact forbidden ac cb hda hdc hdb
  · exact forbidden ca ab hdc hda hdb
  · exact forbidden ca ab hdc hda hdb
  · exact forbidden ba ac hdb hda hdc
  · exact forbidden ba ac hdb hda hdc
  · exact forbidden bc ca hdb hdc hda
  · exact forbidden cb ba hdc hdb hda

theorem prove_claim_1 : claim_1 := by
  intro V _ G
  have pro (h : ClawFreeIntervals G) :
      ∃ l r : V → ℝ, GraphIntervals G l r ∧ ProperIntervals l r ∧
        Function.Injective l ∧ ∀ v, l v < r v := by
    obtain ⟨l,r,rep⟩ := h.1
    obtain ⟨L,R,same,proper,inj,_,pos⟩ := properize_finite rep h
    exact ⟨L,R,same.graphIntervals rep,proper,inj,pos⟩
  refine ⟨⟨fun h => properGraph_clawFree (unitGraph_proper h), ?_⟩,
    ⟨?_,properGraph_clawFree⟩⟩
  · intro h
    obtain ⟨l,r,rep,proper,inj,pos⟩ := pro h
    obtain ⟨L,same⟩ := unitize_finite proper inj pos
    exact ⟨L,same.graphIntervals rep⟩
  · intro h
    obtain ⟨l,r,rep,proper,_,_⟩ := pro h
    exact ⟨l,r,rep,proper⟩

theorem prove_claim_2 : claim_2 := by
  intro V _ _
  have pro (h : NoOnePlusThree V) :
      ∃ l r : V → ℝ, OrderIntervals l r ∧ ProperIntervals l r ∧
        Function.Injective l ∧ ∀ v, l v < r v := by
    obtain ⟨l,r,rep⟩ := h.1
    obtain ⟨L,R,same,proper,inj,_,pos⟩ :=
      properize_finite (orderIntervals_graphIntervals rep) (noOnePlusThree_graph_clawFree rep h)
    exact ⟨L,R,same.orderIntervals rep,proper,inj,pos⟩
  refine ⟨unitOrder_iff_semiOrder V, ⟨fun h => properOrder_noOnePlusThree (semiOrder_properOrder h), ?_⟩,
    ⟨?_,properOrder_noOnePlusThree⟩⟩
  · intro h
    obtain ⟨l,r,rep,proper,inj,pos⟩ := pro h
    obtain ⟨L,same⟩ := unitize_finite proper inj pos
    exact (unitOrder_iff_semiOrder V).mp ⟨L,same.orderIntervals rep⟩
  · intro h
    obtain ⟨l,r,rep,proper,_,_⟩ := pro h
    exact ⟨l,r,rep,proper⟩

end Audit.A2754
