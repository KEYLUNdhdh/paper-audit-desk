import Mathlib

set_option autoImplicit false

namespace Audit.A2745

open scoped BigOperators

abbrev AuditPlane := ℝ × ℝ
abbrev AuditLine := AffineSubspace ℝ AuditPlane

def pairSpan (S : Finset AuditPlane) : AuditLine :=
  affineSpan ℝ (S : Set AuditPlane)

noncomputable def determinedLines (P : Finset AuditPlane) : Finset AuditLine := by
  classical
  exact (P.powersetCard 2).image pairSpan

noncomputable def pointsOn (P : Finset AuditPlane) (L : AuditLine) : Finset AuditPlane := by
  classical
  exact P.filter (· ∈ L)

noncomputable def linesThrough (P : Finset AuditPlane) (x : AuditPlane) : Finset AuditLine := by
  classical
  exact (determinedLines P).filter (fun L => x ∈ L)

noncomputable def richLines (P : Finset AuditPlane) (r : ℕ) : Finset AuditLine :=
  (determinedLines P).filter fun L => (pointsOn P L).card = r

theorem determinedLines_pair {P : Finset AuditPlane} {L : AuditLine} (h : L ∈ determinedLines P) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ L = affineSpan ℝ ({a,b} : Set AuditPlane) := by
  classical
  unfold determinedLines at h
  obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp hS
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp card
  exact ⟨a,sub (by simp),b,sub (by simp),ne,by simp [pairSpan]⟩

theorem pairSpan_eq_of_on_line {P : Finset AuditPlane} {L : AuditLine} (h : L ∈ determinedLines P)
    {a b : AuditPlane} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    affineSpan ℝ ({a,b} : Set AuditPlane) = L := by
  obtain ⟨u,_,v,_,huv,rfl⟩ := determinedLines_pair h
  have hcol := collinear_insert_insert_of_mem_affineSpan_pair ha hb
  have eq₁ := hcol.affineSpan_eq_of_ne (p₁ := a) (p₂ := b) (by simp) (by simp) hab
  have eq₂ := hcol.affineSpan_eq_of_ne (p₁ := u) (p₂ := v) (by simp) (by simp) huv
  exact eq₁.trans eq₂.symm

noncomputable def pairSpanFiber (P : Finset AuditPlane) (L : AuditLine) : Finset (Finset AuditPlane) := by
  classical
  exact (P.powersetCard 2).filter fun S => pairSpan S = L

theorem pairSpan_fiber {P : Finset AuditPlane} {L : AuditLine} (h : L ∈ determinedLines P) :
    pairSpanFiber P L =
      (pointsOn P L).powersetCard 2 := by
  classical
  ext S
  simp only [pairSpanFiber,Finset.mem_filter,Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨sub,card⟩,eq⟩
    refine ⟨fun x hx => ?_,card⟩
    have inSpan : x ∈ pairSpan S := subset_affineSpan ℝ (S : Set AuditPlane) hx
    simpa [pointsOn, sub hx, eq] using inSpan
  · rintro ⟨sub, card⟩
    have mem (x : AuditPlane) (hx : x ∈ S) : x ∈ P ∧ x ∈ L := by
      simpa [pointsOn] using sub hx
    refine ⟨⟨fun x hx => (mem x hx).1,card⟩,?_⟩
    obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp card
    have eq := pairSpan_eq_of_on_line h (mem a (by simp)).2 (mem b (by simp)).2 ne
    simpa [pairSpan] using eq

theorem pair_count_by_line (P : Finset AuditPlane) :
    P.card.choose 2 = ∑ L ∈ determinedLines P, ((pointsOn P L).card).choose 2 := by
  classical
  have eq := Finset.card_eq_sum_card_image pairSpan (P.powersetCard 2)
  rw [Finset.card_powersetCard] at eq
  rw [eq]
  change (∑ L ∈ determinedLines P, (pairSpanFiber P L).card) = _
  apply Finset.sum_congr rfl
  intro L h
  rw [pairSpan_fiber h,Finset.card_powersetCard]

theorem line_point_incidence_double_count (P : Finset AuditPlane) :
    ∑ x ∈ P, (linesThrough P x).card = ∑ L ∈ determinedLines P, (pointsOn P L).card := by
  classical
  simp only [linesThrough,pointsOn,Finset.card_eq_sum_ones,Finset.sum_filter]
  exact Finset.sum_comm

theorem determinedLine_at_least_two {P : Finset AuditPlane} {L : AuditLine}
    (h : L ∈ determinedLines P) : 2 ≤ (pointsOn P L).card := by
  obtain ⟨a,ha,b,hb,ne,rfl⟩ := determinedLines_pair h
  classical
  have sub : ({a,b} : Finset AuditPlane) ⊆ pointsOn P (affineSpan ℝ ({a,b} : Set AuditPlane)) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp [pointsOn,ha,left_mem_affineSpan_pair]
    · obtain rfl := Finset.mem_singleton.mp hx
      simp [pointsOn,hb,right_mem_affineSpan_pair]
  have hc := Finset.card_le_card sub
  simpa [ne] using hc

theorem rich_fiber_weight (P : Finset AuditPlane) (weight : ℕ → ℕ) :
    ∑ r ∈ Finset.Icc 2 P.card, weight r * (richLines P r).card =
      ∑ L ∈ determinedLines P, weight (pointsOn P L).card := by
  classical
  have map (L : AuditLine) (h : L ∈ determinedLines P) :
      (pointsOn P L).card ∈ Finset.Icc 2 P.card :=
    Finset.mem_Icc.mpr ⟨determinedLine_at_least_two h,Finset.card_filter_le _ _⟩
  rw [← Finset.sum_fiberwise_of_maps_to' map weight]
  apply Finset.sum_congr rfl
  intro r _
  change weight r * (richLines P r).card = ∑ _ ∈ richLines P r, weight r
  simp [Nat.mul_comm]

def claim_1 : Prop :=
  ∀ P : Finset AuditPlane,
    ∑ r ∈ Finset.Icc 2 P.card, r.choose 2 * (richLines P r).card = P.card.choose 2

theorem prove_claim_1 : claim_1 := by
  intro P
  exact (rich_fiber_weight P (fun r => r.choose 2)).trans (pair_count_by_line P).symm

def claim_2 : Prop :=
  ∀ P : Finset AuditPlane,
    ∑ x ∈ P, (linesThrough P x).card =
      ∑ r ∈ Finset.Icc 2 P.card, r*(richLines P r).card

theorem prove_claim_2 : claim_2 := by
  intro P
  exact (line_point_incidence_double_count P).trans (rich_fiber_weight P id).symm

theorem pair_line_mem {P : Finset AuditPlane} {x y : AuditPlane}
    (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) :
    affineSpan ℝ ({x,y} : Set AuditPlane) ∈ determinedLines P := by
  classical
  unfold determinedLines
  refine Finset.mem_image.mpr ⟨{x,y},Finset.mem_powersetCard.mpr ⟨?_,by simp [hne]⟩,?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · rwa [Finset.mem_singleton.mp hz]
  · simp [pairSpan]

def triOrigin : AuditPlane := (0,0)
def triRight : AuditPlane := (1,0)
def triTop : AuditPlane := (0,1)

noncomputable def threePoints : Finset AuditPlane := by
  classical
  exact {triOrigin,triRight,triTop}

theorem tri_ne₁ : triOrigin ≠ triRight := by norm_num [triOrigin,triRight]
theorem tri_ne₂ : triOrigin ≠ triTop := by norm_num [triOrigin,triTop]
theorem tri_ne₃ : triRight ≠ triTop := by norm_num [triRight,triTop]

theorem threePoints_card : threePoints.card = 3 := by
  classical
  simp [threePoints,tri_ne₁,tri_ne₂,tri_ne₃]

theorem origin_not_on_opposite : triOrigin ∉ affineSpan ℝ ({triRight,triTop} : Set AuditPlane) := by
  intro h
  obtain ⟨t,eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  rw [AffineMap.lineMap_apply_module] at eq
  have a := congrArg Prod.fst eq
  have b := congrArg Prod.snd eq
  norm_num [triOrigin,triRight,triTop] at a b
  linarith

theorem right_not_on_opposite : triRight ∉ affineSpan ℝ ({triOrigin,triTop} : Set AuditPlane) := by
  intro h
  obtain ⟨t,eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  rw [AffineMap.lineMap_apply_module] at eq
  have a := congrArg Prod.fst eq
  norm_num [triOrigin,triRight,triTop] at a

theorem top_not_on_opposite : triTop ∉ affineSpan ℝ ({triOrigin,triRight} : Set AuditPlane) := by
  intro h
  obtain ⟨t,eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  rw [AffineMap.lineMap_apply_module] at eq
  have a := congrArg Prod.snd eq
  norm_num [triOrigin,triRight,triTop] at a

theorem threePoints_noncollinear : ¬ Collinear ℝ (threePoints : Set AuditPlane) := by
  intro h
  apply top_not_on_opposite
  exact h.mem_affineSpan_of_mem_of_ne
    (by simp [threePoints]) (by simp [threePoints]) (by simp [threePoints]) tri_ne₁

theorem threePoints_line_bound (x : AuditPlane) (hx : x ∈ threePoints) :
    (linesThrough threePoints x).card ≤ 2 := by
  classical
  have bound : (determinedLines threePoints).card ≤ 3 := by
    unfold determinedLines
    exact Finset.card_image_le.trans_eq (by rw [Finset.card_powersetCard, threePoints_card]; decide)
  have exclude : ∃ L ∈ determinedLines threePoints, x ∉ L := by
    have hO : triOrigin ∈ threePoints := by simp [threePoints]
    have hR : triRight ∈ threePoints := by simp [threePoints]
    have hT : triTop ∈ threePoints := by simp [threePoints]
    have xx : x = triOrigin ∨ x = triRight ∨ x = triTop := by simpa [threePoints] using hx
    rcases xx with rfl | rfl | rfl
    · exact ⟨_,pair_line_mem hR hT tri_ne₃,origin_not_on_opposite⟩
    · exact ⟨_,pair_line_mem hO hT tri_ne₂,right_not_on_opposite⟩
    · exact ⟨_,pair_line_mem hO hR tri_ne₁,top_not_on_opposite⟩
  obtain ⟨L,hL,hn⟩ := exclude
  have sub : linesThrough threePoints x ⊆ (determinedLines threePoints).erase L := by
    intro H hx'
    have mem : H ∈ determinedLines threePoints ∧ x ∈ H := by simpa [linesThrough] using hx'
    exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ mem.2),mem.1⟩
  have cc := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hL] at cc
  omega

def claim_3 : Prop :=
  ∀ P : Finset AuditPlane, ¬ Collinear ℝ (P : Set AuditPlane) →
    ∃ x ∈ P, (P.card : ℝ)/26 + 2 ≤ ((linesThrough P x).card : ℝ)

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  obtain ⟨x,hx,ineq⟩ := h threePoints threePoints_noncollinear
  have le : ((linesThrough threePoints x).card : ℝ) ≤ 2 := by exact_mod_cast threePoints_line_bound x hx
  rw [threePoints_card] at ineq
  linarith

theorem outside_point_incidence_lower {P : Finset AuditPlane} {L : AuditLine}
    (hL : L ∈ determinedLines P) {x : AuditPlane} (hx : x ∈ P) (outside : x ∉ L) :
    (pointsOn P L).card ≤ (linesThrough P x).card := by
  classical
  let encode (y : AuditPlane) : AuditLine := affineSpan ℝ ({x,y} : Set AuditPlane)
  have inside (y : AuditPlane) (hy : y ∈ pointsOn P L) : y ∈ P ∧ y ∈ L := by
    simpa [pointsOn] using hy
  have hne {y : AuditPlane} (hy : y ∈ pointsOn P L) : x ≠ y :=
    fun h => outside (h.symm ▸ (inside y hy).2)
  have line (y : AuditPlane) (hy : y ∈ pointsOn P L) : encode y ∈ determinedLines P :=
    pair_line_mem hx (inside y hy).1 (hne hy)
  apply Finset.card_le_card_of_injOn encode
  · intro y hy
    have hh := line y hy
    have mx : x ∈ encode y := left_mem_affineSpan_pair _ _ _
    simpa [linesThrough,hh] using mx
  · intro y hy z hz eq
    by_contra ne
    have my : y ∈ encode y := right_mem_affineSpan_pair _ _ _
    have mz : z ∈ encode y := eq.symm ▸ right_mem_affineSpan_pair ℝ x z
    have first := pairSpan_eq_of_on_line (line y hy) my mz ne
    have second := pairSpan_eq_of_on_line hL (inside y hy).2 (inside z hz).2 ne
    have same : encode y = L := first.symm.trans second
    exact outside (same ▸ left_mem_affineSpan_pair ℝ x y)

theorem noncollinear_card {P : Finset AuditPlane}
    (h : ¬ Collinear ℝ (P : Set AuditPlane)) : 3 ≤ P.card := by
  classical
  by_contra! small
  obtain hz | ho | ht : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 := by omega
  · rw [Finset.card_eq_zero.mp hz,Finset.coe_empty] at h
    exact h (collinear_empty ℝ AuditPlane)
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp ho
    exact h (by simpa using collinear_singleton (k := ℝ) x)
  · obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp ht
    exact h (by simpa using collinear_pair (k := ℝ) x y)

theorem outside_line_exists {P : Finset AuditPlane} {L : AuditLine}
    (hnc : ¬ Collinear ℝ (P : Set AuditPlane)) (hL : L ∈ determinedLines P) :
    ∃ x ∈ P, x ∉ L := by
  by_contra! hall
  obtain ⟨a,ha,b,_,_,rfl⟩ := determinedLines_pair hL
  apply hnc
  apply (collinear_iff_of_mem (show a ∈ (P : Set AuditPlane) from ha)).mpr
  refine ⟨b-a,?_⟩
  intro x hx
  obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hall x hx)
  exact ⟨r,by simpa only [AffineMap.lineMap_apply_module',vadd_eq_add] using hr.symm⟩

noncomputable def lineThroughFiber (P : Finset AuditPlane) (x : AuditPlane) (L : AuditLine) : Finset AuditPlane := by
  classical
  exact (P.erase x).filter fun y => affineSpan ℝ ({x,y} : Set AuditPlane) = L

theorem lineThrough_fiber {P : Finset AuditPlane} {x : AuditPlane} {L : AuditLine}
    (h : L ∈ linesThrough P x) :
    lineThroughFiber P x L =
      (pointsOn P L).erase x := by
  classical
  have h' : L ∈ determinedLines P ∧ x ∈ L := by simpa [linesThrough] using h
  ext y
  simp only [lineThroughFiber,Finset.mem_filter,Finset.mem_erase,pointsOn]
  constructor
  · rintro ⟨⟨ne,hy⟩,he⟩
    have mem := right_mem_affineSpan_pair ℝ x y
    exact ⟨ne,hy,he ▸ mem⟩
  · rintro ⟨ne,hy,member⟩
    exact ⟨⟨ne,hy⟩,pairSpan_eq_of_on_line h'.1 h'.2 member ne.symm⟩

theorem pencil_count {P : Finset AuditPlane} {x : AuditPlane} (hx : x ∈ P) :
    P.card-1 = ∑ L ∈ linesThrough P x, ((pointsOn P L).card-1) := by
  classical
  have map : (↑(P.erase x) : Set AuditPlane).MapsTo
      (fun y => affineSpan ℝ ({x,y} : Set AuditPlane)) (linesThrough P x) := by
    intro y hy
    obtain ⟨hne,hy'⟩ := Finset.mem_erase.mp hy
    have line := pair_line_mem hx hy' hne.symm
    simpa [linesThrough,line] using left_mem_affineSpan_pair ℝ x y
  rw [← Finset.card_erase_of_mem hx,Finset.card_eq_sum_card_fiberwise map]
  apply Finset.sum_congr rfl
  intro L hl
  change (lineThroughFiber P x L).card = _
  rw [lineThrough_fiber hl,Finset.card_erase_of_mem]
  have xx : x ∈ L := (by simpa [linesThrough] using hl : L ∈ determinedLines P ∧ x ∈ L).2
  simpa [pointsOn,hx] using xx

def claim_4 : Prop :=
  ∀ P : Finset AuditPlane, ¬ Collinear ℝ (P : Set AuditPlane) →
    ∃ x ∈ P, Real.sqrt (P.card : ℝ) ≤ ((linesThrough P x).card : ℝ)

theorem prove_claim_4 : claim_4 := by
  intro P hnc
  have hn := noncollinear_card hnc
  obtain ⟨x,hx,max⟩ :=
    P.exists_max_image (fun x => (linesThrough P x).card) (Finset.card_pos.mp (by omega))
  let D := (linesThrough P x).card
  have every (L : AuditLine) (hL : L ∈ linesThrough P x) : (pointsOn P L).card ≤ D := by
    have hline : L ∈ determinedLines P := (by simpa [linesThrough] using hL : L ∈ determinedLines P ∧ x ∈ L).1
    obtain ⟨y,hy,outside⟩ := outside_line_exists hnc hline
    exact (outside_point_incidence_lower hline hy outside).trans (max y hy)
  have pc := pencil_count hx
  have bound : P.card-1 ≤ D*(D-1) := by
    rw [pc]
    calc
      _ ≤ ∑ L ∈ linesThrough P x, (D-1) :=
        Finset.sum_le_sum fun L hL => Nat.sub_le_sub_right (every L hL) 1
      _ = _ := by simp [D]
  have hd : 0 < D := by
    by_contra! hd
    have hz : D = 0 := by omega
    rw [hz] at bound
    omega
  have hy : P.card ≤ D^2 := by
    have re : D^2 = D*(D-1)+D := by
      calc
        _ = D*((D-1)+1) := by rw [Nat.sub_add_cancel (by omega),pow_two]
        _ = _ := by rw [Nat.mul_add,Nat.mul_one]
    rw [re]
    omega
  refine ⟨x,hx,?_⟩
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hy⟩

def LangerLineInequality (P : Finset AuditPlane) : Prop :=
  ((richLines P 2).card : ℚ) + (3/4 : ℚ)*(richLines P 3).card ≥
    (P.card : ℚ) + ∑ r ∈ Finset.Icc 5 P.card, ((r : ℚ)^2/4-r)*(richLines P r).card

def claim_5 : Prop :=
  ∀ P : Finset AuditPlane,
    (∀ a b : AuditPlane, a ≠ b →
      (pointsOn P (affineSpan ℝ ({a,b} : Set AuditPlane))).card ≤ (2*P.card)/3) →
    LangerLineInequality P

def claim_6 : Prop :=
  ∀ P : Finset AuditPlane, ¬ Collinear ℝ (P : Set AuditPlane) →
    ∃ x ∈ P, (P.card+2)/3+1 ≤ (linesThrough P x).card

theorem langer_inequality_implies_total {P : Finset AuditPlane}
    (hP : 3 ≤ P.card) (h : LangerLineInequality P) :
    (P.card : ℚ)*((P.card : ℚ)+3) ≤ 3*(∑ x ∈ P, ((linesThrough P x).card : ℚ)) := by
  let n := P.card
  let l (r : ℕ) : ℚ := (richLines P r).card
  let f (r : ℕ) : ℚ := ((r : ℚ)^2-4*r)*l r
  change l 2 + (3/4 : ℚ)*l 3 ≥ (n : ℚ) + ∑ r ∈ Finset.Icc 5 n, ((r : ℚ)^2/4-r)*l r at h
  have eq : Finset.Icc 2 n = insert 2 (insert 3 (Finset.Icc 4 n)) := by
    ext r
    simp only [Finset.mem_Icc,Finset.mem_insert]
    dsimp [n] at *
    omega
  have e45 : ∑ r ∈ Finset.Icc 4 n, f r = ∑ r ∈ Finset.Icc 5 n, f r := by
    symm
    apply Finset.sum_subset
    · intro r hr
      exact Finset.mem_Icc.mpr ⟨(by have := (Finset.mem_Icc.mp hr).1; omega),(Finset.mem_Icc.mp hr).2⟩
    · intro r hr nr
      have r4 : r = 4 := by
        have hh := Finset.mem_Icc.mp hr
        by_contra! ne
        exact nr (Finset.mem_Icc.mpr ⟨by omega,hh.2⟩)
      subst r
      norm_num [f]
  have tail : ∑ r ∈ Finset.Icc 5 n, f r =
      4*(∑ r ∈ Finset.Icc 5 n, ((r : ℚ)^2/4-r)*l r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    dsimp [f]
    ring
  have split : ∑ r ∈ Finset.Icc 2 n, f r =
      -4*l 2-3*l 3 + 4*(∑ r ∈ Finset.Icc 5 n, ((r : ℚ)^2/4-r)*l r) := by
    have h3 : 3 ∉ Finset.Icc 4 n := by simp
    have h2 : 2 ∉ insert 3 (Finset.Icc 4 n) := by simp
    rw [eq, Finset.sum_insert h2,Finset.sum_insert h3,e45,tail]
    norm_num [f]
    ring
  have pairs : ∑ r ∈ Finset.Icc 2 n, (r.choose 2 : ℚ)*l r = (n.choose 2 : ℚ) := by
    dsimp only [n,l]
    exact_mod_cast prove_claim_1 P
  have inc : (∑ x ∈ P, ((linesThrough P x).card : ℚ)) = ∑ r ∈ Finset.Icc 2 n, (r : ℚ)*l r := by
    dsimp only [n,l]
    exact_mod_cast prove_claim_2 P
  have tot : ∑ r ∈ Finset.Icc 2 n, f r =
      2*(n.choose 2 : ℚ) - 3*(∑ x ∈ P, ((linesThrough P x).card : ℚ)) := by
    rw [← pairs,inc,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [Nat.cast_choose_two]
    dsimp [f]
    ring
  rw [Nat.cast_choose_two] at tot
  change ((n : ℚ)*((n : ℚ)+3)) ≤ _
  linarith [split,tot]

theorem weakDirac_of_langer (hLanger : claim_5) : claim_6 := by
  intro P hnc
  let n := P.card
  have hn : 3 ≤ n := noncollinear_card hnc
  let target := (n+2)/3+1
  by_cases large : ∃ L ∈ determinedLines P, target ≤ (pointsOn P L).card
  · obtain ⟨L,hL,h⟩ := large
    obtain ⟨x,hx,off⟩ := outside_line_exists hnc hL
    exact ⟨x,hx,h.trans (outside_point_incidence_lower hL hx off)⟩
  have few : ∀ a b : AuditPlane, a ≠ b →
      (pointsOn P (affineSpan ℝ ({a,b} : Set AuditPlane))).card ≤ (2*n)/3 := by
    intro a b _
    let L := affineSpan ℝ ({a,b} : Set AuditPlane)
    by_cases hs : 2 ≤ (pointsOn P L).card
    · obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (pointsOn P L).card)
      have hmem (z : AuditPlane) (hz : z ∈ pointsOn P L) : z ∈ P ∧ z ∈ L := by
        simpa [pointsOn] using hz
      have eq : affineSpan ℝ ({u,v} : Set AuditPlane) = L := by
        have col := collinear_insert_insert_of_mem_affineSpan_pair (hmem u hu).2 (hmem v hv).2
        have h₁ := col.affineSpan_eq_of_ne (p₁ := u) (p₂ := v) (by simp) (by simp) ne
        have h₂ := col.affineSpan_eq_of_ne (p₁ := a) (p₂ := b) (by simp) (by simp) (by assumption)
        exact h₁.trans h₂.symm
      have hL : L ∈ determinedLines P := eq ▸ pair_line_mem (hmem u hu).1 (hmem v hv).1 ne
      have bound : (pointsOn P L).card < target := lt_of_not_ge (fun h => large ⟨L,hL,h⟩)
      dsimp [target] at bound
      change (pointsOn P L).card ≤ _
      omega
    · change (pointsOn P L).card ≤ _
      omega
  have total := langer_inequality_implies_total hn (hLanger P few)
  obtain ⟨x,hx,max⟩ := P.exists_max_image (fun x => (linesThrough P x).card)
    (Finset.card_pos.mp (by change 0 < n; omega))
  let D := (linesThrough P x).card
  have upper : ∑ y ∈ P, ((linesThrough P y).card : ℚ) ≤ (n : ℚ)*D := by
    calc
      _ ≤ ∑ _ ∈ P, (D : ℚ) := Finset.sum_le_sum fun y hy => by exact_mod_cast max y hy
      _ = _ := by simp [n]
  have pos : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hle : (n : ℚ)*((n : ℚ)+3) ≤ (n : ℚ)*(3*(D : ℚ)) := by
    change (n : ℚ)*((n : ℚ)+3) ≤ 3*(∑ x ∈ P, ((linesThrough P x).card : ℚ)) at total
    nlinarith
  have hdQ := le_of_mul_le_mul_left hle pos
  have hd : n+3 ≤ 3*D := by exact_mod_cast hdQ
  refine ⟨x,hx,?_⟩
  change target ≤ D
  dsimp [target]
  omega

end Audit.A2745
