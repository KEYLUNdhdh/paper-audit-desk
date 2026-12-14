import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613

open Finset
open scoped Classical

variable {V W C : Type}

def Apart (G : SimpleGraph V) (A B : V → Bool) : Prop :=
  ∀ u v, G.Adj u v → A u = true → B v = true → False

def Stable (G : SimpleGraph V) (A : V → Bool) : Prop := Apart G A A

def BipOn (G : SimpleGraph V) (S : V → Bool) : Prop :=
  ∃ c : V → Bool, ∀ u v, G.Adj u v → S u = true → S v = true → c u ≠ c v

def joinSet (p : (V → Bool) × (V → Bool)) : V → Bool := fun v => p.1 v || p.2 v

def PairI (G : SimpleGraph V) (p : (V → Bool) × (V → Bool)) : Prop :=
  Stable G p.1 ∧ Stable G p.2

def PairJ (G : SimpleGraph V) (p : (V → Bool) × (V → Bool)) : Prop :=
  Apart G p.1 p.2 ∧ BipOn G (joinSet p)

def wtN [Fintype V] (x : V → Bool) : ℕ := ∑ v, (x v).toNat

def size2 [Fintype V] (p : (V → Bool) × (V → Bool)) : ℕ := wtN p.1 + wtN p.2

theorem bip_of_pair {G : SimpleGraph V} {p : (V → Bool) × (V → Bool)}
    (h : PairI G p) : BipOn G (joinSet p) := by
  refine ⟨p.1, ?_⟩
  intro u v uv hu hv he
  simp only [joinSet, Bool.or_eq_true] at hu hv
  by_cases ha : p.1 u = true
  · exact h.1 u v uv ha (he ▸ ha)
  · exact h.2 u v uv (hu.resolve_left ha) (hv.resolve_left (he ▸ ha))

noncomputable def side (G : SimpleGraph V) (S : V → Bool) : V → Bool :=
  if h : BipOn G S then h.choose else fun _ => false

def flipOn (c : V → Bool) (p : (V → Bool) × (V → Bool)) :
    (V → Bool) × (V → Bool) :=
  (fun v => if c v then p.2 v else p.1 v, fun v => if c v then p.1 v else p.2 v)

noncomputable def swapPair (G : SimpleGraph V) (p : (V → Bool) × (V → Bool)) :=
  flipOn (side G (joinSet p)) p

theorem flip_join (c : V → Bool) (p : (V → Bool) × (V → Bool)) :
    joinSet (flipOn c p) = joinSet p := by
  funext v
  cases h : c v <;> simp [flipOn, joinSet, h, Bool.or_comm]

theorem swap_twice (G : SimpleGraph V) : Function.Involutive (swapPair G) := by
  intro p
  unfold swapPair
  rw [flip_join]
  apply Prod.ext <;> funext v <;> cases h : side G (joinSet p) v <;> simp [flipOn,h]

theorem swap_size [Fintype V] (G : SimpleGraph V) (p : (V → Bool) × (V → Bool)) :
    size2 (swapPair G p) = size2 p := by
  simp only [size2, wtN, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  cases h : side G (joinSet p) v <;> simp [swapPair,flipOn,h,add_comm]

theorem side_ok (G : SimpleGraph V) (S : V → Bool) (h : BipOn G S) :
    ∀ u v, G.Adj u v → S u = true → S v = true → side G S u ≠ side G S v := by
  unfold side
  rw [dite_eq_left h]
  exact h.choose_spec

theorem swap_forward {G : SimpleGraph V} {p : (V → Bool) × (V → Bool)}
    (h : PairI G p) : PairJ G (swapPair G p) := by
  have hb := bip_of_pair h
  refine ⟨?_, by rw [swapPair,flip_join]; exact hb⟩
  intro u v uv hu hv
  have h1 : joinSet p u = true := by
    rw [← flip_join (side G (joinSet p)) p]
    exact by rw [joinSet,Bool.or_eq_true]; exact .inl hu
  have h2 : joinSet p v = true := by
    rw [← flip_join (side G (joinSet p)) p]
    exact by rw [joinSet,Bool.or_eq_true]; exact .inr hv
  have hn := side_ok G _ hb u v uv h1 h2
  cases a : side G (joinSet p) u <;> cases b : side G (joinSet p) v <;>
    simp [swapPair,flipOn,a,b] at hn hu hv
  · exact h.1 u v uv hu hv
  · exact h.2 u v uv hu hv

theorem swap_backward {G : SimpleGraph V} {p : (V → Bool) × (V → Bool)}
    (h : PairJ G p) : PairI G (swapPair G p) := by
  constructor
  · intro u v uv hu hv
    have h1 : joinSet p u = true := by
      rw [← flip_join (side G (joinSet p)) p]
      exact by rw [joinSet,Bool.or_eq_true]; exact .inl hu
    have h2 : joinSet p v = true := by
      rw [← flip_join (side G (joinSet p)) p]
      exact by rw [joinSet,Bool.or_eq_true]; exact .inl hv
    have hn := side_ok G _ h.2 u v uv h1 h2
    cases a : side G (joinSet p) u <;> cases b : side G (joinSet p) v <;>
      simp [swapPair,flipOn,a,b] at hn hu hv
    · exact h.1 u v uv hu hv
    · exact h.1 v u uv.symm hv hu
  · intro u v uv hu hv
    have h1 : joinSet p u = true := by
      rw [← flip_join (side G (joinSet p)) p]
      exact by rw [joinSet,Bool.or_eq_true]; exact .inr hu
    have h2 : joinSet p v = true := by
      rw [← flip_join (side G (joinSet p)) p]
      exact by rw [joinSet,Bool.or_eq_true]; exact .inr hv
    have hn := side_ok G _ h.2 u v uv h1 h2
    cases a : side G (joinSet p) u <;> cases b : side G (joinSet p) v <;>
      simp [swapPair,flipOn,a,b] at hn hu hv
    · exact h.1 v u uv.symm hv hu
    · exact h.1 u v uv hu hv

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∃ e : {p // PairI G p} ≃ {p // PairJ G p}, ∀ p, size2 (e p).val = size2 p.val

theorem prove_claim_1 : claim_1 := by
  intro V inst G
  let e : {p // PairI G p} ≃ {p // PairJ G p} :=
    { toFun := fun p => ⟨swapPair G p.val, swap_forward p.property⟩
      invFun := fun p => ⟨swapPair G p.val, swap_backward p.property⟩
      left_inv := fun p => Subtype.ext (swap_twice G p.val)
      right_inv := fun p => Subtype.ext (swap_twice G p.val) }
  exact ⟨e, fun p => swap_size G p.val⟩

def claim_2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (p : (V → Bool) × (V → Bool)),
    (PairI G p → BipOn G (joinSet p)) ∧
    (BipOn G (joinSet p) →
      BipOn G (joinSet (swapPair G p)) ∧ swapPair G (swapPair G p) = p ∧
      size2 (swapPair G p) = size2 p ∧
      (PairI G p ↔ PairJ G (swapPair G p)) ∧
      (PairJ G p ↔ PairI G (swapPair G p)))

theorem prove_claim_2 : claim_2 := by
  intro V inst G p
  refine ⟨bip_of_pair, fun h => ⟨by rw [swapPair, flip_join]; exact h,
    swap_twice G p, swap_size G p, ⟨swap_forward, ?_⟩, ⟨swap_backward, ?_⟩⟩⟩
  · intro h'
    simpa only [swap_twice G p] using swap_backward h'
  · intro h'
    simpa only [swap_twice G p] using swap_forward h'

def crossG (R : V → W → Prop) : SimpleGraph (V ⊕ W) where
  Adj a b := match a, b with
    | .inl i, .inr j => R i j
    | .inr j, .inl i => R i j
    | _, _ => False
  symm := by constructor; intro x y; cases x <;> cases y <;> exact id
  loopless := by constructor; intro x; cases x <;> exact id

def cover (G : SimpleGraph V) := crossG G.Adj

def completeB (d : ℕ) := crossG (fun (_ _ : Fin d) => True)

def Bip (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

def lr (V W : Type) : V ⊕ W → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem cross_bip (R : V → W → Prop) : Bip (crossG R) (lr V W) := by
  intro u v
  cases u <;> cases v <;> simp [crossG,lr]

noncomputable def deg [Fintype V] (G : SimpleGraph V) (u : V) : ℕ :=
  ∑ v, if G.Adj u v then 1 else 0

def Reg [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop := ∀ u, deg G u = d

noncomputable def poly [Fintype V] (G : SimpleGraph V) (z : ℝ) : ℝ :=
  ∑ a : V → Bool, if Stable G a then z ^ wtN a else 0

noncomputable def nIS [Fintype V] (G : SimpleGraph V) : ℕ :=
  (univ.filter (Stable G)).card

theorem poly_nneg [Fintype V] (G : SimpleGraph V) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ poly G z := by
  apply sum_nonneg
  intro i _
  split
  · exact pow_nonneg hz _
  · exact le_rfl

theorem poly_sum_equiv [Fintype V] [Fintype W] (G : SimpleGraph V) (z : ℝ)
    (e : (V → Bool) ≃ W) (g : W → ℝ)
    (h : ∀ a, (if Stable G a then z ^ wtN a else 0) = g (e a)) :
    poly G z = ∑ x, g x := Fintype.sum_equiv e _ _ h

theorem at_one [Fintype V] (G : SimpleGraph V) : poly G 1 = nIS G := by
  simp [poly,nIS]

theorem split_stable (R : V → W → Prop) (f : V ⊕ W → Bool) :
    Stable (crossG R) f ↔
      ∀ i j, R i j → f (.inl i) = true → f (.inr j) = true → False := by
  constructor
  · exact fun h i j => h (.inl i) (.inr j)
  · intro h u v huv hu hv
    cases u with
    | inl i =>
      cases v with
      | inl k => exact False.elim huv
      | inr j => exact h i j huv hu hv
    | inr j =>
      cases v with
      | inl i => exact h i j huv hv hu
      | inr k => exact False.elim huv

theorem cover_deg [Fintype V] (G : SimpleGraph V) (u : V) :
    deg (cover G) (.inl u) = deg G u ∧ deg (cover G) (.inr u) = deg G u := by
  constructor
  · simp [deg, Fintype.sum_sum_type,cover,crossG]
    exact sum_boole _ _
  · simp [deg, Fintype.sum_sum_type,cover,crossG, G.adj_comm (v := u)]

def claim_3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Bip (cover G) (lr V V) ∧ Fintype.card (V ⊕ V) = 2 * Fintype.card V ∧
    (∀ d, Reg G d → Reg (cover G) d) ∧
    ∃ e : (V ⊕ V → Bool) ≃ ((V → Bool) × (V → Bool)),
      ∀ f, (Stable (cover G) f ↔ Apart G (e f).1 (e f).2) ∧ wtN f = size2 (e f)

theorem prove_claim_3 : claim_3 := by
  intro V inst G
  refine ⟨cross_bip _, by simp [two_mul], ?_, Equiv.sumArrowEquivProdArrow V V Bool, ?_⟩
  · intro d h u
    cases u with
    | inl i => exact (cover_deg G i).1.trans (h i)
    | inr i => exact (cover_deg G i).2.trans (h i)
  · intro f
    exact ⟨split_stable G.Adj f, Fintype.sum_sum_type (fun v => (f v).toNat)⟩

noncomputable def psum [Fintype V] (Q : ((V → Bool) × (V → Bool)) → Prop)
    (z : ℝ) : ℝ := ∑ p, if Q p then z ^ size2 p else 0

def claim_4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (z : ℝ), 0 ≤ z →
    poly (cover G) z = psum (fun p => Apart G p.1 p.2) z ∧
    psum (PairJ G) z ≤ psum (fun p => Apart G p.1 p.2) z ∧
    psum (PairJ G) z = psum (PairI G) z ∧
    psum (PairI G) z = poly G z ^ 2 ∧ poly G z ^ 2 ≤ poly (cover G) z

theorem prove_claim_4 : claim_4 := by
  intro V inst G z hz
  obtain ⟨e, he⟩ := (prove_claim_3 V G).2.2.2
  have h₁ : poly (cover G) z = psum (fun p => Apart G p.1 p.2) z := by
    unfold psum
    apply poly_sum_equiv _ _ e
    intro f
    simp only [(he f).1, (he f).2]
  have h₂ : psum (PairJ G) z ≤ psum (fun p => Apart G p.1 p.2) z := by
    apply sum_le_sum
    intro p _
    by_cases hp : PairJ G p
    · simp [hp,hp.1]
    simp only [ite_eq_right hp]
    split <;> positivity
  have h₃ : psum (PairJ G) z = psum (PairI G) z := by
    symm
    apply Fintype.sum_equiv (show ((V → Bool) × (V → Bool)) ≃ _ from
      ⟨swapPair G, swapPair G, swap_twice G, swap_twice G⟩)
    intro p
    change (if PairI G p then z ^ size2 p else 0) =
      (if PairJ G (swapPair G p) then z ^ size2 (swapPair G p) else 0)
    have iff' : PairI G p ↔ PairJ G (swapPair G p) := by
      refine ⟨swap_forward,fun h => ?_⟩
      simpa only [swap_twice G p] using swap_backward h
    simp only [iff',swap_size]
  have h₄ : psum (PairI G) z = poly G z ^ 2 := by
    rw [psum, Fintype.sum_prod_type, sq, poly, sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    by_cases ha : Stable G a <;> by_cases hb : Stable G b <;>
      simp [PairI,ha,hb,size2,pow_add]
  exact ⟨h₁,h₂,h₃,h₄,by rw [h₁,← h₄,← h₃]; exact h₂⟩

open scoped BigOperators

theorem holder_family [Fintype C] [Nonempty C] (s : Finset W)
    (d : ℕ) (hd : 0 < d) (hs : s.card = d)
    (f : W → C → ℝ) (hf : ∀ j x, 0 ≤ f j x) :
    (𝔼 x, ∏ j ∈ s, (f j x) ^ (d : ℝ)⁻¹) ≤
      ∏ j ∈ s, (𝔼 x, f j x) ^ (d : ℝ)⁻¹ := by
  let a (j : W) := 𝔼 x, f j x
  have ha : ∀ j, 0 ≤ a j := fun j => expect_nonneg fun x _ => hf j x
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hw : (∑ _j ∈ s, (d : ℝ)⁻¹) = 1 := by
    simp [hs, hd'.ne']
  by_cases hn : ∀ j ∈ s, 0 < a j
  · apply (div_le_one (prod_pos fun j hj => Real.rpow_pos_of_pos (hn j hj) _)).mp
    rw [expect_div]
    calc
      _ ≤ 𝔼 x, ∑ j ∈ s, (d : ℝ)⁻¹ * (f j x / a j) := by
        apply expect_le_expect
        intro x _
        rw [← prod_div_distrib]
        have hm := Real.geom_mean_le_arith_mean_weighted s (fun _ => (d : ℝ)⁻¹)
          (fun j => f j x / a j) (fun _ _ => by positivity) hw
          (fun j _ => div_nonneg (hf j x) (ha j))
        refine le_trans (le_of_eq ?_) hm
        apply prod_congr rfl
        intro j _
        exact (Real.div_rpow (hf j x) (ha j) _).symm
      _ = 1 := by
        rw [expect_sum_comm]
        refine Eq.trans (sum_congr rfl ?_) hw
        intro j hj
        rw [← mul_expect, ← expect_div, show (𝔼 x, f j x) = a j from rfl,
          div_self (hn j hj).ne', mul_one]
  · push Not at hn
    obtain ⟨j,hj,hz⟩ := hn
    have hz' : (𝔼 x, f j x) = 0 := le_antisymm hz (ha j)
    have he := (expect_eq_zero_iff_of_nonneg (s := univ) (fun x _ => hf j x)).mp hz'
    have hzero : (𝔼 x, ∏ k ∈ s, (f k x) ^ (d : ℝ)⁻¹) = 0 := by
      apply expect_eq_zero
      intro x hx
      exact prod_eq_zero hj (by rw [he x hx, Real.zero_rpow (by positivity)])
    rw [hzero]
    exact prod_nonneg fun k _ => Real.rpow_nonneg (ha k) _

noncomputable def swapCoordinate (i : V) (C : Type) : ((V → C) × C) ≃ ((V → C) × C) :=
  let t : ((V → C) × C) → ((V → C) × C) := fun p => (Function.update p.1 i p.2,p.1 i)
  have invol : Function.Involutive t := by
    rintro ⟨x,y⟩
    simp [t]
  ⟨t,t,invol,invol⟩

theorem refresh [Fintype V] [Fintype C] [Nonempty C] (i : V) (f : (V → C) → ℝ) :
    (𝔼 x, 𝔼 y, f (Function.update x i y)) = 𝔼 x, f x := by
  have h := Fintype.sum_equiv (swapCoordinate i C)
    (fun p => f (Function.update p.1 i p.2)) (fun p => f p.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  simp only [Fintype.expect_eq_sum_div_card,← sum_div,h]
  have hc : (Fintype.card C : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hc]

theorem one_step [Fintype C] [Nonempty C] [Fintype W] (R : W → Prop)
    (d : ℕ) (hd : 0 < d) (hs : (univ.filter R).card = d) (f : W → C → ℝ)
    (hf : ∀ j x, 0 ≤ f j x) (hg : ∀ j, ¬ R j → ∀ x y, f j x = f j y) :
    (𝔼 x, ∏ j, (f j x) ^ (d : ℝ)⁻¹) ≤ ∏ j, (𝔼 x, f j x) ^ (d : ℝ)⁻¹ := by
  let A := univ.filter R
  let B := univ.filter (fun j => ¬ R j)
  have he (x : C) : (∏ j, (f j x) ^ (d : ℝ)⁻¹) =
      (∏ j ∈ A, (f j x) ^ (d : ℝ)⁻¹) * ∏ j ∈ B, (𝔼 y, f j y) ^ (d : ℝ)⁻¹ := by
    rw [← prod_filter_mul_prod_filter_not univ R]
    congr 1
    apply prod_congr rfl
    intro j hj
    have hc : (𝔼 y, f j y) = f j x := by
      simp_rw [show ∀ y, f j y = f j x from fun y => hg j (mem_filter.mp hj).2 y x]
      exact Fintype.expect_const _
    rw [hc]
  simp_rw [he]
  rw [← expect_mul, ← prod_filter_mul_prod_filter_not univ R (fun j => (𝔼 x, f j x) ^ (d : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_right (holder_family _ d hd hs f hf)
    (prod_nonneg (fun j _ => Real.rpow_nonneg (expect_nonneg fun x _ => hf j x) _))

theorem finner [Fintype V] [Fintype W] [Fintype C] [Nonempty C]
    (R : V → W → Prop) (d : ℕ) (hd : 0 < d)
    (hR : ∀ i, (univ.filter (R i)).card = d)
    (s : Finset V) (f : W → (V → C) → ℝ) (hf : ∀ j x, 0 ≤ f j x)
    (loc : ∀ j x y, (∀ i ∈ s, R i j → x i = y i) → f j x = f j y) :
    (𝔼 x, ∏ j, (f j x) ^ (d : ℝ)⁻¹) ≤ ∏ j, (𝔼 x, f j x) ^ (d : ℝ)⁻¹ := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    let c : V → C := fun _ => Classical.arbitrary C
    have he : ∀ j x, f j x = f j c := fun j x => loc j x c (by simp)
    simp only [he, Fintype.expect_const, le_refl]
  | @insert i s hi ih =>
    let g (j : W) (x : V → C) := 𝔼 y, f j (Function.update x i y)
    have hg : ∀ j x, 0 ≤ g j x := fun j x => expect_nonneg fun y _ => hf j _
    have hloc : ∀ j x y, (∀ k ∈ s, R k j → x k = y k) → g j x = g j y := by
      intro j x y h
      apply expect_congr rfl
      intro t _
      apply loc
      intro k hk hkj
      by_cases eq : k = i
      · simp [eq]
      · simp [Function.update_of_ne eq, h k ((mem_insert.mp hk).resolve_left eq) hkj]
    calc
      _ = 𝔼 x, 𝔼 y, ∏ j, (f j (Function.update x i y)) ^ (d : ℝ)⁻¹ :=
        (refresh i (fun x => ∏ j, (f j x) ^ (d : ℝ)⁻¹)).symm
      _ ≤ 𝔼 x, ∏ j, (g j x) ^ (d : ℝ)⁻¹ := by
        apply expect_le_expect
        intro x _
        refine one_step (R i) d hd (hR i) (fun j y => f j (Function.update x i y))
          (fun j y => hf j _) ?_
        intro j hj a b
        apply loc
        intro k _ hk
        have hne : k ≠ i := by rintro rfl; contradiction
        simp [Function.update_of_ne hne]
      _ ≤ ∏ j, (𝔼 x, g j x) ^ (d : ℝ)⁻¹ := ih g hg hloc
      _ = _ := by simp only [g,refresh]

def IsHom (G : SimpleGraph V) (H : C → C → Prop) (f : V → C) : Prop :=
  ∀ i j, G.Adj i j → H (f i) (f j)

noncomputable def Z [Fintype V] [Fintype C] (G : SimpleGraph V) (H : C → C → Prop)
    (w : V → C → ℝ) : ℝ :=
  ∑ f : V → C, if IsHom G H f then ∏ i, w i (f i) else 0

noncomputable def Z₂ [Fintype V] [Fintype C] (G : SimpleGraph V) (H : C → C → Prop)
    (c : V → Bool) (a b : C → ℝ) : ℝ := Z G H (fun v => if c v then b else a)

theorem Z_nonneg [Fintype V] [Fintype C] (G : SimpleGraph V) (H : C → C → Prop)
    (w : V → C → ℝ) (hw : ∀ i x, 0 ≤ w i x) : 0 ≤ Z G H w := by
  apply sum_nonneg
  intro f _
  split
  · exact prod_nonneg fun i _ => hw i _
  · exact le_rfl

theorem Z₂_nonneg [Fintype V] [Fintype C] (G : SimpleGraph V) (H : C → C → Prop)
    (c : V → Bool) {a b : C → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) :
    0 ≤ Z₂ G H c a b := by
  apply Z_nonneg
  intro i x
  split
  · exact hb x
  · exact ha x

theorem Z_reindex [Fintype V] [Fintype W] [Fintype C] (G : SimpleGraph V)
    (H : C → C → Prop) (w : V → C → ℝ)
    (e : (V → C) ≃ W) (g : W → ℝ)
    (h : ∀ f, (if IsHom G H f then ∏ i, w i (f i) else 0) = g (e f)) :
    Z G H w = ∑ x, g x := Fintype.sum_equiv e _ _ h

theorem Z_congr [Fintype V] [Fintype W] [Fintype C] (G : SimpleGraph V)
    (G' : SimpleGraph W) (H : C → C → Prop) (w : V → C → ℝ) (w' : W → C → ℝ)
    (e : V ≃ W) (he : ∀ u v, G.Adj u v ↔ G'.Adj (e u) (e v))
    (hw : ∀ u, w u = w' (e u)) : Z G H w = Z G' H w' := by
  symm
  apply Z_reindex _ _ _ (Equiv.arrowCongr e.symm (Equiv.refl C))
  intro f
  have heq : IsHom G' H f ↔ IsHom G H (fun i => f (e i)) := by
    constructor
    · exact fun h i j hij => h _ _ ((he i j).mp hij)
    · intro h i j
      obtain ⟨u,rfl⟩ := e.surjective i
      obtain ⟨v,rfl⟩ := e.surjective j
      exact fun h' => h _ _ ((he u v).mpr h')
  by_cases hom : IsHom G' H f
  · change _ = if IsHom G H (fun i => f (e i)) then ∏ i, w i (f (e i)) else 0
    rw [ite_eq_left hom,ite_eq_left (heq.mp hom)]
    exact (Fintype.prod_equiv e _ _ (by intro i; rw [hw])).symm
  · change _ = if IsHom G H (fun i => f (e i)) then ∏ i, w i (f (e i)) else 0
    rw [ite_eq_right hom,ite_eq_right (mt heq.mpr hom)]

noncomputable def star [Fintype C] (S : V → Prop) (H : C → C → Prop)
    (b : C → ℝ) (x : V → C) : ℝ :=
  ∑ c, if ∀ i, S i → H (x i) c then b c else 0

theorem star_nonneg [Fintype C] (S : V → Prop) (H : C → C → Prop)
    {b : C → ℝ} (hb : ∀ x, 0 ≤ b x) (x : V → C) : 0 ≤ star S H b x := by
  apply sum_nonneg
  intro c _
  split
  · exact hb c
  · exact le_rfl

theorem cross_Z [Fintype V] [Fintype W] [Fintype C] (R : V → W → Prop)
    (H : C → C → Prop) (hsym : ∀ i j, H i j → H j i) (a b : C → ℝ) :
    Z₂ (crossG R) H (lr V W) a b =
      ∑ x : V → C, (∏ i, a (x i)) * ∏ j, star (fun i => R i j) H b x := by
  let F (p : (V → C) × (W → C)) : ℝ :=
    (∏ i, a (p.1 i)) * ∏ j, if ∀ i, R i j → H (p.1 i) (p.2 j) then b (p.2 j) else 0
  trans ∑ p, F p
  · unfold Z₂
    apply Z_reindex _ _ _ (Equiv.sumArrowEquivProdArrow V W C)
    intro f
    have he : IsHom (crossG R) H f ↔ ∀ j i, R i j → H (f (.inl i)) (f (.inr j)) := by
      constructor
      · exact fun h j i => h (.inl i) (.inr j)
      · intro h u v huv
        cases u with
        | inl i =>
          cases v with
          | inl k => exact False.elim huv
          | inr j => exact h j i huv
        | inr j =>
          cases v with
          | inl i => exact hsym _ _ (h j i huv)
          | inr k => exact False.elim huv
    rw [Fintype.prod_sum_type]
    let P (j : W) := ∀ i, R i j → H (f (.inl i)) (f (.inr j))
    by_cases hh : IsHom (crossG R) H f
    · rw [ite_eq_left hh]
      change _ = (∏ i, a (f (.inl i))) *
        ∏ j, if ∀ i, R i j → H (f (.inl i)) (f (.inr j)) then b (f (.inr j)) else 0
      have h' := he.mp hh
      congr 1
      apply prod_congr rfl
      intro j _
      rw [ite_eq_left (h' j)]
      rfl
    · rw [ite_eq_right hh]
      have h' : ¬ ∀ j, P j := mt he.mpr hh
      push Not at h'
      obtain ⟨j,hj⟩ := h'
      unfold F
      symm
      apply mul_eq_zero_of_right
      apply prod_eq_zero (mem_univ j)
      split
      · exact False.elim (hj (by assumption))
      · rfl
  · rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    unfold star
    rw [Fintype.prod_sum, mul_sum]
    apply sum_congr rfl
    intro y _
    unfold F
    congr 1
    apply prod_congr rfl
    intro j _
    dsimp
    split_ifs <;> rfl

theorem expect_fst [Fintype V] [Fintype W] [Nonempty W] (f : V → ℝ) :
    (𝔼 p : V × W, f p.1) = 𝔼 v, f v := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,
    Fintype.card_prod]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,Nat.cast_mul]
  rw [mul_comm (Fintype.card V : ℝ), mul_div_mul_left _ _ (by positivity)]

theorem expect_restrict [Fintype V] [Fintype C] [Nonempty C]
    (S : V → Prop) (g : ({i // S i} → C) → ℝ) :
    (𝔼 x : V → C, g (fun i => x i.val)) = 𝔼 y, g y := by
  exact (Fintype.expect_equiv (Equiv.piEquivPiSubtypeProd S (fun _ => C)) _
    (fun p => g p.1) (fun _ => rfl)).trans (expect_fst g)

noncomputable def marginal [Fintype V] [Fintype C] (d : ℕ) (S : V → Prop)
    (H : C → C → Prop) (a b : C → ℝ) (x : V → C) :=
  (∏ i ∈ univ.filter S, a (x i)) * (star S H b x) ^ d

theorem marginal_eq [Fintype V] [Fintype C] (d : ℕ) (S : V → Prop)
    (H : C → C → Prop) (a b : C → ℝ) (x : V → C) :
    marginal d S H a b x =
      marginal d (fun _ : {i // S i} => True) H a b (fun i => x i.val) := by
  unfold marginal
  rw [prod_subtype (univ.filter S) (p := S) (by simp)]
  simp only [filter_true]
  congr 2
  apply sum_congr rfl
  intro j _
  simp [Subtype.forall]

theorem marginal_congr [Fintype V] [Fintype W] [Fintype C] (d : ℕ)
    (H : C → C → Prop) (a b : C → ℝ) (e : V ≃ W) (x : W → C) :
    marginal d (fun _ : V => True) H a b (fun i => x (e i)) =
      marginal d (fun _ : W => True) H a b x := by
  simp only [marginal, filter_true]
  congr 1
  · exact Fintype.prod_equiv e _ _ fun _ => rfl
  · congr 1
    unfold star
    apply sum_congr rfl
    intro j _
    have h : (∀ i, H (x (e i)) j) ↔ ∀ k, H (x k) j := (e.surjective.forall (p := fun k => H (x k) j)).symm
    simp [h]

theorem full_sum [Fintype C] (d : ℕ) (H : C → C → Prop) (hsym : ∀ i j, H i j → H j i)
    (a b : C → ℝ) :
    (∑ x : Fin d → C, marginal d (fun _ => True) H a b x) =
      Z₂ (completeB d) H (lr _ _) a b := by
  rw [completeB, cross_Z _ _ hsym]
  simp only [marginal, filter_true,prod_const,card_univ,Fintype.card_fin]
  congr 2
  exact Subsingleton.elim _ _

theorem marginal_mean [Fintype V] [Fintype C] [Nonempty C] (d : ℕ) (S : V → Prop)
    (hS : (univ.filter S).card = d) (H : C → C → Prop)
    (hsym : ∀ i j, H i j → H j i) (a b : C → ℝ) :
    (𝔼 x, marginal d S H a b x) =
      Z₂ (completeB d) H (lr _ _) a b / (Fintype.card C : ℝ) ^ d := by
  simp_rw [marginal_eq d S]
  rw [expect_restrict S]
  let e := Fintype.equivFinOfCardEq ((Fintype.card_subtype S).trans hS)
  trans 𝔼 x : Fin d → C, marginal d (fun _ => True) H a b x
  · symm
    exact Fintype.expect_equiv (Equiv.arrowCongr e.symm (Equiv.refl C)) _ _
      (fun x => (marginal_congr d H a b e x).symm)
  · rw [Fintype.expect_eq_sum_div_card,full_sum _ _ hsym,Fintype.card_fun,Fintype.card_fin,
        Nat.cast_pow]

theorem cross_degs [Fintype V] [Fintype W] (R : V → W → Prop) :
    (∀ i, deg (crossG R) (.inl i) = (univ.filter (R i)).card) ∧
    (∀ j, deg (crossG R) (.inr j) = (univ.filter (fun i => R i j)).card) := by
  constructor
  · intro i
    simp [deg, Fintype.sum_sum_type,crossG]
    exact sum_boole _ _
  · intro j
    simp [deg, Fintype.sum_sum_type,crossG]
    exact sum_boole _ _

theorem reg_both [Fintype V] [Fintype W] {R : V → W → Prop} {d : ℕ}
    (h : Reg (crossG R) d) :
    (∀ i, (univ.filter (R i)).card = d) ∧
    (∀ j, (univ.filter (fun i => R i j)).card = d) := by
  exact ⟨fun i => ((cross_degs R).1 i).symm.trans (h _),
    fun j => ((cross_degs R).2 j).symm.trans (h _)⟩

theorem equal_sides [Fintype V] [Fintype W] {R : V → W → Prop} {d : ℕ} (hd : 0 < d)
    (h : Reg (crossG R) d) : Fintype.card V = Fintype.card W := by
  have h₁ (i : V) : (∑ j, if R i j then 1 else 0 : ℕ) = d :=
    (sum_boole _ _).trans ((reg_both h).1 i)
  have h₂ (j : W) : (∑ i, if R i j then 1 else 0 : ℕ) = d :=
    (sum_boole _ _).trans ((reg_both h).2 j)
  apply Nat.eq_of_mul_eq_mul_right hd
  have he := sum_comm (s := univ) (t := univ) (f := fun (i : V) (j : W) =>
    if R i j then (1:ℕ) else 0)
  simpa only [h₁,h₂,sum_const,smul_eq_mul,card_univ] using he

theorem marginal_product [Fintype V] [Fintype W] [Fintype C] {d : ℕ} (hd : 0 < d)
    {R : V → W → Prop} (hR : Reg (crossG R) d) (H : C → C → Prop)
    {a b : C → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (x : V → C) :
    (∏ j, marginal d (fun i => R i j) H a b x ^ (d : ℝ)⁻¹) =
      (∏ i, a (x i)) * ∏ j, star (fun i => R i j) H b x := by
  have hn (j : W) : 0 ≤ marginal d (fun i => R i j) H a b x :=
    mul_nonneg (prod_nonneg fun i _ => ha _) (pow_nonneg (star_nonneg _ _ hb _) _)
  rw [Real.finsetProd_rpow _ _ (fun j _ => hn j), ← Real.pow_rpow_inv_natCast
    (mul_nonneg (prod_nonneg fun i _ => ha (x i))
      (prod_nonneg fun j _ => star_nonneg (fun i => R i j) H hb x)) hd.ne']
  unfold marginal
  rw [prod_mul_distrib, mul_pow, prod_pow]
  congr 2
  simp_rw [prod_filter]
  rw [prod_comm,← prod_pow]
  apply prod_congr rfl
  intro i _
  rw [← prod_filter,prod_const,(reg_both hR).1 i]

theorem cross_bound [Fintype V] [Fintype W] [Fintype C] [Nonempty C]
    {d : ℕ} (hd : 0 < d) {R : V → W → Prop} (hR : Reg (crossG R) d)
    (H : C → C → Prop) (hsym : ∀ i j, H i j → H j i)
    {a b : C → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    Z₂ (crossG R) H (lr _ _) a b ≤
      Z₂ (completeB d) H (lr _ _) a b ^ ((Fintype.card W : ℝ) / d) := by
  let m (j : W) (x : V → C) := marginal d (fun i => R i j) H a b x
  have mp : ∀ j x, 0 ≤ m j x := fun j x =>
    mul_nonneg (prod_nonneg fun i _ => ha _) (pow_nonneg (star_nonneg _ _ hb _) _)
  have ml : ∀ j x y, (∀ i ∈ (univ : Finset V), R i j → x i = y i) → m j x = m j y := by
    intro j x y h
    unfold m marginal
    congr 1
    · apply prod_congr rfl
      intro i hi
      rw [h i (mem_univ _) (mem_filter.mp hi).2]
    · congr 1
      unfold star
      apply sum_congr rfl
      intro c _
      have he : (∀ i, R i j → H (x i) c) ↔ ∀ i, R i j → H (y i) c := by
        apply forall_congr'
        intro i
        exact imp_congr_ctx Iff.rfl fun hij => by rw [h i (mem_univ _) hij]
      simp only [he]
      split_ifs <;> rfl
  have key := finner R d hd (reg_both hR).1 univ m mp ml
  have mpj (x : V → C) := marginal_product hd hR H ha hb x
  have mm (j : W) := marginal_mean d (fun i => R i j) ((reg_both hR).2 j) H hsym a b
  unfold m at key
  simp_rw [mpj,mm] at key
  rw [Fintype.expect_eq_sum_div_card,← cross_Z _ _ hsym,Fintype.card_fun,
    Nat.cast_pow,equal_sides hd hR,prod_const,card_univ] at key
  have pos : 0 < (Fintype.card C : ℝ) := by positivity
  have hn := Z₂_nonneg (completeB d) H (lr _ _) ha hb
  rw [Real.div_rpow hn (by positivity), Real.pow_rpow_inv_natCast pos.le hd.ne',
    div_pow,div_le_div_iff_of_pos_right (by positivity)] at key
  rw [div_eq_mul_inv,mul_comm (Fintype.card W : ℝ), Real.rpow_mul_natCast hn]
  exact key

theorem congr_reg [Fintype V] [Fintype W] (G : SimpleGraph V) (G' : SimpleGraph W)
    (e : V ≃ W) (he : ∀ u v, G.Adj u v ↔ G'.Adj (e u) (e v))
    {d : ℕ} (h : Reg G' d) : Reg G d := by
  intro i
  rw [← h (e i)]
  unfold deg
  apply Fintype.sum_equiv e
  intro j
  simp only [he]

theorem bip_iso (G : SimpleGraph V) (c : V → Bool) (hc : Bip G c) :
    ∃ (R : {i // c i = false} → {i // ¬ c i = false} → Prop)
      (e : {i // c i = false} ⊕ {i // ¬ c i = false} ≃ V),
      (∀ u v, (crossG R).Adj u v ↔ G.Adj (e u) (e v)) ∧
      (∀ u, lr _ _ u = c (e u)) := by
  refine ⟨fun i j => G.Adj i.val j.val, Equiv.sumCompl (fun i => c i = false), ?_, ?_⟩
  · intro u v
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        refine iff_of_false id (fun hij => hc _ _ hij ?_)
        exact i.property.trans j.property.symm
      | inr j => rfl
    | inr i =>
      cases v with
      | inl j => exact G.adj_comm j.val i.val
      | inr j =>
        refine iff_of_false id (fun hij => hc _ _ hij ?_)
        exact (Bool.eq_true_of_not_eq_false i.property).trans
          (Bool.eq_true_of_not_eq_false j.property).symm
  · intro u
    cases u with
    | inl i => exact i.property.symm
    | inr j => exact (Bool.eq_true_of_not_eq_false j.property).symm

theorem reg_halves [Fintype V] [Fintype W] {d : ℕ} (hd : 0 < d)
    {R : V → W → Prop} (hR : Reg (crossG R) d) :
    Fintype.card (V ⊕ W) = 2 * Fintype.card W := by
  rw [Fintype.card_sum,equal_sides hd hR,two_mul]

theorem Z_empty_domain [Fintype V] [IsEmpty V] [Fintype C] (G : SimpleGraph V)
    (H : C → C → Prop) (w : V → C → ℝ) : Z G H w = 1 := by
  simp [Z,IsHom]

theorem bip_hom [Fintype V] [Fintype C] (G : SimpleGraph V) (c : V → Bool)
    (hc : Bip G c) {d : ℕ} (hd : 0 < d) (hr : Reg G d)
    (H : C → C → Prop) (hsym : ∀ i j, H i j → H j i)
    {a b : C → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    Z₂ G H c a b ≤ Z₂ (completeB d) H (lr _ _) a b ^ ((Fintype.card V : ℝ) / (2*d)) := by
  cases isEmpty_or_nonempty V with
  | inl h => simp [Z₂,Z_empty_domain]
  | inr hv =>
    cases isEmpty_or_nonempty C with
    | inl h =>
      have h0 : Z₂ G H c a b = 0 := by simp [Z₂,Z]
      rw [h0]
      exact Real.rpow_nonneg (Z₂_nonneg _ _ _ ha hb) _
    | inr h =>
      obtain ⟨R,e,he,hl⟩ := bip_iso G c hc
      have hg := congr_reg _ _ e he hr
      have hz : Z₂ (crossG R) H (lr _ _) a b = Z₂ G H c a b :=
        Z_congr _ _ _ _ _ e he (by intro i; rw [hl])
      have hcard := (Fintype.card_congr e).symm.trans (reg_halves hd hg)
      rw [← hz,hcard,Nat.cast_mul,Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num)]
      exact cross_bound hd hg H hsym ha hb

noncomputable def homCount [Fintype V] [Fintype C] (G : SimpleGraph V)
    (H : C → C → Prop) := (univ.filter (IsHom G H)).card

theorem biweight_aux :
  ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V) (c : V → Bool), Bip G c →
    ∀ d, 0 < d → Reg G d → ∀ H : C → C → Prop, (∀ i j, H i j → H j i) →
    ∀ a b : C → ℝ, (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    Z₂ G H c a b ≤ Z₂ (completeB d) H (lr _ _) a b ^ ((Fintype.card V : ℝ) / (2*d)) := by
  intro V C fv fc G c hc d hd hr H hs a b ha hb
  exact bip_hom G c hc hd hr H hs (fun i => (ha i).le) (fun i => (hb i).le)

theorem mono_activity [Fintype V] [Fintype C] (G : SimpleGraph V) (H : C → C → Prop)
    (c : V → Bool) (a : C → ℝ) : Z₂ G H c a a = Z G H (fun _ => a) := by
  simp [Z₂]

def claim_6 : Prop :=
  ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V), (∃ c, Bip G c) →
    ∀ d, 0 < d → Reg G d → ∀ H : C → C → Prop, (∀ i j, H i j → H j i) →
    ∀ a : C → ℝ, (∀ i, 0 < a i) →
    Z G H (fun _ => a) ≤ Z (completeB d) H (fun _ => a) ^ ((Fintype.card V : ℝ) / (2*d))

theorem prove_claim_6 : claim_6 := by
  rintro V C fv fc G ⟨c,hc⟩ d hd hr H hs a ha
  simpa only [mono_activity] using biweight_aux V C G c hc d hd hr H hs a a ha ha

theorem Z_ones [Fintype V] [Fintype C] (G : SimpleGraph V) (H : C → C → Prop) :
    Z G H (fun _ _ => 1) = homCount G H := by simp [Z,homCount]

def claim_7 : Prop :=
  ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V), (∃ c, Bip G c) →
    ∀ d, 0 < d → Reg G d → ∀ H : C → C → Prop, (∀ i j, H i j → H j i) →
    (homCount G H : ℝ) ≤ (homCount (completeB d) H : ℝ) ^ ((Fintype.card V : ℝ) / (2*d))

theorem prove_claim_7 : claim_7 := by
  intro V C fv fc G hc d hd hr H hs
  simpa only [Z_ones] using prove_claim_6 V C G hc d hd hr H hs (fun _ => 1) (by simp)

def hard (x y : Bool) : Prop := x = true → y = true → False

theorem hard_symm : ∀ x y, hard x y → hard y x := fun _ _ h hy hx => h hx hy

def claim_8 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ x, IsHom G hard x ↔ Stable G x) ∧ homCount G hard = nIS G

theorem prove_claim_8 : claim_8 := by
  intro V fv G
  have h (x) : IsHom G hard x ↔ Stable G x := Iff.rfl
  exact ⟨h, by simp [homCount,nIS,h]⟩

noncomputable def active (z : ℝ) (i : Bool) := z ^ i.toNat

theorem active_nn {z : ℝ} (hz : 0 ≤ z) (i : Bool) : 0 ≤ active z i := pow_nonneg hz _

noncomputable def sideSize [Fintype V] (c x : V → Bool) (s : Bool) :=
  ∑ v, if c v = s then (x v).toNat else 0

noncomputable def poly₂ [Fintype V] (G : SimpleGraph V) (c : V → Bool) (μ z : ℝ) :=
  ∑ x : V → Bool, if Stable G x then μ ^ sideSize c x false * z ^ sideSize c x true else 0

theorem hard_Z [Fintype V] (G : SimpleGraph V) (c : V → Bool) (μ z : ℝ) :
    Z₂ G hard c (active μ) (active z) = poly₂ G c μ z := by
  unfold Z₂ Z poly₂
  apply sum_congr rfl
  intro x _
  have he : IsHom G hard x ↔ Stable G x := Iff.rfl
  by_cases hx : Stable G x
  · rw [ite_eq_left (he.mpr hx),ite_eq_left hx]
    unfold sideSize
    rw [← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib]
    apply prod_congr rfl
    intro v _
    cases h : c v <;> simp [active,h]
  · rw [ite_eq_right (mt he.mp hx),ite_eq_right hx]

theorem poly_diag [Fintype V] (G : SimpleGraph V) (c : V → Bool) (z : ℝ) :
    poly₂ G c z z = poly G z := by
  unfold poly₂ poly
  apply sum_congr rfl
  intro x _
  have hs : sideSize c x false + sideSize c x true = wtN x := by
    unfold sideSize wtN
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases c i <;> simp
  rw [← pow_add,hs]

theorem bool_mass [Fintype V] (μ : ℝ) :
    (∑ x : V → Bool, ∏ i, active μ (x i)) = (1+μ)^Fintype.card V := by
  rw [← Fintype.prod_sum (fun (_ : V) j => active μ j)]
  simp [active,add_comm]

theorem star_bool (x : V → Bool) (z : ℝ) :
    star (fun _ => True) hard (active z) x = if x = (fun _ => false) then 1+z else 1 := by
  simp [star,hard,active,funext_iff]
  split <;> simp [add_comm]

theorem complete_eval (d : ℕ) (μ z : ℝ) :
    poly₂ (completeB d) (lr _ _) μ z = (1+μ)^d + (1+z)^d - 1 := by
  rw [← hard_Z, completeB, cross_Z _ _ hard_symm]
  let _ : DecidableEq (Fin d) := fun i j => Classical.propDecidable (i = j)
  let empty : Fin d → Bool := fun _ => false
  let w (x : Fin d → Bool) := ∏ i, active μ (x i)
  trans ∑ x : Fin d → Bool, (w x + if x = empty then (1+z)^d - 1 else 0)
  · apply sum_congr rfl
    intro x _
    rw [prod_const, card_univ, Fintype.card_fin,star_bool]
    by_cases hx : x = empty
    · subst x
      simp [w,empty,active]
    · simp [hx,empty,w] at *
  · rw [sum_add_distrib]
    have h : (∑ x, w x) = (1+μ)^d := by
      simpa only [Fintype.card_fin] using bool_mass (V := Fin d) μ
    rw [h]
    simp [sub_eq_add_neg,add_assoc]

theorem complete_poly (d : ℕ) (z : ℝ) :
    poly (completeB d) z = 2 * (1+z)^d - 1 := by
  rw [← poly_diag _ (lr _ _),complete_eval,two_mul]

theorem complete_count (d : ℕ) : (nIS (completeB d) : ℝ) = 2^(d+1) - 1 := by
  rw [← at_one,complete_poly,one_add_one_eq_two,pow_succ,mul_comm]

def claim_9 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Bool), Bip G c →
    ∀ d, 0 < d → Reg G d → ∀ μ z : ℝ, 0 ≤ μ → 0 ≤ z →
    poly₂ G c μ z ≤ ((1+μ)^d + (1+z)^d - 1) ^ ((Fintype.card V : ℝ) / (2*d))

theorem prove_claim_9 : claim_9 := by
  intro V fv G c hc d hd hr μ z hμ hz
  simpa only [hard_Z,complete_eval] using
    bip_hom G c hc hd hr hard hard_symm (active_nn hμ) (active_nn hz)

def claim_10 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∃ c, Bip G c) →
    ∀ d, 0 < d → Reg G d → ∀ z : ℝ, 0 ≤ z →
    poly G z ≤ (2*(1+z)^d - 1)^((Fintype.card V : ℝ) / (2*d))

theorem prove_claim_10 : claim_10 := by
  rintro V fv G ⟨c,hc⟩ d hd hr z hz
  simpa only [poly_diag,two_mul] using prove_claim_9 V G c hc d hd hr z z hz hz

def claim_11 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ), 0 < d → Reg G d →
    ∀ z : ℝ, 0 ≤ z →
    poly (cover G) z ≤ poly (completeB d) z ^ ((Fintype.card V : ℝ) / d)

theorem prove_claim_11 : claim_11 := by
  intro V fv G d hd hr z hz
  have hc := prove_claim_3 V G
  have h := prove_claim_10 _ _ ⟨_,hc.1⟩ d hd (hc.2.2.1 d hr) z hz
  rw [hc.2.1,Nat.cast_mul,Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num)] at h
  rwa [complete_poly]

def claim_12 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ), 0 < d → Reg G d →
    ∀ z : ℝ, 0 ≤ z →
    poly G z ≤ poly (completeB d) z ^ ((Fintype.card V : ℝ) / (2*d)) ∧
    poly (completeB d) z ^ ((Fintype.card V : ℝ) / (2*d)) =
      (2*(1+z)^d - 1) ^ ((Fintype.card V : ℝ) / (2*d))

theorem prove_claim_12 : claim_12 := by
  intro V fv G d hd hr z hz
  refine ⟨?_, by rw [complete_poly]⟩
  have h := (prove_claim_4 V G z hz).2.2.2.2.trans (prove_claim_11 V G d hd hr z hz)
  have hn := poly_nneg (completeB d) hz
  apply le_of_sq_le_sq _ (Real.rpow_nonneg hn _)
  rw [← Real.rpow_mul_natCast hn, Nat.cast_ofNat,
    show (Fintype.card V : ℝ) / (2*d) * 2 = (Fintype.card V : ℝ) / d by
      field_simp]
  exact h

def claim_13 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ), 0 < d → Reg G d →
    (nIS G : ℝ) ≤ (nIS (completeB d) : ℝ) ^ ((Fintype.card V : ℝ) / (2*d)) ∧
    (nIS (completeB d) : ℝ) ^ ((Fintype.card V : ℝ) / (2*d)) =
      ((2:ℝ)^(d+1)-1) ^ ((Fintype.card V : ℝ) / (2*d))

theorem prove_claim_13 : claim_13 := by
  intro V fv G d hd hr
  exact ⟨by simpa only [at_one] using (prove_claim_12 V G d hd hr 1 zero_le_one).1,
    by rw [complete_count]⟩

def copies (t : ℕ) (G : SimpleGraph V) : SimpleGraph (Fin t × V) where
  Adj u v := u.1 = v.1 ∧ G.Adj u.2 v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

def copySide (t : ℕ) (c : V → Bool) (i : Fin t × V) := c i.2

theorem hom_copies (t : ℕ) (G : SimpleGraph V) (H : C → C → Prop)
    (f : Fin t × V → C) :
    IsHom (copies t G) H f ↔ ∀ i, IsHom G H (fun v => f (i,v)) := by
  constructor
  · exact fun h i u v huv => h (i,u) (i,v) ⟨rfl,huv⟩
  · rintro h ⟨i,u⟩ ⟨j,v⟩ ⟨he,hg⟩
    change i = j at he
    subst j
    exact h i _ _ hg

theorem Z_copies [Fintype V] [Fintype C] (t : ℕ) (G : SimpleGraph V)
    (H : C → C → Prop) (w : V → C → ℝ) :
    Z (copies t G) H (fun v => w v.2) = (Z G H w) ^ t := by
  let W (f : V → C) := if IsHom G H f then ∏ i, w i (f i) else 0
  trans ∑ x : Fin t → V → C, ∏ i, W (x i)
  · apply Z_reindex _ _ _ (Equiv.curry _ _ _)
    intro f
    rw [hom_copies,Fintype.prod_prod_type]
    by_cases h : ∀ i, IsHom G H (fun v => f (i,v))
    · rw [ite_eq_left h]
      apply prod_congr rfl
      intro i _
      unfold W
      exact (ite_eq_left (h i)).symm
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact (prod_eq_zero (mem_univ i) (by unfold W; exact ite_eq_right hi)).symm
  · rw [← Fintype.prod_sum (fun (_ : Fin t) f => W f),prod_const,card_univ,Fintype.card_fin]
    rfl

theorem hard_poly [Fintype V] (G : SimpleGraph V) (z : ℝ) :
    Z G hard (fun _ => active z) = poly G z := by
  rw [← mono_activity _ _ (fun _ => false),hard_Z,poly_diag]

def claim_14 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ) (z : ℝ),
    poly (copies t G) z = poly G z ^ t

theorem prove_claim_14 : claim_14 := by
  intro V fv G t z
  simpa only [hard_poly] using Z_copies t G hard (fun _ => active z)

theorem reg_copies [Fintype V] {G : SimpleGraph V} (t : ℕ) {d : ℕ} (h : Reg G d) :
    Reg (copies t G) d := by
  rintro ⟨i,u⟩
  rw [← h u]
  unfold deg
  rw [Fintype.sum_prod_type, sum_eq_single i]
  · apply sum_congr rfl
    intro v _
    simp [copies]
  · intro j _ hji
    exact sum_eq_zero fun v _ => ite_eq_right (fun e => hji e.1.symm)
  · simp

theorem bip_copies {G : SimpleGraph V} (t : ℕ) {c : V → Bool} (h : Bip G c) :
    Bip (copies t G) (copySide t c) := fun _ _ e => h _ _ e.2

theorem reg_complete (d : ℕ) : Reg (completeB d) d := by
  intro u
  cases u with
  | inl i => rw [completeB, (cross_degs _).1]; simp
  | inr j => rw [completeB, (cross_degs _).2]; simp

def claim_15 : Prop :=
  ∀ (d t : ℕ), 0 < d →
    Reg (copies t (completeB d)) d ∧
    Bip (copies t (completeB d)) (copySide t (lr _ _)) ∧
    Fintype.card (Fin t × (Fin d ⊕ Fin d)) = 2*d*t ∧
    (∀ z : ℝ, 0 ≤ z → poly (copies t (completeB d)) z =
      (2*(1+z)^d-1) ^ (((2:ℝ)*d*t) / (2*d))) ∧
    (nIS (copies t (completeB d)) : ℝ) =
      ((2:ℝ)^(d+1)-1) ^ (((2:ℝ)*d*t) / (2*d))

theorem prove_claim_15 : claim_15 := by
  intro d t hd
  refine ⟨reg_copies t (reg_complete _),bip_copies t (cross_bip _), ?_, ?_, ?_⟩
  · simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    ring
  · intro z hz
    rw [prove_claim_14,complete_poly,mul_div_cancel_left₀ _ (by positivity),Real.rpow_natCast]
  · rw [← at_one,prove_claim_14,at_one,complete_count,
       mul_div_cancel_left₀ _ (by positivity),Real.rpow_natCast]

theorem bip_even [Fintype V] {G : SimpleGraph V} {d : ℕ} (hd : 0 < d)
    (hr : Reg G d) (hc : ∃ c, Bip G c) :
    2 * (Fintype.card V / 2) = Fintype.card V := by
  obtain ⟨c,hc⟩ := hc
  obtain ⟨R,e,he,_⟩ := bip_iso G c hc
  have hcard := (Fintype.card_congr e).symm.trans
    (reg_halves hd (congr_reg _ _ e he hr))
  omega

theorem expanded_equivalence :
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∃ c, Bip G c) →
    ∀ d, 0 < d → Reg G d → ∀ z : ℝ, 0 ≤ z →
    poly (copies d G) z ≤ poly (copies (Fintype.card V / 2) (completeB d)) z ∧
    (poly (copies d G) z ≤ poly (copies (Fintype.card V / 2) (completeB d)) z ↔
     poly G z ≤ poly (completeB d) z ^ ((Fintype.card V : ℝ) / (2*d))) := by
  intro V fv G hc d hd hr z hz
  have hp := poly_nneg (completeB d) hz
  have hne : (0 : ℝ) < d := by exact_mod_cast hd
  have he : ((Fintype.card V : ℝ) / (2*d)) * d = ↑(Fintype.card V / 2) := by
    have hh : 2 * (↑(Fintype.card V / 2) : ℝ) = Fintype.card V := by
      exact_mod_cast bip_even hd hr hc
    calc
      _ = (Fintype.card V : ℝ) / 2 := by field_simp
      _ = _ := by linarith
  suffices h : poly (copies d G) z ≤ poly (copies (Fintype.card V / 2) (completeB d)) z ↔
      poly G z ≤ poly (completeB d) z ^ ((Fintype.card V : ℝ) / (2*d)) from
    ⟨h.mpr (prove_claim_12 V G d hd hr z hz).1,h⟩
  rw [prove_claim_14,prove_claim_14,← Real.rpow_le_rpow_iff (poly_nneg G hz)
    (Real.rpow_nonneg hp _) hne,← Real.rpow_mul hp,he,Real.rpow_natCast,Real.rpow_natCast]

def claim_16 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∃ c, Bip G c) →
    ∀ d, 0 < d → Reg G d → ∀ z : ℝ, 0 ≤ z →
    ∀ m : ℕ, 2*m = Fintype.card V →
    poly (copies d G) z ≤ poly (copies m (completeB d)) z →
    poly G z ≤ poly (completeB d) z ^ ((Fintype.card V : ℝ) / (2*d))

theorem prove_claim_16 : claim_16 := by
  intro V fv G hc d hd hr z hz m hm hp
  have hm' : m = Fintype.card V / 2 := by omega
  rw [hm'] at hp
  exact (expanded_equivalence V G hc d hd hr z hz).2.mp hp

open Filter Topology

theorem coarse [Fintype V] (G : SimpleGraph V) {d : ℕ} (hd : 0 < d) (hr : Reg G d) :
    (nIS G : ℝ) ≤ (2:ℝ) ^ (((1+(1:ℝ)/d)/2) * Fintype.card V) := by
  have h := prove_claim_13 V G d hd hr
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq : (1:ℝ) ≤ 2^(d+1) := one_le_pow₀ (by norm_num)
  refine (h.1.trans_eq h.2).trans ?_
  calc
    _ ≤ ((2:ℝ)^(d+1)) ^ ((Fintype.card V : ℝ)/(2*d)) :=
      Real.rpow_le_rpow (sub_nonneg.mpr hq) (sub_le_self _ zero_le_one) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      push_cast
      field_simp

def claim_17 : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ), 0 < d → Reg G d →
    (nIS G : ℝ) ≤ (2:ℝ)^(((1:ℝ)/2 + ε d) * Fintype.card V)

theorem prove_claim_17 : claim_17 := by
  refine ⟨fun d => (d:ℝ)⁻¹ / 2, ?_, ?_⟩
  · have h : Tendsto (fun d : ℕ => (d:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using h.div_const (2:ℝ)
  · intro V fv G d hd hr
    simpa [add_div,one_div] using coarse G hd hr

def claim_18 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
    0 < d → Reg G d →
    (nIS G : ℝ) ≤ (2:ℝ)^(((1:ℝ)/2 + K * (d:ℝ)^(-(1:ℝ)/10)) * Fintype.card V)

theorem prove_claim_18 : claim_18 := by
  refine ⟨1/2, by norm_num, ?_⟩
  intro V fv G d hd hr
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hh := Real.rpow_le_rpow_of_exponent_le h (show (-1:ℝ) ≤ -(1:ℝ)/10 by norm_num)
  rw [Real.rpow_neg (by positivity), Real.rpow_one] at hh
  refine (coarse G hd hr).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  rw [one_div]
  linarith

def claim_19 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
    0 < d → Reg G d → (nIS G : ℝ) ≤ (2:ℝ) ^
    ((Fintype.card V : ℝ)/2 * (1 + 1/(d:ℝ) + K/d * Real.sqrt (Real.log d/d)))

theorem prove_claim_19 : claim_19 := by
  refine ⟨1,zero_lt_one,?_⟩
  intro V fv G d hd hr
  refine (coarse G hd hr).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [mul_comm, ← mul_div_assoc, ← div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_add_of_nonneg_right (by positivity)

noncomputable def remTerm (d : ℕ) : ℝ :=
  let x := -((2:ℝ)^(d+1))⁻¹
  x⁻¹ * (Real.log (1+x) - Real.log 1) - 1

theorem remainder_limit : Tendsto remTerm atTop (𝓝 0) := by
  have ht : Tendsto (fun d : ℕ => -((2:ℝ)^(d+1))⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
      simpa only [pow_succ, mul_inv_rev, ← inv_pow,mul_zero,neg_zero] using
        ((hh.const_mul (2:ℝ)⁻¹).neg)
    · exact Eventually.of_forall fun d => show -((2:ℝ)^(d+1))⁻¹ ≠ 0 by
        exact neg_ne_zero.mpr (by positivity)
  have h := ((Real.hasDerivAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto_slope_zero.comp ht)
  unfold remTerm
  simpa [Function.comp_def] using h.sub_const 1

def claim_20 : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ d N : ℕ, 0 < d →
      ((2:ℝ)^(d+1)-1) ^ ((N:ℝ)/(2*d)) =
        (2:ℝ) ^ ((N:ℝ)/2 * (1 + 1/(d:ℝ) - (1+ε d)/((2*Real.log 2)*d*2^d)))

theorem prove_claim_20 : claim_20 := by
  refine ⟨remTerm,remainder_limit,?_⟩
  intro d N hd
  have h₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have hp : 1 < (2:ℝ)^(d+1) := one_lt_pow₀ (by norm_num) (by omega)
  have hq : 0 < (2:ℝ)^(d+1) - 1 := sub_pos.mpr hp
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrem : 1 + remTerm d = -((2:ℝ)^(d+1)) *
      (Real.log ((2:ℝ)^(d+1)-1) - ((d:ℝ)+1)*Real.log 2) := by
    have e : 1 + -((2:ℝ)^(d+1))⁻¹ =
        ((2:ℝ)^(d+1)-1)/2^(d+1) := by field_simp; ring
    unfold remTerm
    dsimp only
    rw [e,Real.log_div hq.ne' (by positivity),Real.log_pow,Real.log_one,inv_neg, inv_inv]
    push_cast
    ring
  refine Real.log_injOn_pos ?_ ?_ ?_
  · apply Set.mem_Ioi.mpr
    positivity
  · apply Set.mem_Ioi.mpr
    positivity
  rw [Real.log_rpow hq, Real.log_rpow (by norm_num : (0:ℝ) < 2),hrem,pow_succ]
  field_simp
  ring

def tri := (⊤ : SimpleGraph (Fin 3))

theorem tri_edge (i j : Fin 3) : tri.Adj i j ↔ i ≠ j := by simp [tri]

theorem tri_reg : Reg tri 2 := by
  intro i
  unfold deg
  fin_cases i <;> simp [Fin.sum_univ_succ,tri]

theorem tri_odd : ¬ ∃ c, Bip tri c := by
  rintro ⟨c,h⟩
  have a := h 0 1 ((tri_edge _ _).mpr (by decide))
  have b := h 1 2 ((tri_edge _ _).mpr (by decide))
  have e := h 2 0 ((tri_edge _ _).mpr (by decide))
  cases hx : c 0 <;> cases hy : c 1 <;> cases hz : c 2 <;> simp_all

theorem only_constants [Fintype V] (G : SimpleGraph V) (v : V)
    (h : ∀ f : V → Bool, IsHom G Eq f → ∀ i, f i = f v) :
    homCount G (Eq : Bool → Bool → Prop) = 2 := by
  let e : {f : V → Bool // IsHom G Eq f} ≃ Bool :=
    { toFun := fun f => f.val v
      invFun := fun b => ⟨fun _ => b,fun _ _ _ => rfl⟩
      left_inv := fun f => Subtype.ext (funext fun i => (h _ f.property i).symm)
      right_inv := fun _ => rfl }
  rw [homCount,← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_bool]

theorem tri_two : homCount tri (Eq : Bool → Bool → Prop) = 2 := by
  apply only_constants tri 0
  intro f h i
  by_cases hi : i = 0
  · rw [hi]
  exact h _ _ ((tri_edge _ _).mpr hi)

theorem bic_two : homCount (completeB 2) (Eq : Bool → Bool → Prop) = 2 := by
  apply only_constants _ (.inl 0)
  intro f h i
  cases i with
  | inl i => exact (h (.inl i) (.inr 0) trivial).trans (h (.inr 0) (.inl 0) trivial)
  | inr j => exact h (.inr j) (.inl 0) trivial

def claim_21 : Prop :=
  ∀ (V C : Type) [Fintype V] [Fintype C] (G : SimpleGraph V), (¬ ∃ c, Bip G c) →
    ∀ d, 0 < d → Reg G d → ∀ H : C → C → Prop, (∀ i j, H i j → H j i) →
    ∀ a : C → ℝ, (∀ i, 0 < a i) →
    Z G H (fun _ => a) ≤ Z (completeB d) H (fun _ => a) ^ ((Fintype.card V : ℝ) / (2*d))

theorem refute_claim_21 : ¬ claim_21 := by
  intro h
  have hb := h _ Bool tri tri_odd 2 (by decide) tri_reg Eq (fun _ _ he => he.symm)
    (fun _ => 1) (fun _ => zero_lt_one)
  rw [Z_ones,Z_ones,tri_two,bic_two,Fintype.card_fin] at hb
  have hh := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num)
    (show (3:ℝ)/(2*2) < 1 by norm_num)
  rw [Real.rpow_one] at hh
  push_cast at hb
  exact (not_lt_of_ge hb) hh

abbrev Hue := Fin 3
abbrev Vec3 := Hue → ℤ
abbrev Hex := (Fin 3) ⊕ (Fin 3)
abbrev Coloring (G : SimpleGraph V) := {f : V → Hue // IsHom G (fun i j => i ≠ j) f}

def mult [Fintype V] (f : V → Hue) (c : Hue) : ℕ :=
  ∑ v, if f v = c then 1 else 0

def profile [Fintype V] (f : V → Hue) (a : ℤ) : Vec3 :=
  fun c => (mult f c : ℤ) - a

def triWords (x : (Fin 3) → Hue) : Prop :=
  x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0

theorem tri_word (x : (Fin 3) → Hue) :
    IsHom tri (fun i j => i ≠ j) x ↔ triWords x := by
  constructor
  · exact fun h => ⟨h _ _ ((tri_edge 0 1).mpr (by decide)),
      h _ _ ((tri_edge 1 2).mpr (by decide)),h _ _ ((tri_edge 2 0).mpr (by decide))⟩
  · rintro ⟨h₀,h₁,h₂⟩ i j hij
    rw [tri_edge] at hij
    fin_cases i <;> fin_cases j <;> first | exact h₀ | exact h₁ | exact h₂ | exact Ne.symm h₀ | exact Ne.symm h₁ | exact Ne.symm h₂ | exact False.elim (hij rfl)

theorem tri_mult (f : Coloring tri) (c : Hue) : mult f.val c = 1 := by
  have hi : Function.Injective f.val := by
    intro i j he
    by_contra h
    exact f.property i j ((tri_edge _ _).mpr h) he
  obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.mp hi) c
  simp [mult,hi.eq_iff]

noncomputable def seqColor (G : SimpleGraph V) (n : ℕ) :
    Coloring (copies n G) ≃ (Fin n → Coloring G) where
  toFun f i := ⟨fun v => f.val (i,v),(hom_copies n G _ _).mp f.property i⟩
  invFun x := ⟨fun p => (x p.1).val p.2,(hom_copies n G _ _).mpr fun i => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mult_copies [Fintype V] (G : SimpleGraph V) (n : ℕ) (f : Coloring (copies n G))
    (c : Hue) : mult f.val c = ∑ i, mult ((seqColor G n f i).val) c :=
  Fintype.sum_prod_type _

theorem tri_copies_mult (n : ℕ) (f : Coloring (copies n tri)) (c : Hue) :
    mult f.val c = n := by simp [mult_copies,tri_mult]

abbrev RGB := Hue × Hue × Hue

def word (r : RGB) : (Fin 3) → Hue := ![r.1,r.2.1,r.2.2]

def wordEquiv : ((Fin 3) → Hue) ≃ RGB where
  toFun f := (f 0, f 1, f 2)
  invFun := word
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv r := rfl

theorem tri_count : Fintype.card (Coloring tri) = 6 := by
  change Fintype.card {f : (Fin 3) → Hue // IsHom tri (fun i j => i ≠ j) f} = 6
  rw [Fintype.card_subtype]
  have hh : (univ.filter (IsHom tri (fun i j : Hue => i ≠ j))).card =
      ∑ r : RGB, if r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.2.2 ≠ r.1 then 1 else 0 := by
    rw [card_filter]
    apply Fintype.sum_equiv wordEquiv
    intro f
    rw [tri_word]
    simp [triWords,wordEquiv]
    congr 1
  rw [hh]
  decide

theorem tri_count_seq (n : ℕ) : Fintype.card (Coloring (copies n tri)) = 6^n := by
  rw [Fintype.card_congr (seqColor tri n),Fintype.card_fun,Fintype.card_fin,tri_count]

def xyCheck (p : RGB × RGB) : Bool :=
  let a := p.1.1
  let b := p.1.2.1
  let c := p.1.2.2
  let x := p.2.1
  let y := p.2.2.1
  let z := p.2.2.2
  a != y && a != z && b != x && b != z && c != x && c != y

def hits (r : RGB) (i : Hue) : ℕ :=
  (if r.1 = i then 1 else 0) + ((if r.2.1 = i then 1 else 0) +
    (if r.2.2 = i then 1 else 0))

def delta3 (p : RGB × RGB) (i : Hue) : ℤ :=
  ((hits p.1 i + hits p.2 i : ℕ) : ℤ) - 2

def named6 (f : Hex → Hue) : RGB × RGB :=
  (wordEquiv (fun i => f (.inl i)),wordEquiv (fun j => f (.inr j)))

def hexEquiv : (Hex → Hue) ≃ RGB × RGB :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr wordEquiv wordEquiv)

theorem hex_words (f : Hex → Hue) :
    IsHom (cover tri) (fun i j => i ≠ j) f ↔ xyCheck (named6 f) = true := by
  simp only [xyCheck, named6, wordEquiv, Bool.and_eq_true,
    bne_iff_ne]
  constructor
  · intro h
    exact ⟨⟨⟨⟨⟨h (.inl 0) (.inr 1) ((tri_edge _ _).mpr (by decide)),
      h (.inl 0) (.inr 2) ((tri_edge _ _).mpr (by decide))⟩,
      h (.inl 1) (.inr 0) ((tri_edge _ _).mpr (by decide))⟩,
      h (.inl 1) (.inr 2) ((tri_edge _ _).mpr (by decide))⟩,
      h (.inl 2) (.inr 0) ((tri_edge _ _).mpr (by decide))⟩,
      h (.inl 2) (.inr 1) ((tri_edge _ _).mpr (by decide))⟩
  · rintro ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,g⟩
    have h : ∀ i j, tri.Adj i j → f (.inl i) ≠ f (.inr j) := by
      intro i j ht
      rw [tri_edge] at ht
      fin_cases i <;> fin_cases j <;> first | assumption | exact False.elim (ht rfl)
    intro u v uv
    cases u <;> cases v
    · exact False.elim uv
    · exact h _ _ uv
    · exact Ne.symm (h _ _ uv)
    · exact False.elim uv

theorem hex_profile (f : Hex → Hue) : profile f 2 = delta3 (named6 f) := by
  funext i
  simp only [profile,mult,Fintype.sum_sum_type,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

abbrev Chips := Coloring (cover tri)
abbrev Tile (v : Vec3) := {f : Chips // profile f.val 2 = v}

def goodTile (p : RGB × RGB) (v : Vec3) : Bool :=
  xyCheck p && delta3 p 0 == v 0 && delta3 p 1 == v 1 && delta3 p 2 == v 2

theorem good_iff (f : Hex → Hue) (v : Vec3) :
    (IsHom (cover tri) (fun i j => i ≠ j) f ∧ profile f 2 = v) ↔
      goodTile (hexEquiv f) v = true := by
  have hd : delta3 (named6 f) = v ↔
      delta3 (named6 f) 0 = v 0 ∧ delta3 (named6 f) 1 = v 1 ∧ delta3 (named6 f) 2 = v 2 := by
    constructor
    · intro e
      simp [e]
    · rintro ⟨h₀,h₁,h₂⟩
      funext i
      fin_cases i <;> assumption
  rw [hex_words,hex_profile,hd]
  change _ ↔ goodTile (named6 f) v = true
  simp [goodTile,and_assoc]

def total3 (f : Hue → ℕ) := f 0 + (f 1 + f 2)

def tabulate (v : Vec3) :=
  total3 fun a => total3 fun b => total3 fun c =>
  total3 fun i => total3 fun j => total3 fun k =>
    (goodTile ((a,b,c),(i,j,k)) v).toNat

theorem tab_eq (v : Vec3) : Fintype.card (Tile v) = tabulate v := by
  let e : Tile v ≃ {p : RGB × RGB // goodTile p v = true} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun f : Hex → Hue => profile f 2 = v)).trans
      (Equiv.subtypeEquiv hexEquiv (fun x => good_iff x v))
  rw [Fintype.card_congr e,Fintype.card_subtype,card_filter]
  have hp (p : RGB × RGB) :
      (if goodTile p v = true then 1 else 0 : ℕ) = (goodTile p v).toNat := by
    cases goodTile p v <;> rfl
  simp_rw [hp,Fintype.sum_prod_type]
  have hu (g : Hue → ℕ) : (∑ i, g i) = total3 g := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  simp_rw [hu]
  rfl

theorem hex_count : Fintype.card (Tile 0) = 24 := by
  rw [tab_eq]
  decide

def dir6 : Fin 6 → Vec3 :=
  ![![1,-1,0], ![1,0,-1], ![0,1,-1], ![-1,1,0], ![-1,0,1], ![0,-1,1]]

theorem tile_other (i : Fin 6) : Fintype.card (Tile (dir6 i)) = 6 := by
  rw [tab_eq]
  fin_cases i <;> decide

theorem dir_ne : ∀ i, dir6 i ≠ 0 := by decide
theorem dir_inj : ∀ i j, dir6 i = dir6 j → i = j := by decide
theorem dir_neg : ∀ i, -dir6 i = dir6 (i+3) := by decide
theorem dir_left : ∀ i, dir6 i - dir6 (i+1) = dir6 (i-1) := by decide
theorem dir_right : ∀ i, dir6 i - dir6 (i-1) = dir6 (i+1) := by decide

abbrev Path6 (n : ℕ) (v : Vec3) :=
  {x : Fin n → Chips // ∑ i, profile (x i).val 2 = v}

noncomputable def pathCount (n : ℕ) (v : Vec3) := Fintype.card (Path6 n v)

theorem hit_bound {U : Type} [Fintype U] (n : ℕ) (w : Vec3) (s : U → Vec3)
    (hs : Function.Injective s) :
    (∑ i, pathCount n (s i) * Fintype.card (Tile (w - s i))) ≤ pathCount (n+1) w := by
  let A := fun i => Path6 n (s i) × Tile (w - s i)
  let e : (Σ i, A i) → Path6 (n+1) w := fun p =>
    ⟨Fin.cons p.2.2.val p.2.1.val, by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, p.2.2.property, p.2.1.property,sub_add_cancel]⟩
  have hi : Function.Injective e := by
    rintro ⟨i,x,u⟩ ⟨j,y,v⟩ he
    have hh := congrArg Subtype.val he
    have hxy : x.val = y.val := by
      funext k
      simpa [e] using congrFun hh k.succ
    have huv : u.val = v.val := by simpa [e] using congrFun hh 0
    have hij : i = j := hs (by rw [← x.property,hxy,y.property])
    subst j
    have h₁ : x = y := Subtype.ext hxy
    have h₂ : u = v := Subtype.ext huv
    rw [h₁,h₂]
  simpa only [Fintype.card_sigma,A,Fintype.card_prod,pathCount] using
    Fintype.card_le_of_injective e hi

def near6 (i : Fin 6) : Fin 4 → Vec3 := ![0,dir6 i,dir6 (i+1),dir6 (i-1)]

theorem near6_inj : ∀ i j k, near6 i j = near6 i k → j = k := by decide

def circle : Option (Fin 6) → Vec3 := fun o => Option.elim o 0 dir6

theorem circle_inj : Function.Injective circle := by
  intro i j h
  cases i <;> cases j
  · rfl
  · exact False.elim (dir_ne _ h.symm)
  · exact False.elim (dir_ne _ h)
  · exact congrArg _ (dir_inj _ _ h)

theorem path_center (n b : ℕ) (hb : ∀ i, b ≤ pathCount n (dir6 i)) :
    24 * pathCount n 0 + 36*b ≤ pathCount (n+1) 0 := by
  refine le_trans ?_ (hit_bound n 0 circle circle_inj)
  rw [Fintype.sum_option]
  simp only [circle,Option.elim_none,Option.elim_some,sub_zero,zero_sub,hex_count,dir_neg,tile_other]
  have h : (∑ _i : Fin 6, b*6) ≤ ∑ i, pathCount n (dir6 i) * 6 :=
    sum_le_sum fun i _ => Nat.mul_le_mul_right 6 (hb i)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  omega

theorem path_neighbor (n b : ℕ) (hb : ∀ i, b ≤ pathCount n (dir6 i)) (i : Fin 6) :
    6 * pathCount n 0 + 36*b ≤ pathCount (n+1) (dir6 i) := by
  refine le_trans ?_ (hit_bound n (dir6 i) (near6 i) (near6_inj i))
  rw [show ∀ g : Fin 4 → ℕ, ∑ i, g i = g 0 + g 1 + g 2 + g 3 by
    intro g; simp [Fin.sum_univ_succ,add_assoc]]
  change _ ≤ pathCount n 0 * Fintype.card (Tile (dir6 i - 0)) +
    pathCount n (dir6 i) * Fintype.card (Tile (dir6 i - dir6 i)) +
    pathCount n (dir6 (i+1)) * Fintype.card (Tile (dir6 i - dir6 (i+1))) +
    pathCount n (dir6 (i-1)) * Fintype.card (Tile (dir6 i - dir6 (i-1)))
  simp only [sub_zero, sub_self, dir_left, dir_right,hex_count,tile_other]
  have h := hb i
  have h' := hb (i+1)
  have h'' := hb (i-1)
  omega

def walks : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => (24*(walks n).1 + 36*(walks n).2,6*(walks n).1 + 36*(walks n).2)

theorem paths_lower (n : ℕ) :
    (walks n).1 ≤ pathCount n 0 ∧ ∀ i, (walks n).2 ≤ pathCount n (dir6 i) := by
  induction n with
  | zero =>
    have hw : Nonempty (Path6 0 0) := ⟨⟨Fin.elim0,by simp⟩⟩
    exact ⟨Fintype.card_pos,fun i => Nat.zero_le _⟩
  | succ n ih =>
    constructor
    · apply le_trans _ (path_center n _ ih.2)
      simp only [walks]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ih.1) _
    · intro i
      apply le_trans _ (path_neighbor n _ ih.2 i)
      simp only [walks]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ih.1) _

theorem many_paths (n : ℕ) (hn : 5 ≤ n) : 36^n ≤ pathCount n 0 := by
  refine le_trans ?_ (paths_lower n).1
  suffices 36^n ≤ (walks n).1 ∧ 36^n ≤ 3 * (walks n).2 from this.1
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [walks,pow_succ]
    dsimp only
    omega

def SameWeight [Fintype V] [Fintype W] (f : V → Hue) (g : W → Hue) : Prop :=
  ∀ c, mult f c = mult g c

def WeightEmb [Fintype V] [Fintype W] (G : SimpleGraph V) (L : SimpleGraph W) : Prop :=
  ∃ e : Coloring G ↪ Coloring L, ∀ f, SameWeight f.val (e f).val

theorem weight_formula [Fintype V] (f : V → Hue) (a : Hue → ℝ) :
    (∏ i, a (f i)) = ∏ c, a c ^ mult f c := by
  unfold mult
  simp_rw [← prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  apply prod_congr rfl
  intro v _
  symm
  rw [prod_eq_single (f v)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem same_monomial [Fintype V] [Fintype W] (f : V → Hue) (g : W → Hue)
    (h : SameWeight f g) (a : Hue → ℝ) : (∏ i, a (f i)) = ∏ j, a (g j) := by
  rw [weight_formula,weight_formula g]
  simp only [show ∀ c, mult f c = mult g c from h]

def claim_22 : Prop :=
  Fintype.card {f : Coloring (copies 2 tri) // ∀ c, mult f.val c = 2} = 36 ∧
  Fintype.card {f : Coloring (cover tri) // ∀ c, mult f.val c = 2} = 24 ∧
  ¬ WeightEmb (copies 2 tri) (cover tri)

theorem prove_claim_22 : claim_22 := by
  have hs : Fintype.card (Coloring (copies 2 tri)) = 36 := by rw [tri_count_seq]; norm_num
  have ht : Fintype.card {f : Coloring (cover tri) // ∀ c, mult f.val c = 2} = 24 := by
    let eqv : {f : Coloring (cover tri) // ∀ c, mult f.val c = 2} ≃ Tile 0 :=
      Equiv.subtypeEquiv (Equiv.refl _) (by
        intro f
        change (∀ c, mult f.val c = 2) ↔ profile f.val 2 = 0
        simp only [funext_iff,profile, Pi.zero_apply,sub_eq_zero]
        norm_cast)
    exact (Fintype.card_congr eqv).trans hex_count
  refine ⟨?_,ht,?_⟩
  · rw [Fintype.card_subtype]
    simpa [tri_copies_mult] using hs
  · rintro ⟨e,he⟩
    let e' : Coloring (copies 2 tri) ↪ {f : Coloring (cover tri) // ∀ c, mult f.val c = 2} :=
      ⟨fun f => ⟨e f,fun c => (he f c).symm.trans (tri_copies_mult 2 f c)⟩,
       fun x y h => e.injective (congrArg Subtype.val h)⟩
    have hh := Fintype.card_le_of_embedding e'
    rw [hs,ht] at hh
    omega

theorem profile_seq (n : ℕ) (f : Coloring (copies n (cover tri))) (c : Hue) :
    (∑ i, profile (seqColor (cover tri) n f i).val 2) c = (mult f.val c : ℤ) - 2*n := by
  rw [mult_copies,Finset.sum_apply]
  simp only [profile,sum_sub_distrib,Nat.cast_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  ring

def claim_23 : Prop :=
  ∀ ℓ : ℕ, 5 ≤ ℓ →
    ∃ e : Coloring (copies (2*ℓ) tri) ↪ Coloring (copies ℓ (cover tri)),
      ∀ f, SameWeight f.val (e f).val ∧
        ∀ a : Hue → ℝ, (∀ i, 0 < a i) →
          (∏ i, a (f.val i)) = ∏ j, a ((e f).val j)

theorem prove_claim_23 : claim_23 := by
  intro n hn
  have he : Fintype.card (Coloring (copies (2*n) tri)) ≤ Fintype.card (Path6 n 0) := by
    rw [tri_count_seq,pow_mul]
    exact many_paths n hn
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le he
  let e : Coloring (copies (2*n) tri) ↪ Coloring (copies n (cover tri)) :=
    ⟨fun x => (seqColor (cover tri) n).symm (g x).val,
      fun _ _ h => g.injective (Subtype.ext ((seqColor (cover tri) n).symm.injective h))⟩
  refine ⟨e, ?_⟩
  intro f
  suffices h : SameWeight f.val (e f).val from ⟨h,fun a _ => same_monomial _ _ h a⟩
  intro c
  rw [tri_copies_mult]
  have h := profile_seq n (e f) c
  have eq : seqColor (cover tri) n (e f) = (g f).val :=
    (seqColor (cover tri) n).apply_symm_apply _
  rw [eq, (g f).property, Pi.zero_apply] at h
  omega

noncomputable def bicoeff [Fintype V] (G : SimpleGraph V) (c : V → Bool) (k l : ℕ) : ℕ :=
  (univ.filter fun x => Stable G x ∧ sideSize c x false = k ∧ sideSize c x true = l).card

theorem stable_copies (G : SimpleGraph V) (n : ℕ) (x : Fin n × V → Bool) :
    Stable (copies n G) x ↔ ∀ i, Stable G (fun v => x (i,v)) :=
  hom_copies n G hard x

theorem sizes_copies [Fintype V] (n : ℕ) (c : V → Bool) (x : Fin n × V → Bool) (b : Bool) :
    sideSize (copySide n c) x b = ∑ i, sideSize c (fun v => x (i,v)) b :=
  Fintype.sum_prod_type _

theorem lr_left [Fintype V] [Fintype W] (x : V ⊕ W → Bool) :
    sideSize (lr _ _) x false = ∑ i, (x (.inl i)).toNat := by
  simp [sideSize,lr,Fintype.sum_sum_type]

theorem lr_right [Fintype V] [Fintype W] (x : V ⊕ W → Bool) :
    sideSize (lr _ _) x true = ∑ i, (x (.inr i)).toNat := by
  simp [sideSize,lr,Fintype.sum_sum_type]

def leftPart (V W : Type) : V ⊕ W → Bool := Sum.elim (fun _ => true) (fun _ => false)
def rightPart (V W : Type) : V ⊕ W → Bool := lr V W

theorem left_ok [Fintype V] [Fintype W] (R : V → W → Prop) :
    Stable (crossG R) (leftPart _ _) ∧
    sideSize (lr _ _) (leftPart V W) false = Fintype.card V ∧
    sideSize (lr _ _) (leftPart V W) true = 0 := by
  rw [split_stable,lr_left,lr_right]
  simp [leftPart]

theorem right_ok [Fintype V] [Fintype W] (R : V → W → Prop) :
    Stable (crossG R) (rightPart _ _) ∧
    sideSize (lr _ _) (rightPart V W) false = 0 ∧
    sideSize (lr _ _) (rightPart V W) true = Fintype.card W := by
  rw [split_stable,lr_left,lr_right]
  simp [rightPart,lr]

theorem hex_max (x : Hex → Bool) (h : Stable (cover tri) x) :
    (x = leftPart _ _ ∧ sideSize (lr _ _) x false = 3 ∧ sideSize (lr _ _) x true = 0) ∨
    (x = rightPart _ _ ∧ sideSize (lr _ _) x false = 0 ∧ sideSize (lr _ _) x true = 3) ∨
    sideSize (lr _ _) x false + sideSize (lr _ _) x true < 3 := by
  have ht : ∀ y : Hex → Bool,
      (∀ i j, i ≠ j → y (.inl i) = true → y (.inr j) = true → False) →
      y = leftPart _ _ ∨ y = rightPart _ _ ∨
      (∑ i, (y (.inl i)).toNat) + (∑ j, (y (.inr j)).toNat) < 3 := by decide
  have h' := (split_stable _ x).mp h
  rcases ht x (fun i j hij => h' i j ((tri_edge i j).mpr hij)) with hx|hx|hx
  · subst x
    exact .inl ⟨rfl,(left_ok tri.Adj).2⟩
  · subst x
    exact .inr (.inl ⟨rfl,(right_ok tri.Adj).2⟩)
  · rw [lr_left,lr_right]
    exact .inr (.inr hx)

theorem bic_max (x : Fin 2 ⊕ Fin 2 → Bool) (h : Stable (completeB 2) x) :
    (sideSize (lr _ _) x false = 2 ∧ sideSize (lr _ _) x true = 0) ∨
    (sideSize (lr _ _) x false = 0 ∧ sideSize (lr _ _) x true = 2) ∨
    sideSize (lr _ _) x false + sideSize (lr _ _) x true < 2 := by
  have ht : ∀ y : Fin 2 ⊕ Fin 2 → Bool,
      (∀ i j, y (.inl i) = true → y (.inr j) = true → False) →
      ((∑ i, (y (.inl i)).toNat) = 2 ∧ (∑ j, (y (.inr j)).toNat) = 0) ∨
      ((∑ i, (y (.inl i)).toNat) = 0 ∧ (∑ j, (y (.inr j)).toNat) = 2) ∨
      (∑ i, (y (.inl i)).toNat) + (∑ j, (y (.inr j)).toNat) < 2 := by decide
  rw [lr_left,lr_right]
  exact ht x (fun i j => (split_stable _ x).mp h i j trivial)

theorem bic_none : bicoeff (copies 3 (completeB 2)) (copySide 3 (lr _ _)) 3 3 = 0 := by
  rw [bicoeff,card_eq_zero,eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨_,h,hl,hr⟩ := mem_filter.mp hx
  rw [stable_copies] at h
  rw [sizes_copies] at hl hr
  rw [Fin.sum_univ_three] at hl hr
  have a := bic_max _ (h 0)
  have b := bic_max _ (h 1)
  have c := bic_max _ (h 2)
  rcases a with a|a|a <;> rcases b with b|b|b <;> rcases c with c|c|c <;> omega

def altHex (A B : Hex → Bool) (x : Fin 2 × Hex) := if x.1 = 0 then A x.2 else B x.2

theorem hex_two : bicoeff (copies 2 (cover tri)) (copySide 2 (lr _ _)) 3 3 = 2 := by
  let L := leftPart (Fin 3) (Fin 3)
  let R := rightPart (Fin 3) (Fin 3)
  have hL := left_ok tri.Adj
  have hR := right_ok tri.Adj
  have hℓ : Stable (cover tri) L ∧ sideSize (lr _ _) L false = 3 ∧
      sideSize (lr _ _) L true = 0 := hL
  have hr : Stable (cover tri) R ∧ sideSize (lr _ _) R false = 0 ∧
      sideSize (lr _ _) R true = 3 := hR
  apply card_eq_two.mpr
  refine ⟨altHex L R,altHex R L,fun h => ?_, ?_⟩
  · have he := congrFun h (0,.inl 0)
    change true = false at he
    contradiction
  ext x
  simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,stable_copies,
    sizes_copies,Fin.sum_univ_two]
  constructor
  · rintro ⟨hs,ha,hb⟩
    have pair : ((fun v => x (0,v)) = L ∧ (fun v => x (1,v)) = R) ∨
        ((fun v => x (0,v)) = R ∧ (fun v => x (1,v)) = L) := by
      rcases hex_max _ (hs 0) with ⟨h₁,u,v⟩|⟨h₁,u,v⟩|h₁ <;>
        rcases hex_max _ (hs 1) with ⟨h₂,r,s⟩|⟨h₂,r,s⟩|h₂ <;>
        first | exact Or.inl ⟨h₁,h₂⟩ | exact Or.inr ⟨h₁,h₂⟩ | omega
    rcases pair with ⟨p,q⟩|⟨p,q⟩
    · left
      funext ⟨i,v⟩
      fin_cases i
      · exact congrFun p v
      · exact congrFun q v
    · right
      funext ⟨i,v⟩
      fin_cases i
      · exact congrFun p v
      · exact congrFun q v
  · rintro (rfl|rfl)
    · refine ⟨?_,?_,?_⟩
      · intro i
        fin_cases i
        · exact hℓ.1
        · exact hr.1
      · exact congrArg₂ Nat.add hℓ.2.1 hr.2.1
      · exact congrArg₂ Nat.add hℓ.2.2 hr.2.2
    · refine ⟨?_,?_,?_⟩
      · intro i
        fin_cases i
        · exact hr.1
        · exact hℓ.1
      · exact congrArg₂ Nat.add hr.2.1 hℓ.2.1
      · exact congrArg₂ Nat.add hr.2.2 hℓ.2.2

def claim_24 : Prop :=
  Reg (cover tri) 2 ∧ Bip (cover tri) (lr _ _) ∧
  bicoeff (copies 2 (cover tri)) (copySide 2 (lr _ _)) 3 3 = 2 ∧
  bicoeff (copies 3 (completeB 2)) (copySide 3 (lr _ _)) 3 3 = 0 ∧
  ¬ (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Bool), Bip G c →
    ∀ d, 0 < d → Reg G d → ∀ k l,
    bicoeff (copies d G) (copySide d c) k l ≤
      bicoeff (copies (Fintype.card V / 2) (completeB d)) (copySide _ (lr _ _)) k l)

theorem prove_claim_24 : claim_24 := by
  have hc := prove_claim_3 _ tri
  have hg := hc.2.2.1 2 tri_reg
  refine ⟨hg,hc.1,hex_two,bic_none,?_⟩
  intro h
  have hh := h _ (cover tri) _ hc.1 2 (by decide) hg 3 3
  rw [hex_two, show Fintype.card Hex / 2 = 3 by decide, bic_none] at hh
  omega

noncomputable def soft (x : ℝ) := Real.log (1 + Real.exp x)

noncomputable def logGap (a x : ℝ) := Real.log ((1+Real.exp x)^a-1)

noncomputable def slopeR (a t : ℝ) := (t^a - 1)/(t-1)

theorem smooth_convex {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x) (hg : Monotone g) :
    ConvexOn ℝ Set.univ f := by
  apply MonotoneOn.convexOn_of_deriv convex_univ
  · exact (show Continuous f from continuous_iff_continuousAt.mpr
      fun x => (h x).continuousAt).continuousOn
  · exact (show Differentiable ℝ f from fun x => (h x).differentiableAt).differentiableOn
  · intro x _ y _ hxy
    rw [(h x).deriv,(h y).deriv]
    exact hg hxy

theorem soft_convex : ConvexOn ℝ Set.univ soft := by
  apply smooth_convex (g := fun x => Real.exp x / (1+Real.exp x))
  · intro x
    exact ((Real.hasDerivAt_exp x).const_add 1).log (by positivity)
  · intro x y hxy
    simp only
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Real.exp_le_exp.mpr hxy]

theorem soft_mono : Monotone soft := by
  intro x y hxy
  exact Real.log_le_log (by positivity) (add_le_add_right (Real.exp_le_exp.mpr hxy) _)

theorem gap_pos {a : ℝ} (ha : 1 ≤ a) (x : ℝ) : 0 < (1 + Real.exp x)^a - 1 :=
  sub_pos.mpr (Real.one_lt_rpow (by simp [Real.exp_pos]) (by linarith))

theorem gap_deriv {a : ℝ} (ha : 1 ≤ a) (x : ℝ) :
    HasDerivAt (logGap a) (a / slopeR a (1 + Real.exp x)⁻¹) x := by
  have ht := gap_pos ha x
  have ex := Real.exp_pos x
  have hx : 0 < 1 + Real.exp x := by positivity
  have hx' : 0 < (1 + Real.exp x)^a := by positivity
  have h := ((((Real.hasDerivAt_exp x).const_add 1).rpow_const (p := a)
    (Or.inr ha)).sub_const 1).log ht.ne'
  convert h using 1
  · rfl
  unfold slopeR
  rw [Real.inv_rpow hx.le,Real.rpow_sub_one hx.ne']
  have ht' : ((1 + Real.exp x)^a)⁻¹ - 1 ≠ 0 :=
    (sub_neg.mpr (inv_lt_one_of_one_lt₀ (by linarith))).ne
  have he' : (1 + Real.exp x)⁻¹ - 1 ≠ 0 :=
    (sub_neg.mpr (inv_lt_one_of_one_lt₀ (by linarith))).ne
  have hne : 1 - (1+Real.exp x)^a ≠ 0 := by linarith
  field_simp [hne]
  ring

theorem gap_convex {a : ℝ} (ha : 1 ≤ a) : ConvexOn ℝ Set.univ (logGap a) := by
  apply smooth_convex (gap_deriv ha)
  intro x y hxy
  have hi (z : ℝ) : (1+Real.exp z)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by simp [Real.exp_pos])
  have hy : 0 < slopeR a (1+Real.exp y)⁻¹ := by
    apply div_pos_of_neg_of_neg _ (sub_neg.mpr (hi y))
    rw [Real.inv_rpow (by positivity)]
    exact sub_neg.mpr (inv_lt_one_of_one_lt₀ (sub_pos.mp (gap_pos ha y)))
  apply div_le_div_of_nonneg_left (by linarith) hy
  have hm := (convexOn_rpow ha).secant_mono
    (a := 1) (x := (1+Real.exp y)⁻¹) (y := (1+Real.exp x)⁻¹)
    (by simp) (by simp; positivity) (by simp; positivity) (hi y).ne (hi x).ne
    (inv_anti₀ (by positivity) (add_le_add_right (Real.exp_le_exp.mpr hxy) _))
  simpa only [Real.one_rpow,slopeR] using hm

noncomputable def mixLog (a c x : ℝ) := soft (logGap a x - x + c)

theorem mix_convex {a : ℝ} (ha : 1 ≤ a) (c : ℝ) :
    ConvexOn ℝ Set.univ (mixLog a c) := by
  have hc := ((gap_convex ha).sub (concaveOn_id convex_univ)).add_const c
  refine ⟨convex_univ,?_⟩
  intro x hx y hy u v hu hv huv
  exact (soft_mono (hc.2 hx hy hu hv huv)).trans
    (soft_convex.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv)

theorem mix_eval {a : ℝ} (ha : 1 ≤ a) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    mixLog a (Real.log t) (Real.log x) =
      Real.log (1 + (((1+x)^a-1) / x)*t) := by
  unfold mixLog soft logGap
  rw [Real.exp_add,Real.exp_sub,Real.exp_log (gap_pos ha _),Real.exp_log ht,
    Real.exp_log hx]

theorem gap_mix {a x : ℝ} (ha : 1 ≤ a) (hx : 0 < x) (k : ℕ) :
    (↑k+1) * Real.log (1 + ((1+x/2)^a-1)/2^k) ≤
      a * Real.log (1 + x/2^(k+1)) + k * Real.log (1 + ((1+x)^a-1)/2^(k+1)) := by
  let t := x / 2^(k+1)
  have ht : 0 < t := by unfold t; positivity
  have hk : 0 < (k:ℝ)+1 := by positivity
  have h := (mix_convex ha (Real.log t)).2 (Set.mem_univ (Real.log t))
    (Set.mem_univ (Real.log x)) (show 0 ≤ (1:ℝ)/((k:ℝ)+1) by positivity)
    (show 0 ≤ (k:ℝ)/((k:ℝ)+1) by positivity) (by field_simp; ring)
  simp only [smul_eq_mul] at h
  have he : 1 / ((k:ℝ)+1) * Real.log t + (k:ℝ) / (k+1) * Real.log x =
      Real.log (x/2) := by
    unfold t
    rw [Real.log_div hx.ne' (by positivity),Real.log_pow,Real.log_div hx.ne' (by positivity)]
    push_cast
    field_simp
    ring
  rw [he,mix_eval ha ht (by positivity),mix_eval ha ht ht,mix_eval ha ht hx] at h
  have mid : ((1+x/2)^a-1)/(x/2)*t = ((1+x/2)^a-1)/2^k := by
    unfold t
    rw [pow_succ]
    field_simp
  have far : ((1+x)^a-1)/x*t = ((1+x)^a-1)/2^(k+1) := by
    unfold t
    field_simp
  rw [mid,far,div_mul_cancel₀ _ ht.ne',add_sub_cancel,
    Real.log_rpow (by positivity)] at h
  refine (mul_le_mul_of_nonneg_left h hk.le).trans (le_of_eq ?_)
  unfold t
  field_simp

noncomputable def shrink (r : ℝ) (p k : ℕ) : ℝ :=
  Real.log (1 + (Real.exp (p*r) - 1) / 2^k) / p

theorem shrink_zero (p k : ℕ) : shrink 0 p k = 0 := by simp [shrink]

theorem shrink_nonneg {r : ℝ} (hr : 0 ≤ r) (p k : ℕ) : 0 ≤ shrink r p k := by
  apply div_nonneg _ (by positivity)
  apply Real.log_nonneg
  have h : 1 ≤ Real.exp (p*r) := Real.one_le_exp_iff.mpr (by positivity)
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h) (by positivity))

theorem shrink_one (r : ℝ) {p : ℕ} (hp : 0 < p) :
    Real.exp (p*shrink r p 1) = (Real.exp (p*r)+1)/2 := by
  unfold shrink
  rw [mul_div_cancel₀ _ (by positivity),pow_one,show 1 + (Real.exp (p*r)-1)/2 =
    (Real.exp (p*r)+1)/2 by ring,Real.exp_log (by positivity)]

theorem shrink_step {r : ℝ} (hr : 0 ≤ r) {p q : ℕ} (hp : 0 < p) (hq : p ≤ q) (k : ℕ) :
    ((k:ℝ)+1) * shrink (shrink r p 1) q k ≤
      shrink r p (k+1) + k * shrink r q (k+1) := by
  rcases hr.eq_or_lt with hr|hr
  · simp [← hr,shrink_zero]
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (p:ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0:ℝ) < q := hp'.trans_le hq'
  have ha : 1 ≤ (q:ℝ)/p := (one_le_div hp').mpr hq'
  have hx : 0 < Real.exp (p*r)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have he (s : ℝ) : Real.exp (p*s)^((q:ℝ)/p) = Real.exp (q*s) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have g := gap_mix ha hx k
  rw [show 1 + (Real.exp (p*r)-1)/2 = Real.exp (p*shrink r p 1) by
        rw [shrink_one r hp]; ring, he,add_sub_cancel,he] at g
  unfold shrink at g ⊢
  convert div_le_div_of_nonneg_right g hqp.le using 1 <;> field_simp

noncomputable def budget (p : V → ℕ) (r : ℝ) (s : Finset V) : ℝ :=
  if s = ∅ then r else (∑ i ∈ s, shrink r (p i) s.card) / s.card

theorem budget_step (p : V → ℕ) {r : ℝ} (hr : 0 ≤ r) {s : Finset V} {i : V}
    (hi : i ∈ s) (hp : 0 < p i) (hm : ∀ j ∈ s, p i ≤ p j) :
    budget p (shrink r (p i) 1) (s.erase i) ≤ budget p r s := by
  let t := s.erase i
  have hit : i ∉ t := notMem_erase _ _
  have hs : s = insert i t := (insert_erase hi).symm
  change budget p _ t ≤ _
  rw [hs]
  by_cases ht : t = ∅
  · simp [ht,budget]
  have ht' : 0 < (t.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
  have hsum := sum_le_sum (s := t) fun j hj => shrink_step hr hp (hm j (mem_of_mem_erase hj)) t.card
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hsum
  unfold budget
  rw [ite_eq_right ht,ite_eq_right (insert_ne_empty _ _),card_insert_of_notMem hit,
    sum_insert hit,Nat.cast_add,Nat.cast_one]
  rw [div_le_div_iff₀ ht' (add_pos ht' zero_lt_one)]
  linarith

noncomputable def zeroGate (r : ℝ) (s : Finset V) (x : V → Bool) :=
  if ∀ i ∈ s, x i = false then Real.exp r else (1:ℝ)

noncomputable def nextR (i : V) (p : ℕ) (r : ℝ) (s : Finset V) :=
  if i ∈ s then shrink r p 1 else r

theorem gate_positive (r : ℝ) (s : Finset V) (x : V → Bool) :
    0 < zeroGate r s x := by unfold zeroGate; split <;> positivity

theorem gate_update (r : ℝ) {s : Finset V} {i : V} (h : i ∉ s)
    (x : V → Bool) (y : Bool) :
    zeroGate r s (Function.update x i y) = zeroGate r s x := by
  have he : (∀ k ∈ s, Function.update x i y k = false) ↔ ∀ k ∈ s, x k = false := by
    apply forall_congr'
    intro k
    apply imp_congr_ctx Iff.rfl
    intro hk
    have hn : k ≠ i := fun e => h (e ▸ hk)
    rw [Function.update_of_ne hn]
  simp only [zeroGate,he]

theorem gate_average (r : ℝ) (s : Finset V) (x : V → Bool) (i : V) {p : ℕ} (hp : 0 < p) :
    (𝔼 y, (zeroGate r s (Function.update x i y)) ^ p) ^ (p:ℝ)⁻¹ =
      zeroGate (nextR i p r s) (s.erase i) x := by
  by_cases hi : i ∈ s
  · have he (y : Bool) : (∀ k ∈ s, Function.update x i y k = false) ↔
        (y = false ∧ ∀ k ∈ s.erase i, x k = false) := by
      constructor
      · intro h
        refine ⟨by simpa using h i hi,?_⟩
        intro k hk
        obtain ⟨hne,hm⟩ := mem_erase.mp hk
        simpa only [Function.update_of_ne hne] using h k hm
      · rintro ⟨hy,h⟩ k hk
        by_cases hki : k = i
        · simp [hki,hy]
        rw [Function.update_of_ne hki]
        exact h k (mem_erase.mpr ⟨hki,hk⟩)
    have ht : (Real.exp r ^ p + 1)/2 = Real.exp (shrink r p 1) ^ p := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,shrink_one r hp]
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
    by_cases hu : ∀ k ∈ s.erase i, x k = false
    · unfold zeroGate
      rw [ite_eq_right (fun h => Bool.noConfusion ((he true).mp h).1),
        ite_eq_left ((he false).mpr ⟨rfl,hu⟩),ite_eq_left hu,nextR,ite_eq_left hi,one_pow,
        add_comm,ht,Real.pow_rpow_inv_natCast (Real.exp_pos _).le hp.ne']
    · simp only [zeroGate,nextR,ite_eq_left hi,he,hu,and_false,ite_false,one_pow]
      norm_num
  · simp only [gate_update r hi,Fintype.expect_const,nextR,ite_eq_right hi,erase_eq_of_notMem hi]
    exact Real.pow_rpow_inv_natCast (gate_positive _ _ _).le hp.ne'

theorem integrate_one [Fintype W] (i : V) (p : ℕ) (hp : 0 < p)
    (s : W → Finset V) (r : W → ℝ) (hs : (univ.filter fun j => i ∈ s j).card = p)
    (x : V → Bool) :
    (𝔼 y, ∏ j, zeroGate (r j) (s j) (Function.update x i y)) ≤
      ∏ j, zeroGate (nextR i p (r j) (s j)) ((s j).erase i) x := by
  have h := one_step (fun j => i ∈ s j) p hp (by
      convert hs using 2
      ext; simp)
    (fun j y => zeroGate (r j) (s j) (Function.update x i y) ^ p)
    (fun _ _ => pow_nonneg (gate_positive _ _ _).le _) (by
      intro j hj y z
      simp only [gate_update _ hj])
  simp only [Real.pow_rpow_inv_natCast (gate_positive _ _ _).le hp.ne',
    gate_average _ _ _ _ hp] at h
  exact h

theorem mixed_bound [Fintype V] [Fintype W] (p : V → ℕ) (hp : ∀ i, 0 < p i)
    (u : Finset V) (s : W → Finset V) (r : W → ℝ)
    (hs : ∀ j, s j ⊆ u) (hr : ∀ j, 0 ≤ r j)
    (hd : ∀ i ∈ u, (univ.filter fun j => i ∈ s j).card = p i) :
    (𝔼 x : V → Bool, ∏ j, zeroGate (r j) (s j) x) ≤
      Real.exp (∑ j, budget p (r j) (s j)) := by
  induction u using Finset.strongInductionOn generalizing s r with
  | _ u ih =>
    rcases u.eq_empty_or_nonempty with hu | hu
    · subst u
      have he (j : W) : s j = ∅ := subset_empty.mp (hs j)
      simp [he,zeroGate,budget,Real.exp_sum]
    obtain ⟨i,hi,hmin⟩ := exists_min_image u p hu
    let s' (j : W) := (s j).erase i
    let r' (j : W) := nextR i (p i) (r j) (s j)
    have hs' (j : W) : s' j ⊆ u.erase i := erase_subset_erase i (hs j)
    have hr' (j : W) : 0 ≤ r' j := by
      unfold r' nextR
      split
      · exact shrink_nonneg (hr j) _ _
      · exact hr j
    have hd' : ∀ k ∈ u.erase i, (univ.filter fun j => k ∈ s' j).card = p k := by
      intro k hk
      obtain ⟨hne,hku⟩ := mem_erase.mp hk
      rw [← hd k hku]
      congr 1
      ext j
      simp [s',hne]
    have hb (j : W) : budget p (r' j) (s' j) ≤ budget p (r j) (s j) := by
      by_cases hj : i ∈ s j
      · simp only [r',nextR,ite_eq_left hj,s']
        exact budget_step p (hr j) hj (hp i) (fun k hk => hmin k (hs j hk))
      · simp [r',s',nextR,hj]
    calc
      _ = 𝔼 x : V → Bool, 𝔼 y, ∏ j, zeroGate (r j) (s j) (Function.update x i y) :=
        (refresh i (fun x => ∏ j, zeroGate (r j) (s j) x)).symm
      _ ≤ 𝔼 x : V → Bool, ∏ j, zeroGate (r' j) (s' j) x :=
        expect_le_expect fun x _ => integrate_one i _ (hp i) s r (hd i hi) x
      _ ≤ Real.exp (∑ j, budget p (r' j) (s' j)) :=
        ih _ (erase_ssubset hi) s' r' hs' hr' hd'
      _ ≤ _ := Real.exp_le_exp.mpr (sum_le_sum fun j _ => hb j)

noncomputable def edgeVal (p q : ℕ) : ℝ :=
  ((2:ℝ)^p + 2^q - 1) ^ ((1:ℝ)/(p*q))

theorem edge_sym (p q : ℕ) : edgeVal p q = edgeVal q p := by
  unfold edgeVal
  rw [add_comm,mul_comm]

theorem edge_pos (p q : ℕ) : 0 < edgeVal p q := by
  apply Real.rpow_pos_of_pos
  have h : (1:ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
  have e : (0:ℝ) < 2^q := by positivity
  linarith

theorem shrink_edge (p k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    shrink (Real.log 2) p k / k + Real.log 2 / p = Real.log (edgeVal p k) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h : (1:ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
  have hq : (0:ℝ) < 2^k := by positivity
  have hn : 0 < (2:ℝ)^p + 2^k - 1 := by linarith
  rw [shrink,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2),
    show 1 + ((2:ℝ)^p-1)/2^k = (2^p + 2^k - 1)/2^k by field_simp; ring,
    Real.log_div hn.ne' hq.ne', Real.log_pow,edgeVal, Real.log_rpow hn]
  field_simp
  ring

noncomputable def nbr [Fintype V] (G : SimpleGraph V) (j : V) :=
  univ.filter (fun i => G.Adj i j)

theorem nbr_card [Fintype V] (G : SimpleGraph V) (j : V) : (nbr G j).card = deg G j := by
  rw [deg]
  simp only [sum_boole,Nat.cast_id]
  congr 1
  ext i
  simp [nbr,G.adj_comm j]

theorem inc_card [Fintype V] (G : SimpleGraph V) (i : V) :
    (univ.filter fun j => i ∈ nbr G j).card = deg G i := by
  simp [deg,nbr]

theorem star_gate [Fintype V] (G : SimpleGraph V) (x : V → Bool) (j : V) :
    star (fun i => G.Adj i j) hard (active 1) x =
    zeroGate (Real.log 2) (nbr G j) x := by
  unfold star
  rw [Fintype.sum_bool]
  simp [hard,active,zeroGate,nbr,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  split <;> norm_num

theorem cover_mass [Fintype V] (G : SimpleGraph V) :
    (nIS (cover G) : ℝ) = 2^Fintype.card V *
      (𝔼 x : V → Bool, ∏ j, zeroGate (Real.log 2) (nbr G j) x) := by
  rw [← at_one,← poly_diag _ (lr _ _),← hard_Z,cover,cross_Z _ _ hard_symm,
    Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
    mul_div_cancel₀ _ (by positivity)]
  simp_rw [star_gate]
  simp [active]

noncomputable def directed [Fintype V] (G : SimpleGraph V) :=
  ∏ j, ∏ i ∈ nbr G j, edgeVal (deg G i) (deg G j)

noncomputable def edgeProduct [Fintype V] (G : SimpleGraph V) :=
  let e := Fintype.equivFin V
  ∏ j, ∏ i, if G.Adj i j ∧ e i < e j then edgeVal (deg G i) (deg G j) else 1

theorem edge_product_nn [Fintype V] (G : SimpleGraph V) : 0 ≤ edgeProduct G := by
  unfold edgeProduct
  exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => by
    split
    · exact (edge_pos _ _).le
    · exact zero_le_one

theorem ordered_dir [Fintype V] (G : SimpleGraph V) :
    directed G = ∏ j, ∏ i, if G.Adj i j then edgeVal (deg G i) (deg G j) else 1 := by
  simp only [directed,nbr,prod_filter]

theorem order_square [Fintype V] (G : SimpleGraph V) : edgeProduct G ^ 2 = directed G := by
  let e := Fintype.equivFin V
  let A (i j : V) := if G.Adj i j ∧ e i < e j then edgeVal (deg G i) (deg G j) else 1
  change (∏ j, ∏ i, A i j)^2 = _
  rw [sq,ordered_dir]
  conv_lhs => rhs; rw [Finset.prod_comm]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : G.Adj i j
  · have he : e i ≠ e j := e.injective.ne h.ne
    rcases lt_or_gt_of_ne he with lt|lt
    · simp [A,h,h.symm,lt,not_lt.mpr lt.le]
    · simp [A,h,h.symm,lt,not_lt.mpr lt.le,edge_sym (deg G i) (deg G j)]
  · have h' := mt (G.adj_comm j i).mp h
    simp [A,h,h']

theorem directed_cover [Fintype V] (G : SimpleGraph V) :
    directed (cover G) = directed G ^ 2 := by
  rw [ordered_dir,Fintype.prod_sum_type,ordered_dir,sq]
  congr 1
  · apply prod_congr rfl
    intro j _
    rw [Fintype.prod_sum_type]
    have h : (∏ i : V, if (cover G).Adj (.inl i) (.inl j) then
      edgeVal (deg (cover G) (.inl i)) (deg (cover G) (.inl j)) else 1) = 1 :=
      prod_eq_one (fun _ _ => ite_eq_right id)
    rw [h,one_mul]
    apply prod_congr rfl
    intro i _
    rw [(cover_deg _ _).1,(cover_deg _ _).2]
    have he : (cover G).Adj (.inr i) (.inl j) ↔ G.Adj i j := G.adj_comm j i
    simp only [he]
  · apply prod_congr rfl
    intro j _
    rw [Fintype.prod_sum_type]
    have h : (∏ i : V, if (cover G).Adj (.inr i) (.inr j) then
      edgeVal (deg (cover G) (.inr i)) (deg (cover G) (.inr j)) else 1) = 1 :=
      prod_eq_one (fun _ _ => ite_eq_right id)
    rw [h,mul_one]
    apply prod_congr rfl
    intro i _
    rw [(cover_deg _ _).1,(cover_deg _ _).2]
    have he : (cover G).Adj (.inl i) (.inr j) ↔ G.Adj i j := Iff.rfl
    simp only [he]

def claim_25 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∀ i, 0 < deg G i) →
    Bip (cover G) (lr _ _) ∧ (∀ i, 0 < deg (cover G) i) ∧
    edgeProduct (cover G) = edgeProduct G ^ 2 ∧
    ((nIS (cover G) : ℝ) ≤ edgeProduct (cover G) → (nIS G : ℝ) ≤ edgeProduct G)

theorem prove_claim_25 : claim_25 := by
  intro V fv G h
  have he : edgeProduct (cover G) = edgeProduct G ^ 2 := by
    apply (sq_eq_sq₀ (edge_product_nn _) (sq_nonneg _)).mp
    rw [order_square,directed_cover,order_square]
  refine ⟨cross_bip _,?_,he,?_⟩
  · intro v
    cases v with
    | inl i => rw [(cover_deg _ _).1]; exact h i
    | inr i => rw [(cover_deg _ _).2]; exact h i
  · intro hh
    have hm := (prove_claim_4 V G 1 zero_le_one).2.2.2.2
    rw [at_one,at_one] at hm
    rw [he] at hh
    exact le_of_sq_le_sq (hm.trans hh) (edge_product_nn G)

theorem degree_split [Fintype V] (G : SimpleGraph V) (hd : ∀ i, 0 < deg G i) :
    (∑ j, ∑ i ∈ nbr G j, Real.log 2 / deg G i) = Fintype.card V * Real.log 2 := by
  simp_rw [nbr,sum_filter]
  rw [sum_comm]
  have he (i : V) : (∑ j, if G.Adj i j then Real.log 2 / deg G i else 0) =
      Real.log 2 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hc : (univ.filter (G.Adj i)).card = deg G i := by simp [deg]
    rw [hc,mul_div_cancel₀ _ (by exact_mod_cast (hd i).ne')]
  simp_rw [he]
  simp

theorem dir_identity [Fintype V] (G : SimpleGraph V) (hd : ∀ i, 0 < deg G i) :
    directed G = (2:ℝ)^Fintype.card V *
       Real.exp (∑ j, budget (deg G) (Real.log 2) (nbr G j)) := by
  have hn : 0 < directed G := prod_pos fun j _ => prod_pos fun i _ => edge_pos _ _
  refine Real.log_injOn_pos ?_ ?_ ?_
  · exact hn
  · apply Set.mem_Ioi.mpr
    positivity
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,Real.log_exp,
    ← degree_split G hd,← sum_add_distrib]
  unfold directed
  rw [Real.log_prod (fun j _ => (prod_pos fun i _ => edge_pos (deg G i) (deg G j)).ne')]
  apply sum_congr rfl
  intro j _
  have hne : nbr G j ≠ ∅ := nonempty_iff_ne_empty.mp (card_pos.mp (by rw [nbr_card]; exact hd _))
  rw [Real.log_prod (fun i _ => (edge_pos _ _).ne'),budget,ite_eq_right hne,nbr_card,
    sum_div,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← shrink_edge _ _ (hd i) (hd j),add_comm]

def claim_26 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∀ i, 0 < deg G i) →
    (nIS G : ℝ) ≤ edgeProduct G

theorem prove_claim_26 : claim_26 := by
  intro V fv G hd
  have h := (prove_claim_25 V G hd).2.2
  apply h.2
  rw [h.1,order_square,dir_identity G hd,cover_mass]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mixed_bound (deg G) hd univ (nbr G) (fun _ => Real.log 2)
    (fun _ => subset_univ _) (fun _ => Real.log_nonneg (by norm_num)) (fun i _ => inc_card G i)

def claim_27 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∀ i, 0 < deg G i) →
    (∀ i, deg G i ≤ 5) → (nIS G : ℝ) ≤ edgeProduct G

theorem prove_claim_27 : claim_27 := fun V _ G h _ => prove_claim_26 V G h

noncomputable def iSize [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (univ.filter fun x => Stable G x ∧ wtN x = k).card

theorem wt_bound [Fintype V] (x : V → Bool) : wtN x ≤ Fintype.card V := by
  calc
    _ ≤ ∑ _i : V, 1 := by
      apply sum_le_sum
      intro i _
      cases x i <;> decide
    _ = _ := by simp

theorem poly_by_size [Fintype V] (G : SimpleGraph V) (z : ℝ) :
    poly G z = ∑ k ∈ range (Fintype.card V + 1), (iSize G k : ℝ) * z^k := by
  unfold poly iSize
  simp_rw [card_filter,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  symm
  rw [sum_eq_single (wtN x)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h
    exact False.elim (h (mem_range.mpr (Nat.lt_succ_of_le (wt_bound x))))

def claim_28 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∃ c, Bip G c) →
    ∀ d, 0 < d → Reg G d → ∀ k : ℕ,
    iSize (copies d G) k ≤ iSize (copies (Fintype.card V / 2) (completeB d)) k

theorem coefficient_implies_value (h : claim_28) [Fintype V] (G : SimpleGraph V)
    (hc : ∃ c, Bip G c) {d : ℕ} (hd : 0 < d) (hr : Reg G d) {z : ℝ} (hz : 0 ≤ z) :
    poly (copies d G) z ≤ poly (copies (Fintype.card V / 2) (completeB d)) z := by
  have hcard : Fintype.card (Fin d × V) =
      Fintype.card (Fin (Fintype.card V / 2) × (Fin d ⊕ Fin d)) := by
    simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    calc
      _ = d * (2 * (Fintype.card V / 2)) := by rw [bip_even hd hr hc]
      _ = _ := by ring
  rw [poly_by_size,poly_by_size,hcard]
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz k)
  exact_mod_cast h V G hc d hd hr k

end Audit.A3613
