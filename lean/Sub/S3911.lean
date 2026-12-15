import Mathlib
import Audit.A3461

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3911

open Finset Audit.A3461
open scoped Classical

abbrev CWord (n : ℕ) := Fin n → Bool

def toggle {n : ℕ} (i : Fin n) (x : CWord n) : CWord n :=
  fun j => if j = i then !(x j) else x j

theorem toggle_twice {n : ℕ} (i : Fin n) (x : CWord n) :
    toggle i (toggle i x) = x := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

theorem toggle_commute {n : ℕ} (i j : Fin n) (x : CWord n) :
    toggle j (toggle i x) = toggle i (toggle j x) := by
  funext a
  unfold toggle
  split_ifs <;> rfl

def togglePerm {n : ℕ} (i : Fin n) : Equiv.Perm (CWord n) :=
  ⟨toggle i, toggle i, toggle_twice i, toggle_twice i⟩

def wordEquiv : (n : ℕ) → CubeVerts n ≃ CWord n
  | 0 => show Unit ≃ (Fin 0 → Bool) from Equiv.ofUnique _ _
  | n+1 =>
    (Equiv.prodComm (CubeVerts n) Bool).trans
      ((Equiv.prodCongr (Equiv.refl Bool) (wordEquiv n)).trans
        (Fin.consEquiv (fun _ : Fin (n+1) => Bool)))

theorem toggle_head {n : ℕ} (b : Bool) (x : CWord n) :
    toggle 0 (Fin.cons b x) = Fin.cons (!b) x := by
  funext i
  cases i using Fin.cases with
  | zero => simp [toggle]
  | succ j => simp [toggle]

theorem toggle_tail {n : ℕ} (i : Fin n) (b : Bool) (x : CWord n) :
    toggle i.succ (Fin.cons b x) = Fin.cons b (toggle i x) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [toggle,Ne.symm (Fin.succ_ne_zero i)]
  | succ j => simp [toggle]

theorem word_adj (n : ℕ) (x y : CubeVerts n) :
    Cube n x y ↔ ∃ i, wordEquiv n y = toggle i (wordEquiv n x) := by
  induction n with
  | zero => simp [Cube]
  | succ n ih =>
    change CubeVerts n × Bool at x y
    obtain ⟨x,b⟩ := x
    obtain ⟨y,c⟩ := y
    change ((x = y ∧ b ≠ c) ∨ (b = c ∧ Cube n x y)) ↔
      ∃ i : Fin (n+1), Fin.cons c (wordEquiv n y) = toggle i (Fin.cons b (wordEquiv n x))
    rw [ih]
    constructor
    · rintro (⟨rfl,h⟩ | ⟨rfl,i,hi⟩)
      · refine ⟨0, ?_⟩
        rw [toggle_head]
        cases b <;> cases c <;> simp_all
      · exact ⟨i.succ, by rw [toggle_tail,hi]⟩
    · rintro ⟨i,hi⟩
      cases i using Fin.cases with
      | zero =>
        rw [toggle_head] at hi
        have hc : c = !b := by simpa using congrFun hi 0
        have he : wordEquiv n y = wordEquiv n x := by
          funext j
          simpa using congrFun hi j.succ
        exact Or.inl ⟨((wordEquiv n).injective he).symm,by rw [hc]; simp⟩
      | succ i =>
        rw [toggle_tail] at hi
        have hb : c = b := by simpa using congrFun hi 0
        refine Or.inr ⟨hb.symm,i,?_⟩
        funext j
        simpa using congrFun hi j.succ

def ballSum {n : ℕ} (f : CWord n → ℕ) (x : CWord n) : ℕ :=
  f x + ∑ i : Fin n, f (toggle i x)

theorem sum_ball {n : ℕ} (f : CWord n → ℕ) :
    ∑ x, ballSum f x = (n+1) * ∑ x, f x := by
  unfold ballSum
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := (univ : Finset (CWord n))) (t := (univ : Finset (Fin n)))]
  have ht (i : Fin n) : (∑ x, f (toggle i x)) = ∑ x, f x :=
    Equiv.sum_comp (togglePerm i) f
  simp only [ht, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem ball_swap {n : ℕ} (f g : CWord n → ℕ) :
    ∑ x, f x * ballSum g x = ∑ x, ballSum f x * g x := by
  simp only [ballSum, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, sum_add_distrib]
  congr 1
  rw [sum_comm, sum_comm (s := (univ : Finset (CWord n))) (t := (univ : Finset (Fin n)))]
  refine sum_congr rfl fun i _ => ?_
  have h := Equiv.sum_comp (togglePerm i) (fun x => f (toggle i x) * g x)
  simpa [togglePerm,toggle_twice] using h

-- Off-diagonal two-step walks pair by reversing the order of the two flips.
theorem double_ball {n : ℕ} (f : CWord n → ℕ) (x : CWord n) (hx : f x = 0) :
    ∃ a : ℕ, ballSum (ballSum f) x = 2*a := by
  let g := fun i j : Fin n => f (toggle j (toggle i x))
  let u := fun i j : Fin n => if i < j then g i j else 0
  have pair (i j : Fin n) : g i j = u i j + u j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [u,h,not_lt.mpr h.le]
    · subst j
      simp [g,u,toggle_twice,hx]
    · simp [u,h,not_lt.mpr h.le,g,toggle_commute i j x]
  have total : (∑ i, ∑ j, g i j) = 2 * ∑ i, ∑ j, u i j := by
    calc
      _ = ∑ i, ∑ j, (u i j + u j i) := by
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => pair i j
      _ = (∑ i, ∑ j, u i j) + ∑ i, ∑ j, u j i := by simp only [sum_add_distrib]
      _ = _ := by rw [sum_comm (f := fun i j => u j i),two_mul]
  refine ⟨(∑ i, f (toggle i x)) + ∑ i, ∑ j, u i j, ?_⟩
  simp only [ballSum, hx, sum_add_distrib]
  unfold g at total
  rw [total]
  ring

theorem cube_card (n : ℕ) : Fintype.card (CWord n) = 2^n := by
  simp [CWord]

theorem cube_const (n a : ℕ) : (∑ _ : CWord n, a) = 2^n*a := by
  rw [sum_const,card_univ,cube_card,smul_eq_mul]

theorem sphere_count {n : ℕ} (f : CWord n → ℕ) (hf : ∀ x, 1 ≤ ballSum f x) :
    2^n ≤ (n+1) * ∑ x, f x := by
  rw [← sum_ball, ← mul_one (2^n), ← cube_const]
  exact sum_le_sum (fun x _ => hf x)

-- At even dimension the ordinary sphere bound gains a factor (n+1)/n.
theorem even_count {n : ℕ} (hn : 0 < n) (he : Even n)
    (f : CWord n → ℕ) (hb : ∀ x, f x ≤ 1) (hf : ∀ x, 1 ≤ ballSum f x) :
    2^n ≤ n * ∑ x, f x := by
  have local1 (x : CWord n) :
      n+2+f x * ballSum (ballSum f) x ≤ ballSum (ballSum f) x + (n+2) * f x := by
    rcases Nat.eq_zero_or_pos (f x) with hx|hx
    · obtain ⟨a,ha⟩ := double_ball f x hx
      have hs : ∑ i : Fin n, 1 ≤ ∑ i : Fin n, ballSum f (toggle i x) :=
        sum_le_sum (fun i _ => hf _)
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hs
      have hh : 1+n ≤ ballSum (ballSum f) x := Nat.add_le_add (hf x) hs
      obtain ⟨m,hm⟩ := he
      rw [hx, zero_mul, mul_zero]
      omega
    · have h1 := hb x
      rw [show f x = 1 by omega,one_mul,mul_one,add_comm]
  have hA := sum_le_sum (s := univ) (fun x _ => local1 x)
  rw [sum_add_distrib, cube_const, sum_add_distrib, ← Finset.mul_sum,
      ball_swap, sum_ball (ballSum f), sum_ball f] at hA
  have local2 (x : CWord n) :
      3 * ballSum f x ≤ ballSum f x * ballSum f x + 2 := by
    have h := hf x
    by_cases h1 : ballSum f x = 1
    · simp [h1]
    · have h2 : 2 ≤ ballSum f x := by omega
      nlinarith
  have hB := sum_le_sum (s := univ) (fun x _ => local2 x)
  rw [sum_add_distrib, cube_const, ← Finset.mul_sum, sum_ball f] at hB
  apply Nat.le_of_mul_le_mul_left _ hn
  nlinarith only [hA,hB]

def indSet {n : ℕ} (S : Finset (CWord n)) (x : CWord n) : ℕ :=
  if x ∈ S then 1 else 0

theorem ind_total {n : ℕ} (S : Finset (CWord n)) :
    ∑ x, indSet S x = S.card := by
  simp [indSet]

theorem lower_list {n : ℕ} (L : List (CubeVerts n)) (hl : L.Nodup)
    (hd : Dominates (Cube n) L) :
    2^n ≤ (n+1)*L.length ∧ (0 < n → Even n → 2^n ≤ n*L.length) := by
  let S := L.toFinset.image (wordEquiv n)
  have hs : S.card = L.length := by
    unfold S
    rw [card_image_of_injective _ (wordEquiv n).injective,
      List.toFinset_card_of_nodup hl]
  have mem (v : CubeVerts n) (hv : v ∈ L) : wordEquiv n v ∈ S :=
    mem_image_of_mem _ (List.mem_toFinset.mpr hv)
  have cover (x : CWord n) : 1 ≤ ballSum (indSet S) x := by
    obtain ⟨v,rfl⟩ := (wordEquiv n).surjective x
    rcases hd v with h|⟨w,hw,hvw⟩
    · exact le_add_right (by simp [indSet,mem v h])
    · obtain ⟨i,hi⟩ := (word_adj _ _ _).mp hvw
      have h := mem w hw
      rw [hi] at h
      have hone : indSet S (toggle i (wordEquiv n v)) = 1 := by simp [indSet,h]
      unfold ballSum
      exact le_add_left (hone.ge.trans (single_le_sum
        (f := fun j => indSet S (toggle j (wordEquiv n v))) (fun _ _ => Nat.zero_le _) (mem_univ i)))
  rw [← hs, ← ind_total S]
  exact ⟨sphere_count _ cover,fun hn he => even_count hn he _ (by intro x; unfold indSet; split <;> omega) cover⟩

abbrev ParitySpace (k : ℕ) := Fin k → ZMod 2

theorem parity_cancel {k : ℕ} (a : ParitySpace k) : a+a = 0 := by
  funext j
  exact (show ∀ t : ZMod 2, t+t = 0 by decide) (a j)

theorem parity_zero {k : ℕ} (a b : ParitySpace k) : a+b = 0 ↔ a = b := by
  constructor
  · intro h
    exact add_right_cancel (h.trans (parity_cancel b).symm)
  · rintro rfl
    exact parity_cancel _

theorem column_count (k : ℕ) :
    Fintype.card {a : ParitySpace k // a ≠ 0} = 2^k-1 := by
  rw [Fintype.card_subtype_compl (fun a : ParitySpace k => a = 0)]
  simp [ParitySpace, ZMod.card]

def labelSum {n k : ℕ} (b : Fin n → ParitySpace k) (x : CWord n) : ParitySpace k :=
  ∑ i, if x i then b i else 0

theorem label_toggle {n k : ℕ} (b : Fin n → ParitySpace k) (x : CWord n) (i : Fin n) :
    labelSum b (toggle i x) = labelSum b x + b i := by
  calc
    _ = ∑ j, ((if x j then b j else 0) + (if j = i then b i else 0)) := by
      apply sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        cases h : x i <;> simp [toggle,h,parity_cancel]
      · simp [toggle,h]
    _ = _ := by simp [sum_add_distrib,labelSum]

-- Label the coordinates by the nonzero binary k-vectors. Each closed ball
-- contains exactly one word of label sum zero.
theorem perfect_words (k n : ℕ) (hn : n+1 = 2^k) :
    ∃ S : Finset (CWord n), ∀ x, ballSum (indSet S) x = 1 := by
  let e : Fin n ≃ {a : ParitySpace k // a ≠ 0} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,column_count];omega)
  let b : Fin n → ParitySpace k := fun i => (e i).val
  let S : Finset (CWord n) := univ.filter fun x => labelSum b x = 0
  have nz (i : Fin n) : b i ≠ 0 := (e i).property
  have mem (x : CWord n) : x ∈ S ↔ labelSum b x = 0 := by simp [S]
  have tm (x : CWord n) (i : Fin n) :
      toggle i x ∈ S ↔ labelSum b x = b i := by
    rw [mem,label_toggle,parity_zero]
  refine ⟨S,fun x => ?_⟩
  by_cases h : labelSum b x = 0
  · have hh (i : Fin n) : toggle i x ∉ S := fun hi =>
      nz i (((tm x i).mp hi).symm.trans h)
    simp [ballSum,indSet,(mem x).mpr h,hh]
  · obtain ⟨i,hi⟩ := e.surjective ⟨labelSum b x,h⟩
    have he : b i = labelSum b x := congrArg Subtype.val hi
    have h1 : toggle i x ∈ S := (tm x i).mpr he.symm
    have h2 : x ∉ S := mt (mem x).mp h
    unfold ballSum
    rw [sum_eq_single i]
    · simp [indSet,h1,h2]
    · intro j _ hji
      have hj : toggle j x ∉ S := by
        intro hj
        apply hji
        exact e.injective (Subtype.ext (((tm x j).mp hj).symm.trans he.symm))
      simp [indSet,hj]
    · simp

theorem perfect_minimum (n k g : ℕ) (hn : n+1 = 2^k) (hg : (n+1)*g = 2^n) :
    MinimumSize (Dominates (Cube n)) g := by
  obtain ⟨S,hs⟩ := perfect_words k n hn
  let e := wordEquiv n
  let W := S.image e.symm
  have hc : S.card = g := by
    have hsum := sum_ball (indSet S)
    rw [ind_total] at hsum
    simp only [hs,cube_const,mul_one] at hsum
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) (hsum.symm.trans hg.symm)
  have mem (v : CubeVerts n) : v ∈ W.toList ↔ e v ∈ S := by
    rw [mem_toList,show W = S.image e.symm from rfl,mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
    · exact fun h => ⟨e v,h,e.symm_apply_apply v⟩
  constructor
  · refine ⟨W.toList,W.nodup_toList,?_,?_⟩
    · intro v
      by_cases h : e v ∈ S
      · exact Or.inl ((mem v).mpr h)
      have ex : ∃ i, toggle i (e v) ∈ S := by
        by_contra! hn
        have h0 := hs (e v)
        simp [ballSum,indSet,hn,h] at h0
      obtain ⟨i,hi⟩ := ex
      refine Or.inr ⟨e.symm (toggle i (e v)),(mem _).mpr ?_,(word_adj _ _ _).mpr ⟨i,?_⟩⟩
      · simpa using hi
      · exact e.apply_symm_apply _
    · rw [length_toList]
      exact (card_image_of_injective S e.symm.injective).trans hc
  · intro L hl hd
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [hg]
    exact (lower_list L hl hd).1

theorem prism_dom {V : Type} {G : V → V → Prop} {D : List V} (h : Dominates G D) :
    Dominates (Prism G) (twoLayers D) := fun v => Or.inr (lift_total h v)

theorem even_minimum (n g : ℕ) (he : Even (n+1)) (hg : (n+1)*g = 2^n)
    (hm : MinimumSize (Dominates (Cube n)) g) :
    MinimumSize (Dominates (Cube (n+1))) (2*g) := by
  obtain ⟨D,hd,hc,hl⟩ := hm.1
  constructor
  · exact ⟨twoLayers D,nodup_twoLayers _ hd,prism_dom hc,
      (length_twoLayers D).trans (congrArg (2 * ·) hl)⟩
  · intro L hL hC
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    calc
      (n+1)*(2*g) = 2^(n+1) := by rw [pow_succ,← hg];ring
      _ ≤ _ := (lower_list L hL hC).2 (by omega) he

theorem total_minimum (n g : ℕ) (hm : MinimumSize (Dominates (Cube n)) g) :
    MinimumSize (TotalDominates (Cube (n+1))) (2*g) := by
  obtain ⟨D,hd,hc,hl⟩ := hm.1
  constructor
  · exact ⟨twoLayers D,nodup_twoLayers _ hd,lift_total hc,
      (length_twoLayers D).trans (congrArg (2 * ·) hl)⟩
  · obtain ⟨c,hc⟩ := cube_bipartite n
    intro L hL hC
    change List (CubeVerts n × Bool) at L
    have h0 := hm.2 _ (shadow_nodup (c := c) (p := false) hL) (shadow_dominates hc hC false)
    have h1 := hm.2 _ (shadow_nodup (c := c) (p := true) hL) (shadow_dominates hc hC true)
    exact (two_mul g).le.trans ((Nat.add_le_add h0 h1).trans (shadows_length c L).le)

theorem dimension_counts (k : ℕ) :
    (2^k-1)+1 = 2^k ∧ 2*(2^(2^k-k-1)) = (2:ℕ)^(2^k-k) := by
  have ht := Nat.lt_two_pow_self (n := k)
  refine ⟨by omega,?_⟩
  rw [mul_comm,← pow_succ,show 2^k-k-1+1 = 2^k-k by omega]

theorem prove_claim_15 : Audit.A3461.claim_15 := by
  intro k hk
  obtain ⟨hn,hs⟩ := dimension_counts k
  have ht := Nat.lt_two_pow_self (n := k)
  have hg : (2^k-1+1)*2^(2^k-k-1) = (2:ℕ)^(2^k-1) := by
    rw [hn,← pow_add,show k+(2^k-k-1)=2^k-1 by omega]
  have hp := perfect_minimum _ _ _ hn hg
  have he : Even (2^k-1+1) := by
    rw [hn]
    exact even_two.pow_of_ne_zero (by omega)
  have hq := even_minimum _ _ he hg hp
  rw [hn,hs] at hq
  exact ⟨hp,hq⟩

theorem prove_claim_16 : Audit.A3461.claim_16 := by
  intro k hk
  obtain ⟨hp,hq⟩ := prove_claim_15 k hk
  obtain ⟨hn,hs⟩ := dimension_counts k
  have h₁ := total_minimum _ _ hq
  have h₂ := total_minimum _ _ hp
  rw [hn,hs] at h₂
  exact ⟨by rw [pow_succ (2:ℕ) (2^k-k),mul_comm];exact h₁,h₂⟩

end Sub.S3911
