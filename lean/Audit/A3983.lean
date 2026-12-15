import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3983

open Finset Filter
open scoped Classical Topology

noncomputable def pairs (V : Type) [Fintype V] [LinearOrder V] : Finset (V × V) :=
  univ.filter fun e => e.1 < e.2

def linked {V : Type} (g : Finset (V × V)) (x y : V) : Prop :=
  (x, y) ∈ g ∨ (y, x) ∈ g

def pathOn {V : Type} (R : V → V → Prop) (n : ℕ) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.IsChain R ∧ l.length = n

def arrows {V : Type} (g : Finset (V × V)) (n : ℕ) : Prop :=
  ∀ blue ⊆ g, pathOn (linked blue) n ∨ pathOn (linked (g \ blue)) n

def possible (n m : ℕ) : Prop :=
  ∃ (N : ℕ) (g : Finset (Fin N × Fin N)), g ⊆ pairs (Fin N) ∧ g.card = m ∧ arrows g n

def leastEdges (n m : ℕ) : Prop := IsLeast {k | possible n k} m

def claim_1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ m, leastEdges n m ∧ m < 137 * n

def apart {V : Type} (R : V → V → Prop) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ R a b

def gap {V : Type} (R : V → V → Prop) (k : ℕ) : Prop :=
  ∃ A B : Finset V, A.card = k ∧ B.card = k ∧ apart R A B

def claim_2 : Prop :=
  ∀ (n N : ℕ) (c : ℝ), 1 < c → (N : ℝ) = c*n →
    ∀ g ⊆ pairs (Fin N), ∀ blue ⊆ g, ¬ pathOn (linked blue) n →
      ¬ pathOn (linked (g \ blue)) n →
      ∀ k : ℕ, |(k : ℝ) - n*(c-1)/2| ≤ 1/2 →
        gap (linked blue) k ∧ gap (linked (g \ blue)) k

variable {V : Type} [Fintype V]

theorem dfs (R : V → V → Prop) (n : ℕ) (no : ¬ pathOn R n) (d : ℕ) :
    ∀ (A B : Finset V) (l : List V),
    A.card = B.card + d →
    A.card + B.card + l.length = Fintype.card V →
    l.Nodup → l.IsChain R → l.length ≤ n →
    (∀ x ∈ l, x ∉ A ∧ x ∉ B) → apart R A B →
    ∃ U W : Finset V, U.card = W.card ∧ Fintype.card V + 1 ≤ 2*U.card + n ∧ apart R U W := by
  induction d with
  | zero =>
    intro A B l h htot hl hc hn _ hsep
    have hne : l.length ≠ n := fun e => no ⟨l, hl, hc, e⟩
    exact ⟨A, B, by omega, by omega, hsep⟩
  | succ d ih =>
    intro A B l h htot hl hc hn hfree hsep
    have hlt : l.length < n := lt_of_le_of_ne hn (fun e => no ⟨l, hl, hc, e⟩)
    by_cases step : ∃ x ∈ A, (x :: l).IsChain R
    · obtain ⟨x, hx, hchain⟩ := step
      have hxB := disjoint_left.mp hsep.1 hx
      have hxL : x ∉ l := fun xl => (hfree x xl).1 hx
      have hs := card_erase_add_one hx
      refine ih (A.erase x) B (x :: l) (by omega) (by simp only [List.length_cons]; omega)
        (List.nodup_cons.mpr ⟨hxL, hl⟩) hchain (by simpa using hlt) ?_ ?_
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨notMem_erase _ _, hxB⟩
        · exact ⟨fun e => (hfree y hy).1 (mem_of_mem_erase e), (hfree y hy).2⟩
      · exact ⟨hsep.1.mono_left (erase_subset _ _),
          fun y hy z hz => hsep.2 y (mem_of_mem_erase hy) z hz⟩
    · cases l with
      | nil =>
        obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by omega)
        exact (step ⟨x, hx, by simp⟩).elim
      | cons x l =>
        have hA := (hfree x (by simp)).1
        have hB := (hfree x (by simp)).2
        have hs := card_insert_of_notMem hB
        simp only [List.length_cons] at htot hlt
        refine ih A (insert x B) l (by omega) (by omega) hl.of_cons hc.tail (by omega) ?_ ?_
        · intro y hy
          have hy' := hfree y (by simp [hy])
          exact ⟨hy'.1, fun u => (mem_insert.mp u).elim
            (fun e => (List.nodup_cons.mp hl).1 (e ▸ hy)) hy'.2⟩
        · refine ⟨disjoint_insert_right.mpr ⟨hA, hsep.1⟩, ?_⟩
          intro y hy z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact fun edge => step ⟨y, hy, List.isChain_cons_cons.mpr ⟨edge, hc⟩⟩
          · exact hsep.2 y hy z hz

theorem balanced {R : V → V → Prop} {n : ℕ} (no : ¬ pathOn R n) :
    ∃ U W : Finset V, U.card = W.card ∧ Fintype.card V + 1 ≤ 2*U.card + n ∧ apart R U W :=
  dfs R n no (Fintype.card V) univ ∅ [] (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp [apart])

omit [Fintype V] in
theorem shrink {R : V → V → Prop} {A B : Finset V} {k : ℕ} (h : apart R A B)
    (hA : k ≤ A.card) (hB : k ≤ B.card) : gap R k := by
  obtain ⟨X, hx⟩ := powersetCard_nonempty.mpr hA
  obtain ⟨hX, x⟩ := mem_powersetCard.mp hx
  obtain ⟨Y, hy⟩ := powersetCard_nonempty.mpr hB
  obtain ⟨hY, y⟩ := mem_powersetCard.mp hy
  exact ⟨X, Y, x, y, h.1.mono hX hY, fun a ha b hb => h.2 a (hX ha) b (hY hb)⟩

theorem gap_of_short {R : V → V → Prop} {n k : ℕ} (no : ¬ pathOn R n)
    (bound : 2*k+n ≤ Fintype.card V + 1) : gap R k := by
  obtain ⟨A, B, eq, ineq, sep⟩ := balanced no
  exact shrink sep (by omega) (by omega)

theorem prove_claim_2 : claim_2 := by
  intro n N c _ hN g _ blue _ h₁ h₂ k hk
  have h : 2*k+n ≤ Fintype.card (Fin N) + 1 := by
    rw [Fintype.card_fin]
    have : 2*(k:ℝ)+n ≤ (N:ℝ)+1 := by nlinarith [(abs_le.mp hk).2]
    exact_mod_cast this
  exact ⟨gap_of_short h₁ h, gap_of_short h₂ h⟩

theorem row_sum [DecidableEq V] (S A B : Finset V) (ab : Disjoint A B) :
    S.card + A.card + B.card ≤ Fintype.card V + (S ∩ A).card + (S ∩ B).card := by
  have hc := card_union_add_card_inter S (A ∪ B)
  have hu := card_le_univ (S ∪ (A ∪ B))
  rw [inter_union_distrib_left, card_union_of_disjoint
    (ab.mono (show S ∩ A ⊆ A from inter_subset_right) (show S ∩ B ⊆ B from inter_subset_right)),
    card_union_of_disjoint ab] at hc
  omega

theorem cross {x y z t k : ℕ}
    (a : 2*k ≤ x+y+1) (b : 2*k ≤ z+t+1) (c : 2*k ≤ x+z+1) (d : 2*k ≤ y+t+1) :
    k ≤ x ∧ k ≤ t ∨ k ≤ y ∧ k ≤ z := by omega

omit [Fintype V] in
theorem linked_swap {g : Finset (V × V)} {x y : V} (h : linked g x y) : linked g y x :=
  h.symm

omit [Fintype V] in
theorem mixed_gap {g blue : Finset (V × V)} {U W A B : Finset V} {k : ℕ}
    (b : apart (linked blue) U W) (r : apart (linked (g \ blue)) A B)
    (h₁ : k ≤ (U ∩ A).card) (h₂ : k ≤ (W ∩ B).card) : gap (linked g) k := by
  refine shrink ⟨b.1.mono (show U ∩ A ⊆ U from inter_subset_left) (show W ∩ B ⊆ W from inter_subset_left), ?_⟩ h₁ h₂
  intro x hx y hy edge
  obtain ⟨xu, xa⟩ := mem_inter.mp hx
  obtain ⟨yw, yb⟩ := mem_inter.mp hy
  have hb := b.2 x xu y yw
  apply r.2 x xa y yb
  exact edge.imp (fun e => mem_sdiff.mpr ⟨e, fun h => hb (Or.inl h)⟩)
    (fun e => mem_sdiff.mpr ⟨e, fun h => hb (Or.inr h)⟩)

theorem arrow_of_expansion {g : Finset (V × V)} {n k : ℕ}
    (size : 4*k+3*n ≤ Fintype.card V+5) (hit : ¬ gap (linked g) k) : arrows g n := by
  intro blue _
  by_contra! h
  obtain ⟨U, W, eq, ineq, b⟩ := balanced h.1
  obtain ⟨A, B, eq', ineq', r⟩ := balanced h.2
  have s₁ := row_sum U A B r.1
  have s₂ := row_sum W A B r.1
  have s₃ := row_sum A U W b.1
  have s₄ := row_sum B U W b.1
  rw [inter_comm A, inter_comm A] at s₃
  rw [inter_comm B, inter_comm B] at s₄
  apply hit
  rcases cross (x := (U ∩ A).card) (y := (U ∩ B).card)
      (z := (W ∩ A).card) (t := (W ∩ B).card) (k := k)
      (by omega) (by omega) (by omega) (by omega) with h | h
  · exact mixed_gap b r h.1 h.2
  · exact mixed_gap b ⟨r.1.symm, fun x hx y hy a => r.2 y hy x hx (linked_swap a)⟩ h.1 h.2

theorem twice_pairs (W : Type) [Fintype W] [LinearOrder W] :
    2 * (pairs W).card + Fintype.card W = Fintype.card W * Fintype.card W := by
  let U : Finset W := univ
  let lt : W × W → Prop := fun e => e.1 < e.2
  have h := card_filter_add_card_filter_not (s := U.offDiag) lt
  have p : U.offDiag.filter lt = pairs W := by
    ext e
    simp only [mem_filter, mem_offDiag, U, pairs, lt, mem_univ, true_and]
    exact and_iff_right_of_imp (fun h => h.ne)
  have pp : U.offDiag.filter (fun e => ¬ lt e) = (pairs W).image Prod.swap := by
    ext ⟨x,y⟩
    simp only [mem_filter, mem_offDiag, U, lt, mem_univ, true_and, mem_image, pairs]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨(y,x), lt_of_le_of_ne (le_of_not_gt h') (Ne.symm h), rfl⟩
    · rintro ⟨⟨a,b⟩, h, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (b,a) = (x,y) from e)
      exact ⟨h.ne.symm, not_lt_of_gt h⟩
  rw [p, pp, card_image_of_injective _ Prod.swap_injective, offDiag_card, show U = univ from rfl,
    card_univ] at h
  have hle : Fintype.card W ≤ Fintype.card W * Fintype.card W := by
    simpa [sq] using Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card W)
  omega

noncomputable def orderedPair [LinearOrder V] (e : V × V) : V × V :=
  if e.1 < e.2 then e else e.swap

noncomputable def bridges [LinearOrder V] (A B : Finset V) :=
  (A ×ˢ B).image orderedPair

omit [Fintype V] in
theorem count_bridges [LinearOrder V] {A B : Finset V} (h : Disjoint A B) :
    (bridges A B).card = A.card * B.card := by
  rw [bridges, ← card_product, card_image_iff]
  rintro ⟨x,y⟩ xy ⟨a,b⟩ ab eq
  obtain ⟨hx, hy⟩ := mem_product.mp xy
  obtain ⟨ha, hb⟩ := mem_product.mp ab
  simp only [orderedPair, Prod.swap_prod_mk] at eq
  split at eq <;> split at eq
  · exact eq
  · exact (disjoint_iff_ne.mp h x hx b hb (Prod.mk.inj eq).1).elim
  · exact (disjoint_iff_ne.mp h x hx b hb (Prod.mk.inj eq).2).elim
  · exact Prod.ext (Prod.mk.inj eq).2 (Prod.mk.inj eq).1

theorem bridges_sub [LinearOrder V] {A B : Finset V} (h : Disjoint A B) :
    bridges A B ⊆ pairs V := by
  intro e he
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp he
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  have hne : x ≠ y := disjoint_iff_ne.mp h x hx y hy
  simp only [orderedPair, pairs, mem_filter, mem_univ, true_and]
  split
  · assumption
  · exact lt_of_le_of_ne (le_of_not_gt (by assumption)) hne.symm

omit [Fintype V] in
theorem avoid_bridges [LinearOrder V] {A B : Finset V} {g : Finset (V × V)}
    (h : apart (linked g) A B) : Disjoint g (bridges A B) := by
  rw [disjoint_left]
  rintro e he he'
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp he'
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  apply h.2 x hx y hy
  unfold orderedPair at he
  split at he
  · exact Or.inl he
  · exact Or.inr he

variable {D : Type}

noncomputable def mean (s : Finset D) (p : ℝ) (F : Finset D → ℝ) : ℝ :=
  ∑ a ∈ s.powerset, p^a.card * (1-p)^(s.card - a.card) * F a

noncomputable def chance (s : Finset D) (p : ℝ) (P : Finset D → Prop) : ℝ :=
  mean s p (fun g => if P g then 1 else 0)

theorem mean_eq {s : Finset D} {p : ℝ} {F G : Finset D → ℝ}
    (h : ∀ a ⊆ s, F a = G a) : mean s p F = mean s p G :=
  sum_congr rfl (fun a ha => by rw [h a (mem_powerset.mp ha)])

theorem mean_le {s : Finset D} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {F G : Finset D → ℝ}
    (h : ∀ a ⊆ s, F a ≤ G a) : mean s p F ≤ mean s p G := by
  apply sum_le_sum
  intro a ha
  exact mul_le_mul_of_nonneg_left (h a (mem_powerset.mp ha))
    (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))

theorem mean_add (s : Finset D) (p : ℝ) (F G : Finset D → ℝ) :
    mean s p (fun g => F g + G g) = mean s p F + mean s p G := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_sub (s : Finset D) (p : ℝ) (F G : Finset D → ℝ) :
    mean s p (fun g => F g - G g) = mean s p F - mean s p G := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_scale (s : Finset D) (p c : ℝ) (F : Finset D → ℝ) :
    mean s p (fun g => c * F g) = c * mean s p F := by
  simp only [mean, mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem mean_sum {I : Type} (s : Finset D) (p : ℝ) (I₀ : Finset I)
    (F : I → Finset D → ℝ) : mean s p (fun g => ∑ i ∈ I₀, F i g) =
    ∑ i ∈ I₀, mean s p (F i) := by
  simp only [mean, mul_sum]
  rw [sum_comm]

theorem binomialSum (s : Finset D) (x y : ℝ) :
    ∑ a ∈ s.powerset, x^a.card * y^(s.card - a.card) = (x+y)^s.card := by
  have h := prod_add (fun _ : D => x) (fun _ => y) s
  simp only [prod_const] at h
  rw [h]
  exact sum_congr rfl fun a ha => by rw [card_sdiff_of_subset (mem_powerset.mp ha)]

theorem mean_const (s : Finset D) (p b : ℝ) : mean s p (fun _ => b) = b := by
  unfold mean
  rw [← sum_mul, binomialSum, show p+(1-p) = 1 by ring, one_pow, one_mul]

theorem mean_insert {s : Finset D} {x : D} (hx : x ∉ s) (p : ℝ) (F : Finset D → ℝ) :
    mean (insert x s) p F = (1-p)*mean s p F + p*mean s p (fun a => F (insert x a)) := by
  unfold mean
  rw [sum_powerset_insert hx, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro a ha
    have h := card_le_card (mem_powerset.mp ha)
    rw [card_insert_of_notMem hx, show s.card+1-a.card=s.card-a.card+1 by omega, pow_succ]
    ring
  · apply sum_congr rfl
    intro a ha
    have h : x ∉ a := fun z => hx (mem_powerset.mp ha z)
    rw [card_insert_of_notMem hx, card_insert_of_notMem h, Nat.add_sub_add_right, pow_succ]
    ring

theorem moments (s : Finset D) (p : ℝ) :
    mean s p (fun a => (a.card : ℝ)) = s.card*p ∧
    mean s p (fun a => (a.card : ℝ)^2) = (s.card*p)^2 + s.card*p*(1-p) := by
  induction s using Finset.induction_on with
  | empty => simp [mean]
  | @insert x s hx ih =>
    have plus : mean s p (fun a => ((insert x a).card : ℝ)) =
        mean s p (fun a => (a.card : ℝ) + 1) := by
      apply mean_eq
      intro a ha
      rw [card_insert_of_notMem (show x ∉ a from fun h => hx (ha h))]
      push_cast
      rfl
    have sq : mean s p (fun a => ((insert x a).card : ℝ)^2) =
        mean s p (fun a => (a.card : ℝ)^2 + 2*a.card + 1) := by
      apply mean_eq
      intro a ha
      rw [card_insert_of_notMem (show x ∉ a from fun h => hx (ha h))]
      push_cast
      ring
    constructor
    · rw [mean_insert hx, plus, mean_add, mean_const, ih.1, card_insert_of_notMem hx]
      push_cast
      ring
    · rw [mean_insert hx, sq, mean_add, mean_add, mean_scale, mean_const, ih.1, ih.2,
          card_insert_of_notMem hx]
      push_cast
      ring

theorem variance (s : Finset D) (p : ℝ) :
    mean s p (fun a => ((a.card : ℝ) - s.card*p)^2) = s.card*p*(1-p) := by
  have h : mean s p (fun a => ((a.card : ℝ) - s.card*p)^2) =
      mean s p (fun a => (a.card : ℝ)^2 - 2*(s.card*p)*a.card + (s.card*p)^2) := by
    apply mean_eq
    intros
    ring
  rw [h, mean_add, mean_sub, mean_scale, mean_const, (moments s p).1, (moments s p).2]
  ring

theorem avoid_exact {s b : Finset D} (p : ℝ) (hb : b ⊆ s) :
    chance s p (fun g => Disjoint g b) = (1-p)^b.card := by
  have hr : s.powerset.filter (fun g => Disjoint g b) = (s \ b).powerset := by
    ext g
    simp only [mem_filter, mem_powerset, subset_sdiff]
  unfold chance mean
  simp only [mul_ite, mul_one, mul_zero]
  have hc₁ : (p + (1-p))^(s \ b).card = 1 := by rw [show p + (1-p) = 1 by ring, one_pow]
  rw [← sum_filter, hr, ← mul_one ((1-p)^b.card)]
  conv_rhs => rhs; rw [← hc₁, ← binomialSum]
  rw [mul_sum]
  apply sum_congr rfl
  intro g hg
  have hin := card_le_card (mem_powerset.mp hg)
  have hc := card_sdiff_add_card_eq_card hb
  rw [show s.card-g.card=b.card+((s \ b).card-g.card) by omega, pow_add]
  ring

theorem chance_compl (s : Finset D) (p : ℝ) (P : Finset D → Prop) :
    chance s p (fun a => ¬ P a) = 1 - chance s p P := by
  unfold chance
  conv_rhs => lhs; rw [← mean_const s p 1]
  rw [← mean_sub]
  apply mean_eq
  intro g _
  by_cases h : P g <;> simp [h]

theorem chance_le {s : Finset D} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {P Q : Finset D → Prop} (h : ∀ g ⊆ s, P g → Q g) : chance s p P ≤ chance s p Q := by
  apply mean_le hp hp'
  intro g hg
  by_cases a : P g
  · simp [a, h g hg a]
  · simp [a]
    split <;> norm_num

theorem chance_nonneg (s : Finset D) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (P : Finset D → Prop) : 0 ≤ chance s p P := by
  rw [← mean_const s p 0]
  apply mean_le hp hp'
  intros
  split <;> norm_num

theorem chance_union (s : Finset D) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (P Q : Finset D → Prop) :
    chance s p (fun a => P a ∨ Q a) ≤ chance s p P + chance s p Q := by
  unfold chance
  rw [← mean_add]
  apply mean_le hp hp'
  intro a _
  by_cases h : P a <;> by_cases h' : Q a <;> norm_num [h,h']

theorem chance_markov (s : Finset D) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (P : Finset D → Prop) (F : Finset D → ℝ) (b : ℝ)
    (nonneg : ∀ g ⊆ s, 0 ≤ F g) (hit : ∀ g ⊆ s, P g → b ≤ F g) :
    b * chance s p P ≤ mean s p F := by
  unfold chance
  rw [← mean_scale]
  apply mean_le hp hp'
  intro g hg
  by_cases h : P g
  · simpa [h] using hit g hg h
  · simpa [h] using nonneg g hg

theorem chance_chebyshev (s : Finset D) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    chance s p (fun a => t ≤ |(a.card : ℝ) - s.card*p|) ≤ s.card*p*(1-p)/t^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht), mul_comm, ← variance]
  apply chance_markov _ hp hp'
  · exact fun _ _ => sq_nonneg _
  · intro g _ hg
    exact le_trans (pow_le_pow_left₀ ht.le hg 2) (sq_abs _).le

noncomputable def countMiss [LinearOrder V] (k : ℕ) (g : Finset (V × V)) : ℝ :=
  ∑ A ∈ (univ : Finset V).powersetCard k,
    ∑ B ∈ (univ \ A).powersetCard k, if Disjoint g (bridges A B) then (1 : ℝ) else 0

theorem missed_pairs [LinearOrder V] (k : ℕ) (p : ℝ) :
    mean (pairs V) p (countMiss k) =
      ((Fintype.card V).choose k : ℝ) * ((Fintype.card V-k).choose k : ℝ) *
        (1-p)^(k*k) := by
  unfold countMiss
  rw [mean_sum, mul_assoc, ← card_univ (α := V), ← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro A ha
  have hA := (mem_powersetCard.mp ha).2
  rw [mean_sum, ← show (univ \ A).card = (univ : Finset V).card-k by
      rw [card_sdiff_of_subset (subset_univ A), hA],
    ← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro B hb
  obtain ⟨hb', hB⟩ := mem_powersetCard.mp hb
  have h := (subset_sdiff.mp hb').2.symm
  refine Eq.trans ?_ ((avoid_exact p (bridges_sub h)).trans (by rw [count_bridges h, hA, hB]))
  apply mean_eq
  intro g _
  by_cases hg : Disjoint g (bridges A B) <;> simp [hg]

theorem countPos [LinearOrder V] (k : ℕ) (g : Finset (V × V)) : 0 ≤ countMiss k g := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem gapPositive [LinearOrder V] {k : ℕ} {g : Finset (V × V)} (h : gap (linked g) k) :
    1 ≤ countMiss k g := by
  obtain ⟨A,B,ha,hb,h⟩ := h
  have hA : A ∈ (univ : Finset V).powersetCard k :=
    mem_powersetCard.mpr ⟨subset_univ _,ha⟩
  have hB : B ∈ (univ \ A).powersetCard k :=
    mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨subset_univ _,h.1.symm⟩,hb⟩
  unfold countMiss
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num) hA)
  refine le_trans ?_ (single_le_sum (fun _ _ => by split <;> norm_num) hB)
  simp [avoid_bridges h]

theorem chooseTerm (N k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (N.choose k : ℝ) * (x^k * y^(N-k)) ≤ (x+y)^N := by
  let s := (univ : Finset (Fin N))
  have hs : s.card = N := by simp [s]
  have sub : s.powersetCard k ⊆ s.powerset :=
    fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  calc
    _ = ∑ a ∈ s.powersetCard k, x^a.card * y^(s.card-a.card) := by
      rw [sum_powersetCard k s (fun i => x^i * y^(s.card-i)), hs, nsmul_eq_mul]
    _ ≤ ∑ a ∈ s.powerset, x^a.card * y^(s.card-a.card) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ = _ := by rw [binomialSum, hs]

theorem chooseTwo (N k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (N.choose k : ℝ) * ((N-k).choose k : ℝ) * x^(2*k) ≤ (1+2*x)^N := by
  have h := chooseTerm (N-k) k hx (by norm_num : (0 : ℝ) ≤ 1)
  rw [one_pow,mul_one] at h
  calc
    _ = ((N.choose k : ℝ) * x^k) * (((N-k).choose k : ℝ) * x^k) := by
      rw [two_mul, pow_add]; ring
    _ ≤ (N.choose k : ℝ) * x^k * (x+1)^(N-k) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, show 1+2*x = x+(x+1) by ring]
      exact chooseTerm N k hx (by positivity)

theorem noHitBound (N k : ℕ) {p x a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : 0 < x) (ha : 1+2*x ≤ Real.exp a) (hb : x⁻¹ ≤ Real.exp b) :
    chance (pairs (Fin N)) p (fun g => gap (linked g) k) ≤
      Real.exp ((N:ℝ)*a + (2*k : ℕ)*b - p*k^2) := by
  have h₁ : (N.choose k : ℝ) * ((N-k).choose k : ℝ) ≤ (1+2*x)^N * (x⁻¹)^(2*k) := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact chooseTwo N k hx.le
  have h₂ : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  calc
    _ ≤ mean (pairs (Fin N)) p (countMiss k) := by
      simpa only [one_mul] using chance_markov (pairs (Fin N)) hp hp'
        (fun g => gap (linked g) k) (countMiss k) 1
        (fun g _ => countPos _ g) (fun _ _ hg => gapPositive hg)
    _ = (N.choose k : ℝ) * ((N-k).choose k : ℝ) * (1-p)^(k*k) := by
      rw [missed_pairs,Fintype.card_fin]
    _ ≤ (Real.exp a ^ N * Real.exp b ^ (2*k)) * Real.exp (-p) ^ (k*k) := by
      refine mul_le_mul (h₁.trans ?_) (pow_le_pow_left₀ (by linarith) h₂ _)
        (pow_nonneg (by linarith) _) (by positivity)
      exact mul_le_mul_of_nonneg (pow_le_pow_left₀ (by positivity) ha _)
        (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring

noncomputable def ratioX : ℝ := 143/686

theorem certA : 1+2*ratioX < Real.exp (0.3485) := by
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.3485) 6)
  norm_num [ratioX, sum_range_succ, Nat.factorial]

theorem certB : ratioX⁻¹ < Real.exp (1.56806) := by
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.56806) 10)
  norm_num [ratioX, sum_range_succ, Nat.factorial]

noncomputable def edgeMean (n : ℕ) : ℝ := n * (7.29:ℝ)^2 * 5.14 / 2

def rounding (N k : ℕ → ℕ) : Prop :=
  ∀ n, |(N n:ℝ) - 7.29*n| ≤ 1 ∧ |(k n:ℝ) - (7.29-3)*n/4| ≤ 1

noncomputable def graphProb (N : ℕ) (p : ℝ) (P : Finset (Fin N × Fin N) → Prop) :=
  chance (pairs (Fin N)) p P

def favourable {N : ℕ} (n k : ℕ) (ε : ℝ) (g : Finset (Fin N × Fin N)) : Prop :=
  |(g.card:ℝ) - edgeMean n| < ε * edgeMean n ∧ g.card < 137*n ∧ ¬ gap (linked g) k

def claim_3 : Prop :=
  ∀ N k : ℕ → ℕ, rounding N k → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => graphProb (N n) (5.14/n) (favourable n (k n) ε)) atTop (𝓝 1)

theorem mean_offset (n N : ℕ) (hn : 1 ≤ (n:ℝ)) (hN : |(N:ℝ) - 7.29*n| ≤ 1) :
    |((pairs (Fin N)).card : ℝ) * (5.14/n) - edgeMean n| ≤ 60 := by
  have hc := twice_pairs (Fin N)
  rw [Fintype.card_fin] at hc
  have he : 2*((pairs (Fin N)).card : ℝ) + N = (N:ℝ) * N := by exact_mod_cast hc
  obtain ⟨l,r⟩ := abs_le.mp hN
  rw [abs_le]
  have hn' : 0 < (n:ℝ) := by linarith
  have h₁ : (7.29*n-1:ℝ)^2 ≤ (N:ℝ)^2 := by
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h₂ : (N:ℝ)^2 ≤ (7.29*n+1:ℝ)^2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  unfold edgeMean
  constructor
  · field_simp
    nlinarith
  · field_simp
    nlinarith

theorem exponent_bound (n N k : ℕ) (hn : 1 ≤ (n:ℝ))
    (hN : |(N:ℝ) - 7.29*n| ≤ 1) (hk : |(k:ℝ) - (7.29-3)*n/4| ≤ 1) :
    (N:ℝ)*0.3485 + (2*k : ℕ)*(1.56806:ℝ) - (5.14/n)*k^2 ≤ 16 - 0.008*n := by
  obtain ⟨l,r⟩ := abs_le.mp hN
  obtain ⟨l',r'⟩ := abs_le.mp hk
  have hn' : 0 < (n:ℝ) := by linarith
  have tan : 5.14*(2*1.0725*k-1.0725^2*n) ≤ (5.14/(n:ℝ))*k^2 := by
    field_simp
    nlinarith [sq_nonneg ((k : ℝ)-1.0725*n)]
  push_cast
  linarith

theorem chance_at_most_one (s : Finset D) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (P : Finset D → Prop) : chance s p P ≤ 1 := by
  have h := chance_nonneg s hp hp' (fun a => ¬ P a)
  rw [chance_compl] at h
  linarith

theorem chance_one {N : ℕ → ℕ} {p : ℕ → ℝ}
    {good : ∀ n : ℕ, Finset (Fin (N n) × Fin (N n)) → Prop} {b : ℕ → ℝ}
    (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ n in atTop,
      graphProb (N n) (p n) (fun g => ¬ good n g) ≤ b n) :
    Tendsto (fun n => graphProb (N n) (p n) (good n)) atTop (𝓝 1) := by
  have low : Tendsto (fun n => 1-b n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [h] with n hn
    unfold graphProb at *
    rw [chance_compl] at hn
    linarith
  · filter_upwards [hp] with n hn
    exact chance_at_most_one _ hn.1 hn.2 _

theorem event_mono {N : ℕ → ℕ} {p : ℕ → ℝ}
    {P Q : ∀ n : ℕ, Finset (Fin (N n) × Fin (N n)) → Prop}
    (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (h : Tendsto (fun n => graphProb (N n) (p n) (P n)) atTop (𝓝 1))
    (sub : ∀ᶠ n in atTop, ∀ g ⊆ pairs (Fin (N n)), P n g → Q n g) :
    Tendsto (fun n => graphProb (N n) (p n) (Q n)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [hp,sub] with n hn hs
    exact chance_le hn.1 hn.2 hs
  · filter_upwards [hp] with n hn
    exact chance_at_most_one _ hn.1 hn.2 _

theorem parameter_valid : ∀ᶠ n : ℕ in atTop, 0 ≤ (5.14:ℝ)/n ∧ (5.14:ℝ)/n ≤ 1 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 6)] with n hn
  exact ⟨by positivity, (div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr (by linarith)⟩

theorem complement_bound (N k n : ℕ) (ε δ : ℝ) (hd : 0 < δ) (he : δ ≤ ε)
    (hd' : δ ≤ 1/10) (hn : 60 ≤ (n:ℝ)) (ht : 60 ≤ δ*n)
    (hN : |(N:ℝ) - 7.29*n| ≤ 1) (hk : |(k:ℝ) - (7.29-3)*n/4| ≤ 1) :
    graphProb N (5.14/n) (fun g => ¬ favourable n k ε g) ≤
    138/(δ^2*n) + Real.exp (16 - 0.008*n) := by
  let s := pairs (Fin N)
  let p : ℝ := 5.14/n
  let M : ℝ := s.card*p
  have hn' : 0 < (n:ℝ) := by linarith
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_iff₀ hn').mpr (by linarith)
  have hm : 0 ≤ M := mul_nonneg (by positivity) hp
  have hmn : |M - edgeMean n| ≤ 60 := mean_offset n N (by linarith) hN
  have hedge : edgeMean n = 136.580337*n := by unfold edgeMean; ring
  have hbad : ∀ g ⊆ s, ¬ favourable n k ε g →
      δ*n ≤ |(g.card:ℝ)-M| ∨ gap (linked g) k := by
    intro g _ h
    by_contra! fail
    apply h
    have dist := abs_sub_le (g.card:ℝ) M (edgeMean n)
    have hc : |(g.card:ℝ)-edgeMean n| < 2*δ*n := by linarith [fail.1]
    refine ⟨?_, ?_, fail.2⟩
    · rw [hedge] at *
      nlinarith [mul_le_mul_of_nonneg_right he hn'.le, mul_pos hd hn']
    · have hlow := (abs_lt.mp hc).2
      have : (g.card:ℝ) < 137*n := by
        nlinarith [mul_le_mul_of_nonneg_right hd' hn'.le]
      exact_mod_cast this
  apply (chance_le hp hp' hbad).trans
  apply (chance_union s hp hp' _ _).trans
  apply add_le_add
  · apply (chance_chebyshev s hp hp' (mul_pos hd hn')).trans
    change M*(1-p)/(δ*(n:ℝ))^2 ≤ _
    have htop : M*(1-p) ≤ 138*n := by
      nlinarith [(abs_le.mp hmn).2, mul_nonneg hm hp]
    apply (div_le_div_of_nonneg_right htop (sq_nonneg _)).trans
    exact le_of_eq (by field_simp)
  · exact (noHitBound N k hp hp' (show 0 < ratioX by norm_num [ratioX])
      certA.le certB.le).trans (Real.exp_le_exp.mpr (exponent_bound n N k (by linarith) hN hk))

theorem decay_exp (a b : ℝ) (hb : 0 < b) :
    Tendsto (fun n : ℕ => Real.exp (a-b*n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => a-b*n) atTop atBot := by
    refine tendsto_atBot.2 (fun x => ?_)
    filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hb).eventually
        (eventually_ge_atTop (a-x))] with n hn
    linarith
  exact Real.tendsto_exp_atBot.comp h

theorem prove_claim_3 : claim_3 := by
  intro N k rounded ε he
  let δ := min ε (1/10)
  have hd : 0 < δ := lt_min he (by norm_num)
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ : Tendsto (fun n : ℕ => (138:ℝ)/(δ^2*n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hc.const_mul_atTop (sq_pos_of_pos hd))
  have h₂ := decay_exp 16 0.008 (by norm_num)
  have hsum := h₁.add h₂
  rw [zero_add] at hsum
  refine chance_one (N := N) (good := fun n => favourable n (k n) ε) parameter_valid hsum ?_
  filter_upwards [hc.eventually (eventually_ge_atTop 60),
    (hc.const_mul_atTop hd).eventually (eventually_ge_atTop 60)] with n hn ht
  exact complement_bound (N n) (k n) n ε δ hd (min_le_left _ _) (min_le_right _ _) hn ht
    (rounded n).1 (rounded n).2

noncomputable def cutSize (n : ℕ) := ⌈((7.29:ℝ)-3)*n/4⌉₊

theorem both_roundings {N : ℕ → ℕ} (hN : ∀ n, |(N n:ℝ)-7.29*n| ≤ 1) :
    rounding N cutSize ∧ ∀ n, 4*cutSize n + 3*n ≤ N n + 5 := by
  have hs (n : ℕ) := Nat.le_ceil (((7.29:ℝ)-3)*n/4)
  have ht (n : ℕ) := Nat.ceil_lt_add_one
    (show (0:ℝ) ≤ (7.29-3)*n/4 by
      have : (0:ℝ) ≤ 7.29-3 := by norm_num
      positivity)
  constructor
  · intro n
    exact ⟨hN n, abs_le.mpr (by unfold cutSize; constructor <;> linarith [hs n, ht n])⟩
  · intro n
    have h : 4*(cutSize n:ℝ) + 3*n ≤ (N n:ℝ) + 5 := by
      unfold cutSize
      linarith [ht n, (abs_le.mp (hN n)).1]
    exact_mod_cast h

def claim_4 : Prop :=
  ∀ N : ℕ → ℕ, (∀ n, |(N n:ℝ)-7.29*n| ≤ 1) →
    Tendsto (fun n : ℕ => graphProb (N n) (5.14/n) (fun g => arrows g n)) atTop (𝓝 1)

theorem high_probability {N : ℕ → ℕ} (hN : ∀ n, |(N n:ℝ)-7.29*n| ≤ 1) :
    Tendsto (fun n : ℕ => graphProb (N n) (5.14/n)
      (fun g => arrows g n ∧ g.card < 137*n)) atTop (𝓝 1) := by
  obtain ⟨r,s⟩ := both_roundings hN
  have h := prove_claim_3 N cutSize r 1 zero_lt_one
  refine event_mono (N := N) (P := fun n => favourable n (cutSize n) 1)
    parameter_valid h (.of_forall fun n g _ hg => ?_)
  exact ⟨arrow_of_expansion (by rw [Fintype.card_fin]; exact s n) hg.2.2, hg.2.1⟩

theorem prove_claim_4 : claim_4 := by
  intro N hN
  exact event_mono (N := N) (P := fun n g => arrows g n ∧ g.card < 137*n)
    parameter_valid (high_probability hN) (.of_forall fun _ _ _ h => h.1)

theorem witness_positive {s : Finset D} {p : ℝ} {P : Finset D → Prop}
    (h : 0 < chance s p P) : ∃ a ⊆ s, P a := by
  unfold chance mean at h
  obtain ⟨a,ha,ne⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  refine ⟨a, mem_powerset.mp ha, ?_⟩
  by_contra hn
  simp [hn] at ne

theorem minimum_bound {n N : ℕ} {g : Finset (Fin N × Fin N)}
    (hg : g ⊆ pairs (Fin N)) (ha : arrows g n) : ∃ m, leastEdges n m ∧ m ≤ g.card := by
  have hp : possible n g.card := ⟨N,g,hg,rfl,ha⟩
  have hall : ∃ j, possible n j := ⟨_,hp⟩
  exact ⟨Nat.find hall, ⟨Nat.find_spec hall, fun _ hk => Nat.find_min' hall hk⟩,
    Nat.find_min' hall hp⟩

theorem prove_claim_1 : claim_1 := by
  let N : ℕ → ℕ := fun n => ⌊(7.29:ℝ)*n⌋₊
  have hN : ∀ n, |(N n:ℝ)-7.29*n| ≤ 1 := by
    intro n
    dsimp [N]
    have h₁ := Nat.lt_floor_add_one ((7.29:ℝ)*n)
    have h₂ := Nat.floor_le (show (0:ℝ) ≤ 7.29*n by positivity)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  filter_upwards [(high_probability hN).eventually (lt_mem_nhds zero_lt_one)] with n hn
  obtain ⟨g,hg,ha,he⟩ := witness_positive hn
  obtain ⟨m,hm,le⟩ := minimum_bound hg ha
  exact ⟨m,hm,lt_of_le_of_lt le he⟩

noncomputable def exponentValue (c d : ℝ) :=
  let α := (c-3)/4
  c*Real.log c - 2*α*Real.log α - (c-2*α)*Real.log (c-2*α) - d*α^2

def claim_5 : Prop := exponentValue 7.29 5.14 < -0.008

theorem prove_claim_5 : claim_5 := by
  have h₁ : Real.log ((7.29:ℝ)/5.145) < 0.3485 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    rw [show (7.29:ℝ)/5.145 = 1+2*ratioX by norm_num [ratioX]]
    exact certA
  have h₂ : Real.log ((5.145:ℝ)/1.0725) < 1.56806 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    rw [show (5.145:ℝ)/1.0725 = ratioX⁻¹ by norm_num [ratioX]]
    exact certB
  rw [Real.log_div (by norm_num) (by norm_num)] at h₁ h₂
  unfold claim_5 exponentValue
  dsimp only
  rw [show ((7.29:ℝ)-3)/4 = 1.0725 by norm_num, show (7.29:ℝ)-2*1.0725=5.145 by norm_num]
  linarith

def grows (ω : ℕ → ℝ) : Prop :=
  Tendsto ω atTop atTop ∧ ∀ᶠ n : ℕ in atTop, ω n ≤ n

noncomputable def thirdLen (ε : ℝ) (n : ℕ) := ⌈(1-ε)*n/3⌉₊ + 1

def claim_6 : Prop :=
  ∀ ω : ℕ → ℝ, grows ω → ∀ ε : ℝ, 0 < ε → ε < 1 →
    Tendsto (fun n : ℕ => graphProb n (ω n/n) (fun g => arrows g (thirdLen ε n))) atTop (𝓝 1)

theorem growsValid {ω : ℕ → ℝ} (ho : grows ω) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ ω n/n ∧ ω n/n ≤ 1 := by
  filter_upwards [ho.2, ho.1.eventually (eventually_ge_atTop 0),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 0)] with n hn hl hp
  exact ⟨div_nonneg hl hp.le, (div_le_iff₀ hp).mpr (by simpa using hn)⟩

theorem dense_gap_free (ω : ℕ → ℝ) (ho : grows ω) (s : ℝ) (hs : 0 < s) (k : ℕ → ℕ)
    (hk : ∀ᶠ n in atTop, s*n ≤ (k n:ℝ)) :
    Tendsto (fun n : ℕ => graphProb n (ω n/n) (fun g => ¬ gap (linked g) (k n)))
      atTop (𝓝 1) := by
  refine chance_one (N := fun n => n) (good := fun n g => ¬ gap (linked g) (k n))
    (growsValid ho) (decay_exp 0 1 zero_lt_one) ?_
  filter_upwards [growsValid ho, hk, ho.1.eventually (eventually_ge_atTop (3/s^2)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 0)]
      with n hp hn hω hn'
  simp only [not_not, graphProb]
  have ha : 1+2*(1:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have hb : (1:ℝ)⁻¹ ≤ Real.exp 0 := by simp
  apply (noHitBound n _ hp.1 hp.2 zero_lt_one ha hb).trans
  apply Real.exp_le_exp.mpr
  have aux : 3*(n:ℝ) ≤ (ω n/n) * (s*n)^2 := by
    have hh := (div_le_iff₀ (sq_pos_of_pos hs)).mp hω
    calc
      _ ≤ ω n * s^2 * n := mul_le_mul_of_nonneg_right hh hn'.le
      _ = _ := by field_simp
  have low := aux.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hs.le hn'.le) hn 2) hp.1)
  linarith

theorem prove_claim_6 : claim_6 := by
  intro ω ho ε he he'
  let k := fun n : ℕ => ⌊ε*n/8⌋₊
  have hl := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop he).eventually
    (eventually_ge_atTop 16)
  have hk : ∀ᶠ n in atTop, ε/16*n ≤ (k n:ℝ) := by
    filter_upwards [hl] with n hn
    unfold k
    linarith [Nat.lt_floor_add_one (ε*n/8)]
  refine event_mono (N := fun n => n) (P := fun n g => ¬ gap (linked g) (k n))
    (growsValid ho) (dense_gap_free ω ho (ε/16) (by positivity) k hk) ?_
  filter_upwards [hl] with n hn
  intro g _ hg
  apply arrow_of_expansion _ hg
  rw [Fintype.card_fin]
  have ht := Nat.ceil_lt_add_one
    (show (0:ℝ) ≤ (1-ε)*n/3 from div_nonneg (mul_nonneg (by linarith) (by positivity)) (by norm_num))
  have hb := Nat.floor_le (show (0:ℝ) ≤ ε*n/8 by positivity)
  have hh : 4*(k n:ℝ)+3*(thirdLen ε n:ℝ) ≤ n+5 := by
    unfold thirdLen k
    push_cast
    linarith
  exact_mod_cast hh

omit [Fintype V] in
theorem inside_chain {R : V → V → Prop} (S : Finset V)
    (h : ∀ u v, R u v → (u ∈ S ↔ v ∈ S))
    {w : V} {l : List V} (hc : (w::l).IsChain R) :
    ∀ v ∈ w::l, (w ∈ S ↔ v ∈ S) := by
  induction l generalizing w with
  | nil => simp
  | cons x l ih =>
    obtain ⟨e,c⟩ := List.isChain_cons_cons.mp hc
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · rfl
    · exact (h _ _ e).trans (ih c _ hv)

theorem inside_limit {R : V → V → Prop} (S : Finset V)
    (h : ∀ u v, R u v → (u ∈ S ↔ v ∈ S)) (l : List V)
    (hl : l.Nodup) (hc : l.IsChain R) :
    l.length ≤ S.card ∨ l.length + S.card ≤ Fintype.card V := by
  rw [← List.toFinset_card_of_nodup hl]
  cases l with
  | nil => simp
  | cons w l =>
    have same := inside_chain S h hc
    by_cases hw : w ∈ S
    · exact Or.inl (card_le_card fun v hv => (same _ (List.mem_toFinset.mp hv)).mp hw)
    · right
      have hd : Disjoint (w :: l).toFinset S :=
        disjoint_left.mpr fun v hv hs => hw ((same _ (List.mem_toFinset.mp hv)).mpr hs)
      rw [← card_union_of_disjoint hd]
      exact card_le_univ _

omit [Fintype V] in
theorem alternating_limit {R : V → V → Prop} (S : Finset V) (l : List V)
    (hl : l.Nodup) (hc : l.IsChain R)
    (hit : ∀ u v, u ∈ l → v ∈ l → R u v → u ∈ S ∨ v ∈ S) :
    l.length ≤ 2*S.card + 1 := by
  induction l using List.twoStepInduction generalizing S with
  | nil => simp
  | singleton => simp
  | cons_cons a b t it _ =>
    have hab := (List.isChain_cons_cons.mp hc).1
    obtain ⟨z,hz,hzt⟩ : ∃ z ∈ S, z ∉ t := by
      rcases hit a b (by simp) (by simp) hab with ha | hb
      · exact ⟨a,ha,fun h' => (List.nodup_cons.mp hl).1 (by simp [h'])⟩
      · exact ⟨b,hb,(List.nodup_cons.mp hl.of_cons).1⟩
    have aux := it (S.erase z) hl.of_cons.of_cons hc.tail.tail (by
      intro u v hu hv huv
      have hz' : u ≠ z := fun eq => hzt (eq ▸ hu)
      have hz'' : v ≠ z := fun eq => hzt (eq ▸ hv)
      exact (hit u v (by simp [hu]) (by simp [hv]) huv).imp
        (fun h' => mem_erase.mpr ⟨hz',h'⟩) (fun h' => mem_erase.mpr ⟨hz'',h'⟩))
    simp only [List.length_cons]
    have := card_erase_add_one hz
    omega

def claim_7 : Prop :=
  ∀ (N : ℕ) (g : Finset (Fin N × Fin N)), g ⊆ pairs (Fin N) →
    ∃ blue ⊆ g, ∀ m : ℕ, pathOn (linked blue) m ∨ pathOn (linked (g \ blue)) m →
      3 * (m-1) ≤ 2*N

theorem prove_claim_7 : claim_7 := by
  intro N g _
  have le : N/3 ≤ (univ : Finset (Fin N)).card := by simp; omega
  obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr le
  have hs := (mem_powersetCard.mp hS).2
  let blue := g.filter fun e => (e.1 ∈ S ↔ e.2 ∈ S)
  refine ⟨blue, filter_subset _ _, ?_⟩
  have hb : ∀ u v, linked blue u v → (u ∈ S ↔ v ∈ S) := by
    rintro u v (h|h)
    · exact (mem_filter.mp h).2
    · exact (mem_filter.mp h).2.symm
  have hr : ∀ u v, linked (g \ blue) u v → u ∈ S ∨ v ∈ S := by
    intro u v h
    by_contra! bad
    rcases h with h | h
    · obtain ⟨hg,nb⟩ := mem_sdiff.mp h
      exact nb (mem_filter.mpr ⟨hg,by simp [bad.1,bad.2]⟩)
    · obtain ⟨hg,nb⟩ := mem_sdiff.mp h
      exact nb (mem_filter.mpr ⟨hg,by simp [bad.1,bad.2]⟩)
  rintro m (⟨l,hl,hc,rfl⟩ | ⟨l,hl,hc,rfl⟩)
  · have := inside_limit S hb l hl hc
    rw [Fintype.card_fin] at this
    omega
  · have := alternating_limit S l hl hc fun u v _ _ => hr u v
    omega

omit [Fintype V] in
theorem all_in_chain {R : V → V → Prop} {S : Finset V}
    (h : ∀ u v, R u v → (u ∈ S ↔ v ∈ S)) {l : List V} (hc : l.IsChain R) :
    ∀ a ∈ l, ∀ b ∈ l, a ∈ S ↔ b ∈ S := by
  cases l with
  | nil => simp
  | cons w l =>
    intro a ha b hb
    exact (inside_chain S h hc _ ha).symm.trans (inside_chain S h hc _ hb)

omit [Fintype V] in
theorem length_in {l : List V} {S : Finset V} (hl : l.Nodup)
    (h : ∀ x ∈ l, x ∈ S) : l.length ≤ S.card := by
  rw [← List.toFinset_card_of_nodup hl]
  exact card_le_card fun x hx => h x (List.mem_toFinset.mp hx)

omit [Fintype V] in
theorem chain_mono {R T : V → V → Prop} {l : List V} (c : l.IsChain R)
    (h : ∀ u v, u ∈ l → v ∈ l → R u v → T u v) : l.IsChain T := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      exact .cons_cons (h x y (by simp) (by simp) (List.isChain_cons_cons.mp c).1)
        (ih c.tail (fun u v hu hv => h u v (by simp [hu]) (by simp [hv])))

omit [Fintype V] in
theorem path_needs_edges {g : Finset (V × V)} {l : List V}
    (nd : l.Nodup) (hc : l.IsChain (linked g)) : l.length ≤ g.card+1 := by
  induction l generalizing g with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      obtain ⟨e,c⟩ := List.isChain_cons_cons.mp hc
      have hx := (List.nodup_cons.mp nd).1
      obtain ⟨b,hb,hxb⟩ : ∃ b ∈ g, b.1 = x ∨ b.2 = x := by
        exact e.elim (fun h => ⟨(x,y),h,Or.inl rfl⟩) fun h => ⟨(y,x),h,Or.inr rfl⟩
      have h' : (y::l).IsChain (linked (g.erase b)) := by
        apply chain_mono c
        intro u v hu hv edge
        have nu : u ≠ x := fun h => hx (h ▸ hu)
        have nv : v ≠ x := fun h => hx (h ▸ hv)
        have e₁ : (u,v) ≠ b := by rintro rfl; exact hxb.elim nu nv
        have e₂ : (v,u) ≠ b := by rintro rfl; exact hxb.elim nv nu
        exact edge.imp (fun t => mem_erase.mpr ⟨e₁,t⟩) (fun t => mem_erase.mpr ⟨e₂,t⟩)
      have h := ih nd.of_cons h'
      have := card_erase_add_one hb
      simp only [List.length_cons] at *
      omega

noncomputable def near (g : Finset (V × V)) (S : Finset V) : ℕ → Finset V
  | 0 => S
  | i+1 => univ.filter fun v => v ∈ near g S i ∨ ∃ w ∈ near g S i, linked g v w

theorem near_step {g : Finset (V × V)} {S : Finset V} {v : V} {i : ℕ} :
    v ∈ near g S (i+1) ↔ v ∈ near g S i ∨ ∃ w ∈ near g S i, linked g v w := by
  simp [near]

theorem near_mono (g : Finset (V × V)) (S : Finset V) : Monotone (near g S) := by
  apply monotone_nat_of_le_succ
  exact fun _ _ h => near_step.mpr (Or.inl h)

theorem near_self {g : Finset (V × V)} {S : Finset V} {i : ℕ} : S ⊆ near g S i := by
  simpa only [near] using (near_mono g S (Nat.zero_le i))

theorem near_extend {g : Finset (V × V)} {S : Finset V} {i j : ℕ} {v w : V}
    (h : w ∈ near g {v} i) (hs : w ∈ near g S j) : v ∈ near g S (j+i) := by
  induction i generalizing w j with
  | zero =>
    simp only [near, mem_singleton] at h
    simpa [h] using hs
  | succ i ih =>
    rcases near_step.mp h with h | ⟨z,hz,e⟩
    · exact near_step.mpr (Or.inl (ih h hs))
    · rw [show j+(i+1) = j+1+i by omega]
      exact ih hz (near_step.mpr (Or.inr ⟨w,hs,linked_swap e⟩))

theorem near_lift {g : Finset (V × V)} {S : Finset V} {i : ℕ} {v : V}
    (h : v ∈ S) : near g {v} i ⊆ near g S i := by
  induction i with
  | zero => simpa [near] using h
  | succ i ih =>
    intro w hw
    rw [near_step] at hw ⊢
    exact hw.imp (fun e => ih e) (fun ⟨x,hx,e⟩ => ⟨x,ih hx,e⟩)

theorem near_card {g : Finset (V × V)} {l : List V} (nd : l.Nodup)
    (hc : l.IsChain (linked g)) {x : V} (hx : x ∈ l) (i : ℕ) :
    min (i+1) l.length ≤ (near g {x} i).card := by
  induction i with
  | zero => simp [near]
  | succ i ih =>
    have sub := (near_mono g {x}) (Nat.le_succ i)
    by_cases he : near g {x} i = near g {x} (i+1)
    · have closed (u v : V) (hu : u ∈ near g {x} i) (e : linked g u v) :
          v ∈ near g {x} i := by
        rw [he]
        exact near_step.mpr (Or.inr ⟨u, hu, linked_swap e⟩)
      have all := all_in_chain (S := near g {x} i)
        (fun u v e => ⟨fun h => closed u v h e, fun h => closed v u h (linked_swap e)⟩) hc
      rw [← he]
      exact (min_le_right _ _).trans (length_in nd
        (fun v hv => (all x hx v hv).mp (near_self (mem_singleton_self x))))
    · have c := card_lt_card (show near g {x} i ⊂ near g {x} (i+1) from
        ⟨sub, fun z => he (Subset.antisymm sub z)⟩)
      omega

def eligible (g : Finset (V × V)) (r : ℕ) (C : Finset V) : Prop :=
  (∀ x ∈ C, r+1 ≤ (near g {x} r).card) ∧
    (C : Set V).PairwiseDisjoint (fun x => near g {x} r)

theorem pack (g : Finset (V × V)) (r : ℕ) :
    ∃ C : Finset V, let D := near g C (r+r)
                   (r+1)*C.card ≤ D.card ∧
                   ∀ v, r+1 ≤ (near g {v} r).card → v ∈ D := by
  let pool := (univ : Finset V).powerset.filter (eligible g r)
  have hin : ∀ S, S ∈ pool ↔ eligible g r S := by simp [pool]
  obtain ⟨C, hC, maxC⟩ := exists_max_image pool Finset.card
    (show pool.Nonempty from ⟨∅, (hin _).mpr (by simp [eligible])⟩)
  obtain ⟨hs,hd⟩ := (hin C).mp hC
  refine ⟨C,?_,?_⟩
  · have sub : C.biUnion (fun x => near g {x} r) ⊆ near g C (r+r) := by
      intro x hx
      obtain ⟨v,hv,h⟩ := mem_biUnion.mp hx
      exact (near_mono g C (by omega : r ≤ r+r)) (near_lift hv h)
    apply le_trans _ (card_le_card sub)
    rw [card_biUnion hd, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hs
  · intro v hv
    by_contra h
    have out : v ∉ C := fun x => h (near_self x)
    have dis (x) (hx : x ∈ C) : Disjoint (near g {v} r) (near g {x} r) := by
      apply disjoint_left.mpr
      exact fun w hw hw' => h (near_extend hw (near_lift hx hw'))
    have new : eligible g r (insert v C) := by
      constructor
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hv
        · exact hs x hx
      · intro x hx y hy hne
        rcases mem_insert.mp hx with ex | xC
        · subst x
          exact dis y ((mem_insert.mp hy).resolve_left (Ne.symm hne))
        · rcases mem_insert.mp hy with ey | yC
          · subst y
            exact (dis x xC).symm
          · exact hd xC yC hne
    have hle := maxC _ ((hin _).mpr new)
    rw [card_insert_of_notMem out] at hle
    omega

omit [Fintype V] in
theorem core_size {g : Finset (V × V)} {n : ℕ} (ha : arrows g n) (D : Finset V)
    (H : ∀ l : List V, l.Nodup → l.IsChain (linked g) → l.length = n → ∀ v ∈ l, v ∈ D) :
    3*(n-1) ≤ 2*D.card := by
  have le : D.card/3 ≤ D.card := by omega
  obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr le
  obtain ⟨hs,size⟩ := mem_powersetCard.mp hS
  let blue := g.filter fun e => (e.1 ∈ S ↔ e.2 ∈ S)
  have hb : ∀ u v, linked blue u v → (u ∈ S ↔ v ∈ S) := by
    rintro u v (h|h)
    · exact (mem_filter.mp h).2
    · exact (mem_filter.mp h).2.symm
  have hr : ∀ u v, linked (g \ blue) u v → u ∈ S ∨ v ∈ S := by
    intro u v h
    by_contra! bad
    rcases h with h | h
    · obtain ⟨hg,nb⟩ := mem_sdiff.mp h
      exact nb (mem_filter.mpr ⟨hg,by simp [bad.1,bad.2]⟩)
    · obtain ⟨hg,nb⟩ := mem_sdiff.mp h
      exact nb (mem_filter.mpr ⟨hg,by simp [bad.1,bad.2]⟩)
  rcases ha blue (filter_subset _ _) with ⟨l,nd,c,hn⟩ | ⟨l,nd,c,hn⟩
  · have all := all_in_chain hb c
    have hd := H l nd (c.imp (fun _ _ e =>
      e.imp (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1))) hn
    by_cases h : ∃ x ∈ l, x ∈ S
    · obtain ⟨x,hx,hxs⟩ := h
      have := length_in nd (fun v hv => (all x hx v hv).mp hxs)
      omega
    · push Not at h
      have := length_in nd (S := D \ S) (fun v hv => mem_sdiff.mpr ⟨hd v hv,h v hv⟩)
      have := card_sdiff_add_card_eq_card hs
      omega
  · have := alternating_limit S l nd c (fun x y _ _ => hr x y)
    omega

noncomputable def level (g : Finset (V × V)) (C : Finset V) (L : ℕ) (x : V) : ℕ :=
  if h : ∃ i, i ≤ L ∧ x ∈ near g C i then Nat.find h else 0

theorem level_le (g : Finset (V × V)) (C : Finset V) (L : ℕ) (x : V) :
    level g C L x ≤ L := by
  unfold level
  split
  · rename_i h
    exact (Nat.find_spec h).1
  · omega

theorem level_min {g : Finset (V × V)} {C : Finset V} {L i : ℕ} {x : V}
    (hi : i ≤ L) (hx : x ∈ near g C i) : level g C L x ≤ i := by
  unfold level
  split
  · exact Nat.find_min' _ ⟨hi,hx⟩
  · omega

theorem has_parent {g : Finset (V × V)} {C : Finset V} {L : ℕ} {x : V}
    (hx : x ∈ near g C L \ C) : ∃ y, linked g x y ∧ level g C L y < level g C L x := by
  obtain ⟨hx,hc⟩ := mem_sdiff.mp hx
  have h : ∃ i, i ≤ L ∧ x ∈ near g C i := ⟨L,le_rfl,hx⟩
  have he : x ∈ near g C (level g C L x) := by
    rw [level,dite_eq_left h]
    exact (Nat.find_spec h).2
  have hb := level_le g C L x
  cases e : level g C L x with
  | zero => rw [e,near] at he; contradiction
  | succ m =>
    rw [e] at he hb
    rcases near_step.mp he with h' | ⟨y,hy,edge⟩
    · have hh := level_min (Nat.le_of_succ_le hb) h'
      omega
    · exact ⟨y,edge,Nat.lt_succ_of_le (level_min (Nat.le_of_succ_le hb) hy)⟩

omit [Fintype V] in
theorem parent_length {R : V → V → Prop} (d : V → ℕ) (L : ℕ)
    (hb : ∀ x, d x ≤ L) (hne : ∀ x y, R x y → d x ≠ d y)
    (unique : ∀ y x z, R x y → R y z → d x < d y → d z < d y → x = z)
    (x : V) (l : List V) (h : (x::l).Nodup) (c : (x::l).IsChain R) :
    l.length ≤ d x + L ∧
    (∀ y t, l = y::t → d x < d y → l.length + d x ≤ L) := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih =>
    obtain ⟨e,hc⟩ := List.isChain_cons_cons.mp c
    obtain ⟨hl,hu⟩ := ih y h.of_cons hc
    have inc (xy : d x < d y) : (y::l).length + d x ≤ L := by
      cases l with
      | nil =>
        have := hb y
        simp only [List.length_cons,List.length_nil]
        omega
      | cons z t =>
        have ey := (List.isChain_cons_cons.mp hc).1
        have xz : x ≠ z := fun p => (List.nodup_cons.mp h).1 (by simp [p])
        have yz : d y < d z := lt_of_le_of_ne
          (le_of_not_gt (fun h => xz (unique _ _ _ e ey xy h))) (hne _ _ ey)
        have := hu z t rfl yz
        simp only [List.length_cons] at *
        omega
    constructor
    · rcases lt_or_gt_of_ne (hne x y e) with xy | xy
      · have := inc xy
        omega
      · simp only [List.length_cons]
        omega
    · rintro z t eq
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact inc

theorem short_forest (g : Finset (V × V)) (C : Finset V) (L : ℕ) :
    ∃ f ⊆ g, f.card + C.card = (near g C L).card ∧
      ∀ n, pathOn (linked f) n → n ≤ 2*L+1 := by
  let D := near g C L \ C
  let d := level g C L
  have next : ∀ x, ∃ y, x ∈ D → linked g x y ∧ d y < d x := by
    intro x
    by_cases hx : x ∈ D
    · exact (has_parent hx).imp fun y h _ => h
    · exact ⟨x,fun h => (hx h).elim⟩
  choose parent hp using next
  let tag := fun x => if (x, parent x) ∈ g then (x, parent x) else (parent x, x)
  let f := D.image tag
  have sub : f ⊆ g := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    unfold tag
    split
    · assumption
    · exact (hp x hx).1.resolve_left (by assumption)
  have inj : Set.InjOn tag (D : Set V) := by
    intro x hx y hy eq
    have dx := (hp x hx).2
    have dy := (hp y hy).2
    simp only [tag] at eq
    split at eq <;> split at eq
    · exact (Prod.mk.inj eq).1
    · obtain ⟨ex,ey⟩ := Prod.mk.inj eq
      rw [ey, ex] at dx
      omega
    · obtain ⟨ex,ey⟩ := Prod.mk.inj eq
      rw [ex, ey] at dx
      omega
    · exact (Prod.mk.inj eq).2
  have either (x y : V) (he : linked f x y) :
      (parent x = y ∧ d y < d x) ∨ (parent y = x ∧ d x < d y) := by
    have a (u v : V) (h : (u,v) ∈ f) :
        (parent u = v ∧ d v < d u) ∨ (parent v = u ∧ d u < d v) := by
      obtain ⟨z,hz,eq⟩ := mem_image.mp h
      unfold tag at eq
      split at eq
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact Or.inl ⟨rfl,(hp z hz).2⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact Or.inr ⟨rfl,(hp z hz).2⟩
    exact he.elim (a x y) (fun h => (a y x h).symm)
  refine ⟨f,sub,?_,?_⟩
  · unfold f D
    rw [card_image_iff.mpr inj, card_sdiff_add_card_eq_card near_self]
  · rintro n ⟨l,hl,hc,rfl⟩
    have ne : ∀ x y, linked f x y → d x ≠ d y := by
      intro x y e
      rcases either x y e with h | h <;> omega
    have unique : ∀ y x z, linked f x y → linked f y z → d x < d y → d z < d y → x = z := by
      intro y x z h₁ h₂ xy zy
      have a := ((either x y h₁).resolve_left (by omega)).1
      have b := ((either y z h₂).resolve_right (by omega)).1
      exact a.symm.trans b
    cases l with
    | nil => simp
    | cons x l =>
      have le : ∀ y, d y ≤ L := level_le g C L
      have h := (parent_length d L le ne unique x l hl hc).1
      have := le x
      simp only [List.length_cons]
      omega

theorem size_lower {n : ℕ} (g : Finset (V × V)) (ha : arrows g n)
    (r : ℕ) (hn : 4*r+2 ≤ n) : (5*r+2)*(n-1) ≤ (2*r+2)*g.card := by
  obtain ⟨C,hs,hc⟩ := pack g r
  have core : 3*(n-1) ≤ 2*(near g C (r+r)).card :=
    core_size ha _ fun l nd h len v hv => hc v (le_trans (le_min le_rfl (by omega))
      (near_card nd h hv r))
  obtain ⟨f,sub,card,short⟩ := short_forest g C (r+r)
  have hr := (ha f sub).resolve_left (fun e => by have := short n e; omega)
  obtain ⟨l,nd,h,len⟩ := hr
  have hle := path_needs_edges nd h
  have hsum := card_sdiff_add_card_eq_card sub
  have h₁ : 3*(n-1) ≤ 2*(f.card+C.card) := by omega
  have h₂ : r*C.card ≤ f.card := by rw [add_mul,one_mul] at hs; omega
  have h₃ : n-1+f.card ≤ g.card := by omega
  nlinarith [Nat.mul_le_mul_left r h₁, Nat.mul_le_mul_left r h₃]

def claim_8 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ m, leastEdges n m →
    (1+Real.sqrt 2)*n-2 ≤ (m:ℝ) ∧ 9/4*(n:ℝ) ≤ (m:ℝ)

theorem prove_claim_8 : claim_8 := by
  filter_upwards [eventually_ge_atTop 78] with n hn
  intro m hm
  obtain ⟨N,g,_,rfl,ha⟩ := hm.1
  have h := size_lower g ha 19 (by omega)
  have hl : 97*n ≤ 40*g.card+97 := by omega
  have h' : 97*(n:ℝ) ≤ 40*g.card+97 := by exact_mod_cast hl
  have hn' : 78 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr : Real.sqrt 2 ≤ 1.415 := by
    rw [Real.sqrt_le_iff]
    norm_num
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (n:ℝ) by positivity)]
  · linarith

omit [Fintype V] in
theorem full_bipartite (R : V → V → Prop) (sym : ∀ u v, R u v → R v u) (n : ℕ)
    (A B : Finset V) (sep : Disjoint A B) (complete : ∀ a ∈ A, ∀ b ∈ B, R a b)
    (sa : n ≤ 2*A.card) (sb : n ≤ 2*B.card + 1) :
    ∃ l : List V, l.Nodup ∧ l.IsChain R ∧ l.length = n ∧ (∀ v ∈ l, v ∈ A ∨ v ∈ B) ∧
      (∀ x t, l = x::t → x ∈ A) := by
  induction n generalizing A B with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    have hs := card_erase_add_one ha
    obtain ⟨l,hl,hc,hn,hall,head⟩ := ih B (A.erase a) (sep.symm.mono_right (erase_subset _ _))
      (fun v hv u hu => sym _ _ (complete u (mem_of_mem_erase hu) v hv)) (by omega) (by omega)
    have no : a ∉ l := by
      intro t
      exact (hall _ t).elim (disjoint_left.mp sep ha) (notMem_erase _ _)
    refine ⟨a::l,List.nodup_cons.mpr ⟨no,hl⟩,?_,by simp [hn],?_,?_⟩
    · cases l with
      | nil => simp
      | cons x t => exact .cons_cons (complete a ha x (head x t rfl)) hc
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | t
      · exact Or.inl ha
      · exact (hall _ t).elim Or.inr (fun h => Or.inl (mem_of_mem_erase h))
    · intro x t h
      exact (List.cons.inj h).1 ▸ ha

def claim_9 : Prop := ∀ n : ℕ, arrows (pairs (Fin (2*n))) n

theorem prove_claim_9 : claim_9 := by
  intro n blue _
  by_cases h : pathOn (linked blue) n
  · exact Or.inl h
  right
  obtain ⟨A,B,eq,sz,sep⟩ := balanced h
  rw [Fintype.card_fin] at sz
  let red := pairs (Fin (2*n)) \ blue
  have hred : ∀ a ∈ A, ∀ b ∈ B, linked red a b := by
    intro a ha b hb
    have ne := disjoint_iff_ne.mp sep.1 a ha b hb
    have missing := sep.2 a ha b hb
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact Or.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt⟩,fun e => missing (Or.inl e)⟩)
    · exact Or.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,gt⟩,fun e => missing (Or.inr e)⟩)
  obtain ⟨l,hl,c,len,_⟩ := full_bipartite (linked red) (fun _ _ e => linked_swap e)
    n A B sep.1 hred (by omega) (by omega)
  refine ⟨l,hl,?_,len⟩
  convert c using 1
  congr 1
  unfold red
  congr!

theorem minimum_exists (n : ℕ) : ∃ m, leastEdges n m := by
  obtain ⟨m,hm,_⟩ := minimum_bound (Subset.refl _) (prove_claim_9 n)
  exact ⟨m,hm⟩

noncomputable def sizeRamsey (n : ℕ) := (minimum_exists n).choose

theorem sizeRamsey_spec (n : ℕ) : leastEdges n (sizeRamsey n) := (minimum_exists n).choose_spec

theorem sizeRamsey_unique {n m : ℕ} (h : leastEdges n m) : sizeRamsey n = m :=
  IsLeast.unique (sizeRamsey_spec n) h

def claim_10 : Prop :=
  (∀ n : ℕ, n ≤ sizeRamsey n + 1 ∧ sizeRamsey n ≤ 2*n^2) ∧
    (∀ᶠ n : ℕ in atTop, 2*n ≤ sizeRamsey n ∧ sizeRamsey n < 137*n) ∧
    (∀ᶠ n : ℕ in atTop, sizeRamsey n < 900*n ∧ sizeRamsey n < 720*n) ∧
    (∀ᶠ n : ℕ in atTop, ∃ (N : ℕ) (g : Finset (Fin N × Fin N)),
      N ≤ 8*n ∧ g ⊆ pairs (Fin N) ∧ g.card < 137*n ∧ arrows g n)

theorem prove_claim_10 : claim_10 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n
    constructor
    · obtain ⟨N,g,_,e,hg⟩ := (sizeRamsey_spec n).1
      rcases hg g (Subset.refl _) with ⟨l,hl,hc,len⟩ | ⟨l,hl,hc,len⟩
      · have := path_needs_edges hl hc
        omega
      · have := path_needs_edges hl hc
        have z : #(g \ g) = 0 := by simp
        have t : l.length ≤ #(g \ g) + 1 := by
          convert this using 1
          congr 2
          congr!
        rw [z] at t
        omega
    · obtain ⟨m,h,he⟩ := minimum_bound (Subset.refl _) (prove_claim_9 n)
      rw [sizeRamsey_unique h]
      have a := twice_pairs (Fin (2*n))
      rw [Fintype.card_fin] at a
      nlinarith
  · filter_upwards [prove_claim_8,prove_claim_1] with n hl hu
    obtain ⟨m,hm,he⟩ := hu
    rw [sizeRamsey_unique hm]
    have := (hl m hm).2
    exact ⟨by exact_mod_cast (show 2*(n:ℝ) ≤ m by linarith [Nat.cast_nonneg (α:=ℝ) n]),he⟩
  · filter_upwards [prove_claim_1] with n hu
    obtain ⟨m,hm,he⟩ := hu
    rw [sizeRamsey_unique hm]
    constructor <;> omega
  · let N : ℕ → ℕ := fun n => ⌊(7.29:ℝ)*n⌋₊
    have hN : ∀ n, |(N n:ℝ)-7.29*n| ≤ 1 := by
      intro n
      dsimp [N]
      have h₁ := Nat.lt_floor_add_one ((7.29:ℝ)*n)
      have h₂ := Nat.floor_le (show (0:ℝ) ≤ 7.29*n by positivity)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    filter_upwards [(high_probability hN).eventually (lt_mem_nhds zero_lt_one)] with n hn
    obtain ⟨g,hg,ha,he⟩ := witness_positive hn
    refine ⟨N n,g,?_,hg,he,ha⟩
    have h : (N n:ℝ) ≤ 8*n := (Nat.floor_le (by positivity)).trans (by
      linarith [Nat.cast_nonneg (α := ℝ) n])
    exact_mod_cast h


def claim_11 : Prop :=
  (¬ Tendsto (fun n : ℕ => (sizeRamsey n : ℝ)/n) atTop atTop) ∧
    Tendsto (fun n : ℕ => (sizeRamsey n : ℝ)/n^2) atTop (𝓝 0)

theorem prove_claim_11 : claim_11 := by
  have up : ∀ᶠ n : ℕ in atTop, (sizeRamsey n : ℝ)/n ≤ 137 := by
    filter_upwards [prove_claim_10.2.1,eventually_gt_atTop 0] with n h hn
    rw [div_le_iff₀ (by positivity : (0:ℝ)<n)]
    exact_mod_cast h.2.le
  constructor
  · intro h
    obtain ⟨n,h₁,h₂⟩ := (up.and (tendsto_atTop.mp h 138)).exists
    linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (137:ℝ)) ?_ ?_
    · exact Eventually.of_forall fun n => by positivity
    · filter_upwards [up] with n hn
      rw [sq, ← div_div]
      exact div_le_div_of_nonneg_right hn (by positivity)

def bill {α : Type} [DecidableEq α] (U W A B : Finset α) : ℕ :=
  max (min (U ∩ A).card (W ∩ B).card) (min (U ∩ B).card (W ∩ A).card)

def claim_12 : Prop :=
  (∀ (N n : ℕ) (U W A B : Finset (Fin N)), Disjoint U W → Disjoint A B →
    2*U.card+n=N → U.card=W.card → 2*A.card+n=N → A.card=B.card →
    N ≤ 3*n + 4*bill U W A B) ∧
  (∀ n k : ℕ, ∃ U W A B : Finset ℕ, U ∪ W ∪ (A ∪ B) ⊆ range (3*n+4*k) ∧
    Disjoint U W ∧ Disjoint A B ∧ U.card=n+2*k ∧ U.card=W.card ∧
    A.card=n+2*k ∧ A.card=B.card ∧ bill U W A B = k)

theorem prove_claim_12 : claim_12 := by
  constructor
  · intro N n U W A B h₁ h₂ su sw sa sb
    have p := row_sum U A B h₂
    have q := row_sum W A B h₂
    have r := row_sum A U W h₁
    have s := row_sum B U W h₁
    rw [inter_comm A U, inter_comm A W] at r
    rw [inter_comm B U, inter_comm B W] at s
    rw [Fintype.card_fin] at p q r s
    unfold bill
    omega
  · intro n k
    let U := Ico 0 (2*k) ∪ Ico (4*k+n) (4*k+2*n)
    let W := Ico (2*k) (4*k+n)
    let A := Ico 0 k ∪ Ico (2*k) (3*k) ∪ Ico (4*k+2*n) (4*k+3*n)
    let B := Ico k (2*k) ∪ Ico (3*k) (4*k+n)
    have hu : U.card = n+2*k := by
      unfold U
      rw [card_union_of_disjoint (by apply disjoint_left.mpr; simp only [mem_Ico]; omega)]
      simp only [Nat.card_Ico]
      omega
    have hw : W.card = n+2*k := by unfold W; rw [Nat.card_Ico]; omega
    have ha : A.card = n+2*k := by
      unfold A
      rw [card_union_of_disjoint (by apply disjoint_left.mpr; simp only [mem_union,mem_Ico]; omega),
        card_union_of_disjoint (by apply disjoint_left.mpr; simp only [mem_Ico]; omega)]
      simp only [Nat.card_Ico]
      omega
    have hb : B.card = n+2*k := by
      unfold B
      rw [card_union_of_disjoint (by apply disjoint_left.mpr; simp only [mem_Ico]; omega)]
      simp only [Nat.card_Ico]
      omega
    refine ⟨U,W,A,B,?_,?_,?_,hu,hu.trans hw.symm,ha,ha.trans hb.symm,?_⟩
    · intro i
      simp only [U,W,A,B,mem_union,mem_Ico,mem_range]
      omega
    · apply disjoint_left.mpr
      simp only [U,W,mem_union,mem_Ico]
      omega
    · apply disjoint_left.mpr
      simp only [A,B,mem_union,mem_Ico]
      omega
    · have i : U ∩ A = Ico 0 k := by ext; simp only [U,A,mem_union,mem_inter,mem_Ico]; omega
      have j : U ∩ B = Ico k (2*k) := by ext; simp only [U,B,mem_union,mem_inter,mem_Ico]; omega
      have l : W ∩ A = Ico (2*k) (3*k) := by ext; simp only [W,A,mem_union,mem_inter,mem_Ico]; omega
      rw [bill,i,j,l,Nat.card_Ico,Nat.card_Ico,Nat.card_Ico]
      omega

variable {α : Type} [DecidableEq α]

structure TraceP (R : α → α → Prop) (l : List α) : Prop where
  simple : l.Nodup
  chain : l.IsChain R

def traceIn (R : α → α → Prop) (T : Finset α) (m : ℕ) : Prop :=
  ∃ l : List α, TraceP R l ∧ l.toFinset ⊆ T ∧ l.length = m

omit [DecidableEq α] in
theorem TraceP.mono {R R' : α → α → Prop} {l : List α}
    (h : TraceP R l) (le : ∀ a b, R a b → R' a b) : TraceP R' l :=
  ⟨h.simple,chain_mono h.chain fun a b _ _ => le a b⟩

omit [DecidableEq α] in
theorem TraceP.take {R : α → α → Prop} {l : List α} (h : TraceP R l) (n : ℕ) :
    TraceP R (l.take n) :=
  ⟨h.simple.sublist (List.take_sublist _ _),h.chain.take n⟩

omit [DecidableEq α] in
theorem TraceP.drop {R : α → α → Prop} {l : List α} (h : TraceP R l) (n : ℕ) :
    TraceP R (l.drop n) :=
  ⟨h.simple.sublist (List.drop_sublist _ _),h.chain.drop n⟩

theorem take_part {l : List α} (n : ℕ) : (l.take n).toFinset ⊆ l.toFinset :=
  fun _ h => List.mem_toFinset.mpr (List.take_subset _ _ (List.mem_toFinset.mp h))

theorem drop_part {l : List α} (n : ℕ) : (l.drop n).toFinset ⊆ l.toFinset :=
  fun _ h => List.mem_toFinset.mpr (List.drop_subset _ _ (List.mem_toFinset.mp h))

theorem trace_down {R : α → α → Prop} {T : Finset α} {m n : ℕ}
    (h : traceIn R T m) (le : n ≤ m) : traceIn R T n := by
  obtain ⟨l,t,s,rfl⟩ := h
  exact ⟨l.take n,t.take n,(take_part n).trans s,by simp [le]⟩

def flips (W : Finset α) (R : α → α → Prop) (x y : α) : Prop :=
  R x y ∧ (x ∈ W ↔ y ∉ W)

theorem alt_count {R : α → α → Prop} (W : Finset α) (l : List α)
    (t : TraceP (flips W R) l) :
    l.length ≤ 2 * (l.toFinset ∩ W).card + 1 ∧
    2 * (l.toFinset ∩ W).card ≤ l.length + 1 := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton x => by_cases h : x ∈ W <;> simp [h]
  | cons_cons x y l ih =>
    have hx := (List.nodup_cons.mp t.simple).1
    have hy := (List.nodup_cons.mp t.simple.of_cons).1
    have xy := (List.isChain_cons_cons.mp t.chain).1.2
    have il := ih ⟨t.simple.of_cons.of_cons,t.chain.tail.tail⟩
    have e : ((x::y::l).toFinset ∩ W).card = (l.toFinset ∩ W).card + 1 := by
      by_cases h : x ∈ W
      · have eq : (x::y::l).toFinset ∩ W = insert x (l.toFinset ∩ W) := by
          ext z
          simp only [List.mem_toFinset,mem_inter,List.mem_cons,mem_insert]
          grind
        rw [eq,card_insert_of_notMem]
        simp only [mem_inter,List.mem_toFinset]
        grind
      · have eq : (x::y::l).toFinset ∩ W = insert y (l.toFinset ∩ W) := by
          ext z
          simp only [List.mem_toFinset,mem_inter,List.mem_cons,mem_insert]
          grind
        rw [eq,card_insert_of_notMem]
        simp [hy]
    rw [e,List.length_cons,List.length_cons]
    omega

theorem trace_inter {D W : Finset α} (sep : Disjoint D W)
    {l : List α} (hl : l.Nodup) (s : l.toFinset ⊆ D ∪ W) :
    (l.toFinset ∩ D).card + (l.toFinset ∩ W).card = l.length := by
  have d := sep.mono (show l.toFinset ∩ D ⊆ D from inter_subset_right)
    (show l.toFinset ∩ W ⊆ W from inter_subset_right)
  rw [← card_union_of_disjoint d,← inter_union_distrib_left,inter_eq_left.mpr s,
    List.toFinset_card_of_nodup hl]

def tally (T A B : Finset α) (l : List α) : Prop :=
  (A ∩ T).card + (B ∩ T).card + (l.toFinset ∩ T).card = T.card

theorem mark_insert (T S : Finset α) {x : α} (h : x ∉ S) :
    (insert x S ∩ T).card = (S ∩ T).card + if x ∈ T then 1 else 0 := by
  split
  next hx =>
    rw [show insert x S ∩ T = insert x (S ∩ T) by ext; simp; grind,card_insert_of_notMem]
    simp [h]
  next hx =>
    rw [show insert x S ∩ T = S ∩ T by ext; simp; grind,add_zero]

theorem tally_extend {A B T : Finset α} {l : List α} {x : α}
    (h : tally T A B l) (hx : x ∈ A) (hl : x ∉ l) :
    tally T (A.erase x) B (x::l) := by
  have e := mark_insert T (A.erase x) (notMem_erase _ _)
  rw [insert_erase hx] at e
  unfold tally at *
  rw [List.toFinset_cons,mark_insert _ _ (by simpa using hl)]
  omega

theorem tally_pop {A B T : Finset α} {l : List α} {x : α}
    (h : tally T A B (x::l)) (hx : x ∉ B) (hl : x ∉ l) :
    tally T A (insert x B) l := by
  unfold tally at *
  rw [List.toFinset_cons,mark_insert _ _ (by simpa using hl)] at h
  rw [mark_insert _ _ hx]
  omega

def symRel (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x

def avoids (R : α → α → Prop) (A B : Finset α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬R a b

def sliced (R : α → α → Prop) (D W : Finset α) (b m : ℕ) : Prop :=
  ∃ I J Y Z : Finset α, I ⊆ D ∧ J ⊆ D ∧ Y ⊆ W ∧ Z ⊆ W ∧ Disjoint I J ∧
    Disjoint Y Z ∧ D.card ≤ I.card+J.card+b ∧ m ≤ Y.card ∧
    W.card ≤ Z.card + m + b ∧ avoids R I Y ∧ avoids R J Z

theorem bDFS {D W : Finset α} (dw : Disjoint D W)
    {R : α → α → Prop} (sym : symRel R) {b m : ℕ}
    (hm : m+b ≤ W.card) (no : ¬ traceIn (flips W R) (D ∪ W) (2*b)) (d : ℕ) :
    ∀ (A B : Finset α) (l : List α), 2*A.card + l.length ≤ d →
    A ⊆ D ∪ W → (B ∩ W).card ≤ m → tally D A B l → tally W A B l →
    TraceP (flips W R) l → l.toFinset ⊆ D ∪ W → l.length ≤ 2*b →
    (∀ x ∈ l, x ∉ A ∧ x ∉ B) → apart (flips W R) A B → sliced R D W b m := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro A B l fuel ha hb td tw t hin len free sep
    have lt := lt_of_le_of_ne len (fun e => no ⟨l,t,hin,e⟩)
    by_cases stop : (B ∩ W).card = m
    · have lc := alt_count W l t
      have cc := trace_inter dw t.simple hin
      unfold tally at td tw
      refine ⟨A ∩ D,B ∩ D,B ∩ W,A ∩ W,inter_subset_right,inter_subset_right,
        inter_subset_right,inter_subset_right,sep.1.mono inter_subset_left inter_subset_left,
        sep.1.symm.mono inter_subset_left inter_subset_left,by omega,stop.ge,by omega,?_,?_⟩
      · intro x hx y hy r
        obtain ⟨xa,xd⟩ := mem_inter.mp hx
        obtain ⟨yb,yw⟩ := mem_inter.mp hy
        exact sep.2 x xa y yb ⟨r,iff_of_false (disjoint_left.mp dw xd) (not_not.mpr yw)⟩
      · intro x hx y hy r
        obtain ⟨xb,xd⟩ := mem_inter.mp hx
        obtain ⟨ya,yw⟩ := mem_inter.mp hy
        exact sep.2 y ya x xb ⟨sym _ _ r,iff_of_true yw (disjoint_left.mp dw xd)⟩
    by_cases grow : ∃ x ∈ A, (x::l).IsChain (flips W R)
    · obtain ⟨x,hx,c⟩ := grow
      have out : x ∉ l := fun h => (free x h).1 hx
      have he := card_erase_add_one hx
      refine ih (2*(A.erase x).card + (x::l).length) (by simp; omega)
        (A.erase x) B (x::l) le_rfl ((erase_subset _ _).trans ha) hb
        (tally_extend td hx out) (tally_extend tw hx out)
        ⟨List.nodup_cons.mpr ⟨out,t.simple⟩,c⟩ ?_ (by simp; omega) ?_ ?_
      · rw [List.toFinset_cons]
        exact insert_subset (ha hx) hin
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact ⟨notMem_erase _ _,disjoint_left.mp sep.1 hx⟩
        exact ⟨fun h => (free y hy).1 (mem_of_mem_erase h),(free y hy).2⟩
      · exact ⟨sep.1.mono_left (erase_subset _ _),
          fun a ma z mz => sep.2 a (mem_of_mem_erase ma) z mz⟩
    cases l with
    | nil =>
      unfold tally at tw
      simp at tw
      have p : 0 < (A ∩ W).card := by omega
      obtain ⟨x,hx⟩ := card_pos.mp p
      exact (grow ⟨x,(mem_inter.mp hx).1,by simp⟩).elim
    | cons x l =>
      obtain ⟨oa,ob⟩ := free x (by simp)
      obtain ⟨ol,tl⟩ := List.nodup_cons.mp t.simple
      simp only [List.length_cons] at fuel lt
      refine ih (2*A.card+l.length) (by omega) A (insert x B) l le_rfl ha
        (by rw [mark_insert _ _ ob]; split <;> omega)
        (tally_pop td ob ol) (tally_pop tw ob ol) ⟨tl,t.chain.tail⟩ ?_ (by omega) ?_ ?_
      · rw [List.toFinset_cons] at hin
        exact (subset_insert _ _).trans hin
      · intro y hy
        have f := free y (by simp [hy])
        exact ⟨f.1,fun h => (mem_insert.mp h).elim (fun e => ol (e ▸ hy)) f.2⟩
      · refine ⟨disjoint_insert_right.mpr ⟨oa,sep.1⟩,?_⟩
        intro y hy z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact fun e => grow ⟨y,hy,.cons_cons e t.chain⟩
        exact sep.2 y hy z hz

theorem slice_cut {D W : Finset α} (dw : Disjoint D W)
    {R : α → α → Prop} (sym : symRel R) {b m : ℕ}
    (hm : m+b ≤ W.card) (no : ¬ traceIn (flips W R) (D ∪ W) (2*b)) :
    sliced R D W b m :=
  bDFS dw sym hm no _ (D ∪ W) ∅ [] le_rfl (Subset.refl _) (by simp)
    (by simp [tally]) (by simp [tally]) ⟨by simp,by simp⟩
    (by simp) (by simp) (by simp) (by simp [apart])

def joined (R : α → α → Prop) (A B : Finset α) (h : ℕ) : Prop :=
  ∀ X ⊆ A, ∀ Y ⊆ B, h ≤ X.card → h ≤ Y.card → ∃ x ∈ X, ∃ y ∈ Y, R x y

def spread (R : α → α → Prop) (U : Finset α) (h : ℕ) : Prop :=
  ∀ X ⊆ U, ∀ Y ⊆ U, Disjoint X Y → h ≤ X.card → h ≤ Y.card →
    ∃ x ∈ X, ∃ y ∈ Y, R x y

omit [DecidableEq α] in
theorem joined.mono {R : α → α → Prop} {A B X Y : Finset α} {h : ℕ}
    (j : joined R A B h) (xa : X ⊆ A) (yb : Y ⊆ B) : joined R X Y h :=
  fun _ u _ v => j _ (u.trans xa) _ (v.trans yb)

omit [DecidableEq α] in
theorem joined.revertSides {R : α → α → Prop} {A B : Finset α} {h : ℕ}
    (j : joined R A B h) (s : symRel R) : joined R B A h := by
  intro X x Y y a b
  obtain ⟨v,hv,u,hu,r⟩ := j _ y _ x b a
  exact ⟨u,hu,v,hv,s _ _ r⟩

omit [DecidableEq α] in
theorem joined.small {R : α → α → Prop} {A B X Y : Finset α} {h : ℕ}
    (j : joined R A B h) (x : X ⊆ A) (y : Y ⊆ B) (hy : h ≤ Y.card)
    (no : avoids R X Y) : X.card < h := by
  by_contra! hx
  obtain ⟨a,ha,b,hb,r⟩ := j _ x _ y hx hy
  exact no a ha b hb r

def coverPair (R S : α → α → Prop) (V' : Finset α) (h : ℕ) :=
  spread (fun x y => R x y ∨ S x y) V' h

omit [DecidableEq α] in
theorem coverPair.swap {R S : α → α → Prop} {V' : Finset α} {h : ℕ}
    (cov : coverPair R S V' h) : coverPair S R V' h := by
  intro X x Y y xy a b
  obtain ⟨v,hv,u,hu,r⟩ := cov _ x _ y xy a b
  exact ⟨v,hv,u,hu,r.symm⟩

omit [DecidableEq α] in
theorem coverPair.pure {R S : α → α → Prop} {V' A B : Finset α} {h : ℕ}
    (cov : coverPair R S V' h) (a : A ⊆ V') (b : B ⊆ V')
    (ab : Disjoint A B) (no : avoids S A B) : joined R A B h := by
  intro X x Y y i k
  obtain ⟨v,hv,u,hu,r⟩ := cov _ (x.trans a) _ (y.trans b) (ab.mono x y) i k
  exact ⟨v,hv,u,hu,r.resolve_right (no v (x hv) u (y hu))⟩

omit [DecidableEq α] in
theorem spread.across {R : α → α → Prop} {U A B : Finset α} {h : ℕ}
    (sp : spread R U h) (a : A ⊆ U) (b : B ⊆ U)
    (ab : Disjoint A B) : joined R A B h :=
  fun _ x _ y => sp _ (x.trans a) _ (y.trans b) (ab.mono x y)

theorem joined.long {D W : Finset α} {R : α → α → Prop}
    {h b : ℕ} (j : joined R D W h) (s : symRel R) (dw : Disjoint D W)
    (hd : b+2*h ≤ D.card) (hw : b+2*h ≤ W.card) :
    traceIn R (D ∪ W) (2*b) := by
  suffices traceIn (flips W R) (D ∪ W) (2*b) by
    obtain ⟨l,t,sub,e⟩ := this
    exact ⟨l,t.mono (fun _ _ r => r.1),sub,e⟩
  by_contra no
  obtain ⟨I,J,Y,Z,i,j',y,z,_,_,a,hy,w,f,g⟩ :=
    slice_cut dw s (m:=h) (by omega) no
  have hi := j.small i y hy f
  have hj := j.small j' z (by omega) g
  omega

theorem joined.almost {D W : Finset α} {R : α → α → Prop}
    {h : ℕ} (j : joined R D W h) (s : symRel R) (dw : Disjoint D W)
    (hw : D.card ≤ W.card) :
    ∃ l : List α, TraceP R l ∧ l.toFinset ⊆ D ∪ W ∧ 2*D.card ≤ l.length + 4*h := by
  by_cases hc : 2*h ≤ D.card
  · obtain ⟨l,t,p,e⟩ := j.long (b:=D.card-2*h) s dw (by omega) (by omega)
    exact ⟨l,t,p,by omega⟩
  exact ⟨[],⟨by simp,by simp⟩,by simp,by simp; omega⟩

theorem spread.almost {W U : Finset α} {R : α → α → Prop}
    {h : ℕ} (j : spread R U h) (s : symRel R) (u : W ⊆ U) :
    ∃ l : List α, TraceP R l ∧ l.toFinset ⊆ W ∧ W.card ≤ l.length + 4*h+1 := by
  obtain ⟨A,a,ha⟩ := exists_subset_card_eq (show W.card/2 ≤ W.card by omega)
  have d : Disjoint A (W \ A) := disjoint_left.mpr fun _ ha h => (mem_sdiff.mp h).2 ha
  have b : W \ A ⊆ W := sdiff_subset
  have hb := card_sdiff_of_subset a
  obtain ⟨l,t,p,e⟩ := (j.across (a.trans u) (b.trans u) d).almost s d (by omega)
  exact ⟨l,t,p.trans (union_subset a b),by omega⟩

inductive Train (R : α → α → Prop) (L : ℕ) : ℕ → Finset α → Prop where
  | nil : Train R L 0 ∅
  | push {m S} (l : List α) (tr : TraceP R l) (len : l.length = L)
      (p : Train R L m S) (d : Disjoint l.toFinset S) :
      Train R L (m+1) (l.toFinset ∪ S)

variable {R S : α → α → Prop} {L m i j : ℕ} {A B O T : Finset α}

theorem Train.size (p : Train R L m A) : A.card = m*L := by
  induction p with
  | nil => simp
  | push l t e p d ih =>
    rw [card_union_of_disjoint d,List.toFinset_card_of_nodup t.simple,ih,e,add_mul,one_mul,add_comm]

theorem Train.add (p : Train R L i A) (q : Train R L j B) (d : Disjoint A B) :
    Train R L (i+j) (A ∪ B) := by
  induction p with
  | nil => simpa
  | @push m D l t e p d' ih =>
    obtain ⟨a,b⟩ := disjoint_union_left.mp d
    rw [union_assoc, Nat.succ_add]
    exact .push l t e (ih b) (disjoint_union_right.mpr ⟨d',a⟩)

theorem Train.cut (p : Train R L m A) (le : i ≤ m) :
    ∃ B C : Finset α, Train R L i B ∧ Train R L (m-i) C ∧ Disjoint B C ∧ B ∪ C = A := by
  induction p generalizing i with
  | nil =>
    have e : i = 0 := by omega
    subst i
    exact ⟨∅,∅,.nil,.nil,by simp,by simp⟩
  | @push m D l t e p d ih =>
    cases i with
    | zero => exact ⟨∅,_,.nil,.push l t e p d,by simp,by simp⟩
    | succ i =>
      obtain ⟨B,C,b,c,bc,rfl⟩ := ih (i:=i) (by omega)
      obtain ⟨ab,ac⟩ := disjoint_union_right.mp d
      rw [Nat.add_sub_add_right]
      exact ⟨_,_,.push l t e b ab,c,disjoint_union_left.mpr ⟨ac,bc⟩,union_assoc _ _ _⟩

def fullTrain (R : α → α → Prop) (L : ℕ) (O : Finset α) (m : ℕ) (A : Finset α) : Prop :=
  Train R L m A ∧ A ⊆ O ∧ ∀ (i : ℕ) (B : Finset α), Train R L i B → B ⊆ O → i ≤ m

theorem maxTrain (R : α → α → Prop) (L : ℕ) (hl : 0 < L) (O : Finset α) :
    ∃ m A, fullTrain R L O m A := by
  let P := fun i => ∃ B, Train R L i B ∧ B ⊆ O
  have p : P 0 := ⟨∅,.nil,empty_subset _⟩
  obtain ⟨A,hA,a⟩ := Nat.findGreatest_spec (Nat.zero_le O.card) p
  refine ⟨_,A,hA,a,?_⟩
  intro i B tr sub
  apply Nat.le_findGreatest _ (show P i from ⟨B,tr,sub⟩)
  exact (Nat.le_mul_of_pos_right i hl).trans (tr.size.ge.trans (card_le_card sub))

theorem fullTrain.short (h : fullTrain R L O m A) :
    ¬ traceIn R (O \ A) L := by
  rintro ⟨l,t,s,e⟩
  have d : Disjoint l.toFinset A := sdiff_disjoint.mono_left s
  have u := h.2.2 _ _ (.push l t e h.1 d)
    (union_subset (s.trans sdiff_subset) h.2.1)
  omega

theorem fullTrain.replace (h : fullTrain R L O m A) (le : i ≤ m)
    (a : Train R L (m-i) B) (u : B ⊆ O)
    (b : Train R L j T) (v : T ⊆ O) (d : Disjoint B T) : j ≤ i := by
  have := h.2.2 _ _ (a.add b d) (union_subset u v)
  omega

theorem Train.extract (L : ℕ) (hl : 0 < L) (l : List α) (t : TraceP R l) :
    ∃ m A, Train R L m A ∧ A ⊆ l.toFinset ∧ l.length < m*L+L := by
  induction e0 : l.length using Nat.strong_induction_on generalizing l with
  | ind k ih =>
    by_cases sm : l.length < L
    · exact ⟨0,∅,.nil,empty_subset _,by simp; omega⟩
    obtain ⟨m,A,p,a,e⟩ := ih (l.drop L).length (by simp;omega) _ (t.drop L) rfl
    have d : Disjoint (l.take L).toFinset (l.drop L).toFinset := by
      have u := t.simple
      rw [← List.take_append_drop L l,List.nodup_append] at u
      exact disjoint_iff_ne.mpr fun x hx y hy =>
        u.2.2 x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
    refine ⟨_,_,.push _ (t.take L) (by simp;omega) p (d.mono_right a),
      union_subset (take_part _) (a.trans (drop_part _)),?_⟩
    rw [List.length_drop] at e
    rw [add_mul,one_mul]
    omega

theorem joined.extract {D W : Finset α} {h : ℕ} (p : joined R D W h)
    (s : symRel R) (dw : Disjoint D W) (hw : D.card ≤ W.card) (hl : 0 < L) :
    ∃ m A, Train R L m A ∧ A ⊆ D ∪ W ∧ 2*D.card ≤ m*L + L + 4*h := by
  obtain ⟨l,t,sub,le⟩ := p.almost s dw hw
  obtain ⟨m,A,a,u,e⟩ := Train.extract L hl _ t
  exact ⟨m,A,a,u.trans sub,by omega⟩

theorem complement_spreads {U : Finset α} {q : ℕ} (p : coverPair R S O q)
    (sy : symRel R) (u : U ⊆ O) (hu : ¬ traceIn R U L) (hl : 4*q+2 ≤ L) :
    spread S U L := by
  intro X x Y y d cx cy
  by_contra! f
  have a := p.pure (x.trans u) (y.trans u) d f
  obtain ⟨l,t,sub,e⟩ := a.long (b:=L/2+1) sy d (by omega) (by omega)
  exact hu (trace_down ⟨l,t,sub.trans (union_subset x y),e⟩ (by omega))

theorem switch_alt {D W U : Finset α} (dw : Disjoint D U) (wu : W ⊆ U)
    (h : traceIn (flips W R) (D ∪ W) L) : traceIn (flips U R) (D ∪ W) L := by
  obtain ⟨l,t,s,e⟩ := h
  have inside : ∀ x ∈ l, (x ∈ W ↔ x ∈ U) := by
    intro x hx
    refine ⟨fun m => wu m,fun u => ?_⟩
    exact (mem_union.mp (s (List.mem_toFinset.mpr hx))).resolve_left
      (fun d => disjoint_left.mp dw d u)
  refine ⟨l,⟨t.simple,chain_mono t.chain ?_⟩,s,e⟩
  intro x y hx hy r
  exact ⟨r.1,(inside x hx).symm.trans (r.2.trans (not_congr (inside y hy)))⟩

theorem mixed_balance {U : Finset α} {b : ℕ}
    (p : Train (flips U R) (2*b) m A) : (A ∩ U).card = m*b := by
  induction p with
  | nil => simp
  | push l t e p d ih =>
    have he := alt_count U l t
    rw [union_inter_distrib_right,card_union_of_disjoint
      (d.mono inter_subset_left inter_subset_left),ih,add_mul,one_mul]
    omega

theorem chunk_bound {U W D E : Finset α} {b q r : ℕ}
    (cov : coverPair R S O q) (red : symRel R) (blue : symRel S)
    (u : U ⊆ O) (hl : 0 < L) (hp : fullTrain R L O m A)
    (ua : Disjoint A U) (le : r ≤ m) (e : Train R L (m-r) E)
    (ad : D ⊆ A) (ae : E ⊆ A) (ed : Disjoint E D)
    (w : W ⊆ U) (hw : 2*D.card + b ≤ W.card)
    (no : ¬ traceIn (flips U S) (D ∪ W) (2*b)) :
    2*D.card ≤ r*L + 2*b + 2*L + 8*q := by
  have du := ua.mono_left ad
  have dw := du.mono_right w
  have no' := fun h => no (switch_alt du w h)
  obtain ⟨I,J,Y,Z,i,j,y,z,ij,yz,c,cy,cz,f,g⟩ :=
    slice_cut dw blue (m:=D.card) (by omega) no'
  have d := ad.trans hp.2.1
  have v := w.trans u
  have ic := card_le_card i
  have jc := card_le_card j
  have p := cov.pure (i.trans d) (y.trans v) (dw.mono i y) f
  have p' := cov.pure (j.trans d) (z.trans v) (dw.mono j z) g
  obtain ⟨a,X,px,x,ix⟩ := p.extract red (dw.mono i y) (by omega) hl
  obtain ⟨a',X',px',x',jx'⟩ := p'.extract red (dw.mono j z) (by omega) hl
  have dd : Disjoint X X' := (disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨ij,dw.mono i z⟩,
     disjoint_union_right.mpr ⟨dw.symm.mono y j,yz⟩⟩).mono x x'
  have incl : X ∪ X' ⊆ D ∪ W := union_subset (x.trans (union_subset_union i y))
    (x'.trans (union_subset_union j z))
  have de : Disjoint E (X ∪ X') :=
    (disjoint_union_right.mpr ⟨ed,ua.mono ae w⟩).mono_right incl
  have mx := hp.replace le e (ae.trans hp.2.1) (px.add px' dd)
    (incl.trans (union_subset d v)) de
  have hm := Nat.mul_le_mul_right L mx
  rw [add_mul] at hm
  omega

theorem Train.total {r k z : ℕ} (p : Train R L m A) (cap : m ≤ k*r) (T : Finset α)
    (f : r ≤ m → ∀ X Y, Train R L r X → Train R L (m-r) Y → Disjoint X Y → X ∪ Y = A →
      2*(X \ T).card ≤ X.card + z) :
    2*(A \ T).card ≤ A.card + r*L + k*z := by
  induction k generalizing A m with
  | zero =>
    rw [zero_mul] at cap
    have e := p.size
    rw [Nat.eq_zero_of_le_zero cap,zero_mul] at e
    have h := card_le_card (show A \ T ⊆ A from sdiff_subset)
    omega
  | succ k ih =>
    by_cases sm : m ≤ r
    · have h := card_le_card (show A \ T ⊆ A from sdiff_subset)
      have e := p.size
      have := Nat.mul_le_mul_right L sm
      omega
    obtain ⟨X,Y,x,y,d,rfl⟩ := p.cut (show r ≤ m by omega)
    have h₁ := f (by omega) X Y x y d rfl
    rw [add_mul,one_mul] at cap
    have h₂ := ih y (by omega) (fun le D E u v de e => by
      subst Y
      obtain ⟨xd,xe⟩ := disjoint_union_right.mp d
      have q : Train R L (m-r) (X ∪ E) := by
        have a := x.add v xe
        rw [show r+(m-r-r) = m-r by omega] at a
        exact a
      exact f (by omega) D (X ∪ E) u q (disjoint_union_right.mpr ⟨xd.symm,de⟩) (by ac_rfl))
    rw [card_union_of_disjoint d,union_sdiff_distrib,card_union_of_disjoint
      (d.mono sdiff_subset sdiff_subset),add_mul,one_mul]
    omega

theorem cover_total {b q r k : ℕ} (cov : coverPair R S O q)
    (red : symRel R) (blue : symRel S) (hl : 0 < L)
    (hp : fullTrain R L O m A) (cap : m ≤ k*r)
    (ht : fullTrain (flips (O \ A) S) (2*b) O j T)
    (hw : 2*(r*L)+b ≤ ((O \ A) \ T).card) :
    2*(A \ T).card ≤ A.card + r*L + k*(2*b+2*L+8*q) := by
  refine hp.1.total cap T ?_
  intro le X Y x y d e
  have xa := union_subset_iff.mp (show X ∪ Y ⊆ A by rw [e])
  have u : (X \ T) ∪ ((O \ A) \ T) ⊆ O \ T :=
    union_subset (sdiff_subset_sdiff_left T (xa.1.trans hp.2.1))
      (sdiff_subset_sdiff_left T sdiff_subset)
  have p := card_le_card (show X \ T ⊆ X from sdiff_subset)
  rw [x.size] at p ⊢
  rw [← add_assoc,← add_assoc]
  exact chunk_bound cov red blue sdiff_subset hl hp disjoint_sdiff le y
    (sdiff_subset.trans xa.1) xa.2 (d.symm.mono_right sdiff_subset) sdiff_subset
    (by omega) (fun ⟨l,t,sub,e⟩ => ht.short ⟨l,t,sub.trans u,e⟩)

theorem residue_cards {b : ℕ} (a : A ⊆ O)
    (ht : fullTrain (flips (O \ A) S) (2*b) O j T) :
    T.card = 2*(j*b) ∧ ((O \ A) \ T).card+j*b = O.card-A.card ∧
    (A \ T).card+j*b=A.card := by
  have e := ht.1.size
  have h := mixed_balance ht.1
  have k := card_sdiff_add_card_inter T (O \ A)
  have i : T \ (O \ A) = A ∩ T := by
    ext x
    rw [Finset.mem_sdiff,Finset.mem_sdiff,Finset.mem_inter]
    have s : x ∈ T → x ∈ O := fun v => ht.2.1 v
    tauto
  rw [i] at k
  have c := card_sdiff_add_card_inter (O \ A) T
  rw [inter_comm,card_sdiff_of_subset a] at c
  rw [show j*(2*b)=2*(j*b) by ring] at e
  have := card_sdiff_add_card_inter A T
  omega

omit [DecidableEq α] in
theorem splice_chain {l p r u m' : List α} {x y : α}
    (a : (l ++ x::p).IsChain R) (b : (r ++ y::u).IsChain R)
    (c : (x :: (m' ++ [y])).IsChain R) : (l ++ x::(m' ++ y::u)).IsChain R := by
  rw [List.isChain_append] at a b ⊢
  refine ⟨a.1,?_,?_⟩
  · have d : ((x::m') ++ [y]).IsChain R := c
    rw [List.isChain_append] at d
    exact d.1.append b.2.1 (by simpa using d.2.2)
  · simpa using a.2.2

omit [DecidableEq α] in
theorem trim_middle (x y : α) (l : List α) (e : (x::(l ++ [y])).IsChain R) :
    ∃ u : List α, u ⊆ l ∧ u.Nodup ∧ (x::(u ++ [y])).IsChain R ∧ u.length ≤ l.length := by
  induction l generalizing x with
  | nil => exact ⟨[],by simp,by simp,e,le_rfl⟩
  | cons a l ih =>
    obtain ⟨f,g⟩ := List.isChain_cons_cons.mp e
    obtain ⟨u,s,t,c,le⟩ := ih a g
    by_cases h : a ∈ u
    · obtain ⟨p,r,rfl⟩ := List.mem_iff_append.mp h
      rw [List.append_assoc, ← List.cons_append] at c
      have d := c.right_of_append
      refine ⟨a::r,?_,(List.nodup_append.mp t).2.1,.cons_cons f d,?_⟩
      · intro v hv
        exact List.mem_cons_of_mem _ (s (List.mem_append_right _ hv))
      · simp only [List.length_append,List.length_cons] at le ⊢
        omega
    · exact ⟨a::u,List.cons_subset_cons _ s,List.nodup_cons.mpr ⟨h,t⟩,
        .cons_cons f c,by simpa using le⟩

def linkable (R : α → α → Prop) (U Z : Finset α) (h q : ℕ) : Prop :=
  ∀ X ⊆ U, ∀ Y ⊆ U, Disjoint X Y → h ≤ X.card → h ≤ Y.card →
    ∀ F : Finset α, F.card ≤ q →
      ∃ x ∈ X, ∃ y ∈ Y, ∃ l : List α, l.length ≤ 5 ∧
        l.toFinset ⊆ Z \ F ∧ (x :: (l ++ [y])).IsChain R

theorem spread.link {h q : ℕ} (sp : spread R A h) :
    linkable R A ∅ h q := by
  intro X x Y y d a b _ _
  obtain ⟨u,hu,v,hv,e⟩ := sp X x Y y d a b
  exact ⟨u,hu,v,hv,[],by simp,by simp,by simpa⟩

def front (U : Finset α) (w h : ℕ) (l : List α) : Prop :=
  h ≤ ((l.take w).toFinset ∩ U).card

def backReady (U : Finset α) (w h : ℕ) (l : List α) : Prop :=
  h ≤ ((l.drop (l.length-w)).toFinset ∩ U).card

omit [DecidableEq α] in
theorem slice_left {w : ℕ} {x : α} {l : List α} (hx : x ∈ l.drop (l.length-w)) :
    ∃ p u : List α, l = p ++ x::u ∧ l.length-w ≤ p.length := by
  obtain ⟨a,u,s⟩ := List.mem_iff_append.mp hx
  refine ⟨l.take (l.length-w) ++ a,u,?_,?_⟩
  · rw [List.append_assoc,← s,List.take_append_drop]
  · rw [List.length_append,List.length_take]
    omega

omit [DecidableEq α] in
theorem slice_right {w : ℕ} {x : α} {l : List α} (hx : x ∈ l.take w) :
    ∃ p u : List α, l = p ++ x::u ∧ p.length < w := by
  obtain ⟨a,u,s⟩ := List.mem_iff_append.mp hx
  refine ⟨a,u ++ l.drop w,?_,?_⟩
  · conv => lhs; rw [← List.take_append_drop w l,s]
    simp
  · have := congrArg List.length s
    simp only [List.length_take,List.length_append,List.length_cons] at this
    omega

theorem splice_simple {l p r u k : List α} {x y : α}
    (a : (l ++ x::p).Nodup) (b : (r ++ y::u).Nodup) (c : k.Nodup)
    (d : Disjoint (l ++ x::p).toFinset (r ++ y::u).toFinset)
    (e : Disjoint k.toFinset ((l ++ x::p).toFinset ∪ (r ++ y::u).toFinset)) :
    (l ++ x::(k ++ y::u)).Nodup ∧ (l ++ x::(k ++ y::u)).toFinset ⊆
      (l ++ x::p).toFinset ∪ (r ++ y::u).toFinset ∪ k.toFinset := by
  have d' := disjoint_left.mp d
  have e' := disjoint_left.mp e
  simp only [List.mem_toFinset,List.mem_append,List.mem_cons,mem_union] at d' e'
  constructor
  · simp only [List.nodup_append,List.nodup_cons,List.mem_append,List.mem_cons] at a b ⊢
    grind
  · intro v hv
    simp only [List.mem_toFinset,List.mem_append,List.mem_cons,mem_union] at hv ⊢
    tauto

theorem linkable.splice {U Z F : Finset α} {h q w : ℕ} {l r : List α}
    (c : linkable R U Z h q) (a : TraceP R l) (b : TraceP R r)
    (d : Disjoint l.toFinset r.toFinset) (long : 2*w ≤ l.length)
    (hl : front U w h l) (tl : backReady U w h l) (hr : front U w h r)
    (hf : F.card ≤ q) (free : Disjoint (Z \ F) (l.toFinset ∪ r.toFinset)) :
    ∃ k : List α, TraceP R k ∧ front U w h k ∧ l.length + r.length ≤ k.length + 2*w ∧
      ∃ E : Finset α, E.card ≤ 5 ∧ E ⊆ Z ∧ k.toFinset ⊆ l.toFinset ∪ r.toFinset ∪ E := by
  have dd : Disjoint ((l.drop (l.length-w)).toFinset ∩ U) ((r.take w).toFinset ∩ U) :=
    d.mono (inter_subset_left.trans (drop_part (l.length-w)))
    (inter_subset_left.trans (take_part w))
  obtain ⟨x,hx,y,hy,m',len,s,e⟩ :=
    c _ inter_subset_right _ inter_subset_right dd tl hr _ hf
  obtain ⟨p,u,el,cut⟩ := slice_left (List.mem_toFinset.mp (mem_inter.mp hx).1)
  obtain ⟨v,t,er,cut'⟩ := slice_right (List.mem_toFinset.mp (mem_inter.mp hy).1)
  obtain ⟨z,sub,hz,chain,le⟩ := trim_middle _ _ _ e
  have zz : z.toFinset ⊆ Z \ F :=
    fun _ h => s (List.mem_toFinset.mpr (sub (List.mem_toFinset.mp h)))
  have hp : w ≤ p.length := by omega
  subst l r
  obtain ⟨nd,ss⟩ := splice_simple a.simple b.simple hz d (free.mono_left zz)
  refine ⟨_,⟨nd,splice_chain a.chain b.chain chain⟩,?_,?_,z.toFinset,
    (List.toFinset_card_le _).trans (le.trans len),zz.trans sdiff_subset,ss⟩
  · unfold front at hl ⊢
    rw [List.take_append_of_le_length hp] at hl ⊢
    exact hl
  · simp only [List.length_append,List.length_cons] at cut ⊢
    omega

def windows (R S : α → α → Prop) (O U : Finset α) (w h : ℕ) : Prop :=
  ∀ l : List α, TraceP S l → l.toFinset ⊆ O → 2*w ≤ l.length →
    TraceP R l ∧ front U w h l ∧ backReady U w h l

theorem plain_windows (R : α → α → Prop) (O : Finset α) (w : ℕ) :
    windows R R O O w w := by
  intro l t sub le
  refine ⟨t,?_,?_⟩
  · unfold front
    rw [inter_eq_left.mpr ((take_part w).trans sub),
      List.toFinset_card_of_nodup (t.take _).simple,List.length_take]
    omega
  · unfold backReady
    rw [inter_eq_left.mpr ((drop_part _).trans sub),
      List.toFinset_card_of_nodup (t.drop _).simple,List.length_drop]
    omega

theorem alt_windows (R : α → α → Prop) (O U : Finset α) (h : ℕ) :
    windows R (flips U R) O U (2*h) h := by
  intro l t _ le
  refine ⟨t.mono fun _ _ e => e.1,?_,?_⟩
  · have c := (alt_count U _ (t.take (2*h))).1
    rw [List.length_take] at c
    unfold front
    omega
  · have c := (alt_count U _ (t.drop (l.length-2*h))).1
    rw [List.length_drop] at c
    unfold backReady
    omega

theorem Train.weave {U Z : Finset α} {w h q : ℕ} {r : List α}
    (p : Train S L m A) (win : windows R S O U w h) (c : linkable R U Z h q)
    (zo : Disjoint Z O) (inside : A ⊆ O) (long : 2*w ≤ L) (bound : 5*m ≤ q)
    (seed : TraceP R r) (rs : r.toFinset ⊆ O) (ra : Disjoint r.toFinset A)
    (ready : r=[] ∨ front U w h r) :
    ∃ l : List α, TraceP R l ∧ (l=[] ∨ front U w h l) ∧
      A.card + r.length ≤ l.length + 2*w*m ∧
      ∃ F : Finset α, F.card ≤ 5*m ∧ F ⊆ Z ∧ l.toFinset ⊆ A ∪ r.toFinset ∪ F := by
  induction p with
  | nil => exact ⟨r,seed,ready,by simp,∅,by simp,empty_subset _,by simp⟩
  | @push m T u t e p d ih =>
    obtain ⟨iu,it⟩ := union_subset_iff.mp inside
    obtain ⟨du,dt⟩ := disjoint_union_right.mp ra
    obtain ⟨a,b,v⟩ := win u t iu (by omega)
    obtain ⟨l,s,rd,size,F,f,fz,i⟩ := ih it (by omega) dt
    rw [card_union_of_disjoint d,List.toFinset_card_of_nodup t.simple,mul_add,mul_one]
    rcases rd with rfl|rd
    · refine ⟨u,a,Or.inr b,?_,∅,by simp,empty_subset _,?_⟩
      · simp only [List.length_nil] at size
        omega
      · exact (subset_union_left.trans subset_union_left).trans subset_union_left
    · have d' : Disjoint u.toFinset l.toFinset :=
        (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨d,du.symm⟩,
          zo.symm.mono iu fz⟩).mono_right i
      have rem : Disjoint (Z \ F) (u.toFinset ∪ l.toFinset) := by
        refine disjoint_union_right.mpr ⟨zo.mono sdiff_subset iu,?_⟩
        exact (disjoint_union_right.mpr ⟨zo.mono sdiff_subset (union_subset it rs),
          sdiff_disjoint⟩).mono_right i
      obtain ⟨k,t',ready',n,E,g,ez,sub⟩ :=
        c.splice a s d' (by omega) b v rd (by omega : F.card ≤ q) rem
      refine ⟨k,t',Or.inr ready',by omega,F ∪ E,?_,union_subset fz ez,sub.trans ?_⟩
      · have := card_union_le F E
        omega
      · intro x hx
        simp only [mem_union] at hx ⊢
        rcases hx with (hu|hl)|he
        · tauto
        · have z := i hl
          simp only [mem_union] at z
          tauto
        · tauto

theorem woven_red {Z : Finset α} {H q : ℕ}
    (p : Train R L m A) (c : linkable R O Z H q)
    (zo : Disjoint Z O) (inside : A ⊆ O) (long : 2*H ≤ L) (bound : 5*m ≤ q) :
    ∃ l : List α, TraceP R l ∧ A.card ≤ l.length + 2*H*m := by
  obtain ⟨l,t,_,n,_⟩ := p.weave (plain_windows R O H) c zo inside long bound
    (r:=[]) ⟨by simp,by simp⟩ (by simp) (by simp) (Or.inl rfl)
  exact ⟨l,t,by simpa using n⟩

theorem blue_seed {U W : Finset α} {h : ℕ} (s : spread S U h)
    (sy : symRel S) (wu : W ⊆ U) :
    ∃ r : List α, TraceP S r ∧ r.toFinset ⊆ W ∧ (r=[] ∨ front U (2*h) h r) ∧
      W.card ≤ r.length + 6*h + 1 := by
  obtain ⟨r,t,i,e⟩ := s.almost sy wu
  by_cases hr : 2*h ≤ r.length
  · refine ⟨r,t,i,Or.inr ?_,by omega⟩
    unfold front
    rw [inter_eq_left.mpr ((take_part _).trans (i.trans wu)),
      List.toFinset_card_of_nodup (t.take _).simple,List.length_take]
    omega
  exact ⟨[],⟨by simp,by simp⟩,by simp,Or.inl rfl,by simp;omega⟩

theorem woven_blue {U : Finset α} {b h : ℕ}
    (p : Train (flips U S) (2*b) j T) (s : spread S U h)
    (sy : symRel S) (u : U ⊆ O) (inside : T ⊆ O) (long : 2*h ≤ b) :
    ∃ l : List α, TraceP S l ∧ T.card + (U \ T).card ≤ l.length + 4*h*j+6*h+1 := by
  obtain ⟨r,t,i,z,e⟩ := blue_seed s sy (show U \ T ⊆ U from sdiff_subset)
  obtain ⟨l,t',_,n,_⟩ := p.weave (alt_windows S O U h) s.link
    (by simp) inside (by omega) le_rfl t ((i.trans sdiff_subset).trans u)
    (sdiff_disjoint.mono_left i) z
  rw [show 2*(2*h)=4*h by ring] at n
  exact ⟨l,t',by omega⟩

def rich (R S : α → α → Prop) (N K : ℕ) : Prop :=
  ∃ l : List α, (TraceP R l ∨ TraceP S l) ∧ 2*N ≤ 3*l.length + K

omit [DecidableEq α] in
theorem rich.swap {N K : ℕ} (h : rich R S N K) : rich S R N K := by
  obtain ⟨l,t,e⟩ := h
  exact ⟨l,t.symm,e⟩

theorem patchwork {Z : Finset α} {b H r q k C N : ℕ}
    (cov : coverPair R S O q) (red : symRel R) (blue : symRel S)
    (c : linkable R O Z H q) (zo : Disjoint Z O) (v : N ≤ O.card + 6*C)
    (cap : O.card ≤ k*r*L) (cap' : k*r*5 ≤ q)
    (a : 4*q+2 ≤ L) (a' : 2*H ≤ L) (a'' : 2*L ≤ b)
    (cb : r*L=C) (cb' : b ≤ C)
    (budget : k*(2*b+2*L+8*q) ≤ C)
    (lossR : 2*H*(k*r) ≤ 4*C)
    (lossB : ∀ z, z*(2*b) ≤ O.card → 4*L*z+6*L+1 ≤ 6*C) :
    rich R S N (80*C) := by
  have hl : 0 < L := by omega
  have hb : 0 < 2*b := by omega
  obtain ⟨m,A,hp⟩ := maxTrain R L hl O
  have km : m ≤ k*r := by
    apply le_of_mul_le_mul_right _ hl
    rw [← hp.1.size]
    exact (card_le_card hp.2.1).trans cap
  by_cases big : 2*N ≤ 3*A.card + 60*C
  · obtain ⟨l,t,e⟩ := woven_red hp.1 c zo hp.2.1 a' (by omega)
    have := (Nat.mul_le_mul_left (2*H) km).trans lossR
    exact ⟨l,Or.inl t,by omega⟩
  let U := O \ A
  obtain ⟨j,T,ht⟩ := maxTrain (flips U S) _ hb O
  have sp : spread S U L := complement_spreads cov red sdiff_subset hp.short a
  obtain ⟨l,t,e⟩ := woven_blue ht.1 sp blue (show U ⊆ O from sdiff_subset) ht.2.1 a''
  have loss := lossB j (ht.1.size.ge.trans (card_le_card ht.2.1))
  obtain ⟨tt,ww,ad⟩ := residue_cards hp.2.1 ht
  change (U \ T).card + _ = _ at ww
  have sub := card_le_card hp.2.1
  refine ⟨l,Or.inr t,?_⟩
  by_cases hw : 2*(r*L)+b ≤ (U \ T).card
  · have := cover_total cov red blue hl hp km ht hw
    omega
  · omega

def hop (R : α → α → Prop) (Z : Finset α) (x a : α) : Prop :=
  R x a ∨ ∃ z ∈ Z, R x z ∧ R z a

noncomputable def seen (R : α → α → Prop) (X B : Finset α) : Finset α :=
  B.filter fun y => ∃ x ∈ X, R x y

omit [DecidableEq α] in
theorem seen.mem {x : α} : x ∈ seen R A B ↔ x ∈ B ∧ ∃ y ∈ A, R y x :=
  mem_filter

omit [DecidableEq α] in
theorem seen.inside : seen R A B ⊆ B := filter_subset _ _

theorem seen.missed : avoids R A (B \ seen R A B) :=
  fun x hx _ hy r => (mem_sdiff.mp hy).2
    (seen.mem.mpr ⟨(mem_sdiff.mp hy).1,x,hx,r⟩)

theorem joined.many {h : ℕ} (j : joined R A B h) (ha : h ≤ A.card) :
    B.card < (seen R A B).card + h := by
  by_contra! u
  have v := card_le_card_sdiff_add_card (s:=B) (t:=seen R A B)
  obtain ⟨x,hx,y,hy,e⟩ := j A (Subset.refl _) (B \ seen R A B) sdiff_subset ha (by omega)
  exact seen.missed x hx y hy e

def robust (R : α → α → Prop) (A Z : Finset α) (h q : ℕ) (X : Finset α) : Prop :=
  ∀ F : Finset α, F.card ≤ q → 3*h ≤ (seen (hop R (Z \ F)) X (A \ F)).card

def reaches (R : α → α → Prop) (A Z O : Finset α) (h q H : ℕ) : Prop :=
  ∀ X ⊆ O, H ≤ X.card → robust R A Z h q X

theorem robust.mono {Z Z' X X' : Finset α} {h q : ℕ}
    (r : robust R A Z h q X) (z : Z ⊆ Z') (x : X ⊆ X') : robust R A Z' h q X' := by
  intro F f
  refine (r F f).trans (card_le_card ?_)
  intro a ha
  obtain ⟨af,v,vx,e⟩ := seen.mem.mp ha
  apply seen.mem.mpr
  refine ⟨af,v,x vx,e.imp_right ?_⟩
  rintro ⟨w,hw,u⟩
  exact ⟨w,sdiff_subset_sdiff_left F z hw,u⟩

theorem few_seen {X Z : Finset α} {h q : ℕ}
    (n : ¬ robust R A Z h q X) (qh : q ≤ h) :
    (seen R X A).card < 4*h := by
  unfold robust at n
  push Not at n
  obtain ⟨F,f,e⟩ := n
  have s : seen R X A \ F ⊆ seen (hop R (Z \ F)) X (A \ F) := by
    intro y hy
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    obtain ⟨ay,x,hx,r⟩ := seen.mem.mp a
    exact seen.mem.mpr ⟨mem_sdiff.mpr ⟨ay,b⟩,x,hx,Or.inl r⟩
  have p := card_le_card_sdiff_add_card (s:=seen R X A) (t:=F)
  have s' := card_le_card s
  omega

theorem via_neighbours {X Z U K : Finset α} {h q : ℕ}
    (cov : coverPair R S O q) (a : A ⊆ O) (ha : 10*h ≤ A.card) (qh : q ≤ h)
    (u : U ⊆ O) (d : Disjoint U A) (uz : U ⊆ Z)
    (size : 2*h ≤ (seen R X U).card)
    (k : K.card < 4*h) (f : avoids S U (A \ K)) :
    robust R A Z h q X := by
  intro F hf
  let B := (A \ K) \ F
  let I := seen R X U \ F
  have i : I ⊆ U := sdiff_subset.trans seen.inside
  have b : B ⊆ A := sdiff_subset.trans sdiff_subset
  have hi : q ≤ I.card := by
    have := card_le_card_sdiff_add_card (s:=seen R X U) (t:=F)
    unfold I
    omega
  have hb : 5*h ≤ B.card := by
    have h₁ := card_le_card_sdiff_add_card (s:=A) (t:=K)
    have h₂ := card_le_card_sdiff_add_card (s:=A \ K) (t:=F)
    unfold B
    omega
  have j := cov.pure (i.trans u) (b.trans a) (d.mono i b)
    (fun x hx y hy => f _ (i hx) _ (mem_sdiff.mp hy).1)
  have many := j.many hi
  refine le_trans (b:=(seen R I B).card) (by omega) (card_le_card ?_)
  intro y hy
  obtain ⟨yb,z,zi,zy⟩ := seen.mem.mp hy
  obtain ⟨s,n⟩ := mem_sdiff.mp zi
  obtain ⟨zu,x,hx,e⟩ := seen.mem.mp s
  exact seen.mem.mpr ⟨mem_sdiff.mpr ⟨b yb,(mem_sdiff.mp yb).2⟩,x,hx,
    Or.inr ⟨z,mem_sdiff.mpr ⟨uz zu,n⟩,e,zy⟩⟩

theorem reaches.link {U Z : Finset α} {H h q : ℕ}
    (r : reaches R A Z U h q H) (sr : symRel R) (az : A ⊆ Z) (bz : B ⊆ Z)
    (j : joined R A B h) (hb : 4*h ≤ B.card) (qh : q ≤ h) :
    linkable R U Z H q := by
  intro X x Y y _ hx hy F f
  let P := seen (hop R (Z \ F)) X (A \ F)
  let Q := seen (hop R (Z \ F)) Y (A \ F)
  have xp : P ⊆ A := seen.inside.trans sdiff_subset
  have yq : Q ⊆ A := seen.inside.trans sdiff_subset
  have lp : 3*h ≤ P.card := r X x hx _ f
  have lq : 3*h ≤ Q.card := r Y y hy _ f
  have nb := (j.mono xp (Subset.refl _)).many (by omega)
  have bf := card_le_card_sdiff_add_card (s:=seen R P B) (t:=F)
  obtain ⟨c,hc,b,hb',e⟩ := j Q yq (seen R P B \ F)
    (sdiff_subset.trans seen.inside) (by omega) (by omega)
  obtain ⟨cb,t,ht,s⟩ := seen.mem.mp hc
  obtain ⟨bb,a,ha,v⟩ := seen.mem.mp (mem_sdiff.mp hb').1
  obtain ⟨ab,w,hw,p⟩ := seen.mem.mp ha
  have ea := sdiff_subset_sdiff_left F az ab
  have eb := mem_sdiff.mpr ⟨bz bb,(mem_sdiff.mp hb').2⟩
  have ec := sdiff_subset_sdiff_left F az cb
  have be := sr _ _ e
  refine ⟨w,hw,t,ht,?_⟩
  rcases p with p|⟨z,hz,g,g'⟩ <;> rcases s with s|⟨z',hz',i,i'⟩
  · exact ⟨[a,b,c],by simp,by intro i hi; simp at hi; grind,by simp [p,v,be,sr _ _ s]⟩
  · exact ⟨[a,b,c,z'],by simp,by intro i hi; simp at hi; grind,by simp [p,v,be,sr _ _ i',sr _ _ i]⟩
  · exact ⟨[z,a,b,c],by simp,by intro i hi; simp at hi; grind,by simp [g,g',v,be,sr _ _ s]⟩
  · exact ⟨[z,a,b,c,z'],by simp,by intro i hi; simp at hi; grind,
      by simp [g,g',v,be,sr _ _ i',sr _ _ i]⟩

def tame (R : α → α → Prop) (A Z : Finset α) (h q v : ℕ) (D : Finset α) : Prop :=
  ∀ X ⊆ D, v ≤ X.card → robust R A Z h q X

theorem enlarge (sy : symRel S) {Z X Y : Finset α} {v h q : ℕ}
    (cov : coverPair R S O q) (a : A ⊆ O) (ha : 10*h ≤ A.card) (qh : q ≤ h)
    (x : X ⊆ O) (y : Y ⊆ O) (xy : Disjoint X Y)
    (xa : Disjoint X A) (ya : Disjoint Y A) (hv : 4*h ≤ v)
    (bad : ¬ robust R A Z h q X) (bad' : ¬ robust S A Z h q Y) :
    tame R A (Z ∪ Y) h q v X ∨
      ∃ E ⊆ X, E.card = v ∧ tame S A (Z ∪ E) h q v Y := by
  by_cases hit : ∀ D ⊆ X, v ≤ D.card → 2*h ≤ (seen R D Y).card
  · exact Or.inl fun D sub hd => via_neighbours cov a ha qh y ya subset_union_right
      (hit _ sub hd) (few_seen bad' qh) seen.missed
  push Not at hit
  obtain ⟨D,d,hd,m⟩ := hit
  obtain ⟨E,e,ee⟩ := exists_subset_card_eq hd
  have ex := e.trans d
  refine Or.inr ⟨E,ex,ee,?_⟩
  intro W w hw
  have c : 2*h ≤ (seen S W E).card := by
    let I := W \ seen R D Y
    have hi : q ≤ I.card := by
      have := card_le_card_sdiff_add_card (s:=W) (t:=seen R D Y)
      unfold I
      omega
    have f : avoids R E I := fun v h' z hz =>
      seen.missed v (e h') z (mem_sdiff.mpr ⟨w (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩)
    have j := cov.swap.pure (ex.trans x) ((show I ⊆ W from sdiff_subset).trans (w.trans y))
      (xy.mono ex (sdiff_subset.trans w)) f
    by_contra! k
    have s := card_le_card_sdiff_add_card (s:=E) (t:=seen S W E)
    obtain ⟨u,hu,z,hz,b⟩ := j _ sdiff_subset I (Subset.refl _)
      (show q ≤ (E \ seen S W E).card by omega) hi
    exact (mem_sdiff.mp hu).2 (seen.mem.mpr ⟨(mem_sdiff.mp hu).1,z,(mem_sdiff.mp hz).1,sy _ _ b⟩)
  exact via_neighbours cov.swap a ha qh (ex.trans x) (xa.mono_left ex)
    subset_union_right c (few_seen bad qh)
    (fun _ hu _ => seen.missed _ (ex hu) _)

theorem tame.weak {Z Z' X Y : Finset α} {h q v w : ℕ}
    (p : tame R A Z h q v X) (zz : Z ⊆ Z') (y : Y ⊆ X) (le : v ≤ w) :
    tame R A Z' h q w Y :=
  fun _ s e => (p _ (s.trans y) (le.trans e)).mono zz (Subset.refl _)

theorem tame.restore {Z Z' W X : Finset α} {h q v w : ℕ}
    (p : tame R A Z h q v X) (zz : Z ⊆ Z')
    (t : tame R A Z' h q w ((W \ X) \ Z')) :
    tame R A Z' h q (w+v) (W \ Z') := by
  intro D d hd
  by_cases e : v ≤ (D ∩ X).card
  · exact (p _ inter_subset_right e).mono zz inter_subset_left
  have lt := card_sdiff_add_card_inter D X
  refine (t (D \ X) ?_ (by omega)).mono (Subset.refl _) sdiff_subset
  intro y hy
  obtain ⟨i,j⟩ := mem_sdiff.mp hy
  obtain ⟨a,b⟩ := mem_sdiff.mp (d i)
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a,j⟩,b⟩

theorem reservoir_step {h q x u v t : ℕ}
    (cov : coverPair R S O q) (sy : symRel S) (a : A ⊆ O) (ha : 10*h ≤ A.card)
    (qh : q ≤ h) (hv : 4*h ≤ v)
    (hu : 0 < u) (xu : u ≤ x) (cost : t*u ≤ x) (cost' : t*v ≤ u)
    (p : ℕ) (Z W W' : Finset α) (az : A ⊆ Z)
    (s : W ⊆ O) (s' : W' ⊆ O) (bound : W.card+W'.card ≤ p*u) :
    ∃ K : Finset α, Z ⊆ K ∧ t*K.card ≤ t*Z.card+W.card+W'.card ∧
      (tame R A K h q (x+u+p*v) (W \ K) ∨ tame S A K h q (x+u+p*v) (W' \ K)) := by
  induction p generalizing Z W W' with
  | zero =>
    rw [zero_mul] at bound
    refine ⟨Z,Subset.refl _,by omega,Or.inl ?_⟩
    intro X sub e
    have := card_le_card (sub.trans sdiff_subset)
    omega
  | succ p ih =>
    by_cases hr : tame R A Z h q (x+u) (W \ Z)
    · exact ⟨Z,Subset.refl _,by omega,Or.inl
        (hr.weak (Subset.refl _) (Subset.refl _) (by omega))⟩
    by_cases hb : tame S A Z h q (x+u) (W' \ Z)
    · exact ⟨Z,Subset.refl _,by omega,Or.inr
        (hb.weak (Subset.refl _) (Subset.refl _) (by omega))⟩
    unfold tame at hr hb
    push Not at hr hb
    obtain ⟨D,d,dd,dr⟩ := hr
    obtain ⟨E,e,ee,eb⟩ := hb
    obtain ⟨X,xd,xx⟩ := exists_subset_card_eq (show x ≤ D.card by omega)
    have y' := card_le_card_sdiff_add_card (s:=E) (t:=X)
    obtain ⟨Y,ye,yy⟩ := exists_subset_card_eq (show u ≤ (E \ X).card by omega)
    have e' := ye.trans sdiff_subset
    have xw := (xd.trans d).trans sdiff_subset
    have yw := (e'.trans e).trans sdiff_subset
    have xa := sdiff_disjoint.mono (xd.trans d) az
    have ya := sdiff_disjoint.mono (e'.trans e) az
    have ne : ¬ robust R A Z h q X := fun r => dr (r.mono (Subset.refl _) xd)
    have ne' : ¬ robust S A Z h q Y := fun r => eb (r.mono (Subset.refl _) e')
    rw [add_mul,one_mul] at bound
    rw [add_mul,one_mul,← add_assoc]
    rcases enlarge sy cov a ha qh (xw.trans s) (yw.trans s') (disjoint_sdiff.mono_right ye)
      xa ya hv ne ne' with hit | ⟨F,_,ff,hit⟩
    · have loss := card_sdiff_of_subset xw
      have x' := card_le_card xw
      obtain ⟨K,k,c,r⟩ := ih (Z ∪ Y) (W \ X) W' (az.trans subset_union_left)
        (sdiff_subset.trans s) s' (by omega)
      refine ⟨K,subset_union_left.trans k,?_,
        r.imp (hit.restore k) (fun l => l.weak (Subset.refl _) (Subset.refl _) (by omega))⟩
      have h₁ := Nat.mul_le_mul_left t (card_union_le Z Y)
      rw [mul_add,yy] at h₁
      omega
    · have loss := card_sdiff_of_subset yw
      have y'' := card_le_card yw
      obtain ⟨K,k,c,r⟩ := ih (Z ∪ F) W (W' \ Y) (az.trans subset_union_left)
        s (sdiff_subset.trans s') (by omega)
      refine ⟨K,subset_union_left.trans k,?_,
        r.imp (fun l => l.weak (Subset.refl _) (Subset.refl _) (by omega)) (hit.restore k)⟩
      have h₁ := Nat.mul_le_mul_left t (card_union_le Z F)
      rw [mul_add,ff] at h₁
      omega

omit [DecidableEq α] in
theorem failed_join {h : ℕ} (no : ¬ joined R A B h) :
    ∃ X Y, X ⊆ A ∧ Y ⊆ B ∧ X.card=h ∧ Y.card=h ∧ avoids R X Y := by
  unfold joined at no
  push Not at no
  obtain ⟨X,x,Y,y,hx,hy,n⟩ := no
  obtain ⟨I,i,hi⟩ := exists_subset_card_eq hx
  obtain ⟨J,j,hj⟩ := exists_subset_card_eq hy
  exact ⟨I,J,i.trans x,j.trans y,hi,hj,fun _ a _ b => n _ (i a) _ (j b)⟩

omit [DecidableEq α] in
theorem failed_spread {h : ℕ} (no : ¬ spread R O h) :
    ∃ X Y, X ⊆ O ∧ Y ⊆ O ∧ Disjoint X Y ∧ X.card=h ∧ Y.card=h ∧ avoids R X Y := by
  unfold spread at no
  push Not at no
  obtain ⟨X,x,Y,y,d,hx,hy,n⟩ := no
  obtain ⟨I,i,hi⟩ := exists_subset_card_eq hx
  obtain ⟨J,j,hj⟩ := exists_subset_card_eq hy
  exact ⟨I,J,i.trans x,j.trans y,d.mono i j,hi,hj,fun _ a _ b => n _ (i a) _ (j b)⟩

def spring (R S : α → α → Prop) (O : Finset α) (q : ℕ) : Prop :=
  ∃ (h : ℕ) (A B C : Finset α), q ≤ h ∧ h ≤ 100*q ∧ A ⊆ O ∧
    10*h ≤ A.card ∧ 4*h ≤ B.card ∧ 4*h ≤ C.card ∧
    A.card+B.card+C.card ≤ 6000*q ∧ joined R A B h ∧ joined S A C h

theorem seed_spring {q : ℕ} (cov : coverPair R S O q) (red : symRel R)
    (nr : ¬ spread R O (2000*q)) (nb : ¬ spread S O (2000*q)) :
    spring R S O q := by
  obtain ⟨I,Y,i,y,iy,ii,yy,f⟩ := failed_spread nb
  obtain ⟨J,Q,j,g,jq,jj,qq,e⟩ := failed_spread nr
  obtain ⟨X,xi,xx⟩ := exists_subset_card_eq (show 1000*q ≤ I.card by omega)
  have l := card_le_card_sdiff_add_card (s:=J) (t:=X)
  obtain ⟨P,p,pp⟩ := exists_subset_card_eq (show 1000*q ≤ (J \ X).card by omega)
  have pj := p.trans sdiff_subset
  have x := xi.trans i
  have z := pj.trans j
  have r := (cov.pure i y iy f).mono xi (Subset.refl _)
  have b := (cov.swap.pure j g jq e).mono pj (Subset.refl _)
  by_cases hit : joined R X P (100*q)
  · exact ⟨100*q,P,X,Q,by omega,le_rfl,z,by omega,by omega,by omega,by omega,
      hit.revertSides red,fun _ a _ c s t => b _ a _ c (by omega) (by omega)⟩
  obtain ⟨U,V',u,v,uu,vv,miss⟩ := failed_join hit
  have d : Disjoint X P := disjoint_sdiff.mono_right p
  exact ⟨q,U,Y,V',le_rfl,by omega,u.trans x,by omega,by omega,by omega,by omega,
    r.mono u (Subset.refl _),cov.swap.pure (u.trans x) (v.trans z) (d.mono u v) miss⟩

theorem hub {h q x u v p t H : ℕ} {C : Finset α}
    (cov : coverPair R S O q) (red : symRel R) (blue : symRel S)
    (a : A ⊆ O) (ha : 10*h ≤ A.card) (hb : 4*h ≤ B.card) (hc : 4*h ≤ C.card)
    (m : joined R A B h) (n : joined S A C h)
    (qh : q ≤ h) (hv : 4*h ≤ v) (hu : 0 < u) (xu : u ≤ x)
    (cost : t*u ≤ x) (cost' : t*v ≤ u) (fuel : O.card+O.card ≤ p*u)
    (lim : x+u+p*v ≤ H) :
    ∃ Z : Finset α, t*Z.card ≤ t*(A.card+B.card+C.card)+O.card+O.card ∧
      (linkable R (O \ Z) Z H q ∨ linkable S (O \ Z) Z H q) := by
  let I := A ∪ B ∪ C
  have a' : A ⊆ I := subset_union_left.trans subset_union_left
  have b' : B ⊆ I := subset_union_right.trans subset_union_left
  have c' : C ⊆ I := subset_union_right
  obtain ⟨Z,k,size,r⟩ := reservoir_step cov blue a ha qh hv hu xu cost cost' p I O O
    a' (Subset.refl _) (Subset.refl _) fuel
  refine ⟨Z,?_,?_⟩
  · have g : I.card ≤ A.card+B.card+C.card := (card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)
    have := Nat.mul_le_mul_left t g
    omega
  · rcases r with r|r
    · exact Or.inl (reaches.link (r.weak (Subset.refl _) (Subset.refl _) lim)
        red (a'.trans k) (b'.trans k) m hb qh)
    · exact Or.inr (reaches.link (r.weak (Subset.refl _) (Subset.refl _) lim)
        blue (a'.trans k) (c'.trans k) n hc qh)

theorem step_scale {t : ℕ} (ht : 10000 ≤ t) (q : ℕ) {i j : ℕ}
    (ij : i < j) : 10000*(t^i*q) ≤ t^j*q := by
  calc
    _ ≤ t*(t^i*q) := Nat.mul_le_mul_right _ ht
    _ = t^(i+1)*q := by ring
    _ ≤ t^j*q := Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by omega) ij)

theorem scaled_hub {t q : ℕ} (ht : 10000 ≤ t) (hq : 0 < q)
    (sz : O.card ≤ 2*(t^18*q)) (cov : coverPair R S O q) (red : symRel R)
    (blue : symRel S) (p : spring R S O q) :
    ∃ Z : Finset α, Z.card ≤ 6*(t^17*q) ∧
      (linkable R (O \ Z) Z (t^12*q) q ∨ linkable S (O \ Z) Z (t^12*q) q) := by
  obtain ⟨h,A,B,C,qh,hq',a,ha,hb,hc,small,r,b⟩ := p
  have tq := Nat.mul_le_mul_right q ht
  have ub := step_scale ht q (i:=8) (j:=9) (by decide)
  have vx : t*(t*q) ≤ t^8*q := by
    rw [show t*(t*q) = t^2*q by ring]
    exact Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by omega) (by decide))
  have num : O.card+O.card ≤ 4*t^10*(t^8*q) := by
    rw [show 4*t^10*(t^8*q) = 4*(t^18*q) by ring]
    omega
  have lim : t^9*q+t^8*q+4*t^10*(t*q) ≤ t^12*q := by
    rw [show 4*t^10*(t*q) = 4*(t^11*q) by ring]
    have a₁ := step_scale ht q (i:=9) (j:=11) (by decide)
    have a₂ := step_scale ht q (i:=11) (j:=12) (by decide)
    omega
  obtain ⟨Z,c,j⟩ := hub cov red blue a ha hb hc r b qh (by omega) (by positivity)
    (by omega) (by ring_nf;exact le_rfl) vx num lim
  refine ⟨Z,?_,j⟩
  apply le_of_mul_le_mul_left _ (by omega : 0 < t)
  have ux := Nat.mul_le_mul_left t small
  rw [show t*(6000*q) = 6000*(t^1*q) by ring] at ux
  rw [show t*(6*(t^17*q))=6*(t^18*q) by ring]
  have u := step_scale ht q (i:=1) (j:=18) (by decide)
  omega

theorem scaled_patch {Z : Finset α} {q t : ℕ}
    (ht : 10000 ≤ t) (hq : 0 < q) (enough : 10*t^5 ≤ q)
    (sz : O.card ≤ 2*(t^18*q)) (cov : coverPair R S O q) (red : symRel R)
    (blue : symRel S) (small : Z.card ≤ 6*(t^17*q))
    (c : linkable R (O \ Z) Z (t^12*q) q) :
    rich R S O.card (80*(t^17*q)) := by
  have sub := card_le_card (show O \ Z ⊆ O from sdiff_subset)
  have mx := card_le_card_sdiff_add_card (s:=O) (t:=Z)
  have p := step_scale ht q (i:=0) (j:=12) (by decide)
  rw [pow_zero,one_mul] at p
  have a := step_scale ht q (i:=12) (j:=13) (by decide)
  have b := step_scale ht q (i:=13) (j:=15) (by decide)
  have d := step_scale ht q (i:=15) (j:=17) (by decide)
  have e := step_scale ht q (i:=16) (j:=17) (by decide)
  have subcov : coverPair R S (O \ Z) q :=
    fun _ x _ y => cov _ (x.trans sdiff_subset) _ (y.trans sdiff_subset)
  refine patchwork (L:=t^13*q) (k:=2*t) (r:=t^4) (b:=t^15*q) subcov red blue c
    disjoint_sdiff (by omega) ?_ ?_ (by omega) (by omega) (by omega) (by ring)
    (by omega) ?_ ?_ ?_
  · rw [show 2*t*t^4*(t^13*q)=2*(t^18*q) by ring]
    exact sub.trans sz
  · rw [show 2*t*t^4*5 = 10*t^5 by ring]
    exact enough
  · have he : 2*(t^15*q)+2*(t^13*q)+8*q ≤ 3*(t^15*q) := by omega
    refine (Nat.mul_le_mul_left (2*t) he).trans ?_
    rw [show 2*t*(3*(t^15*q)) = 6*(t^16*q) by ring]
    omega
  · exact le_of_eq (by ring)
  · intro z hz
    have upper : z ≤ t^3 := by
      apply le_of_mul_le_mul_right _ (show 0 < 2*(t^15*q) by positivity)
      rw [show t^3*(2*(t^15*q))=2*(t^18*q) by ring]
      exact hz.trans (sub.trans sz)
    have l := Nat.mul_le_mul_left (4*(t^13*q)) upper
    rw [show 4*(t^13*q)*t^3 = 4*(t^16*q) by ring] at l
    omega

theorem asymptotic_join {t q : ℕ} (ht : 10000 ≤ t) (hq : 0 < q)
    (enough : 10*t^5 ≤ q) (sz : O.card ≤ 2*(t^18*q))
    (cov : coverPair R S O q) (red : symRel R) (blue : symRel S) :
    rich R S O.card (80*(t^17*q)) := by
  have s := step_scale ht q (i:=0) (j:=17) (by decide)
  rw [pow_zero,one_mul] at s
  by_cases r : spread R O (2000*q)
  · obtain ⟨l,c,_,e⟩ := r.almost red (Subset.refl _)
    exact ⟨l,Or.inl c,by omega⟩
  by_cases b : spread S O (2000*q)
  · obtain ⟨l,c,_,e⟩ := b.almost blue (Subset.refl _)
    exact ⟨l,Or.inr c,by omega⟩
  obtain ⟨Z,z,h⟩ := scaled_hub ht hq sz cov red blue (seed_spring cov red r b)
  rcases h with x|y
  · exact scaled_patch ht hq enough sz cov red blue z x
  exact (scaled_patch ht hq enough sz cov.swap blue red z y).swap

omit [DecidableEq α] in
theorem rich.path {n K : ℕ} (h : rich R S n K)
    (hm : 3*m+K ≤ 2*n) : pathOn R m ∨ pathOn S m := by
  obtain ⟨l,c,e⟩ := h
  have size : (l.take m).length = m := by rw [List.length_take];omega
  exact c.imp (fun u => ⟨_,(u.take m).simple,(u.take m).chain,size⟩)
    (fun u => ⟨_,(u.take m).simple,(u.take m).chain,size⟩)

theorem joined_ramsey {t q n : ℕ} {g : Finset (Fin n × Fin n)}
    (ht : 10000 ≤ t) (hq : 0 < q) (enough : 10*t^5 ≤ q)
    (sz : n ≤ 2*(t^18*q)) (hm : 3*m+80*(t^17*q) ≤ 2*n)
    (ng : ¬gap (linked g) q) : arrows g m := by
  intro blue _
  apply rich.path (K:=80*(t^17*q)) _ (show 3*m+80*(t^17*q) ≤ 2*(univ : Finset (Fin n)).card by simpa)
  apply asymptotic_join ht hq enough (by simpa)
  · intro X _ Y _ d hx hy
    by_contra! c
    apply ng
    refine shrink ⟨d,?_⟩ hx hy
    intro a ha b hb e
    specialize c a ha b hb
    have p : ¬linked blue a b := c.1
    apply c.2
    have r : linked (g \ blue) a b :=
      e.imp (fun v => mem_sdiff.mpr ⟨v,fun h => p (Or.inl h)⟩)
        (fun v => mem_sdiff.mpr ⟨v,fun h => p (Or.inr h)⟩)
    convert r using 1
    congr!
  · exact fun _ _ e => linked_swap e
  · exact fun _ _ e => linked_swap e

noncomputable def twoThirds (ε : ℝ) (n : ℕ) := ⌈2*(1-ε)*n/3⌉₊ + 1

def claim_13 : Prop :=
  (∀ ω : ℕ → ℝ, grows ω → ∀ ε : ℝ, 0 < ε → ε < 1 →
    Tendsto (fun n : ℕ => graphProb n (ω n/n) (fun g => arrows g (twoThirds ε n)))
      atTop (𝓝 1)) ∧ claim_7

theorem large_enough {t n q : ℕ} {ε : ℝ}
    (he : 0 < ε) (he' : ε < 1) (high : 80 ≤ ε*t)
    (hn : 6 ≤ ε*n) (sz : t^18*q ≤ n) :
    3 * twoThirds ε n + 80*(t^17*q) ≤ 2*n := by
  have h : 80*((t:ℝ)^17*q) ≤ ε*n := by
    calc
      _ ≤ ε*t*((t:ℝ)^17*q) := mul_le_mul_of_nonneg_right high (by positivity)
      _ = ε*((t:ℝ)^18*q) := by ring
      _ ≤ ε*n := mul_le_mul_of_nonneg_left (by exact_mod_cast sz) he.le
  have e := Nat.ceil_lt_add_one (show 0 ≤ 2*(1-ε)*(n:ℝ)/3 by
    have h := sub_nonneg.mpr he'.le
    positivity)
  have a : 3*(twoThirds ε n:ℝ) + 80*((t:ℝ)^17*q) ≤ 2*n := by
    unfold twoThirds
    push_cast
    linarith
  exact_mod_cast a

theorem rscale {t : ℕ} (ht : 10000 ≤ t) :
    ∀ᶠ n : ℕ in atTop, 10*t^5 ≤ n/t^18 ∧ 0 < n/t^18 ∧ n ≤ 2*(t^18*(n/t^18)) := by
  have ht' : 0 < t^18 := by positivity
  filter_upwards [eventually_ge_atTop ((10*t^5+1)*t^18)] with n hn
  have h := (Nat.le_div_iff_mul_le ht').mpr hn
  have p := Nat.lt_mul_div_succ n ht'
  rw [mul_add,mul_one] at p
  have v := Nat.mul_le_mul_left (t^18) (show 1 ≤ n/t^18 by omega)
  rw [mul_one] at v
  omega

theorem prove_claim_13 : claim_13 := by
  refine ⟨?_,prove_claim_7⟩
  intro ω ho ε he he'
  obtain ⟨t,ht⟩ := exists_nat_gt (max (10000:ℝ) (80/ε))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ht
  have h : 10000 ≤ t := by exact_mod_cast h₁.le
  have hε : 80 ≤ ε*t := by rw [mul_comm]; exact ((div_lt_iff₀ he).mp h₂).le
  have hs := rscale h
  let k := fun n : ℕ => n/t^18
  let x := (2*(t:ℝ)^18)⁻¹
  have xp : 0 < x := by unfold x; positivity
  have km : ∀ᶠ n : ℕ in atTop, x*n ≤ k n := by
    filter_upwards [hs] with n hn
    unfold x k
    rw [inv_mul_le_iff₀ (by positivity)]
    rw [mul_assoc]
    exact_mod_cast hn.2.2
  refine event_mono (N:=fun n => n) (P:=fun n g => ¬ gap (linked g) (k n))
    (growsValid ho) (dense_gap_free ω ho x xp k km) ?_
  filter_upwards [hs, ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop he).eventually
    (eventually_ge_atTop 6)] with n p s
  intro g _ hg
  refine joined_ramsey h p.2.1 p.1 p.2.2 (large_enough he he' hε s ?_) hg
  rw [mul_comm]
  exact Nat.div_mul_le_self _ _

noncomputable def emptyCuts (N k : ℕ) (p : ℝ) : ℝ :=
  mean (pairs (Fin N)) p (countMiss k)

noncomputable def averageEdges (N : ℕ) (p : ℝ) : ℝ :=
  mean (pairs (Fin N)) p (fun g => (g.card:ℝ))

theorem exp_moment_bound (N k : ℕ) {p x a b : ℝ} (hp' : p ≤ 1)
    (hx : 0 < x) (ha : 1+2*x ≤ Real.exp a) (hb : x⁻¹ ≤ Real.exp b) :
    emptyCuts N k p ≤ Real.exp ((N:ℝ)*a + (2*k : ℕ)*b - p*k^2) := by
  have h₁ : (N.choose k : ℝ) * ((N-k).choose k : ℝ) ≤ (1+2*x)^N * (x⁻¹)^(2*k) := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact chooseTwo N k hx.le
  have h₂ : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  rw [emptyCuts,missed_pairs,Fintype.card_fin]
  calc
    _ ≤ (Real.exp a ^ N * Real.exp b ^ (2*k)) * Real.exp (-p) ^ (k*k) := by
      refine mul_le_mul (h₁.trans ?_) (pow_le_pow_left₀ (by linarith) h₂ _)
        (pow_nonneg (by linarith) _) (by positivity)
      exact mul_le_mul_of_nonneg (pow_le_pow_left₀ (by positivity) ha _)
        (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring

theorem factorial_ratio (N k : ℕ) (h : 2*k ≤ N) :
    (N.choose k:ℝ) * (N-k).choose k =
      (N.factorial:ℝ) / ((k.factorial:ℝ)^2 * (N-2*k).factorial) := by
  rw [eq_div_iff (by positivity)]
  have u := Nat.choose_mul_factorial_mul_factorial (n:=N) (k:=k) (by omega)
  have v := Nat.choose_mul_factorial_mul_factorial (n:=N-k) (k:=k) (by omega)
  rw [show N-k-k=N-2*k by omega] at v
  have e : N.choose k * (N-k).choose k * (k.factorial^2*(N-2*k).factorial) = N.factorial := by
    calc
      _ = N.choose k * k.factorial * ((N-k).choose k * k.factorial * (N-2*k).factorial) := by ring
      _ = _ := by rw [v,u]
  exact_mod_cast e

def claim_14 : Prop :=
  (∀ N k : ℕ, ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    averageEdges N p = (N.choose 2:ℝ)*p ∧
    emptyCuts N k p = (N.choose k:ℝ) * (N-k).choose k * (1-p)^(k*k)) ∧
  (∀ n N k : ℕ, 6 ≤ n → (N:ℝ)=7.29*n → (k:ℝ)=(7.29-3)*n/4 →
    emptyCuts N k (5.14/n) ≤
      (N.factorial:ℝ)/((k.factorial:ℝ)^2*(N-2*k).factorial) *
        Real.exp (-5.14*((7.29-3)/4)^2*n) ∧
    emptyCuts N k (5.14/n) ≤ Real.exp (exponentValue 7.29 5.14*n)) ∧
  (∀ N k : ℕ → ℕ, rounding N k →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |averageEdges (N n) (5.14/n) - edgeMean n| < ε * edgeMean n) ∧
    Tendsto (fun n : ℕ => emptyCuts (N n) (k n) (5.14/n)) atTop (𝓝 0))

theorem prove_claim_14 : claim_14 := by
  refine ⟨?_,?_,?_⟩
  · intro N k p _ _
    have h := twice_pairs (Fin N)
    rw [Fintype.card_fin] at h
    have a : (pairs (Fin N)).card = N.choose 2 := by
      rw [Nat.choose_two_right]
      cases N with
      | zero => norm_num at h ⊢; exact h
      | succ N =>
        rw [Nat.succ_sub_one]
        rw [mul_add] at h
        omega
    rw [emptyCuts,missed_pairs,Fintype.card_fin,averageEdges,(moments _ _).1,a]
    exact ⟨rfl,rfl⟩
  · intro n N k hn hN hk
    have l : 6 ≤ (n:ℝ) := by exact_mod_cast hn
    have ne : (n:ℝ) ≠ 0 := by linarith
    have p : (5.14:ℝ)/n ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have e : 2*k ≤ N := by exact_mod_cast (show 2*(k:ℝ) ≤ N by linarith)
    constructor
    · rw [emptyCuts,missed_pairs,Fintype.card_fin,factorial_ratio _ _ e]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ Real.exp (-(5.14/n)) ^ (k*k) := by
          apply pow_le_pow_left₀ (by linarith)
          linarith [Real.add_one_le_exp (-(5.14/n))]
        _ = _ := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          rw [hk]
          field_simp
    · let a := Real.log ((7.29:ℝ)/5.145)
      let b := Real.log ((5.145:ℝ)/1.0725)
      have A : 1+2*ratioX ≤ Real.exp a := by
        unfold a
        rw [Real.exp_log (by norm_num)]
        norm_num [ratioX]
      have B : ratioX⁻¹ ≤ Real.exp b := by
        unfold b
        rw [Real.exp_log (by norm_num)]
        norm_num [ratioX]
      refine (exp_moment_bound N k p (by norm_num [ratioX]) A B).trans (le_of_eq ?_)
      congr 1
      unfold a b exponentValue
      dsimp only
      push_cast
      rw [hN,hk,Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num),
        show ((7.29:ℝ)-3)/4 = 1.0725 by norm_num,
        show (7.29:ℝ)-2*1.0725=5.145 by norm_num]
      field_simp
      ring
  · intro N k r
    constructor
    · intro ε he
      filter_upwards [((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop he).eventually
        (eventually_ge_atTop 1),eventually_ge_atTop 1] with n t hn
      rw [averageEdges,(moments _ _).1]
      apply lt_of_le_of_lt (mean_offset _ _ (by exact_mod_cast hn) (r n).1)
      unfold edgeMean
      linarith
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (decay_exp 16 0.008 (by norm_num)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 6] with n hn
        have l : 6 ≤ (n:ℝ) := by exact_mod_cast hn
        have p : 0 ≤ 1 - (5.14:ℝ)/n := sub_nonneg.mpr
          ((div_le_iff₀ (by linarith)).mpr (by linarith))
        rw [emptyCuts,missed_pairs]
        positivity
      · filter_upwards [eventually_ge_atTop 6] with n hn
        have l : 6 ≤ (n:ℝ) := by exact_mod_cast hn
        have p : (5.14:ℝ)/n ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        exact (exp_moment_bound _ _ p (by norm_num [ratioX]) certA.le certB.le).trans
          (Real.exp_le_exp.mpr (exponent_bound _ _ _ (by linarith) (r n).1 (r n).2))

theorem strict_slack :
    exponentValue 7.29 5.139 < 0 ∧
    (7.29:ℝ)^2 * 5.139/2 < 7.29^2 * 5.14/2 := by
  have h := prove_claim_5
  unfold claim_5 exponentValue at h
  unfold exponentValue
  dsimp only at *
  constructor
  · linarith
  · norm_num

end Audit.A3983
