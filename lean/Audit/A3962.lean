import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3962

def ds (b x : ℕ) : ℕ := (Nat.digits b x).sum

def hsStep (b x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ y ≠ x ∧ y = x * ds b y

def hsPrefix (b : ℕ) (a : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < a 0 ∧ ∀ i < n, hsStep b (a i) (a (i + 1))

def hsChain (b : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ i, hsStep b (a i) (a (i + 1))

def hsPrimePower (q : ℕ) : Prop :=
  ∃ p k : ℕ, Nat.Prime p ∧ 0 < k ∧ q = p ^ k

def hsScale (b : ℕ) (a : ℕ → ℕ) (L k : ℕ) : Prop :=
  0 < L ∧ 0 < k ∧ ∀ n, a (n + L) = b ^ k * a n

def hsPeriod (b : ℕ) (a : ℕ → ℕ) (L k : ℕ) : Prop :=
  hsScale b a L k ∧ ∀ l e, hsScale b a l e → L ≤ l

def hsReach {V : Type} (child : V → V → Prop) (r x : V) : Prop :=
  ∃ (a : ℕ → V) (n : ℕ), a 0 = r ∧ a n = x ∧ ∀ i < n, child (a i) (a (i + 1))

def claim_1 : Prop := ∀ b : ℕ, 1 < b → ∀ u v : ℕ, ds b (u + v) ≤ ds b u + ds b v

def claim_2 : Prop := ∀ b : ℕ, 1 < b → ∀ x y : ℕ, ds b (x * y) ≤ ds b x * ds b y

def claim_3 : Prop :=
  ∀ b : ℕ, 1 < b → ∀ (a : ℕ → ℕ) (n : ℕ), hsPrefix b a n →
    ((∃ y, hsStep b (a n) y) ↔ ∃ x : ℕ, 2 ≤ x ∧ x = ds b (a n * x))

def claim_4 : Prop :=
  ∀ b : ℕ, 1 < b → ∀ x : ℕ,
    ∃ M : ℕ, ∀ y : ℕ, 0 < y → y = x * ds b y → y ≤ M

def claim_5 : Prop :=
  ∀ b : ℕ, 1 < b → ∀ r : ℕ, 0 < r →
    ∃ f : ℕ → ℕ, f r = b * r ∧
      (∀ x, hsReach (hsStep b) r x → hsReach (hsStep b) (b * r) (f x)) ∧
      (∀ x y, hsReach (hsStep b) r x → hsReach (hsStep b) r y → f x = f y → x = y) ∧
      (∀ y, hsReach (hsStep b) (b * r) y → ∃ x, hsReach (hsStep b) r x ∧ f x = y) ∧
      (∀ x y, hsReach (hsStep b) r x → hsReach (hsStep b) r y →
        (hsStep b x y ↔ hsStep b (f x) (f y)))

def claim_6 : Prop :=
  ∀ (V : Type) (r : V) (child : V → V → Prop),
    (∀ x, hsReach child r x) →
    (∀ x, ¬ child x r) →
    (∀ x y z, child x z → child y z → x = y) →
    (∀ l : List V, ∃ x, x ∉ l) →
    (∀ x, ∃ l : List V, ∀ y, child x y → y ∈ l) →
    ∃ a : ℕ → V, a 0 = r ∧ Function.Injective a ∧ ∀ i, child (a i) (a (i + 1))

def claim_7 : Prop := ∀ b : ℕ, 1 < b → ∀ x : ℕ, Nat.ModEq (b - 1) (ds b x) x

def claim_8 : Prop :=
  ∀ b : ℕ, 1 < b → ∀ (a : ℕ → ℕ) (n : ℕ), hsPrefix b a n →
    Nat.ModEq (b - 1) (ds b (a n)) (a n)

def claim_9 : Prop :=
  ∀ b : ℕ, 1 < b → hsPrimePower (b - 1) →
    ∀ (a : ℕ → ℕ) (n m : ℕ), hsPrefix b a m → n + 2 ≤ m →
    ¬ Nat.ModEq (b - 1) (a n) 1 → Nat.ModEq (b - 1) (a m) 0

def claim_10 : Prop :=
  ∀ b : ℕ, 1 < b → hsPrimePower (b - 1) → ∀ a, hsChain b a →
    (∀ n, Nat.ModEq (b - 1) (a n) 1) ∨ ∃ N, ∀ n ≥ N, Nat.ModEq (b - 1) (a n) 0

def claim_11 : Prop :=
  ∀ b q : ℕ, 1 < b → hsPrimePower q → q ∣ b - 1 →
    ∀ (a : ℕ → ℕ) (n m : ℕ), hsPrefix b a m → n + 2 ≤ m →
    ¬ Nat.ModEq q (a n) 1 → Nat.ModEq q (a m) 0

def claim_12 : Prop :=
  ∀ b : ℕ, 3 ≤ b → ∀ a, hsChain b a →
    ∃ N c : ℕ, Nat.ModEq (b - 1) (c ^ 2) c ∧
      (∀ n ≥ N, Nat.ModEq (b - 1) (a n) c) ∧
      (a 0 = 1 → ¬ Nat.ModEq (b - 1) c 1)

def claim_13 : Prop :=
  ∀ b : ℕ, 1 < b → ∀ (a : ℕ → ℕ) (n j : ℕ), hsPrefix b a n →
    1 ≤ j → ds b (a n) = b ^ j →
    (∀ i ≤ n, ds b (a i) = b ^ j) ∧ (∀ i ≤ n, a i = a 0 * b ^ (i * j))

def claim_14 : Prop :=
  ∀ b : ℕ, 1 < b → ∀ x j : ℕ, 0 < x → 1 ≤ j → ds b x = b ^ j →
    hsChain b (fun n => x * b ^ (j * n))

def claim_15 : Prop :=
  ∀ b : ℕ, 1 < b →
    (∀ (a : ℕ → ℕ) (n j : ℕ), hsPrefix b a n → 1 ≤ j → ds b (a n) = b ^ j →
      ds b (a 0) = b ^ j ∧ ∀ i ≤ n, a i = a 0 * b ^ (i * j)) ∧
    (∀ x j : ℕ, 0 < x → 1 ≤ j → ds b x = b ^ j →
      hsChain b (fun n => x * b ^ (j * n))) ∧
    (∀ (a : ℕ → ℕ) (n : ℕ), hsPrefix b a n → (∀ k : ℕ, ds b (a 0) ≠ b ^ k) →
      ∀ j : ℕ, 1 ≤ j → ds b (a n) ≠ b ^ j)

def claim_16 : Prop :=
  ∀ b : ℕ, 1 < b → ∀ a L k, hsChain b a → hsPeriod b a L k →
    ∀ n, Nat.ModEq (b - 1) (a n) (ds b (a (n + 1))) ∧
      Nat.ModEq (b - 1) (ds b (a (n + 1))) 1

def claim_17 : Prop :=
  ∀ b : ℕ, 1 < b → ∀ a L k, hsChain b a → hsPeriod b a L k →
    ∀ n, ds b (a (n + 1)) ≤ ds b (a n) * ds b (ds b (a (n + 1))) ∧
      ds b (a n) ≤ ds b (a (n + 1)) * ds b (b ^ k / ds b (a (n + 1)))

def claim_18 : Prop :=
  ∀ b : ℕ, 1 < b → hsPrimePower b →
    ¬ ∃ a L k, hsChain b a ∧ hsPeriod b a L k ∧ 2 ≤ L

theorem hsShift {b x : ℕ} (hb : 1 < b) (hx : 0 < x) (k : ℕ) :
    ds b (x * b ^ k) = ds b x := by
  rw [mul_comm]
  simp [ds, Nat.digits_base_pow_mul hb hx]

theorem hsPos {b n : ℕ} {a : ℕ → ℕ} (h : hsPrefix b a n) : 0 < a n := by
  cases n with
  | zero => exact h.1
  | succ n => exact (h.2 n (by omega)).2.1

theorem prove_claim_3 : claim_3 := by
  intro b _ a n h
  have hpos := hsPos h
  constructor
  · rintro ⟨y, _, hy, hn, he⟩
    refine ⟨ds b y, ?_, by rw [← he]⟩
    by_contra hh
    rcases (show ds b y = 0 ∨ ds b y = 1 by omega) with hz | hz
    · rw [hz, mul_zero] at he
      omega
    · rw [hz, mul_one] at he
      contradiction
  · rintro ⟨x, hx, he⟩
    have hlt : a n < a n * x := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < x by omega) hpos
    exact ⟨a n * x, hpos, by omega, ne_of_gt hlt, congrArg (a n * ·) he⟩

theorem prove_claim_7 : claim_7 := by
  intro b hb x
  by_cases h : b = 2
  · subst b
    exact (Nat.mod_one _).trans (Nat.mod_one _).symm
  have hm : b % (b - 1) = 1 := by
    rw [Nat.mod_eq_sub_mod (by omega : b - 1 ≤ b), Nat.sub_sub_self (by omega : 1 ≤ b)]
    exact Nat.mod_eq_of_lt (by omega)
  exact (Nat.modEq_digits_sum (b - 1) b hm x).symm

theorem prove_claim_8 : claim_8 := by
  intro b hb a n _
  exact prove_claim_7 b hb (a n)

theorem prove_claim_13 : claim_13 := by
  intro b hb a n j hp hj hd
  induction n with
  | zero =>
    constructor <;> intro i hi <;> have h : i = 0 := by omega
    · simpa [h] using hd
    · simp [h]
  | succ n ih =>
    have step := hp.2 n (by omega)
    have he := step.2.2.2
    rw [hd] at he
    have prev : ds b (a n) = b ^ j := by
      rw [← hsShift hb step.1 j, ← he]
      exact hd
    obtain ⟨p, q⟩ := ih ⟨hp.1, fun i hi => hp.2 i (by omega)⟩ prev
    constructor
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | h
      · exact hd
      · exact p i (by omega)
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | h
      · rw [he, q n le_rfl, Nat.succ_mul, pow_add, mul_assoc]
      · exact q i (by omega)

theorem prove_claim_14 : claim_14 := by
  intro b hb x j hx hj hd n
  have hjb : 1 < b ^ j := Nat.one_lt_pow (by omega) hb
  have hpos : 0 < x * b ^ (j * n) := Nat.mul_pos hx (Nat.pow_pos (by omega))
  have he : x * b ^ (j * (n + 1)) = x * b ^ (j * n) * b ^ j := by
    rw [Nat.mul_succ, pow_add, mul_assoc]
  have hlt : x * b ^ (j * n) < x * b ^ (j * (n + 1)) := by
    rw [he]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hjb hpos
  refine ⟨hpos, lt_trans hpos hlt, ne_of_gt hlt, ?_⟩
  dsimp
  rw [hsShift hb hx, hd]
  exact he

theorem prove_claim_15 : claim_15 := by
  intro b hb
  refine ⟨?_, prove_claim_14 b hb, ?_⟩
  · intro a n j h hj hd
    have hh := prove_claim_13 b hb a n j h hj hd
    exact ⟨hh.1 0 (by omega), hh.2⟩
  · intro a n h hn j hj hd
    exact hn j ((prove_claim_13 b hb a n j h hj hd).1 0 (by omega))

def higherDigits (b n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, n / b ^ i.succ

theorem higherDigits_mono (b n : ℕ) {k l : ℕ} (h : k ≤ l) :
    higherDigits b n k ≤ higherDigits b n l := by
  unfold higherDigits
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    rw [Finset.sum_range_succ]
    exact ih.trans (Nat.le_add_right _ _)

theorem higherDigits_add (b u v k : ℕ) :
    higherDigits b u k + higherDigits b v k ≤ higherDigits b (u + v) k := by
  unfold higherDigits
  induction k with
  | zero => simp
  | succ i ih =>
    simp only [Finset.sum_range_succ]
    rw [add_add_add_comm]
    exact Nat.add_le_add ih Nat.div_add_div_le_add_div

theorem prove_claim_1 : claim_1 := by
  intro b _ u v
  have h :
      higherDigits b u (Nat.log b u).succ + higherDigits b v (Nat.log b v).succ ≤
      higherDigits b (u + v) (Nat.log b (u + v)).succ :=
    (Nat.add_le_add
      (higherDigits_mono b u (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_right u v))))
      (higherDigits_mono b v (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_left v u))))).trans
      (higherDigits_add b u v (Nat.log b (u + v)).succ)
  have hc := Nat.mul_le_mul_left (b - 1) h
  unfold higherDigits at hc
  rw [Nat.mul_add, Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits,
      Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits,
      Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits] at hc
  unfold ds
  have hu := Nat.digit_sum_le b u
  have hv := Nat.digit_sum_le b v
  have huv := Nat.digit_sum_le b (u + v)
  omega

theorem prove_claim_2 : claim_2 := by
  intro b hb x y
  have hadd : ∀ u v : ℕ, ds b (u + v) ≤ ds b u + ds b v := prove_claim_1 b hb
  have shift (z : ℕ) : ds b (b * z) = ds b z := by
    rcases Nat.eq_zero_or_pos z with hz | hz
    · simp [hz]
    · simp [ds, Nat.digits_base_mul hb hz]
  have copies (n : ℕ) : ds b (x * n) ≤ ds b x * n := by
    induction n with
    | zero => simp [ds]
    | succ n ih =>
      rw [Nat.mul_succ, Nat.mul_succ]
      exact (hadd _ _).trans (Nat.add_le_add ih le_rfl)
  have columns (L : List ℕ) : ds b (x * Nat.ofDigits b L) ≤ ds b x * L.sum := by
    induction L with
    | nil => simp [ds]
    | cons d tl ih =>
      rw [Nat.ofDigits_cons, List.sum_cons, Nat.mul_add, Nat.mul_add,
        mul_left_comm x b (Nat.ofDigits b tl)]
      apply (hadd _ _).trans
      rw [shift]
      exact Nat.add_le_add (copies d) ih
  have h := columns (Nat.digits b y)
  rw [Nat.ofDigits_digits] at h
  exact h

theorem prove_claim_4 : claim_4 := by
  intro b hb x
  let k := (Nat.log b (2 * x)).succ
  let B := b ^ k
  have hB : 2 * x < B := Nat.lt_pow_succ_log_self hb (2 * x)
  have hpos : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) hB
  refine ⟨2 * (x * B), ?_⟩
  intro y _ he
  let q := y / B
  have hshift : ds b (q * B) = ds b q := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · rw [hq, Nat.zero_mul]
    · exact hsShift hb hq k
  have hs : ds b y ≤ B + q := by
    have hadd := prove_claim_1 b hb (y % B) (q * B)
    rw [hshift] at hadd
    have hsplit : y % B + q * B = y := Nat.mod_add_div' y B
    rw [hsplit] at hadd
    exact hadd.trans (Nat.add_le_add
      ((Nat.digit_sum_le b (y % B)).trans (Nat.mod_lt y hpos).le)
      (Nat.digit_sum_le b q))
  have hu : y ≤ x * B + x * q := by
    rw [← Nat.mul_add]
    exact he.le.trans (Nat.mul_le_mul_left x hs)
  have hl : 2 * (x * q) ≤ y := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right q hB.le).trans (Nat.mul_div_le y B)
  omega

theorem prove_claim_6 : claim_6 := by
  intro V r child connected noParent uniqueParent infinite branching
  classical
  let large (x : V) : Prop := ¬ ∃ l : List V, ∀ z, hsReach child x z → z ∈ l
  have rootLarge : large r := by
    rintro ⟨l, hl⟩
    obtain ⟨z, hz⟩ := infinite l
    exact hz (hl z (connected z))
  have nextLarge (x : V) (hx : large x) : ∃ y, child x y ∧ large y := by
    by_contra noneLarge
    have small (y : V) (hy : child x y) :
        ∃ l : List V, ∀ z, hsReach child y z → z ∈ l := by
      by_contra h
      exact noneLarge ⟨y, hy, h⟩
    have collect (l : List V) : ∃ w : List V,
        ∀ y ∈ l, child x y → ∀ z, hsReach child y z → z ∈ w := by
      induction l with
      | nil => exact ⟨[], by simp⟩
      | cons v vs ih =>
        obtain ⟨w, hw⟩ := ih
        by_cases hv : child x v
        · obtain ⟨t, ht⟩ := small v hv
          refine ⟨t ++ w, ?_⟩
          intro y hy hxy z hz
          rcases List.mem_cons.mp hy with h | h
          · subst y
            exact List.mem_append.mpr (Or.inl (ht z hz))
          · exact List.mem_append.mpr (Or.inr (hw y h hxy z hz))
        · refine ⟨w, ?_⟩
          intro y hy hxy
          rcases List.mem_cons.mp hy with h | h
          · subst y
            exact (hv hxy).elim
          · exact hw y h hxy
    obtain ⟨l, hl⟩ := branching x
    obtain ⟨w, hw⟩ := collect l
    apply hx
    refine ⟨x :: w, ?_⟩
    rintro z ⟨p, n, hstart, hlast, edge⟩
    cases n with
    | zero => exact List.mem_cons.mpr (Or.inl (hlast.symm.trans hstart))
    | succ n =>
      have h : child x (p 1) := by
        rw [← hstart]
        exact edge 0 (Nat.zero_lt_succ n)
      apply List.mem_cons.mpr
      apply Or.inr
      apply hw (p 1) (hl (p 1) h) h z
      exact ⟨fun i => p (i + 1), n, rfl, hlast, fun i hi =>
        edge (i + 1) (Nat.succ_lt_succ hi)⟩
  let step (v : {x // large x}) : {x // large x} :=
    ⟨Classical.choose (nextLarge v.val v.property),
      (Classical.choose_spec (nextLarge v.val v.property)).2⟩
  let walk : ℕ → {x // large x} :=
    Nat.rec (motive := fun _ => {x // large x}) ⟨r, rootLarge⟩ (fun _ v => step v)
  let a (i : ℕ) : V := (walk i).val
  have moves (i : ℕ) : child (a i) (a i.succ) :=
    (Classical.choose_spec (nextLarge (walk i).val (walk i).property)).1
  refine ⟨a, rfl, ?_, moves⟩
  intro i j h
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      have e := moves j
      rw [← h] at e
      exact (noParent (a j) e).elim
  | succ i ih =>
    cases j with
    | zero =>
      have e := moves i
      rw [h] at e
      exact (noParent (a i) e).elim
    | succ j =>
      have e := moves i
      rw [h] at e
      apply congrArg Nat.succ
      apply ih
      exact uniqueParent (a i) (a j) _ e (moves j)

theorem prove_claim_11 : claim_11 := by
  intro b q hb hq hdiv a n m hseq hnm hne
  obtain ⟨p, k, hp, _, rfl⟩ := hq
  have hrel (i : ℕ) (hi : i < m) :
      Nat.ModEq (p ^ k) (a i * a (i + 1)) (a (i + 1)) := by
    have he := (hseq.2 i hi).2.2.2
    have hd := (prove_claim_7 b hb (a (i + 1))).of_dvd hdiv
    exact (hd.symm.mul_left (a i)).trans (congrArg (fun t : ℕ => t % (p ^ k)) he.symm)
  have hpnext : p ∣ a (n + 1) := by
    by_contra hn
    have hc : Nat.Coprime (p ^ k) (a (n + 1)) := (hp.coprime_pow_of_not_dvd hn).symm
    apply hne
    apply Nat.ModEq.cancel_right_of_coprime hc.gcd_eq_one
    rw [one_mul]
    exact hrel n (by omega)
  have hnsub : ¬ p ∣ a (n + 1) - 1 := by
    intro h
    have hpos : 1 ≤ a (n + 1) := (hseq.2 n (by omega)).2.1
    have hd := Nat.dvd_sub hpnext h
    rw [Nat.sub_sub_self hpos] at hd
    exact hp.not_dvd_one hd
  have htwo : p ^ k ∣ a (n + 2) := by
    have hc : Nat.Coprime (p ^ k) (a (n + 1) - 1) := (hp.coprime_pow_of_not_dvd hnsub).symm
    apply hc.dvd_of_dvd_mul_left
    rw [Nat.sub_mul, one_mul]
    exact (hrel (n + 1) (by omega)).symm.dvd'
  have htail (i : ℕ) (hi : n + 2 + i ≤ m) : p ^ k ∣ a (n + 2 + i) := by
    induction i with
    | zero => exact htwo
    | succ i ih =>
      change p ^ k ∣ a (n + 2 + i + 1)
      rw [(hseq.2 (n + 2 + i) (by omega)).2.2.2]
      exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _
  apply Nat.modEq_zero_iff_dvd.mpr
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hnm
  rw [hr]
  exact htail r (by omega)

theorem prove_claim_9 : claim_9 := by
  intro b hb hq
  exact prove_claim_11 b (b - 1) hb hq (dvd_refl _)

theorem prove_claim_10 : claim_10 := by
  intro b hb hq a ha
  by_cases hall : ∀ n, Nat.ModEq (b - 1) (a n) 1
  · exact Or.inl hall
  push Not at hall
  obtain ⟨n, hn⟩ := hall
  exact Or.inr ⟨n + 2, fun m hm => prove_claim_9 b hb hq a n m
    ⟨(ha 0).1, fun i _ => ha i⟩ hm hn⟩

theorem prove_claim_12 : claim_12 := by
  intro b hb a ha
  have hb' : 1 < b := by omega
  have absorb (i j : ℕ) (hij : i < j) :
      Nat.ModEq (b - 1) (a i * a j) (a j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have he := (ha j).2.2.2
      by_cases hij' : i = j
      · subst i
        have hd := prove_claim_7 b hb' (a (j + 1))
        exact (hd.symm.mul_left (a j)).trans (congrArg (fun t : ℕ => t % (b - 1)) he.symm)
      · change Nat.ModEq (b - 1) (a i * a (j + 1)) (a (j + 1))
        rw [he, ← Nat.mul_assoc]
        exact (ih (by omega)).mul_right _
  have recurring : ∃ r : ℕ, ∀ i : ℕ, ∃ j > i, a j % (b - 1) = r := by
    by_contra h
    have bound (k : ℕ) : ∃ i : ℕ, ∀ j > i, k ≤ a j % (b - 1) := by
      induction k with
      | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨i, hi⟩ := ih
        have hn : ¬ ∀ m : ℕ, ∃ j > m, a j % (b - 1) = k := fun hk => h ⟨k, hk⟩
        obtain ⟨m, hm⟩ := not_forall.mp hn
        refine ⟨max i m, ?_⟩
        intro j hj
        have hle := hi j (by omega)
        have hne : a j % (b - 1) ≠ k := fun he => hm ⟨j, by omega, he⟩
        omega
    obtain ⟨i, hi⟩ := bound (b - 1)
    exact (Nat.not_lt_of_ge (hi (i + 1) (by omega))) (Nat.mod_lt _ (by omega))
  obtain ⟨r, hr⟩ := recurring
  obtain ⟨i, _, hi⟩ := hr 0
  have leftAbsorb (n : ℕ) : Nat.ModEq (b - 1) (a n * a i) (a i) := by
    obtain ⟨j, hj, hej⟩ := hr n
    have hc : Nat.ModEq (b - 1) (a i) (a j) := hi.trans hej.symm
    exact ((hc.mul_left (a n)).trans (absorb n j hj)).trans hc.symm
  refine ⟨i + 1, a i, ?_, ?_, ?_⟩
  · rw [pow_two]
    exact leftAbsorb i
  · intro n hn
    have hn' := absorb i n (by omega)
    rw [Nat.mul_comm] at hn'
    exact hn'.symm.trans (leftAbsorb n)
  · intro hz hc
    have hc1 : Nat.ModEq (b - 1) (a 1 * 1) 1 :=
      ((hc.symm.mul_left (a 1)).trans (leftAbsorb 1)).trans hc
    rw [Nat.mul_one] at hc1
    have hpos : 0 < a 1 := (ha 0).2.1
    have hne : a 1 ≠ 1 := by
      simpa only [hz] using (ha 0).2.2.1
    have he : a 1 = ds b (a 1) := by
      simpa only [hz, Nat.one_mul] using (ha 0).2.2.2
    unfold ds at he
    rw [Nat.digits_def' hb' hpos, List.sum_cons] at he
    have hsum := Nat.digit_sum_le b (a 1 / b)
    have hdiv := Nat.mod_add_div (a 1) b
    have hmul := Nat.mul_le_mul_right (a 1 / b) hb
    have hmod := Nat.mod_lt (a 1) (by omega : 0 < b)
    have hlt : a 1 < b := by omega
    have hle := hc1.le_of_lt_add (by omega)
    omega

theorem hsDivScale {b : ℕ} {a : ℕ → ℕ} {L k : ℕ}
    (ha : hsChain b a) (hp : hsPeriod b a L k) (n : ℕ) :
    ds b (a (n + 1)) ∣ b ^ k := by
  have hd (m : ℕ) (hm : n + 1 ≤ m) : a (n + 1) ∣ a m := by
    induction m, hm using Nat.le_induction with
    | base => exact dvd_refl _
    | succ i _ ih =>
      rw [(ha i).2.2.2]
      exact Nat.dvd_mul_right_of_dvd ih _
  have hL := hp.1.1
  obtain ⟨c, hc⟩ := hd (n + L) (by omega)
  refine ⟨c, Nat.eq_of_mul_eq_mul_left (ha n).1 ?_⟩
  calc
    a n * b ^ k = a (n + L) := by rw [hp.1.2.2 n, mul_comm]
    _ = a (n + 1) * c := hc
    _ = a n * (ds b (a (n + 1)) * c) := by rw [← mul_assoc, ← (ha n).2.2.2]

theorem prove_claim_16 : claim_16 := by
  intro b hb a L k ha hp
  have hbase : Nat.ModEq (b - 1) 1 b :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ b)).mpr (dvd_refl _)
  have hk : Nat.ModEq (b - 1) (b ^ k) 1 := by
    simpa using hbase.symm.pow k
  have allOne (n : ℕ) : Nat.ModEq (b - 1) (a n) 1 := by
    obtain ⟨c, hc⟩ := hsDivScale ha hp n
    have hdc : Nat.ModEq (b - 1) (ds b (a (n + 1)) * c) 1 := hc ▸ hk
    have hprod : Nat.ModEq (b - 1) (a n * ds b (a (n + 1))) (ds b (a (n + 1))) := by
      rw [← (ha n).2.2.2]
      exact (prove_claim_7 b hb _).symm
    have h := hprod.mul_right c
    rw [mul_assoc] at h
    simpa only [mul_one] using ((hdc.symm.mul_left (a n)).trans h).trans hdc
  intro n
  have hd := (prove_claim_7 b hb (a (n + 1))).trans (allOne (n + 1))
  exact ⟨(allOne n).trans hd.symm, hd⟩

theorem prove_claim_17 : claim_17 := by
  intro b hb a L k ha hp n
  have he := (ha n).2.2.2
  constructor
  · have h := prove_claim_2 b hb (a n) (ds b (a (n + 1)))
    rwa [← he] at h
  · have h := prove_claim_2 b hb (a (n + 1)) (b ^ k / ds b (a (n + 1)))
    have hprod : a (n + 1) * (b ^ k / ds b (a (n + 1))) = a n * b ^ k := by
      calc
        _ = (a n * ds b (a (n + 1))) * (b ^ k / ds b (a (n + 1))) :=
          congrArg (fun x => x * (b ^ k / ds b (a (n + 1)))) he
        _ = _ := by rw [mul_assoc, Nat.mul_div_cancel' (hsDivScale ha hp n)]
    rwa [hprod, hsShift hb (ha n).1] at h

theorem prove_claim_5 : claim_5 := by
  intro b hb r _
  have bp : 0 < b := by omega
  have shift (z : ℕ) (hz : 0 < z) : ds b (b * z) = ds b z := by
    simpa only [pow_one, mul_comm z b] using hsShift hb hz 1
  have positive (z : ℕ) (hz : 0 < b * z) : 0 < z := by
    by_contra h
    have h0 : z = 0 := by omega
    simp [h0] at hz
  have edge (x y : ℕ) : hsStep b x y ↔ hsStep b (b * x) (b * y) := by
    constructor
    · rintro ⟨hx, hy, hn, he⟩
      refine ⟨Nat.mul_pos bp hx, Nat.mul_pos bp hy,
        fun h => hn (Nat.eq_of_mul_eq_mul_left bp h), ?_⟩
      rw [shift y hy, mul_assoc]
      exact congrArg (b * ·) he
    · rintro ⟨hx, hy, hn, he⟩
      refine ⟨positive x hx, positive y hy, fun h => hn (congrArg (b * ·) h), ?_⟩
      rw [shift y (positive y hy), mul_assoc] at he
      exact Nat.eq_of_mul_eq_mul_left bp he
  refine ⟨fun x => b * x, rfl, ?_, ?_, ?_, fun x y _ _ => edge x y⟩
  · rintro x ⟨a, n, ha, hz, hs⟩
    exact ⟨fun i => b * a i, n, congrArg (b * ·) ha, congrArg (b * ·) hz,
      fun i hi => (edge _ _).mp (hs i hi)⟩
  · intro x y _ _ h
    exact Nat.eq_of_mul_eq_mul_left bp h
  · rintro y ⟨a, n, ha, hz, hs⟩
    have dvdAll (i : ℕ) (hi : i ≤ n) : b ∣ a i := by
      induction i with
      | zero => exact ⟨r, ha⟩
      | succ i ih =>
        change b ∣ a (i + 1)
        rw [(hs i hi).2.2.2]
        exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _
    have recover (i : ℕ) (hi : i ≤ n) : b * (a i / b) = a i :=
      Nat.mul_div_cancel' (dvdAll i hi)
    refine ⟨a n / b, ?_, (recover n le_rfl).trans hz⟩
    refine ⟨fun i => a i / b, n, ?_, rfl, ?_⟩
    · exact (congrArg (· / b) ha).trans (Nat.mul_div_cancel_left r bp)
    · intro i hi
      apply (edge (a i / b) (a (i + 1) / b)).mpr
      rw [recover i (by omega), recover (i + 1) hi]
      exact hs i hi

theorem hsPowerDivisor {b k x : ℕ} (hb : 1 < b) (hbase : hsPrimePower b)
    (hd : x ∣ b ^ k) (hm : Nat.ModEq (b - 1) x 1) :
    ∃ j : ℕ, x = b ^ j := by
  obtain ⟨p, e, hp, he, hpe⟩ := hbase
  rw [hpe, ← pow_mul] at hd
  obtain ⟨d, _, hx⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hdec : x = p ^ (d % e) * b ^ (d / e) := by
    rw [hx, hpe, ← pow_mul, ← pow_add, Nat.mod_add_div]
  have hmul : Nat.ModEq (b - 1) x (p ^ (d % e)) := by
    rw [hdec]
    have hm1 : Nat.ModEq (b - 1) b 1 := Nat.modEq_sub hb.le
    simpa only [one_pow, mul_one] using ((hm1.pow (d / e)).mul_left (p ^ (d % e)))
  have hlt : p ^ (d % e) < b := by
    rw [hpe]
    exact Nat.pow_lt_pow_right hp.one_lt (Nat.mod_lt _ he)
  have hone : p ^ (d % e) = 1 := by
    have hz := Nat.eq_zero_of_dvd_of_lt (hm.symm.trans hmul).dvd' (by omega)
    have hpos : 0 < p ^ (d % e) := Nat.pow_pos hp.pos
    omega
  exact ⟨d / e, by rw [hdec, hone, one_mul]⟩

theorem prove_claim_18 : claim_18 := by
  intro b hb hbase
  rintro ⟨a, L, k, ha, hp, hL⟩
  have digitsPow (n : ℕ) : ∃ j : ℕ, ds b (a (n + 1)) = b ^ j :=
    hsPowerDivisor hb hbase (hsDivScale ha hp n) (prove_claim_16 b hb a L k ha hp n).2
  have fixed (n : ℕ) : ds b (a n) = ds b (a 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨j, hj⟩ := digitsPow n
      have hs := (ha n).2.2.2
      rw [hj] at hs
      rw [show a n.succ = a n * b ^ j from hs, hsShift hb (ha n).1 j, ih]
  obtain ⟨j, hj⟩ := digitsPow 0
  have h0 : ds b (a 0) = b ^ j := (fixed 1).symm.trans hj
  have step (n : ℕ) : a (n + 1) = b ^ j * a n := by
    have hs := (ha n).2.2.2
    rw [fixed (n + 1), h0, mul_comm] at hs
    exact hs
  have hjpos : 0 < j := by
    by_contra h
    have hs := step 0
    rw [show j = 0 by omega, pow_zero, one_mul] at hs
    exact (ha 0).2.2.1 hs
  have hmin := hp.2 1 j ⟨by omega, hjpos, step⟩
  omega

end Audit.A3962
