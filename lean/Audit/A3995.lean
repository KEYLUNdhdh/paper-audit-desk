import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3995

open Finset
open scoped Classical

noncomputable def mass (G : Type) [Group G] : ℝ := ∑ᶠ x : G, (orderOf x : ℝ)⁻¹

abbrev Cn (n : ℕ) := Multiplicative (ZMod n)

def greatestFactor (n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ n ∧ ∀ r, Nat.Prime r → r ∣ n → r ≤ p

def extremeFactors (n q p : ℕ) : Prop :=
  1 < n ∧ greatestFactor n p ∧ q.Prime ∧ q ∣ n ∧ ∀ r, Nat.Prime r → r ∣ n → q ≤ r

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ), Nat.card G = n →
    mass (Cn n) ≤ mass G ∧ (mass G = mass (Cn n) ↔ Nonempty (G ≃* Cn n))

def claim_2 : Prop :=
  ∀ (G : Type) [CommGroup G] [Finite G] (n t l : ℕ), Nat.card G = n →
    ¬IsCyclic G → n = 2^t*l → Nat.Coprime 2 l →
    (3+(t:ℝ))/(2+t)*mass (Cn n) ≤ mass G

def claim_3 : Prop := ∀ n t l : ℕ, Odd l → n = 2^t*l →
  mass (Cn n) = (2+(t:ℝ))/2 * mass (Cn l)

def claim_4 : Prop := ∀ n t l : ℕ, Odd l → n = 2^t*l →
  ∃ a : ℕ, (2:ℚ)^((t:ℤ)-1) = a ∧
    mass (Cn (2*l) × Cn a) = (3+(t:ℝ))/2 * mass (Cn l) ∧
    mass (Cn (2*l) × Cn a) = (3+(t:ℝ))/(2+t)*mass (Cn n)

def claim_5 : Prop := ∀ n t l : ℕ, Odd l → n = 2^t*l →
  ∃ (G : Type) (_ : Group G) (_ : Finite G),
    Nat.card G = n ∧ mass G = (3+(t:ℝ))/(2+t)*mass (Cn n)

def claim_6 : Prop :=
  ∀ (G : Type) [CommGroup G] [Finite G] (n p : ℕ), Nat.card G = n →
    ¬IsCyclic G → Odd n → greatestFactor n p →
    mass (Cn n) > 1/((p:ℝ)-1)*mass G

def claim_7 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (A : Subgroup G),
    mass A ≤ mass G ∧ (mass A = mass G ↔ A = ⊤)

def claim_8 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (A : Subgroup G) [A.Normal],
    mass (G ⧸ A) ≤ mass G ∧ (mass (G ⧸ A) = mass G ↔ A = ⊥)

def claim_9 : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
    mass G * mass H ≤ mass (G × H) ∧
    (mass (G × H) = mass G * mass H ↔ Nat.Coprime (Nat.card G) (Nat.card H))

def claim_10 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), H ≠ ⊤ → IsCyclic H →
    H.normalCore.relIndex H < H.index ∧ (H.index < Nat.card H → H.normalCore ≠ ⊥)

def claim_11 : Prop :=
  ∀ n q p t l : ℕ, extremeFactors n q p → n=2^t*l → Nat.Coprime 2 l →
    mass (Cn n) < (2+(t:ℝ))/(3+t)*Real.sqrt n

def claim_12 : Prop :=
  ∀ n q p : ℕ, extremeFactors n q p →
    1/(p:ℝ) < mass (Cn n) ∧ mass (Cn n) > (n.totient:ℝ)/n

def claim_13 : Prop :=
  ∀ n q p : ℕ, extremeFactors n q p →
    (n.totient:ℝ)/n ≥ ((q:ℝ)-1)/p

def claim_14 : Prop :=
  ∀ n q p : ℕ, extremeFactors n q p →
    mass (Cn n) ≥ ((q:ℝ)-1)/p

def claim_15 : Prop :=
  ∀ (G : Type) [CommGroup G] [Finite G] (n t l p : ℕ), Nat.card G = n →
    ¬IsCyclic G → n = 2^t*l → Nat.Coprime 2 l → greatestFactor n p →
    1/((p:ℝ)-1) < mass (Cn n)/mass G ∧ mass (Cn n)/mass G ≤ (2+(t:ℝ))/(3+t)

variable {G H : Type} [Group G] [Group H]

theorem mass_eq [Fintype G] : mass G = ∑ x : G, (orderOf x : ℝ)⁻¹ :=
  finsum_eq_sum_of_fintype _

theorem mass_equiv [Finite G] [Finite H] (e : G ≃* H) : mass G = mass H := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  rw [mass_eq,mass_eq]
  exact Fintype.sum_equiv e.toEquiv _ _ (fun x => by simp [e.orderOf_eq])

theorem cn_card (n : ℕ) [NeZero n] : Nat.card (Cn n) = n := by
  change Nat.card (ZMod n) = n
  rw [Nat.card_eq_fintype_card,ZMod.card]

theorem ord_pos [Finite G] (x : G) : 0 < (orderOf x:ℝ) := by
  exact_mod_cast orderOf_pos x

theorem mass_one_le [Finite G] : 1 ≤ mass G := by
  let _ := Fintype.ofFinite G
  rw [mass_eq]
  have h := single_le_sum (s:=univ) (f:=fun x : G => (orderOf x:ℝ)⁻¹)
    (fun x _ => (inv_pos.mpr (ord_pos x)).le) (mem_univ 1)
  simpa using h

theorem mass_sub [Fintype G] (A : Subgroup G) :
    mass A = ∑ x : G, if x ∈ A then (orderOf x:ℝ)⁻¹ else 0 := by
  let _ := Fintype.ofFinite A
  rw [mass_eq,← sum_filter]
  refine (sum_bij' (fun x _ => x.val) (fun x h => ⟨x,(mem_filter.mp h).2⟩)
    (fun x _ => mem_filter.mpr ⟨mem_univ _,x.property⟩) (fun _ _ => mem_univ _)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_)
  intro x _
  rw [show orderOf x.val = orderOf x from orderOf_injective A.subtype A.subtype_injective x]

theorem prove_claim_7 : claim_7 := by
  intro G _ _ A
  let _ := Fintype.ofFinite G
  rw [mass_sub,mass_eq]
  have le : ∀ x ∈ (univ : Finset G),
      (if x ∈ A then (orderOf x:ℝ)⁻¹ else 0) ≤ (orderOf x:ℝ)⁻¹ := by
    intro x _
    split
    · exact le_rfl
    · exact (inv_pos.mpr (ord_pos x)).le
  refine ⟨sum_le_sum le,(sum_eq_sum_iff_of_le le).trans ?_⟩
  rw [A.eq_top_iff']
  constructor
  · intro h x
    by_contra e
    have f := h x (mem_univ _)
    rw [ite_eq_right e] at f
    exact (inv_pos.mpr (ord_pos x)).ne f
  · intro h x _
    simp [h x]

theorem quotient_order [Finite G] (A : Subgroup G) [A.Normal] (x : G) :
    orderOf x ≤ orderOf (QuotientGroup.mk' A x) * Nat.card A := by
  let r := orderOf (QuotientGroup.mk' A x)
  have h : x^r ∈ A := by
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' A) _ = 1
    rw [map_pow]
    exact pow_orderOf_eq_one _
  refine orderOf_le_of_pow_eq_one (Nat.mul_pos (orderOf_pos _) Nat.card_pos) ?_
  rw [pow_mul]
  exact congrArg Subtype.val (pow_card_eq_one' (x:=(⟨x^r,h⟩ : A)))

theorem quotient_sum [Fintype G] (A : Subgroup G) [A.Normal] :
    mass (G ⧸ A) = ∑ x : G,
      ((orderOf (QuotientGroup.mk' A x) * Nat.card A : ℕ):ℝ)⁻¹ := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite (G ⧸ A)
  let e : G ≃ (G ⧸ A) × A := Subgroup.groupEquivQuotientProdSubgroup
  have pe : ∀ x : G, (e x).1 = QuotientGroup.mk' A x := fun _ => rfl
  rw [mass_eq]
  symm
  calc
    _ = ∑ x : (G ⧸ A) × A, ((orderOf x.1 * Nat.card A : ℕ):ℝ)⁻¹ :=
      Fintype.sum_equiv e _ _ fun x => by rw [pe]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Fintype.sum_congr
      intro x
      dsimp only
      rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul,← Nat.card_eq_fintype_card]
      have u := ord_pos x
      have z : 0 < (Nat.card A : ℝ) := by exact_mod_cast Nat.card_pos
      field_simp

theorem prove_claim_8 : claim_8 := by
  intro G _ _ A _
  let _ := Fintype.ofFinite G
  have le : ∀ x ∈ (univ : Finset G),
      ((orderOf (QuotientGroup.mk' A x) * Nat.card A : ℕ):ℝ)⁻¹ ≤ (orderOf x:ℝ)⁻¹ := by
    intro x _
    exact inv_anti₀ (ord_pos x) (by exact_mod_cast quotient_order A x)
  have u := quotient_sum A
  constructor
  · rw [u,mass_eq]
    exact sum_le_sum le
  constructor
  · intro e
    rw [u,mass_eq,sum_eq_sum_iff_of_le le] at e
    have a := e 1 (mem_univ _)
    simp only [map_one,orderOf_one,one_mul,inv_inj,Nat.cast_inj] at a
    exact Subgroup.card_eq_one.mp a
  · intro e
    subst A
    exact mass_equiv QuotientGroup.quotientBot

theorem mass_prod [Fintype G] [Fintype H] :
    mass (G × H) = ∑ x : G × H, (orderOf x:ℝ)⁻¹ ∧
    mass G * mass H = ∑ x : G × H, ((orderOf x.1 * orderOf x.2 : ℕ):ℝ)⁻¹ := by
  refine ⟨mass_eq,?_⟩
  rw [mass_eq,mass_eq,Fintype.sum_mul_sum,Fintype.sum_prod_type]
  simp only [Nat.cast_mul,mul_inv]

theorem prove_claim_9 : claim_9 := by
  intro G H _ _ _ _
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  have le : ∀ x ∈ (univ : Finset (G × H)),
      ((orderOf x.1 * orderOf x.2 : ℕ):ℝ)⁻¹ ≤ (orderOf x:ℝ)⁻¹ := by
    intro x _
    apply inv_anti₀ (ord_pos x)
    rw [Prod.orderOf]
    exact_mod_cast Nat.lcm_le_mul (orderOf_pos _) (orderOf_pos _)
  obtain ⟨m,n⟩ := mass_prod (G:=G) (H:=H)
  rw [m,n]
  refine ⟨sum_le_sum le,Eq.comm.trans ((sum_eq_sum_iff_of_le le).trans ?_)⟩
  constructor
  · intro e
    by_contra h
    obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨a,b⟩ := Nat.dvd_gcd_iff.mp d
    let _ : Fact p.Prime := ⟨pr⟩
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G:=G) p a
    obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' (G:=H) p b
    have f := e (x,y) (mem_univ _)
    simp only [inv_inj,Nat.cast_inj,Prod.orderOf,hx,hy,Nat.lcm_self] at f
    nlinarith [pr.two_le]
  · intro h x _
    have a := Nat.Coprime.of_dvd (orderOf_dvd_natCard x.1) (orderOf_dvd_natCard x.2) h
    rw [Prod.orderOf,a.lcm_eq_mul]

theorem prove_claim_12 : claim_12 := by
  intro n q p h
  have hn := h.1
  have _ : NeZero n := ⟨by omega⟩
  have hn' : (0:ℝ) < n := by positivity
  have hp : (1:ℝ) < p := by exact_mod_cast h.2.1.1.one_lt
  have ho := mass_one_le (G:=Cn n)
  refine ⟨lt_of_lt_of_le ?_ ho,lt_of_lt_of_le ?_ ho⟩
  · rwa [div_lt_iff₀ (by linarith : (0:ℝ)<p),one_mul]
  · rw [div_lt_iff₀ hn',one_mul]
    exact_mod_cast Nat.totient_lt n hn

theorem product_lower {p q : ℕ} (s : Finset ℕ) (h : q-1 ≤ p)
    (hs : ∀ x ∈ s, q ≤ x ∧ x ≤ p) :
    (q-1) * ∏ x ∈ s, x ≤ p * ∏ x ∈ s, (x-1) := by
  induction p generalizing s with
  | zero =>
    rw [Nat.eq_zero_of_le_zero h, zero_mul, zero_mul]
  | succ p ih =>
    by_cases he : s = ∅
    · simpa [he] using h
    by_cases hm : p+1 ∈ s
    · have hi := ih (s.erase (p+1)) (by have := (hs _ hm).1; omega) (by
        intro x hx
        obtain ⟨ne,mem⟩ := mem_erase.mp hx
        obtain ⟨u,v⟩ := hs x mem
        omega)
      rw [← mul_prod_erase _ _ hm,← mul_prod_erase _ (fun x => x-1) hm,
        Nat.add_sub_cancel,mul_left_comm (q-1)]
      exact Nat.mul_le_mul_left _ hi
    · obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr he
      have hf : ∀ x ∈ s, q ≤ x ∧ x ≤ p := by
        intro x hx
        obtain ⟨u,v⟩ := hs x hx
        have e : x ≠ p+1 := by rintro rfl; contradiction
        omega
      exact (ih s (by have := hf z hz; omega) hf).trans
        (Nat.mul_le_mul_right _ (Nat.le_succ p))

theorem prove_claim_13 : claim_13 := by
  intro n q p h
  obtain ⟨hn,⟨pp,d,hi⟩,qp,dq,lo⟩ := h
  have h0 : 0 < (n:ℝ) := by positivity
  have hp : 0 < (p:ℝ) := by exact_mod_cast pp.pos
  have a : q ≤ p := lo p pp d
  have hc := product_lower (q:=q) (p:=p) n.primeFactors (by omega) (by
    intro x hx
    obtain ⟨pr,dx,_⟩ := Nat.mem_primeFactors.mp hx
    exact ⟨lo x pr dx,hi x pr dx⟩)
  have z : 0 < ∏ x ∈ n.primeFactors, x :=
    prod_pos (fun x hx => (Nat.mem_primeFactors.mp hx).1.pos)
  have k : (q-1) * n ≤ n.totient * p := by
    apply le_of_mul_le_mul_right _ z
    rw [mul_right_comm n.totient,Nat.totient_mul_prod_primeFactors,
      mul_assoc, mul_left_comm, mul_right_comm n, mul_assoc n p]
    exact Nat.mul_le_mul_left n hc
  rw [ge_iff_le,div_le_div_iff₀ hp h0,← Nat.cast_one (R:=ℝ),← Nat.cast_sub qp.one_le]
  exact_mod_cast k

theorem prove_claim_14 : claim_14 := by
  intro n q p h
  exact (prove_claim_13 n q p h).trans (prove_claim_12 n q p h).2.le

theorem cyclic_mass_by_order [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n) :
    mass G = ∑ d ∈ n.divisors, (d.totient:ℝ)/d := by
  let _ := Fintype.ofFinite G
  have pos : 0 < n := hn ▸ Nat.card_pos (α:=G)
  have mem : ∀ x ∈ (univ : Finset G), orderOf x ∈ n.divisors := by
    intro x _
    exact Nat.mem_divisors.mpr ⟨hn ▸ orderOf_dvd_natCard x,pos.ne'⟩
  rw [mass_eq,← sum_fiberwise_of_maps_to mem]
  refine sum_congr rfl fun d hd => ?_
  have dvd : d ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card,hn]
    exact (Nat.mem_divisors.mp hd).1
  rw [sum_congr (s₂:={x : G | orderOf x = d}) (g:=fun _ => (d:ℝ)⁻¹) rfl
    (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, IsCyclic.card_orderOf_eq_totient dvd,
    nsmul_eq_mul,div_eq_mul_inv]

theorem cyclic_mass_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : Nat.Coprime a b) :
    mass (Cn (a*b)) = mass (Cn a) * mass (Cn b) := by
  have _ : NeZero a := ⟨ha.ne'⟩
  have _ : NeZero b := ⟨hb.ne'⟩
  have hd : Nat.Coprime (Nat.card (Cn a)) (Nat.card (Cn b)) := by simpa [cn_card] using hc
  have _ : IsCyclic (Cn a × Cn b) :=
    Group.isCyclic_prod_iff.mpr ⟨inferInstance,inferInstance,hd⟩
  have eq : Nat.card (Cn (a*b)) = Nat.card (Cn a × Cn b) := by rw [Nat.card_prod, cn_card, cn_card, cn_card]
  exact (mass_equiv (mulEquivOfCyclicCardEq eq)).trans ((prove_claim_9 _ _).2.mpr hd)

def claim_16 : Prop := ∀ (p a : ℕ), Nat.Prime p →
  mass (Cn (p^a)) = ((p:ℝ)-1)/p * a + 1

theorem prove_claim_16 : claim_16 := by
  intro p a hp
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [cyclic_mass_by_order (cn_card (p^a)),Nat.divisors_prime_pow hp,sum_map,sum_range_succ']
  simp only [Function.Embedding.coeFn_mk,pow_zero,Nat.totient_one,Nat.cast_one,div_one]
  congr 1
  rw [mul_comm,← card_range a, ← nsmul_eq_mul,← sum_const,card_range]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.totient_prime_pow hp (Nat.succ_pos _),Nat.succ_sub_one,Nat.cast_mul,
    Nat.cast_sub hp.one_le,Nat.cast_one,Nat.cast_pow,Nat.cast_pow,pow_succ]
  field_simp

theorem prove_claim_3 : claim_3 := by
  intro n t l odd en
  have hl : 0 < l := odd.pos
  rw [en,cyclic_mass_mul (by positivity) hl ((Nat.coprime_two_left.mpr odd).pow_left _),
    prove_claim_16 2 t Nat.prime_two]
  push_cast
  ring

theorem elementary_mass [Finite G] {p : ℕ} (hp : p.Prime) (h : ∀ x : G, x^p = 1) :
    mass G = 1 + ((Nat.card G:ℝ)-1)/p := by
  have _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite G
  have eq : ∀ x : G, (orderOf x:ℝ)⁻¹ =
      (if x = 1 then 1-(p:ℝ)⁻¹ else 0) + (p:ℝ)⁻¹ := by
    intro x
    split
    · subst x
      simp
    · next e => rw [orderOf_eq_prime (h x) e,zero_add]
  rw [mass_eq]
  simp only [eq,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    nsmul_eq_mul,← Nat.card_eq_fintype_card]
  ring

theorem cn_power (n : ℕ) [NeZero n] (x : Cn n) : x^n = 1 := by
  simpa only [cn_card] using (pow_card_eq_one' (x:=x))

theorem prime_cn_mass {p : ℕ} (hp : p.Prime) :
    mass (Cn p) = 1 + ((p:ℝ)-1)/p := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  rw [elementary_mass hp (cn_power p),cn_card]

theorem mass_extra_prime [Finite G] {p a : ℕ} (hp : p.Prime)
    (h : Nat.card G = p^a) :
    mass (Cn p × G) = (1 + ((p:ℝ)-1)/p) + (p:ℝ)*(mass G - 1) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := Fintype.ofFinite G
  have eq : ∀ x : Cn p, ∀ y : G, (orderOf (x,y):ℝ)⁻¹ =
      (if y = 1 then (orderOf x:ℝ)⁻¹ - 1 else 0) + (orderOf y:ℝ)⁻¹ := by
    intro x y
    split
    · subst y
      simp [Prod.orderOf]
    · next ne =>
      have dv := orderOf_dvd_natCard y
      rw [h] at dv
      obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp dv
      have dp : p ∣ orderOf y := by
        cases k with
        | zero => exact (ne (orderOf_eq_one_iff.mp (by simpa using hk))).elim
        | succ k => rw [hk]; exact dvd_pow_self _ (by omega)
      rw [Prod.orderOf,Nat.lcm_eq_right (dvd_trans (orderOf_dvd_iff_pow_eq_one.mpr (cn_power p x)) dp),
        zero_add]
  rw [← prime_cn_mass hp,mass_eq,mass_eq,mass_eq,Fintype.sum_prod_type]
  simp only [eq,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,← Nat.card_eq_fintype_card,cn_card]
  ring

theorem prime_top {p a : ℕ} (hp : p.Prime) (ha : 0 < a) : greatestFactor (p^a) p := by
  refine ⟨hp,dvd_pow_self _ ha.ne',fun r hr h => Nat.le_of_dvd hp.pos (hr.dvd_of_dvd_pow h)⟩

theorem cn_square_not_cyclic {p : ℕ} (hp : p.Prime) : ¬IsCyclic (Cn p × Cn p) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  intro h
  have a := (Group.isCyclic_prod_iff.mp h).2.2
  rw [cn_card,Nat.coprime_self] at a
  exact hp.ne_one a

theorem cn_square_mass {p : ℕ} (hp : p.Prime) :
    mass (Cn p × Cn p) = 1 + ((p:ℝ)^2-1)/p := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have u : ∀ x : Cn p × Cn p, x^p = 1 := fun x =>
    Prod.ext (cn_power p x.1) (cn_power p x.2)
  rw [elementary_mass hp u,Nat.card_prod,cn_card,Nat.cast_mul,sq]

theorem cn_one_mass : mass (Cn 1) = 1 := by
  simpa using prove_claim_16 2 0 Nat.prime_two

theorem prop_counter :
    mass (Cn 2 × Cn 4) = 7/2 ∧ mass (Cn 8) = 5/2 ∧
      mass (Cn 2 × Cn 4) ≠ (3+(3:ℝ))/2*mass (Cn 1) ∧
      mass (Cn 2 × Cn 4) ≠ (3+(3:ℝ))/(2+3)*mass (Cn 8) := by
  have x := prove_claim_16 2 2 Nat.prime_two
  have y := prove_claim_16 2 3 Nat.prime_two
  norm_num at x y
  have z := mass_extra_prime (G:=Cn 4) (a:=2) Nat.prime_two ((cn_card 4).trans (by decide))
  change mass (Cn 4) = 2 at x
  change mass (Cn 8) = 5/2 at y
  rw [x] at z
  rw [z,y,cn_one_mass]
  norm_num

theorem refute_claim_4 : ¬claim_4 := by
  intro h
  obtain ⟨a,ea,u,_⟩ := h 8 3 1 (by decide) (by decide)
  norm_num at ea
  have e : a = 4 := by exact_mod_cast ea.symm
  subst a
  exact prop_counter.2.2.1 u

theorem refute_claim_5 : ¬claim_5 := by
  intro h
  obtain ⟨G,ig,fg,hg,eq⟩ := h 2 1 1 (by decide) (by decide)
  have _ : IsCyclic G := isCyclic_of_prime_card hg
  have me := mass_equiv (mulEquivOfCyclicCardEq (hg.trans (cn_card 2).symm))
  rw [me,prime_cn_mass Nat.prime_two] at eq
  norm_num at eq

theorem odd_counter :
    mass (Cn 3 × Cn 3 × Cn 3) = 29/3 ∧ mass (Cn 27) = 3 := by
  have u : ∀ x : Cn 3 × Cn 3 × Cn 3, x^3 = 1 := fun x =>
    Prod.ext (cn_power 3 x.1) (Prod.ext (cn_power 3 x.2.1) (cn_power 3 x.2.2))
  have h := prove_claim_16 3 3 Nat.prime_three
  norm_num at h
  change mass (Cn 27) = 3 at h
  rw [elementary_mass Nat.prime_three u,Nat.card_prod,Nat.card_prod,cn_card,h]
  norm_num

theorem refute_claim_6 : ¬claim_6 := by
  intro h
  have ne : ¬IsCyclic (Cn 3 × Cn 3 × Cn 3) :=
    fun hi => cn_square_not_cyclic Nat.prime_three (Group.isCyclic_prod_iff.mp hi).2.1
  have k := h _ 27 3 (by rw [Nat.card_prod,Nat.card_prod,cn_card]) ne
    (by decide) (prime_top (a:=3) Nat.prime_three (by decide))
  rw [odd_counter.1,odd_counter.2] at k
  norm_num at k

theorem refute_claim_11 : ¬claim_11 := by
  intro h
  have p : extremeFactors 2 2 2 :=
    ⟨by decide,prime_top (a:=1) Nat.prime_two (by decide),Nat.prime_two,dvd_refl _,
      fun _ hr _ => hr.two_le⟩
  have k := h 2 2 2 1 1 p (by decide) (by decide)
  rw [prime_cn_mass Nat.prime_two] at k
  norm_num at k
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem refute_claim_15 : ¬claim_15 := by
  intro h
  have k := (h _ 4 2 1 2 (by rw [Nat.card_prod,cn_card]) (cn_square_not_cyclic Nat.prime_two)
    (by decide) (by decide) (prime_top (a:=2) Nat.prime_two (by decide))).1
  have e := prove_claim_16 2 2 Nat.prime_two
  norm_num at e
  change mass (Cn 4) = 2 at e
  rw [e,cn_square_mass Nat.prime_two] at k
  norm_num at k

theorem hom_size [Finite G] (f : G →* H) :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  exact f.ker.card_eq_card_quotient_mul_card_subgroup

theorem hom_mass [Finite G] (f : G →* H) :
    (Nat.card f.ker:ℝ) * mass f.range = ∑ᶠ x : G, (orderOf (f x):ℝ)⁻¹ := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite f.ker
  let _ := Fintype.ofFinite f.range
  let _ := Fintype.ofFinite (G ⧸ f.ker)
  let e : G ≃ (G ⧸ f.ker) × f.ker := Subgroup.groupEquivQuotientProdSubgroup
  let r := QuotientGroup.quotientKerEquivRange f
  have pe : ∀ x : G, (r (e x).1).val = f x := fun _ => rfl
  rw [finsum_eq_sum_of_fintype,← mass_equiv r,mass_eq]
  symm
  calc
    _ = ∑ x : (G ⧸ f.ker) × f.ker, (orderOf x.1:ℝ)⁻¹ := by
      refine Fintype.sum_equiv e _ _ fun x => ?_
      have u := orderOf_injective f.range.subtype f.range.subtype_injective (r (e x).1)
      rw [← pe x,← Subgroup.subtype_apply,u,r.orderOf_eq]
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      simp [← Nat.card_eq_fintype_card]

abbrev powEnd (P : Type) [CommGroup P] (p : ℕ) : P →* P := powMonoidHom p

theorem small_kernel (P : Type) [CommGroup P] [Finite P] (p : ℕ)
    (h : Nat.card (powEnd P p).ker ≤ p) (i : ℕ) :
    Nat.card (powEnd P (p^i)).ker ≤ p^i := by
  induction i with
  | zero =>
    have e : (powEnd P (p^0)).ker = ⊥ := by ext; simp [powEnd,MonoidHom.mem_ker]
    rw [e,Subgroup.card_bot]
    simp
  | succ i ih =>
    let S := (powEnd P (p^(i+1))).ker
    let f := (powEnd P p).comp S.subtype
    have kr : Nat.card f.ker ≤ Nat.card (powEnd P p).ker := by
      refine Nat.card_le_card_of_injective (fun x => ⟨x.val.val,x.property⟩) ?_
      exact fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun u : (powEnd P p).ker => u.val) e))
    have r : f.range ≤ (powEnd P (p^i)).ker := by
      rintro _ ⟨x,rfl⟩
      change (x.val^p)^(p^i) = 1
      rw [← pow_mul,← pow_succ']
      exact x.property
    change Nat.card S ≤ _
    rw [hom_size f,pow_succ]
    exact Nat.mul_le_mul ((Subgroup.card_le_of_le r).trans ih) (kr.trans h)

theorem big_kernel (P : Type) [CommGroup P] [Finite P] {a p : ℕ} (hp : p.Prime)
    (hn : Nat.card P = p^a) (nc : ¬IsCyclic P) :
    p < Nat.card (powEnd P p).ker := by
  have _ : Fact p.Prime := ⟨hp⟩
  by_contra! h
  apply nc
  cases a with
  | zero =>
    rw [pow_zero] at hn
    exact isCyclic_of_orderOf_eq_card 1 ((orderOf_one (G:=P)).trans hn.symm)
  | succ a =>
    have e : ∃ x : P, x^(p^a) ≠ 1 := by
      by_contra! hem
      have eq : (powEnd P (p^a)).ker = ⊤ := (Subgroup.eq_top_iff' _).mpr hem
      have l := small_kernel P p h a
      rw [eq,Subgroup.card_top,hn] at l
      exact (Nat.not_succ_le_self a) ((Nat.pow_le_pow_iff_right hp.one_lt).mp l)
    obtain ⟨x,hx⟩ := e
    apply isCyclic_of_orderOf_eq_card x
    rw [hn]
    exact orderOf_eq_prime_pow hx (by rw [← hn]; exact pow_card_eq_one')

theorem power_mass (P : Type) [CommGroup P] [Finite P] {p a : ℕ} (hp : p.Prime)
    (hn : Nat.card P = p^a) :
    (p:ℝ)*mass P = (p:ℝ) - 1 + (Nat.card (powEnd P p).ker:ℝ)*mass (powEnd P p).range := by
  let _ := Fintype.ofFinite P
  have eq : ∀ x : P, (p:ℝ) * (orderOf x:ℝ)⁻¹ =
      (if x = 1 then (p:ℝ)-1 else 0) + (orderOf (powEnd P p x):ℝ)⁻¹ := by
    intro x
    split
    · subst x
      simp
    · next ne =>
      have dv := orderOf_dvd_natCard x
      rw [hn] at dv
      obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp dv
      have dp : p ∣ orderOf x := by
        cases k with
        | zero => exact (ne (orderOf_eq_one_iff.mp (by simpa using hk))).elim
        | succ k => rw [hk]; exact dvd_pow_self _ (by omega)
      change _ = 0 + (orderOf (x^p):ℝ)⁻¹
      rw [orderOf_pow,Nat.gcd_eq_right dp,Nat.cast_div dp (by exact_mod_cast hp.ne_zero : (p:ℝ)≠0),zero_add,inv_div]
      exact (div_eq_mul_inv _ _).symm
  rw [hom_mass,mass_eq,Finset.mul_sum,finsum_eq_sum_of_fintype]
  simp only [eq,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem power_linear {p : ℕ} (hp : p.Prime) (b : ℕ) :
    1 + (b:ℝ)*((p:ℝ)-1) ≤ (p:ℝ)^b := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ p by linarith),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (sq_nonneg ((p:ℝ)-1))]

noncomputable def extremum (p a : ℕ) : ℝ :=
  1 + ((p:ℝ)-1)/p + ((a:ℝ)-1)*((p:ℝ)-1)

theorem kernel_ineq {p : ℕ} (hp : p.Prime) (j c : ℕ) :
    (p:ℝ)*extremum p (c+(j+2)) ≤
    (p:ℝ)-1+(p:ℝ)^(j+2)*(((p:ℝ)-1)/p*c+1) := by
  have gt : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have pos : (0:ℝ) < p := by linarith
  have hi := power_linear hp j
  have hpj : 1 ≤ (p:ℝ)^j := one_le_pow₀ gt.le
  have mc := mul_le_mul_of_nonneg_right hpj (show 0 ≤ (p:ℝ)*c*(p-1) by
    exact mul_nonneg (by positivity) (by linarith))
  have mj := mul_le_mul_of_nonneg_right hi (sq_nonneg (p:ℝ))
  calc
    _ = (p:ℝ)-1+p^2 + p*(j:ℝ)*(p-1) + p*(c:ℝ)*(p-1) := by
      unfold extremum
      push_cast
      field_simp
      ring
    _ ≤ (p:ℝ)-1+(p:ℝ)^j*p^2 + (p:ℝ)^j*(p*c*(p-1)) := by
      have h := mul_nonneg (show 0 ≤ (p:ℝ)*j by positivity) (sq_nonneg ((p:ℝ)-1))
      linarith
    _ = _ := by rw [pow_add]; field_simp; ring

theorem high_primary (base : claim_1) (P : Type) [CommGroup P] [Finite P] {a p : ℕ}
    (hp : p.Prime) (hn : Nat.card P = p^a) (nc : ¬IsCyclic P) :
    2 ≤ a ∧ extremum p a ≤ mass P := by
  let f := powEnd P p
  have dk := f.ker.card_subgroup_dvd_card
  rw [hn] at dk
  obtain ⟨b,ba,hb⟩ := (Nat.dvd_prime_pow hp).mp dk
  have hg := big_kernel P hp hn nc
  change p < Nat.card f.ker at hg
  rw [hb] at hg
  have hb2 : 2 ≤ b := by
    by_contra! e
    have l := Nat.pow_le_pow_right hp.pos (show b ≤ 1 by omega)
    rw [pow_one] at l
    exact hg.not_ge l
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hb2
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le ba
  rw [add_comm] at hj hc
  have hr : Nat.card f.range = p^c := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card f.ker from Nat.card_pos)
    rw [← hom_size,hn,hc,pow_add,hb]
  have he := (base f.range _ hr).1
  rw [prove_claim_16 p c hp] at he
  refine ⟨by omega,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ) by exact_mod_cast hp.pos)
  rw [power_mass P hp hn,hc]
  change _ ≤ (p:ℝ) - 1 + (Nat.card f.ker:ℝ)*mass f.range
  rw [hb,hj,Nat.cast_pow]
  exact (kernel_ineq hp j c).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity)))

theorem abelian_complement (P : Type) [CommGroup P] [Finite P] (N K : Subgroup P)
    (h : N.IsComplement' K) : mass P = mass (N × K) := by
  let f : N × K →* P := {
    toFun := fun x => x.1.val*x.2.val
    map_one' := by simp
    map_mul' := fun x y => by simp; ac_rfl }
  exact (mass_equiv (MulEquiv.ofBijective f h)).symm

theorem primary_ratio {p a t : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (ht : p = 2 → a = t) :
    (3+(t:ℝ))/(2+t) * mass (Cn (p^a)) ≤ extremum p a ∧
    (t ≠ 2 → (3+(t:ℝ))/(2+t) * mass (Cn (p^a)) < extremum p a) := by
  rw [prove_claim_16 p a hp]
  unfold extremum
  by_cases h : p = 2
  · specialize ht h
    subst a
    subst p
    push_cast
    constructor
    · field_simp
      have : (2:ℝ) ≤ t := by exact_mod_cast ha
      nlinarith
    · intro nt
      have : (2:ℝ) < t := by exact_mod_cast (show 2 < t by omega)
      field_simp
      nlinarith
  have hp3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have ha2 : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hp0 : (0:ℝ) < p := by linarith
  have b : (0:ℝ) ≤ ((p:ℝ)-1)/p*a + 1 :=
    add_nonneg (mul_nonneg (div_nonneg (by linarith) hp0.le) (by positivity)) zero_le_one
  have u : (3+(t:ℝ))/(2+t) ≤ 3/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α:=ℝ) t]
  suffices w : 3/2 * (((p:ℝ)-1)/p*a + 1) < 1 + ((p:ℝ)-1)/p + ((a:ℝ)-1)*((p:ℝ)-1) from
    ⟨(mul_le_mul_of_nonneg_right u b).trans w.le, fun _ => (mul_le_mul_of_nonneg_right u b).trans_lt w⟩
  have e : 0 ≤ 2*(p:ℝ)*((a:ℝ)-1)-3*a := by nlinarith
  have y := mul_nonneg e (show 0 ≤ (p:ℝ)-1 by linarith)
  field_simp
  linarith

theorem noncyclic_primary_factor (P : Type) [CommGroup P] [Finite P] (h : ¬IsCyclic P) :
    ∃ (p : ℕ), p.Prime ∧ ∃ (S : Sylow p P), ¬IsCyclic S := by
  by_contra! hc
  apply h
  have _ : IsZGroup P := (isZGroup_iff P).mpr hc
  infer_instance

theorem sharp_minimum (base : claim_1) :
    ∀ (G : Type) [CommGroup G] [Finite G] (n t l : ℕ), Nat.card G = n →
    ¬IsCyclic G → n = 2^t*l → Nat.Coprime 2 l →
    (3+(t:ℝ))/(2+t)*mass (Cn n) ≤ mass G ∧
    (t ≠ 2 → (3+(t:ℝ))/(2+t)*mass (Cn n) < mass G) := by
  intro G _ _ n t l hn nc hl cop
  obtain ⟨p,hp,S,ns⟩ := noncyclic_primary_factor G nc
  have _ : Fact p.Prime := ⟨hp⟩
  let a := (Nat.card G).factorization p
  let P := S.toSubgroup
  have hP : Nat.card P = p^a := S.card_eq_multiplicity
  have cp : Nat.Coprime (Nat.card P) P.index := by
    rw [hP]
    exact (hp.coprime_iff_not_dvd.mpr S.not_dvd_index).pow_left a
  obtain ⟨K,hK⟩ := Subgroup.exists_right_complement'_of_coprime cp
  rw [hK.symm.index_eq_card] at cp
  have split := hK.card_mul_card.trans hn
  have t2 : p = 2 → a = t := by
    intro he
    have nz : l ≠ 0 := by
      rintro rfl
      simp at cop
    unfold a
    rw [he,hn,hl,Nat.factorization_mul (by positivity) nz,Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp cop),add_zero]
  obtain ⟨ha,hlo⟩ := high_primary base P hp hP ns
  have hP' := (primary_ratio hp ha t2).1.trans hlo
  have hK' := (base K _ rfl).1
  rw [← hP] at hP'
  have _ : NeZero (Nat.card K) := ⟨Nat.card_pos.ne'⟩
  rw [abelian_complement G P K hK,(prove_claim_9 P K).2.mpr cp,← split,
    cyclic_mass_mul Nat.card_pos Nat.card_pos cp,← mul_assoc]
  refine ⟨mul_le_mul hP' hK' (zero_le_one.trans mass_one_le) (zero_le_one.trans mass_one_le),?_⟩
  intro nt
  have lt := ((primary_ratio hp ha t2).2 nt).trans_le hlo
  rw [← hP] at lt
  exact (mul_lt_mul_of_pos_right lt (zero_lt_one.trans_le mass_one_le)).trans_le
    (mul_le_mul_of_nonneg_left hK' (zero_le_one.trans mass_one_le))

noncomputable def rootCount (P : Type) [Group P] (d : ℕ) := Nat.card {x : P // x^d = 1}

theorem count_roots [Fintype G] [DecidableEq G] (d : ℕ) :
    rootCount G d = #{x : G | x^d = 1} := by
  unfold rootCount
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem count_positive [Finite G] (d : ℕ) : 0 < rootCount G d := by
  have _ : Nonempty {x : G // x^d = 1} := ⟨1, one_pow d⟩
  exact Nat.card_pos

theorem reduce_roots [Finite G] (d : ℕ) :
    rootCount G (Nat.gcd d (Nat.card G)) = rootCount G d := by
  let _ := Fintype.ofFinite G
  rw [count_roots,count_roots]
  congr 1
  ext x
  simp only [mem_filter,← orderOf_dvd_iff_pow_eq_one,Nat.dvd_gcd_iff,
    orderOf_dvd_natCard,and_true]

theorem transform_point [Finite G] {n : ℕ} (hn : Nat.card G = n) (x : G) :
    (n:ℝ) * (orderOf x:ℝ)⁻¹ =
      ∑ d ∈ n.divisors, if x^(n/d) = 1 then (d.totient:ℝ) else 0 := by
  have pos : 0 < n := hn ▸ Nat.card_pos (α:=G)
  have dv : orderOf x ∣ n := hn ▸ orderOf_dvd_natCard x
  have nz : 0 < n / orderOf x := Nat.div_pos (Nat.le_of_dvd pos dv) (orderOf_pos _)
  have eq : {d ∈ n.divisors | x^(n/d) = 1} = (n / orderOf x).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,← orderOf_dvd_iff_pow_eq_one]
    constructor
    · rintro ⟨⟨a,_⟩,b⟩
      rw [Nat.dvd_div_iff_mul_dvd a,mul_comm] at b
      exact ⟨(Nat.dvd_div_iff_mul_dvd dv).mpr b,nz.ne'⟩
    · rintro ⟨a,_⟩
      have dd := dvd_trans a (Nat.div_dvd_of_dvd dv)
      rw [Nat.dvd_div_iff_mul_dvd dv,mul_comm] at a
      exact ⟨⟨dd,pos.ne'⟩,(Nat.dvd_div_iff_mul_dvd dd).mpr a⟩
  rw [← sum_filter,eq,← Nat.cast_sum,Nat.sum_totient,Nat.cast_div dv (ord_pos x).ne',
    div_eq_mul_inv]

theorem mass_transform [Finite G] {n : ℕ} (hn : Nat.card G = n) :
    (n:ℝ)*mass G = ∑ d ∈ n.divisors, (d.totient:ℝ) * (rootCount G (n/d):ℝ) := by
  let _ := Fintype.ofFinite G
  rw [mass_eq,Finset.mul_sum]
  simp only [transform_point hn]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter,sum_const,count_roots,nsmul_eq_mul,mul_comm]

def divisibility (P : Type) [Group P] : Prop :=
  ∀ d : ℕ, d ∣ Nat.card P → d ∣ rootCount P d

theorem cyclic_roots_up [Finite G] [IsCyclic G] {d : ℕ} (hd : 0 < d) :
    rootCount G d ≤ d := by
  let _ := Fintype.ofFinite G
  rw [count_roots]
  exact IsCyclic.card_pow_eq_one_le (α:=G) hd

theorem cyclic_lower [Finite G] (h : divisibility G) {n : ℕ} (hn : Nat.card G = n) :
    mass (Cn n) ≤ mass G ∧ (mass G = mass (Cn n) ↔ Nonempty (G ≃* Cn n)) := by
  let _ := Fintype.ofFinite G
  have hn0 : 0 < n := hn ▸ Nat.card_pos (α:=G)
  have _ : NeZero n := ⟨hn0.ne'⟩
  have le : ∀ d ∈ n.divisors,
      (d.totient:ℝ) * (rootCount (Cn n) (n/d):ℝ) ≤
      (d.totient:ℝ) * (rootCount G (n/d):ℝ) := by
    intro d hd
    have a := (Nat.mem_divisors.mp hd).1
    have pos := Nat.div_pos (Nat.le_of_dvd hn0 a) (Nat.pos_of_dvd_of_pos a hn0)
    have up : rootCount (Cn n) (n/d) ≤ n/d := by
      exact cyclic_roots_up pos
    have lo : n/d ≤ rootCount G (n/d) :=
      Nat.le_of_dvd (count_positive _) (h _ (hn.symm ▸ Nat.div_dvd_of_dvd a))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast up.trans lo) (by positivity)
  have pos : (0:ℝ) < n := by positivity
  refine ⟨?_,?_⟩
  · apply le_of_mul_le_mul_left _ pos
    rw [mass_transform hn,mass_transform (cn_card n)]
    exact sum_le_sum le
  constructor
  · intro e
    have u := congrArg (fun k : ℝ => (n:ℝ)*k) e.symm
    rw [mass_transform hn,mass_transform (cn_card n),sum_eq_sum_iff_of_le le] at u
    have eq : ∀ d, d ∣ n → rootCount G d = rootCount (Cn n) d := by
      intro d hd
      have d' : n/d ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,hn0.ne'⟩
      have z := u (n/d) d'
      rw [Nat.div_div_self hd hn0.ne'] at z
      have nz : (0:ℝ) < (n/d).totient := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) hn0)
      exact Nat.cast_injective (mul_left_cancel₀ nz.ne' z.symm)
    have _ : IsCyclic G := by
      let _ : DecidableEq G := Classical.typeDecidableEq G
      apply isCyclic_of_card_pow_eq_one_le
      intro d hd
      rw [← count_roots,← reduce_roots,hn,eq _ (Nat.gcd_dvd_right _ _)]
      exact (cyclic_roots_up (G:=Cn n) (Nat.gcd_pos_of_pos_left n hd)).trans
        (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _))
    exact ⟨mulEquivOfCyclicCardEq (hn.trans (cn_card n).symm)⟩
  · rintro ⟨e⟩
    exact mass_equiv e

abbrev cent (x : G) := Subgroup.centralizer ({x} : Set G)

theorem subgroup_roots [Fintype G] (S : Subgroup G) (d : ℕ) :
    rootCount S d = #{y : G | y ∈ S ∧ y^d = 1} := by
  let _ := Fintype.ofFinite S
  rw [count_roots]
  refine card_bij (fun x _ => x.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,x.property,congrArg Subtype.val (mem_filter.mp hx).2⟩
  · intro y hy
    obtain ⟨_,u,v⟩ := mem_filter.mp hy
    exact ⟨⟨y,u⟩,mem_filter.mpr ⟨mem_univ _,Subtype.ext v⟩,rfl⟩

theorem multiple_power {x : G} {m d : ℕ} (hx : x^m=1) (h : m ∣ d) : x^d=1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr hx).trans h)

theorem decompose_roots [Fintype G] {m r : ℕ} (h : m.Coprime r) :
    rootCount G (m*r) = ∑ x : G with x^m=1, rootCount (cent x) r := by
  obtain ⟨i,a,b⟩ := Nat.chineseRemainder h 1 0
  obtain ⟨j,c,d⟩ := Nat.chineseRemainder h 0 1
  have tt : i+j ≡ 1 [MOD m*r] :=
    (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨by simpa using a.add c,by simpa using b.add d⟩
  rw [count_roots]
  simp_rw [subgroup_roots,Subgroup.mem_centralizer_singleton_iff]
  rw [← card_sigma]
  refine card_bij' (fun x _ => ⟨x^i,x^j⟩) (fun z _ => z.1*z.2) ?_ ?_ ?_ ?_
  · intro x hx
    have e := (mem_filter.mp hx).2
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
      mem_filter.mpr ⟨mem_univ _,(Commute.refl x).pow_pow _ _,?_⟩⟩
    · rw [← pow_mul,mul_comm i m]
      exact multiple_power e (mul_dvd_mul_left _ (Nat.modEq_zero_iff_dvd.mp b))
    · rw [← pow_mul]
      exact multiple_power e (mul_dvd_mul_right (Nat.modEq_zero_iff_dvd.mp c) r)
  · rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy⟩ := mem_sigma.mp hz
    obtain ⟨_,com,ey⟩ := mem_filter.mp hy
    have ex := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [com.symm.mul_pow, multiple_power ex (dvd_mul_right m r),
      multiple_power ey (dvd_mul_left r m),mul_one]
  · intro x hx
    rw [← pow_add,pow_eq_pow_of_modEq tt (mem_filter.mp hx).2,pow_one]
  · rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy⟩ := mem_sigma.mp hz
    obtain ⟨_,com,ey⟩ := mem_filter.mp hy
    have ex := (mem_filter.mp hx).2
    simp only [com.symm.mul_pow,pow_eq_pow_of_modEq a ex,pow_eq_pow_of_modEq b ey,
      pow_eq_pow_of_modEq c ex,pow_eq_pow_of_modEq d ey,pow_one,pow_zero,one_mul,mul_one]

noncomputable def layer [Fintype G] (n : ℕ) : Finset G :=
  univ.filter (fun x : G => orderOf x = n)

theorem layer_mem [Fintype G] {x : G} {n : ℕ} :
    x ∈ layer n ↔ orderOf x = n := by simp [layer]

theorem count_jump [Fintype G] {p r : ℕ} (hp : p.Prime) (h : p.Coprime r) (a : ℕ) :
    rootCount G (p^(a+1)*r) = rootCount G (p^a*r) +
      ∑ x ∈ layer (G:=G) (p^(a+1)), rootCount (cent x) r := by
  have _ : Fact p.Prime := ⟨hp⟩
  rw [decompose_roots (h.pow_left _),decompose_roots (h.pow_left _)]
  let s : Finset G := {x : G | x^(p^(a+1)) = 1}
  have h1 : {x ∈ s | x^(p^a) = 1} = univ.filter (fun x : G => x^(p^a) = 1) := by
    ext x
    simp only [s,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    intro h
    rw [pow_succ,pow_mul,h,one_pow]
  have h2 : {x ∈ s | ¬x^(p^a) = 1} = layer (p^(a+1)) := by
    ext x
    simp only [s,mem_filter,mem_univ,true_and,layer_mem]
    refine ⟨fun k => orderOf_eq_prime_pow k.2 k.1,?_⟩
    intro k
    rw [← orderOf_dvd_iff_pow_eq_one,← orderOf_dvd_iff_pow_eq_one,k]
    exact ⟨dvd_rfl,fun dv => (Nat.not_succ_le_self a)
      ((Nat.pow_le_pow_iff_right hp.one_lt).mp (Nat.le_of_dvd (pow_pos hp.pos a) dv))⟩
  rw [← h1,← h2]
  exact (sum_filter_add_sum_filter_not s (fun x => x^(p^a)=1) _).symm

theorem partition_dvd {α β : Type} [DecidableEq β] (s : Finset α) (f : α → β) (w : α → ℕ) (d : ℕ)
    (hw : ∀ x ∈ s, ∀ y ∈ s, f y = f x → w y = w x)
    (hc : ∀ x ∈ s, d ∣ #{y ∈ s | f y = f x} * w x) :
    d ∣ ∑ y ∈ s, w y := by
  have hi : ∀ y ∈ s, f y ∈ s.image f := fun _ h => mem_image_of_mem f h
  rw [← sum_fiberwise_of_maps_to hi]
  refine dvd_sum ?_
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  have e : ∀ y ∈ s.filter (fun y => f y = f x), w y = w x := by
    intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    exact hw x hx y a b
  rw [sum_congr rfl e,sum_const,smul_eq_mul]
  exact hc x hx

theorem cent_le_zp {x y : G} (h : Subgroup.zpowers y ≤ Subgroup.zpowers x) :
    cent x ≤ cent y := by
  intro z hz
  have hc : x ∈ cent z :=
    Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_singleton_iff.mp hz).symm
  have hy := Subgroup.zpowers_le.mp (h.trans (Subgroup.zpowers_le.mpr hc))
  exact Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_singleton_iff.mp hy).symm

theorem generators_count [Fintype G] {n : ℕ} (x : G) (h : orderOf x = n) :
    #{y ∈ layer n | Subgroup.zpowers y = Subgroup.zpowers x} = n.totient := by
  have eq : Fintype.card (Subgroup.zpowers x) = n := Fintype.card_zpowers.trans h
  have e := IsCyclic.card_orderOf_eq_totient (α:=Subgroup.zpowers x) (d:=n) (dvd_of_eq eq.symm)
  rw [← e]
  symm
  refine card_bij (fun y _ => y.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
  · intro y hy
    have z : orderOf y.val = n :=
      (orderOf_injective (Subgroup.zpowers x).subtype
        (Subgroup.zpowers x).subtype_injective y).trans (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨layer_mem.mpr z,Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr y.property) ?_⟩
    rw [Nat.card_zpowers,Nat.card_zpowers,z,h]
  · intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    let z : Subgroup.zpowers x := ⟨y,Subgroup.zpowers_le.mp b.le⟩
    refine ⟨z,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    rw [← orderOf_injective (Subgroup.zpowers x).subtype (Subgroup.zpowers x).subtype_injective z]
    exact layer_mem.mp a

theorem p_part_jump [Fintype G] {p : ℕ} (hp : p.Prime) (a r : ℕ) :
    p^a ∣ ∑ x ∈ layer (G:=G) (p^(a+1)), rootCount (cent x) r := by
  apply partition_dvd _ Subgroup.zpowers
  · intro x _ y _ h
    rw [show cent y = cent x from le_antisymm (cent_le_zp h.ge) (cent_le_zp h.le)]
  · intro x hx
    rw [generators_count x (layer_mem.mp hx),Nat.totient_prime_pow hp (by omega),
      Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem conjugate_orders {x y : G} (h : ConjClasses.mk x = ConjClasses.mk y) :
    orderOf x = orderOf y := by
  obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  rw [← hg,← MulAut.conj_apply,(MulAut.conj g).orderOf_eq]

theorem central_weight [Fintype G] {x y : G} (h : ConjClasses.mk x = ConjClasses.mk y)
    (r : ℕ) : rootCount (cent x) r = rootCount (cent y) r := by
  obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  let e := MulAut.conj g
  have he : e x = y := hg
  rw [subgroup_roots,subgroup_roots,← he]
  simp_rw [Subgroup.mem_centralizer_singleton_iff]
  refine card_bij' (fun z _ => e z) (fun z _ => e.symm z) ?_ ?_
    (fun z _ => e.symm_apply_apply z) (fun z _ => e.apply_symm_apply z)
  · intro z hz
    obtain ⟨_,c,u⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _,c.map e,by rw [← map_pow,u,map_one]⟩
  · intro z hz
    obtain ⟨_,c,u⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _,by simpa using c.map e.symm,
      by rw [← map_pow,u,map_one]⟩

theorem orbit_count [Fintype G] {n : ℕ} (x : G) (hx : x ∈ layer n) :
    #{y ∈ layer n | ConjClasses.mk y = ConjClasses.mk x} = (cent x).index := by
  have e : {y ∈ layer (G:=G) n | ConjClasses.mk y = ConjClasses.mk x} =
      univ.filter (fun y => y ∈ (ConjClasses.mk x).carrier) := by
    ext y
    simp only [mem_filter,mem_univ,true_and,ConjClasses.mem_carrier_iff_mk_eq,
      and_iff_right_iff_imp]
    exact fun h => layer_mem.mpr ((conjugate_orders h).trans (layer_mem.mp hx))
  rw [e,← Fintype.card_subtype,ConjClasses.card_carrier,Subgroup.index_eq_card_div,
    ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    ← Subgroup.nat_card_centralizer_nat_card_stabilizer]

theorem subgroup_power (N : Subgroup G) [Finite N] {x : G} (hx : x ∈ N) :
    x^(Nat.card N) = 1 := congrArg Subtype.val (pow_card_eq_one' (x:=(⟨x,hx⟩ : N)))

theorem central_lift [Finite G] (N : Subgroup G) [N.Normal] (hc : N ≤ Subgroup.center G)
    {r : ℕ} (co : r.Coprime (Nat.card N)) :
    rootCount G r = rootCount (G ⧸ N) r := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (G ⧸ N)
  let e := QuotientGroup.mk' N
  rw [count_roots,count_roots]
  refine card_bij (fun z _ => e z) ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,by rw [← map_pow,(mem_filter.mp hz).2,map_one]⟩
  · intro x hx y hy eq
    have z : x/y ∈ N := QuotientGroup.eq_iff_div_mem.mp eq
    have com : Commute (x/y) y := Commute.symm (Subgroup.mem_center_iff.mp (hc z) y)
    have q := com.mul_pow r
    rw [div_mul_cancel,(mem_filter.mp hx).2,(mem_filter.mp hy).2,mul_one] at q
    have d := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr q.symm)
      (orderOf_dvd_iff_pow_eq_one.mpr (subgroup_power N z))
    rw [co.gcd_eq_one] at d
    exact div_eq_one.mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one d))
  · intro z hz
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N z
    have e0 : (e x)^r = 1 := (mem_filter.mp hz).2
    have z0 : x^r ∈ N := (QuotientGroup.eq_one_iff _).mp
      (show e (x^r) = 1 by rw [map_pow,e0])
    obtain ⟨i,a,b⟩ := Nat.chineseRemainder co 1 0
    refine ⟨x^i,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [← pow_mul,mul_comm,pow_mul]
      exact multiple_power (subgroup_power N z0) (Nat.modEq_zero_iff_dvd.mp b)
    · change e (x^i) = e x
      rw [map_pow,pow_eq_pow_of_modEq a e0,pow_one]

theorem proper_size [Finite G] {S : Subgroup G} (h : S ≠ ⊤) :
    Nat.card S < Nat.card G := by
  by_contra! hh
  exact h (Subgroup.eq_of_le_of_card_ge le_top ((Subgroup.card_top (G:=G)).le.trans hh))

def RootBelow (n : ℕ) : Prop :=
  ∀ (P : Type) [Group P] [Finite P], Nat.card P < n → divisibility P

theorem roots_central_case [Fintype G] (ih : RootBelow (Nat.card G))
    {m r : ℕ} (hm : 1 < m) (co : m.Coprime r) (rd : r ∣ Nat.card G)
    {x : G} (hx : orderOf x = m) (top : cent x = ⊤) :
    r ∣ rootCount (cent x) r := by
  let N := Subgroup.zpowers x
  have hN : Nat.card N = m := (Nat.card_zpowers x).trans hx
  have ct : N ≤ Subgroup.center G :=
    Subgroup.zpowers_le.mpr
      ((Subgroup.centralizer_eq_top_iff_subset.mp top) (Set.mem_singleton x))
  have _ := Subgroup.normal_of_le_center ct
  have co' : r.Coprime (Nat.card N) := hN.symm ▸ co.symm
  have eq := N.card_eq_card_quotient_mul_card_subgroup
  have hlt : Nat.card (G ⧸ N) < Nat.card G := by
    rw [eq,hN]
    exact lt_mul_of_one_lt_right Nat.card_pos hm
  have hi := ih (G ⧸ N) hlt r (co'.dvd_of_dvd_mul_right (eq ▸ rd))
  rw [← central_lift N ct co'] at hi
  rw [subgroup_roots,top]
  rw [count_roots] at hi
  simpa only [Subgroup.mem_top,true_and] using hi

theorem nonp_part_jump [Fintype G] (ih : RootBelow (Nat.card G))
    {m r : ℕ} (hm : 1 < m) (co : m.Coprime r) (rd : r ∣ Nat.card G) :
    r ∣ ∑ x ∈ layer (G:=G) m, rootCount (cent x) r := by
  apply partition_dvd _ ConjClasses.mk
  · intro x _ y _ h
    exact central_weight h r
  · intro x hx
    rw [orbit_count x hx]
    by_cases top : cent x = ⊤
    · exact dvd_mul_of_dvd_right (roots_central_case ih hm co rd (layer_mem.mp hx) top) _
    have e := ih (cent x) (proper_size top) _ (Nat.gcd_dvd_right r (Nat.card (cent x)))
    rw [reduce_roots] at e
    apply dvd_trans _ (mul_dvd_mul_left (cent x).index e)
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) (by rwa [Subgroup.index_mul_card])

theorem step_divides [Fintype G] (ih : RootBelow (Nat.card G)) {p d : ℕ} (hp : p.Prime)
    (hd : d ∣ Nat.card G) (hi : p*d ∣ rootCount G (p*d)) : d ∣ rootCount G d := by
  have hd0 := Nat.pos_of_dvd_of_pos hd Nat.card_pos
  obtain ⟨a,r,nr,ed⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd0.ne' p hp.ne_one
  have co := hp.coprime_iff_not_dvd.mpr nr
  have rd : r ∣ Nat.card G := dvd_trans (by rw [ed]; exact dvd_mul_left _ _) hd
  have u : d ∣ rootCount G (p*d) := (dvd_mul_left _ _).trans hi
  rw [ed,← mul_assoc,← pow_succ',count_jump hp co] at u
  rw [ed]
  exact (Nat.dvd_add_iff_left ((co.pow_left a).mul_dvd_of_dvd_of_dvd
    (p_part_jump hp a r) (nonp_part_jump ih (Nat.one_lt_pow (by omega) hp.one_lt)
    (co.pow_left (a+1)) rd))).mpr u

theorem all_divisors [Finite G] (ih : RootBelow (Nat.card G)) : divisibility G := by
  let _ := Fintype.ofFinite G
  intro d hd
  have hn : 0 < Nat.card G := Nat.card_pos
  induction e : Nat.card G - d using Nat.strong_induction_on generalizing d with
  | ind k step =>
    by_cases h : Nat.card G / d = 1
    · have a := Nat.mul_div_cancel' hd
      rw [h,mul_one] at a
      subst d
      rw [count_roots]
      simp [Nat.card_eq_fintype_card]
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd h
    have mx : p*d ∣ Nat.card G := by rwa [Nat.dvd_div_iff_mul_dvd hd,mul_comm] at dv
    have gt : d < p*d := by
      have := Nat.pos_of_dvd_of_pos hd hn
      nlinarith [hp.one_lt]
    apply step_divides ih hp hd
    apply step _ _ _ mx rfl
    have := Nat.le_of_dvd hn mx
    omega

theorem frobenius_roots (P : Type) [Group P] [Finite P] : divisibility P := by
  induction e : Nat.card P using Nat.strong_induction_on generalizing P with
  | ind k step =>
    apply all_divisors
    intro H _ _ h
    exact step _ (e ▸ h) H rfl

theorem prove_claim_1 : claim_1 := by
  intro G _ _ n h
  exact cyclic_lower (frobenius_roots G) h

theorem prove_claim_2 : claim_2 := by
  intro G _ _ n t l hn nc hl cop
  exact (sharp_minimum prove_claim_1 G n t l hn nc hl cop).1

abbrev cSub (A : Subgroup G) := Subgroup.centralizer (A : Set G)

theorem product_bound [Finite G] (A B : Subgroup G) :
    Nat.card A * Nat.card B ≤ Nat.card (A ⊔ B : Subgroup G) * Nat.card (A ⊓ B : Subgroup G) ∧
    (Nat.card A * Nat.card B = Nat.card (A ⊔ B : Subgroup G) * Nat.card (A ⊓ B : Subgroup G) →
      ∀ g ∈ (A ⊔ B : Subgroup G), ∃ x ∈ A, ∃ y ∈ B, x*y = g) := by
  let mul : A × B → G := fun x => x.1.val*x.2.val
  have spec : ∀ g : G, ∃ z : A × B, (∃ x, mul x = g) → mul z = g := by
    intro g
    by_cases e : ∃ x, mul x = g
    · obtain ⟨z,ez⟩ := e
      exact ⟨z,fun _ => ez⟩
    · exact ⟨1,fun h => (e h).elim⟩
  choose rep hrep using spec
  have h (x : A × B) : (rep (mul x)).1.val⁻¹*x.1.val ∈ (A ⊓ B : Subgroup G) := by
    refine ⟨A.mul_mem (A.inv_mem (rep _).1.property) x.1.property,?_⟩
    have k : (rep (mul x)).1.val⁻¹*x.1.val = (rep (mul x)).2.val*x.2.val⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul,← mul_assoc,eq_mul_inv_iff_mul_eq]
      exact (hrep _ ⟨x,rfl⟩).symm
    rw [k]
    exact B.mul_mem (rep _).2.property (B.inv_mem x.2.property)
  let f : A × B → (A ⊔ B : Subgroup G) × (A ⊓ B : Subgroup G) :=
    fun x => (⟨mul x,(A ⊔ B).mul_mem ((le_sup_left : A ≤ A ⊔ B) x.1.property) ((le_sup_right : B ≤ A ⊔ B) x.2.property)⟩,
      ⟨_,h x⟩)
  have inj : Function.Injective f := by
    intro x y he
    have m : mul x = mul y := congrArg (fun z => z.1.val) he
    have z : (rep (mul x)).1.val⁻¹*x.1.val = (rep (mul y)).1.val⁻¹*y.1.val :=
      congrArg (fun z => z.2.val) he
    rw [m] at z
    have e := mul_left_cancel z
    change x.1.val*x.2.val = y.1.val*y.2.val at m
    rw [e] at m
    exact Prod.ext (Subtype.ext e) (Subtype.ext (mul_left_cancel m))
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod,Nat.card_prod] at le
  refine ⟨le,?_⟩
  intro eq g hg
  let _ := Fintype.ofFinite (A × B)
  let _ := Fintype.ofFinite ((A ⊔ B : Subgroup G) × (A ⊓ B : Subgroup G))
  have surj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_prod,Nat.card_prod,eq]⟩).2
  obtain ⟨x,hx⟩ := surj (⟨g,hg⟩,1)
  exact ⟨_,x.1.property,_,x.2.property,congrArg (fun z => z.1.val) hx⟩

def pairBound (P : Type) [Group P] (m : ℕ) : Prop :=
  ∀ A B : Subgroup P, A ≤ cSub B → Nat.card A * Nat.card B ≤ m

theorem comm_join {A B C D : Subgroup G} (h : A ≤ cSub B) (k : C ≤ cSub D) :
    A ⊔ C ≤ cSub (B ⊓ D) :=
  sup_le (h.trans (Subgroup.centralizer_le (show (↑(B ⊓ D : Subgroup G) : Set G) ⊆ B from
    fun _ x => x.1))) (k.trans (Subgroup.centralizer_le (show
      (↑(B ⊓ D : Subgroup G) : Set G) ⊆ D from fun _ x => x.2)))

theorem positive_squeeze {a b m : ℕ} (hm : 0 < m) (h : m*m ≤ a*b) (ha : a ≤ m)
    (hb : b ≤ m) : a = m ∧ b = m := by
  refine ⟨le_antisymm ha (le_of_mul_le_mul_right ?_ hm),
    le_antisymm hb (le_of_mul_le_mul_left ?_ hm)⟩
  · exact h.trans (Nat.mul_le_mul_left _ hb)
  · exact h.trans (Nat.mul_le_mul_right _ ha)

theorem max_intersection [Finite G] {A B C D : Subgroup G} {m : ℕ} (bd : pairBound G m)
    (h : A ≤ cSub B) (k : C ≤ cSub D) (s : Nat.card A * Nat.card B = m)
    (t : Nat.card C * Nat.card D = m) :
    Nat.card (A ⊓ C : Subgroup G) * Nat.card (B ⊔ D : Subgroup G) = m ∧
    Nat.card B * Nat.card D = Nat.card (B ⊔ D : Subgroup G) * Nat.card (B ⊓ D : Subgroup G) := by
  have u := bd _ _ (comm_join h k)
  have v := bd _ _ (comm_join (Subgroup.le_centralizer_iff.mp h) (Subgroup.le_centralizer_iff.mp k))
  have pos : 0 < m := s ▸ Nat.mul_pos Nat.card_pos Nat.card_pos
  have zz : m*m = Nat.card A * Nat.card C * (Nat.card B * Nat.card D) := by
    rw [mul_mul_mul_comm,s,t]
  have l := (product_bound A C).1
  have r := (product_bound B D).1
  have w := Nat.mul_le_mul l r
  rw [← zz,mul_comm (Nat.card (A ⊔ C : Subgroup G)),
    mul_mul_mul_comm,mul_comm (Nat.card (A ⊓ C : Subgroup G))] at w
  have both := positive_squeeze pos w v u
  constructor
  · rw [mul_comm]
    exact both.1
  · refine le_antisymm r ?_
    apply le_of_mul_le_mul_left _ (show 0 < Nat.card A * Nat.card C from
      Nat.mul_pos Nat.card_pos Nat.card_pos)
    rw [← zz]
    apply (Nat.mul_le_mul_right _ l).trans
    rw [mul_comm (Nat.card (A ⊔ C : Subgroup G)),
      mul_mul_mul_comm,mul_comm (Nat.card (A ⊓ C : Subgroup G)),both.1,both.2]

abbrev shifted (A : Subgroup G) (g : G) := A.map (MulAut.conj g).toMonoidHom

theorem shift_in (A : Subgroup G) (g : G) {x : G} (hx : x ∈ A) :
    g*x*g⁻¹ ∈ shifted A g := Subgroup.mem_map.mpr ⟨x,hx,rfl⟩

theorem shift_size (A : Subgroup G) (g : G) : Nat.card (shifted A g) = Nat.card A :=
  Subgroup.card_map_of_injective (MulAut.conj g).injective

theorem shift_comm {A B : Subgroup G} (h : A ≤ cSub B) (g : G) :
    shifted A g ≤ cSub (shifted B g) := by
  rintro _ ⟨a,ha,rfl⟩
  rw [cSub,Subgroup.mem_centralizer_iff]
  rintro _ ⟨b,hb,rfl⟩
  rw [← map_mul,← map_mul,Subgroup.mem_centralizer_iff.mp (h ha) b hb]

theorem bound_meet_not_bot [Finite G] {A B : Subgroup G} {m : ℕ} (bd : pairBound G m)
    (hm : Nat.card G ≤ m) (h : A ≤ cSub B) (s : Nat.card A * Nat.card B = m)
    (na : A ≠ ⊥) (g : G) : shifted A g ⊓ A ≠ ⊥ := by
  intro e
  have k := shift_comm h g
  have m' : Nat.card (shifted A g) * Nat.card (shifted B g) = m := by
    rw [shift_size,shift_size,s]
  obtain ⟨a,b⟩ := max_intersection bd k h m' s
  rw [e,Subgroup.card_bot,one_mul] at a
  have t : shifted B g ⊔ B = ⊤ := by
    rw [← Subgroup.card_eq_iff_eq_top]
    exact le_antisymm (Subgroup.card_le_card_group _) (hm.trans a.ge)
  obtain ⟨y,hy,z,hz,eq⟩ := (product_bound (shifted B g) B).2 b g (by rw [t]; trivial)
  apply na
  refine (A.eq_bot_iff_forall).mpr ?_
  intro x hx
  have c := shift_in A g hx
  have u : g*x*g⁻¹ = x := by
    have r : y*(g*x*g⁻¹) = (g*x*g⁻¹)*y := Subgroup.mem_centralizer_iff.mp (k c) y hy
    have w := Subgroup.mem_centralizer_iff.mp (h hx) z hz
    apply mul_left_cancel (a:=y)
    rw [r,← eq,mul_assoc y z x,w]
    group
  rw [u] at c
  exact Subgroup.mem_bot.mp (show x ∈ (⊥ : Subgroup G) by
    rw [← e]
    exact ⟨c,hx⟩)

theorem abelian_max_pair [Finite G] (A : Subgroup G) (ha : A ≤ cSub A)
    (na : A ≠ ⊥) (big : Nat.card G ≤ Nat.card A * Nat.card A) :
    ∃ (m : ℕ) (U V : Subgroup G), pairBound G m ∧ Nat.card G ≤ m ∧
      U ≠ ⊥ ∧ U ≤ cSub U ∧ U ≤ cSub V ∧ Nat.card U * Nat.card V = m := by
  let _ := Fintype.ofFinite (Subgroup G)
  let s := (univ : Finset (Subgroup G × Subgroup G)).filter (fun z => z.1 ≤ cSub z.2)
  have e : s.Nonempty := ⟨(A,A),mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  obtain ⟨⟨H,K⟩,ok,mx⟩ := s.exists_max_image (fun z => Nat.card z.1 * Nat.card z.2) e
  let m := Nat.card H * Nat.card K
  have h : H ≤ cSub K := (mem_filter.mp ok).2
  have bd : pairBound G m := fun B C h => mx (B,C) (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hm := big.trans (bd A A ha)
  rcases hm.eq_or_lt with eq | gt
  · exact ⟨m,A,A,bd,hm,na,ha,ha,le_antisymm (bd _ _ ha) (eq.ge.trans big)⟩
  have k : K ≤ cSub H := Subgroup.le_centralizer_iff.mp h
  have hi := (max_intersection bd h k rfl (Nat.mul_comm _ _)).1
  have nb : H ⊓ K ≠ ⊥ := by
    intro ne
    rw [ne,Subgroup.card_bot,one_mul] at hi
    exact gt.not_ge (hi.ge.trans (Subgroup.card_le_card_group _))
  refine ⟨m,H ⊓ K,K ⊔ H,bd,hm,nb,?_,?_,hi⟩
  · exact inf_le_left.trans (h.trans (Subgroup.centralizer_le
      (show (↑(H ⊓ K : Subgroup G) : Set G) ⊆ K from fun _ z => z.2)))
  · exact Subgroup.le_centralizer_iff.mp (comm_join k h)

theorem abelian_normal [Finite G] (A : Subgroup G) (ha : A ≤ cSub A)
    (na : A ≠ ⊥) (big : Nat.card G ≤ Nat.card A * Nat.card A) :
    ∃ N : Subgroup G, N ≠ ⊥ ∧ N.Normal ∧ N ≤ cSub N := by
  obtain ⟨m,U,V,bd,hm,nu,hu,h,t⟩ := abelian_max_pair A ha na big
  let _ := Fintype.ofFinite (Subgroup G)
  let s := (univ : Finset (Subgroup G)).filter fun H =>
    H ≤ U ∧ H ≠ ⊥ ∧ ∃ K, H ≤ cSub K ∧ Nat.card H * Nat.card K = m
  have e : s.Nonempty := ⟨U,mem_filter.mpr ⟨mem_univ _,le_rfl,nu,V,h,t⟩⟩
  obtain ⟨H,hx,mi⟩ := s.exists_min_image (fun N => Nat.card N) e
  obtain ⟨le,ne,K,co,eq⟩ := (mem_filter.mp hx).2
  refine ⟨H,ne,?_,le.trans (hu.trans (Subgroup.centralizer_le le))⟩
  constructor
  intro x h g
  have co' := shift_comm co g
  have m' : Nat.card (shifted H g) * Nat.card (shifted K g) = m := by
    rw [shift_size,shift_size,eq]
  have hi := (max_intersection bd co' co m' eq).1
  have ok : shifted H g ⊓ H ∈ s := by
    refine mem_filter.mpr ⟨mem_univ _,inf_le_right.trans le,
      bound_meet_not_bot bd hm co eq ne g,_,?_,hi⟩
    exact Subgroup.le_centralizer_iff.mp (comm_join (Subgroup.le_centralizer_iff.mp co')
      (Subgroup.le_centralizer_iff.mp co))
  have w : shifted H g ⊓ H = shifted H g :=
    Subgroup.eq_of_le_of_card_ge inf_le_left ((shift_size H g).le.trans (mi _ ok))
  exact (inf_eq_left.mp w) (shift_in H g h)

def coreRule (P : Type) [Group P] : Prop :=
  ∀ A : Subgroup P, A ≠ ⊤ → IsCyclic A → A.normalCore.relIndex A < A.index

def coreBelow (n : ℕ) : Prop :=
  ∀ (P : Type) [Group P] [Finite P], Nat.card P < n → coreRule P

theorem core_fill (A : Subgroup G) (h : A.normalCore = ⊥) {x : G}
    (hx : ∀ g : G, g*x*g⁻¹ ∈ A) : x = 1 := by
  have u : x ∈ A.normalCore := hx
  rwa [h,Subgroup.mem_bot] at u

theorem lift_to_core {A N : Subgroup G} [N.Normal] (h : N ≤ A) :
    N ≤ A.normalCore := by
  exact fun x hx g => h (Subgroup.Normal.conj_mem x hx g)

theorem core_pull (B : Subgroup H) (f : G →* H) (hf : Function.Surjective f) :
    B.normalCore.comap f = (B.comap f).normalCore := by
  ext x
  change (∀ g : H, g*f x*g⁻¹ ∈ B) ↔ ∀ g : G, f (g*x*g⁻¹) ∈ B
  simp only [map_mul,map_inv]
  exact ⟨fun h g => h (f g),fun h y => by obtain ⟨g,rfl⟩ := hf y; exact h g⟩

theorem smaller_quotient [Finite G] {N : Subgroup G} [N.Normal] (ne : N ≠ ⊥) :
    Nat.card (G ⧸ N) < Nat.card G := by
  have hn : 1 < Nat.card N := lt_of_le_of_ne Nat.card_pos
    (Ne.symm (mt Subgroup.card_eq_one.mp ne))
  rw [N.card_eq_card_quotient_mul_card_subgroup]
  exact lt_mul_of_one_lt_right Nat.card_pos hn

theorem core_quotient_step [Finite G] (ih : coreBelow (Nat.card G)) (A N : Subgroup G)
    [cy : IsCyclic A] [N.Normal] (ne : N ≠ ⊥) (ht : A ⊔ N ≠ ⊤) :
    (A ⊔ N).normalCore.relIndex (A ⊔ N) < (A ⊔ N).index := by
  let f := QuotientGroup.mk' N
  have surj : Function.Surjective f := QuotientGroup.mk'_surjective N
  have eq : (A.map f).comap f = A ⊔ N := by rw [Subgroup.comap_map_eq,QuotientGroup.ker_mk']
  have nt : A.map f ≠ ⊤ := by
    intro h
    apply ht
    rw [← eq,h,Subgroup.comap_top]
  have c : IsCyclic (A.map f) := by
    apply isCyclic_of_surjective (f.subgroupMap A)
    rintro ⟨y,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have w := ih _ (smaller_quotient ne) (A.map f) nt c
  have k : (A ⊔ N).normalCore = (A.map f).normalCore.comap f := by
    rw [core_pull _ _ surj,eq]
  rw [k,Subgroup.relIndex_comap,← eq,Subgroup.map_comap_eq_self_of_surjective surj,
    Subgroup.index_comap_of_surjective _ surj]
  exact w

theorem sub_join_count [Finite G] (A N : Subgroup G) [N.Normal] :
    A.relIndex (A ⊔ N) = A.relIndex N := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card A from Nat.card_pos)
  have e := A.relIndex_mul_card (A ⊔ N)
  rw [inf_of_le_left le_sup_left] at e
  rw [e]
  calc
    _ = N.relIndex A * Nat.card N := by
      have w := N.relIndex_mul_card (A ⊔ N)
      rwa [inf_of_le_left le_sup_right,Subgroup.relIndex_sup_right,eq_comm] at w
    _ = A.relIndex N * Nat.card A := by
      conv_lhs => rw [← A.relIndex_mul_card N]
      conv_rhs => rw [← N.relIndex_mul_card A]
      rw [inf_comm N A,mul_left_comm]

theorem relative_card [Finite G] (A M : Subgroup G) :
    M.relIndex A * Nat.card (A.subgroupOf M) = Nat.card A := by
  have k := (A.subgroupOf M).index_mul_card
  have e : Nat.card (A.subgroupOf M) = Nat.card (A ⊓ M : Subgroup G) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < A.relIndex M from Subgroup.index_pos (H:=A.subgroupOf M))
    exact k.trans (A.relIndex_mul_card M).symm
  rw [e,inf_comm,Subgroup.relIndex_mul_card]

def minimalNormal (E : Subgroup G) : Prop :=
  E ≠ ⊥ ∧ E.Normal ∧ ∀ D : Subgroup G, D ≤ E → D.Normal → D ≠ ⊥ → E ≤ D

theorem minimal_abelian [Finite G] (N : Subgroup G) (ne : N ≠ ⊥)
    (hn : N.Normal) (co : N ≤ cSub N) :
    ∃ E : Subgroup G, minimalNormal E ∧ E ≤ cSub E := by
  let _ := Fintype.ofFinite (Subgroup G)
  let s := (univ : Finset (Subgroup G)).filter fun E => E ≤ N ∧ E ≠ ⊥ ∧ E.Normal
  have e : s.Nonempty := ⟨N,mem_filter.mpr ⟨mem_univ _,le_rfl,ne,hn⟩⟩
  obtain ⟨E,hE,m⟩ := s.exists_min_image (fun E => Nat.card E) e
  obtain ⟨le,nb,norm⟩ := (mem_filter.mp hE).2
  refine ⟨E,⟨nb,norm,?_⟩,le.trans (co.trans (Subgroup.centralizer_le le))⟩
  intro D hl d n
  have kd := m D (mem_filter.mpr ⟨mem_univ _,hl.trans le,n,d⟩)
  exact (Subgroup.eq_of_le_of_card_ge hl kd).ge

theorem sub_cyclic (A M : Subgroup G) [IsCyclic A] : IsCyclic (A.subgroupOf M) := by
  let f : A.subgroupOf M →* A := {
    toFun := fun x => ⟨x.val.val,x.property⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  exact isCyclic_of_injective f (fun _ _ e => Subtype.ext (Subtype.ext
    (congrArg (fun y : A => y.val) e)))

theorem abelian_block [Finite G] (A M : Subgroup G) [IsCyclic A] [M.Normal]
    (cf : A.normalCore = ⊥) (co : M ≤ cSub M) :
    Nat.card (A.subgroupOf M) ≤ A.relIndex M := by
  let B := A.subgroupOf M
  have _ : IsCyclic B := sub_cyclic A M
  have _ : B.Normal := by
    apply Subgroup.normal_of_le_center
    intro x _
    exact Subgroup.mem_center_iff.mpr (fun y =>
      Subtype.ext (Subgroup.mem_centralizer_iff.mp (co x.property) y y.property))
  have u : ∀ x ∈ M, x^B.index ∈ A := by
    intro x hx
    exact B.pow_index_mem ⟨x,hx⟩
  obtain ⟨x,hx⟩ := IsCyclic.exists_generator (α:=B)
  have o := orderOf_eq_card_of_zpowers_eq_top ((Subgroup.eq_top_iff' _).mpr hx)
  have eq : x^B.index = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    change x.val.val ^ B.index = 1
    apply core_fill A cf
    intro g
    change (MulAut.conj g) (x.val.val^B.index) ∈ A
    rw [map_pow]
    exact u _ (Subgroup.Normal.conj_mem x.val.val x.val.property g)
  change Nat.card B ≤ B.index
  rw [← o]
  exact Nat.le_of_dvd Subgroup.index_pos (orderOf_dvd_iff_pow_eq_one.mpr eq)

theorem join_split {A E M : Subgroup G} [E.Normal] (hle : E ≤ M)
    (hu : M ≤ A ⊔ E) {x : G} (hx : x ∈ M) :
    ∃ a ∈ A, a ∈ M ∧ ∃ b ∈ E, a*b=x := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hu hx)
  exact ⟨a,ha,by simpa using M.mul_mem hx (M.inv_mem (hle hb)),b,hb,rfl⟩

theorem joint_central {A E M : Subgroup G} [E.Normal] (hle : E ≤ M)
    (hu : M ≤ A ⊔ E) {x : G} (ha : ∀ a ∈ A, a ∈ M → Commute x a)
    (he : ∀ e ∈ E, Commute x e) : x ∈ cSub M := by
  rw [cSub, Subgroup.mem_centralizer_iff]
  intro y hy
  obtain ⟨a,hA,hM,b,hb,rfl⟩ := join_split hle hu hy
  exact ((ha a hA hM).mul_right (he b hb)).symm.eq

theorem co_comm {A : Subgroup G} (h : A ≤ cSub A) {x y : G} (a : x ∈ A) (b : y ∈ A) :
    Commute x y := Subgroup.mem_centralizer_iff.mp (h b) x a

theorem zero_piece {E M : Subgroup G} (h : E ⊓ cSub M = ⊥)
    {x : G} (a : x ∈ E) (b : x ∈ cSub M) : x = 1 :=
  Subgroup.mem_bot.mp (show x ∈ (⊥ : Subgroup G) by rw [← h]; exact ⟨a,b⟩)

theorem trivial_slice {A E M : Subgroup G} [E.Normal] (ha : A ≤ cSub A)
    (he : E ≤ cSub E) (hle : E ≤ M) (hu : M ≤ A ⊔ E) (z : E ⊓ cSub M = ⊥)
    {x : G} (hx : x ∈ E) (k : x ∈ A) : x = 1 :=
  zero_piece z hx (joint_central hle hu (fun _ m _ => co_comm ha k m)
    (fun _ m => co_comm he hx m))

theorem trivial_block_center {A E M : Subgroup G} [E.Normal] [M.Normal]
    (ha : A ≤ cSub A) (cf : A.normalCore = ⊥) (he : E ≤ cSub E) (hle : E ≤ M)
    (hu : M ≤ A ⊔ E) (z : E ⊓ cSub M = ⊥) {x : G} (hx : x ∈ M) (hc : x ∈ cSub M) :
    x = 1 := by
  have le : M ⊓ cSub M ≤ A := by
    intro y hy
    obtain ⟨a,hA,_,b,hb,e⟩ := join_split hle hu hy.1
    have w : b ∈ cSub M := by
      apply joint_central hle hu _ (fun _ m => co_comm he hb m)
      intro u h um
      have k := Subgroup.mem_centralizer_iff.mp hy.2 u um
      rw [← e,← mul_assoc,(co_comm ha h hA).eq,mul_assoc,mul_assoc] at k
      exact Commute.symm (mul_left_cancel k)
    rw [zero_piece z hb w,mul_one] at e
    exact e ▸ hA
  apply core_fill A cf
  intro g
  apply le
  exact Subgroup.Normal.conj_mem x (show x ∈ M ⊓ cSub M from ⟨hx,hc⟩) g

theorem trivial_block_core {A E M : Subgroup G} [E.Normal] [M.Normal]
    (ha : A ≤ cSub A) (cf : A.normalCore = ⊥) (he : E ≤ cSub E) (hle : E ≤ M)
    (hu : M ≤ A ⊔ E) (z : E ⊓ cSub M = ⊥) :
    (A.subgroupOf M).normalCore = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  have k : x.val ∈ A := (A.subgroupOf M).normalCore_le hx
  apply Subtype.ext
  apply trivial_block_center ha cf he hle hu z x.property
  refine joint_central hle hu (fun _ m _ => co_comm ha k m) ?_
  intro b hb
  have u : b*x.val*b⁻¹ ∈ A := hx (⟨b,hle hb⟩ : M)
  have v : b*x.val*b⁻¹*x.val⁻¹ ∈ E := by
    rw [mul_assoc,mul_assoc,← mul_assoc x.val]
    exact E.mul_mem hb (Subgroup.Normal.conj_mem _ (E.inv_mem hb) _)
  have e := trivial_slice ha he hle hu z v (A.mul_mem u (A.inv_mem k))
  rw [mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at e
  exact Commute.symm e

theorem normal_block [Finite G] (ih : coreBelow (Nat.card G))
    {A E M : Subgroup G} [IsCyclic A] [E.Normal] [M.Normal]
    (cf : A.normalCore = ⊥) (me : minimalNormal E) (he : E ≤ cSub E)
    (hle : E ≤ M) (hu : M ≤ A ⊔ E) (mt : M ≠ ⊤) :
    Nat.card (A.subgroupOf M) ≤ A.relIndex M := by
  have ha : A ≤ cSub A := Subgroup.le_centralizer_iff_isMulCommutative.mpr inferInstance
  by_cases z : E ⊓ cSub M = ⊥
  · have nt : A.subgroupOf M ≠ ⊤ := by
      intro e
      have l := Subgroup.subgroupOf_eq_top.mp e
      exact me.1 ((E.eq_bot_iff_forall).mpr (fun _ hx =>
        trivial_slice ha he hle hu z hx (l (hle hx))))
    have lt := ih _ (proper_size mt) (A.subgroupOf M) nt (sub_cyclic _ _)
    rw [trivial_block_core ha cf he hle hu z,Subgroup.relIndex_bot_left] at lt
    exact lt.le
  · have ce : E ≤ cSub M := (me.2.2 (E ⊓ cSub M) inf_le_left (by infer_instance) z).trans
      inf_le_right
    apply abelian_block A M cf
    intro x hx
    obtain ⟨a,hA,hM,b,hb,rfl⟩ := join_split hle hu hx
    apply (cSub M).mul_mem _ (ce hb)
    apply joint_central hle hu (fun _ h _ => co_comm ha hA h)
    intro y hy
    exact Subgroup.mem_centralizer_iff.mp (ce hy) a hM

theorem no_fixed_point {A E : Subgroup G} [E.Normal] (ha : A ≤ cSub A)
    (cf : A.normalCore = ⊥) (he : E ≤ cSub E) (me : minimalNormal E) (h : A ⊔ E = ⊤)
    {x a : G} (hx : x ∈ E) (nx : x ≠ 1) (k : a ∈ A) (fix : Commute x a) : a = 1 := by
  have n : (E ⊓ cent a).Normal := by
    constructor
    intro y hy g
    refine ⟨Subgroup.Normal.conj_mem y hy.1 g,Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show g ∈ A ⊔ E by rw [h]; trivial)
    have eu := co_comm ha hu k
    have ey := Subgroup.mem_centralizer_singleton_iff.mp hy.2
    rw [mul_inv_rev,← mul_assoc,mul_assoc u v y,mul_assoc u (v*y),
      (co_comm he hv hy.1).mul_inv_cancel]
    exact (eu.mul_left ey).mul_left eu.inv_left
  have d : E ⊓ cent a ≠ ⊥ := by
    intro e
    have m : x ∈ E ⊓ cent a := ⟨hx,Subgroup.mem_centralizer_singleton_iff.mpr fix⟩
    exact nx (Subgroup.mem_bot.mp (e ▸ m))
  have c : E ≤ cent a := (me.2.2 _ inf_le_left n d).trans inf_le_right
  apply core_fill A cf
  intro g
  obtain ⟨u,hu,v,hv,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show g ∈ A ⊔ E by rw [h]; trivial)
  rw [((co_comm ha hu k).mul_left (Subgroup.mem_centralizer_singleton_iff.mp (c hv))).mul_inv_cancel]
  exact k

theorem whole_product [Finite G] {A E : Subgroup G} [E.Normal] (ha : A ≤ cSub A)
    (cf : A.normalCore = ⊥) (he : E ≤ cSub E) (me : minimalNormal E) (h : A ⊔ E = ⊤) :
    Nat.card A < A.index := by
  obtain ⟨x,hx,nx⟩ : ∃ x ∈ E, x ≠ (1:G) := by
    by_contra! e
    exact me.1 ((E.eq_bot_iff_forall).mpr e)
  have bot : A ⊓ E = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro a k
    exact no_fixed_point ha cf he me h hx nx k.1 (co_comm he hx k.2)
  have z := A.relIndex_mul_card E
  rw [bot,Subgroup.card_bot,mul_one,← sub_join_count,h,Subgroup.relIndex_top_right] at z
  rw [z]
  let f : A → E := fun a => ⟨a.val*x*a.val⁻¹,Subgroup.Normal.conj_mem _ hx _⟩
  have inj : Function.Injective f := by
    intro a b e
    have k : a.val*x*a.val⁻¹ = b.val*x*b.val⁻¹ := congrArg Subtype.val e
    have c : Commute x (b.val⁻¹*a.val) := by
      change x*(b.val⁻¹*a.val) = b.val⁻¹*a.val*x
      calc
        _ = b.val⁻¹*(b.val*x*b.val⁻¹)*a.val := by group
        _ = _ := by rw [← k]; group
    have eb := no_fixed_point ha cf he me h hx nx (A.mul_mem (A.inv_mem b.property) a.property) c
    exact Subtype.ext (inv_mul_eq_one.mp eb).symm
  apply lt_of_le_of_ne (Nat.card_le_card_of_injective f inj)
  intro eq
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at eq
  obtain ⟨a,ea⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩).2 1
  have q : a.val*x*a.val⁻¹ = 1 := congrArg Subtype.val ea
  exact nx (by simpa using (MulAut.conj a.val).injective (show MulAut.conj a.val x =
    MulAut.conj a.val 1 from q.trans (map_one _).symm))

theorem intermediate_product [Finite G] (ih : coreBelow (Nat.card G))
    {A E : Subgroup G} [IsCyclic A] [E.Normal] (cf : A.normalCore = ⊥)
    (he : E ≤ cSub E) (me : minimalNormal E) (h : A ⊔ E ≠ ⊤) :
    Nat.card A < A.index := by
  let M := (A ⊔ E).normalCore
  have le : E ≤ M := lift_to_core le_sup_right
  have hu : M ≤ A ⊔ E := (A ⊔ E).normalCore_le
  have mt : M ≠ ⊤ := fun e => h (top_unique (e ▸ hu))
  have eq : A ⊔ M = A ⊔ E := le_antisymm (sup_le le_sup_left hu) (sup_le_sup_left le A)
  have ub := normal_block ih cf me he le hu mt
  have hx : M.relIndex A < (A ⊔ E).index := by
    have s : M.relIndex (A ⊔ E) < (A ⊔ E).index := core_quotient_step ih A E me.1 h
    rwa [← eq,Subgroup.relIndex_sup_right,eq] at s
  have hy : A.relIndex M * (A ⊔ E).index = A.index := by
    rw [← sub_join_count,eq]
    exact Subgroup.relIndex_mul_index le_sup_left
  calc
    _ = M.relIndex A * Nat.card (A.subgroupOf M) := (relative_card A M).symm
    _ < (A ⊔ E).index * Nat.card (A.subgroupOf M) :=
      mul_lt_mul_of_pos_right hx Nat.card_pos
    _ ≤ (A ⊔ E).index * A.relIndex M := Nat.mul_le_mul_left _ ub
    _ = _ := by rw [mul_comm,hy]

theorem core_rule_step [Finite G] (ih : coreBelow (Nat.card G)) : coreRule G := by
  intro A nt cy
  by_cases cf : A.normalCore = ⊥
  · rw [cf,Subgroup.relIndex_bot_left]
    by_cases h : Nat.card A < A.index
    · exact h
    have ca := le_of_not_gt h
    have big : Nat.card G ≤ Nat.card A * Nat.card A :=
      A.card_mul_index.ge.trans (Nat.mul_le_mul_left _ ca)
    have na : A ≠ ⊥ := by
      intro hb
      rw [hb,Subgroup.card_bot] at ca
      exact nt (Subgroup.index_eq_one.mp (le_antisymm (hb.symm ▸ ca) Subgroup.index_pos))
    have ha : A ≤ cSub A := Subgroup.le_centralizer_iff_isMulCommutative.mpr inferInstance
    obtain ⟨N,n,nn,c⟩ := abelian_normal A ha na big
    obtain ⟨E,me,he⟩ := minimal_abelian N n nn c
    have _ : E.Normal := me.2.1
    by_cases top : A ⊔ E = ⊤
    · exact whole_product ha cf he me top
    · exact intermediate_product ih cf he me top
  · have h := sup_of_le_left A.normalCore_le
    have q := core_quotient_step ih A A.normalCore cf (by rwa [h])
    rwa [h] at q

theorem cyclic_core (P : Type) [Group P] [Finite P] : coreRule P := by
  induction e : Nat.card P using Nat.strong_induction_on generalizing P with
  | ind k step =>
    apply core_rule_step
    intro H _ _ h
    exact step _ (e ▸ h) H rfl

theorem prove_claim_10 : claim_10 := by
  intro G _ _ H ht hc
  have h := cyclic_core G H ht hc
  refine ⟨h,?_⟩
  intro u e
  rw [e,Subgroup.relIndex_bot_left] at h
  exact u.not_ge h.le

theorem prime_block_mass (s : Finset ℕ) (e : ℕ → ℕ) (h : ∀ p ∈ s, Nat.Prime p) :
    mass (Cn (∏ p ∈ s, p^(e p))) = ∏ p ∈ s, (((p:ℝ)-1)/p * e p + 1) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact cn_one_mass
  | @insert x t hx ih =>
    have tx := h x (mem_insert_self _ _)
    have ht : ∀ p ∈ t, Nat.Prime p := fun p hp => h p (mem_insert_of_mem hp)
    have cop : (x^e x).Coprime (∏ p ∈ t, p^e p) := by
      apply Nat.Coprime.prod_right
      exact fun p hp => Nat.coprime_pow_primes _ _ tx (ht _ hp) (by rintro rfl; contradiction)
    have pos : 0 < ∏ p ∈ t, p^e p := prod_pos fun p hp => pow_pos (ht _ hp).pos _
    rw [prod_insert hx,prod_insert hx,cyclic_mass_mul (pow_pos tx.pos _) pos cop,
      prove_claim_16 x _ tx,ih ht]

def claim_17 : Prop := ∀ n : ℕ, 1 < n →
  mass (Cn n) = (∏ p ∈ n.primeFactors, (((p:ℝ)-1)/p * n.factorization p + 1)) ∧
  mass (Cn n) < ∏ p ∈ n.primeFactors, ((n.factorization p:ℝ) + 1)

theorem prove_claim_17 : claim_17 := by
  intro n hn
  have e := prime_block_mass n.primeFactors n.factorization (fun _ h => Nat.prime_of_mem_primeFactors h)
  rw [← Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)] at e
  refine ⟨e,?_⟩
  rw [e]
  apply prod_lt_prod_of_nonempty₀
  · intro p h
    have hp : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt
    have x : 0 < (p:ℝ) := by linarith
    have z : 0 < (p:ℝ)-1 := by linarith
    positivity
  · intro p h
    have hp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_mem_primeFactors h
    rw [← Nat.support_factorization,Finsupp.mem_support_iff] at h
    have pos : 0 < (n.factorization p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact add_lt_add_left (mul_lt_of_lt_one_left pos
      ((div_lt_one hp).mpr (by linarith))) _
  · rw [nonempty_iff_ne_empty]
    exact fun h => by have := Nat.primeFactors_eq_empty.mp h; omega

def claim_18 : Prop := ∀ (G : Type) [CommGroup G] [Finite G] (n t l : ℕ),
    Nat.card G = n → n = 2^t*l → Nat.Coprime 2 l →
    mass G < (3+(t:ℝ))/(2+t) * mass (Cn n) → IsCyclic G

theorem prove_claim_18 : claim_18 := by
  intro G _ _ n t l hn en co low
  by_contra nc
  exact low.not_ge (prove_claim_2 G n t l hn nc en co)

theorem invert_ratio (x y : ℝ) (t : ℕ)
    (h : (3+(t:ℝ))/(2+t)*x ≤ y) : x ≤ (2+(t:ℝ))/(3+t)*y := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

def claim_19 : Prop := ∀ (q t l : ℕ), q.Prime → q^2=2^t*l → Nat.Coprime 2 l →
    mass (Cn (q^2)) = 1 + 2*((q:ℝ)-1)/q ∧
    mass (Cn q × Cn q) = 1 + ((q:ℝ)^2-1)/q ∧
    mass (Cn (q^2)) ≤ (2+(t:ℝ))/(3+t) * mass (Cn q × Cn q)

theorem prove_claim_19 : claim_19 := by
  intro q t l qp eq co
  have _ : NeZero q := ⟨qp.ne_zero⟩
  refine ⟨?_,cn_square_mass qp,?_⟩
  · rw [prove_claim_16 _ _ qp]
    push_cast
    ring
  · apply invert_ratio
    exact prove_claim_2 _ _ _ _ (by rw [Nat.card_prod,cn_card,sq])
      (cn_square_not_cyclic qp) eq co

def claim_20 : Prop := ∀ p : ℕ, p.Prime → 3 ≤ p →
    1/((p:ℝ)-1)*mass (Cn p × Cn p) = 1/((p:ℝ)-1)+((p:ℝ)+1)/p ∧
    1/((p:ℝ)-1)+((p:ℝ)+1)/p ≤ mass (Cn (p^2))

theorem prove_claim_20 : claim_20 := by
  intro p hp h
  have h' : (3:ℝ) ≤ p := by exact_mod_cast h
  have a : 0 < (p:ℝ)-1 := by linarith
  have b : 0 < (p:ℝ) := by linarith
  rw [cn_square_mass hp,prove_claim_16 p 2 hp]
  push_cast
  constructor
  · field_simp
    ring
  · field_simp
    nlinarith

def claim_21 : Prop := ∀ n t l : ℕ, Odd l → n = 2^t*l →
   ∃ (G : Type) (_ : CommGroup G) (_ : Finite G),
     Nat.card G = n ∧ ¬IsCyclic G ∧ mass G = (3+(t:ℝ))/(2+t)*mass (Cn n)

theorem refute_claim_21 : ¬claim_21 := by
  intro h
  obtain ⟨G,_,_,c,nc,e⟩ := h 8 3 1 (by decide) (by decide)
  have w := (high_primary prove_claim_1 G (a:=3) Nat.prime_two c nc).2
  rw [e,prop_counter.2.1] at w
  norm_num [extremum] at w

def claim_22 : Prop := ∀ (G : Type) [Group G] [Finite G] (n : ℕ), Nat.card G = n →
    mass G < Real.sqrt n → ∃ x : G, Real.sqrt n < (orderOf x:ℝ) ∧
      (Subgroup.zpowers x).index < Nat.card (Subgroup.zpowers x)

theorem prove_claim_22 : claim_22 := by
  intro G _ _ n hn hm
  let _ := Fintype.ofFinite G
  have pos : 0 < n := hn ▸ Nat.card_pos (α:=G)
  have z : 0 < (n:ℝ) := by positivity
  have s := Real.sqrt_pos.mpr z
  have u := Real.sq_sqrt z.le
  obtain ⟨x,hx⟩ : ∃ x : G, Real.sqrt n < (orderOf x:ℝ) := by
    by_contra! e
    have h : ∑ _x : G, (Real.sqrt n)⁻¹ ≤ mass G := by
      rw [mass_eq]
      exact sum_le_sum (fun x _ => inv_anti₀ (ord_pos x) (e x))
    rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,hn] at h
    have a := h.trans_lt hm
    rw [← div_eq_mul_inv,div_lt_iff₀ s] at a
    nlinarith
  refine ⟨x,hx,?_⟩
  let S := Subgroup.zpowers x
  have eq := S.index_mul_card.trans hn
  have k : n < Nat.card S * Nat.card S := by
    have l : (n:ℝ) < orderOf x * (orderOf x:ℝ) := by nlinarith
    rw [show Nat.card S = orderOf x from Nat.card_zpowers x]
    exact_mod_cast l
  exact lt_of_mul_lt_mul_right (eq.trans_lt k) (Nat.zero_le _)

def claim_23 : Prop := ∀ (G : Type) [CommGroup G] [Finite G] (n q p : ℕ),
    Nat.card G = n → ¬IsCyclic G → extremeFactors n q p →
    (∀ x : G, orderOf x ≠ n) ∧ (∃ x : G, x ≠ 1 ∧ orderOf x = q) ∧
    (∀ x : G, x ≠ 1 → q ≤ orderOf x) ∧ mass G ≤ ((n:ℝ)-1)/q + 1

theorem prove_claim_23 : claim_23 := by
  intro G _ _ n q p hn nc h
  obtain ⟨_,_,hq,dq,lo⟩ := h
  let _ := Fintype.ofFinite G
  have _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨x,ex⟩ := exists_prime_orderOf_dvd_card' (G:=G) q (hn.symm ▸ dq)
  have bd : ∀ y : G, y ≠ 1 → q ≤ orderOf y := by
    intro y hy
    obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hy)
    exact (lo r hr (hn ▸ dr.trans (orderOf_dvd_natCard y))).trans
      (Nat.le_of_dvd (orderOf_pos _) dr)
  refine ⟨fun y e => nc (isCyclic_of_orderOf_eq_card y (e.trans hn.symm)),
    ⟨x,fun a => hq.ne_one (ex.symm.trans (orderOf_eq_one_iff.mpr a)),ex⟩,bd,?_⟩
  have q0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  rw [mass_eq]
  calc
    _ ≤ ∑ y : G, ((if y=1 then 1-(q:ℝ)⁻¹ else 0) + (q:ℝ)⁻¹) := by
      refine sum_le_sum (fun y _ => ?_)
      by_cases hy : y = 1
      · simp [hy]
      rw [ite_eq_right hy,zero_add]
      exact inv_anti₀ q0 (by exact_mod_cast bd y hy)
    _ = _ := by
      rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),sum_const,card_univ,
        nsmul_eq_mul,← Nat.card_eq_fintype_card,hn]
      ring

theorem nongenerator_bound {n p q d : ℕ} (h : extremeFactors n q p)
    (dv : d ∣ n) (lt : d ≠ n) : d ≤ n / q := by
  have hn : 0 < n := lt_trans Nat.zero_lt_one h.1
  have nd : n/d ≠ 1 := by
    intro e
    have k := Nat.mul_div_cancel' dv
    rw [e,mul_one] at k
    exact lt k
  obtain ⟨r,hr,dd⟩ := Nat.exists_prime_and_dvd nd
  have up := h.2.2.2.2 r hr (dd.trans (Nat.div_dvd_of_dvd dv))
  have rd := (Nat.dvd_div_iff_mul_dvd dv).mp dd
  exact (Nat.le_div_iff_mul_le h.2.2.1.pos).mpr
    ((Nat.mul_le_mul_left _ up).trans (Nat.le_of_dvd hn rd))

def claim_24 : Prop := ∀ n q p : ℕ, extremeFactors n q p → q < n →
  (∃ x : Cn n, x ≠ 1 ∧ orderOf x ≠ n ∧ orderOf x = n / q) ∧
  (∀ x : Cn n, x ≠ 1 → orderOf x ≠ n → orderOf x ≤ n / q) ∧
  (n.totient:ℝ)/n + ((n:ℝ)-n.totient)*q/n <
    1 + (n.totient:ℝ)/n + ((n:ℝ)-n.totient-1)*q/n ∧
    1 + (n.totient:ℝ)/n + ((n:ℝ)-n.totient-1)*q/n ≤ mass (Cn n)

theorem weak_element_bound [Finite G] [DecidableEq G] {n q p : ℕ} (hn : Nat.card G = n)
    (h : extremeFactors n q p) (x : G) :
    (q:ℝ)/n + (if x=1 then 1 - (q:ℝ)/n else 0) +
      (if orderOf x=n then (1:ℝ)/n - (q:ℝ)/n else 0) ≤ (orderOf x:ℝ)⁻¹ := by
  have n1 := h.1
  have h0 : (0:ℝ) < n := by positivity
  by_cases e : x=1
  · subst x
    simp [ne_of_lt n1]
  rw [ite_eq_right e,add_zero]
  by_cases gen : orderOf x=n
  · rw [ite_eq_left gen,gen]
    exact le_of_eq (by ring)
  rw [ite_eq_right gen,add_zero,← one_div,div_le_div_iff₀ h0 (ord_pos x),one_mul,mul_comm]
  have dv := hn ▸ orderOf_dvd_natCard x
  exact_mod_cast (Nat.le_div_iff_mul_le h.2.2.1.pos).mp (nongenerator_bound h dv gen)

theorem prove_claim_24 : claim_24 := by
  intro n q p h hqn
  have n1 := h.1
  have qp := h.2.2.1
  have qd := h.2.2.2.1
  have _ : NeZero n := ⟨by omega⟩
  have cn := cn_card n
  have pos : 0 < (n:ℝ) := by positivity
  refine ⟨?_,fun x _ ne => nongenerator_bound h ((orderOf_dvd_natCard x).trans (dvd_of_eq cn)) ne,?_,?_⟩
  · obtain ⟨x,hx⟩ := IsCyclic.exists_generator (α:=Cn n)
    have o := (orderOf_eq_card_of_zpowers_eq_top ((Subgroup.eq_top_iff' _).mpr hx)).trans cn
    have y : orderOf (x^q) = n/q := by rw [orderOf_pow,o,Nat.gcd_eq_right qd]
    refine ⟨x^q,?_,y.trans_ne (ne_of_lt (Nat.div_lt_self (by omega) qp.one_lt)),y⟩
    intro xq
    have k := Nat.mul_div_cancel' qd
    rw [← y,orderOf_eq_one_iff.mpr xq,mul_one] at k
    exact hqn.ne k
  · have lt : (q:ℝ) < n := by exact_mod_cast hqn
    field_simp
    linarith
  · rw [mass_eq]
    have w := sum_le_sum (s:=univ) (fun x _ => weak_element_bound cn h x)
    have dv : n ∣ Fintype.card (Cn n) := by rw [← Nat.card_eq_fintype_card,cn]
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,
      sum_ite_eq',ite_eq_left (mem_univ _),← sum_filter,sum_const,
      IsCyclic.card_orderOf_eq_totient dv,nsmul_eq_mul,nsmul_eq_mul,
      ← Nat.card_eq_fintype_card,cn] at w
    apply le_trans _ w
    apply le_of_eq
    field_simp
    ring

def claim_25 : Prop := ∀ (r t p : ℕ), 1 ≤ r → 7 ≤ p →
    (r:ℝ)+1 ≤ (2:ℝ)^r ∧ (2:ℝ)^r = Real.sqrt 4 ^ r ∧
    Real.sqrt 4 ^ r < Real.sqrt ((2+(t:ℝ))/(3+t)) ^ r * Real.sqrt p ^ r

theorem prove_claim_25 : claim_25 := by
  intro r t p hr hp
  have e : Real.sqrt 4 = 2 := by norm_num
  refine ⟨?_,by rw [e],?_⟩
  · have h := power_linear Nat.prime_two r
    push_cast at h
    linarith
  rw [← mul_pow,← Real.sqrt_mul (by positivity)]
  apply pow_lt_pow_left₀ _ (Real.sqrt_nonneg _) (by omega)
  apply Real.sqrt_lt_sqrt (by norm_num)
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  have l : (7:ℝ) ≤ p := by exact_mod_cast hp
  nlinarith [Nat.cast_nonneg (α:=ℝ) t]

def claim_26 : Prop :=
    (∀ r : ℕ, r = 0 ∨ 2 ≤ r → (r:ℝ)/2+1 ≤ Real.sqrt 2 ^ r) ∧
    (∀ r : ℕ, 1 ≤ r → (2:ℝ)/3*r+1 < Real.sqrt 3 ^ r) ∧
    (∀ r : ℕ, 1 ≤ r → (4:ℝ)/5*r+1 < Real.sqrt 5 ^ r)

theorem prove_claim_26 : claim_26 := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    rcases hr with h|h
    · simp [h]
    induction r,h using Nat.le_induction with
    | base => rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
    | succ r hr ih =>
      have x : (5:ℝ)/4 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      have y : (2:ℝ) ≤ r := by exact_mod_cast hr
      rw [pow_succ,Nat.cast_succ]
      nlinarith
  · intro r hr
    have h : 1+(2:ℝ)/3 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have w := (one_add_mul_le_pow (a:=(2:ℝ)/3) (by norm_num) r).trans_lt
      (pow_lt_pow_left₀ h (by norm_num) (by omega))
    linarith
  · intro r hr
    have h : 1+(4:ℝ)/5 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have w := (one_add_mul_le_pow (a:=(4:ℝ)/5) (by norm_num) r).trans_lt
      (pow_lt_pow_left₀ h (by norm_num) (by omega))
    linarith

def claim_27 : Prop := ∀ l : ℕ, Odd l →
    mass (Cn (2*l)) = mass (Cn l)*mass (Cn 2) ∧
    mass (Cn l)*mass (Cn 2) < (2:ℝ)/3 * Real.sqrt l * (1+1/2) ∧
    (2:ℝ)/3 * Real.sqrt l * (1+1/2) = Real.sqrt l ∧
    Real.sqrt l = Real.sqrt ((2*l:ℕ):ℝ) / Real.sqrt 2 ∧
    Real.sqrt ((2*l:ℕ):ℝ) / Real.sqrt 2 < (3:ℝ)/4 * Real.sqrt ((2*l:ℕ):ℝ)

theorem refute_claim_27 : ¬ claim_27 := by
  intro h
  have k := (h 3 (by decide)).2.1
  rw [prime_cn_mass Nat.prime_two,prime_cn_mass Nat.prime_three] at k
  norm_num at k
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

def claim_28 : Prop := ∀ (G : Type) [CommGroup G] [Finite G] (n p t l : ℕ), Nat.card G = n →
    ¬IsCyclic G → Odd n → greatestFactor n p → n = 2^t*l → Nat.Coprime 2 l →
    mass (Cn n) / mass G ≤ 1/((p:ℝ)-1) → 1/((p:ℝ)-1) ≥ (2+(t:ℝ))/(3+t)

theorem refute_claim_28 : ¬ claim_28 := by
  intro h
  have ne : ¬IsCyclic (Cn 3 × Cn 3 × Cn 3) :=
    fun hi => cn_square_not_cyclic Nat.prime_three (Group.isCyclic_prod_iff.mp hi).2.1
  have k := h _ 27 3 0 27 (by rw [Nat.card_prod,Nat.card_prod,cn_card]) ne
    (by decide) (prime_top (a:=3) Nat.prime_three (by decide)) (by decide) (by decide)
  rw [odd_counter.1,odd_counter.2] at k
  norm_num at k

theorem minimal_block_attained (p a : ℕ) (hp : p.Prime) :
    mass (Cn p × Cn (p^a)) = extremum p (a+1) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hh : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [mass_extra_prime hp (cn_card (p^a)),prove_claim_16 _ _ hp]
  unfold extremum
  push_cast
  field_simp
  ring

theorem two_part_evaluation (l a : ℕ) (hl : Odd l) :
    mass (Cn (2*l) × Cn (2^a)) = ((a:ℝ)+3/2)*mass (Cn l) := by
  have _ : NeZero l := ⟨hl.pos.ne'⟩
  have cop := Nat.coprime_two_left.mpr hl
  have h : Nat.Coprime (Nat.card (Cn l)) (Nat.card (Cn 2)) := by
    rw [cn_card,cn_card]
    exact cop.symm
  have _ : IsCyclic (Cn l × Cn 2) := Group.isCyclic_prod_iff.mpr ⟨inferInstance,inferInstance,h⟩
  let e : Cn (2*l) ≃* Cn l × Cn 2 := mulEquivOfCyclicCardEq (by
    rw [Nat.card_prod,cn_card,cn_card,cn_card,mul_comm])
  let r : Cn (2*l) × Cn (2^a) ≃* Cn l × Cn 2 × Cn (2^a) :=
    (e.prodCongr (MulEquiv.refl _)).trans MulEquiv.prodAssoc
  have co : Nat.Coprime (Nat.card (Cn l)) (Nat.card (Cn 2 × Cn (2^a))) := by
    rw [Nat.card_prod,cn_card,cn_card,cn_card]
    exact cop.symm.mul_right (cop.symm.pow_right a)
  rw [mass_equiv r,(prove_claim_9 _ _).2.mpr co,minimal_block_attained _ _ Nat.prime_two]
  unfold extremum
  push_cast
  ring

theorem equality_parameter (n t l : ℕ) (hl : Odd l) (e : n = 2^t*l) :
    (∃ (G : Type) (_ : CommGroup G) (_ : Finite G),
     Nat.card G = n ∧ ¬IsCyclic G ∧ mass G = (3+(t:ℝ))/(2+t)*mass (Cn n)) ↔ t = 2 := by
  constructor
  · rintro ⟨G,_,_,hn,nc,h⟩
    by_contra ne
    exact ((sharp_minimum prove_claim_1 G n t l hn nc e (Nat.coprime_two_left.mpr hl)).2 ne).ne h.symm
  · intro u
    subst t
    have _ : NeZero l := ⟨hl.pos.ne'⟩
    refine ⟨Cn (2*l) × Cn (2^1),inferInstance,inferInstance,?_,?_,?_⟩
    · rw [Nat.card_prod,cn_card,cn_card,e]
      ring
    · intro k
      have h := (Group.isCyclic_prod_iff.mp k).2.2
      rw [cn_card,cn_card,pow_one] at h
      exact Nat.prime_two.ne_one (h.symm.eq_one_of_dvd (dvd_mul_right _ _))
    · rw [two_part_evaluation _ _ hl,prove_claim_3 n 2 l hl e]
      push_cast
      ring

end Audit.A3995
