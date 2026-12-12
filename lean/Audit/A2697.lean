import Mathlib

set_option autoImplicit false

namespace Audit.A2697

/-- Power counting from the identity element, for an explicit multiplication. -/
def mulPowB {B : Type*} [Zero B] (mul : B → B → B) (x : B) : ℕ → B
  | 0 => 0
  | n + 1 => mul x (mulPowB mul x n)

/-- Multiplicative order for an explicit multiplication, zero when no positive power hits zero. -/
noncomputable def mulOrderB {B : Type*} [Zero B] (mul : B → B → B) (x : B) : ℕ :=
  @dite ℕ (∃ n : ℕ, 0 < n ∧ mulPowB mul x n = 0) (Classical.propDecidable _)
    (fun h => @Nat.find (fun n => 0 < n ∧ mulPowB mul x n = 0)
      (fun n => Classical.propDecidable _) h)
    (fun _ => 0)

theorem mulOrderB_le {B : Type*} [Zero B] (mul : B → B → B) (x : B) {n : ℕ}
    (hn : 0 < n) (hx : mulPowB mul x n = 0) : mulOrderB mul x ≤ n := by
  have hex : ∃ k : ℕ, 0 < k ∧ mulPowB mul x k = 0 := ⟨n, hn, hx⟩
  unfold mulOrderB
  rw [dif_pos hex]
  exact @Nat.find_min' (fun k => 0 < k ∧ mulPowB mul x k = 0)
    (fun k => Classical.propDecidable _) hex n ⟨hn, hx⟩

theorem mulOrderB_pos {B : Type*} [Zero B] (mul : B → B → B) (x : B)
    (hex : ∃ n : ℕ, 0 < n ∧ mulPowB mul x n = 0) : 0 < mulOrderB mul x := by
  unfold mulOrderB
  rw [dif_pos hex]
  exact (@Nat.find_spec (fun n => 0 < n ∧ mulPowB mul x n = 0)
    (fun n => Classical.propDecidable _) hex).1

theorem mulOrderB_zero_eq_one {B : Type*} [Zero B] (mul : B → B → B)
    (h1 : mulPowB mul (0 : B) 1 = 0) : mulOrderB mul 0 = 1 := by
  have hex : ∃ n : ℕ, 0 < n ∧ mulPowB mul (0 : B) n = 0 := ⟨1, one_pos, h1⟩
  have hle := mulOrderB_le mul 0 one_pos h1
  have hpos := mulOrderB_pos mul 0 hex
  omega

/-- Left brace multiplication on an additive commutative group, with the printed distributivity rule. -/
def isBraceMul {B : Type*} [AddCommGroup B] (mul : B → B → B) : Prop :=
  (∀ a : B, mul 0 a = a) ∧ (∀ a : B, mul a 0 = a) ∧
    (∀ a b c : B, mul (mul a b) c = mul a (mul b c)) ∧
    (∀ a : B, ∃ b : B, mul a b = 0) ∧
    ∀ a b c : B, mul a (b + c) + a = mul a b + mul a c

/-- The left translation map from the paper, as a plain function. -/
def lamFunB {B : Type*} [AddCommGroup B] (mul : B → B → B) (g h : B) : B :=
  mul g h - g

/-- Product in the holomorph, on pairs of an element and an additive self equivalence. -/
def holMulB {A : Type*} [AddCommGroup A] (x y : A × (A ≃+ A)) : A × (A ≃+ A) :=
  (x.1 + x.2 y.1, y.2.trans x.2)

/-- Inverse in the holomorph. -/
def holInvB {A : Type*} [AddCommGroup A] (x : A × (A ≃+ A)) : A × (A ≃+ A) :=
  (-(x.2.symm x.1), x.2.symm)

/-- Subgroup predicate inside the holomorph, with explicit product and inverse. -/
def isHolSubB {A : Type*} [AddCommGroup A] (H : Set (A × (A ≃+ A))) : Prop :=
  ((0, AddEquiv.refl A) : A × (A ≃+ A)) ∈ H ∧
    (∀ x ∈ H, ∀ y ∈ H, holMulB x y ∈ H) ∧
    ∀ x ∈ H, holInvB x ∈ H

/-- Regular subgroup predicate, with the action value written out. -/
def isRegularB {A : Type*} [AddCommGroup A] (H : Set (A × (A ≃+ A))) : Prop :=
  isHolSubB H ∧ ∀ w : A, ∃! x : A × (A ≃+ A), x ∈ H ∧ x.1 + x.2 w = 0

/-- Graph of the left translation maps. -/
def lamGraphB {A : Type*} [AddCommGroup A] (mul : A → A → A) : Set (A × (A ≃+ A)) :=
  {p | ∀ h : A, p.2 h = mul p.1 h - p.1}

/-- Iterated composition of an additive endomorphism. -/
def endoPowB {A : Type*} [AddCommGroup A] (T : AddMonoidHom A A) : ℕ → AddMonoidHom A A
  | 0 => AddMonoidHom.id A
  | n + 1 => T.comp (endoPowB T n)

/-- Powers for an explicit group multiplication with named identity. -/
def mulPowE {G : Type*} (mul : G → G → G) (e x : G) : ℕ → G
  | 0 => e
  | n + 1 => mul x (mulPowE mul e x n)

/-- Group axioms for an explicit multiplication with named identity. -/
def isGroupOpB {G : Type*} (mul : G → G → G) (e : G) : Prop :=
  (∀ a : G, mul e a = a) ∧ (∀ a : G, mul a e = a) ∧
    (∀ a b c : G, mul (mul a b) c = mul a (mul b c)) ∧
    ∀ a : G, ∃ b : G, mul a b = e ∧ mul b a = e

/-- Strictly upper triangular predicate for matrices. -/
def isStrictUTB {n : ℕ} {R : Type*} [Zero R] (N : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, ¬ i < j → N i j = 0

theorem lam_add_aux {B : Type*} [AddCommGroup B] {mul : B → B → B}
    (hB : isBraceMul mul) (a b c : B) :
    lamFunB mul a (b + c) = lamFunB mul a b + lamFunB mul a c := by
  obtain ⟨h0l, h0r, hass, hinv, hax⟩ := hB
  have h1 : mul a (b + c) = mul a b + mul a c - a := by
    rw [← hax a b c]
    abel
  unfold lamFunB
  rw [h1]
  abel

theorem lam_mul_aux {B : Type*} [AddCommGroup B] {mul : B → B → B}
    (hB : isBraceMul mul) (a b c : B) :
    lamFunB mul (mul a b) c = lamFunB mul a (lamFunB mul b c) := by
  obtain ⟨h0l, h0r, hass, hinv, hax⟩ := hB
  have key := hax a (lamFunB mul b c) b
  have hsum : lamFunB mul b c + b = mul b c := by
    unfold lamFunB
    exact sub_add_cancel _ _
  rw [hsum] at key
  have h2 : mul a (lamFunB mul b c) = mul a (mul b c) + a - mul a b := by
    rw [key]
    abel
  have e1 : lamFunB mul (mul a b) c = mul a (mul b c) - mul a b := by
    unfold lamFunB
    rw [hass a b c]
  have e2 : lamFunB mul a (lamFunB mul b c) = mul a (lamFunB mul b c) - a := rfl
  rw [e1, e2, h2]
  abel

theorem binom_aux {n p : ℕ} (hp : Nat.Prime p)
    (N : Matrix (Fin n) (Fin n) (ZMod p)) : (1 + N) ^ p = 1 + N ^ p := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hn : n = 0
  · subst hn
    exact Subsingleton.elim _ _
  · haveI : CharP (Matrix (Fin n) (Fin n) (ZMod p)) p := by
      refine ⟨fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
      · obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
        have hdiag : (k : Matrix (Fin n) (Fin n) (ZMod p)) i i = 0 := by
          rw [hk]
          simp
        simp only [Matrix.natCast_apply, Matrix.zero_apply, if_pos rfl] at hdiag
        exact (CharP.cast_eq_zero_iff (ZMod p) p k).mp hdiag
      · ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.natCast_apply, Matrix.zero_apply, if_pos rfl]
          exact (CharP.cast_eq_zero_iff (ZMod p) p k).mpr hk
        · simp [Matrix.natCast_apply, hij]
    have hc : Commute (1 : Matrix (Fin n) (Fin n) (ZMod p)) N := by
      simp [Commute, SemiconjBy]
    have h := add_pow_char_of_commute p hc
    rw [one_pow] at h
    exact h

theorem nilp_entry_aux {R : Type*} [Ring R] {n : ℕ} {N : Matrix (Fin n) (Fin n) R}
    (hN : isStrictUTB N) : ∀ k : ℕ, ∀ i j : Fin n, j.val < i.val + k → (N ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hj
    have hij : i ≠ j := by
      intro h
      rw [h] at hj
      simp at hj
    simp [Matrix.one_apply, hij]
  | succ k ih =>
    intro i j hj
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l.val < i.val + k
    · rw [ih i l hl]
      simp
    · have h2 : ¬ l < j := by
        intro hlt
        have hltv : l.val < j.val := hlt
        omega
      rw [hN l j h2]
      simp

theorem nilp_aux {R : Type*} [Ring R] {m : ℕ} {N : Matrix (Fin (m + 1)) (Fin (m + 1)) R}
    (hN : isStrictUTB N) : N ^ (m + 1) = 0 := by
  ext i j
  apply nilp_entry_aux hN (m + 1) i j
  have hj := j.2
  omega

theorem uexp_aux {p m : ℕ} (hp : Nat.Prime p) (hm : m < p)
    {N : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod p)} (hN : isStrictUTB N) :
    (1 + N) ^ p = 1 := by
  rw [binom_aux hp N]
  have hnp : N ^ p = 0 := by
    have heq : N ^ p = N ^ (m + 1) * N ^ (p - (m + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    rw [heq, nilp_aux hN, zero_mul]
  rw [hnp, add_zero]

theorem hockey_aux (p j : ℕ) : ∑ i ∈ Finset.Ico j p, i.choose j = p.choose (j + 1) := by
  induction p with
  | zero =>
    rw [Finset.Ico_eq_empty (by omega)]
    simp
  | succ p ih =>
    by_cases hj : j ≤ p
    · rw [Finset.sum_Ico_succ_top hj, ih]
      have h := Nat.choose_succ_succ p j
      simp only [Nat.succ_eq_add_one] at h
      omega
    · rw [Finset.Ico_eq_empty (by omega)]
      simp [Nat.choose_eq_zero_of_lt (show p + 1 < j + 1 by omega)]

theorem hockey_main_aux (p n : ℕ) (T : Matrix (Fin n) (Fin n) ℤ) :
    (∑ i ∈ Finset.range p, (1 + T) ^ i) =
      ((p : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) +
        ∑ k ∈ Finset.Icc 1 (p - 1), ((p.choose (k + 1) : ℤ)) • T ^ k := by
  have hcomm : Commute T (1 : Matrix (Fin n) (Fin n) ℤ) := by
    simp [Commute, SemiconjBy]
  have hexp : ∀ i : ℕ, (1 + T) ^ i =
      ∑ j ∈ Finset.range (i + 1), ((i.choose j : ℤ)) • T ^ j := by
    intro i
    rw [add_comm (1 : Matrix (Fin n) (Fin n) ℤ) T, hcomm.add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp only [one_pow, mul_one]
    rw [zsmul_eq_mul, Int.cast_natCast]
    exact (Nat.cast_commute (i.choose j) (T ^ j)).eq.symm
  have step1 : (∑ i ∈ Finset.range p, (1 + T) ^ i) =
      ∑ j ∈ Finset.range p, ((p.choose (j + 1) : ℤ)) • T ^ j := by
    have hA : ∀ i : ℕ, i < p →
        (∑ j ∈ Finset.range (i + 1), ((i.choose j : ℤ)) • T ^ j) =
          ∑ j ∈ Finset.range p, (if j ≤ i then ((i.choose j : ℤ)) • T ^ j else 0) := by
      intro i hi
      have hsub : Finset.range (i + 1) ⊆ Finset.range p := by
        intro x hx
        simp only [Finset.mem_range] at hx ⊢
        omega
      rw [Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro j hj
        by_cases hji : j ≤ i
        · rw [if_pos hji]
        · rw [if_neg hji]
          simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hji)]
      · intro j hj hjnot
        have hij : i < j := by
          simp only [Finset.mem_range] at hjnot
          omega
        simp [Nat.choose_eq_zero_of_lt hij]
    calc (∑ i ∈ Finset.range p, (1 + T) ^ i)
        = ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p,
            (if j ≤ i then ((i.choose j : ℤ)) • T ^ j else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hexp i]
          simp only [Finset.mem_range] at hi
          exact hA i hi
      _ = ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range p,
            (if j ≤ i then ((i.choose j : ℤ)) • T ^ j else 0) := Finset.sum_comm
      _ = ∑ j ∈ Finset.range p, ((p.choose (j + 1) : ℤ)) • T ^ j := by
          apply Finset.sum_congr rfl
          intro j _
          have hfilter : (Finset.range p).filter (fun i => j ≤ i) = Finset.Ico j p := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨h2, h1⟩
            · rintro ⟨h1, h2⟩
              exact ⟨h2, h1⟩
          have e1 : (∑ i ∈ Finset.range p,
                (if j ≤ i then ((i.choose j : ℤ)) • T ^ j else 0)) =
              ∑ i ∈ Finset.Ico j p, ((i.choose j : ℤ)) • T ^ j := by
            rw [← Finset.sum_filter, hfilter]
          have e2 : (∑ i ∈ Finset.Ico j p, ((i.choose j : ℤ)) • T ^ j) =
              ((p.choose (j + 1) : ℤ)) • T ^ j := by
            rw [← Finset.sum_smul]
            have hcast : (∑ i ∈ Finset.Ico j p, ((i.choose j : ℤ))) =
                ((p.choose (j + 1) : ℤ)) := by
              rw [← Nat.cast_sum, hockey_aux p j]
            rw [hcast]
          rw [e1, e2]
  rw [step1]
  cases p with
  | zero =>
    simp
  | succ q =>
    rw [Finset.sum_range_succ']
    have hIcc : Finset.Icc 1 (q + 1 - 1) = Finset.Ico 1 (q + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [add_comm, hIcc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    rw [show ((q + 1 : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) =
      (((q + 1).choose (0 + 1) : ℤ)) • T ^ 0 by simp [Nat.choose_one_right]]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hexp1 : (1 + k) + 1 = k + 1 + 1 := by omega
    have hexp2 : (1 + k) = k + 1 := by omega
    rw [hexp1, hexp2]

/-- Proposition 2.3 from the paper: braces with fixed additive group match regular subgroups. -/
def claim_1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] (mul : A → A → A), isBraceMul mul →
    isRegularB (lamGraphB mul) ∧
    (∀ H : Set (A × (A ≃+ A)), isRegularB H →
      ∃! mulH : A → A → A, isBraceMul mulH ∧ lamGraphB mulH = H) ∧
    ∀ (mul2 : A → A → A), isBraceMul mul2 → ∀ φ : A ≃+ A,
      ((∀ a b : A, φ (mul a b) = mul2 (φ a) (φ b)) →
        ∀ x ∈ lamGraphB mul2, ∃ y ∈ lamGraphB mul,
          x = holMulB (holMulB ((0, φ) : A × (A ≃+ A)) y) (holInvB ((0, φ) : A × (A ≃+ A)))) ∧
      ((∀ x ∈ lamGraphB mul2, ∃ y ∈ lamGraphB mul,
          x = holMulB (holMulB ((0, φ) : A × (A ≃+ A)) y) (holInvB ((0, φ) : A × (A ≃+ A)))) →
        ∀ a b : A, φ (mul a b) = mul2 (φ a) (φ b))

/-- Proposition 2.4 from the paper: the translation graph map is a monomorphism. -/
def claim_2 : Prop :=
  ∀ (B : Type) [AddCommGroup B] (mul : B → B → B), isBraceMul mul →
    ∃ F : B → (B × (B ≃+ B)), Function.Injective F ∧
      (∀ g : B, (F g).1 = g ∧ ∀ h : B, (F g).2 h = mul g h - g) ∧
      ∀ g h : B, F (mul g h) = holMulB (F g) (F h)

/-- Theorem 2.5 from the paper: equality of additive and multiplicative orders. -/
def claim_3 : Prop :=
  ∀ (p : ℕ), Nat.Prime p → ∀ (m : ℕ), 0 < m → ∀ (α : Fin m → ℕ),
    (∀ i : Fin m, 1 ≤ α i) → Monotone α →
    ∀ (B : Type) [AddCommGroup B] [Finite B] (mul : B → B → B), isBraceMul mul →
      Nonempty (B ≃+ (∀ i : Fin m, ZMod (p ^ α i))) → m + 2 ≤ p →
      (∀ x : B, mulOrderB mul x = addOrderOf x) ∧
      ((∀ a b : B, mul a b = mul b a) →
        ∃ f : B → B, Function.Bijective f ∧ ∀ a b : B, f (mul a b) = f a + f b) ∧
      ∀ (n : ℕ), Nat.card B = p ^ n → n + 2 ≤ p →
        ∀ x : B, mulOrderB mul x = addOrderOf x

/-- Lemma 2.5.1 from the paper, exactly as printed. -/
def claim_4 : Prop :=
  ∀ (p : ℕ), Nat.Prime p → ∀ (B : Type) [AddCommGroup B] [Finite B]
    (mul : B → B → B), isBraceMul mul →
    ∀ (m : ℕ), Nonempty (B ≃+ (Fin m → ZMod p)) → m + 1 ≤ p →
      ∀ x : B, mulOrderB mul x = p ∧ addOrderOf x = p

/-- Lemma 2.5.2 from the paper. -/
def claim_5 : Prop :=
  ∀ (p : ℕ), Nat.Prime p → ∀ (m : ℕ) (α : Fin m → ℕ),
    (∀ i : Fin m, 1 ≤ α i) → Monotone α →
    ∀ M : (∀ i : Fin m, ZMod (p ^ α i)) ≃+ (∀ i : Fin m, ZMod (p ^ α i)),
      (∃ k : ℕ, endoPowB M.toAddMonoidHom (p ^ k) = AddMonoidHom.id _ ∧
        (k = 0 ∨ endoPowB M.toAddMonoidHom (p ^ (k - 1)) ≠ AddMonoidHom.id _)) →
      ∃ N : AddMonoidHom (∀ i : Fin m, ZMod (p ^ α i)) (∀ i : Fin m, ZMod (p ^ α i)),
        endoPowB (M.toAddMonoidHom - AddMonoidHom.id _) m = p • N

/-- Theorem 3.1 from the paper, the group counterexample. -/
def claim_6 : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ 12 ≤ p ∧
    ∃ (e : Fin (p ^ 10)) (mulG : Fin (p ^ 10) → Fin (p ^ 10) → Fin (p ^ 10)),
      isGroupOpB mulG e ∧
      (∀ x : Fin (p ^ 10), mulPowE mulG e x p = e) ∧
      (∃ x : Fin (p ^ 10), x ≠ e) ∧
      ¬ ∃ Δ : Fin (p ^ 10) → Matrix.GeneralLinearGroup (Fin 11) (ZMod p),
        (∀ a b : Fin (p ^ 10), Δ (mulG a b) = Δ a * Δ b) ∧
        Δ e = 1 ∧ Function.Injective Δ

/-- Theorem 3.3 from the paper, the Lie algebra counterexample. -/
def claim_7 : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ 12 ≤ p ∧
    ∃ br : (Fin 10 → ZMod p) → (Fin 10 → ZMod p) → (Fin 10 → ZMod p),
      (∀ x y : Fin 10 → ZMod p, br x y = -br y x) ∧
      (∀ x y z : Fin 10 → ZMod p, br x (br y z) + br y (br z x) + br z (br x y) = 0) ∧
      (∀ x x' y : Fin 10 → ZMod p, br (x + x') y = br x y + br x' y) ∧
      (∀ x y y' : Fin 10 → ZMod p, br x (y + y') = br x y + br x y') ∧
      (∀ (c : ZMod p) (x y : Fin 10 → ZMod p), br (c • x) y = c • br x y) ∧
      (∀ (c : ZMod p) (x y : Fin 10 → ZMod p), br x (c • y) = c • br x y) ∧
      ¬ ∃ ρ : (Fin 10 → ZMod p) → Matrix (Fin 11) (Fin 11) (ZMod p),
        (∀ x : Fin 10 → ZMod p, isStrictUTB (ρ x)) ∧
        (∀ x y : Fin 10 → ZMod p, ρ (x + y) = ρ x + ρ y) ∧
        (∀ (c : ZMod p) (x : Fin 10 → ZMod p), ρ (c • x) = c • ρ x) ∧
        (∀ x y : Fin 10 → ZMod p, ρ (br x y) = ρ x * ρ y - ρ y * ρ x) ∧
        Function.Injective ρ

/-- Left translations are additive, a step from the proof of Proposition 2.4. -/
def claim_8 : Prop :=
  ∀ (B : Type) [AddCommGroup B] (mul : B → B → B), isBraceMul mul →
    ∀ a b c : B, lamFunB mul a (b + c) = lamFunB mul a b + lamFunB mul a c

/-- Left translations compose multiplicatively, a step from the proof of Proposition 2.4. -/
def claim_9 : Prop :=
  ∀ (B : Type) [AddCommGroup B] (mul : B → B → B), isBraceMul mul →
    ∀ a b c : B, lamFunB mul (mul a b) c = lamFunB mul a (lamFunB mul b c)

/-- Binomial step in the proof of Lemma 2.5.1. -/
def claim_10 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p →
    ∀ N : Matrix (Fin n) (Fin n) (ZMod p), (1 + N) ^ p = 1 + N ^ p

/-- Nilpotency step in the proof of Lemma 2.5.1. -/
def claim_11 : Prop :=
  ∀ (R : Type*) [Ring R] (m : ℕ) (N : Matrix (Fin (m + 1)) (Fin (m + 1)) R),
    isStrictUTB N → N ^ (m + 1) = 0

/-- Exponent step in the proof of Lemma 2.5.1. -/
def claim_12 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → m < p →
    ∀ N : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod p),
      isStrictUTB N → (1 + N) ^ p = 1

/-- Part four wording after the displayed relations, read literally. -/
def claim_13 : Prop :=
  ∀ br : (Fin 10 → ℤ) → (Fin 10 → ℤ) → (Fin 10 → ℤ),
    (∀ x y : Fin 10 → ℤ, br x y = -br y x) →
    br (Pi.single 0 1) (Pi.single 1 1) = Pi.single 2 1 →
    (∀ i j : Fin 10, j < i → br (Pi.single i 1) (Pi.single j 1) = 0) → False

/-- Basis bracket table from the displayed relations in part four, intended reading. -/
def tabZ (i j : Fin 10) : Fin 10 → ℤ :=
  match i.val, j.val with
  | 0, 1 => ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
  | 0, 2 => ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
  | 0, 3 => ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
  | 0, 4 => ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
  | 0, 5 => ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
  | 0, 6 => ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
  | 0, 7 => ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
  | 0, 8 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 1, 2 => ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0]
  | 1, 3 => ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0]
  | 1, 4 => ![0, 0, 0, 0, 0, 0, 2, 3, 25, 0]
  | 1, 5 => ![0, 0, 0, 0, 0, 0, 0, 3, 5, 50]
  | 1, 6 => ![0, 0, 0, 0, 0, 0, 0, 0, 7, 5]
  | 1, 7 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 14]
  | 1, 8 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1]
  | 2, 3 => ![0, 0, 0, 0, 0, 0, -1, -2, -25, 0]
  | 2, 4 => ![0, 0, 0, 0, 0, 0, 0, -1, -2, -25]
  | 2, 5 => ![0, 0, 0, 0, 0, 0, 0, 0, -4, 0]
  | 2, 6 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, -7]
  | 2, 7 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 3, 4 => ![0, 0, 0, 0, 0, 0, 0, 0, 3, -2]
  | 3, 5 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 3, 6 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1]
  | 4, 5 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | _, _ => 0

/-- Antisymmetric extension of the table. -/
def bbZ (i j : Fin 10) : Fin 10 → ℤ :=
  if i < j then tabZ i j else if j < i then -tabZ j i else 0

/-- Bilinear extension of the basis bracket. -/
def brZ (x y : Fin 10 → ℤ) : Fin 10 → ℤ :=
  ∑ i : Fin 10, ∑ j : Fin 10, (x i * y j) • bbZ i j

/-- Standard basis vectors. -/
def eZ (i : Fin 10) : Fin 10 → ℤ := Pi.single i 1

theorem vec_eq_sumZ (x : Fin 10 → ℤ) : x = ∑ i : Fin 10, (x i) • eZ i := by
  ext j
  simp [eZ, Pi.single_apply, Finset.sum_apply]

/-- Determined by two basis values, a step from the proof of Theorem 3.3. -/
def claim_14 : Prop :=
  ∀ (W : Type) [AddCommGroup W] (brW : W → W → W) (f g : (Fin 10 → ℤ) → W),
    (∀ x y : Fin 10 → ℤ, f (x + y) = f x + f y) →
    (∀ (c : ℤ) (x : Fin 10 → ℤ), f (c • x) = c • f x) →
    (∀ x y : Fin 10 → ℤ, f (brZ x y) = brW (f x) (f y)) →
    (∀ x y : Fin 10 → ℤ, g (x + y) = g x + g y) →
    (∀ (c : ℤ) (x : Fin 10 → ℤ), g (c • x) = c • g x) →
    (∀ x y : Fin 10 → ℤ, g (brZ x y) = brW (g x) (g y)) →
    f (eZ 0) = g (eZ 0) → f (eZ 1) = g (eZ 1) → f = g

/-- Power expansion in the proof of Theorem 2.5. -/
def claim_15 : Prop :=
  ∀ (p n : ℕ) (T : Matrix (Fin n) (Fin n) ℤ),
    (∑ i ∈ Finset.range p, (1 + T) ^ i) =
      ((p : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) +
        ∑ k ∈ Finset.Icc 1 (p - 1), ((p.choose (k + 1) : ℤ)) • T ^ k

theorem prove_claim_8 : claim_8 := by
  intro B _ mul hB a b c
  exact lam_add_aux hB a b c

theorem prove_claim_9 : claim_9 := by
  intro B _ mul hB a b c
  exact lam_mul_aux hB a b c

theorem prove_claim_10 : claim_10 := by
  intro p n hp N
  exact binom_aux hp N

theorem prove_claim_11 : claim_11 := by
  intro R _ m N hN
  exact nilp_aux hN

theorem prove_claim_12 : claim_12 := by
  intro p m hp hm N hN
  exact uexp_aux hp hm hN

theorem prove_claim_2 : claim_2 := by
  intro B _ mul hB
  have hBcopy := hB
  obtain ⟨h0l, h0r, hass, hinv, hax⟩ := hB
  have hinv2 : ∀ a : B, ∃ b : B, mul a b = 0 ∧ mul b a = 0 := by
    intro a
    obtain ⟨b, hb⟩ := hinv a
    obtain ⟨c, hc⟩ := hinv b
    have hca : c = a := by
      calc c = mul 0 c := (h0l c).symm
        _ = mul (mul a b) c := by rw [hb]
        _ = mul a (mul b c) := hass a b c
        _ = mul a 0 := by rw [hc]
        _ = a := h0r a
    exact ⟨b, hb, by rw [← hca]; exact hc⟩
  choose invB hinvB using hinv2
  have hlam0 : ∀ h : B, lamFunB mul 0 h = h := by
    intro h
    unfold lamFunB
    rw [h0l h]
    simp
  let lamE : B → (B ≃+ B) := fun g =>
    { toFun := lamFunB mul g
      invFun := lamFunB mul (invB g)
      left_inv := by
        intro h
        have hmul := lam_mul_aux hBcopy (invB g) g h
        rw [(hinvB g).2] at hmul
        rw [hlam0 h] at hmul
        exact hmul.symm
      right_inv := by
        intro h
        have hmul := lam_mul_aux hBcopy g (invB g) h
        rw [(hinvB g).1] at hmul
        rw [hlam0 h] at hmul
        exact hmul.symm
      map_add' := fun b c => lam_add_aux hBcopy g b c }
  refine ⟨fun g => (g, lamE g), ?_, ?_, ?_⟩
  · intro g1 g2 hgg
    exact congrArg Prod.fst hgg
  · intro g
    refine ⟨rfl, fun h => rfl⟩
  · intro g h
    apply Prod.ext
    · show mul g h = g + lamFunB mul g h
      unfold lamFunB
      rw [add_sub_cancel]
    · apply AddEquiv.ext
      intro t
      show lamFunB mul (mul g h) t = lamFunB mul g (lamFunB mul h t)
      exact lam_mul_aux hBcopy g h t

theorem refute_claim_4 : ¬ claim_4 := by
  intro hclaim
  have hbrace : isBraceMul (fun a b : Fin 1 → ZMod 2 => a + b) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a
      simp
    · intro a
      simp
    · intro a b c
      simp [add_assoc]
    · intro a
      exact ⟨-a, add_neg_cancel a⟩
    · intro a b c
      dsimp only
      abel
  have hspec := hclaim 2 (by norm_num) (Fin 1 → ZMod 2)
    (fun a b : Fin 1 → ZMod 2 => a + b) hbrace 1 ⟨AddEquiv.refl _⟩ (by norm_num) 0
  have hpow : mulPowB (fun a b : Fin 1 → ZMod 2 => a + b) 0 1 = 0 := by
    simp [mulPowB]
  have horder := mulOrderB_zero_eq_one (fun a b : Fin 1 → ZMod 2 => a + b) hpow
  rw [horder] at hspec
  norm_num at hspec

theorem prove_claim_13 : claim_13 := by
  intro br hskew h01 hword
  have h10 := hword 1 0 (by decide)
  rw [hskew] at h10
  rw [h01] at h10
  have hcoord := congrFun h10 2
  simp at hcoord
theorem prove_claim_14 : claim_14 := by
  intro W _ brW f g hfadd hfsmul hfbr hgadd hgsmul hgbr h0 h1
  have hf0 : f 0 = 0 := by
    have h2 := hfadd 0 0
    rw [add_zero] at h2
    exact add_eq_left.mp h2.symm
  have hg0 : g 0 = 0 := by
    have h2 := hgadd 0 0
    rw [add_zero] at h2
    exact add_eq_left.mp h2.symm
  have hfS : ∀ (s : Finset (Fin 10)) (u : Fin 10 → Fin 10 → ℤ),
      f (∑ i ∈ s, u i) = ∑ i ∈ s, f (u i) := by
    intro s u
    induction s using Finset.induction with
    | empty =>
      simp [hf0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hfadd, ih]
  have hgS : ∀ (s : Finset (Fin 10)) (u : Fin 10 → Fin 10 → ℤ),
      g (∑ i ∈ s, u i) = ∑ i ∈ s, g (u i) := by
    intro s u
    induction s using Finset.induction with
    | empty =>
      simp [hg0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hgadd, ih]
  have hv1 : brZ (eZ 0) (eZ 1) = eZ 2 := by decide
  have hv2 : brZ (eZ 0) (eZ 2) = eZ 3 := by decide
  have hv3 : brZ (eZ 0) (eZ 3) = eZ 4 := by decide
  have hv4 : brZ (eZ 0) (eZ 4) = eZ 5 := by decide
  have hv5 : brZ (eZ 0) (eZ 5) = eZ 6 := by decide
  have hv6 : brZ (eZ 0) (eZ 6) = eZ 7 := by decide
  have hv7 : brZ (eZ 0) (eZ 7) = eZ 8 := by decide
  have hv8 : brZ (eZ 0) (eZ 8) = eZ 9 := by decide
  have h2 : f (eZ 2) = g (eZ 2) := by
    rw [← hv1, hfbr, hgbr, h0, h1]
  have h3 : f (eZ 3) = g (eZ 3) := by
    rw [← hv2, hfbr, hgbr, h0, h2]
  have h4 : f (eZ 4) = g (eZ 4) := by
    rw [← hv3, hfbr, hgbr, h0, h3]
  have h5 : f (eZ 5) = g (eZ 5) := by
    rw [← hv4, hfbr, hgbr, h0, h4]
  have h6 : f (eZ 6) = g (eZ 6) := by
    rw [← hv5, hfbr, hgbr, h0, h5]
  have h7 : f (eZ 7) = g (eZ 7) := by
    rw [← hv6, hfbr, hgbr, h0, h6]
  have h8 : f (eZ 8) = g (eZ 8) := by
    rw [← hv7, hfbr, hgbr, h0, h7]
  have h9 : f (eZ 9) = g (eZ 9) := by
    rw [← hv8, hfbr, hgbr, h0, h8]
  have hbasis : ∀ i : Fin 10, f (eZ i) = g (eZ i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
  funext x
  calc f x = f (∑ i : Fin 10, (x i) • eZ i) := by
        nth_rewrite 1 [vec_eq_sumZ x]
        rfl
    _ = ∑ i : Fin 10, f ((x i) • eZ i) := hfS Finset.univ _
    _ = ∑ i : Fin 10, (x i) • f (eZ i) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hfsmul (x i) (eZ i)
    _ = ∑ i : Fin 10, (x i) • g (eZ i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hbasis i]
    _ = ∑ i : Fin 10, g ((x i) • eZ i) := by
          apply Finset.sum_congr rfl
          intro i _
          exact (hgsmul (x i) (eZ i)).symm
    _ = g (∑ i : Fin 10, (x i) • eZ i) := (hgS Finset.univ _).symm
    _ = g x := by rw [← vec_eq_sumZ x]

theorem prove_claim_15 : claim_15 := by
  intro p n T
  exact hockey_main_aux p n T

end Audit.A2697
