import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3784

open Polynomial

/-- Euclidean dual code. -/
def dualCode {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  { carrier := { c' : Fin n → F | ∀ c ∈ C, ∑ i : Fin n, c' i * c i = 0 }
    add_mem' := fun {x y} hx hy c hc => by
      simp only [Set.mem_setOf_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [hx c hc, hy c hc, add_zero]
    zero_mem' := fun c _ => by simp
    smul_mem' := fun a {x} hx c hc => by
      simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [hx c hc, mul_zero] }

/-- TGRS code: codewords (v_1 f(α_1), ..., v_n f(α_n)) with
f = Σ_{i<k} a_i x^i + η a_h x^(k-1+t) (the twist term is present when h < k). -/
def tgrsCode {F : Type} [Field F] {n : ℕ}
    (k : ℕ) (α v : Fin n → F) (t h : ℕ) (η : F) : Submodule F (Fin n → F) :=
  LinearMap.range
    ({ toFun := fun a : Fin k → F => fun j : Fin n =>
         v j * (∑ i : Fin k, a i * α j ^ (i : ℕ) +
           (if hk : h < k then η * a ⟨h, hk⟩ * α j ^ (k - 1 + t) else 0))
       map_add' := fun a b => by
         funext j
         split_ifs with hk
         · simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
           ring
         · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, add_zero]
           ring
       map_smul' := fun c a => by
         funext j
         split_ifs with hk
         · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
           have hsum : ∑ i : Fin k, (c * a i) * α j ^ (i : ℕ) =
               c * ∑ i : Fin k, a i * α j ^ (i : ℕ) := by
             rw [Finset.mul_sum]
             refine Finset.sum_congr rfl fun i _ => by ring
           rw [hsum]
           ring
         · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, add_zero]
           have hsum : ∑ i : Fin k, (c * a i) * α j ^ (i : ℕ) =
               c * ∑ i : Fin k, a i * α j ^ (i : ℕ) := by
             rw [Finset.mul_sum]
             refine Finset.sum_congr rfl fun i _ => by ring
           rw [hsum]
           ring } : (Fin k → F) →ₗ[F] (Fin n → F))

/-- u_i = ∏_{j ≠ i} (α_i - α_j)⁻¹. -/
noncomputable def uW {F : Type} [Field F] {n : ℕ}
    (α : Fin n → F) (i : Fin n) : F :=
  ∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹

/-- L_m = Σ_l u_l α_l^(n-1+m). -/
noncomputable def Lsum {F : Type} [Field F] {n : ℕ}
    (α : Fin n → F) (m : ℕ) : F :=
  ∑ l : Fin n, uW α l * α l ^ (n - 1 + m)

/-- σ_i = (-1)^(n-i) Σ_{l_1<...<l_{n-i}} α_{l_1}...α_{l_{n-i}}. -/
def sigmaC {F : Type} [Field F] {n : ℕ}
    (α : Fin n → F) (i : ℕ) : F :=
  (-1 : F) ^ (n - i) *
    ∑ I ∈ Finset.powersetCard (n - i) (Finset.univ : Finset (Fin n)), ∏ l ∈ I, α l

/-- The (n-k) x n matrix H_{n-k}(v) printed in Theorem 3.1. -/
noncomputable def pcm {F : Type} [Field F] {n : ℕ}
    (k : ℕ) (α v : Fin n → F) (t h : ℕ) (η : F) : Matrix (Fin (n - k)) (Fin n) F :=
  Matrix.of fun i j =>
    let r := n - (k + t)
    let Ltilde : F :=
      (∑ m ∈ Finset.Icc 1 (k - h - 1), Lsum α m * Lsum α (k + t - h - 1 - m)) -
      η⁻¹ * (1 + η * Lsum α (k + t - h - 1))
    (uW α j / v j) *
      if i.val < r then α j ^ i.val
      else if i.val = r then
        α j ^ (n - (h + 1)) -
          (∑ m ∈ Finset.Icc 1 (k - h - 1), Lsum α m * α j ^ (n - (h + 1) - m)) +
          Ltilde * α j ^ r
      else
        α j ^ (n - (k + t - (i.val - r))) - Lsum α (i.val - r) * α j ^ r

/-- Minimum Hamming distance of a linear code (sInf of weights of nonzero codewords). -/
noncomputable def minDist {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : ℕ :=
  sInf { w : ℕ | ∃ c : Fin n → F, c ∈ C ∧ c ≠ 0 ∧ hammingNorm c = w }

/-- Singleton defect S(C) = n + 1 - dim C - d(C), as an integer. -/
noncomputable def singletonDefect {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : ℤ :=
  (n : ℤ) + 1 - (Module.finrank F C : ℤ) - (minDist C : ℤ)

/-- Definition 2.1: C is m-MDS iff S(C) = S(C^⊥) = m (MDS: m = 0, NMDS: m = 1). -/
def isMMDS {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (m : ℕ) : Prop :=
  singletonDefect C = (m : ℤ) ∧ singletonDefect (dualCode C) = (m : ℤ)

/-- S_k(1, α) = { Σ_{i ∈ I} α_i : I ⊆ {1..n}, |I| = k }. -/
def S1set {F : Type} [Field F] {n : ℕ} (k : ℕ) (α : Fin n → F) : Set F :=
  { x | ∃ I : Finset (Fin n), I.card = k ∧ x = ∑ i ∈ I, α i }

/-- Theorem 4.2 -/
def claim_1 : Prop :=
  ∀ (t k s m : ℕ), 0 < t → 0 < k → 0 < s → 0 < m → s ∣ m → t ≤ 2 ^ (s - 1) - 2 →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 2 ^ m →
    ∀ (K : Subfield F), Nat.card K = 2 ^ s →
    ∀ (α : Fin (2 ^ s) → F), Function.Injective α → Set.range α = (K : Set F) →
    ∀ (η : F), η ≠ 0 →
    let v : Fin (2 ^ s) → F :=
      fun i => ∑ j ∈ Finset.univ.erase i, ((α i - α j)⁻¹) ^ (2 ^ (m - 1))
    tgrsCode (2 ^ (s - 1)) α v t (2 ^ (s - 1) - t) η =
        dualCode (tgrsCode (2 ^ (s - 1)) α v t (2 ^ (s - 1) - t) η) ∧
      isMMDS (tgrsCode (2 ^ (s - 1)) α v t (2 ^ (s - 1) - t) η) m ∧ m ≤ t


/-- Theorem 4.6 -/
def claim_2 : Prop :=
  ∀ (p t s m : ℕ) (_hp : Nat.Prime p) (_hp_odd : Odd p) (_ht : 0 < t) (_hs : 0 < s)
    (_hm : 0 < m) (_hsm : ∃ r : ℕ, (m : ℚ) / 2 = (s : ℚ) * (r : ℚ))
    (F : Type) [Field F] [Fintype F] (_hF : Fintype.card F = p ^ m)
    (K : Subfield F) (_hK : Nat.card K = p ^ s)
    (β : F) (_hβ0 : β ≠ 0) (_hβK : β ∉ K)
    (η : F) (_hη : η = -2 * β⁻¹)
    (α : Fin (p ^ s - 1) → F) (_hα_inj : Function.Injective α)
    (_hα_range : Set.range α = { x : F | ∃ a ∈ K, a ≠ 0 ∧ x = β + a })
    (v : Fin (p ^ s - 1) → F)
    (_hv : ∀ i : ℕ, 1 ≤ i → i ≤ p ^ s → ∀ hi : i - 1 < p ^ s - 1,
      v ⟨i - 1, hi⟩ ^ 2 = (α ⟨i - 1, hi⟩)⁻¹),
    tgrsCode ((p ^ s - 1) / 2) α v 1 ((p ^ s - 1) / 2 - 1) η =
      dualCode (tgrsCode ((p ^ s - 1) / 2) α v 1 ((p ^ s - 1) / 2 - 1) η)

theorem refute_claim_2 : ¬ claim_2 := by
  intro H
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let F := GaloisField 3 4
  letI : Fintype F := Fintype.ofFinite F
  letI : DecidableEq F := Classical.decEq F
  have hF : Fintype.card F = 3 ^ 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 4 (by omega)
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h2 : (2 : F) = -1 := by
    have : (2 : F) + 1 = 0 := by norm_num; exact h3
    exact eq_neg_of_add_eq_zero_left this
  have hneg2 : (-2 : F) = 1 := by rw [h2, neg_neg]
  have h1neneg1 : (1 : F) ≠ -1 := by
    intro h
    have h20 : (2 : F) = 0 := by
      calc (2 : F) = 1 + 1 := by norm_num
        _ = 1 + -1 := by rw [← h]
        _ = 0 := add_neg_cancel 1
    have h10 : (1 : F) = 0 := by
      calc (1 : F) = 3 - 2 := by norm_num
        _ = 0 - 0 := by rw [h3, h20]
        _ = 0 := sub_self 0
    exact one_ne_zero h10
  let K : Subfield F := ⊥
  let f : ZMod 3 →+* F := ZMod.castHom (dvd_refl 3) F
  have hK_eq : f.fieldRange = K := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      fin_cases a
      · change f 0 ∈ K; rw [map_zero]; exact zero_mem K
      · change f 1 ∈ K; rw [map_one]; exact one_mem K
      · change f (1 + 1) ∈ K
        rw [map_add, map_one]
        exact add_mem (one_mem K) (one_mem K)
    · exact bot_le
  have hK_mem : ∀ x : F, x ∈ K ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
    intro x
    rw [← hK_eq]
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a
      · left; change f 0 = 0; exact map_zero f
      · right; left; change f 1 = 1; exact map_one f
      · right; right
        change f (1 + 1) = -1
        rw [map_add, map_one]
        calc (1 : F) + 1 = 2 := by norm_num
          _ = -1 := h2
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, map_zero f⟩
      · exact ⟨1, map_one f⟩
      · refine ⟨2, ?_⟩
        change f (1 + 1) = -1
        rw [map_add, map_one]
        calc (1 : F) + 1 = 2 := by norm_num
          _ = -1 := h2
  have hK : Nat.card K = 3 ^ 1 := by
    have hcard_range : Nat.card (Set.range f) = Nat.card (ZMod 3) :=
      Nat.card_congr (Equiv.ofInjective f f.injective).symm
    have hset : (K : Set F) = Set.range f := by
      rw [← hK_eq]; rfl
    rw [show Nat.card K = Nat.card (K : Set F) from rfl, hset, hcard_range, Nat.card_zmod]
    norm_num
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = 80 := by
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hF] at h1
    omega
  let β : F := ((g ^ 20 : Fˣ) : F)
  have hβ0 : β ≠ 0 := Units.ne_zero _
  have hβ2 : β ^ 2 = -1 := by
    have hsq : ((g ^ 40 : Fˣ) : F) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, show 40 * 2 = 80 by omega, ← hord,
        pow_orderOf_eq_one, Units.val_one]
    have hne1 : ((g ^ 40 : Fˣ) : F) ≠ 1 := by
      intro h
      have h1 : (g ^ 40 : Fˣ) = 1 := Units.ext h
      have hdvd : orderOf g ∣ 40 := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd
      omega
    have hval : ((g ^ 40 : Fˣ) : F) = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
    have hpow : β ^ 2 = ((g ^ 40 : Fˣ) : F) := by
      dsimp only [β]
      rw [← Units.val_pow_eq_pow_val, ← pow_mul]
    rw [hpow, hval]
  have hβK : β ∉ K := by
    rw [hK_mem]
    rintro (h | h | h)
    · exact hβ0 h
    · have : (-1 : F) = 1 := by rw [← hβ2, h, one_pow]
      exact h1neneg1 this.symm
    · have : (-1 : F) = 1 := by rw [← hβ2, h]; ring
      exact h1neneg1 this.symm
  have hsq_of_pow8 : ∀ u : Fˣ, u ^ 8 = 1 → ∃ w : F, w ^ 2 = (u : F)⁻¹ := by
    intro u hu8
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hk8 : g ^ (k * 8) = 1 := by
      rw [zpow_mul, hk, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast, hu8]
    have hdvd : (orderOf g : ℤ) ∣ k * 8 := orderOf_dvd_iff_zpow_eq_one.mpr hk8
    rw [hord] at hdvd
    obtain ⟨r, hr⟩ := hdvd
    have hk_eq : k = 5 * r + 5 * r := by omega
    refine ⟨((g ^ (-(5 * r)) : Fˣ) : F), ?_⟩
    have hu_inv : u⁻¹ = g ^ (-(5 * r)) * g ^ (-(5 * r)) := by
      rw [← zpow_add, ← hk, hk_eq, ← zpow_neg]
      congr 1; omega
    have : ((g ^ (-(5 * r)) : Fˣ) : F) ^ 2 = ((u⁻¹ : Fˣ) : F) := by
      rw [sq, ← Units.val_mul, ← hu_inv]
    simpa [Units.val_inv_eq_inv_val] using this
  have hβp1_ne : β + 1 ≠ 0 := by
    intro h
    have : β = -1 := eq_neg_of_add_eq_zero_left h
    exact hβK ((hK_mem β).mpr (Or.inr (Or.inr this)))
  have hβm1_ne : β - 1 ≠ 0 := by
    intro h
    have : β = 1 := sub_eq_zero.mp h
    exact hβK ((hK_mem β).mpr (Or.inr (Or.inl this)))
  have hβp1_pow8 : (Units.mk0 (β + 1) hβp1_ne) ^ 8 = 1 := by
    apply Units.ext
    push_cast
    have hsq1 : (β + 1) ^ 2 = 2 * β := by
      linear_combination hβ2
    have h4 : (β + 1) ^ 4 = -1 := by
      calc (β + 1) ^ 4 = ((β + 1) ^ 2) ^ 2 := by ring
        _ = (2 * β) ^ 2 := by rw [hsq1]
        _ = (-1 * β) ^ 2 := by rw [h2]
        _ = β ^ 2 := by ring
        _ = -1 := hβ2
    calc (β + 1) ^ 8 = ((β + 1) ^ 4) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [h4]
      _ = 1 := by ring
  have hβm1_pow8 : (Units.mk0 (β - 1) hβm1_ne) ^ 8 = 1 := by
    apply Units.ext
    push_cast
    have hsq1 : (β - 1) ^ 2 = -2 * β := by
      linear_combination hβ2
    have h4 : (β - 1) ^ 4 = -1 := by
      calc (β - 1) ^ 4 = ((β - 1) ^ 2) ^ 2 := by ring
        _ = (-2 * β) ^ 2 := by rw [hsq1]
        _ = (1 * β) ^ 2 := by rw [hneg2]
        _ = β ^ 2 := by ring
        _ = -1 := hβ2
    calc (β - 1) ^ 8 = ((β - 1) ^ 4) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [h4]
      _ = 1 := by ring
  obtain ⟨v0, hv0⟩ := hsq_of_pow8 (Units.mk0 (β + 1) hβp1_ne) hβp1_pow8
  obtain ⟨v1, hv1⟩ := hsq_of_pow8 (Units.mk0 (β - 1) hβm1_ne) hβm1_pow8
  let α : Fin 2 → F := ![β + 1, β - 1]
  let v : Fin 2 → F := ![v0, v1]
  have hα_inj : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      change β + 1 = β - 1 at hij
      have : (1 : F) = -1 := by linear_combination hij
      exact h1neneg1 this
    · exfalso
      change β - 1 = β + 1 at hij
      have : (1 : F) = -1 := by linear_combination -hij
      exact h1neneg1 this
    · rfl
  have hα_range : Set.range α = { x : F | ∃ a ∈ K, a ≠ 0 ∧ x = β + a } := by
    ext x
    simp only [Set.mem_range, Set.mem_setOf_eq, hK_mem]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨1, Or.inr (Or.inl rfl), one_ne_zero, rfl⟩
      · exact ⟨-1, Or.inr (Or.inr rfl), neg_ne_zero.mpr one_ne_zero, by
          change β - 1 = β + -1; ring⟩
    · rintro ⟨a, ha, ha0, rfl⟩
      rcases ha with rfl | rfl | rfl
      · exact absurd rfl ha0
      · exact ⟨0, rfl⟩
      · exact ⟨1, by change β - 1 = β + -1; ring⟩
  have hv : ∀ i : Fin 2, v i ^ 2 = (α i)⁻¹ := by
    intro i
    fin_cases i
    · exact hv0
    · exact hv1
  let η : F := -2 * β⁻¹
  have hη_val : η = -β := by
    have hβinv : β⁻¹ = -β := by
      apply inv_eq_of_mul_eq_one_right
      calc β * -β = -(β ^ 2) := by ring
        _ = -(-1) := by rw [hβ2]
        _ = 1 := neg_neg 1
    dsimp only [η]
    rw [hneg2, one_mul, hβinv]
  have hSD : tgrsCode 1 α v 1 0 η =
      dualCode (tgrsCode 1 α v 1 0 η) :=
    H 3 1 1 4 (by decide) ⟨1, by omega⟩ (by omega) (by omega) (by omega)
      ⟨2, by norm_num⟩ F hF K hK β hβ0 hβK η rfl α hα_inj hα_range v
      (fun i _ _ hi => hv ⟨i - 1, hi⟩)
  let c : Fin 2 → F :=
    fun j => v j * (∑ i : Fin 1, (1 : F) * α j ^ (i : ℕ) +
      (if hk : 0 < 1 then η * (1 : F) * α j ^ (1 - 1 + 1) else 0))
  have hc_mem : c ∈ tgrsCode 1 α v 1 0 η :=
    ⟨fun _ => 1, rfl⟩
  have hc_dual : c ∈ dualCode (tgrsCode 1 α v 1 0 η) := by
    rw [← hSD]; exact hc_mem
  have hsum0 : ∑ j : Fin 2, c j * c j = 0 := hc_dual c hc_mem
  have hc0 : c 0 = v0 * -(β + 1) := by
    dsimp only [c]
    simp only [show (0 : ℕ) < 1 by omega, dite_true, Fin.sum_univ_one, Fin.val_zero, pow_zero,
      pow_one, one_mul, mul_one, Nat.sub_self, zero_add]
    change v0 * (1 + η * (β + 1)) = v0 * -(β + 1)
    rw [hη_val]
    congr 1
    linear_combination -hβ2 + h2
  have hc1 : c 1 = v1 * (β - 1) := by
    dsimp only [c]
    simp only [show (0 : ℕ) < 1 by omega, dite_true, Fin.sum_univ_one, Fin.val_zero, pow_zero,
      pow_one, one_mul, mul_one, Nat.sub_self, zero_add]
    change v1 * (1 + η * (β - 1)) = v1 * (β - 1)
    rw [hη_val]
    congr 1
    linear_combination -hβ2 + h2
  have hpair : ∑ j : Fin 2, c j * c j = c 0 * c 0 + c 1 * c 1 :=
    Fin.sum_univ_two _
  rw [hpair, hc0, hc1] at hsum0
  have hterm0 : v0 * -(β + 1) * (v0 * -(β + 1)) = β + 1 := by
    calc v0 * -(β + 1) * (v0 * -(β + 1)) = v0 ^ 2 * (β + 1) * (β + 1) := by ring
      _ = (β + 1)⁻¹ * (β + 1) * (β + 1) := by rw [hv0]; rfl
      _ = 1 * (β + 1) := by rw [inv_mul_cancel₀ hβp1_ne]
      _ = β + 1 := one_mul _
  have hterm1 : v1 * (β - 1) * (v1 * (β - 1)) = β - 1 := by
    calc v1 * (β - 1) * (v1 * (β - 1)) = v1 ^ 2 * (β - 1) * (β - 1) := by ring
      _ = (β - 1)⁻¹ * (β - 1) * (β - 1) := by rw [hv1]; rfl
      _ = 1 * (β - 1) := by rw [inv_mul_cancel₀ hβm1_ne]
      _ = β - 1 := one_mul _
  rw [hterm0, hterm1] at hsum0
  have h2β : (2 : F) * β = 0 := by linear_combination hsum0
  rw [h2, neg_one_mul, neg_eq_zero] at h2β
  exact hβ0 h2β


theorem refute_claim_1 : ¬ claim_1 := by
  intro H
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 3
  letI : Fintype F := Fintype.ofFinite F
  letI : DecidableEq F := Classical.decEq F
  have hF : Fintype.card F = 2 ^ 3 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 3 (by norm_num)
  let K : Subfield F := ⊤
  have hK : Nat.card K = 2 ^ 3 := by
    rw [Nat.card_congr (Subfield.topEquiv : (⊤ : Subfield F) ≃+* F).toEquiv,
      Nat.card_eq_fintype_card, hF]
  let e : F ≃ Fin (2 ^ 3) := Fintype.equivFinOfCardEq hF
  let α : Fin (2 ^ 3) → F := e.symm
  have hα : Function.Injective α := e.symm.injective
  have hαr : Set.range α = (K : Set F) := by
    rw [Equiv.range_eq_univ]
    simp [K]
  obtain ⟨hSD, -⟩ := H 1 1 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (dvd_refl 3) (by norm_num) F hF K hK α hα hαr 1 one_ne_zero
  have hv : ∀ i : Fin (2 ^ 3),
      (∑ j ∈ Finset.univ.erase i, ((α i - α j)⁻¹) ^ (2 ^ (3 - 1))) = 0 := by
    intro i
    have h1 : (∑ j ∈ Finset.univ.erase i, ((α i - α j)⁻¹) ^ (2 ^ (3 - 1))) =
        ∑ j : Fin (2 ^ 3), ((α i - α j)⁻¹) ^ (2 ^ (3 - 1)) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp
    have h2 : (∑ j : Fin (2 ^ 3), ((α i - α j)⁻¹) ^ (2 ^ (3 - 1))) =
        ∑ y : F, ((α i - y)⁻¹) ^ (2 ^ (3 - 1)) :=
      Equiv.sum_comp e.symm (fun y => ((α i - y)⁻¹) ^ (2 ^ (3 - 1)))
    have h3 : (∑ y : F, ((α i - y)⁻¹) ^ (2 ^ (3 - 1))) = ∑ y : F, (y⁻¹) ^ (2 ^ (3 - 1)) :=
      Equiv.sum_comp (Equiv.subLeft (α i)) (fun y => (y⁻¹) ^ (2 ^ (3 - 1)))
    have h4 : (∑ y : F, (y⁻¹) ^ (2 ^ (3 - 1))) = ∑ y : F, y ^ (2 ^ (3 - 1)) :=
      Equiv.sum_comp (Equiv.inv F) (fun y => y ^ (2 ^ (3 - 1)))
    have h5 : (∑ y : F, y ^ (2 ^ (3 - 1))) = 0 :=
      FiniteField.sum_pow_lt_card_sub_one F _ (by rw [hF]; norm_num)
    rw [h1, h2, h3, h4, h5]
  let c : Fin (2 ^ 3) → F := Pi.single 0 1
  have hcd : c ∈ dualCode (tgrsCode (2 ^ (3 - 1)) α
      (fun i => ∑ j ∈ Finset.univ.erase i, ((α i - α j)⁻¹) ^ (2 ^ (3 - 1))) 1
      (2 ^ (3 - 1) - 1) 1) := by
    intro x hx
    obtain ⟨a, rfl⟩ := hx
    refine Finset.sum_eq_zero fun j _ => ?_
    change c j * ((∑ k ∈ Finset.univ.erase j, ((α j - α k)⁻¹) ^ (2 ^ (3 - 1))) * _) = 0
    rw [hv j, zero_mul, mul_zero]
  rw [← hSD] at hcd
  obtain ⟨a, ha⟩ := hcd
  have h0 := congr_fun ha 0
  change (∑ k ∈ Finset.univ.erase 0, ((α 0 - α k)⁻¹) ^ (2 ^ (3 - 1))) * _ = c 0 at h0
  rw [hv 0, zero_mul] at h0
  simp [c] at h0

end Audit.A3784
