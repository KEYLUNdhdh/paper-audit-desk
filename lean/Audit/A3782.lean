import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3782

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

/-- Lemma 2.3 -/
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k t h : ℕ),
    0 < t → h < k → k ≤ Fintype.card F →
    ∀ (α v : Fin n → F), Function.Injective α → (∀ i, v i ≠ 0) →
    ∀ (η : F), η ≠ 0 →
    tgrsCode k α v t h η = dualCode (tgrsCode k α v t h η) →
    ∃ m : ℕ, m ≤ min t (k - h) ∧ isMMDS (tgrsCode k α v t h η) m

/-- Lemma 2.4 -/
def claim_2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ),
    0 < k → k < n → k ≤ Fintype.card F →
    ∀ (α v : Fin n → F), Function.Injective α → (∀ i, v i ≠ 0) →
    ∀ (η : F), η ≠ 0 →
    (isMMDS (tgrsCode k α v 1 (k - 1) η) 0 ↔ η⁻¹ ∉ S1set k α) ∧
    (isMMDS (tgrsCode k α v 1 (k - 1) η) 1 ↔ η⁻¹ ∈ S1set k α)

/-- Lemma 3.1 -/
def claim_3 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ), 0 < n →
    ∀ (α : Fin n → F), Function.Injective α →
    (∀ i : Fin n, ∑ j : Fin n, α j ^ (i : ℕ) * uW α j =
        if (i : ℕ) = n - 1 then 1 else 0) ∧
    (∀ w : Fin n → F,
      (∀ i : Fin n, ∑ j : Fin n, α j ^ (i : ℕ) * w j =
        if (i : ℕ) = n - 1 then 1 else 0) → w = uW α)

/-- Theorem 3.1 -/
def claim_4 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k t h : ℕ) (_ht : 0 < t) (_hk0 : 0 < k) (_hh : h < k)
    (_hkt : k + t ≤ n) (_hkq : k ≤ Fintype.card F) (α v : Fin n → F)
    (_hα : Function.Injective α) (_hv : ∀ i, v i ≠ 0) (η : F) (_hη : η ≠ 0),
    ∀ c : Fin n → F,
      c ∈ tgrsCode k α v t h η ↔ Matrix.mulVec (pcm k α v t h η) c = 0

/-- Lemma 4.1 -/
def claim_5 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (α : Fin n → F), Function.Injective α →
    ∀ s : ℕ, 2 ≤ s → 2 * s - 1 ≤ n →
    ((∀ i : ℕ, 1 ≤ i → i ≤ s - 1 → Lsum α i = 0) ↔
        (∀ i : ℕ, 1 ≤ i → i ≤ s - 1 → sigmaC α (n - i) = 0)) ∧
    ((∀ i : ℕ, 1 ≤ i → i ≤ s - 1 → Lsum α i = 0) →
        Lsum α (2 * s - 1) = - sigmaC α (n - (2 * s - 1)))

/-- Theorem 4.1 -/
def claim_6 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k t h : ℕ) (_hn : n = 2 * k) (_hk : 4 ≤ k) (_ht : 1 ≤ t)
    (_hkt : k - 1 + t ≤ n) (_hh : h < k) (_hkq : k ≤ Fintype.card F) (α v : Fin n → F)
    (_hα : Function.Injective α) (_hv : ∀ i, v i ≠ 0) (η : F) (_hη : η ≠ 0),
    ((h + t = k ∧ (∃ lam : F, lam ≠ 0 ∧ ∀ i : Fin n, v i ^ 2 / uW α i = lam) ∧
        ((∀ m : ℕ, 1 ≤ m → m ≤ t - 1 → sigmaC α (n - m) = 0) ∧
          (2 : F) - η * sigmaC α (n - (2 * t - 1)) = 0)) →
      tgrsCode k α v t h η = dualCode (tgrsCode k α v t h η)) ∧
    (t ≤ h → tgrsCode k α v t h η = dualCode (tgrsCode k α v t h η) →
      h + t = k ∧ (∃ lam : F, lam ≠ 0 ∧ ∀ i : Fin n, v i ^ 2 / uW α i = lam) ∧
        ((∀ m : ℕ, 1 ≤ m → m ≤ t - 1 → sigmaC α (n - m) = 0) ∧
          (2 : F) - η * sigmaC α (n - (2 * t - 1)) = 0))

/-- Theorem 4.2 -/
def claim_7 : Prop :=
  ∀ (t k s m : ℕ), 0 < t → 0 < k → 0 < s → 0 < m → s ∣ m → t ≤ 2 ^ (s - 1) - 2 →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 2 ^ m →
    ∀ (K : Subfield F), Nat.card K = 2 ^ s →
    ∀ (α : Fin (2 ^ s) → F), Function.Injective α → Set.range α = (K : Set F) →
    ∀ (η : F), η ≠ 0 →
    let v : Fin (2 ^ s) → F :=
      fun i => ∑ j ∈ Finset.univ.erase i, ((α i - α j)⁻¹) ^ (2 ^ (m - 1))
    tgrsCode (2 ^ (s - 1)) α v t (2 ^ (s - 1) - t) η =
        dualCode (tgrsCode (2 ^ (s - 1)) α v t (2 ^ (s - 1) - t) η) ∧
      ∃ m' : ℕ, m' ≤ t ∧ isMMDS (tgrsCode (2 ^ (s - 1)) α v t (2 ^ (s - 1) - t) η) m'

/-- Corollary 4.1 -/
def claim_8 : Prop :=
  ∀ (t k s m : ℕ), 0 < t → 0 < k → 0 < s → 0 < m → s ∣ m → t ≤ 2 ^ (s - 1) - 2 →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 2 ^ m →
    ∀ (K : Subfield F), Nat.card K = 2 ^ s →
    ∀ (α : Fin (2 ^ s) → F), Function.Injective α → Set.range α = (K : Set F) →
    ∀ (η : F), η ≠ 0 → η ∉ K →
    let v : Fin (2 ^ s) → F :=
      fun i => ∑ j ∈ Finset.univ.erase i, ((α i - α j)⁻¹) ^ (2 ^ (m - 1))
    tgrsCode (2 ^ (s - 1)) α v t (2 ^ (s - 1) - t) η =
        dualCode (tgrsCode (2 ^ (s - 1)) α v t (2 ^ (s - 1) - t) η) ∧
      isMMDS (tgrsCode (2 ^ (s - 1)) α v t (2 ^ (s - 1) - t) η) 0

/-- Theorem 4.4 -/
def claim_9 : Prop :=
  ∀ (s lam l t : ℕ), 0 < s → 0 < lam → 0 < l → 0 < t → t < l - 1 →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 2 ^ s →
    ∀ (K : Type) [Field K] [Fintype K] [Algebra K F], Fintype.card K = 2 ^ lam →
    ∀ (b c : K), b ≠ 0 → c ≠ 0 →
    IsSplittingField K F (X ^ (2 * l) + C b * X + C c) →
    ∀ (η : F), η ≠ 0 →
    ∀ (α : Fin (2 * l) → F), Function.Injective α →
      (∀ i, aeval (α i) (X ^ (2 * l) + C b * X + C c) = 0) →
    tgrsCode l α (fun _ => 1) t (l - t) η = dualCode (tgrsCode l α (fun _ => 1) t (l - t) η) ∧
      ∃ m : ℕ, m ≤ t ∧ isMMDS (tgrsCode l α (fun _ => 1) t (l - t) η) m

/-- Corollary 4.3 -/
def claim_10 : Prop :=
  ∀ (s lam l : ℕ), 0 < s → 0 < lam → 0 < l → 1 < l - 1 →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 2 ^ s →
    ∀ (K : Type) [Field K] [Fintype K] [Algebra K F], Fintype.card K = 2 ^ lam →
    ∀ (b c : K), b ≠ 0 → c ≠ 0 →
    IsSplittingField K F (X ^ (2 * l) + C b * X + C c) →
    ∀ (η : F), η ≠ 0 →
    ∀ (α : Fin (2 * l) → F), Function.Injective α →
      (∀ i, aeval (α i) (X ^ (2 * l) + C b * X + C c) = 0) →
    (η ∉ S1set l α →
      tgrsCode l α (fun _ => 1) 1 (l - 1) η = dualCode (tgrsCode l α (fun _ => 1) 1 (l - 1) η) ∧
        isMMDS (tgrsCode l α (fun _ => 1) 1 (l - 1) η) 0) ∧
    (η ∈ S1set l α →
      tgrsCode l α (fun _ => 1) 1 (l - 1) η = dualCode (tgrsCode l α (fun _ => 1) 1 (l - 1) η) ∧
        isMMDS (tgrsCode l α (fun _ => 1) 1 (l - 1) η) 1)

/-- Theorem 4.5 -/
def claim_11 : Prop :=
  ∀ (s lam l t p : ℕ), 0 < s → 0 < lam → 0 < l → 0 < t →
    Nat.Prime p → Odd p → ¬ p ∣ (2 * t - 1) → t ≤ l * p →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = p ^ s →
    ∀ (K : Type) [Field K] [Fintype K] [Algebra K F], Fintype.card K = p ^ lam →
    ∀ (b c : K), b ≠ 0 → c ≠ 0 →
    IsSplittingField K F (X ^ (2 * l * p) + C b * X ^ (2 * l * p - (2 * t - 1)) + C c) →
    ∀ (α : Fin (2 * l * p) → F), Function.Injective α →
      (∀ i, aeval (α i) (X ^ (2 * l * p) + C b * X ^ (2 * l * p - (2 * t - 1)) + C c) = 0) →
    let v : Fin (2 * l * p) → F := fun i => α i ^ ((t : ℤ) - ((l * p : ℕ) : ℤ))
    let η : F := 2 * (algebraMap K F b)⁻¹
    tgrsCode (l * p) α v t (l * p - t) η =
        dualCode (tgrsCode (l * p) α v t (l * p - t) η) ∧
      ∃ m : ℕ, m ≤ t ∧ isMMDS (tgrsCode (l * p) α v t (l * p - t) η) m

/-- Theorem 4.6 -/
def claim_12 : Prop :=
  ∀ (p t s m : ℕ) (_hp : Nat.Prime p) (_hp_odd : Odd p) (_ht : 0 < t) (_hs : 0 < s)
    (_hm : 0 < m) (_hm_even : 2 ∣ m) (_hsm : s ∣ m / 2)
    (F : Type) [Field F] [Fintype F] (_hF : Fintype.card F = p ^ m)
    (K : Subfield F) (_hK : Nat.card K = p ^ s)
    (β : F) (_hβ0 : β ≠ 0) (_hβK : β ∉ K)
    (η : F) (_hη : η = -2 * β⁻¹)
    (α : Fin (p ^ s - 1) → F) (_hα_inj : Function.Injective α)
    (_hα_range : Set.range α = { x : F | ∃ a ∈ K, a ≠ 0 ∧ x = β + a })
    (v : Fin (p ^ s - 1) → F) (_hv : ∀ i : Fin (p ^ s - 1), v i ^ 2 = (α i)⁻¹),
    tgrsCode ((p ^ s - 1) / 2) α v 1 ((p ^ s - 1) / 2 - 1) η =
      dualCode (tgrsCode ((p ^ s - 1) / 2) α v 1 ((p ^ s - 1) / 2 - 1) η)
theorem zmod5_aux0 : (4 : ZMod 5) * 0 ^ 4 + 3 * 1 ^ 4 + 2 * 2 ^ 4 + 1 * 3 ^ 4 = 1 := by decide
theorem zmod5_aux1 : (4 : ZMod 5) * 0 ^ 5 + 3 * 1 ^ 5 + 2 * 2 ^ 5 + 1 * 3 ^ 5 = 0 := by decide
theorem zmod5_aux2 : (4 : ZMod 5) * 0 ^ 6 + 3 * 1 ^ 6 + 2 * 2 ^ 6 + 1 * 3 ^ 6 = 0 := by decide
theorem zmod5_aux3 : (4 : ZMod 5) * (0 ^ 3 - 0 ^ 2 + 4) * 0 ^ 2 + 3 * (1 ^ 3 - 1 ^ 2 + 4) * 1 ^ 2 + 2 * (2 ^ 3 - 2 ^ 2 + 4) * 2 ^ 2 + 1 * (3 ^ 3 - 3 ^ 2 + 4) * 3 ^ 2 = 4 := by decide

theorem refute_claim_4 : ¬ claim_4 := by
  intro H
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let α : Fin 4 → ZMod 5 := fun i => (i.val : ZMod 5)
  let v : Fin 4 → ZMod 5 := fun _ => 1
  let c : Fin 4 → ZMod 5 := fun j => α j ^ 2
  have hα : Function.Injective α := by
    intro i j hij
    have hmod : i.val % 5 = j.val % 5 := (ZMod.natCast_eq_natCast_iff' i.val j.val 5).mp hij
    have hi : i.val < 5 := Nat.lt_trans i.isLt (by omega)
    have hj : j.val < 5 := Nat.lt_trans j.isLt (by omega)
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
    exact Fin.ext hmod
  have hv : ∀ i : Fin 4, v i ≠ 0 := fun _ => one_ne_zero
  have hspec := H (ZMod 5) 4 3 1 0 (by omega) (by omega) (by omega) (by omega)
    (by rw [ZMod.card]; omega) α v hα hv 1 one_ne_zero c
  have hc : c ∈ tgrsCode 3 α v 1 0 1 := by
    refine ⟨fun i => if i = 2 then 1 else 0, ?_⟩
    funext j
    simp [c, v, Fin.sum_univ_three, Fin.ext_iff]
  have hzero : Matrix.mulVec (pcm 3 α v 1 0 1) c = 0 :=
    hspec.mp hc
  have h0 : Matrix.mulVec (pcm 3 α v 1 0 1) c 0 = 0 :=
    congr_fun hzero 0
  have hinv1 : (1 : ZMod 5)⁻¹ = 1 := inv_one
  have hinv2 : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right rfl
  have hinv3 : (3 : ZMod 5)⁻¹ = 2 := inv_eq_of_mul_eq_one_right rfl
  have hinv4 : (4 : ZMod 5)⁻¹ = 4 := inv_eq_of_mul_eq_one_right rfl
  have he0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by ext x; fin_cases x <;> simp
  have he1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by ext x; fin_cases x <;> simp
  have he2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by ext x; fin_cases x <;> simp
  have he3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by ext x; fin_cases x <;> simp
  have hu0 : uW α 0 = 4 := by
    rw [uW, he0,
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.prod_singleton]
    change (0 - 1 : ZMod 5)⁻¹ * ((0 - 2 : ZMod 5)⁻¹ * (0 - 3 : ZMod 5)⁻¹) = 4
    rw [show (0 - 1 : ZMod 5) = 4 from rfl, show (0 - 2 : ZMod 5) = 3 from rfl,
        show (0 - 3 : ZMod 5) = 2 from rfl, hinv4, hinv3, hinv2]
    rfl
  have hu1 : uW α 1 = 3 := by
    rw [uW, he1,
      Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.prod_singleton]
    change (1 - 0 : ZMod 5)⁻¹ * ((1 - 2 : ZMod 5)⁻¹ * (1 - 3 : ZMod 5)⁻¹) = 3
    rw [show (1 - 0 : ZMod 5) = 1 from rfl, show (1 - 2 : ZMod 5) = 4 from rfl,
        show (1 - 3 : ZMod 5) = 3 from rfl, hinv1, hinv4, hinv3]
    rfl
  have hu2 : uW α 2 = 2 := by
    rw [uW, he2,
      Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.prod_singleton]
    change (2 - 0 : ZMod 5)⁻¹ * ((2 - 1 : ZMod 5)⁻¹ * (2 - 3 : ZMod 5)⁻¹) = 2
    rw [show (2 - 0 : ZMod 5) = 2 from rfl, show (2 - 1 : ZMod 5) = 1 from rfl,
        show (2 - 3 : ZMod 5) = 4 from rfl, hinv2, hinv1, hinv4]
    rfl
  have hu3 : uW α 3 = 1 := by
    rw [uW, he3,
      Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
      Finset.prod_singleton]
    change (3 - 0 : ZMod 5)⁻¹ * ((3 - 1 : ZMod 5)⁻¹ * (3 - 2 : ZMod 5)⁻¹) = 1
    rw [show (3 - 0 : ZMod 5) = 3 from rfl, show (3 - 1 : ZMod 5) = 2 from rfl,
        show (3 - 2 : ZMod 5) = 1 from rfl, hinv3, hinv2, hinv1]
    rfl
  have hL1 : Lsum α 1 = 1 := by
    rw [Lsum, Fin.sum_univ_four, hu0, hu1, hu2, hu3]
    change (4 : ZMod 5) * 0 ^ 4 + 3 * 1 ^ 4 + 2 * 2 ^ 4 + 1 * 3 ^ 4 = 1
    exact zmod5_aux0
  have hL2 : Lsum α 2 = 0 := by
    rw [Lsum, Fin.sum_univ_four, hu0, hu1, hu2, hu3]
    change (4 : ZMod 5) * 0 ^ 5 + 3 * 1 ^ 5 + 2 * 2 ^ 5 + 1 * 3 ^ 5 = 0
    exact zmod5_aux1
  have hL3 : Lsum α 3 = 0 := by
    rw [Lsum, Fin.sum_univ_four, hu0, hu1, hu2, hu3]
    change (4 : ZMod 5) * 0 ^ 6 + 3 * 1 ^ 6 + 2 * 2 ^ 6 + 1 * 3 ^ 6 = 0
    exact zmod5_aux2
  have hIcc : Finset.Icc 1 2 = {1, 2} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hH : ∀ j : Fin 4,
      pcm 3 α v 1 0 1 0 j =
        uW α j * (α j ^ 3 - α j ^ 2 + 4) := by
    intro j
    dsimp only [pcm, Matrix.of_apply, v]
    rw [if_neg (by decide : ¬ ((0 : Fin (4 - 3)).val < 4 - (3 + 1))),
        if_pos (by decide : (0 : Fin (4 - 3)).val = 4 - (3 + 1)),
        div_one, inv_one]
    change uW α j *
      (α j ^ 3 - ∑ m ∈ Finset.Icc 1 2, Lsum α m * α j ^ (3 - m) +
        ((∑ m ∈ Finset.Icc 1 2, Lsum α m * Lsum α (3 - m)) -
          1 * (1 + 1 * Lsum α 3)) * α j ^ 0) = _
    rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [Nat.reduceSub, hL1, hL2, hL3, pow_zero, mul_one, one_mul, zero_mul, mul_zero,
      add_zero, zero_add]
    rw [show (0 - 1 : ZMod 5) = 4 from rfl]
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0
  simp only [hH, hu0, hu1, hu2, hu3] at h0
  have hval :
      (4 : ZMod 5) * (0 ^ 3 - 0 ^ 2 + 4) * 0 ^ 2 +
      3 * (1 ^ 3 - 1 ^ 2 + 4) * 1 ^ 2 +
      2 * (2 ^ 3 - 2 ^ 2 + 4) * 2 ^ 2 +
      1 * (3 ^ 3 - 3 ^ 2 + 4) * 3 ^ 2 = 4 := by
    exact zmod5_aux3
  change (4 : ZMod 5) * (0 ^ 3 - 0 ^ 2 + 4) * 0 ^ 2 +
      3 * (1 ^ 3 - 1 ^ 2 + 4) * 1 ^ 2 +
      2 * (2 ^ 3 - 2 ^ 2 + 4) * 2 ^ 2 +
      1 * (3 ^ 3 - 3 ^ 2 + 4) * 3 ^ 2 = 0 at h0
  rw [hval] at h0
  have h40 : (4 : ℕ) = 0 := congr_arg ZMod.val h0
  omega

theorem refute_claim_6 : ¬ claim_6 := by
  intro H
  let α : Fin 8 → ZMod 23 := ![2, 4, 6, 10, 12, 16, 17, 22]
  let v : Fin 8 → ZMod 23 := ![2, 8, 5, 8, 8, 5, 11, 1]
  let η : ZMod 23 := 4
  let G : Fin 4 → Fin 8 → ZMod 23 :=
    ![![2, 8, 5, 8, 8, 5, 11, 1],
      ![4, 9, 7, 11, 4, 11, 3, 22],
      ![8, 13, 19, 18, 2, 15, 5, 1],
      ![22, 1, 9, 4, 13, 21, 15, 3]]
  let L : Fin 4 → Fin 8 → ZMod 23 :=
    ![![16, 12, 21, 17, 0, 0, 0, 0],
      ![4, 1, 7, 8, 0, 0, 0, 0],
      ![2, 20, 1, 22, 0, 0, 0, 0],
      ![17, 4, 9, 12, 0, 0, 0, 0]]
  let K : Fin 8 → Fin 4 → ZMod 23 :=
    ![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![12, 14, 6, 14],
      ![15, 6, 22, 5],
      ![17, 19, 19, 2],
      ![11, 17, 1, 2]]
  have hα : Function.Injective α := by
    change ∀ i j : Fin 8, (![2, 4, 6, 10, 12, 16, 17, 22] : Fin 8 → ZMod 23) i =
      (![2, 4, 6, 10, 12, 16, 17, 22] : Fin 8 → ZMod 23) j → i = j
    decide
  have hv : ∀ i : Fin 8, v i ≠ 0 := by dsimp only [v]; decide
  have hη : η ≠ 0 := by dsimp only [η]; decide
  have hGGT : ∀ r s : Fin 4, ∑ j : Fin 8, G r j * G s j = 0 := by dsimp only [G]; decide
  have hID : ∀ j i : Fin 8,
      (if j = i then (1 : ZMod 23) else 0) =
        (∑ r : Fin 4, G r j * L r i) + (∑ r : Fin 4, K j r * G r i) := by
    dsimp only [G, L, K]; decide
  have hG0 : ∀ j : Fin 8, v j * α j ^ 0 = G 0 j := by dsimp only [α, v, G]; decide
  have hG1 : ∀ j : Fin 8, v j * α j ^ 1 = G 1 j := by dsimp only [α, v, G]; decide
  have hG2 : ∀ j : Fin 8, v j * α j ^ 2 = G 2 j := by dsimp only [α, v, G]; decide
  have hG3 : ∀ j : Fin 8, v j * (α j ^ 3 + η * α j ^ 6) = G 3 j := by
    dsimp only [α, v, η, G]; decide
  haveI : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hT : ∀ (a : Fin 4 → ZMod 23) (j : Fin 8),
      v j * (∑ i : Fin 4, a i * α j ^ (i : ℕ) +
        (if hk : 3 < 4 then η * a ⟨3, hk⟩ * α j ^ (4 - 1 + 3) else 0)) =
      ∑ r : Fin 4, a r * G r j := by
    intro a j
    simp only [show (3 : ℕ) < 4 by omega, dite_true, Fin.sum_univ_four]
    rw [← hG0 j, ← hG1 j, ← hG2 j, ← hG3 j]
    change v j * (a 0 * α j ^ 0 + a 1 * α j ^ 1 + a 2 * α j ^ 2 + a 3 * α j ^ 3 +
      η * a 3 * α j ^ 6) =
      a 0 * (v j * α j ^ 0) + a 1 * (v j * α j ^ 1) + a 2 * (v j * α j ^ 2) +
      a 3 * (v j * (α j ^ 3 + η * α j ^ 6))
    ring
  have hmem_G : ∀ r : Fin 4, G r ∈ tgrsCode 4 α v 3 3 η := by
    intro r
    refine ⟨fun i => if i = r then 1 else 0, ?_⟩
    funext j
    change v j * (∑ i : Fin 4, (if i = r then (1 : ZMod 23) else 0) * α j ^ (i : ℕ) +
      (if hk : 3 < 4 then η * (if (⟨3, hk⟩ : Fin 4) = r then (1 : ZMod 23) else 0) *
        α j ^ (4 - 1 + 3) else 0)) = G r j
    rw [hT]
    simp
  have hSD : tgrsCode 4 α v 3 3 η =
      dualCode (tgrsCode 4 α v 3 3 η) := by
    ext c
    constructor
    · rintro ⟨a, rfl⟩ c' ⟨b, rfl⟩
      have h1 : ∀ j : Fin 8,
          (v j * (∑ i : Fin 4, a i * α j ^ (i : ℕ) +
            (if hk : 3 < 4 then η * a ⟨3, hk⟩ * α j ^ (4 - 1 + 3) else 0))) *
          (v j * (∑ i : Fin 4, b i * α j ^ (i : ℕ) +
            (if hk : 3 < 4 then η * b ⟨3, hk⟩ * α j ^ (4 - 1 + 3) else 0))) =
          (∑ r : Fin 4, a r * G r j) * (∑ s : Fin 4, b s * G s j) := by
        intro j; rw [hT a j, hT b j]
      change ∑ j : Fin 8,
        (v j * (∑ i : Fin 4, a i * α j ^ (i : ℕ) +
          (if hk : 3 < 4 then η * a ⟨3, hk⟩ * α j ^ (4 - 1 + 3) else 0))) *
        (v j * (∑ i : Fin 4, b i * α j ^ (i : ℕ) +
          (if hk : 3 < 4 then η * b ⟨3, hk⟩ * α j ^ (4 - 1 + 3) else 0))) = 0
      simp_rw [h1, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hfac : ∑ j : Fin 8, a r * G r j * (b s * G s j) =
          a r * b s * ∑ j : Fin 8, G r j * G s j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac, hGGT r s, mul_zero]
    · intro hc
      refine ⟨fun r => ∑ i : Fin 8, L r i * c i, ?_⟩
      funext j
      change v j * (∑ i : Fin 4, (∑ l : Fin 8, L i l * c l) * α j ^ (i : ℕ) +
        (if hk : 3 < 4 then η * (∑ l : Fin 8, L ⟨3, hk⟩ l * c l) *
          α j ^ (4 - 1 + 3) else 0)) = c j
      rw [hT]
      have h_orth : ∀ r : Fin 4, ∑ i : Fin 8, G r i * c i = 0 := by
        intro r
        have := hc (G r) (hmem_G r)
        simpa [mul_comm] using this
      have h_second : ∑ i : Fin 8, ∑ r : Fin 4, K j r * G r i * c i = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun r _ => ?_
        have : ∑ i : Fin 8, K j r * G r i * c i = K j r * ∑ i : Fin 8, G r i * c i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, h_orth r, mul_zero]
      calc ∑ r : Fin 4, (∑ i : Fin 8, L r i * c i) * G r j
          = ∑ i : Fin 8, ∑ r : Fin 4, G r j * L r i * c i := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
        _ = (∑ i : Fin 8, ∑ r : Fin 4, G r j * L r i * c i) +
            (∑ i : Fin 8, ∑ r : Fin 4, K j r * G r i * c i) := by
            rw [h_second, add_zero]
        _ = ∑ i : Fin 8, ((∑ r : Fin 4, G r j * L r i) + (∑ r : Fin 4, K j r * G r i)) * c i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [add_mul, Finset.sum_mul, Finset.sum_mul]
        _ = ∑ i : Fin 8, (if j = i then (1 : ZMod 23) else 0) * c i := by
            refine Finset.sum_congr rfl fun i _ => by rw [← hID j i]
        _ = c j := by simp
  have hspec := (H (ZMod 23) 8 4 3 3 rfl (by omega) (by omega) (by omega) (by omega)
    (by rw [ZMod.card]; omega) α v hα hv η hη).2 (by omega) hSD
  exact absurd hspec.1 (by omega)

theorem refute_claim_12 : ¬ claim_12 := by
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
      ⟨2, by omega⟩ ⟨2, by omega⟩ F hF K hK β hβ0 hβK η rfl α hα_inj hα_range v hv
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

theorem refute_claim_7 : ¬ claim_7 := by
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

end Audit.A3782
