import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

set_option autoImplicit false

namespace Audit.A3041

def evalWord {k t : ℕ} (w : Fin t → Fin k × Bool) : FreeGroup (Fin k) :=
  FreeGroup.mk (List.ofFn w)

def evalPerm {k t n : ℕ} (w : Fin t → Fin k × Bool)
    (σ : Fin k → Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (List.ofFn w).foldl
    (fun p a => (if a.2 then σ a.1 else (σ a.1)⁻¹) * p) 1

def IsPrimitiveIn {k : ℕ} (J : Subgroup (FreeGroup (Fin k))) (w : FreeGroup (Fin k)) : Prop :=
  ∃ (α : Type) (e : FreeGroup α ≃* J) (a : α), (e (FreeGroup.of a) : FreeGroup (Fin k)) = w

def HasFiniteRank {k : ℕ} (J : Subgroup (FreeGroup (Fin k))) (r : ℕ) : Prop :=
  Nonempty (FreeGroup (Fin r) ≃* J)

noncomputable def primRank {k : ℕ} (w : FreeGroup (Fin k)) : WithTop ℕ :=
  sInf {r : WithTop ℕ | ∃ (n : ℕ) (J : Subgroup (FreeGroup (Fin k))),
    r = (n : WithTop ℕ) ∧ w ∈ J ∧ HasFiniteRank J n ∧ ¬ IsPrimitiveIn J w}

def critSubgroups {k : ℕ} (w : FreeGroup (Fin k)) : Set (Subgroup (FreeGroup (Fin k))) :=
  {J | w ∈ J ∧ ¬ IsPrimitiveIn J w ∧ ∃ n : ℕ, HasFiniteRank J n ∧ (n : WithTop ℕ) = primRank w}

noncomputable def expectedFixedPts {k t : ℕ} (w : Fin t → Fin k × Bool) (n : ℕ) : ℝ :=
  (∑ σ : Fin k → Equiv.Perm (Fin n),
    (Fintype.card {i : Fin n // evalPerm w σ i = i} : ℝ)) /
  (Fintype.card (Fin k → Equiv.Perm (Fin n)) : ℝ)

noncomputable def returnWords (k t : ℕ) : ℕ :=
  Set.ncard {w : Fin t → Fin k × Bool | evalWord w = 1}

noncomputable def wordCountPrimRank (k : ℕ) (m : WithTop ℕ) (t : ℕ) : ℕ :=
  Set.ncard {w : Fin t → Fin k × Bool | primRank (evalWord w) = m}

noncomputable def reducedWordCountPrimRank (k : ℕ) (m : WithTop ℕ) (t : ℕ) : ℕ :=
  Set.ncard {w : FreeGroup (Fin k) | FreeGroup.norm w = t ∧ primRank w = m}

/-- Claim 4.7: Exponential growth rate of length-t words reducing to 1 in F_k. -/
def claim_1 : Prop :=
  ∀ (k : ℕ), 1 ≤ k →
    Filter.limsup (fun t : ℕ => (returnWords k t : ℝ) ^ ((1 : ℝ) / (t : ℝ))) Filter.atTop =
      2 * Real.sqrt (2 * (k : ℝ) - 1)

/-- Claim 5.2: Uniform bound on expected fixed points when pi(w) = 0 and n > t^2. -/
def claim_2 : Prop :=
  ∀ (k t n : ℕ) (w : Fin t → Fin k × Bool) (m : ℕ),
    primRank (evalWord w) = (m : WithTop ℕ) → m = 0 → n > t ^ 2 →
    expectedFixedPts w n ≤
      1 + (1 / ((n : ℝ) ^ ((m : ℤ) - 1))) *
        ((Set.ncard (critSubgroups (evalWord w)) : ℝ) +
          ((t : ℝ) ^ (2 + 2 * m)) / ((n : ℝ) - (t : ℝ) ^ 2))

/-- Theorem 8.5: Distribution of primitivity ranks among non-reduced words of length t. -/
def claim_3 : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    Filter.Tendsto
      (fun t : ℕ => (wordCountPrimRank k (0 : ℕ) t : ℝ) ^ ((1 : ℝ) / (t : ℝ)))
      (Filter.atTop ⊓ Filter.principal {t : ℕ | Even t})
      (nhds (2 * Real.sqrt (2 * (k : ℝ) - 1))) ∧
    (∀ (m : ℕ), 1 ≤ m → m ≤ k →
      Filter.Tendsto
        (fun t : ℕ => (wordCountPrimRank k (m : ℕ) t : ℝ) ^ ((1 : ℝ) / (t : ℝ)))
        Filter.atTop
        (nhds (if (2 * (m : ℝ) - 1) ≤ Real.sqrt (2 * (k : ℝ) - 1)
               then 2 * Real.sqrt (2 * (k : ℝ) - 1)
               else (2 * (m : ℝ) - 1) + (2 * (k : ℝ) - 1) / (2 * (m : ℝ) - 1)))) ∧
    Filter.Tendsto
      (fun t : ℕ => (wordCountPrimRank k ⊤ t : ℝ) ^ ((1 : ℝ) / (t : ℝ)))
      Filter.atTop
      (nhds (2 * (k : ℝ) - 2 + 2 / (2 * (k : ℝ) - 3)))

/-- Theorem 8.2: Distribution of primitivity ranks among reduced words of length t. -/
def claim_4 : Prop :=
  ∀ (k m : ℕ), 2 ≤ k → 1 ≤ m → m ≤ k →
    Filter.limsup (fun t : ℕ => (reducedWordCountPrimRank k (m : ℕ) t : ℝ) ^ ((1 : ℝ) / (t : ℝ)))
      Filter.atTop =
      if (2 * (m : ℝ) - 1) ≤ Real.sqrt (2 * (k : ℝ) - 1)
      then Real.sqrt (2 * (k : ℝ) - 1)
      else 2 * (m : ℝ) - 1

-- =========================================================================
-- Proof of Claim 5.2 (prove_claim_2)
-- =========================================================================

private theorem foldl_evalPerm_eq_lift {k n : ℕ} (σ : Fin k → Equiv.Perm (Fin n)) :
    ∀ (L : List (Fin k × Bool)) (p : Equiv.Perm (Fin n)),
      MulOpposite.op (L.foldl (fun q a => (if a.2 then σ a.1 else (σ a.1)⁻¹) * q) p) =
      MulOpposite.op p * FreeGroup.lift (fun j => MulOpposite.op (σ j)) (FreeGroup.mk L)
  | [], p => by simp
  | a :: L, p => by
      simp only [List.foldl_cons]
      rw [foldl_evalPerm_eq_lift σ L]
      have hcons : FreeGroup.mk (a :: L) = FreeGroup.mk [a] * FreeGroup.mk L := rfl
      rw [hcons, map_mul, ← mul_assoc]
      congr 1
      rcases a with ⟨j, b⟩
      cases b
      · change MulOpposite.op ((σ j)⁻¹ * p) = MulOpposite.op p * FreeGroup.lift (fun j => MulOpposite.op (σ j)) (FreeGroup.of j)⁻¹
        rw [map_inv, FreeGroup.lift_apply_of]
        simp [MulOpposite.op_mul, MulOpposite.op_inv]
      · change MulOpposite.op (σ j * p) = MulOpposite.op p * FreeGroup.lift (fun j => MulOpposite.op (σ j)) (FreeGroup.of j)
        rw [FreeGroup.lift_apply_of]
        simp [MulOpposite.op_mul]

private theorem evalPerm_eq_one_of_evalWord_eq_one {k t n : ℕ}
    (w : Fin t → Fin k × Bool) (hw : evalWord w = 1) (σ : Fin k → Equiv.Perm (Fin n)) :
    evalPerm w σ = 1 := by
  apply MulOpposite.op_injective
  unfold evalPerm
  rw [foldl_evalPerm_eq_lift]
  change MulOpposite.op (1 : Equiv.Perm (Fin n)) * _ = _
  rw [show FreeGroup.mk (List.ofFn w) = evalWord w from rfl, hw, map_one, mul_one]

private theorem freeGroup_fin0_subsingleton : Subsingleton (FreeGroup (Fin 0)) := by
  refine ⟨fun x y => ?_⟩
  have hnil : ∀ z : FreeGroup (Fin 0), z.toWord = [] := by
    intro z
    cases hz : z.toWord with
    | nil => rfl
    | cons a _ => exact Fin.elim0 a.1
  exact FreeGroup.toWord_injective ((hnil x).trans (hnil y).symm)

private theorem not_isPrimitiveIn_bot {k : ℕ} :
    ¬ IsPrimitiveIn (⊥ : Subgroup (FreeGroup (Fin k))) 1 := by
  rintro ⟨α, e, a, ha⟩
  have hsub : Subsingleton (⊥ : Subgroup (FreeGroup (Fin k))) := inferInstance
  have h1 : FreeGroup.of a = (1 : FreeGroup α) :=
    e.injective (Subsingleton.elim _ _)
  exact FreeGroup.of_ne_one a h1

private theorem hasFiniteRank_bot {k : ℕ} :
    HasFiniteRank (⊥ : Subgroup (FreeGroup (Fin k))) 0 := by
  haveI : Subsingleton (FreeGroup (Fin 0)) := freeGroup_fin0_subsingleton
  refine ⟨{ toFun := fun _ => 1
            invFun := fun _ => 1
            left_inv := fun x => Subsingleton.elim _ _
            right_inv := fun y => Subsingleton.elim _ _
            map_mul' := fun _ _ => by simp }⟩

private theorem primRank_one {k : ℕ} : primRank (1 : FreeGroup (Fin k)) = 0 := by
  unfold primRank
  apply le_antisymm
  · apply csInf_le'
    exact ⟨0, ⊥, rfl, Subgroup.one_mem ⊥, hasFiniteRank_bot, not_isPrimitiveIn_bot⟩
  · exact bot_le

private theorem eq_one_of_primRank_eq_zero {k : ℕ} {u : FreeGroup (Fin k)}
    (h : primRank u = 0) : u = 1 := by
  have hmem : (0 : WithTop ℕ) ∈ {r : WithTop ℕ | ∃ (n : ℕ) (J : Subgroup (FreeGroup (Fin k))),
      r = (n : WithTop ℕ) ∧ u ∈ J ∧ HasFiniteRank J n ∧ ¬ IsPrimitiveIn J u} := by
    by_contra hnot
    have hge : (1 : WithTop ℕ) ≤ primRank u := by
      unfold primRank
      refine le_csInf ?_ ?_
      · by_cases hp : IsPrimitiveIn (⊤ : Subgroup (FreeGroup (Fin k))) u
        · exact Set.nonempty_iff_ne_empty.mpr fun he => by
            have htop : primRank u = ⊤ := by unfold primRank; rw [he]; simp
            rw [h] at htop; exact absurd htop (by decide)
        · exact ⟨(k : WithTop ℕ), k, ⊤, rfl, trivial, ⟨Subgroup.topEquiv.symm⟩, hp⟩
      · rintro r ⟨n, J, rfl, hu, hr, hnp⟩
        cases n with
        | zero => exact absurd ⟨0, J, rfl, hu, hr, hnp⟩ hnot
        | succ n' => exact WithTop.coe_le_coe.mpr (Nat.succ_le_succ (Nat.zero_le n'))
    rw [h] at hge
    exact absurd hge (by decide)
  rcases hmem with ⟨n, J, hn, hu, ⟨e⟩, _⟩
  have hn0 : n = 0 := WithTop.coe_injective hn.symm
  subst hn0
  haveI : Subsingleton (FreeGroup (Fin 0)) := freeGroup_fin0_subsingleton
  have hsubJ : Subsingleton J := e.surjective.subsingleton
  have hJ1 : (⟨u, hu⟩ : J) = 1 := Subsingleton.elim _ _
  exact congrArg Subtype.val hJ1

private theorem critSubgroups_one {k : ℕ} :
    critSubgroups (1 : FreeGroup (Fin k)) = {⊥} := by
  ext J
  simp only [critSubgroups, Set.mem_setOf_eq, Set.mem_singleton_iff, primRank_one]
  constructor
  · rintro ⟨_, _, n, ⟨e⟩, hn⟩
    have hn0 : n = 0 := WithTop.coe_injective hn
    subst hn0
    haveI : Subsingleton (FreeGroup (Fin 0)) := freeGroup_fin0_subsingleton
    have hsubJ : Subsingleton J := e.surjective.subsingleton
    ext x
    simp only [Subgroup.mem_bot]
    constructor
    · intro hx
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : J) 1)
    · rintro rfl; exact J.one_mem
  · rintro rfl
    exact ⟨Subgroup.one_mem ⊥, not_isPrimitiveIn_bot, 0, hasFiniteRank_bot, rfl⟩

theorem prove_claim_2 : claim_2 := by
  intro k t n w m hm hm0 hnt
  subst hm0
  have hu1 : evalWord w = 1 := eq_one_of_primRank_eq_zero hm
  have hE : expectedFixedPts w n = (n : ℝ) := by
    unfold expectedFixedPts
    have hcard : ∀ σ : Fin k → Equiv.Perm (Fin n),
        Fintype.card {i : Fin n // evalPerm w σ i = i} = n := by
      intro σ
      have h1 := evalPerm_eq_one_of_evalWord_eq_one w hu1 σ
      simp [h1]
    simp_rw [hcard]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (Fintype.card (Fin k → Equiv.Perm (Fin n)) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Fin k → Equiv.Perm (Fin n))
    field_simp [ne_of_gt hpos]
  rw [hE, hu1, critSubgroups_one, Set.ncard_singleton]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le (t ^ 2)) hnt
    exact_mod_cast this
  have hsub_pos : (0 : ℝ) < (n : ℝ) - (t : ℝ) ^ 2 := by
    have : (t : ℝ) ^ 2 < (n : ℝ) := by exact_mod_cast hnt
    linarith
  have hfrac_nonneg : (0 : ℝ) ≤ ((t : ℝ) ^ (2 + 2 * 0)) / ((n : ℝ) - (t : ℝ) ^ 2) :=
    div_nonneg (by positivity) (le_of_lt hsub_pos)
  simp only [Nat.cast_zero, zero_sub, zpow_neg_one, one_div, inv_inv]
  nlinarith

-- =========================================================================
-- Shared Tree Random-Walk Machinery (for Claim 4.7 and Theorem 8.5)
-- =========================================================================

private def snocW {α : Type*} {t : ℕ} (w : Fin t → α) (a : α) : Fin (t + 1) → α :=
  fun i => if h : i.val < t then w ⟨i.val, h⟩ else a

private def initW {α : Type*} {t : ℕ} (w : Fin (t + 1) → α) : Fin t → α :=
  fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

private theorem initW_snocW {α : Type*} {t : ℕ} (w : Fin t → α) (a : α) :
    initW (snocW w a) = w := by
  funext i; simp [initW, snocW, i.isLt]

private theorem snocW_last {α : Type*} {t : ℕ} (w : Fin t → α) (a : α) :
    snocW w a (Fin.last t) = a := by
  simp [snocW]

private theorem snocW_initW_self {α : Type*} {t : ℕ} (w : Fin (t + 1) → α) :
    snocW (initW w) (w (Fin.last t)) = w := by
  funext i
  simp only [snocW, initW]
  split_ifs with h
  · rfl
  · have hi : i = Fin.last t := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
    rw [hi]

private theorem evalWord_snoc {k t : ℕ} (w : Fin t → Fin k × Bool) (a : Fin k × Bool) :
    evalWord (snocW w a) = evalWord w * FreeGroup.mk [a] := by
  unfold evalWord
  have hlist : List.ofFn (snocW w a) = List.ofFn w ++ [a] := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_ofFn, snocW]
    split_ifs with h
    · rw [List.getElem_append_left (by simp [h]), List.getElem_ofFn]
    · have hi_eq : i = t := by simp at hi1; omega
      subst hi_eq
      rw [List.getElem_append_right (by simp)]
      simp
  rw [hlist]; rfl

private theorem norm_mul_mk_step {k : ℕ} (u : FreeGroup (Fin k)) (a : Fin k × Bool) :
    FreeGroup.norm (u * FreeGroup.mk [a]) =
      if u.toWord.getLast? = some (a.1, !a.2) then FreeGroup.norm u - 1
      else FreeGroup.norm u + 1 := by
  unfold FreeGroup.norm
  rw [FreeGroup.toWord_mul_mk_eq]
  split_ifs with h
  · simp [List.length_dropLast]
  · simp [List.length_concat]

private theorem sum_step_weight {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (hβ : 0 < β) (u : FreeGroup (Fin k)) :
    ∑ a : Fin k × Bool, β ^ FreeGroup.norm (u * FreeGroup.mk [a]) ≤
      max (2 * (k : ℝ) * β) (β⁻¹ + (2 * (k : ℝ) - 1) * β) * β ^ FreeGroup.norm u := by
  have hcard_all : (Fintype.card (Fin k × Bool) : ℝ) = 2 * (k : ℝ) := by
    simp [Fintype.card_prod, mul_comm]
  cases hlast : u.toWord.getLast? with
  | none =>
      have hnil : u.toWord = [] := List.getLast?_eq_none_iff.mp hlast
      have hnorm : FreeGroup.norm u = 0 := by simp [FreeGroup.norm, hnil]
      have hstep : ∀ a : Fin k × Bool, FreeGroup.norm (u * FreeGroup.mk [a]) = 1 := by
        intro a; rw [norm_mul_mk_step, hlast]; simp [hnorm]
      simp_rw [hstep, pow_one, hnorm, pow_zero, mul_one]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_all]
      exact le_max_left _ _
  | some p =>
      have hne : u.toWord ≠ [] := by
        intro h; rw [h] at hlast; simp at hlast
      have hpos : 1 ≤ FreeGroup.norm u := Nat.one_le_iff_ne_zero.mpr (by simp [FreeGroup.norm, hne])
      set target : Fin k × Bool := (p.1, !p.2)
      have hsplit :
          ∑ a : Fin k × Bool, β ^ FreeGroup.norm (u * FreeGroup.mk [a]) =
          β ^ (FreeGroup.norm u - 1) +
            ∑ a ∈ Finset.univ.erase target, β ^ (FreeGroup.norm u + 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ target)]
        congr 1
        · rw [norm_mul_mk_step, hlast]
          simp [target]
        · refine Finset.sum_congr rfl fun a ha => ?_
          have hne_t : a ≠ target := Finset.ne_of_mem_erase ha
          rw [norm_mul_mk_step, hlast]
          have hcond : ¬ (some p = some (a.1, !a.2)) := by
            intro heq
            have hp : p = (a.1, !a.2) := Option.some.inj heq
            apply hne_t
            exact Prod.ext (congrArg Prod.fst hp).symm (by have := congrArg Prod.snd hp; simp [target, this])
          rw [if_neg hcond]
      rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ target),
        Finset.card_univ, nsmul_eq_mul]
      have hcard_er : ((Fintype.card (Fin k × Bool) - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        have h1 : 1 ≤ Fintype.card (Fin k × Bool) := by
          simp [Fintype.card_prod]; omega
        rw [Nat.cast_sub h1, hcard_all]; simp
      rw [hcard_er]
      have hpow1 : β ^ (FreeGroup.norm u - 1) = β⁻¹ * β ^ FreeGroup.norm u := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
        rw [hm, Nat.add_sub_cancel, pow_succ']
        field_simp [ne_of_gt hβ]
      have hpow2 : β ^ (FreeGroup.norm u + 1) = β * β ^ FreeGroup.norm u := by
        rw [pow_succ']
      rw [hpow1, hpow2]
      have heq : β⁻¹ * β ^ FreeGroup.norm u + (2 * (k : ℝ) - 1) * (β * β ^ FreeGroup.norm u) =
          (β⁻¹ + (2 * (k : ℝ) - 1) * β) * β ^ FreeGroup.norm u := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem sum_words_weight_le {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (hβ : 0 < β) :
    ∀ t : ℕ,
      ∑ w : Fin t → Fin k × Bool, β ^ FreeGroup.norm (evalWord w) ≤
        (max (2 * (k : ℝ) * β) (β⁻¹ + (2 * (k : ℝ) - 1) * β)) ^ t
  | 0 => by
      have huniq : ∀ w : Fin 0 → Fin k × Bool, evalWord w = 1 := by
        intro w; unfold evalWord
        have : List.ofFn w = [] := List.eq_nil_of_length_eq_zero (by simp)
        rw [this]; rfl
      simp [huniq]
  | t + 1 => by
      set M : ℝ := max (2 * (k : ℝ) * β) (β⁻¹ + (2 * (k : ℝ) - 1) * β)
      have hM : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
      let e : (Fin t → Fin k × Bool) × (Fin k × Bool) ≃ (Fin (t + 1) → Fin k × Bool) :=
        { toFun := fun p => snocW p.1 p.2
          invFun := fun w => (initW w, w (Fin.last t))
          left_inv := fun p => Prod.ext (initW_snocW p.1 p.2) (snocW_last p.1 p.2)
          right_inv := fun w => snocW_initW_self w }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      calc
        ∑ w : Fin t → Fin k × Bool, ∑ a : Fin k × Bool, β ^ FreeGroup.norm (evalWord (snocW w a))
            = ∑ w : Fin t → Fin k × Bool, ∑ a : Fin k × Bool, β ^ FreeGroup.norm (evalWord w * FreeGroup.mk [a]) := by
              refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => ?_
              rw [evalWord_snoc]
        _ ≤ ∑ w : Fin t → Fin k × Bool, M * β ^ FreeGroup.norm (evalWord w) := by
              refine Finset.sum_le_sum fun w _ => sum_step_weight hk β hβ (evalWord w)
        _ = M * ∑ w : Fin t → Fin k × Bool, β ^ FreeGroup.norm (evalWord w) := by
              rw [Finset.mul_sum]
        _ ≤ M * M ^ t := mul_le_mul_of_nonneg_left (sum_words_weight_le hk β hβ t) hM
        _ = M ^ (t + 1) := by rw [pow_succ']

-- =========================================================================
-- Proof of Claim 4.7 (prove_claim_1)
-- =========================================================================

private theorem returnWords_le_pow {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    (returnWords k t : ℝ) ≤ (2 * Real.sqrt (2 * (k : ℝ) - 1)) ^ t := by
  have hk2 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  set s : ℝ := Real.sqrt (2 * (k : ℝ) - 1)
  have hs : 0 < s := Real.sqrt_pos.mpr hk2
  have hs2 : s ^ 2 = 2 * (k : ℝ) - 1 := Real.sq_sqrt (le_of_lt hk2)
  set β : ℝ := s⁻¹
  have hβ : 0 < β := inv_pos.mpr hs
  have hM : max (2 * (k : ℝ) * β) (β⁻¹ + (2 * (k : ℝ) - 1) * β) = 2 * s := by
    have hright : β⁻¹ + (2 * (k : ℝ) - 1) * β = 2 * s := by
      simp only [β, inv_inv]
      have : (2 * (k : ℝ) - 1) * s⁻¹ = s := by
        rw [← hs2]; field_simp [ne_of_gt hs]
      linarith
    have hleft : 2 * (k : ℝ) * β ≤ 2 * s := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hmul : 2 * (k : ℝ) ≤ 2 * s ^ 2 := by rw [hs2]; linarith
      calc 2 * (k : ℝ) * β = (2 * (k : ℝ)) / s := by simp [β, div_eq_mul_inv]
        _ ≤ (2 * s ^ 2) / s := div_le_div_of_nonneg_right hmul (le_of_lt hs)
        _ = 2 * s := by field_simp [ne_of_gt hs]
    rw [hright]
    exact max_eq_right hleft
  have hsum := sum_words_weight_le hk β hβ t
  rw [hM] at hsum
  have hcard_le : (returnWords k t : ℝ) ≤ ∑ w : Fin t → Fin k × Bool, β ^ FreeGroup.norm (evalWord w) := by
    classical
    unfold returnWords
    rw [Set.ncard_eq_toFinset_card']
    have hsub : {w : Fin t → Fin k × Bool | evalWord w = 1}.toFinset ⊆ Finset.univ := Finset.subset_univ _
    calc
      (({w : Fin t → Fin k × Bool | evalWord w = 1}.toFinset.card : ℕ) : ℝ)
          = ∑ w ∈ {w : Fin t → Fin k × Bool | evalWord w = 1}.toFinset, (1 : ℝ) := by simp
      _ = ∑ w ∈ {w : Fin t → Fin k × Bool | evalWord w = 1}.toFinset, β ^ FreeGroup.norm (evalWord w) := by
            refine Finset.sum_congr rfl fun w hw => ?_
            have h1 : evalWord w = 1 := by simpa using hw
            simp [h1]
      _ ≤ ∑ w : Fin t → Fin k × Bool, β ^ FreeGroup.norm (evalWord w) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  exact le_trans hcard_le hsum

private def dyckBal (t r : ℕ) : ℕ :=
  if Even (t + r) ∧ r ≤ t then
    let j := (t - r) / 2
    Nat.choose t j - (if j = 0 then 0 else Nat.choose t (j - 1))
  else 0

private theorem choose_mono_half (t j : ℕ) (hj : 2 * j ≤ t) :
    (if j = 0 then 0 else Nat.choose t (j - 1)) ≤ Nat.choose t j := by
  by_cases h0 : j = 0
  · simp [h0]
  · rw [if_neg h0]
    have hlt : j - 1 < t / 2 := by omega
    have h := Nat.choose_le_succ_of_lt_half_left (r := j - 1) (n := t) (by omega)
    simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)] using h

private theorem dyckBal_zero (r : ℕ) : dyckBal 0 r = if r = 0 then 1 else 0 := by
  unfold dyckBal
  cases r with
  | zero => simp
  | succ r' => simp

private theorem dyckBal_succ_zero (t : ℕ) : dyckBal (t + 1) 0 = dyckBal t 1 := by
  unfold dyckBal
  by_cases he : Even (t + 1)
  · have he' : Even (t + 1 + 0) := by simpa using he
    have hle1 : 1 ≤ t := by
      rcases he with ⟨m, hm⟩
      cases m with
      | zero => omega
      | succ m' => omega
    rw [if_pos ⟨he', Nat.zero_le _⟩, if_pos ⟨he, hle1⟩]
    rcases he with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by omega
    have hj1 : (t + 1 - 0) / 2 = m := by omega
    have hj2 : (t - 1) / 2 = m - 1 := by omega
    have ht : t = 2 * m - 1 := by omega
    simp only [hj1, hj2]
    rw [if_neg (by omega : m ≠ 0)]
    have hsym : Nat.choose (2 * m - 1) m = Nat.choose (2 * m - 1) (m - 1) := by
      rw [← Nat.choose_symm (by omega : m ≤ 2 * m - 1)]
      congr 1; omega
    have hp1 : Nat.choose (t + 1) m = 2 * Nat.choose (2 * m - 1) (m - 1) := by
      have h : Nat.choose (t + 1) m = Nat.choose (2 * m - 1) (m - 1) + Nat.choose (2 * m - 1) m := by
        simpa [show 2 * m - 1 + 1 = t + 1 by omega, show m - 1 + 1 = m by omega] using
          Nat.choose_succ_succ (2 * m - 1) (m - 1)
      rw [h, hsym]; ring
    by_cases hm2 : m = 1
    · subst hm2
      have ht1 : t = 1 := by omega
      simp [ht1]
    · rw [if_neg (by omega : m - 1 ≠ 0)]
      have hp2 : Nat.choose (t + 1) (m - 1) = Nat.choose (2 * m - 1) (m - 2) + Nat.choose (2 * m - 1) (m - 1) := by
        simpa [show 2 * m - 1 + 1 = t + 1 by omega, show m - 2 + 1 = m - 1 by omega] using
          Nat.choose_succ_succ (2 * m - 1) (m - 2)
      have hmono := choose_mono_half (2 * m - 1) (m - 1) (by omega)
      rw [if_neg (by omega : m - 1 ≠ 0)] at hmono
      rw [hp1, hp2, ht, show m - 1 - 1 = m - 2 by omega]
      omega
  · have h1 : ¬ (Even (t + 1 + 0) ∧ 0 ≤ t + 1) := by intro h; exact he (by simpa using h.1)
    have h2 : ¬ (Even (t + 1) ∧ 1 ≤ t) := by intro h; exact he h.1
    rw [if_neg h1, if_neg h2]

private theorem dyckBal_succ_succ (t r : ℕ) :
    dyckBal (t + 1) (r + 1) = dyckBal t r + dyckBal t (r + 2) := by
  unfold dyckBal
  by_cases he : Even (t + r)
  · have he1 : Even (t + 1 + (r + 1)) := by
      rcases he with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    have he2 : Even (t + (r + 2)) := by
      rcases he with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    by_cases hrt : r ≤ t
    · rw [if_pos (show Even (t + 1 + (r + 1)) ∧ r + 1 ≤ t + 1 from ⟨he1, Nat.succ_le_succ hrt⟩),
          if_pos (show Even (t + r) ∧ r ≤ t from ⟨he, hrt⟩)]
      have hj : (t + 1 - (r + 1)) / 2 = (t - r) / 2 := by omega
      simp only [hj]
      set j := (t - r) / 2
      have hj2 : 2 * j = t - r := by rcases he with ⟨m, hm⟩; omega
      by_cases hrt2 : r + 2 ≤ t
      · rw [if_pos (show Even (t + (r + 2)) ∧ r + 2 ≤ t from ⟨he2, hrt2⟩)]
        have hj' : (t - (r + 2)) / 2 = j - 1 := by omega
        have hjpos : 1 ≤ j := by omega
        simp only [hj']
        simp only [if_neg (by omega : j ≠ 0)]
        have hc1 : Nat.choose (t + 1) j = Nat.choose t (j - 1) + Nat.choose t j := by
          simpa [show j - 1 + 1 = j by omega] using Nat.choose_succ_succ t (j - 1)
        have hleA := choose_mono_half t j (by omega)
        rw [if_neg (by omega : j ≠ 0)] at hleA
        have hleB := choose_mono_half t (j - 1) (by omega)
        by_cases hj1 : j = 1
        · simp [hj1, hc1]
          omega
        · rw [if_neg (by omega : j - 1 ≠ 0)] at hleB ⊢
          have hc2 : Nat.choose (t + 1) (j - 1) = Nat.choose t (j - 2) + Nat.choose t (j - 1) := by
            simpa [show j - 2 + 1 = j - 1 by omega] using Nat.choose_succ_succ t (j - 2)
          rw [show j - 1 - 1 = j - 2 by omega] at hleB ⊢
          rw [hc1, hc2]
          omega
      · rw [if_neg (show ¬ (Even (t + (r + 2)) ∧ r + 2 ≤ t) from fun h => hrt2 h.2), add_zero]
        have hj0 : j = 0 := by omega
        simp [hj0]
    · have h1 : ¬ (Even (t + 1 + (r + 1)) ∧ r + 1 ≤ t + 1) := fun h => hrt (Nat.le_of_succ_le_succ h.2)
      have h2 : ¬ (Even (t + r) ∧ r ≤ t) := fun h => hrt h.2
      have h3 : ¬ (Even (t + (r + 2)) ∧ r + 2 ≤ t) := fun h => hrt (by omega)
      rw [if_neg h1, if_neg h2, if_neg h3]
  · have h1 : ¬ (Even (t + 1 + (r + 1)) ∧ r + 1 ≤ t + 1) := by
      intro h; apply he; rcases h.1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    have h2 : ¬ (Even (t + r) ∧ r ≤ t) := fun h => he h.1
    have h3 : ¬ (Even (t + (r + 2)) ∧ r + 2 ≤ t) := by
      intro h; apply he; rcases h.1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    rw [if_neg h1, if_neg h2, if_neg h3]

private noncomputable def wordsAtNorm (k t r : ℕ) : ℕ :=
  Set.ncard {w : Fin t → Fin k × Bool | FreeGroup.norm (evalWord w) = r}

private theorem wordsAtNorm_succ_zero (k t : ℕ) :
    wordsAtNorm k (t + 1) 0 = wordsAtNorm k t 1 := by
  classical
  unfold wordsAtNorm
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  let S1 := {w : Fin t → Fin k × Bool | FreeGroup.norm (evalWord w) = 1}.toFinset
  let S0 := {w : Fin (t + 1) → Fin k × Bool | FreeGroup.norm (evalWord w) = 0}.toFinset
  have hbij : ∀ w ∈ S1, ∃! a : Fin k × Bool, snocW w a ∈ S0 := by
    intro w hw
    have hnorm : FreeGroup.norm (evalWord w) = 1 := by simpa [S1] using hw
    have hlen : (evalWord w).toWord.length = 1 := hnorm
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hlen
    refine ⟨(p.1, !p.2), ?_, ?_⟩
    · simp only [S0, Set.mem_toFinset, Set.mem_setOf_eq, evalWord_snoc, norm_mul_mk_step, hp]
      simp [FreeGroup.norm, hp]
    · intro a ha
      simp only [S0, Set.mem_toFinset, Set.mem_setOf_eq, evalWord_snoc, norm_mul_mk_step, hp] at ha
      rw [show FreeGroup.norm (evalWord w) = 1 from hnorm] at ha
      split_ifs at ha with h
      · have hpeq : p = (a.1, !a.2) := Option.some.inj (by simpa using h)
        exact Prod.ext (congrArg Prod.fst hpeq).symm (by have := congrArg Prod.snd hpeq; simp [this])
  refine Finset.card_bij (fun w hw => initW w) ?_ ?_ ?_
  · intro w hw
    have h0 : FreeGroup.norm (evalWord w) = 0 := by simpa [S0] using hw
    have hsnoc : evalWord w = evalWord (initW w) * FreeGroup.mk [w (Fin.last t)] := by
      conv_lhs => rw [← snocW_initW_self w]
      exact evalWord_snoc (initW w) (w (Fin.last t))
    rw [hsnoc, norm_mul_mk_step] at h0
    simp only [S1, Set.mem_toFinset, Set.mem_setOf_eq]
    split_ifs at h0 with h
    · have hne : (evalWord (initW w)).toWord ≠ [] := by
        intro hn; rw [hn] at h; simp at h
      have hpos : 1 ≤ FreeGroup.norm (evalWord (initW w)) :=
        Nat.one_le_iff_ne_zero.mpr (by simp [FreeGroup.norm, hne])
      omega
  · intro w₁ hw₁ w₂ hw₂ hinit
    have h1 : initW w₁ ∈ S1 := by
      have h0 : FreeGroup.norm (evalWord w₁) = 0 := by simpa [S0] using hw₁
      have hsnoc : evalWord w₁ = evalWord (initW w₁) * FreeGroup.mk [w₁ (Fin.last t)] := by
        conv_lhs => rw [← snocW_initW_self w₁]
        exact evalWord_snoc (initW w₁) (w₁ (Fin.last t))
      rw [hsnoc, norm_mul_mk_step] at h0
      simp only [S1, Set.mem_toFinset, Set.mem_setOf_eq]
      split_ifs at h0 with h
      · have hne : (evalWord (initW w₁)).toWord ≠ [] := by
          intro hn; rw [hn] at h; simp at h
        have hpos : 1 ≤ FreeGroup.norm (evalWord (initW w₁)) :=
          Nat.one_le_iff_ne_zero.mpr (by simp [FreeGroup.norm, hne])
        omega
    obtain ⟨a, _, ha_uniq⟩ := hbij (initW w₁) h1
    have hw1_last : w₁ (Fin.last t) = a := ha_uniq (w₁ (Fin.last t)) (by dsimp only; rw [snocW_initW_self]; exact hw₁)
    have hw2_last : w₂ (Fin.last t) = a := ha_uniq (w₂ (Fin.last t)) (by dsimp only; rw [hinit, snocW_initW_self]; exact hw₂)
    rw [← snocW_initW_self w₁, ← snocW_initW_self w₂, hinit, hw1_last, hw2_last]
  · intro u hu
    obtain ⟨a, ha, _⟩ := hbij u hu
    exact ⟨snocW u a, ha, initW_snocW u a⟩

private theorem wordsAtNorm_succ_succ_ge {k : ℕ} (hk : 1 ≤ k) (t r : ℕ) :
    (2 * k - 1) * wordsAtNorm k t r + wordsAtNorm k t (r + 2) ≤ wordsAtNorm k (t + 1) (r + 1) := by
  classical
  unfold wordsAtNorm
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  set Sr := {w : Fin t → Fin k × Bool | FreeGroup.norm (evalWord w) = r}.toFinset
  set Sr2 := {w : Fin t → Fin k × Bool | FreeGroup.norm (evalWord w) = r + 2}.toFinset
  set Snext := {w : Fin (t + 1) → Fin k × Bool | FreeGroup.norm (evalWord w) = r + 1}.toFinset
  let e : (Fin t → Fin k × Bool) × (Fin k × Bool) ≃ (Fin (t + 1) → Fin k × Bool) :=
    { toFun := fun p => snocW p.1 p.2
      invFun := fun w => (initW w, w (Fin.last t))
      left_inv := fun p => Prod.ext (initW_snocW p.1 p.2) (snocW_last p.1 p.2)
      right_inv := fun w => snocW_initW_self w }
  set T := Finset.univ.filter (fun p : (Fin t → Fin k × Bool) × (Fin k × Bool) => e p ∈ Snext)
  have hcardT : T.card = Snext.card := by
    refine Finset.card_bij (fun p _ => e p) (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun _ _ _ _ h => e.injective h) ?_
    intro w hw
    exact ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hw⟩, e.apply_symm_apply w⟩
  rw [← hcardT]
  set T1 := T.filter (fun p => p.1 ∈ Sr)
  set T2 := T.filter (fun p => p.1 ∈ Sr2)
  have hdisj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hr1 : FreeGroup.norm (evalWord p.1) = r := by
      simpa [T1, Sr] using (Finset.mem_filter.mp hp1).2
    have hr2 : FreeGroup.norm (evalWord p.1) = r + 2 := by
      simpa [T2, Sr2] using (Finset.mem_filter.mp hp2).2
    omega
  have hsub : T1 ∪ T2 ⊆ T := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hT1 : (2 * k - 1) * Sr.card ≤ T1.card := by
    have hfiber : ∀ w ∈ Sr, 2 * k - 1 ≤ (Finset.univ.filter (fun a : Fin k × Bool => (w, a) ∈ T1)).card := by
      intro w hw
      have hnr : FreeGroup.norm (evalWord w) = r := by simpa [Sr] using hw
      cases hlast : (evalWord w).toWord.getLast? with
      | none =>
          have hall : Finset.univ.filter (fun a : Fin k × Bool => (w, a) ∈ T1) = Finset.univ := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, T1, T, Snext, e,
              Equiv.coe_fn_mk, Set.mem_toFinset, Set.mem_setOf_eq, evalWord_snoc, norm_mul_mk_step, hlast, hnr]
            exact ⟨by simp, hw⟩
          rw [hall, Finset.card_univ]
          simp [Fintype.card_prod]; omega
      | some p =>
          set bad : Fin k × Bool := (p.1, !p.2)
          have hsub_er : Finset.univ.erase bad ⊆ Finset.univ.filter (fun a : Fin k × Bool => (w, a) ∈ T1) := by
            intro a ha
            have hne : a ≠ bad := Finset.ne_of_mem_erase ha
            have hcond : ¬ (some p = some (a.1, !a.2)) := by
              intro heq
              have hp := Option.some.inj heq
              apply hne
              exact Prod.ext (congrArg Prod.fst hp).symm (by have := congrArg Prod.snd hp; simp [bad, this])
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, T1, T, Snext, e,
              Equiv.coe_fn_mk, Set.mem_toFinset, Set.mem_setOf_eq, evalWord_snoc, norm_mul_mk_step, hlast, hnr]
            exact ⟨by rw [if_neg hcond], hw⟩
          calc 2 * k - 1 = (Finset.univ.erase bad).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ bad), Finset.card_univ]
                simp [Fintype.card_prod, mul_comm]
            _ ≤ _ := Finset.card_le_card hsub_er
    have hbi : T1.card = ∑ w ∈ Sr, (Finset.univ.filter (fun a : Fin k × Bool => (w, a) ∈ T1)).card := by
      have hfib : T1.card = ∑ w ∈ Sr, (T1.filter (fun p => p.1 = w)).card :=
        Finset.card_eq_sum_card_fiberwise (f := Prod.fst) fun p hp => (Finset.mem_filter.mp hp).2
      rw [hfib]
      refine Finset.sum_congr rfl fun w _ => ?_
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        have ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hp2]; exact hp1
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
      · intro a ha
        exact ⟨(w, a), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, rfl⟩, rfl⟩
    rw [hbi]
    calc (2 * k - 1) * Sr.card = ∑ _ ∈ Sr, (2 * k - 1) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hfiber
  have hT2 : Sr2.card ≤ T2.card := by
    refine Finset.card_le_card_of_injOn (fun w =>
      match (evalWord w).toWord.getLast? with
      | some p => (w, (p.1, !p.2))
      | none => (w, (⟨0, hk⟩, true))) ?_ ?_
    · intro w hw
      have hnr : FreeGroup.norm (evalWord w) = r + 2 := by simpa [Sr2] using hw
      cases hlast : (evalWord w).toWord.getLast? with
      | none =>
          have hnil := List.getLast?_eq_none_iff.mp hlast
          have : FreeGroup.norm (evalWord w) = 0 := by simp [FreeGroup.norm, hnil]
          omega
      | some p =>
          simp only [Finset.mem_coe, T2, T, Snext, e, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_toFinset, Set.mem_setOf_eq, evalWord_snoc, norm_mul_mk_step, hlast, hnr]
          exact ⟨by simp, hw⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      cases h1 : (evalWord w₁).toWord.getLast? <;> cases h2 : (evalWord w₂).toWord.getLast? <;>
        simp [h1, h2] at heq <;> first | exact heq | exact heq.1
  calc (2 * k - 1) * Sr.card + Sr2.card ≤ T1.card + T2.card := Nat.add_le_add hT1 hT2
    _ = (T1 ∪ T2).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ T.card := Finset.card_le_card hsub

private theorem wordsAtNorm_ge_dyckBal {k : ℕ} (hk : 1 ≤ k) :
    ∀ t r : ℕ, (2 * k - 1) ^ ((t + r) / 2) * dyckBal t r ≤ wordsAtNorm k t r
  | 0, r => by
      rw [dyckBal_zero]
      cases r with
      | zero =>
          simp only [↓reduceIte, mul_one, pow_zero, wordsAtNorm]
          have hne : ({w : Fin 0 → Fin k × Bool | FreeGroup.norm (evalWord w) = 0}).Nonempty := by
            refine ⟨Fin.elim0, ?_⟩
            change FreeGroup.norm (FreeGroup.mk (List.ofFn (Fin.elim0 : Fin 0 → Fin k × Bool))) = 0
            rw [List.eq_nil_of_length_eq_zero (by simp : (List.ofFn (Fin.elim0 : Fin 0 → Fin k × Bool)).length = 0)]
            exact FreeGroup.norm_one
          exact Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hne).ne'
      | succ r' => simp
  | t + 1, 0 => by
      have h1 := wordsAtNorm_ge_dyckBal hk t 1
      have h2 := dyckBal_succ_zero t
      have h3 := wordsAtNorm_succ_zero k t
      simpa [h2, h3, Nat.add_zero] using h1
  | t + 1, r + 1 => by
      rw [dyckBal_succ_succ]
      have h1 := wordsAtNorm_ge_dyckBal hk t r
      have h2 := wordsAtNorm_ge_dyckBal hk t (r + 2)
      have hrec := wordsAtNorm_succ_succ_ge hk t r
      have hexp1 : (t + 1 + (r + 1)) / 2 = (t + r) / 2 + 1 := by omega
      have hexp2 : (t + 1 + (r + 1)) / 2 = (t + (r + 2)) / 2 := by omega
      calc (2 * k - 1) ^ ((t + 1 + (r + 1)) / 2) * (dyckBal t r + dyckBal t (r + 2))
          = (2 * k - 1) * ((2 * k - 1) ^ ((t + r) / 2) * dyckBal t r) +
            (2 * k - 1) ^ ((t + (r + 2)) / 2) * dyckBal t (r + 2) := by
              rw [mul_add]
              congr 1
              · rw [hexp1, pow_succ', mul_assoc]
              · rw [hexp2]
        _ ≤ (2 * k - 1) * wordsAtNorm k t r + wordsAtNorm k t (r + 2) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2
        _ ≤ wordsAtNorm k (t + 1) (r + 1) := hrec

private theorem returnWords_even_ge {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ((2 * Real.sqrt (2 * (k : ℝ) - 1)) ^ (2 * m)) / (((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) ≤
      (returnWords k (2 * m) : ℝ) := by
  have heq_rw : returnWords k (2 * m) = wordsAtNorm k (2 * m) 0 := by
    unfold returnWords wordsAtNorm
    congr 1; ext w; simp [FreeGroup.norm_eq_zero]
  rw [heq_rw]
  have hge := wordsAtNorm_ge_dyckBal hk (2 * m) 0
  have hbal : (m + 1) * dyckBal (2 * m) 0 = Nat.centralBinom m := by
    unfold dyckBal
    rw [if_pos ⟨⟨m, by omega⟩, Nat.zero_le _⟩]
    simp only [Nat.sub_zero, Nat.mul_div_cancel_left m Nat.two_pos, Nat.centralBinom_eq_two_mul_choose]
    cases m with
    | zero => simp
    | succ m' =>
        rw [if_neg (Nat.succ_ne_zero m')]
        have hmul : (m' + 2) * Nat.choose (2 * (m' + 1)) m' = (m' + 1) * Nat.choose (2 * (m' + 1)) (m' + 1) := by
          have h := Nat.choose_succ_right_eq (2 * (m' + 1)) m'
          rw [show 2 * (m' + 1) - m' = m' + 2 by omega] at h
          linarith
        have hle := choose_mono_half (2 * (m' + 1)) (m' + 1) (by omega)
        rw [if_neg (Nat.succ_ne_zero m')] at hle
        zify [hle]
        have hmulz : ((m' + 2 : ℕ) : ℤ) * (Nat.choose (2 * (m' + 1)) m' : ℤ) =
            ((m' + 1 : ℕ) : ℤ) * (Nat.choose (2 * (m' + 1)) (m' + 1) : ℤ) := by exact_mod_cast hmul
        push_cast at hmulz ⊢
        linarith
  have h4 : 4 ^ m ≤ (2 * m + 1) * Nat.centralBinom m := Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
  have hnat : (2 * k - 1) ^ m * 4 ^ m ≤ (m + 1) * (2 * m + 1) * wordsAtNorm k (2 * m) 0 := by
    have hge' : (2 * k - 1) ^ m * dyckBal (2 * m) 0 ≤ wordsAtNorm k (2 * m) 0 := by
      simpa using hge
    calc (2 * k - 1) ^ m * 4 ^ m
        ≤ (2 * k - 1) ^ m * ((2 * m + 1) * Nat.centralBinom m) := Nat.mul_le_mul_left _ h4
      _ = (2 * k - 1) ^ m * ((2 * m + 1) * ((m + 1) * dyckBal (2 * m) 0)) := by rw [hbal]
      _ = (m + 1) * (2 * m + 1) * ((2 * k - 1) ^ m * dyckBal (2 * m) 0) := by ring
      _ ≤ (m + 1) * (2 * m + 1) * wordsAtNorm k (2 * m) 0 := Nat.mul_le_mul_left _ hge'
  have hreal : ((2 * (k : ℝ) - 1) ^ m) * (4 : ℝ) ^ m ≤
      ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (wordsAtNorm k (2 * m) 0 : ℝ) := by
    have hk1 : 1 ≤ 2 * k := by omega
    have hcast : (((2 * k - 1) ^ m * 4 ^ m : ℕ) : ℝ) = ((2 * (k : ℝ) - 1) ^ m) * (4 : ℝ) ^ m := by
      push_cast [Nat.cast_sub hk1]; ring
    rw [← hcast]
    exact_mod_cast hnat
  have hden : (0 : ℝ) < ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) := by positivity
  rw [div_le_iff₀ hden]
  have hk2 : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpow : (2 * Real.sqrt (2 * (k : ℝ) - 1)) ^ (2 * m) = ((2 * (k : ℝ) - 1) ^ m) * (4 : ℝ) ^ m := by
    rw [pow_mul, mul_pow, Real.sq_sqrt hk2, mul_pow]
    norm_num; ring
  rw [hpow]
  linarith

private theorem tendsto_poly_inv_root :
    Filter.Tendsto (fun m : ℕ => (((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) ^ (-(1 : ℝ) / (2 * (m : ℝ))))
      Filter.atTop (nhds 1) := by
  have hlog : Filter.Tendsto
      (fun m : ℕ => -(1 : ℝ) / (2 * (m : ℝ)) * Real.log (((m : ℝ) + 1) * (2 * (m : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    have hlog_div : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hsq : Filter.Tendsto (fun m : ℕ => Real.log ((3 * ((m : ℝ) + 1)) ^ 2) / (2 * (m : ℝ)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun m : ℕ => 3 * (Real.log (3 * ((m : ℝ) + 1)) / (3 * ((m : ℝ) + 1))) * (((m : ℝ) + 1) / (m : ℝ)))
          Filter.atTop (nhds (3 * 0 * 1)) := by
        refine (Filter.Tendsto.mul ?_ ?_)
        · refine Filter.Tendsto.const_mul 3 ?_
          exact hlog_div.comp ((Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))
        · have : (fun m : ℕ => ((m : ℝ) + 1) / (m : ℝ)) =ᶠ[Filter.atTop] (fun m : ℕ => 1 + (m : ℝ)⁻¹) := by
            filter_upwards [Filter.eventually_ge_atTop 1] with m hm
            have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
            field_simp [hm0]
          refine Filter.Tendsto.congr' this.symm ?_
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simp only [mul_zero, zero_mul] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [Real.log_pow]
      push_cast
      field_simp [hm0, hm1]
    refine squeeze_zero_norm' ?_ hsq
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hpos : (1 : ℝ) ≤ ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) := by nlinarith
    have hle : ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) ≤ (3 * ((m : ℝ) + 1)) ^ 2 := by nlinarith
    have hlog_nn : 0 ≤ Real.log (((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) := Real.log_nonneg hpos
    have hlog_le : Real.log (((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) ≤ Real.log ((3 * ((m : ℝ) + 1)) ^ 2) :=
      Real.log_le_log (by positivity) hle
    have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    have hrew : ‖-(1 : ℝ) / (2 * (m : ℝ)) * Real.log (((m : ℝ) + 1) * (2 * (m : ℝ) + 1))‖ =
        Real.log (((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) / (2 * (m : ℝ)) := by
      rw [show -(1 : ℝ) / (2 * (m : ℝ)) * Real.log (((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) =
          -(Real.log (((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) / (2 * (m : ℝ))) by ring,
        norm_neg, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlog_nn (le_of_lt hm_pos))]
    rw [hrew]
    exact div_le_div_of_nonneg_right hlog_le (le_of_lt hm_pos)
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hpos : (0 : ℝ) < ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) := by positivity
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos hpos, mul_comm]

theorem prove_claim_1 : claim_1 := by
  intro k hk
  set L : ℝ := 2 * Real.sqrt (2 * (k : ℝ) - 1)
  have hLpos : 0 < L := by
    have : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    positivity
  set f : ℕ → ℝ := fun t => (returnWords k t : ℝ) ^ ((1 : ℝ) / (t : ℝ))
  have hle_ev : ∀ᶠ t : ℕ in Filter.atTop, f t ≤ L := by
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have h1 := returnWords_le_pow hk t
    calc f t = (returnWords k t : ℝ) ^ ((1 : ℝ) / (t : ℝ)) := rfl
      _ ≤ (L ^ t) ^ ((1 : ℝ) / (t : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
      _ = L := by
            rw [← Real.rpow_natCast L t, ← Real.rpow_mul (le_of_lt hLpos)]
            have htne : (t : ℝ) ≠ 0 := ne_of_gt htpos
            rw [mul_one_div_cancel htne, Real.rpow_one]
  have hge_zero : ∀ t : ℕ, 0 ≤ f t := fun t => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f :=
    ⟨L, hle_ev⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop hge_zero
  apply le_antisymm
  · exact Filter.limsup_le_of_le hcobdd hle_ev
  · have hsub_lim : Filter.Tendsto
        (fun m : ℕ => L * (((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) ^ (-(1 : ℝ) / (2 * (m : ℝ))))
        Filter.atTop (nhds L) := by
      simpa using tendsto_poly_inv_root.const_mul L
    have hsub_le : ∀ᶠ m : ℕ in Filter.atTop,
        L * (((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) ^ (-(1 : ℝ) / (2 * (m : ℝ))) ≤ f (2 * m) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hmpos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
      have hden : (0 : ℝ) < ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) := by positivity
      have hge := returnWords_even_ge hk m
      change (L ^ (2 * m)) / (((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) ≤ (returnWords k (2 * m) : ℝ) at hge
      have hpow := Real.rpow_le_rpow (div_nonneg (by positivity) (le_of_lt hden)) hge
        (show (0 : ℝ) ≤ (1 : ℝ) / ((2 * m : ℕ) : ℝ) by positivity)
      refine le_trans ?_ hpow
      rw [Real.div_rpow (by positivity) (le_of_lt hden)]
      have hnum : (L ^ (2 * m)) ^ ((1 : ℝ) / ((2 * m : ℕ) : ℝ)) = L := by
        rw [← Real.rpow_natCast L (2 * m), ← Real.rpow_mul (le_of_lt hLpos)]
        have hne : ((2 * m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
        rw [mul_one_div_cancel hne, Real.rpow_one]
      rw [hnum, div_eq_mul_inv L, ← Real.rpow_neg (le_of_lt hden),
        show -((1 : ℝ) / ((2 * m : ℕ) : ℝ)) = -(1 : ℝ) / (2 * (m : ℝ)) by push_cast; ring]
    have hlimsup_sub : L ≤ Filter.limsup (fun m : ℕ => f (2 * m)) Filter.atTop := by
      have hlim_eq : Filter.limsup
          (fun m : ℕ => L * (((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) ^ (-(1 : ℝ) / (2 * (m : ℝ))))
          Filter.atTop = L := hsub_lim.limsup_eq
      rw [← hlim_eq]
      exact Filter.limsup_le_limsup hsub_le hsub_lim.isCoboundedUnder_le
        ⟨L, (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩).eventually hle_ev⟩
    have hmono : Filter.limsup (fun m : ℕ => f (2 * m)) Filter.atTop ≤ Filter.limsup f Filter.atTop := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev : ∀ᶠ t : ℕ in Filter.atTop, f t < Filter.limsup f Filter.atTop + ε :=
        Filter.eventually_lt_of_limsup_lt (by linarith) hbdd
      have hcomp : Filter.Tendsto (fun m : ℕ => 2 * m) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
      have hev2 : ∀ᶠ m : ℕ in Filter.atTop, f (2 * m) ≤ Filter.limsup f Filter.atTop + ε :=
        (hcomp.eventually hev).mono fun _ h => le_of_lt h
      exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le _ fun m => hge_zero (2 * m)) hev2
    exact le_trans hlimsup_sub hmono

-- =========================================================================
-- Proof of Refutation of Theorem 8.5 (refute_claim_3) at k = 2, m = top
-- =========================================================================

-- Module A: primRank u = top -> exists v generating F_2 with u
private theorem primRank_top_isPrimitiveIn {k : ℕ} {u : FreeGroup (Fin k)}
    (h : primRank u = ⊤) : IsPrimitiveIn (⊤ : Subgroup (FreeGroup (Fin k))) u := by
  by_contra hnp
  have hle : primRank u ≤ (k : WithTop ℕ) := by
    unfold primRank
    exact csInf_le' ⟨k, ⊤, rfl, trivial, ⟨Subgroup.topEquiv.symm⟩, hnp⟩
  rw [h] at hle
  exact WithTop.top_ne_coe (le_antisymm le_top hle).symm

private theorem exists_partner_of_primRank_top {u : FreeGroup (Fin 2)}
    (h : primRank u = ⊤) : ∃ v : FreeGroup (Fin 2), Subgroup.closure ({u, v} : Set (FreeGroup (Fin 2))) = ⊤ := by
  rcases primRank_top_isPrimitiveIn h with ⟨α, e, a, ha⟩
  let f : FreeGroup α ≃* FreeGroup (Fin 2) := e.trans Subgroup.topEquiv
  let eqα : α ≃ Fin 2 := Equiv.ofFreeGroupEquiv f
  have hfa : f (FreeGroup.of a) = u := ha
  let b : α := eqα.symm (if eqα a = 0 then 1 else 0)
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun ⟨v, hv⟩ => by interval_cases v <;> simp
  have hall : ∀ x : α, x = a ∨ x = b := by
    intro x
    rcases hfin2 (eqα a) with ha0 | ha0 <;> rcases hfin2 (eqα x) with hx | hx
    · left; exact eqα.injective (hx.trans ha0.symm)
    · right; exact eqα.injective (by simp [b, ha0, hx])
    · right; exact eqα.injective (by simp [b, ha0, hx])
    · left; exact eqα.injective (hx.trans ha0.symm)
  refine ⟨f (FreeGroup.of b), ?_⟩
  rw [eq_top_iff]
  intro g _
  have hg : f.symm g ∈ Subgroup.closure ({FreeGroup.of a, FreeGroup.of b} : Set (FreeGroup α)) := by
    have hgen : Subgroup.closure (Set.range (FreeGroup.of : α → FreeGroup α)) = ⊤ :=
      FreeGroup.closure_range_of α
    have hsub : Set.range (FreeGroup.of : α → FreeGroup α) ⊆ {FreeGroup.of a, FreeGroup.of b} := by
      rintro _ ⟨x, rfl⟩
      rcases hall x with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have htop := eq_top_iff.mp hgen (Subgroup.mem_top (f.symm g))
    exact Subgroup.closure_mono hsub htop
  have hmap := Subgroup.mem_map_of_mem f.toMonoidHom hg
  rw [MonoidHom.map_closure, Set.image_pair] at hmap
  have hfg : f.toMonoidHom (f.symm g) = g := f.apply_symm_apply g
  rw [hfg] at hmap
  simpa [hfa] using hmap

-- Module C: PosPair and Nice invariant under Nielsen moves
private def signedGen (i : Fin 2) (b : Bool) : FreeGroup (Fin 2) :=
  if b then FreeGroup.of i else (FreeGroup.of i)⁻¹

private def signedPow (x : FreeGroup (Fin 2)) (b : Bool) : FreeGroup (Fin 2) :=
  if b then x else x⁻¹

private inductive PosPair (x y : FreeGroup (Fin 2)) : FreeGroup (Fin 2) → FreeGroup (Fin 2) → Prop
  | base1 : PosPair x y x y
  | base2 : PosPair x y y x
  | mulL1 {U V} : PosPair x y U V → PosPair x y (U * V) V
  | mulL2 {U V} : PosPair x y U V → PosPair x y (V * U) V
  | mulR1 {U V} : PosPair x y U V → PosPair x y U (U * V)
  | mulR2 {U V} : PosPair x y U V → PosPair x y U (V * U)

private theorem PosPair.symm {x y U V : FreeGroup (Fin 2)} (h : PosPair x y U V) :
    PosPair x y V U := by
  induction h with
  | base1 => exact .base2
  | base2 => exact .base1
  | mulL1 _ ih => exact .mulR2 ih
  | mulL2 _ ih => exact .mulR1 ih
  | mulR1 _ ih => exact .mulL2 ih
  | mulR2 _ ih => exact .mulL1 ih

private def Nice (u v : FreeGroup (Fin 2)) : Prop :=
  ∃ (g : FreeGroup (Fin 2)) (b₀ b₁ η₁ η₂ : Bool) (U V : FreeGroup (Fin 2)),
    PosPair (signedGen 0 b₀) (signedGen 1 b₁) U V ∧
    g * u * g⁻¹ = signedPow U η₁ ∧
    g * v * g⁻¹ = signedPow V η₂

private theorem nice_base : Nice (FreeGroup.of 0) (FreeGroup.of 1) :=
  ⟨1, true, true, true, true, FreeGroup.of 0, FreeGroup.of 1,
    PosPair.base1, by simp [signedPow], by simp [signedPow]⟩

private theorem nice_swap {u v : FreeGroup (Fin 2)} (h : Nice u v) : Nice v u := by
  rcases h with ⟨g, b₀, b₁, η₁, η₂, U, V, hp, hu, hv⟩
  exact ⟨g, b₀, b₁, η₂, η₁, V, U, hp.symm, hv, hu⟩

private theorem nice_inv1 {u v : FreeGroup (Fin 2)} (h : Nice u v) : Nice u⁻¹ v := by
  rcases h with ⟨g, b₀, b₁, η₁, η₂, U, V, hp, hu, hv⟩
  refine ⟨g, b₀, b₁, !η₁, η₂, U, V, hp, ?_, hv⟩
  have h1 : g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹ := by group
  rw [h1, hu]
  cases η₁ <;> simp [signedPow]

private theorem nice_mul1 {u v : FreeGroup (Fin 2)} (h : Nice u v) : Nice (u * v) v := by
  rcases h with ⟨g, b₀, b₁, η₁, η₂, U, V, hp, hu, hv⟩
  have huv : g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹) := by group
  cases η₁ <;> cases η₂
  · -- false, false: U⁻¹ * V⁻¹ = (V * U)⁻¹
    refine ⟨g, b₀, b₁, false, false, V * U, V, hp.mulL2, ?_, hv⟩
    rw [huv, hu, hv]; simp [signedPow, mul_inv_rev]
  · -- false, true: U⁻¹ * V
    cases hp with
    | base1 =>
        refine ⟨g, !b₀, b₁, true, true, signedGen 0 (!b₀) * signedGen 1 b₁, signedGen 1 b₁,
          PosPair.base1.mulL1, ?_, hv⟩
        rw [huv, hu, hv]; cases b₀ <;> simp [signedGen, signedPow]
    | base2 =>
        refine ⟨g, b₀, !b₁, true, true, signedGen 1 (!b₁) * signedGen 0 b₀, signedGen 0 b₀,
          PosPair.base2.mulL1, ?_, hv⟩
        rw [huv, hu, hv]; cases b₁ <;> simp [signedGen, signedPow]
    | mulL1 h0 =>
        rename_i U₀
        refine ⟨V * g, b₀, b₁, false, true, U₀, V, h0, ?_, ?_⟩
        · have : V * g * (u * v) * (V * g)⁻¹ = V * (g * (u * v) * g⁻¹) * V⁻¹ := by group
          rw [this, huv, hu, hv]; simp only [signedPow, Bool.false_eq_true, ↓reduceIte]; first | rfl | group
        · have : V * g * v * (V * g)⁻¹ = V * (g * v * g⁻¹) * V⁻¹ := by group
          rw [this, hv]; simp only [signedPow, Bool.false_eq_true, ↓reduceIte]; first | rfl | group
    | mulL2 h0 =>
        rename_i U₀
        refine ⟨g, b₀, b₁, false, true, U₀, V, h0, ?_, hv⟩
        rw [huv, hu, hv]; simp only [signedPow, Bool.false_eq_true, ↓reduceIte]; first | rfl | group
    | mulR1 h0 =>
        rename_i V₀
        refine ⟨g, b₀, b₁, true, true, V₀, U * V₀, h0.symm.mulR2, ?_, hv⟩
        rw [huv, hu, hv]; simp only [signedPow, Bool.false_eq_true, ↓reduceIte]; first | rfl | group
    | mulR2 h0 =>
        rename_i V₀
        refine ⟨U * g, b₀, b₁, true, true, V₀, U * V₀, h0.symm.mulR2, ?_, ?_⟩
        · have : U * g * (u * v) * (U * g)⁻¹ = U * (g * (u * v) * g⁻¹) * U⁻¹ := by group
          rw [this, huv, hu, hv]; simp only [signedPow, Bool.false_eq_true, ↓reduceIte]; first | rfl | group
        · have : U * g * v * (U * g)⁻¹ = U * (g * v * g⁻¹) * U⁻¹ := by group
          rw [this, hv]; simp only [signedPow, Bool.false_eq_true, ↓reduceIte]; first | rfl | group
  · -- true, false: U * V⁻¹
    cases hp with
    | base1 =>
        refine ⟨g, b₀, !b₁, true, true, signedGen 0 b₀ * signedGen 1 (!b₁), signedGen 1 (!b₁),
          PosPair.base1.mulL1, ?_, ?_⟩
        · rw [huv, hu, hv]; cases b₁ <;> simp [signedGen, signedPow]
        · rw [hv]; cases b₁ <;> simp [signedGen, signedPow]
    | base2 =>
        refine ⟨g, !b₀, b₁, true, true, signedGen 1 b₁ * signedGen 0 (!b₀), signedGen 0 (!b₀),
          PosPair.base2.mulL1, ?_, ?_⟩
        · rw [huv, hu, hv]; cases b₀ <;> simp [signedGen, signedPow]
        · rw [hv]; cases b₀ <;> simp [signedGen, signedPow]
    | mulL1 h0 =>
        rename_i U₀
        refine ⟨g, b₀, b₁, true, false, U₀, V, h0, ?_, hv⟩
        rw [huv, hu, hv]; simp only [signedPow, Bool.false_eq_true, ↓reduceIte]; first | rfl | group
    | mulL2 h0 =>
        rename_i U₀
        refine ⟨V⁻¹ * g, b₀, b₁, true, false, U₀, V, h0, ?_, ?_⟩
        · have : V⁻¹ * g * (u * v) * (V⁻¹ * g)⁻¹ = V⁻¹ * (g * (u * v) * g⁻¹) * V := by group
          rw [this, huv, hu, hv]; simp only [signedPow, Bool.false_eq_true, ↓reduceIte]; first | rfl | group
        · have : V⁻¹ * g * v * (V⁻¹ * g)⁻¹ = V⁻¹ * (g * v * g⁻¹) * V := by group
          rw [this, hv]; simp only [signedPow, Bool.false_eq_true, ↓reduceIte]; first | rfl | group
    | mulR1 h0 =>
        rename_i V₀
        refine ⟨U⁻¹ * g, b₀, b₁, false, false, V₀, V₀ * U, h0.symm.mulR1, ?_, ?_⟩
        · have : U⁻¹ * g * (u * v) * (U⁻¹ * g)⁻¹ = U⁻¹ * (g * (u * v) * g⁻¹) * U := by group
          rw [this, huv, hu, hv]; simp only [signedPow, Bool.false_eq_true, ↓reduceIte]; first | rfl | group
        · have : U⁻¹ * g * v * (U⁻¹ * g)⁻¹ = U⁻¹ * (g * v * g⁻¹) * U := by group
          rw [this, hv]; simp only [signedPow, Bool.false_eq_true, ↓reduceIte]; first | rfl | group
    | mulR2 h0 =>
        rename_i V₀
        refine ⟨g, b₀, b₁, false, false, V₀, V₀ * U, h0.symm.mulR1, ?_, hv⟩
        rw [huv, hu, hv]; simp only [signedPow, Bool.false_eq_true, ↓reduceIte]; first | rfl | group
  · -- true, true: U * V
    refine ⟨g, b₀, b₁, true, true, U * V, V, hp.mulL1, ?_, hv⟩
    rw [huv, hu, hv]; simp [signedPow]

private inductive NielsenRel : FreeGroup (Fin 2) × FreeGroup (Fin 2) → FreeGroup (Fin 2) × FreeGroup (Fin 2) → Prop
  | refl (p) : NielsenRel p p
  | swap {u v} : NielsenRel (u, v) (v, u)
  | inv1 {u v} : NielsenRel (u, v) (u⁻¹, v)
  | mul1 {u v} : NielsenRel (u, v) (u * v, v)
  | trans {p q r} : NielsenRel p q → NielsenRel q r → NielsenRel p r

private theorem NielsenRel.symm {p q : FreeGroup (Fin 2) × FreeGroup (Fin 2)} (h : NielsenRel p q) :
    NielsenRel q p := by
  induction h with
  | refl p => exact .refl p
  | swap => exact .swap
  | inv1 =>
      rename_i u v
      simpa using (NielsenRel.inv1 (u := u⁻¹) (v := v))
  | mul1 =>
      rename_i u v
      -- (u*v, v) -> (v, u*v) -> (v⁻¹, u*v) -> (u*v, v⁻¹) -> (u*v*v⁻¹, v⁻¹) = (u, v⁻¹) -> (v⁻¹, u) -> (v, u) -> (u, v)
      have h1 : NielsenRel (u * v, v) (u * v, v⁻¹) :=
        NielsenRel.swap.trans (NielsenRel.inv1.trans NielsenRel.swap)
      have h2 : NielsenRel (u * v, v⁻¹) (u, v⁻¹) := by
        simpa [mul_inv_cancel_right] using (NielsenRel.mul1 (u := u * v) (v := v⁻¹))
      have h3 : NielsenRel (u, v⁻¹) (u, v) := by
        have := NielsenRel.swap (u := u) (v := v⁻¹) |>.trans (NielsenRel.inv1.trans NielsenRel.swap)
        simpa using this
      exact h1.trans (h2.trans h3)
  | trans _ _ ih1 ih2 => exact ih2.trans ih1

private theorem nice_of_nielsenRel {p q : FreeGroup (Fin 2) × FreeGroup (Fin 2)}
    (h : NielsenRel p q) (hp : Nice p.1 p.2) : Nice q.1 q.2 := by
  induction h with
  | refl _ => exact hp
  | swap => exact nice_swap hp
  | inv1 => exact nice_inv1 hp
  | mul1 => exact nice_mul1 hp
  | trans _ _ ih1 ih2 => exact ih2 (ih1 hp)

private theorem closure_eq_of_nielsenRel {p q : FreeGroup (Fin 2) × FreeGroup (Fin 2)}
    (h : NielsenRel p q) :
    Subgroup.closure ({p.1, p.2} : Set (FreeGroup (Fin 2))) =
    Subgroup.closure ({q.1, q.2} : Set (FreeGroup (Fin 2))) := by
  induction h with
  | refl _ => rfl
  | swap => rw [Set.pair_comm]
  | inv1 =>
      rename_i u v
      apply le_antisymm <;> rw [Subgroup.closure_le] <;> rintro x (hx | hx) <;> rw [hx]
      · have h : u⁻¹ ∈ Subgroup.closure ({u⁻¹, v} : Set (FreeGroup (Fin 2))) :=
          Subgroup.subset_closure (Or.inl rfl)
        simpa using Subgroup.inv_mem _ h
      · exact Subgroup.subset_closure (Or.inr rfl)
      · have h : u ∈ Subgroup.closure ({u, v} : Set (FreeGroup (Fin 2))) :=
          Subgroup.subset_closure (Or.inl rfl)
        exact Subgroup.inv_mem _ h
      · exact Subgroup.subset_closure (Or.inr rfl)
  | mul1 =>
      rename_i u v
      apply le_antisymm <;> rw [Subgroup.closure_le] <;> rintro x (hx | hx) <;> rw [hx]
      · have h1 : u * v ∈ Subgroup.closure ({u * v, v} : Set (FreeGroup (Fin 2))) :=
          Subgroup.subset_closure (Or.inl rfl)
        have h2 : v ∈ Subgroup.closure ({u * v, v} : Set (FreeGroup (Fin 2))) :=
          Subgroup.subset_closure (Or.inr rfl)
        simpa [mul_inv_cancel_right] using Subgroup.mul_mem _ h1 (Subgroup.inv_mem _ h2)
      · exact Subgroup.subset_closure (Or.inr rfl)
      · exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl rfl)) (Subgroup.subset_closure (Or.inr rfl))
      · exact Subgroup.subset_closure (Or.inr rfl)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem nielsenRel_inv2 {u v : FreeGroup (Fin 2)} : NielsenRel (u, v) (u, v⁻¹) :=
  NielsenRel.swap.trans (NielsenRel.inv1.trans NielsenRel.swap)

private theorem nielsenRel_mul1_inv {u v : FreeGroup (Fin 2)} : NielsenRel (u, v) (u * v⁻¹, v) :=
  nielsenRel_inv2.trans (NielsenRel.mul1.trans (by simpa using nielsenRel_inv2 (u := u * v⁻¹) (v := v⁻¹)))

private theorem nielsenRel_mul1_left {u v : FreeGroup (Fin 2)} : NielsenRel (u, v) (v * u, v) := by
  have h1 : NielsenRel (u, v) (u⁻¹, v⁻¹) := NielsenRel.inv1.trans nielsenRel_inv2
  have h2 : NielsenRel (u⁻¹, v⁻¹) (u⁻¹ * v⁻¹, v⁻¹) := NielsenRel.mul1
  have h3 : NielsenRel (u⁻¹ * v⁻¹, v⁻¹) ((u⁻¹ * v⁻¹)⁻¹, v) :=
    NielsenRel.inv1.trans (by simpa using nielsenRel_inv2 (u := (u⁻¹ * v⁻¹)⁻¹) (v := v⁻¹))
  have heq : (u⁻¹ * v⁻¹)⁻¹ = v * u := by group
  rw [heq] at h3
  exact h1.trans (h2.trans h3)

private theorem nielsenRel_mul1_left_inv {u v : FreeGroup (Fin 2)} : NielsenRel (u, v) (v⁻¹ * u, v) :=
  nielsenRel_inv2.trans (nielsenRel_mul1_left.trans (by simpa using nielsenRel_inv2 (u := v⁻¹ * u) (v := v⁻¹)))

-- Module B: Nielsen reduction for generating pairs of F_2
private def letterCode (p : Fin 2 × Bool) : ℕ :=
  2 * p.1.val + if p.2 then 1 else 0

private theorem letterCode_lt (p : Fin 2 × Bool) : letterCode p < 4 := by
  rcases p with ⟨⟨i, hi⟩, b⟩
  cases b <;> simp [letterCode] <;> omega

private theorem letterCode_injective : Function.Injective letterCode := by
  rintro ⟨⟨i₁, hi₁⟩, b₁⟩ ⟨⟨i₂, hi₂⟩, b₂⟩ h
  cases b₁ <;> cases b₂ <;> simp [letterCode] at h <;> ext <;> simp <;> omega

private def lexCode (L : List (Fin 2 × Bool)) : ℕ :=
  L.foldl (fun acc c => 4 * acc + letterCode c) 0

private theorem lexCode_append (L₁ L₂ : List (Fin 2 × Bool)) :
    lexCode (L₁ ++ L₂) = lexCode L₁ * 4 ^ L₂.length + lexCode L₂ := by
  unfold lexCode
  rw [List.foldl_append]
  have hgen : ∀ (L : List (Fin 2 × Bool)) (acc : ℕ),
      L.foldl (fun a c => 4 * a + letterCode c) acc =
      acc * 4 ^ L.length + L.foldl (fun a c => 4 * a + letterCode c) 0 := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        rw [ih (4 * acc + letterCode x), ih (4 * 0 + letterCode x)]
        ring
  exact hgen L₂ _

private theorem lexCode_lt_pow (L : List (Fin 2 × Bool)) : lexCode L < 4 ^ L.length := by
  induction L with
  | nil => simp [lexCode]
  | cons x xs ih =>
      have hx := letterCode_lt x
      have h1 : lexCode (x :: xs) = lexCode [x] * 4 ^ xs.length + lexCode xs :=
        lexCode_append [x] xs
      rw [h1, List.length_cons, pow_succ']
      have h2 : lexCode [x] = letterCode x := by simp [lexCode]
      rw [h2]
      have hmul : (letterCode x + 1) * 4 ^ xs.length ≤ 4 * 4 ^ xs.length :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith

private theorem lexCode_injective_of_length_eq {L₁ L₂ : List (Fin 2 × Bool)}
    (hlen : L₁.length = L₂.length) (h : lexCode L₁ = lexCode L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
      cases L₂ with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases L₂ with
      | nil => simp at hlen
      | cons y ys =>
          have hlen' : xs.length = ys.length := by simpa using hlen
          have hx1 : lexCode (x :: xs) = letterCode x * 4 ^ xs.length + lexCode xs := by
            simpa [lexCode] using lexCode_append [x] xs
          have hy1 : lexCode (y :: ys) = letterCode y * 4 ^ ys.length + lexCode ys := by
            simpa [lexCode] using lexCode_append [y] ys
          rw [hx1, hy1, hlen'] at h
          have hlt1 := lexCode_lt_pow xs
          have hlt2 := lexCode_lt_pow ys
          rw [hlen'] at hlt1
          have hxy : letterCode x = letterCode y := by
            have hdiv1 : (letterCode x * 4 ^ ys.length + lexCode xs) / 4 ^ ys.length = letterCode x := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt1, zero_add]
            have hdiv2 : (letterCode y * 4 ^ ys.length + lexCode ys) / 4 ^ ys.length = letterCode y := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt2, zero_add]
            rw [← hdiv1, ← hdiv2, h]
          have hxs : lexCode xs = lexCode ys := by
            rw [hxy] at h; omega
          rw [letterCode_injective hxy, ih hlen' hxs]

private def firstHalf (u : FreeGroup (Fin 2)) : List (Fin 2 × Bool) :=
  u.toWord.take (u.toWord.length / 2)

private def pairMeasure (p : FreeGroup (Fin 2) × FreeGroup (Fin 2)) : ℕ × ℕ :=
  (FreeGroup.norm p.1 + FreeGroup.norm p.2,
   lexCode (firstHalf p.1) + lexCode (firstHalf p.1⁻¹) +
   lexCode (firstHalf p.2) + lexCode (firstHalf p.2⁻¹))

-- Exact cancellation between two reduced words
private def cancelLen {α : Type*} [DecidableEq α] :
    List (α × Bool) → List (α × Bool) → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys =>
      if a.1 = b.1 ∧ a.2 = !b.2 then 1 + cancelLen xs ys else 0

private def wordCancel {α : Type*} [DecidableEq α] (L₁ L₂ : List (α × Bool)) : ℕ :=
  cancelLen L₁.reverse L₂

private theorem cancelLen_le_left {α : Type*} [DecidableEq α] :
    ∀ L₁ L₂ : List (α × Bool), cancelLen L₁ L₂ ≤ L₁.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | a :: xs, b :: ys => by
      simp only [cancelLen, List.length_cons]
      split_ifs
      · have := cancelLen_le_left xs ys; omega
      · exact Nat.zero_le _

private theorem cancelLen_le_right {α : Type*} [DecidableEq α] :
    ∀ L₁ L₂ : List (α × Bool), cancelLen L₁ L₂ ≤ L₂.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | a :: xs, b :: ys => by
      simp only [cancelLen, List.length_cons]
      split_ifs
      · have := cancelLen_le_right xs ys; omega
      · exact Nat.zero_le _

private theorem cancelLen_spec {α : Type*} [DecidableEq α] :
    ∀ (L₁ L₂ : List (α × Bool)),
      ∃ (P A B : List (α × Bool)),
        P.length = cancelLen L₁ L₂ ∧
        L₁ = FreeGroup.invRev P.reverse ++ A ∧
        L₂ = P ++ B ∧
        (∀ a b A' B', A = a :: A' → B = b :: B' → ¬ (a.1 = b.1 ∧ a.2 = !b.2))
  | [], L₂ => ⟨[], [], L₂, rfl, by simp [FreeGroup.invRev], rfl, fun _ _ _ _ h _ => by simp at h⟩
  | L₁, [] => ⟨[], L₁, [], by cases L₁ <;> rfl, by simp [FreeGroup.invRev], rfl, fun _ _ _ _ _ h => by simp at h⟩
  | a :: xs, b :: ys => by
      by_cases h : a.1 = b.1 ∧ a.2 = !b.2
      · obtain ⟨P, A, B, hlen, h1, h2, hno⟩ := cancelLen_spec xs ys
        refine ⟨b :: P, A, B, ?_, ?_, ?_, hno⟩
        · simp [cancelLen, h, hlen]; omega
        · have hab : (b.1, !b.2) = a := by
            ext
            · exact h.1.symm
            · exact h.2.symm
          have hinv_cons : FreeGroup.invRev (b :: P).reverse = (b.1, !b.2) :: FreeGroup.invRev P.reverse := by
            unfold FreeGroup.invRev
            simp only [List.map_reverse, List.reverse_reverse, List.map_cons]
          rw [hinv_cons, List.cons_append, hab, h1]
        · simp [h2]
      · refine ⟨[], a :: xs, b :: ys, ?_, by simp [FreeGroup.invRev], rfl, ?_⟩
        · simp [cancelLen, h]
        · intro a' b' A' B' ha hb
          have ha' : a' = a := (List.cons.inj ha).1.symm
          have hb' : b' = b := (List.cons.inj hb).1.symm
          rw [ha', hb']; exact h

private theorem isReduced_append_of_no_cancel {α : Type*} [DecidableEq α]
    {L₁ L₂ : List (α × Bool)} (h₁ : FreeGroup.IsReduced L₁) (h₂ : FreeGroup.IsReduced L₂)
    (hno : ∀ a b, L₁.getLast? = some a → L₂.head? = some b → ¬ (a.1 = b.1 ∧ a.2 = !b.2)) :
    FreeGroup.IsReduced (L₁ ++ L₂) := by
  rw [FreeGroup.IsReduced] at h₁ h₂ ⊢
  refine List.IsChain.append h₁ h₂ ?_
  intro x hx y hy hfst
  have h1 : ¬ (x.1 = y.1 ∧ x.2 = !y.2) := hno x y hx hy
  cases hx2 : x.2 <;> cases hy2 : y.2 <;> simp_all

private theorem isReduced_of_append_left {α : Type*} {L₁ L₂ : List (α × Bool)}
    (h : FreeGroup.IsReduced (L₁ ++ L₂)) : FreeGroup.IsReduced L₁ :=
  List.IsChain.left_of_append h

private theorem isReduced_of_append_right {α : Type*} {L₁ L₂ : List (α × Bool)}
    (h : FreeGroup.IsReduced (L₁ ++ L₂)) : FreeGroup.IsReduced L₂ :=
  List.IsChain.right_of_append h

private theorem wordCancel_decomp {α : Type*} [DecidableEq α]
    {L₁ L₂ : List (α × Bool)} (h₁ : FreeGroup.IsReduced L₁) (h₂ : FreeGroup.IsReduced L₂) :
    ∃ (P A B : List (α × Bool)),
      P.length = wordCancel L₁ L₂ ∧
      L₁ = A ++ FreeGroup.invRev P ∧
      L₂ = P ++ B ∧
      FreeGroup.reduce (L₁ ++ L₂) = A ++ B := by
  obtain ⟨P, Ar, B, hlen, h1r, h2, hno⟩ := cancelLen_spec L₁.reverse L₂
  set A := Ar.reverse
  have hL1 : L₁ = A ++ FreeGroup.invRev P := by
    have hrev := congrArg List.reverse h1r
    rw [List.reverse_reverse, List.reverse_append] at hrev
    have hinv : (FreeGroup.invRev P.reverse).reverse = FreeGroup.invRev P := by
      simp [FreeGroup.invRev, List.map_reverse]
    rw [hinv] at hrev
    exact hrev
  have hAred : FreeGroup.IsReduced A := isReduced_of_append_left (hL1 ▸ h₁)
  have hBred : FreeGroup.IsReduced B := isReduced_of_append_right (h2 ▸ h₂)
  have hABred : FreeGroup.IsReduced (A ++ B) := by
    refine isReduced_append_of_no_cancel hAred hBred ?_
    intro a b ha hb
    have hAr : ∃ A', Ar = a :: A' := by
      cases hAr' : Ar with
      | nil => simp [A, hAr'] at ha
      | cons x xs =>
          have : (x :: xs).reverse.getLast? = some x := by simp
          rw [show A = (x :: xs).reverse from by simp [A, hAr'], this] at ha
          exact ⟨xs, by rw [Option.some.inj ha]⟩
    have hB' : ∃ B', B = b :: B' := by
      cases hB'' : B with
      | nil => simp [hB''] at hb
      | cons y ys =>
          rw [hB''] at hb; simp at hb
          exact ⟨ys, by rw [hb]⟩
    rcases hAr with ⟨A', hA'⟩
    rcases hB' with ⟨B', hB'⟩
    exact hno a b A' B' hA' hB'
  have hred : FreeGroup.reduce (L₁ ++ L₂) = A ++ B := by
    have hmk : FreeGroup.mk (L₁ ++ L₂) = FreeGroup.mk (A ++ B) := by
      rw [hL1, h2]
      change FreeGroup.mk A * FreeGroup.mk (FreeGroup.invRev P) * (FreeGroup.mk P * FreeGroup.mk B) =
        FreeGroup.mk A * FreeGroup.mk B
      have hinvP : FreeGroup.mk (FreeGroup.invRev P) = (FreeGroup.mk P)⁻¹ := rfl
      rw [hinvP]; group
    rw [← FreeGroup.toWord_mk, hmk, FreeGroup.toWord_mk, hABred.reduce_eq]
  exact ⟨P, A, B, hlen, hL1, h2, hred⟩

private theorem bool_ne_not (b : Bool) : b ≠ !b := by cases b <;> decide

private theorem norm_mul_eq_sub_cancel {α : Type*} [DecidableEq α] (x y : FreeGroup α) :
    FreeGroup.norm (x * y) + 2 * wordCancel x.toWord y.toWord = FreeGroup.norm x + FreeGroup.norm y := by
  obtain ⟨P, A, B, hlen, h1, h2, hred⟩ :=
    wordCancel_decomp (FreeGroup.isReduced_toWord (x := x)) (FreeGroup.isReduced_toWord (x := y))
  have hxlen : x.toWord.length = A.length + P.length := by rw [h1]; simp [FreeGroup.invRev_length]
  have hylen : y.toWord.length = P.length + B.length := by rw [h2]; simp
  unfold FreeGroup.norm
  rw [FreeGroup.toWord_mul, hred, List.length_append, hxlen, hylen, hlen]
  omega

private theorem two_mul_wordCancel_self_lt {α : Type*} [DecidableEq α] {x : FreeGroup α} (hx : x ≠ 1) :
    2 * wordCancel x.toWord x.toWord < FreeGroup.norm x := by
  obtain ⟨P, A, B, hlen, h1, h2, _⟩ :=
    wordCancel_decomp (FreeGroup.isReduced_toWord (x := x)) (FreeGroup.isReduced_toWord (x := x))
  set c := wordCancel x.toWord x.toWord
  have hPlen : P.length = c := hlen
  have hle : c ≤ FreeGroup.norm x := by
    have := cancelLen_le_right x.toWord.reverse x.toWord
    simpa [c, wordCancel, FreeGroup.norm] using this
  by_contra hge
  push_neg at hge
  have hpos : 0 < c := by
    have hnpos : 0 < FreeGroup.norm x := Nat.pos_of_ne_zero (mt FreeGroup.norm_eq_zero.mp hx)
    omega
  -- Compare middle indices of P and invRev P
  have hn : x.toWord.length = FreeGroup.norm x := rfl
  have hA : A.length = FreeGroup.norm x - c := by
    have := congrArg List.length h1
    simp [FreeGroup.invRev_length, hPlen, hn] at this; omega
  have hinv_get : ∀ (k : ℕ) (hk : k < P.length),
      (FreeGroup.invRev P)[k]'(by simp [FreeGroup.invRev_length, hk]) =
      ((P[P.length - 1 - k]'(by omega)).1, !(P[P.length - 1 - k]'(by omega)).2) := by
    intro k hk
    simp [FreeGroup.invRev, List.getElem_reverse]
  have hget_prefix : ∀ (i : ℕ) (hi : i < P.length),
      x.toWord[i]'(by rw [h2]; simp; omega) = P[i]'hi := by
    intro i hi
    simp [h2, List.getElem_append_left hi]
  have hget_suffix : ∀ (i : ℕ) (hi1 : FreeGroup.norm x - c ≤ i) (hi2 : i < FreeGroup.norm x),
      x.toWord[i]'(by omega) =
      ((P[FreeGroup.norm x - 1 - i]'(by omega)).1, !(P[FreeGroup.norm x - 1 - i]'(by omega)).2) := by
    intro i hi1 hi2
    have hidx : i - A.length < P.length := by omega
    have heq : x.toWord[i]'(by omega) = (FreeGroup.invRev P)[i - A.length]'(by simp [FreeGroup.invRev_length, hidx]) := by
      have : A.length ≤ i := by omega
      simp [h1, List.getElem_append_right this]
    rw [heq, hinv_get (i - A.length) hidx]
    have hidx_eq : P[P.length - 1 - (i - A.length)]'(by omega) = P[FreeGroup.norm x - 1 - i]'(by omega) := by
      congr 1; omega
    rw [hidx_eq]
  rcases Nat.even_or_odd (FreeGroup.norm x) with ⟨h, hh⟩ | ⟨h, hh⟩
  · -- n = h + h (even), h >= 1 since c >= 1 and 2*c >= 2*h
    have hh1 : 1 ≤ h := by
      have hnpos : 0 < FreeGroup.norm x := Nat.pos_of_ne_zero (mt FreeGroup.norm_eq_zero.mp hx)
      omega
    have h1_idx : x.toWord[h - 1]'(by omega) = P[h - 1]'(by omega) := hget_prefix (h - 1) (by omega)
    have h2_idx : x.toWord[h]'(by omega) = ((P[h - 1]'(by omega)).1, !(P[h - 1]'(by omega)).2) := by
      simpa [show FreeGroup.norm x - 1 - h = h - 1 by omega] using hget_suffix h (by omega) (by omega)
    have h2_eq : x.toWord[h - 1 + 1]'(by omega) = x.toWord[h]'(by omega) := by congr 1; omega
    have hred := FreeGroup.isReduced_toWord (x := x)
    rw [FreeGroup.IsReduced, List.isChain_iff_getElem] at hred
    have hrel := hred (h - 1) (by omega)
    rw [h2_eq, h1_idx, h2_idx] at hrel
    exact bool_ne_not _ (hrel rfl)
  · -- n = 2*h + 1 (odd), c >= h + 1
    have h1_idx : x.toWord[h]'(by omega) = P[h]'(by omega) := hget_prefix h (by omega)
    have h2_idx : x.toWord[h]'(by omega) = ((P[h]'(by omega)).1, !(P[h]'(by omega)).2) := by
      simpa [show FreeGroup.norm x - 1 - h = h by omega] using hget_suffix h (by omega) (by omega)
    have heq := h1_idx.symm.trans h2_idx
    have hb := congrArg Prod.snd heq
    exact bool_ne_not _ hb

private theorem freeGroup_fin2_not_cyclic {u : FreeGroup (Fin 2)} :
    Subgroup.closure ({u} : Set (FreeGroup (Fin 2))) ≠ ⊤ := by
  intro htop
  have hcomm : Commute (FreeGroup.of (0 : Fin 2)) (FreeGroup.of (1 : Fin 2)) := by
    have h0 : FreeGroup.of (0 : Fin 2) ∈ Subgroup.zpowers u := by
      rw [Subgroup.zpowers_eq_closure, htop]; trivial
    have h1 : FreeGroup.of (1 : Fin 2) ∈ Subgroup.zpowers u := by
      rw [Subgroup.zpowers_eq_closure, htop]; trivial
    rcases h0 with ⟨m, hm⟩
    rcases h1 with ⟨n, hn⟩
    rw [← hm, ← hn]
    exact Commute.zpow_zpow_self u m n
  exact absurd (FreeGroup.eq_of_commute_of_of hcomm) (by decide)

private theorem ne_one_of_closure_pair_top {u v : FreeGroup (Fin 2)}
    (h : Subgroup.closure ({u, v} : Set (FreeGroup (Fin 2))) = ⊤) : u ≠ 1 ∧ v ≠ 1 := by
  constructor
  · rintro rfl
    apply freeGroup_fin2_not_cyclic (u := v)
    rw [← h]; apply le_antisymm <;> rw [Subgroup.closure_le]
    · rintro x rfl; exact Subgroup.subset_closure (Or.inr rfl)
    · rintro x (rfl | rfl)
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure rfl
  · rintro rfl
    apply freeGroup_fin2_not_cyclic (u := u)
    rw [← h]; apply le_antisymm <;> rw [Subgroup.closure_le]
    · rintro x rfl; exact Subgroup.subset_closure (Or.inl rfl)
    · rintro x (rfl | rfl)
      · exact Subgroup.subset_closure rfl
      · exact Subgroup.one_mem _

private theorem ne_inv_of_closure_pair_top {u v : FreeGroup (Fin 2)}
    (h : Subgroup.closure ({u, v} : Set (FreeGroup (Fin 2))) = ⊤) : u ≠ v ∧ u ≠ v⁻¹ := by
  constructor
  · rintro rfl
    apply freeGroup_fin2_not_cyclic (u := u)
    simpa using h
  · rintro rfl
    apply freeGroup_fin2_not_cyclic (u := v)
    rw [← h]; apply le_antisymm <;> rw [Subgroup.closure_le]
    · rintro x rfl; exact Subgroup.subset_closure (Or.inr rfl)
    · rintro x (rfl | rfl)
      · exact Subgroup.inv_mem _ (Subgroup.subset_closure rfl)
      · exact Subgroup.subset_closure rfl

private theorem wordCancel_symm_inv {α : Type*} [DecidableEq α] (x y : FreeGroup α) :
    wordCancel y⁻¹.toWord x⁻¹.toWord = wordCancel x.toWord y.toWord := by
  have h1 := norm_mul_eq_sub_cancel x y
  have h2 := norm_mul_eq_sub_cancel y⁻¹ x⁻¹
  have hinv : y⁻¹ * x⁻¹ = (x * y)⁻¹ := by group
  rw [hinv, FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq] at h2
  omega

private theorem firstHalf_take_eq {u v : FreeGroup (Fin 2)} {k : ℕ}
    {P₁ P₂ M S₁ S₂ : List (Fin 2 × Bool)}
    (hu : u.toWord = P₁ ++ M ++ S₁) (hv : v.toWord = P₂ ++ M ++ S₂)
    (hP : P₁.length = k) (hP2 : P₂.length = k) (hS : S₁.length = k) (hS2 : S₂.length = k)
    (hM : 1 ≤ M.length) (hlex : lexCode P₂ < lexCode P₁) :
    lexCode (firstHalf v) < lexCode (firstHalf u) := by
  have hlen : u.toWord.length = v.toWord.length := by
    rw [hu, hv]; simp [hP, hP2, hS, hS2]
  set m := u.toWord.length / 2
  have hk_le : k ≤ m := by
    dsimp only [m]; rw [hu]; simp [hP, hS]; omega
  set d := m - k
  have hd_le : d ≤ M.length := by
    dsimp only [d, m]; rw [hu]; simp [hP, hS]; omega
  have hfu : firstHalf u = P₁ ++ M.take d := by
    change u.toWord.take m = P₁ ++ M.take d
    rw [hu, List.append_assoc, List.take_append, hP,
        List.take_of_length_le (by rw [hP]; exact hk_le),
        List.take_append_of_le_length hd_le]
  have hfv : firstHalf v = P₂ ++ M.take d := by
    change v.toWord.take (v.toWord.length / 2) = P₂ ++ M.take d
    rw [← hlen]
    change v.toWord.take m = P₂ ++ M.take d
    rw [hv, List.append_assoc, List.take_append, hP2,
        List.take_of_length_le (by rw [hP2]; exact hk_le),
        List.take_append_of_le_length hd_le]
  rw [hfu, hfv, lexCode_append, lexCode_append]
  have hpow : 0 < 4 ^ (M.take d).length := by positivity
  nlinarith

private theorem reduce_eq_self_of_length_eq {α : Type*} [DecidableEq α] {L : List (α × Bool)}
    (h : (FreeGroup.reduce L).length = L.length) : FreeGroup.reduce L = L := by
  have hred := FreeGroup.reduce.red (L := L)
  have haux : ∀ {L₁ L₂ : List (α × Bool)}, FreeGroup.Red L₁ L₂ → L₂.length = L₁.length → L₂ = L₁ := by
    intro L₁ L₂ hr
    induction hr with
    | refl => intro _; rfl
    | tail h12 hstep ih =>
        rename_i L₂ L₃
        intro hlen
        have hlt : L₃.length < L₂.length := by
          cases hstep
          simp
        have hle : L₂.length ≤ L₁.length := by
          clear hlen hlt hstep ih
          induction h12 with
          | refl => exact le_refl _
          | tail _ hs ih2 =>
              cases hs
              simp at ih2 ⊢; omega
        omega
  exact haux hred h

private theorem cancelLen_congr_of_prefix_lt {α : Type*} [DecidableEq α] :
    ∀ {A₁ A₂ B : List (α × Bool)} (n : ℕ),
      cancelLen A₁ B < n → A₁.take n = A₂.take n → cancelLen A₁ B = cancelLen A₂ B
  | [], A₂, B, n, hlt, htake => by
      cases A₂ with
      | nil => rfl
      | cons a₂ xs₂ =>
          cases n with
          | zero => omega
          | succ n' => simp at htake
  | a₁ :: xs₁, [], B, n, hlt, htake => by
      cases n with
      | zero => omega
      | succ n' => simp at htake
  | a₁ :: xs₁, a₂ :: xs₂, [], n, hlt, htake => rfl
  | a₁ :: xs₁, a₂ :: xs₂, b :: ys, n, hlt, htake => by
      cases n with
      | zero => omega
      | succ n' =>
          simp only [List.take_succ_cons, List.cons.injEq] at htake
          rcases htake with ⟨rfl, htake'⟩
          simp only [cancelLen] at hlt ⊢
          split_ifs with h
          · rw [if_pos h] at hlt
            rw [cancelLen_congr_of_prefix_lt n' (by omega) htake']
          · rfl

private theorem nielsen_signed_perm {u v a b : FreeGroup (Fin 2)}
    (h : ((a = u ∨ a = u⁻¹) ∧ (b = v ∨ b = v⁻¹)) ∨ ((a = v ∨ a = v⁻¹) ∧ (b = u ∨ b = u⁻¹))) :
    NielsenRel (u, v) (a, b) ∧ pairMeasure (a, b) = pairMeasure (u, v) := by
  have hmeas_swap : pairMeasure (v, u) = pairMeasure (u, v) := by
    dsimp [pairMeasure]; simp only [Prod.mk.injEq]; constructor <;> ring
  have hmeas_inv1 : ∀ x y, pairMeasure (x⁻¹, y) = pairMeasure (x, y) := by
    intro x y; apply Prod.ext
    · change FreeGroup.norm x⁻¹ + FreeGroup.norm y = FreeGroup.norm x + FreeGroup.norm y
      rw [FreeGroup.norm_inv_eq]
    · change lexCode (firstHalf x⁻¹) + lexCode (firstHalf x⁻¹⁻¹) + lexCode (firstHalf y) + lexCode (firstHalf y⁻¹) =
        lexCode (firstHalf x) + lexCode (firstHalf x⁻¹) + lexCode (firstHalf y) + lexCode (firstHalf y⁻¹)
      rw [inv_inv]; ring
  have hmeas_inv2 : ∀ x y, pairMeasure (x, y⁻¹) = pairMeasure (x, y) := by
    intro x y; apply Prod.ext
    · change FreeGroup.norm x + FreeGroup.norm y⁻¹ = FreeGroup.norm x + FreeGroup.norm y
      rw [FreeGroup.norm_inv_eq]
    · change lexCode (firstHalf x) + lexCode (firstHalf x⁻¹) + lexCode (firstHalf y⁻¹) + lexCode (firstHalf y⁻¹⁻¹) =
        lexCode (firstHalf x) + lexCode (firstHalf x⁻¹) + lexCode (firstHalf y) + lexCode (firstHalf y⁻¹)
      rw [inv_inv]; ring
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨.refl _, rfl⟩
    · exact ⟨nielsenRel_inv2, hmeas_inv2 _ _⟩
    · exact ⟨.inv1, hmeas_inv1 _ _⟩
    · exact ⟨NielsenRel.inv1.trans nielsenRel_inv2, (hmeas_inv2 _ _).trans (hmeas_inv1 _ _)⟩
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨.swap, hmeas_swap⟩
    · exact ⟨NielsenRel.swap.trans nielsenRel_inv2, (hmeas_inv2 _ _).trans hmeas_swap⟩
    · exact ⟨NielsenRel.swap.trans .inv1, (hmeas_inv1 _ _).trans hmeas_swap⟩
    · exact ⟨NielsenRel.swap.trans (NielsenRel.inv1.trans nielsenRel_inv2),
        (hmeas_inv2 _ _).trans ((hmeas_inv1 _ _).trans hmeas_swap)⟩

private theorem nielsen_minimal_properties {u v : FreeGroup (Fin 2)}
    (hgen : Subgroup.closure ({u, v} : Set (FreeGroup (Fin 2))) = ⊤)
    (hmin : ∀ u' v', NielsenRel (u, v) (u', v') → ¬ Prod.Lex (· < ·) (· < ·) (pairMeasure (u', v')) (pairMeasure (u, v))) :
    (∀ a b : FreeGroup (Fin 2), (a = u ∨ a = u⁻¹ ∨ a = v ∨ a = v⁻¹) →
      (b = u ∨ b = u⁻¹ ∨ b = v ∨ b = v⁻¹) → a ≠ b⁻¹ →
      2 * wordCancel a.toWord b.toWord ≤ FreeGroup.norm a ∧
      2 * wordCancel a.toWord b.toWord ≤ FreeGroup.norm b) ∧
    (∀ a b c : FreeGroup (Fin 2),
      (a = u ∨ a = u⁻¹ ∨ a = v ∨ a = v⁻¹) →
      (b = u ∨ b = u⁻¹ ∨ b = v ∨ b = v⁻¹) →
      (c = u ∨ c = u⁻¹ ∨ c = v ∨ c = v⁻¹) →
      a ≠ b⁻¹ → b ≠ c⁻¹ →
      wordCancel a.toWord b.toWord + wordCancel b.toWord c.toWord < FreeGroup.norm b) := by
  have ⟨hu1, hv1⟩ := ne_one_of_closure_pair_top hgen
  have ⟨huv, huv_inv⟩ := ne_inv_of_closure_pair_top hgen
  have hmem_ne1 : ∀ x, (x = u ∨ x = u⁻¹ ∨ x = v ∨ x = v⁻¹) → x ≠ 1 := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact hu1
    · exact inv_ne_one.mpr hu1
    · exact hv1
    · exact inv_ne_one.mpr hv1
  have hnot_lt_norm : ∀ u' v', NielsenRel (u, v) (u', v') →
      FreeGroup.norm u + FreeGroup.norm v ≤ FreeGroup.norm u' + FreeGroup.norm v' := by
    intro u' v' hr
    by_contra hlt
    push_neg at hlt
    exact hmin u' v' hr (Prod.Lex.left _ _ hlt)
  have hN1 : ∀ a b : FreeGroup (Fin 2), (a = u ∨ a = u⁻¹ ∨ a = v ∨ a = v⁻¹) →
      (b = u ∨ b = u⁻¹ ∨ b = v ∨ b = v⁻¹) → a ≠ b⁻¹ →
      2 * wordCancel a.toWord b.toWord ≤ FreeGroup.norm a ∧
      2 * wordCancel a.toWord b.toWord ≤ FreeGroup.norm b := by
    intro a b ha hb hne
    by_cases heq : a = b
    · subst heq
      have hlt := two_mul_wordCancel_self_lt (hmem_ne1 a ha)
      omega
    · have hperm : ((a = u ∨ a = u⁻¹) ∧ (b = v ∨ b = v⁻¹)) ∨ ((a = v ∨ a = v⁻¹) ∧ (b = u ∨ b = u⁻¹)) := by
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
          simp_all
      obtain ⟨hrel, hmeas⟩ := nielsen_signed_perm hperm
      have hsum_eq : FreeGroup.norm a + FreeGroup.norm b = FreeGroup.norm u + FreeGroup.norm v :=
        congrArg Prod.fst hmeas
      have h1 := hnot_lt_norm (a * b) b (hrel.trans .mul1)
      have h2 := hnot_lt_norm a (a * b) (hrel.trans (NielsenRel.swap.trans (nielsenRel_mul1_left.trans .swap)))
      have hmul := norm_mul_eq_sub_cancel a b
      omega
  refine ⟨hN1, ?_⟩
  intro a b c ha hb hc hab hbc
  by_cases h1 : a = b
  · subst h1
    have hlt := two_mul_wordCancel_self_lt (hmem_ne1 a ha)
    have h2 := (hN1 a c ha hc hbc).1
    omega
  by_cases h2 : b = c
  · subst h2
    have hlt := two_mul_wordCancel_self_lt (hmem_ne1 b hb)
    have h1' := (hN1 a b ha hb hab).2
    omega
  have hperm : ((a = u ∨ a = u⁻¹) ∧ (b = v ∨ b = v⁻¹)) ∨ ((a = v ∨ a = v⁻¹) ∧ (b = u ∨ b = u⁻¹)) := by
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> simp_all
  have hca : c = a ∨ c = a⁻¹ := by
    rcases hperm with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;>
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl <;> simp_all
  have hN1_ab := hN1 a b ha hb hab
  have hN1_bc := hN1 b c hb hc hbc
  by_contra hge
  push_neg at hge
  set k := wordCancel a.toWord b.toWord
  have hbc_eq : wordCancel b.toWord c.toWord = k := by omega
  have hbnorm : FreeGroup.norm b = 2 * k := by omega
  have hk_pos : 1 ≤ k := by
    have hbpos : 0 < FreeGroup.norm b := Nat.pos_of_ne_zero (mt FreeGroup.norm_eq_zero.mp (hmem_ne1 b hb))
    omega
  obtain ⟨L, A, R, hLlen0, ha_eq, hb_eq, _⟩ := wordCancel_decomp
    (FreeGroup.isReduced_toWord (x := a)) (FreeGroup.isReduced_toWord (x := b))
  have hLlen : L.length = k := hLlen0
  obtain ⟨P2, B2, C, hP2len, hb_eq2, hc_eq, _⟩ := wordCancel_decomp
    (FreeGroup.isReduced_toWord (x := b)) (FreeGroup.isReduced_toWord (x := c))
  have hRlen : R.length = k := by
    have := congrArg List.length hb_eq; simp [hLlen] at this; change FreeGroup.norm b = _ at this; omega
  have hB2len : B2.length = k := by
    have := congrArg List.length hb_eq2
    simp [FreeGroup.invRev_length, hP2len, hbc_eq] at this
    change FreeGroup.norm b = _ at this; omega
  have hLR_eq : B2 = L ∧ FreeGroup.invRev P2 = R := by
    have heq := hb_eq.symm.trans hb_eq2
    have htake := congrArg (List.take k) heq
    rw [List.take_left' hLlen, List.take_left' hB2len] at htake
    have hdrop := congrArg (List.drop k) heq
    rw [List.drop_left' hLlen, List.drop_left' hB2len] at hdrop
    exact ⟨htake.symm, hdrop.symm⟩
  have hP2_eq : P2 = FreeGroup.invRev R := by
    rw [← hLR_eq.2, FreeGroup.invRev_invRev]
  -- Case c = a⁻¹ is impossible
  have hne_ainv : c ≠ a⁻¹ := by
    intro hci
    rw [hci] at hc_eq
    have hainv : a.toWord = FreeGroup.invRev C ++ R := by
      have := congrArg FreeGroup.invRev hc_eq
      rw [← FreeGroup.toWord_inv, inv_inv, FreeGroup.invRev_append, hP2_eq, FreeGroup.invRev_invRev] at this
      exact this
    have hRL : FreeGroup.invRev L = R := by
      have heq := congrArg List.reverse (ha_eq.symm.trans hainv)
      rw [List.reverse_append, List.reverse_append] at heq
      have ht := congrArg (List.take k) heq
      rw [List.take_left' (by simp [FreeGroup.invRev_length, hLlen]),
          List.take_left' (by simp [hRlen])] at ht
      exact List.reverse_injective ht
    -- Now b.toWord = L ++ invRev L with L.length = k >= 1, contradicting IsReduced b.toWord!
    have hred_b := FreeGroup.isReduced_toWord (x := b)
    rw [hb_eq, ← hRL, FreeGroup.IsReduced, List.isChain_iff_getElem] at hred_b
    have hrel := hred_b (k - 1) (by simp [FreeGroup.invRev_length, hLlen]; omega)
    have hl1 : (L ++ FreeGroup.invRev L)[k - 1]'(by simp [FreeGroup.invRev_length, hLlen]; omega) =
        L[k - 1]'(by omega) := List.getElem_append_left (by omega)
    have hl2 : (L ++ FreeGroup.invRev L)[k - 1 + 1]'(by simp [FreeGroup.invRev_length, hLlen]; omega) =
        ((L[k - 1]'(by omega)).1, !(L[k - 1]'(by omega)).2) := by
      have h0 : k - 1 + 1 - L.length = 0 := by omega
      rw [List.getElem_append_right (by omega)]
      simp only [h0, FreeGroup.invRev, List.getElem_reverse, List.length_map, List.getElem_map, Nat.sub_zero]
      have hidx : L[L.length - 1]'(by omega) = L[k - 1]'(by omega) := by congr 1; omega
      rw [hidx]
    rw [hl1, hl2] at hrel
    exact bool_ne_not _ (hrel rfl)
  have hca_eq : c = a := hca.resolve_right hne_ainv
  rw [hca_eq] at hc_eq hbc_eq hP2len
  -- Now c = a! So a.toWord = A ++ invRev L AND a.toWord = invRev R ++ C
  have hano_eq : FreeGroup.norm a ≠ 2 * k := by
    intro ha2k
    have hAlen : A.length = k := by
      have := congrArg List.length ha_eq; simp [FreeGroup.invRev_length, hLlen] at this
      change FreeGroup.norm a = _ at this; omega
    have hClen : C.length = k := by
      have := congrArg List.length hc_eq; simp [hP2len, hbc_eq] at this
      change FreeGroup.norm a = _ at this; omega
    have hA_eq : A = FreeGroup.invRev R := by
      have ht := congrArg (List.take k) (ha_eq.symm.trans hc_eq)
      rw [List.take_left' hAlen, List.take_left' (by simp [hP2_eq, FreeGroup.invRev_length, hRlen]), hP2_eq] at ht
      exact ht
    have hba : a.toWord = b⁻¹.toWord := by
      rw [ha_eq, hA_eq, FreeGroup.toWord_inv, hb_eq, FreeGroup.invRev_append]
    exact hab (FreeGroup.toWord_injective hba)
  have hanorm_gt : 2 * k < FreeGroup.norm a := by omega
  set M := A.drop k
  have hA_split : A = FreeGroup.invRev R ++ M := by
    have hAlen : k ≤ A.length := by
      have := congrArg List.length ha_eq; simp [FreeGroup.invRev_length, hLlen] at this
      change FreeGroup.norm a = _ at this; omega
    have ht := congrArg (List.take k) (ha_eq.symm.trans hc_eq)
    rw [List.take_append_of_le_length hAlen, List.take_left' (by simp [hP2_eq, FreeGroup.invRev_length, hRlen]), hP2_eq] at ht
    rw [← ht, List.take_append_drop]
  have ha_mid : a.toWord = FreeGroup.invRev R ++ M ++ FreeGroup.invRev L := by
    rw [ha_eq, hA_split]
  have hM_pos : 1 ≤ M.length := by
    have := congrArg List.length ha_mid
    simp [FreeGroup.invRev_length, hLlen, hRlen] at this
    change FreeGroup.norm a = _ at this; omega
  have hL_ne : L ≠ FreeGroup.invRev R := by
    intro hEq
    have hred_b := FreeGroup.isReduced_toWord (x := b)
    rw [hb_eq, hEq, FreeGroup.IsReduced, List.isChain_iff_getElem] at hred_b
    have hrel := hred_b (k - 1) (by simp [FreeGroup.invRev_length, hRlen]; omega)
    have hl1 : (FreeGroup.invRev R ++ R)[k - 1]'(by simp [FreeGroup.invRev_length, hRlen]; omega) =
        ((R[0]'(by omega)).1, !(R[0]'(by omega)).2) := by
      rw [List.getElem_append_left (by simp [FreeGroup.invRev_length, hRlen]; omega)]
      simp [FreeGroup.invRev, List.getElem_reverse, hRlen]
    have hl2 : (FreeGroup.invRev R ++ R)[k - 1 + 1]'(by simp [FreeGroup.invRev_length, hRlen]; omega) =
        R[0]'(by omega) := by
      rw [List.getElem_append_right (by simp [FreeGroup.invRev_length, hRlen]; omega)]
      simp [FreeGroup.invRev_length, hRlen, show k - 1 + 1 - k = 0 by omega]
    rw [hl1, hl2] at hrel
    exact bool_ne_not _ (hrel rfl).symm
  have hlex_ne : lexCode L ≠ lexCode (FreeGroup.invRev R) :=
    fun heq => hL_ne (lexCode_injective_of_length_eq (by simp [FreeGroup.invRev_length, hLlen, hRlen]) heq)
  obtain ⟨hrel_ab, hmeas_ab⟩ := nielsen_signed_perm hperm
  have hmin_ab : ∀ u' v', NielsenRel (a, b) (u', v') →
      ¬ Prod.Lex (· < ·) (· < ·) (pairMeasure (u', v')) (pairMeasure (a, b)) := by
    intro u' v' hr hlt
    rw [hmeas_ab] at hlt
    exact hmin u' v' (hrel_ab.trans hr) hlt
  rcases lt_or_gt_of_ne hlex_ne with hlt_lex | hgt_lex
  · -- lexCode L < lexCode (invRev R): consider (b * a, b)
    have hba_mk : b * a = FreeGroup.mk (L ++ M ++ FreeGroup.invRev L) := by
      have h1 : b * a = FreeGroup.mk (b.toWord ++ a.toWord) := by
        conv_lhs => rw [← FreeGroup.mk_toWord (x := b), ← FreeGroup.mk_toWord (x := a)]
        rfl
      rw [h1, hb_eq, ha_mid]
      change FreeGroup.mk L * FreeGroup.mk R * (FreeGroup.mk (FreeGroup.invRev R) * FreeGroup.mk M * FreeGroup.mk (FreeGroup.invRev L)) =
        FreeGroup.mk L * FreeGroup.mk M * FreeGroup.mk (FreeGroup.invRev L)
      have hinvR : FreeGroup.mk R * FreeGroup.mk (FreeGroup.invRev R) = 1 := by
        have : FreeGroup.mk (FreeGroup.invRev R) = (FreeGroup.mk R)⁻¹ := rfl
        rw [this, mul_inv_cancel]
      calc FreeGroup.mk L * FreeGroup.mk R * (FreeGroup.mk (FreeGroup.invRev R) * FreeGroup.mk M * FreeGroup.mk (FreeGroup.invRev L))
          = FreeGroup.mk L * (FreeGroup.mk R * FreeGroup.mk (FreeGroup.invRev R)) * FreeGroup.mk M * FreeGroup.mk (FreeGroup.invRev L) := by group
        _ = FreeGroup.mk L * FreeGroup.mk M * FreeGroup.mk (FreeGroup.invRev L) := by rw [hinvR, mul_one]
    have hba_le : FreeGroup.norm (b * a) ≤ FreeGroup.norm a := by
      rw [hba_mk]
      calc FreeGroup.norm (FreeGroup.mk (L ++ M ++ FreeGroup.invRev L))
          ≤ (L ++ M ++ FreeGroup.invRev L).length := FreeGroup.norm_mk_le
        _ = FreeGroup.norm a := by
            change _ = a.toWord.length; rw [ha_mid]; simp [FreeGroup.invRev_length, hLlen, hRlen]
    have hba_ge : FreeGroup.norm a ≤ FreeGroup.norm (b * a) := by
      have := hnot_lt_norm (b * a) b (hrel_ab.trans nielsenRel_mul1_left)
      have hsum_eq : FreeGroup.norm a + FreeGroup.norm b = FreeGroup.norm u + FreeGroup.norm v :=
        congrArg Prod.fst hmeas_ab
      omega
    have hba_norm : FreeGroup.norm (b * a) = FreeGroup.norm a := le_antisymm hba_le hba_ge
    have hba_word : (b * a).toWord = L ++ M ++ FreeGroup.invRev L := by
      rw [hba_mk, FreeGroup.toWord_mk]
      apply reduce_eq_self_of_length_eq
      change FreeGroup.norm (FreeGroup.mk (L ++ M ++ FreeGroup.invRev L)) = _
      rw [← hba_mk, hba_norm]
      change a.toWord.length = _; rw [ha_mid]; simp [FreeGroup.invRev_length, hLlen, hRlen]
    have hlt_fh : lexCode (firstHalf (b * a)) < lexCode (firstHalf a) :=
      firstHalf_take_eq ha_mid hba_word (by simp [FreeGroup.invRev_length, hRlen]) hLlen
        (by simp [FreeGroup.invRev_length, hLlen]) (by simp [FreeGroup.invRev_length, hLlen]) hM_pos hlt_lex
    have hinv_fh : firstHalf (b * a)⁻¹ = firstHalf a⁻¹ := by
      have ha_inv : a⁻¹.toWord = L ++ FreeGroup.invRev M ++ R := by
        rw [FreeGroup.toWord_inv, ha_mid, FreeGroup.invRev_append, FreeGroup.invRev_append,
            FreeGroup.invRev_invRev, FreeGroup.invRev_invRev, List.append_assoc]
      have hba_inv : (b * a)⁻¹.toWord = L ++ FreeGroup.invRev M ++ FreeGroup.invRev L := by
        rw [FreeGroup.toWord_inv, hba_word, FreeGroup.invRev_append, FreeGroup.invRev_append,
            FreeGroup.invRev_invRev, List.append_assoc]
      have hlen_inv : (b * a)⁻¹.toWord.length = a⁻¹.toWord.length := by
        change FreeGroup.norm (b * a)⁻¹ = FreeGroup.norm a⁻¹
        rw [FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq, hba_norm]
      set m := a⁻¹.toWord.length / 2
      have hk_le : k ≤ m := by
        dsimp only [m]; rw [ha_inv]; simp [FreeGroup.invRev_length, hLlen, hRlen]; omega
      have hd_le : m - k ≤ (FreeGroup.invRev M).length := by
        dsimp only [m]; rw [ha_inv]; simp [FreeGroup.invRev_length, hLlen, hRlen]; omega
      unfold firstHalf
      rw [hlen_inv]
      change (b * a)⁻¹.toWord.take m = a⁻¹.toWord.take m
      have hlhs : (b * a)⁻¹.toWord.take m = L ++ (FreeGroup.invRev M).take (m - k) := by
        rw [hba_inv, List.append_assoc, List.take_append, hLlen,
            List.take_of_length_le (by rw [hLlen]; exact hk_le),
            List.take_append_of_le_length hd_le]
      have hrhs : a⁻¹.toWord.take m = L ++ (FreeGroup.invRev M).take (m - k) := by
        rw [ha_inv, List.append_assoc, List.take_append, hLlen,
            List.take_of_length_le (by rw [hLlen]; exact hk_le),
            List.take_append_of_le_length hd_le]
      rw [hlhs, hrhs]
    have hfst : (pairMeasure (b * a, b)).1 = (pairMeasure (a, b)).1 := by
      simp [pairMeasure, hba_norm]
    have hsnd : (pairMeasure (b * a, b)).2 < (pairMeasure (a, b)).2 := by
      simp only [pairMeasure, hinv_fh]; omega
    have hlex_pm : Prod.Lex (· < ·) (· < ·) (pairMeasure (b * a, b)) (pairMeasure (a, b)) := by
      rw [← Prod.mk.eta (p := pairMeasure (b * a, b)), ← Prod.mk.eta (p := pairMeasure (a, b)), hfst]
      exact Prod.Lex.right _ hsnd
    exact hmin_ab (b * a) b nielsenRel_mul1_left hlex_pm
  · -- lexCode (invRev R) < lexCode L: consider (a * b, b)
    have hab_mk : a * b = FreeGroup.mk (FreeGroup.invRev R ++ M ++ R) := by
      have h1 : a * b = FreeGroup.mk (a.toWord ++ b.toWord) := by
        conv_lhs => rw [← FreeGroup.mk_toWord (x := a), ← FreeGroup.mk_toWord (x := b)]
        rfl
      rw [h1, hb_eq, ha_mid]
      change FreeGroup.mk (FreeGroup.invRev R) * FreeGroup.mk M * FreeGroup.mk (FreeGroup.invRev L) * (FreeGroup.mk L * FreeGroup.mk R) =
        FreeGroup.mk (FreeGroup.invRev R) * FreeGroup.mk M * FreeGroup.mk R
      have hinvL : FreeGroup.mk (FreeGroup.invRev L) * FreeGroup.mk L = 1 := by
        have : FreeGroup.mk (FreeGroup.invRev L) = (FreeGroup.mk L)⁻¹ := rfl
        rw [this, inv_mul_cancel]
      calc FreeGroup.mk (FreeGroup.invRev R) * FreeGroup.mk M * FreeGroup.mk (FreeGroup.invRev L) * (FreeGroup.mk L * FreeGroup.mk R)
          = FreeGroup.mk (FreeGroup.invRev R) * FreeGroup.mk M * (FreeGroup.mk (FreeGroup.invRev L) * FreeGroup.mk L) * FreeGroup.mk R := by group
        _ = FreeGroup.mk (FreeGroup.invRev R) * FreeGroup.mk M * FreeGroup.mk R := by rw [hinvL, mul_one]
    have hab_le : FreeGroup.norm (a * b) ≤ FreeGroup.norm a := by
      rw [hab_mk]
      calc FreeGroup.norm (FreeGroup.mk (FreeGroup.invRev R ++ M ++ R))
          ≤ (FreeGroup.invRev R ++ M ++ R).length := FreeGroup.norm_mk_le
        _ = FreeGroup.norm a := by
            change _ = a.toWord.length; rw [ha_mid]; simp [FreeGroup.invRev_length, hLlen, hRlen]
    have hab_ge : FreeGroup.norm a ≤ FreeGroup.norm (a * b) := by
      have := hnot_lt_norm (a * b) b (hrel_ab.trans .mul1)
      have hsum_eq : FreeGroup.norm a + FreeGroup.norm b = FreeGroup.norm u + FreeGroup.norm v :=
        congrArg Prod.fst hmeas_ab
      omega
    have hab_norm : FreeGroup.norm (a * b) = FreeGroup.norm a := le_antisymm hab_le hab_ge
    have hab_word : (a * b).toWord = FreeGroup.invRev R ++ M ++ R := by
      rw [hab_mk, FreeGroup.toWord_mk]
      apply reduce_eq_self_of_length_eq
      change FreeGroup.norm (FreeGroup.mk (FreeGroup.invRev R ++ M ++ R)) = _
      rw [← hab_mk, hab_norm]
      change a.toWord.length = _; rw [ha_mid]; simp [FreeGroup.invRev_length, hLlen, hRlen]
    have ha_inv : a⁻¹.toWord = L ++ FreeGroup.invRev M ++ R := by
      rw [FreeGroup.toWord_inv, ha_mid, FreeGroup.invRev_append, FreeGroup.invRev_append,
          FreeGroup.invRev_invRev, FreeGroup.invRev_invRev, List.append_assoc]
    have hab_inv : (a * b)⁻¹.toWord = FreeGroup.invRev R ++ FreeGroup.invRev M ++ R := by
      rw [FreeGroup.toWord_inv, hab_word, FreeGroup.invRev_append, FreeGroup.invRev_append,
          FreeGroup.invRev_invRev, List.append_assoc]
    have hlt_fh : lexCode (firstHalf (a * b)⁻¹) < lexCode (firstHalf a⁻¹) :=
      firstHalf_take_eq ha_inv hab_inv hLlen (by simp [FreeGroup.invRev_length, hRlen])
        hRlen hRlen (by simp [FreeGroup.invRev_length, hM_pos]) hgt_lex
    have hfh_eq : firstHalf (a * b) = firstHalf a := by
      have hlen : (a * b).toWord.length = a.toWord.length := hab_norm
      set m := a.toWord.length / 2
      have hk_le : k ≤ m := by
        dsimp only [m]; rw [ha_mid]; simp [FreeGroup.invRev_length, hLlen, hRlen]; omega
      have hd_le : m - k ≤ M.length := by
        dsimp only [m]; rw [ha_mid]; simp [FreeGroup.invRev_length, hLlen, hRlen]; omega
      unfold firstHalf
      rw [hlen]
      change (a * b).toWord.take m = a.toWord.take m
      have hinvRlen : (FreeGroup.invRev R).length = k := by simp [FreeGroup.invRev_length, hRlen]
      have hlhs : (a * b).toWord.take m = FreeGroup.invRev R ++ M.take (m - k) := by
        rw [hab_word, List.append_assoc, List.take_append, hinvRlen,
            List.take_of_length_le (by rw [hinvRlen]; exact hk_le),
            List.take_append_of_le_length hd_le]
      have hrhs : a.toWord.take m = FreeGroup.invRev R ++ M.take (m - k) := by
        rw [ha_mid, List.append_assoc, List.take_append, hinvRlen,
            List.take_of_length_le (by rw [hinvRlen]; exact hk_le),
            List.take_append_of_le_length hd_le]
      rw [hlhs, hrhs]
    have hfst : (pairMeasure (a * b, b)).1 = (pairMeasure (a, b)).1 := by
      simp [pairMeasure, hab_norm]
    have hsnd : (pairMeasure (a * b, b)).2 < (pairMeasure (a, b)).2 := by
      simp only [pairMeasure, hfh_eq]; omega
    have hlex_pm : Prod.Lex (· < ·) (· < ·) (pairMeasure (a * b, b)) (pairMeasure (a, b)) := by
      rw [← Prod.mk.eta (p := pairMeasure (a * b, b)), ← Prod.mk.eta (p := pairMeasure (a, b)), hfst]
      exact Prod.Lex.right _ hsnd
    exact hmin_ab (a * b) b .mul1 hlex_pm

private def litUV (u v : FreeGroup (Fin 2)) (p : Fin 2 × Bool) : FreeGroup (Fin 2) :=
  let g := if p.1 = 0 then u else v
  if p.2 then g else g⁻¹

private theorem evalUV_lift (u v : FreeGroup (Fin 2)) (L : List (Fin 2 × Bool)) :
    FreeGroup.lift (fun i : Fin 2 => if i = 0 then u else v) (FreeGroup.mk L) =
    (L.map (litUV u v)).prod := by
  induction L with
  | nil => simp
  | cons a xs ih =>
      have hcons : FreeGroup.mk (a :: xs) = FreeGroup.mk [a] * FreeGroup.mk xs := rfl
      rw [hcons, map_mul, ih, List.map_cons, List.prod_cons]
      congr 1
      rcases a with ⟨i, b⟩
      cases b
      · change FreeGroup.lift (fun j => if j = 0 then u else v) (FreeGroup.of i)⁻¹ = _
        rw [map_inv, FreeGroup.lift_apply_of]; simp [litUV]
      · change FreeGroup.lift (fun j => if j = 0 then u else v) (FreeGroup.of i) = _
        rw [FreeGroup.lift_apply_of]; simp [litUV]

private theorem nielsen_reduced_word_norm {u v : FreeGroup (Fin 2)}
    (hu1 : u ≠ 1) (hv1 : v ≠ 1)
    (hN1 : ∀ a b : FreeGroup (Fin 2), (a = u ∨ a = u⁻¹ ∨ a = v ∨ a = v⁻¹) →
      (b = u ∨ b = u⁻¹ ∨ b = v ∨ b = v⁻¹) → a ≠ b⁻¹ →
      2 * wordCancel a.toWord b.toWord ≤ FreeGroup.norm a ∧
      2 * wordCancel a.toWord b.toWord ≤ FreeGroup.norm b)
    (hN2 : ∀ a b c : FreeGroup (Fin 2),
      (a = u ∨ a = u⁻¹ ∨ a = v ∨ a = v⁻¹) →
      (b = u ∨ b = u⁻¹ ∨ b = v ∨ b = v⁻¹) →
      (c = u ∨ c = u⁻¹ ∨ c = v ∨ c = v⁻¹) →
      a ≠ b⁻¹ → b ≠ c⁻¹ →
      wordCancel a.toWord b.toWord + wordCancel b.toWord c.toWord < FreeGroup.norm b)
    (huv : u ≠ v ∧ u ≠ v⁻¹) :
    ∀ (W : List (Fin 2 × Bool)), FreeGroup.IsReduced W →
      ∀ (W' : List (Fin 2 × Bool)) (last : Fin 2 × Bool), W = W' ++ [last] →
        let P := (W.map (litUV u v)).prod
        let surv := match W'.getLast? with
          | none => FreeGroup.norm (litUV u v last)
          | some prev => FreeGroup.norm (litUV u v last) -
              wordCancel (litUV u v prev).toWord (litUV u v last).toWord
        (∃ Q : List (Fin 2 × Bool),
          P.toWord = Q ++ (litUV u v last).toWord.drop (FreeGroup.norm (litUV u v last) - surv)) ∧
        (2 ≤ W.length → 2 ≤ FreeGroup.norm P) := by
  have hlit_mem : ∀ p : Fin 2 × Bool,
      litUV u v p = u ∨ litUV u v p = u⁻¹ ∨ litUV u v p = v ∨ litUV u v p = v⁻¹ := by
    rintro ⟨i, b⟩; fin_cases i <;> cases b <;> simp [litUV]
  have hlit_ne1 : ∀ p : Fin 2 × Bool, litUV u v p ≠ 1 := by
    rintro ⟨i, b⟩; fin_cases i <;> cases b <;> simp [litUV, hu1, hv1]
  have hsq_ne1 : ∀ x : FreeGroup (Fin 2), x ≠ 1 → x ≠ x⁻¹ := by
    intro x hx heq
    have hmul : x * x = 1 := by
      calc x * x = x⁻¹ * x := congrArg (· * x) heq
        _ = 1 := inv_mul_cancel x
    have hlen := norm_mul_eq_sub_cancel x x
    have hlt := two_mul_wordCancel_self_lt hx
    rw [hmul, FreeGroup.norm_one] at hlen; omega
  have hlit_ne_inv : ∀ p q : Fin 2 × Bool, ¬ (p.1 = q.1 ∧ p.2 = !q.2) →
      litUV u v p ≠ (litUV u v q)⁻¹ := by
    rintro ⟨i, b₁⟩ ⟨j, b₂⟩ hno
    fin_cases i <;> fin_cases j <;> cases b₁ <;> cases b₂ <;> simp [litUV] at hno ⊢
    all_goals first
      | exact huv.1 | exact huv.2 | exact huv.1.symm | exact huv.2.symm
      | exact hsq_ne1 u hu1 | exact (hsq_ne1 u hu1).symm
      | exact hsq_ne1 v hv1 | exact (hsq_ne1 v hv1).symm
      | exact fun h => huv.1 (inv_injective h)
      | exact fun h => huv.1 (inv_injective h.symm)
      | exact fun h => huv.2 (by rw [← h, inv_inv])
      | exact fun h => huv.2 (show v⁻¹ = u by rw [h, inv_inv]).symm
  intro W
  induction W using List.reverseRecOn with
  | nil => intro _ _ _ h; simp at h
  | append_singleton W' last ih =>
      intro hred W'' last' heq
      have hpair : W' = W'' ∧ last = last' := by simpa using heq
      rcases hpair with ⟨rfl, rfl⟩
      cases W' using List.reverseRecOn with
      | nil =>
          simp only [List.nil_append, List.getLast?_nil, List.map_singleton, List.prod_singleton,
            Nat.sub_self, List.drop_zero, List.length_singleton]
          exact ⟨⟨[], rfl⟩, fun h => by omega⟩
      | append_singleton W₀ prev =>
          have hred_prev : FreeGroup.IsReduced (W₀ ++ [prev]) :=
            isReduced_of_append_left (by simpa [List.append_assoc] using hred)
          obtain ⟨⟨Q, hQ⟩, _⟩ := ih hred_prev W₀ prev rfl
          have hno_pl : ¬ (prev.1 = last.1 ∧ prev.2 = !last.2) := by
            rw [FreeGroup.IsReduced, List.isChain_iff_getElem] at hred
            have hrel := hred W₀.length (by simp)
            have h1 : ((W₀ ++ [prev]) ++ [last])[W₀.length]'(by simp) = prev := by
              rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]; simp
            have h2 : ((W₀ ++ [prev]) ++ [last])[W₀.length + 1]'(by simp) = last := by
              rw [List.getElem_append_right (by simp)]; simp
            rw [h1, h2] at hrel
            intro h; have heq := hrel h.1; rw [h.2] at heq; exact bool_ne_not _ heq.symm
          have hne_pl : litUV u v prev ≠ (litUV u v last)⁻¹ := hlit_ne_inv prev last hno_pl
          set a := litUV u v prev
          set b := litUV u v last
          set Pprev := ((W₀ ++ [prev]).map (litUV u v)).prod
          have hPeq : (((W₀ ++ [prev]) ++ [last]).map (litUV u v)).prod = Pprev * b := by
            rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
          set surv_prev := match W₀.getLast? with
            | none => FreeGroup.norm a
            | some p0 => FreeGroup.norm a - wordCancel (litUV u v p0).toWord a.toWord
          have hc_lt_surv : wordCancel a.toWord b.toWord < surv_prev := by
            cases hW0 : W₀.getLast? with
            | none =>
                simp only [surv_prev, hW0]
                have h1 := (hN1 a b (hlit_mem prev) (hlit_mem last) hne_pl).1
                have ha_pos : 0 < FreeGroup.norm a := Nat.pos_of_ne_zero (mt FreeGroup.norm_eq_zero.mp (hlit_ne1 prev))
                omega
            | some p0 =>
                simp only [surv_prev, hW0]
                have hW0_split : ∃ W00, W₀ = W00 ++ [p0] := by
                  rcases List.eq_nil_or_concat W₀ with rfl | ⟨W00, p0', rfl⟩
                  · simp at hW0
                  · simp only [List.concat_eq_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                      List.getLast?_singleton, Option.some.injEq] at hW0
                    subst hW0
                    exact ⟨W00, List.concat_eq_append⟩
                rcases hW0_split with ⟨W00, rfl⟩
                have hno_0p : ¬ (p0.1 = prev.1 ∧ p0.2 = !prev.2) := by
                  rw [FreeGroup.IsReduced, List.isChain_iff_getElem] at hred_prev
                  have hrel := hred_prev W00.length (by simp)
                  have h1 : ((W00 ++ [p0]) ++ [prev])[W00.length]'(by simp) = p0 := by
                    rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]; simp
                  have h2 : ((W00 ++ [p0]) ++ [prev])[W00.length + 1]'(by simp) = prev := by
                    rw [List.getElem_append_right (by simp)]; simp
                  rw [h1, h2] at hrel
                  intro h; have heq := hrel h.1; rw [h.2] at heq; exact bool_ne_not _ heq.symm
                have hne_0p : litUV u v p0 ≠ a⁻¹ := hlit_ne_inv p0 prev hno_0p
                have h2 := hN2 (litUV u v p0) a b (hlit_mem p0) (hlit_mem prev) (hlit_mem last) hne_0p hne_pl
                omega
          -- Pprev.toWord and a.toWord share the last surv_prev letters!
          have hsurv_le : surv_prev ≤ FreeGroup.norm a := by
            dsimp only [surv_prev]; cases W₀.getLast? <;> simp [Nat.sub_le]
          have htake_rev : a.toWord.reverse.take surv_prev = Pprev.toWord.reverse.take surv_prev := by
            have ha_split : a.toWord = a.toWord.take (FreeGroup.norm a - surv_prev) ++
                a.toWord.drop (FreeGroup.norm a - surv_prev) := (List.take_append_drop _ _).symm
            have hdrop_len : (a.toWord.drop (FreeGroup.norm a - surv_prev)).length = surv_prev := by
              rw [List.length_drop]
              change FreeGroup.norm a - (FreeGroup.norm a - surv_prev) = surv_prev; omega
            rw [hQ, List.reverse_append, List.take_left' (by simp [hdrop_len])]
            conv_lhs => rw [ha_split]
            rw [List.reverse_append, List.take_left' (by simp [hdrop_len])]
          have hcancel_eq : wordCancel Pprev.toWord b.toWord = wordCancel a.toWord b.toWord :=
            (cancelLen_congr_of_prefix_lt surv_prev hc_lt_surv htake_rev).symm
          obtain ⟨P, A', B', hPlen, h1, h2, hred_mul⟩ := wordCancel_decomp
            (FreeGroup.isReduced_toWord (x := Pprev)) (FreeGroup.isReduced_toWord (x := b))
          rw [hcancel_eq] at hPlen
          have hPword : (Pprev * b).toWord = A' ++ B' := by
            rw [FreeGroup.toWord_mul, hred_mul]
          have hB'_eq : B' = b.toWord.drop (wordCancel a.toWord b.toWord) := by
            have := congrArg (List.drop (wordCancel a.toWord b.toWord)) h2
            rw [List.drop_left' hPlen] at this
            exact this.symm
          have hsurv_b : FreeGroup.norm b - (FreeGroup.norm b - wordCancel a.toWord b.toWord) =
              wordCancel a.toWord b.toWord := by
            have h1 := (hN1 a b (hlit_mem prev) (hlit_mem last) hne_pl).2
            omega
          simp only [hPeq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
          refine ⟨⟨A', ?_⟩, ?_⟩
          · rw [hPword, hB'_eq, hsurv_b]
          · intro _
            have hA'len : 1 ≤ A'.length := by
              have hlen1 := congrArg List.length h1
              have hlenQ := congrArg List.length hQ
              simp [FreeGroup.invRev_length, hPlen] at hlen1
              simp [List.length_drop] at hlenQ
              change Pprev.toWord.length = Q.length + (FreeGroup.norm a - (FreeGroup.norm a - surv_prev)) at hlenQ
              omega
            have hB'len : 1 ≤ B'.length := by
              have h1 := (hN1 a b (hlit_mem prev) (hlit_mem last) hne_pl).2
              have hb_pos : 0 < FreeGroup.norm b := Nat.pos_of_ne_zero (mt FreeGroup.norm_eq_zero.mp (hlit_ne1 last))
              rw [hB'_eq, List.length_drop]
              change 1 ≤ FreeGroup.norm b - wordCancel a.toWord b.toWord
              omega
            change 2 ≤ (Pprev * b).toWord.length
            rw [hPword, List.length_append]
            omega

private theorem nielsenRel_to_base_of_closure_top {u v : FreeGroup (Fin 2)}
    (hgen : Subgroup.closure ({u, v} : Set (FreeGroup (Fin 2))) = ⊤) :
    NielsenRel (u, v) (FreeGroup.of 0, FreeGroup.of 1) := by
  have hwf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
    WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
  -- Strong induction on pairMeasure (u, v)
  have hmain : ∀ (m : ℕ × ℕ) (x y : FreeGroup (Fin 2)),
      pairMeasure (x, y) = m →
      Subgroup.closure ({x, y} : Set (FreeGroup (Fin 2))) = ⊤ →
      NielsenRel (x, y) (FreeGroup.of 0, FreeGroup.of 1) := by
    intro m
    induction m using hwf.induction with
    | h m ih =>
        intro x y hm hxy
        by_cases hsmaller : ∃ x' y', NielsenRel (x, y) (x', y') ∧
            Prod.Lex (· < ·) (· < ·) (pairMeasure (x', y')) (pairMeasure (x, y))
        · rcases hsmaller with ⟨x', y', hr, hlt⟩
          have hxy' : Subgroup.closure ({x', y'} : Set (FreeGroup (Fin 2))) = ⊤ := by
            rw [← closure_eq_of_nielsenRel hr]; exact hxy
          exact hr.trans (ih (pairMeasure (x', y')) (hm ▸ hlt) x' y' rfl hxy')
        · push_neg at hsmaller
          obtain ⟨hN1, hN2⟩ := nielsen_minimal_properties hxy hsmaller
          have ⟨hx1, hy1⟩ := ne_one_of_closure_pair_top hxy
          have hxy_ne := ne_inv_of_closure_pair_top hxy
          have hmem_of : ∀ i : Fin 2, FreeGroup.of i = x ∨ FreeGroup.of i = x⁻¹ ∨
              FreeGroup.of i = y ∨ FreeGroup.of i = y⁻¹ := by
            intro i
            let φ : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
              FreeGroup.lift (fun j : Fin 2 => if j = 0 then x else y)
            have hrange : φ.range = ⊤ := by
              rw [eq_top_iff, ← hxy, Subgroup.closure_le]
              rintro z (rfl | rfl)
              · exact ⟨FreeGroup.of 0, by simp [φ]⟩
              · exact ⟨FreeGroup.of 1, by simp [φ]⟩
            obtain ⟨w, hw⟩ := MonoidHom.mem_range.mp (eq_top_iff.mp hrange (Subgroup.mem_top (FreeGroup.of i)))
            have hw' : (w.toWord.map (litUV x y)).prod = FreeGroup.of i := by
              rw [← evalUV_lift, FreeGroup.mk_toWord]; exact hw
            cases hW : w.toWord with
            | nil =>
                rw [hW] at hw'; simp at hw'
            | cons a rest =>
                cases rest with
                | nil =>
                    rw [hW] at hw'; simp at hw'
                    rw [← hw']
                    rcases a with ⟨j, b⟩; fin_cases j <;> cases b <;> simp [litUV]
                | cons b rest' =>
                    have hne_nil : (a :: b :: rest') ≠ [] := List.cons_ne_nil _ _
                    have hsplit : (a :: b :: rest') = (a :: b :: rest').dropLast ++ [(a :: b :: rest').getLast hne_nil] :=
                      (List.dropLast_append_getLast hne_nil).symm
                    have hred : FreeGroup.IsReduced (a :: b :: rest') := hW ▸ FreeGroup.isReduced_toWord
                    have hnorm2 := (nielsen_reduced_word_norm hx1 hy1 hN1 hN2 hxy_ne
                      (a :: b :: rest') hred _ _ hsplit).2 (by simp)
                    rw [← hW, hw', FreeGroup.norm_of] at hnorm2
                    omega
          have h0 := hmem_of 0
          have h1 := hmem_of 1
          have h01 : FreeGroup.of (0 : Fin 2) ≠ FreeGroup.of 1 := fun h => by
            have := congrArg FreeGroup.toWord h; simp [FreeGroup.toWord_of] at this
          have h01' : FreeGroup.of (0 : Fin 2) ≠ (FreeGroup.of 1)⁻¹ := fun h => by
            have := congrArg FreeGroup.toWord h
            simp [FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev] at this
          have hperm : ((FreeGroup.of 0 = x ∨ FreeGroup.of 0 = x⁻¹) ∧ (FreeGroup.of 1 = y ∨ FreeGroup.of 1 = y⁻¹)) ∨
              ((FreeGroup.of 0 = y ∨ FreeGroup.of 0 = y⁻¹) ∧ (FreeGroup.of 1 = x ∨ FreeGroup.of 1 = x⁻¹)) := by
            rcases h0 with h0 | h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 | h1
            all_goals try exact Or.inl ⟨Or.inl h0, Or.inl h1⟩
            all_goals try exact Or.inl ⟨Or.inl h0, Or.inr h1⟩
            all_goals try exact Or.inl ⟨Or.inr h0, Or.inl h1⟩
            all_goals try exact Or.inl ⟨Or.inr h0, Or.inr h1⟩
            all_goals try exact Or.inr ⟨Or.inl h0, Or.inl h1⟩
            all_goals try exact Or.inr ⟨Or.inl h0, Or.inr h1⟩
            all_goals try exact Or.inr ⟨Or.inr h0, Or.inl h1⟩
            all_goals try exact Or.inr ⟨Or.inr h0, Or.inr h1⟩
            all_goals exfalso
            · exact h01 (h0.trans h1.symm)
            · exact h01' (by rw [h0, h1, inv_inv])
            · exact h01' (by rw [h0, ← h1])
            · exact h01 (h0.trans h1.symm)
            · exact h01 (h0.trans h1.symm)
            · exact h01' (by rw [h0, h1, inv_inv])
            · exact h01' (by rw [h0, ← h1])
            · exact h01 (h0.trans h1.symm)
          exact (nielsen_signed_perm hperm).1
  exact hmain (pairMeasure (u, v)) u v rfl hgen

-- Module D: PosPair words have single sign per generator, and cyclic rotations preserve signs
private def HasUniformSigns (b₀ b₁ : Bool) (L : List (Fin 2 × Bool)) : Prop :=
  ∀ p ∈ L, p.2 = if p.1 = 0 then b₀ else b₁

private theorem isReduced_of_hasUniformSigns {b₀ b₁ : Bool} {L : List (Fin 2 × Bool)}
    (h : HasUniformSigns b₀ b₁ L) : FreeGroup.IsReduced L := by
  rw [FreeGroup.IsReduced, List.isChain_iff_getElem]
  intro i hi hfst
  have hi0 : i < L.length := by omega
  have h1 := h (L[i]'hi0) (List.getElem_mem hi0)
  have h2 := h (L[i + 1]'hi) (List.getElem_mem hi)
  rw [hfst] at h1
  exact h1.trans h2.symm

private theorem isCyclicallyReduced_of_hasUniformSigns {b₀ b₁ : Bool} {L : List (Fin 2 × Bool)}
    (h : HasUniformSigns b₀ b₁ L) : FreeGroup.IsCyclicallyReduced L := by
  rw [FreeGroup.isCyclicallyReduced_iff]
  refine ⟨isReduced_of_hasUniformSigns h, ?_⟩
  intro a ha b hb hfst
  have h1 := h a (List.mem_of_getLast? ha)
  have h2 := h b (List.mem_of_head? hb)
  rw [hfst] at h1
  exact h1.trans h2.symm

private theorem posPair_hasUniformSigns {b₀ b₁ : Bool} {U V : FreeGroup (Fin 2)}
    (h : PosPair (signedGen 0 b₀) (signedGen 1 b₁) U V) :
    HasUniformSigns b₀ b₁ U.toWord ∧ HasUniformSigns b₀ b₁ V.toWord := by
  have hgen0 : HasUniformSigns b₀ b₁ (signedGen 0 b₀).toWord := by
    cases b₀ <;> simp [HasUniformSigns, signedGen, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev]
  have hgen1 : HasUniformSigns b₀ b₁ (signedGen 1 b₁).toWord := by
    cases b₁ <;> simp [HasUniformSigns, signedGen, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev]
  have hmul : ∀ {X Y : FreeGroup (Fin 2)},
      HasUniformSigns b₀ b₁ X.toWord → HasUniformSigns b₀ b₁ Y.toWord →
      HasUniformSigns b₀ b₁ (X * Y).toWord := by
    intro X Y hX hY
    have happ : HasUniformSigns b₀ b₁ (X.toWord ++ Y.toWord) := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hX p hp
      · exact hY p hp
    rw [FreeGroup.toWord_mul, (isReduced_of_hasUniformSigns happ).reduce_eq]
    exact happ
  induction h with
  | base1 => exact ⟨hgen0, hgen1⟩
  | base2 => exact ⟨hgen1, hgen0⟩
  | mulL1 _ ih => exact ⟨hmul ih.1 ih.2, ih.2⟩
  | mulL2 _ ih => exact ⟨hmul ih.2 ih.1, ih.2⟩
  | mulR1 _ ih => exact ⟨ih.1, hmul ih.1 ih.2⟩
  | mulR2 _ ih => exact ⟨ih.1, hmul ih.2 ih.1⟩

private theorem isCyclicallyReduced_rotate_one {α : Type*} [DecidableEq α] {a : α × Bool} {L : List (α × Bool)}
    (h : FreeGroup.IsCyclicallyReduced (a :: L)) : FreeGroup.IsCyclicallyReduced (L ++ [a]) := by
  rw [FreeGroup.isCyclicallyReduced_iff] at h ⊢
  rcases h with ⟨hred, hhl⟩
  cases L with
  | nil =>
      refine ⟨by simp [FreeGroup.IsReduced], ?_⟩
      intro x hx y hy _; simp at hx hy; rw [← hx, ← hy]
  | cons b L' =>
      have hred_bL : FreeGroup.IsReduced (b :: L') := isReduced_of_append_right (L₁ := [a]) hred
      have hno_La : ∀ x y, (b :: L').getLast? = some x → ([a] : List (α × Bool)).head? = some y →
          ¬ (x.1 = y.1 ∧ x.2 = !y.2) := by
        intro x y hx hy
        have hya : y = a := (Option.some.inj (by simpa using hy)).symm
        have hx' : x ∈ (a :: b :: L').getLast? := by
          change (a :: b :: L').getLast? = some x
          simpa using hx
        have ha' : a ∈ (a :: b :: L').head? := rfl
        intro hcond
        have heq2 := hhl x hx' a ha' (hya ▸ hcond.1)
        rw [hya] at hcond
        have := hcond.2
        cases a.2 <;> simp_all
      refine ⟨isReduced_append_of_no_cancel hred_bL (by simp [FreeGroup.IsReduced]) hno_La, ?_⟩
      intro x hx y hy hfst
      have hxa : x = a := by
        change ((b :: L') ++ [a]).getLast? = some x at hx
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
        exact (Option.some.inj (by simpa using hx)).symm
      have hyb : y = b := by
        change ((b :: L') ++ [a]).head? = some y at hy
        exact (Option.some.inj (by simpa using hy)).symm
      rw [hxa, hyb] at hfst ⊢
      rw [FreeGroup.IsReduced, List.isChain_cons_cons] at hred
      exact hred.1 hfst

private theorem conj_cyclicallyReduced_subset {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (x c U : List (α × Bool)),
      x.length ≤ n → FreeGroup.IsReduced x →
      FreeGroup.IsCyclicallyReduced c → FreeGroup.IsCyclicallyReduced U →
      FreeGroup.mk x * FreeGroup.mk c = FreeGroup.mk U * FreeGroup.mk x →
      ∀ p ∈ c, p ∈ U
  | 0, x, c, U, hlen, _, hc, hU, heq => by
      have hx : x = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hx
      have hmk : FreeGroup.mk c = FreeGroup.mk U := by simpa using heq
      have hcU : c = U := by
        have := congrArg FreeGroup.toWord hmk
        rwa [FreeGroup.toWord_mk, FreeGroup.toWord_mk, hc.isReduced.reduce_eq, hU.isReduced.reduce_eq] at this
      intro p hp; rwa [← hcU]
  | n + 1, x, c, U, hlen, hx, hc, hU, heq => by
      cases x with
      | nil =>
          have hmk : FreeGroup.mk c = FreeGroup.mk U := by simpa using heq
          have hcU : c = U := by
            have := congrArg FreeGroup.toWord hmk
            rwa [FreeGroup.toWord_mk, FreeGroup.toWord_mk, hc.isReduced.reduce_eq, hU.isReduced.reduce_eq] at this
          intro p hp; rwa [← hcU]
      | cons a x' =>
          have hx' : FreeGroup.IsReduced x' := isReduced_of_append_right (L₁ := [a]) hx
          have hlen' : x'.length ≤ n := by simp at hlen; omega
          cases hU0 : U with
          | nil =>
              have hmk : FreeGroup.mk c = 1 := by
                have : FreeGroup.mk (a :: x') * FreeGroup.mk c = FreeGroup.mk (a :: x') * 1 := by simpa [hU0] using heq
                exact mul_left_cancel this
              have hc0 : c = [] := by
                have := congrArg FreeGroup.toWord hmk
                rwa [FreeGroup.toWord_mk, FreeGroup.toWord_one, hc.isReduced.reduce_eq] at this
              intro p hp; rw [hc0] at hp; simp at hp
          | cons u U' =>
              -- Case 1: u = a -> rotate U = a :: U' to U' ++ [a]
              by_cases hua : u = a
              · subst hua
                have hUrot : FreeGroup.IsCyclicallyReduced (U' ++ [u]) :=
                  isCyclicallyReduced_rotate_one (hU0 ▸ hU)
                have heq' : FreeGroup.mk x' * FreeGroup.mk c = FreeGroup.mk (U' ++ [u]) * FreeGroup.mk x' := by
                  have h1 : FreeGroup.mk (u :: x') = FreeGroup.mk [u] * FreeGroup.mk x' := rfl
                  have h2 : FreeGroup.mk (u :: U') = FreeGroup.mk [u] * FreeGroup.mk U' := rfl
                  have h3 : FreeGroup.mk (U' ++ [u]) = FreeGroup.mk U' * FreeGroup.mk [u] := rfl
                  rw [hU0, h1, h2] at heq
                  rw [h3]
                  apply mul_left_cancel (a := FreeGroup.mk [u])
                  calc FreeGroup.mk [u] * (FreeGroup.mk x' * FreeGroup.mk c)
                      = FreeGroup.mk [u] * FreeGroup.mk x' * FreeGroup.mk c := by group
                    _ = FreeGroup.mk [u] * FreeGroup.mk U' * (FreeGroup.mk [u] * FreeGroup.mk x') := heq
                    _ = FreeGroup.mk [u] * (FreeGroup.mk U' * FreeGroup.mk [u] * FreeGroup.mk x') := by group
                have hsub := conj_cyclicallyReduced_subset n x' c (U' ++ [u]) hlen' hx' hc hUrot heq'
                intro p hp
                rcases List.mem_append.mp (hsub p hp) with hp' | hp'
                · exact List.mem_cons_of_mem u hp'
                · rw [List.mem_singleton.mp hp']; exact List.mem_cons_self ..
              · -- Case 2: U ends with inv a -> rotate U = U_init ++ [inv a] to [inv a] ++ U_init
                have hUne : (u :: U') ≠ [] := List.cons_ne_nil _ _
                set ulast := (u :: U').getLast hUne
                by_cases hinv_last : ulast.1 = a.1 ∧ ulast.2 = !a.2
                · set Uinit := (u :: U').dropLast
                  have hUsplit : u :: U' = Uinit ++ [ulast] := (List.dropLast_append_getLast hUne).symm
                  have hUrot : FreeGroup.IsCyclicallyReduced (ulast :: Uinit) := by
                    -- Rotate (u :: U') |Uinit| times or directly show ulast :: Uinit is cyclically reduced
                    rw [FreeGroup.isCyclicallyReduced_iff] at hU ⊢
                    rw [hU0, hUsplit] at hU
                    rcases hU with ⟨hredU, hhlU⟩
                    have hred_init : FreeGroup.IsReduced Uinit := isReduced_of_append_left hredU
                    cases hUi : Uinit with
                    | nil =>
                        refine ⟨by simp [FreeGroup.IsReduced], ?_⟩
                        intro x hx y hy _; simp at hx hy; rw [← hx, ← hy]
                    | cons u0 U0 =>
                        have hno_u0 : ¬ (ulast.1 = u0.1 ∧ ulast.2 = !u0.2) := by
                          have hl : ulast ∈ (Uinit ++ [ulast]).getLast? := by
                            change (Uinit ++ [ulast]).getLast? = some ulast
                            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp
                          have hh : u0 ∈ (Uinit ++ [ulast]).head? := by
                            change (Uinit ++ [ulast]).head? = some u0; simp [hUi]
                          intro h
                          have heq2 := hhlU ulast hl u0 hh h.1
                          cases u0.2 <;> simp_all
                        refine ⟨?_, ?_⟩
                        · rw [FreeGroup.IsReduced, List.isChain_cons_cons]
                          refine ⟨fun hfst => by cases hu1 : ulast.2 <;> cases hu2 : u0.2 <;> simp_all, ?_⟩
                          simpa [hUi, FreeGroup.IsReduced] using hred_init
                        · intro x hx y hy hfst
                          have hyu : y = ulast := by
                            change (ulast :: u0 :: U0).head? = some y at hy
                            exact (Option.some.inj (by simpa using hy)).symm
                          have hx_last : x = (u0 :: U0).getLast (List.cons_ne_nil _ _) := by
                            change (ulast :: u0 :: U0).getLast? = some x at hx
                            have hne2 : (u0 :: U0) ≠ [] := List.cons_ne_nil _ _
                            rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne2] at hx
                            exact (Option.some.inj hx).symm
                          rw [hyu, hx_last] at hfst ⊢
                          rw [hUi, FreeGroup.IsReduced] at hredU
                          have hlen_gt := List.isChain_iff_getElem.mp hredU
                          set idx := (u0 :: U0).length - 1
                          have hrel := hlen_gt idx (by simp [idx])
                          have hg1 : ((u0 :: U0) ++ [ulast])[idx]'(by simp [idx]) = (u0 :: U0).getLast (List.cons_ne_nil _ _) := by
                            rw [List.getElem_append_left (by simp [idx]), List.getLast_eq_getElem]
                          have hg2 : ((u0 :: U0) ++ [ulast])[idx + 1]'(by simp [idx]) = ulast := by
                            rw [List.getElem_append_right (by simp [idx])]
                            simp [idx]
                          rw [hg1, hg2] at hrel
                          exact hrel hfst
                  have heq' : FreeGroup.mk x' * FreeGroup.mk c = FreeGroup.mk (ulast :: Uinit) * FreeGroup.mk x' := by
                    have h1 : FreeGroup.mk (a :: x') = FreeGroup.mk [a] * FreeGroup.mk x' := rfl
                    have h2 : FreeGroup.mk (u :: U') = FreeGroup.mk Uinit * FreeGroup.mk [ulast] := by
                      rw [hUsplit]; rfl
                    have h3 : FreeGroup.mk (ulast :: Uinit) = FreeGroup.mk [ulast] * FreeGroup.mk Uinit := rfl
                    have hinv_ua : FreeGroup.mk [ulast] * FreeGroup.mk [a] = 1 := by
                      have : FreeGroup.mk [ulast] * FreeGroup.mk [a] = FreeGroup.mk [ulast, a] := rfl
                      rw [this, ← FreeGroup.reduce.self]
                      have hr : FreeGroup.reduce [ulast, a] = [] := by
                        simp [FreeGroup.reduce, hinv_last.1, hinv_last.2]
                      rw [hr]; rfl
                    have hinv_au : FreeGroup.mk [a] * FreeGroup.mk [ulast] = 1 := by
                      have : FreeGroup.mk [a] * FreeGroup.mk [ulast] = FreeGroup.mk [a, ulast] := rfl
                      rw [this, ← FreeGroup.reduce.self]
                      have hr : FreeGroup.reduce [a, ulast] = [] := by
                        simp [FreeGroup.reduce, hinv_last.1.symm, hinv_last.2]
                      rw [hr]; rfl
                    rw [hU0, h1, h2] at heq
                    rw [h3]
                    calc FreeGroup.mk x' * FreeGroup.mk c
                        = (FreeGroup.mk [ulast] * FreeGroup.mk [a]) * (FreeGroup.mk x' * FreeGroup.mk c) := by rw [hinv_ua, one_mul]
                      _ = FreeGroup.mk [ulast] * (FreeGroup.mk [a] * FreeGroup.mk x' * FreeGroup.mk c) := by group
                      _ = FreeGroup.mk [ulast] * (FreeGroup.mk Uinit * FreeGroup.mk [ulast] * (FreeGroup.mk [a] * FreeGroup.mk x')) := by rw [heq]
                      _ = FreeGroup.mk [ulast] * FreeGroup.mk Uinit * (FreeGroup.mk [ulast] * FreeGroup.mk [a]) * FreeGroup.mk x' := by group
                      _ = FreeGroup.mk [ulast] * FreeGroup.mk Uinit * FreeGroup.mk x' := by rw [hinv_ua, mul_one]
                  have hsub := conj_cyclicallyReduced_subset n x' c (ulast :: Uinit) hlen' hx' hc hUrot heq'
                  intro p hp
                  rw [hUsplit]
                  rcases List.mem_cons.mp (hsub p hp) with rfl | hp'
                  · exact List.mem_append_right _ (List.mem_singleton_self _)
                  · exact List.mem_append_left _ hp'
                · -- Case 3: neither head nor last matches -> impossible
                  exfalso
                  have hUx_red : FreeGroup.IsReduced ((u :: U') ++ (a :: x')) := by
                    refine isReduced_append_of_no_cancel (hU0 ▸ hU.isReduced) hx ?_
                    intro x1 y1 hx1 hy1
                    have hx1' : x1 = ulast := by
                      rw [List.getLast?_eq_some_getLast hUne] at hx1; exact Option.some.inj hx1 |>.symm
                    have hy1' : y1 = a := Option.some.inj (by simpa using hy1) |>.symm
                    rw [hx1', hy1']; exact hinv_last
                  have hword_eq : FreeGroup.reduce ((a :: x') ++ c) = (u :: U') ++ (a :: x') := by
                    have hmk : FreeGroup.mk ((a :: x') ++ c) = FreeGroup.mk ((u :: U') ++ (a :: x')) := by
                      simpa [hU0] using heq
                    have := congrArg FreeGroup.toWord hmk
                    rwa [FreeGroup.toWord_mk, FreeGroup.toWord_mk, hUx_red.reduce_eq] at this
                  obtain ⟨P, A', B', hPlen, hax, hc_sp, hred_ac⟩ := wordCancel_decomp hx hc.isReduced
                  rw [hred_ac] at hword_eq
                  -- If A' is nonempty, its head is a, contradicting head of (u :: U') ++ (a :: x') being u ≠ a!
                  cases hA' : A' with
                  | cons a' A'' =>
                      have ha'_eq : a' = a := by
                        rw [hA'] at hax; exact (List.cons.inj hax).1.symm
                      have hu_eq : u = a' := by
                        rw [hA'] at hword_eq; exact (List.cons.inj hword_eq).1.symm
                      exact hua (hu_eq.trans ha'_eq)
                  | nil =>
                      -- A' = [], so a :: x' = invRev P, and B' = (u :: U') ++ (a :: x'), so c = P ++ (u :: U') ++ invRev P!
                      rw [hA', List.nil_append] at hax hword_eq
                      rw [hword_eq] at hc_sp
                      have hP_ne : P ≠ [] := by
                        intro hP0; rw [hP0] at hax; simp [FreeGroup.invRev] at hax
                      have hc_ne : c ≠ [] := by rw [hc_sp]; simp [hP_ne]
                      have hhead_c : P.head hP_ne ∈ c.head? := by
                        change c.head? = some (P.head hP_ne)
                        rw [hc_sp, List.head?_append_of_ne_nil _ hP_ne, List.head?_eq_some_head hP_ne]
                      have hlast_inv : ((P.head hP_ne).1, !(P.head hP_ne).2) ∈ c.getLast? := by
                        change c.getLast? = some ((P.head hP_ne).1, !(P.head hP_ne).2)
                        obtain ⟨p0, P', hP⟩ := List.exists_cons_of_ne_nil hP_ne
                        have hhead_p0 : P.head hP_ne = p0 := by simp [hP]
                        rw [hhead_p0, hc_sp, ← List.append_assoc, hax,
                            List.getLast?_append_of_ne_nil _ (by rw [← hax]; exact List.cons_ne_nil _ _), hP]
                        simp [FreeGroup.invRev, List.getLast?_append_of_ne_nil]
                      have hc_hl := (FreeGroup.isCyclicallyReduced_iff.mp hc).2 _ hlast_inv _ hhead_c rfl
                      cases (P.head hP_ne).2 <;> simp at hc_hl

private theorem primitive_cycRed_hasUniformSigns {u : FreeGroup (Fin 2)} (hu : primRank u = ⊤) :
    ∃ b₀ b₁ : Bool, HasUniformSigns b₀ b₁ (FreeGroup.reduceCyclically u.toWord) := by
  obtain ⟨v, hv⟩ := exists_partner_of_primRank_top hu
  have hrel := nielsenRel_to_base_of_closure_top hv
  have hnice := nice_of_nielsenRel hrel.symm nice_base
  rcases hnice with ⟨g, b₀, b₁, η₁, _, U, V, hpos, hgu, _⟩
  have hUsign := (posPair_hasUniformSigns hpos).1
  set U' : FreeGroup (Fin 2) := signedPow U η₁
  have hU'sign : ∃ c₀ c₁ : Bool, HasUniformSigns c₀ c₁ U'.toWord := by
    cases η₁
    · refine ⟨!b₀, !b₁, ?_⟩
      simp only [U', signedPow, Bool.false_eq_true, ↓reduceIte, FreeGroup.toWord_inv]
      intro p hp
      simp only [FreeGroup.invRev, List.mem_map, List.mem_reverse] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hq' := hUsign q hq
      rcases q with ⟨i, b⟩
      fin_cases i <;> simp_all
    · exact ⟨b₀, b₁, hUsign⟩
  rcases hU'sign with ⟨c₀, c₁, hU's⟩
  refine ⟨c₀, c₁, ?_⟩
  have hU'cr := isCyclicallyReduced_of_hasUniformSigns hU's
  have hucr := FreeGroup.reduceCyclically.isCyclicallyReduced (FreeGroup.isReduced_toWord (x := u))
  -- Write u = h * c * h⁻¹ where h = mk (conjugator u.toWord), c = reduceCyclically u.toWord
  set h_w := FreeGroup.reduceCyclically.conjugator u.toWord
  set c_w := FreeGroup.reduceCyclically u.toWord
  have hu_conj : u = FreeGroup.mk h_w * FreeGroup.mk c_w * (FreeGroup.mk h_w)⁻¹ := by
    have hsp := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically u.toWord
    have h1 : u = FreeGroup.mk (h_w ++ c_w ++ FreeGroup.invRev h_w) := by
      rw [hsp, FreeGroup.mk_toWord]
    have hinv : FreeGroup.mk (FreeGroup.invRev h_w) = (FreeGroup.mk h_w)⁻¹ := rfl
    rw [h1]
    change FreeGroup.mk h_w * FreeGroup.mk c_w * FreeGroup.mk (FreeGroup.invRev h_w) = _
    rw [hinv]
  set x := (g * FreeGroup.mk h_w).toWord
  have heq : FreeGroup.mk x * FreeGroup.mk c_w = FreeGroup.mk U'.toWord * FreeGroup.mk x := by
    rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord]
    have hgu' : g * (FreeGroup.mk h_w * FreeGroup.mk c_w * (FreeGroup.mk h_w)⁻¹) * g⁻¹ = U' := by
      rw [← hu_conj]; exact hgu
    calc (g * FreeGroup.mk h_w) * FreeGroup.mk c_w
        = (g * (FreeGroup.mk h_w * FreeGroup.mk c_w * (FreeGroup.mk h_w)⁻¹) * g⁻¹) * (g * FreeGroup.mk h_w) := by group
      _ = U' * (g * FreeGroup.mk h_w) := by rw [hgu']
  have hsub := conj_cyclicallyReduced_subset x.length x c_w U'.toWord (le_refl _) FreeGroup.isReduced_toWord hucr hU'cr heq
  intro p hp
  exact hU's p (hsub p hp)

private theorem list_ofFn_get_cast {α : Type*} {L : List α} {n : ℕ} (h : n = L.length) :
    List.ofFn (fun i : Fin n => L.get (Fin.cast h i)) = L := by
  subst h; simpa using List.ofFn_get L

-- Counting reduced primitive words of length r in F_2: at most 4 * (r + 1) * 2 ^ r
private theorem card_reduced_primitive_le (r : ℕ) :
    Set.ncard {u : FreeGroup (Fin 2) | FreeGroup.norm u = r ∧ primRank u = ⊤} ≤ 4 * (r + 1) * 2 ^ r := by
  classical
  let Target := Σ (s : Fin (r + 1)), (Bool × Bool) × (Fin ((r - s.val) / 2) → Fin 2 × Bool) × (Fin s.val → Fin 2)
  have hcardT : Fintype.card Target ≤ 4 * (r + 1) * 2 ^ r := by
    rw [Fintype.card_sigma]
    calc ∑ s : Fin (r + 1), Fintype.card ((Bool × Bool) × (Fin ((r - s.val) / 2) → Fin 2 × Bool) × (Fin s.val → Fin 2))
        = ∑ s : Fin (r + 1), 4 * (4 ^ ((r - s.val) / 2) * 2 ^ s.val) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp [Fintype.card_prod, Fintype.card_pi, Finset.prod_const]
      _ ≤ ∑ _s : Fin (r + 1), 4 * 2 ^ r := by
          refine Finset.sum_le_sum fun s _ => ?_
          have h42 : 4 ^ ((r - s.val) / 2) * 2 ^ s.val ≤ 2 ^ r := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          exact Nat.mul_le_mul_left 4 h42
      _ = 4 * (r + 1) * 2 ^ r := by simp; ring
  let S := {u : FreeGroup (Fin 2) | FreeGroup.norm u = r ∧ primRank u = ⊤}
  have hfin : S.Finite := by
    refine Set.Finite.subset (s := Set.range (fun w : Fin r → Fin 2 × Bool => evalWord w))
      (Set.finite_range _) ?_
    rintro u ⟨hnorm, _⟩
    have hlen : u.toWord.length = r := hnorm
    refine ⟨fun i => u.toWord.get (Fin.cast hlen.symm i), ?_⟩
    dsimp only [evalWord]
    have : List.ofFn (fun i : Fin r => u.toWord.get (Fin.cast hlen.symm i)) = u.toWord := by
      apply List.ext_getElem
      · rw [List.length_ofFn]; exact hlen.symm
      · intro i hi1 hi2; simp
    rw [this, FreeGroup.mk_toWord]
  -- Define an injection S -> Target
  let f : S → Target := fun ⟨u, hnorm, hprim⟩ =>
    let c := FreeGroup.reduceCyclically u.toWord
    let h := FreeGroup.reduceCyclically.conjugator u.toWord
    have hsp := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically u.toWord
    have hlen : 2 * h.length + c.length = r := by
      have := congrArg List.length hsp
      simp [FreeGroup.invRev_length] at this
      change _ = FreeGroup.norm u at this
      dsimp only [c, h]
      omega
    have hclt : c.length < r + 1 := by omega
    have hhlen : h.length = (r - c.length) / 2 := by omega
    let b0 := Classical.choose (primitive_cycRed_hasUniformSigns hprim)
    let b1 := Classical.choose (Classical.choose_spec (primitive_cycRed_hasUniformSigns hprim))
    ⟨⟨c.length, hclt⟩, (b0, b1),
      fun i => h.get (Fin.cast hhlen.symm i),
      fun i => (c.get i).1⟩
  have hfinj : Function.Injective f := by
    rintro ⟨u₁, hn₁, hp₁⟩ ⟨u₂, hn₂, hp₂⟩ heq0
    apply Subtype.ext
    have heq := heq0
    dsimp only [f] at heq
    have hlen_c : (FreeGroup.reduceCyclically u₁.toWord).length = (FreeGroup.reduceCyclically u₂.toWord).length :=
      congrArg (fun t : Target => t.1.val) heq
    have hsp1 := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically u₁.toWord
    have hsp2 := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically u₂.toWord
    have h1len : 2 * (FreeGroup.reduceCyclically.conjugator u₁.toWord).length +
        (FreeGroup.reduceCyclically u₁.toWord).length = r := by
      have := congrArg List.length hsp1; simp [FreeGroup.invRev_length] at this
      change _ = FreeGroup.norm u₁ at this; omega
    have h2len : 2 * (FreeGroup.reduceCyclically.conjugator u₂.toWord).length +
        (FreeGroup.reduceCyclically u₂.toWord).length = r := by
      have := congrArg List.length hsp2; simp [FreeGroup.invRev_length] at this
      change _ = FreeGroup.norm u₂ at this; omega
    have hlen_h : (FreeGroup.reduceCyclically.conjugator u₁.toWord).length =
        (FreeGroup.reduceCyclically.conjugator u₂.toWord).length := by omega
    have hb0 : Classical.choose (primitive_cycRed_hasUniformSigns hp₁) =
        Classical.choose (primitive_cycRed_hasUniformSigns hp₂) :=
      congrArg (fun t : Target => t.2.1.1) heq0
    have hb1 : Classical.choose (Classical.choose_spec (primitive_cycRed_hasUniformSigns hp₁)) =
        Classical.choose (Classical.choose_spec (primitive_cycRed_hasUniformSigns hp₂)) :=
      congrArg (fun t : Target => t.2.1.2) heq0
    have hh_eq : FreeGroup.reduceCyclically.conjugator u₁.toWord =
        FreeGroup.reduceCyclically.conjugator u₂.toWord := by
      apply List.ext_getElem hlen_h
      intro i hi1 hi2
      have hidx1 : i < (r - (FreeGroup.reduceCyclically u₁.toWord).length) / 2 := by omega
      have hidx2 : i < (r - (FreeGroup.reduceCyclically u₂.toWord).length) / 2 := by omega
      have hfun : ∀ (t₁ t₂ : Target), t₁ = t₂ →
          ∀ (h1 : i < (r - t₁.1.val) / 2) (h2 : i < (r - t₂.1.val) / 2),
            t₁.2.2.1 ⟨i, h1⟩ = t₂.2.2.1 ⟨i, h2⟩ := by
        rintro t₁ _ rfl h1 h2; rfl
      have hget := hfun (f ⟨u₁, hn₁, hp₁⟩) (f ⟨u₂, hn₂, hp₂⟩) heq0 hidx1 hidx2
      simpa [f] using hget
    have hc_eq : FreeGroup.reduceCyclically u₁.toWord = FreeGroup.reduceCyclically u₂.toWord := by
      apply List.ext_getElem hlen_c
      intro i hi1 hi2
      have hfun : ∀ (t₁ t₂ : Target), t₁ = t₂ →
          ∀ (h1 : i < t₁.1.val) (h2 : i < t₂.1.val),
            t₁.2.2.2 ⟨i, h1⟩ = t₂.2.2.2 ⟨i, h2⟩ := by
        rintro t₁ _ rfl h1 h2; rfl
      have hfst : ((FreeGroup.reduceCyclically u₁.toWord)[i]'hi1).1 =
          ((FreeGroup.reduceCyclically u₂.toWord)[i]'hi2).1 := by
        simpa [f] using hfun (f ⟨u₁, hn₁, hp₁⟩) (f ⟨u₂, hn₂, hp₂⟩) heq0 hi1 hi2
      have hs1 := Classical.choose_spec (Classical.choose_spec (primitive_cycRed_hasUniformSigns hp₁))
        ((FreeGroup.reduceCyclically u₁.toWord)[i]'hi1) (List.getElem_mem hi1)
      have hs2 := Classical.choose_spec (Classical.choose_spec (primitive_cycRed_hasUniformSigns hp₂))
        ((FreeGroup.reduceCyclically u₂.toWord)[i]'hi2) (List.getElem_mem hi2)
      apply Prod.ext
      · exact hfst
      · rw [hs1, hs2, hfst, hb1, hb0]
    apply FreeGroup.toWord_injective
    rw [← hsp1, ← hsp2, hh_eq, hc_eq]
  letI : Fintype S := hfin.fintype
  change S.ncard ≤ _
  rw [Set.ncard_eq_toFinset_card' S, Set.toFinset_card]
  exact le_trans (Fintype.card_le_of_injective f hfinj) hcardT

-- Module E: Tree symmetry + combining short & long words to refute Theorem 8.5 at k = 2
private noncomputable def wordsToElement (t : ℕ) (u : FreeGroup (Fin 2)) : ℕ :=
  Set.ncard {w : Fin t → Fin 2 × Bool | evalWord w = u}

private theorem wordsToElement_eq_of_norm_eq :
    ∀ (t : ℕ) (u₁ u₂ : FreeGroup (Fin 2)),
      FreeGroup.norm u₁ = FreeGroup.norm u₂ → wordsToElement t u₁ = wordsToElement t u₂
  | 0, u₁, u₂, hnorm => by
      unfold wordsToElement
      have huniq : ∀ w : Fin 0 → Fin 2 × Bool, evalWord w = 1 := fun w => by
        unfold evalWord; rw [List.eq_nil_of_length_eq_zero (by simp : (List.ofFn w).length = 0)]; rfl
      by_cases h1 : u₁ = 1
      · have h2 : u₂ = 1 := FreeGroup.norm_eq_zero.mp (by rw [← hnorm, h1, FreeGroup.norm_one])
        rw [h1, h2]
      · have h2 : u₂ ≠ 1 := fun h => h1 (FreeGroup.norm_eq_zero.mp (by rw [hnorm, h, FreeGroup.norm_one]))
        have he1 : {w : Fin 0 → Fin 2 × Bool | evalWord w = u₁} = ∅ := by
          ext w; simp [huniq w, Ne.symm h1]
        have he2 : {w : Fin 0 → Fin 2 × Bool | evalWord w = u₂} = ∅ := by
          ext w; simp [huniq w, Ne.symm h2]
        rw [he1, he2]
  | t + 1, u₁, u₂, hnorm => by
      have hdecomp : ∀ u : FreeGroup (Fin 2),
          wordsToElement (t + 1) u = ∑ a : Fin 2 × Bool, wordsToElement t (u * FreeGroup.mk [(a.1, !a.2)]) := by
        intro u
        classical
        unfold wordsToElement
        rw [Set.ncard_eq_toFinset_card']
        simp_rw [Set.ncard_eq_toFinset_card']
        let e : (Fin t → Fin 2 × Bool) × (Fin 2 × Bool) ≃ (Fin (t + 1) → Fin 2 × Bool) :=
          { toFun := fun p => snocW p.1 p.2
            invFun := fun w => (initW w, w (Fin.last t))
            left_inv := fun p => Prod.ext (initW_snocW p.1 p.2) (snocW_last p.1 p.2)
            right_inv := fun w => snocW_initW_self w }
        have hstep_eq : ∀ (w : Fin t → Fin 2 × Bool) (a : Fin 2 × Bool),
            evalWord (snocW w a) = u ↔ evalWord w = u * FreeGroup.mk [(a.1, !a.2)] := by
          intro w a
          rw [evalWord_snoc]
          have hinv : (FreeGroup.mk [a])⁻¹ = FreeGroup.mk [(a.1, !a.2)] := rfl
          constructor
          · intro h; rw [← h, ← hinv, mul_inv_cancel_right]
          · intro h; rw [h, ← hinv, inv_mul_cancel_right]
        have hset : {w : Fin (t + 1) → Fin 2 × Bool | evalWord w = u}.toFinset =
            Finset.univ.biUnion (fun a : Fin 2 × Bool =>
              {w : Fin t → Fin 2 × Bool | evalWord w = u * FreeGroup.mk [(a.1, !a.2)]}.toFinset.map
                ⟨fun w => snocW w a, fun w₁ w₂ h => by
                  have h' := congrArg initW h
                  simpa [initW_snocW] using h'⟩) := by
          ext w
          simp only [Set.mem_toFinset, Set.mem_setOf_eq, Finset.mem_biUnion, Finset.mem_univ,
            true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · intro hw
            refine ⟨w (Fin.last t), initW w, ?_, snocW_initW_self w⟩
            rw [← hstep_eq, snocW_initW_self]; exact hw
          · rintro ⟨a, w', hw', rfl⟩
            exact (hstep_eq w' a).mpr hw'
        rw [hset, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun a _ => Finset.card_map _
        · intro a₁ _ a₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro w hw1 hw2
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hw1 hw2
          rcases hw1 with ⟨w₁, _, rfl⟩
          rcases hw2 with ⟨w₂, _, heq⟩
          have hlast_eq : snocW w₂ a₂ (Fin.last t) = snocW w₁ a₁ (Fin.last t) := congrFun heq (Fin.last t)
          rw [snocW_last, snocW_last] at hlast_eq
          exact hne hlast_eq.symm
      rw [hdecomp u₁, hdecomp u₂]
      cases h1 : u₁.toWord.getLast? with
      | none =>
          have hn1 : FreeGroup.norm u₁ = 0 := by
            simp [FreeGroup.norm, List.getLast?_eq_none_iff.mp h1]
          have hn2 : FreeGroup.norm u₂ = 0 := by omega
          have h2 : u₂.toWord.getLast? = none := by
            have : u₂.toWord = [] := List.eq_nil_of_length_eq_zero hn2
            simp [this]
          refine Finset.sum_congr rfl fun a _ => wordsToElement_eq_of_norm_eq t _ _ ?_
          rw [norm_mul_mk_step, norm_mul_mk_step, h1, h2]
          simp [hn1, hn2]
      | some p₁ =>
          have hne1 : u₁.toWord ≠ [] := fun h => by rw [h] at h1; simp at h1
          have hpos1 : 1 ≤ FreeGroup.norm u₁ := Nat.one_le_iff_ne_zero.mpr (by simp [FreeGroup.norm, hne1])
          have hpos2 : 1 ≤ FreeGroup.norm u₂ := by omega
          have hne2 : u₂.toWord ≠ [] := fun h => by
            have hn2 : FreeGroup.norm u₂ = 0 := by simp [FreeGroup.norm, h]
            omega
          obtain ⟨p₂, h2⟩ : ∃ p₂, u₂.toWord.getLast? = some p₂ := Option.ne_none_iff_exists'.mp
            (mt List.getLast?_eq_none_iff.mp hne2)
          -- Match p₁ with p₂ using Equiv.swap p₁ p₂
          let σ : Equiv.Perm (Fin 2 × Bool) := Equiv.swap p₁ p₂
          rw [← Equiv.sum_comp σ]
          refine Finset.sum_congr rfl fun a _ => wordsToElement_eq_of_norm_eq t _ _ ?_
          rw [norm_mul_mk_step, norm_mul_mk_step, h1, h2]
          simp only [Bool.not_not, Prod.mk.eta]
          by_cases ha : a = p₂
          · subst ha
            simp [σ, hnorm]
          · have hne1' : σ a ≠ p₁ := by
              intro h; exact ha (σ.injective (by simpa [σ] using h))
            rw [if_neg (fun h => hne1' (Option.some.inj h).symm),
                if_neg (fun h => ha (Option.some.inj h).symm), hnorm]

private theorem card_sphere_F2 (r : ℕ) (hr : 1 ≤ r) :
    Set.ncard {u : FreeGroup (Fin 2) | FreeGroup.norm u = r} = 4 * 3 ^ (r - 1) := by
  classical
  induction r with
  | zero => omega
  | succ r' ih =>
      cases r' with
      | zero =>
          simp only [Nat.zero_add, Nat.sub_self, pow_zero, mul_one]
          have heq : {u : FreeGroup (Fin 2) | FreeGroup.norm u = 1} =
              Set.range (fun a : Fin 2 × Bool => FreeGroup.mk [a]) := by
            ext u
            simp only [Set.mem_setOf_eq, Set.mem_range]
            constructor
            · intro h1
              obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
              exact ⟨a, by rw [← FreeGroup.mk_toWord (x := u), ha]⟩
            · rintro ⟨a, rfl⟩
              unfold FreeGroup.norm
              rw [FreeGroup.toWord_mk]
              have : FreeGroup.IsReduced [a] := by simp [FreeGroup.IsReduced]
              rw [this.reduce_eq]; rfl
          rw [heq, Set.ncard_range_of_injective]
          · simp [Fintype.card_prod]
          · intro a b hab
            have := congrArg FreeGroup.toWord hab
            simp only [FreeGroup.toWord_mk] at this
            have ha : FreeGroup.reduce [a] = [a] := (show FreeGroup.IsReduced [a] by simp [FreeGroup.IsReduced]).reduce_eq
            have hb : FreeGroup.reduce [b] = [b] := (show FreeGroup.IsReduced [b] by simp [FreeGroup.IsReduced]).reduce_eq
            rw [ha, hb] at this
            exact (List.cons.inj this).1
      | succ r'' =>
          have ih' := ih (Nat.succ_le_succ (Nat.zero_le r''))
          set S_prev := {u : FreeGroup (Fin 2) | FreeGroup.norm u = r'' + 1}
          set S_next := {u : FreeGroup (Fin 2) | FreeGroup.norm u = r'' + 2}
          have hfin_p : S_prev.Finite := by
            refine Set.Finite.subset (s := Set.range (fun w : Fin (r'' + 1) → Fin 2 × Bool => evalWord w))
              (Set.finite_range _) ?_
            rintro u hnorm
            have hlen : u.toWord.length = r'' + 1 := hnorm
            refine ⟨fun i => u.toWord.get (Fin.cast hlen.symm i), ?_⟩
            dsimp only [evalWord]
            rw [list_ofFn_get_cast hlen.symm, FreeGroup.mk_toWord]
          have hfin_n : S_next.Finite := by
            refine Set.Finite.subset (s := Set.range (fun w : Fin (r'' + 2) → Fin 2 × Bool => evalWord w))
              (Set.finite_range _) ?_
            rintro u hnorm
            have hlen : u.toWord.length = r'' + 2 := hnorm
            refine ⟨fun i => u.toWord.get (Fin.cast hlen.symm i), ?_⟩
            dsimp only [evalWord]
            rw [list_ofFn_get_cast hlen.symm, FreeGroup.mk_toWord]
          -- Each u in S_prev has 3 extensions u * mk [a] in S_next, partitioning S_next
          have hcard_eq : hfin_n.toFinset.card = 3 * hfin_p.toFinset.card := by
            have hbi : hfin_n.toFinset = hfin_p.toFinset.biUnion (fun u =>
                (Finset.univ.filter (fun a : Fin 2 × Bool => u.toWord.getLast? ≠ some (a.1, !a.2))).image
                  (fun a => u * FreeGroup.mk [a])) := by
              ext v
              simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and, S_next, S_prev, Set.mem_setOf_eq]
              constructor
              · intro hv
                have hne : v.toWord ≠ [] := fun h => by
                  have : FreeGroup.norm v = 0 := by simp [FreeGroup.norm, h]
                  omega
                set a := v.toWord.getLast hne
                set L0 := v.toWord.dropLast
                have hsp : v.toWord = L0 ++ [a] := (List.dropLast_append_getLast hne).symm
                have hL0red : FreeGroup.IsReduced L0 := isReduced_of_append_left (hsp ▸ FreeGroup.isReduced_toWord)
                set u := FreeGroup.mk L0
                have hu_word : u.toWord = L0 := by rw [FreeGroup.toWord_mk, hL0red.reduce_eq]
                refine ⟨u, ?_, a, ?_, ?_⟩
                · change u.toWord.length = r'' + 1
                  rw [hu_word]
                  have := congrArg List.length hsp; simp at this; change FreeGroup.norm v = _ at this; omega
                · intro hlast
                  rw [hu_word] at hlast
                  have hL0ne : L0 ≠ [] := fun h => by rw [h] at hlast; simp at hlast
                  have hL0pos : 0 < L0.length := List.length_pos_of_ne_nil hL0ne
                  have hredv := FreeGroup.isReduced_toWord (x := v)
                  rw [hsp, FreeGroup.IsReduced, List.isChain_iff_getElem] at hredv
                  have hrel := hredv (L0.length - 1) (by simp; omega)
                  have hg1 : (L0 ++ [a])[L0.length - 1]'(by simp) = (a.1, !a.2) := by
                    rw [List.getElem_append_left (by omega), ← List.getLast_eq_getElem hL0ne]
                    rw [List.getLast?_eq_some_getLast hL0ne] at hlast
                    exact Option.some.inj hlast
                  have hg2 : (L0 ++ [a])[L0.length - 1 + 1]'(by simp; omega) = a := by
                    rw [List.getElem_append_right (by omega)]
                    simp [show L0.length - 1 + 1 - L0.length = 0 by omega]
                  rw [hg1, hg2] at hrel
                  exact bool_ne_not _ (hrel rfl).symm
                · rw [← FreeGroup.mk_toWord (x := v), hsp]; rfl
              · rintro ⟨u, hu, a, hne, rfl⟩
                rw [norm_mul_mk_step, if_neg hne, hu]
            rw [hbi, Finset.card_biUnion]
            · calc ∑ u ∈ hfin_p.toFinset,
                    ((Finset.univ.filter (fun a : Fin 2 × Bool => u.toWord.getLast? ≠ some (a.1, !a.2))).image
                      (fun a => u * FreeGroup.mk [a])).card
                  = ∑ _u ∈ hfin_p.toFinset, 3 := by
                    refine Finset.sum_congr rfl fun u hu => ?_
                    have hnu : FreeGroup.norm u = r'' + 1 := hfin_p.mem_toFinset.mp hu
                    have hne : u.toWord ≠ [] := fun h => by
                      have : FreeGroup.norm u = 0 := by simp [FreeGroup.norm, h]
                      omega
                    obtain ⟨p, hp⟩ : ∃ p, u.toWord.getLast? = some p :=
                      Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp hne)
                    rw [Finset.card_image_of_injective _ (fun a b h => by
                      have hmk := mul_left_cancel h
                      have := congrArg FreeGroup.toWord hmk
                      simp only [FreeGroup.toWord_mk] at this
                      rw [(show FreeGroup.IsReduced [a] by simp [FreeGroup.IsReduced]).reduce_eq,
                          (show FreeGroup.IsReduced [b] by simp [FreeGroup.IsReduced]).reduce_eq] at this
                      exact (List.cons.inj this).1)]
                    have hf_eq : Finset.univ.filter (fun a : Fin 2 × Bool => u.toWord.getLast? ≠ some (a.1, !a.2)) =
                        Finset.univ.erase (p.1, !p.2) := by
                      ext a
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, hp, ne_eq,
                        Option.some.injEq]
                      constructor
                      · intro h heq; apply h; rw [heq]; simp
                      · intro h heq; apply h; apply Prod.ext
                        · exact (congrArg Prod.fst heq).symm
                        · have := congrArg Prod.snd heq; simp [this]
                    rw [hf_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
                    simp [Fintype.card_prod]
                _ = 3 * hfin_p.toFinset.card := by simp [mul_comm]
            · intro u₁ hu₁ u₂ hu₂ hne_u
              rw [Function.onFun, Finset.disjoint_left]
              intro v hv1 hv2
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
              rcases hv1 with ⟨a₁, h1, rfl⟩
              rcases hv2 with ⟨a₂, h2, heq⟩
              have hw1 : (u₁ * FreeGroup.mk [a₁]).toWord = u₁.toWord.concat a₁ := by
                rw [FreeGroup.toWord_mul_mk_eq, if_neg h1]
              have hw2 : (u₂ * FreeGroup.mk [a₂]).toWord = u₂.toWord.concat a₂ := by
                rw [FreeGroup.toWord_mul_mk_eq, if_neg h2]
              have hword : u₁.toWord ++ [a₁] = u₂.toWord ++ [a₂] := by
                simpa [List.concat_eq_append] using hw1.symm.trans ((congrArg FreeGroup.toWord heq.symm).trans hw2)
              have hrev := congrArg List.reverse hword
              simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
              exact hne_u (FreeGroup.toWord_injective (List.reverse_injective hrev.2))
          rw [Set.ncard_eq_toFinset_card S_next hfin_n, hcard_eq, ← Set.ncard_eq_toFinset_card S_prev hfin_p, ih']
          simp only [Nat.add_sub_cancel]
          ring

private theorem wordsToElement_le (t r : ℕ) (hr : 1 ≤ r) (u : FreeGroup (Fin 2)) (hu : FreeGroup.norm u = r) :
    4 * 3 ^ (r - 1) * wordsToElement t u ≤ 4 ^ t := by
  classical
  let S_r := {v : FreeGroup (Fin 2) | FreeGroup.norm v = r}
  have hfin_r : S_r.Finite := by
    refine Set.Finite.subset (s := Set.range (fun w : Fin r → Fin 2 × Bool => evalWord w))
      (Set.finite_range _) ?_
    rintro v hnorm
    have hlen : v.toWord.length = r := hnorm
    refine ⟨fun i => v.toWord.get (Fin.cast hlen.symm i), ?_⟩
    dsimp only [evalWord]
    have : List.ofFn (fun i : Fin r => v.toWord.get (Fin.cast hlen.symm i)) = v.toWord := by
      apply List.ext_getElem
      · rw [List.length_ofFn]; exact hlen.symm
      · intro i _ _; simp
    rw [this, FreeGroup.mk_toWord]
  have hdisj : (hfin_r.toFinset : Set (FreeGroup (Fin 2))).PairwiseDisjoint
      (fun v => {w : Fin t → Fin 2 × Bool | evalWord w = v}.toFinset) := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    have h1 : evalWord w = v₁ := by simpa using hw1
    have h2 : evalWord w = v₂ := by simpa using hw2
    exact hne (h1.symm.trans h2)
  have hcard_union : (hfin_r.toFinset.biUnion (fun v => {w : Fin t → Fin 2 × Bool | evalWord w = v}.toFinset)).card ≤
      4 ^ t := by
    calc _ ≤ (Finset.univ : Finset (Fin t → Fin 2 × Bool)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 4 ^ t := by simp [Fintype.card_prod]
  rw [Finset.card_biUnion hdisj] at hcard_union
  have hsum : ∑ v ∈ hfin_r.toFinset, ({w : Fin t → Fin 2 × Bool | evalWord w = v}.toFinset).card =
      4 * 3 ^ (r - 1) * wordsToElement t u := by
    calc ∑ v ∈ hfin_r.toFinset, ({w : Fin t → Fin 2 × Bool | evalWord w = v}.toFinset).card
        = ∑ v ∈ hfin_r.toFinset, wordsToElement t v := by
          refine Finset.sum_congr rfl fun v _ => (Set.ncard_eq_toFinset_card' _).symm
      _ = ∑ _v ∈ hfin_r.toFinset, wordsToElement t u := by
          refine Finset.sum_congr rfl fun v hv => wordsToElement_eq_of_norm_eq t v u ?_
          rw [hu]; exact hfin_r.mem_toFinset.mp hv
      _ = hfin_r.toFinset.card * wordsToElement t u := by simp
      _ = 4 * 3 ^ (r - 1) * wordsToElement t u := by
          rw [← Set.ncard_eq_toFinset_card S_r hfin_r, card_sphere_F2 r hr]
  linarith

private theorem nat_add_one_mul_pow_le (r : ℕ) :
    ((r : ℝ) + 1) * (8 / 9 : ℝ) ^ r ≤ 9 := by
  induction r with
  | zero => norm_num
  | succ r' ih =>
      by_cases h : r' < 8
      · have hr1 : (r' : ℝ) + 1 + 1 ≤ 9 := by exact_mod_cast (by omega : r' + 2 ≤ 9)
        have hpow : (8 / 9 : ℝ) ^ (r' + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        push_cast
        nlinarith
      · have hstep : ((r' + 1 : ℕ) : ℝ) + 1 ≤ (9 / 8 : ℝ) * ((r' : ℝ) + 1) := by
          have : (8 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast (by omega : 8 ≤ r')
          push_cast; linarith
        calc (((r' + 1 : ℕ) : ℝ) + 1) * (8 / 9 : ℝ) ^ (r' + 1)
            ≤ ((9 / 8 : ℝ) * ((r' : ℝ) + 1)) * ((8 / 9 : ℝ) ^ r' * (8 / 9 : ℝ)) := by
              rw [pow_succ]; exact mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = ((r' : ℝ) + 1) * (8 / 9 : ℝ) ^ r' := by ring
          _ ≤ 9 := ih

private theorem wordCountPrimRank_2_top_le (t : ℕ) :
    (wordCountPrimRank 2 ⊤ t : ℝ) ≤ (1 + 108 * (4 : ℝ) ^ 9) * (39 / 10 : ℝ) ^ t := by
  classical
  set q := t / 10
  set W := {w : Fin t → Fin 2 × Bool | primRank (evalWord w) = ⊤}.toFinset
  set W_short := W.filter (fun w => FreeGroup.norm (evalWord w) ≤ q)
  set W_long := W.filter (fun w => q < FreeGroup.norm (evalWord w))
  have hW_split : W.card = W_short.card + W_long.card := by
    have hdisj : Disjoint W_short W_long := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : W_short ∪ W_long = W := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, W_short, W_long]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hq : FreeGroup.norm (evalWord w) ≤ q
        · exact Or.inl ⟨h, hq⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  -- Part 1: short words <= 2^q * (7/2)^t <= (39/10)^t
  have hshort : (W_short.card : ℝ) ≤ (39 / 10 : ℝ) ^ t := by
    have hwt := sum_words_weight_le (k := 2) (by omega) (1 / 2 : ℝ) (by norm_num) t
    have hM : max (2 * ((2 : ℕ) : ℝ) * (1 / 2)) ((1 / 2 : ℝ)⁻¹ + (2 * ((2 : ℕ) : ℝ) - 1) * (1 / 2)) = 7 / 2 := by
      norm_num
    rw [hM] at hwt
    have hle1 : (W_short.card : ℝ) * (1 / 2 : ℝ) ^ q ≤ ∑ w : Fin t → Fin 2 × Bool, (1 / 2 : ℝ) ^ FreeGroup.norm (evalWord w) := by
      calc (W_short.card : ℝ) * (1 / 2 : ℝ) ^ q
          = ∑ _w ∈ W_short, (1 / 2 : ℝ) ^ q := by simp
        _ ≤ ∑ w ∈ W_short, (1 / 2 : ℝ) ^ FreeGroup.norm (evalWord w) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hnq : FreeGroup.norm (evalWord w) ≤ q := (Finset.mem_filter.mp hw).2
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hnq
        _ ≤ ∑ w : Fin t → Fin 2 × Bool, (1 / 2 : ℝ) ^ FreeGroup.norm (evalWord w) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    have hle2 : (W_short.card : ℝ) ≤ (2 : ℝ) ^ q * (7 / 2 : ℝ) ^ t := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
      have hmul : (W_short.card : ℝ) * (1 / 2 : ℝ) ^ q ≤ (7 / 2 : ℝ) ^ t := le_trans hle1 hwt
      have : (W_short.card : ℝ) = ((W_short.card : ℝ) * (1 / 2 : ℝ) ^ q) * (2 : ℝ) ^ q := by
        rw [mul_assoc, ← mul_pow]; norm_num
      rw [this]
      calc ((W_short.card : ℝ) * (1 / 2 : ℝ) ^ q) * (2 : ℝ) ^ q
          ≤ (7 / 2 : ℝ) ^ t * (2 : ℝ) ^ q := mul_le_mul_of_nonneg_right hmul (le_of_lt hpos)
        _ = (2 : ℝ) ^ q * (7 / 2 : ℝ) ^ t := mul_comm _ _
    set rem := t % 10
    have ht_eq : t = 10 * q + rem := (Nat.div_add_mod t 10).symm
    have hbase : (2 : ℝ) * (7 / 2 : ℝ) ^ 10 ≤ (39 / 10 : ℝ) ^ 10 := by norm_num
    have hrem : (7 / 2 : ℝ) ^ rem ≤ (39 / 10 : ℝ) ^ rem :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) rem
    refine le_trans hle2 ?_
    rw [ht_eq, pow_add, pow_add, pow_mul, pow_mul, ← mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hbase q) hrem (by positivity) (by positivity)
  -- Part 2: long words <= 108 * 4^9 * (39/10)^t
  have hlong : (W_long.card : ℝ) ≤ 108 * (4 : ℝ) ^ 9 * (39 / 10 : ℝ) ^ t := by
    have hnorm_le_t : ∀ w : Fin t → Fin 2 × Bool, FreeGroup.norm (evalWord w) ≤ t := by
      intro w; unfold evalWord
      calc FreeGroup.norm (FreeGroup.mk (List.ofFn w)) ≤ (List.ofFn w).length := FreeGroup.norm_mk_le
        _ = t := List.length_ofFn
    -- Partition W_long by r = FreeGroup.norm (evalWord w) in Finset.Icc (q + 1) t
    have hpart : W_long.card = ∑ r ∈ Finset.Icc (q + 1) t,
        (W_long.filter (fun w => FreeGroup.norm (evalWord w) = r)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext w
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
        constructor
        · intro hw
          have hq := (Finset.mem_filter.mp hw).2
          exact ⟨FreeGroup.norm (evalWord w), ⟨by omega, hnorm_le_t w⟩, hw, rfl⟩
        · rintro ⟨_, _, hw, _⟩; exact hw
      · intro r₁ _ r₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro w h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hterm : ∀ r ∈ Finset.Icc (q + 1) t,
        ((W_long.filter (fun w => FreeGroup.norm (evalWord w) = r)).card : ℝ) ≤
          27 * (4 : ℝ) ^ t * (3 / 4 : ℝ) ^ r := by
      intro r hr
      have hr1 : 1 ≤ r := by simp only [Finset.mem_Icc] at hr; omega
      let Pr := {u : FreeGroup (Fin 2) | FreeGroup.norm u = r ∧ primRank u = ⊤}
      have hfinPr : Pr.Finite := by
        refine Set.Finite.subset (s := Set.range (fun w : Fin r → Fin 2 × Bool => evalWord w))
          (Set.finite_range _) ?_
        rintro u ⟨hnorm, _⟩
        have hlen : u.toWord.length = r := hnorm
        refine ⟨fun i => u.toWord.get (Fin.cast hlen.symm i), ?_⟩
        dsimp only [evalWord]
        have : List.ofFn (fun i : Fin r => u.toWord.get (Fin.cast hlen.symm i)) = u.toWord := by
          apply List.ext_getElem
          · rw [List.length_ofFn]; exact hlen.symm
          · intro i _ _; simp
        rw [this, FreeGroup.mk_toWord]
      have hsub_u : W_long.filter (fun w => FreeGroup.norm (evalWord w) = r) ⊆
          hfinPr.toFinset.biUnion (fun u => {w : Fin t → Fin 2 × Bool | evalWord w = u}.toFinset) := by
        intro w hw
        have hw1 := (Finset.mem_filter.mp hw).1
        have hnr := (Finset.mem_filter.mp hw).2
        have hp : primRank (evalWord w) = ⊤ := by
          have := (Finset.mem_filter.mp hw1).1
          simpa [W] using this
        rw [Finset.mem_biUnion]
        exact ⟨evalWord w, hfinPr.mem_toFinset.mpr ⟨hnr, hp⟩, by simp⟩
      have hcard_r : ((W_long.filter (fun w => FreeGroup.norm (evalWord w) = r)).card : ℝ) ≤
          ∑ u ∈ hfinPr.toFinset, (wordsToElement t u : ℝ) := by
        have h1 : (W_long.filter (fun w => FreeGroup.norm (evalWord w) = r)).card ≤
            ∑ u ∈ hfinPr.toFinset, ({w : Fin t → Fin 2 × Bool | evalWord w = u}.toFinset).card :=
          le_trans (Finset.card_le_card hsub_u) Finset.card_biUnion_le
        have h2 : ∑ u ∈ hfinPr.toFinset, (({w : Fin t → Fin 2 × Bool | evalWord w = u}.toFinset).card : ℝ) =
            ∑ u ∈ hfinPr.toFinset, (wordsToElement t u : ℝ) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          unfold wordsToElement
          rw [Set.ncard_eq_toFinset_card']
        rw [← h2]; exact_mod_cast h1
      have hu_bound : ∀ u ∈ hfinPr.toFinset, (wordsToElement t u : ℝ) ≤ (4 : ℝ) ^ t / (4 * (3 : ℝ) ^ (r - 1)) := by
        intro u hu
        have hnu : FreeGroup.norm u = r := (hfinPr.mem_toFinset.mp hu).1
        have hnat := wordsToElement_le t r hr1 u hnu
        have hpos : (0 : ℝ) < 4 * (3 : ℝ) ^ (r - 1) := by positivity
        rw [le_div_iff₀ hpos, mul_comm]
        exact_mod_cast hnat
      have hsum_le : ∑ u ∈ hfinPr.toFinset, (wordsToElement t u : ℝ) ≤
          (hfinPr.toFinset.card : ℝ) * ((4 : ℝ) ^ t / (4 * (3 : ℝ) ^ (r - 1))) := by
        calc ∑ u ∈ hfinPr.toFinset, (wordsToElement t u : ℝ)
            ≤ ∑ _u ∈ hfinPr.toFinset, ((4 : ℝ) ^ t / (4 * (3 : ℝ) ^ (r - 1))) := Finset.sum_le_sum hu_bound
          _ = (hfinPr.toFinset.card : ℝ) * ((4 : ℝ) ^ t / (4 * (3 : ℝ) ^ (r - 1))) := by simp
      have hPr_le : (hfinPr.toFinset.card : ℝ) ≤ 4 * ((r : ℝ) + 1) * (2 : ℝ) ^ r := by
        have := card_reduced_primitive_le r
        rw [Set.ncard_eq_toFinset_card Pr hfinPr] at this
        exact_mod_cast this
      refine le_trans (le_trans hcard_r hsum_le) ?_
      have h1 : (hfinPr.toFinset.card : ℝ) * ((4 : ℝ) ^ t / (4 * (3 : ℝ) ^ (r - 1))) ≤
          (4 * ((r : ℝ) + 1) * (2 : ℝ) ^ r) * ((4 : ℝ) ^ t / (4 * (3 : ℝ) ^ (r - 1))) :=
        mul_le_mul_of_nonneg_right hPr_le (by positivity)
      refine le_trans h1 ?_
      have h3r : (3 : ℝ) ^ (r - 1) = (3 : ℝ) ^ r / 3 := by
        obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr1
        rw [Nat.add_sub_cancel, pow_succ]; ring
      rw [h3r]
      have hsimp : (4 * ((r : ℝ) + 1) * (2 : ℝ) ^ r) * ((4 : ℝ) ^ t / (4 * ((3 : ℝ) ^ r / 3))) =
          3 * (4 : ℝ) ^ t * (((r : ℝ) + 1) * (8 / 9 : ℝ) ^ r) * (3 / 4 : ℝ) ^ r := by
        have hpow_id : (8 / 9 : ℝ) ^ r * (3 / 4 : ℝ) ^ r = (2 : ℝ) ^ r / (3 : ℝ) ^ r := by
          rw [← mul_pow, show (8 / 9 : ℝ) * (3 / 4 : ℝ) = 2 / 3 by norm_num, div_pow]
        have h3ne : (3 : ℝ) ^ r ≠ 0 := by positivity
        calc (4 * ((r : ℝ) + 1) * (2 : ℝ) ^ r) * ((4 : ℝ) ^ t / (4 * ((3 : ℝ) ^ r / 3)))
            = 3 * (4 : ℝ) ^ t * ((r : ℝ) + 1) * ((2 : ℝ) ^ r / (3 : ℝ) ^ r) := by
              field_simp [h3ne]
          _ = 3 * (4 : ℝ) ^ t * ((r : ℝ) + 1) * ((8 / 9 : ℝ) ^ r * (3 / 4 : ℝ) ^ r) := by
              rw [hpow_id]
          _ = 3 * (4 : ℝ) ^ t * (((r : ℝ) + 1) * (8 / 9 : ℝ) ^ r) * (3 / 4 : ℝ) ^ r := by ring
      rw [hsimp]
      have h9 := nat_add_one_mul_pow_le r
      calc 3 * (4 : ℝ) ^ t * (((r : ℝ) + 1) * (8 / 9 : ℝ) ^ r) * (3 / 4 : ℝ) ^ r
          ≤ 3 * (4 : ℝ) ^ t * 9 * (3 / 4 : ℝ) ^ r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9 (by positivity)) (by positivity)
        _ = 27 * (4 : ℝ) ^ t * (3 / 4 : ℝ) ^ r := by ring
    have hgeom : ∑ r ∈ Finset.Icc (q + 1) t, (3 / 4 : ℝ) ^ r ≤ 4 * (3 / 4 : ℝ) ^ q := by
      have hsub : ∀ N : ℕ, ∑ j ∈ Finset.range N, (3 / 4 : ℝ) ^ j ≤ 4 := by
        intro N
        rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
        rw [show ((3 / 4 : ℝ) ^ N - 1) / (3 / 4 - 1) = 4 - 4 * (3 / 4 : ℝ) ^ N by ring]
        have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ N := by positivity
        linarith
      by_cases hqt : q + 1 ≤ t
      · have hIcc : ∑ r ∈ Finset.Icc (q + 1) t, (3 / 4 : ℝ) ^ r =
            (3 / 4 : ℝ) ^ (q + 1) * ∑ j ∈ Finset.range (t - q), (3 / 4 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun r _ => r - (q + 1)) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
          · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_Icc] at hr₁ hr₂; omega
          · intro j hj; simp only [Finset.mem_range] at hj
            exact ⟨j + (q + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r hr; simp only [Finset.mem_Icc] at hr
            rw [← pow_add]; congr 1; omega
        rw [hIcc]
        have h1 := hsub (t - q)
        have h2 : (3 / 4 : ℝ) ^ (q + 1) ≤ (3 / 4 : ℝ) ^ q := by
          rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) q]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (q + 1)]
      · have hemp : Finset.Icc (q + 1) t = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        positivity
    have hlong1 : (W_long.card : ℝ) ≤ 108 * (4 : ℝ) ^ t * (3 / 4 : ℝ) ^ q := by
      rw [hpart, Nat.cast_sum]
      calc ∑ r ∈ Finset.Icc (q + 1) t, ((W_long.filter (fun w => FreeGroup.norm (evalWord w) = r)).card : ℝ)
          ≤ ∑ r ∈ Finset.Icc (q + 1) t, 27 * (4 : ℝ) ^ t * (3 / 4 : ℝ) ^ r := Finset.sum_le_sum hterm
        _ = 27 * (4 : ℝ) ^ t * ∑ r ∈ Finset.Icc (q + 1) t, (3 / 4 : ℝ) ^ r := by rw [← Finset.mul_sum]
        _ ≤ 27 * (4 : ℝ) ^ t * (4 * (3 / 4 : ℝ) ^ q) := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 108 * (4 : ℝ) ^ t * (3 / 4 : ℝ) ^ q := by ring
    set rem := t % 10
    have ht_eq : t = 10 * q + rem := (Nat.div_add_mod t 10).symm
    have hrem_le : rem ≤ 9 := Nat.lt_succ_iff.mp (Nat.mod_lt t (by norm_num))
    have hbase : (4 : ℝ) ^ 10 * (3 / 4 : ℝ) ≤ (39 / 10 : ℝ) ^ 10 := by norm_num
    have hrem4 : (4 : ℝ) ^ rem ≤ (4 : ℝ) ^ 9 := pow_le_pow_right₀ (by norm_num) hrem_le
    have h39_ge : (1 : ℝ) ≤ (39 / 10 : ℝ) ^ rem := one_le_pow₀ (by norm_num)
    refine le_trans hlong1 ?_
    rw [ht_eq, pow_add, pow_add, pow_mul, pow_mul]
    have h1 : (4 : ℝ) ^ (10 * q) * (3 / 4 : ℝ) ^ q ≤ ((39 / 10 : ℝ) ^ 10) ^ q := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase q
    calc 108 * (((4 : ℝ) ^ 10) ^ q * (4 : ℝ) ^ rem) * (3 / 4 : ℝ) ^ q
        = 108 * (4 : ℝ) ^ rem * ((4 : ℝ) ^ (10 * q) * (3 / 4 : ℝ) ^ q) := by rw [pow_mul]; ring
      _ ≤ 108 * (4 : ℝ) ^ 9 * (((39 / 10 : ℝ) ^ 10) ^ q * 1) := by
          rw [mul_one]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hrem4 (by norm_num)) h1 (by positivity) (by positivity)
      _ ≤ 108 * (4 : ℝ) ^ 9 * (((39 / 10 : ℝ) ^ 10) ^ q * (39 / 10 : ℝ) ^ rem) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h39_ge (by positivity)) (by positivity)
      _ = 108 * (4 : ℝ) ^ 9 * (((39 / 10 : ℝ) ^ 10) ^ q * (39 / 10 : ℝ) ^ rem) := rfl
  unfold wordCountPrimRank
  rw [Set.ncard_eq_toFinset_card']
  change (W.card : ℝ) ≤ _
  rw [hW_split, Nat.cast_add]
  linarith

private theorem tendsto_const_rpow_inv (C : ℝ) (hC : 0 < C) :
    Filter.Tendsto (fun t : ℕ => C ^ ((1 : ℝ) / (t : ℝ))) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun t : ℕ => (1 : ℝ) / (t : ℝ)) Filter.atTop (nhds 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun t : ℕ => Real.exp (Real.log C * ((1 : ℝ) / (t : ℝ))))
      Filter.atTop (nhds (Real.exp (Real.log C * 0))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (h1.const_mul (Real.log C))
  rw [mul_zero, Real.exp_zero] at h2
  exact h2.congr fun t => (Real.rpow_def_of_pos hC _).symm

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have h2 := (h 2 (le_refl 2)).2.2
  have h4 : (2 * ((2 : ℕ) : ℝ) - 2 + 2 / (2 * ((2 : ℕ) : ℝ) - 3)) = 4 := by norm_num
  rw [h4] at h2
  set C : ℝ := 1 + 108 * (4 : ℝ) ^ 9
  have hC : 0 < C := by positivity
  have hupper : ∀ᶠ t : ℕ in Filter.atTop,
      (wordCountPrimRank 2 ⊤ t : ℝ) ^ ((1 : ℝ) / (t : ℝ)) ≤ C ^ ((1 : ℝ) / (t : ℝ)) * (39 / 10 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hb := wordCountPrimRank_2_top_le t
    calc (wordCountPrimRank 2 ⊤ t : ℝ) ^ ((1 : ℝ) / (t : ℝ))
        ≤ (C * (39 / 10 : ℝ) ^ t) ^ ((1 : ℝ) / (t : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hb (by positivity)
      _ = C ^ ((1 : ℝ) / (t : ℝ)) * ((39 / 10 : ℝ) ^ t) ^ ((1 : ℝ) / (t : ℝ)) :=
          Real.mul_rpow (le_of_lt hC) (by positivity)
      _ = C ^ ((1 : ℝ) / (t : ℝ)) * (39 / 10 : ℝ) := by
          congr 1
          rw [← Real.rpow_natCast (39 / 10 : ℝ) t, ← Real.rpow_mul (by norm_num),
              mul_one_div_cancel (ne_of_gt htpos), Real.rpow_one]
  have hlim_rhs : Filter.Tendsto (fun t : ℕ => C ^ ((1 : ℝ) / (t : ℝ)) * (39 / 10 : ℝ))
      Filter.atTop (nhds (39 / 10 : ℝ)) := by
    simpa using (tendsto_const_rpow_inv C hC).mul_const (39 / 10 : ℝ)
  have hle : (4 : ℝ) ≤ 39 / 10 := le_of_tendsto_of_tendsto h2 hlim_rhs hupper
  norm_num at hle

end Audit.A3041
