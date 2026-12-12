import Mathlib
import Audit.A1640
import Audit.A1640s1

set_option autoImplicit false

namespace Sub.S1640s1

open Audit.A1640

def candidateExMatroid : FinMatroid 4 :=
  directSumUniformList [(1, 1), (1, 3)]

noncomputable def candidateConstVec : Fin 4 → ℝ :=
  fun _ => (1 / 2 : ℝ)

def exIndepPred (I : Finset (Fin 4)) : Prop :=
  (Finset.univ.filter (fun i : Fin 1 => Fin.castAdd (3 + 0) i ∈ I)).card ≤ 1 ∧
  ((Finset.univ.filter (fun i : Fin 3 => Fin.castAdd 0 i ∈
    Finset.univ.filter (fun j : Fin (3 + 0) => Fin.natAdd 1 j ∈ I))).card ≤ 1 ∧ True)

def catIndepPred (I : Finset (Fin 4)) : Prop :=
  ∀ x : Fin 4, (I.filter (fun y => x ≤ y)).card ≤
    ((Finset.univ.filter (fun i : Fin 4 => i.1 % 2 = 1)).filter (fun y => x ≤ y)).card

lemma candidateExBasisCardMem : ∀ B : Finset (Fin 4),
    isBasis candidateExMatroid B → B.card = 2 ∧ (0 : Fin 4) ∈ B := by
  show ∀ B : Finset (Fin 4),
    (exIndepPred B ∧ ∀ I : Finset (Fin 4), exIndepPred I → B ⊆ I → I = B) →
    B.card = 2 ∧ (0 : Fin 4) ∈ B
  simp only [exIndepPred]
  decide

lemma candidateExBasis01 :
    isBasis candidateExMatroid ({(0 : Fin 4), (1 : Fin 4)} : Finset (Fin 4)) := by
  show exIndepPred ({(0 : Fin 4), (1 : Fin 4)} : Finset (Fin 4)) ∧
    ∀ I : Finset (Fin 4), exIndepPred I →
      ({(0 : Fin 4), (1 : Fin 4)} : Finset (Fin 4)) ⊆ I →
      I = ({(0 : Fin 4), (1 : Fin 4)} : Finset (Fin 4))
  simp only [exIndepPred]
  decide

lemma candidateExRank : matroidRank candidateExMatroid = 2 := by
  unfold matroidRank matroidRankFun
  apply le_antisymm
  · apply Finset.sup_le
    intro B hB
    have hbasis : isBasis candidateExMatroid B := by
      simpa [basesFinset] using hB
    have hcard := (candidateExBasisCardMem B hbasis).1
    have hcap : (Finset.univ ∩ B).card = 2 := by
      rw [Finset.univ_inter, hcard]
    exact hcap.le
  · have hmem : ({(0 : Fin 4), (1 : Fin 4)} : Finset (Fin 4)) ∈
        basesFinset candidateExMatroid := by
      simp [basesFinset, candidateExBasis01]
    have hle := Finset.le_sup
      (f := fun B : Finset (Fin 4) => (Finset.univ ∩ B).card) hmem
    have hcard01 : (Finset.univ ∩ ({(0 : Fin 4), (1 : Fin 4)} : Finset (Fin 4))).card = 2 := by
      rw [Finset.univ_inter]
      rw [Finset.card_insert_of_notMem (by decide : (0 : Fin 4) ∉ ({(1 : Fin 4)} : Finset (Fin 4)))]
      rw [Finset.card_singleton]
    rw [hcard01] at hle
    exact hle

lemma candidateExDirectSum : isDirectSumOfUniform candidateExMatroid := by
  unfold isDirectSumOfUniform
  refine ⟨[(1, 1), (1, 3)], rfl, ?_, ?_⟩
  · intro p hp
    have hp' : p = (1, 1) ∨ p = (1, 3) := by simpa using hp
    rcases hp' with rfl | rfl <;> norm_num
  · unfold matroidIso
    refine ⟨1, fun I => ?_⟩
    have hmap : I.map (1 : Equiv.Perm (Fin 4)).toEmbedding = I := by
      ext j
      simp only [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hj
        exact ⟨j, hj, rfl⟩
    rw [hmap]
    exact Iff.rfl

lemma candidateCatBasis02 :
    isBasis (catalanMatroidStd 2) ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) := by
  show catIndepPred ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) ∧
    ∀ I : Finset (Fin 4), catIndepPred I →
      ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) ⊆ I →
      I = ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4))
  simp only [catIndepPred]
  decide

lemma candidateCatBasis13 :
    isBasis (catalanMatroidStd 2) ({(1 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)) := by
  show catIndepPred ({(1 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)) ∧
    ∀ I : Finset (Fin 4), catIndepPred I →
      ({(1 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)) ⊆ I →
      I = ({(1 : Fin 4), (3 : Fin 4)} : Finset (Fin 4))
  simp only [catIndepPred]
  decide

lemma indicator_le_one {N : ℕ} (M : FinMatroid N) (x : Fin N → ℝ) :
    matroidIndicator M x ≤ 1 := by
  unfold matroidIndicator setIndicator
  split_ifs <;> norm_num

lemma indicator_eq_one_of_mem {N : ℕ} {M : FinMatroid N} {x : Fin N → ℝ}
    (hx : x ∈ matroidPolytope M) : matroidIndicator M x = 1 := by
  simp [matroidIndicator, setIndicator, hx]

lemma indicator_eq_zero_of_not_mem {N : ℕ} {M : FinMatroid N} {x : Fin N → ℝ}
    (hx : x ∉ matroidPolytope M) : matroidIndicator M x = 0 := by
  simp [matroidIndicator, setIndicator, hx]

lemma sumConstPerm4 : (∑ _σ : Equiv.Perm (Fin 4), (1 : ℝ)) = 24 := by
  norm_num [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

lemma sym_le_one (M : FinMatroid 4) (x : Fin 4 → ℝ) :
    symMatroidIndicator M x ≤ 1 := by
  have hterm : ∀ σ : Equiv.Perm (Fin 4), matroidIndicator M (x ∘ σ) ≤ 1 :=
    fun σ => indicator_le_one M (x ∘ σ)
  have hsum : (∑ σ : Equiv.Perm (Fin 4), matroidIndicator M (x ∘ σ)) ≤ 24 := by
    calc (∑ σ : Equiv.Perm (Fin 4), matroidIndicator M (x ∘ σ))
        ≤ ∑ _σ : Equiv.Perm (Fin 4), (1 : ℝ) :=
          Finset.sum_le_sum fun σ _ => hterm σ
      _ = 24 := sumConstPerm4
  unfold symMatroidIndicator
  calc (1 / (Nat.factorial 4 : ℝ)) *
        ∑ σ : Equiv.Perm (Fin 4), matroidIndicator M (x ∘ σ)
      ≤ (1 / (Nat.factorial 4 : ℝ)) * 24 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by norm_num [Nat.factorial]

lemma candidateConstMemCat :
    candidateConstVec ∈ matroidPolytope (catalanMatroidStd 2) := by
  have hgen1 : basisVec ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) ∈
      {x : Fin 4 → ℝ | ∃ B : Finset (Fin 4),
        isBasis (catalanMatroidStd 2) B ∧ x = basisVec B} :=
    ⟨{(0 : Fin 4), (2 : Fin 4)}, candidateCatBasis02, rfl⟩
  have hgen2 : basisVec ({(1 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)) ∈
      {x : Fin 4 → ℝ | ∃ B : Finset (Fin 4),
        isBasis (catalanMatroidStd 2) B ∧ x = basisVec B} :=
    ⟨{(1 : Fin 4), (3 : Fin 4)}, candidateCatBasis13, rfl⟩
  have hmem1 : basisVec ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) ∈
      matroidPolytope (catalanMatroidStd 2) :=
    subset_convexHull ℝ _ hgen1
  have hmem2 : basisVec ({(1 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)) ∈
      matroidPolytope (catalanMatroidStd 2) :=
    subset_convexHull ℝ _ hgen2
  have hcombo : (1 / 2 : ℝ) • basisVec ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) +
        (1 / 2 : ℝ) • basisVec ({(1 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)) ∈
      matroidPolytope (catalanMatroidStd 2) :=
    (convex_convexHull ℝ _) hmem1 hmem2 (by norm_num) (by norm_num) (by norm_num)
  have hall : ∀ j : Fin 4,
      (j ∈ ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) ∧
        j ∉ ({(1 : Fin 4), (3 : Fin 4)} : Finset (Fin 4))) ∨
      (j ∈ ({(1 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)) ∧
        j ∉ ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4))) := by
    decide
  have heq : (1 / 2 : ℝ) • basisVec ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) +
        (1 / 2 : ℝ) • basisVec ({(1 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)) =
      candidateConstVec := by
    funext i
    rcases hall i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec, if_pos h1, if_neg h2,
        candidateConstVec, mul_one, mul_zero, add_zero, zero_add]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec, if_neg h2, if_pos h1,
        candidateConstVec, mul_one, mul_zero, add_zero, zero_add]
  rw [heq] at hcombo
  exact hcombo

lemma candidateConstNotMemEx :
    candidateConstVec ∉ matroidPolytope candidateExMatroid := by
  intro hc
  have hsub : matroidPolytope candidateExMatroid ⊆
      {x : Fin 4 → ℝ | x (0 : Fin 4) = 1} := by
    unfold matroidPolytope
    apply convexHull_min
    · intro x hx
      obtain ⟨B, hB, rfl⟩ := hx
      have h0 := (candidateExBasisCardMem B hB).2
      show basisVec B (0 : Fin 4) = 1
      simp [basisVec, h0]
    · intro x hx y hy a b ha hb hab
      have hx' : x (0 : Fin 4) = 1 := hx
      have hy' : y (0 : Fin 4) = 1 := hy
      show (a • x + b • y) (0 : Fin 4) = 1
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx', hy', hab]
  have h1 : candidateConstVec (0 : Fin 4) = 1 := hsub hc
  have hve : candidateConstVec (0 : Fin 4) = (1 / 2 : ℝ) := rfl
  rw [hve] at h1
  norm_num at h1

lemma candidateSymCatConst :
    symMatroidIndicator (catalanMatroidStd 2) candidateConstVec = 1 := by
  have hcomp : ∀ σ : Equiv.Perm (Fin 4), candidateConstVec ∘ σ = candidateConstVec :=
    fun σ => funext fun _ => rfl
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      matroidIndicator (catalanMatroidStd 2) (candidateConstVec ∘ σ) = 1 := by
    intro σ
    apply indicator_eq_one_of_mem
    rw [hcomp σ]
    exact candidateConstMemCat
  have hsum : (∑ σ : Equiv.Perm (Fin 4),
      matroidIndicator (catalanMatroidStd 2) (candidateConstVec ∘ σ)) = 24 := by
    calc (∑ σ : Equiv.Perm (Fin 4),
          matroidIndicator (catalanMatroidStd 2) (candidateConstVec ∘ σ))
        = ∑ _σ : Equiv.Perm (Fin 4), (1 : ℝ) :=
          Finset.sum_congr rfl fun σ _ => hterm σ
      _ = 24 := sumConstPerm4
  unfold symMatroidIndicator
  rw [hsum]
  norm_num [Nat.factorial]

lemma candidateSymExConst :
    symMatroidIndicator candidateExMatroid candidateConstVec = 0 := by
  have hcomp : ∀ σ : Equiv.Perm (Fin 4), candidateConstVec ∘ σ = candidateConstVec :=
    fun σ => funext fun _ => rfl
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      matroidIndicator candidateExMatroid (candidateConstVec ∘ σ) = 0 := by
    intro σ
    apply indicator_eq_zero_of_not_mem
    rw [hcomp σ]
    exact candidateConstNotMemEx
  have hsum : (∑ σ : Equiv.Perm (Fin 4),
      matroidIndicator candidateExMatroid (candidateConstVec ∘ σ)) = 0 := by
    calc (∑ σ : Equiv.Perm (Fin 4),
          matroidIndicator candidateExMatroid (candidateConstVec ∘ σ))
        = ∑ _σ : Equiv.Perm (Fin 4), (0 : ℝ) :=
          Finset.sum_congr rfl fun σ _ => hterm σ
      _ = 0 := by simp
  unfold symMatroidIndicator
  rw [hsum]
  simp

lemma notClaimA : ¬ Audit.A1640.claim_1 := by
  intro hA
  have h2 := hA 2 le_rfl
  have hrel := h2.2
  unfold isRelInterior at hrel
  obtain ⟨-, hseg⟩ := hrel
  have hfCmem : symMatroidIndicator candidateExMatroid ∈
      convexHull ℝ {f : (Fin 4 → ℝ) → ℝ | ∃ M : FinMatroid 4,
        matroidRank M = 2 ∧ isDirectSumOfUniform M ∧ f = symMatroidIndicator M} :=
    subset_convexHull ℝ _
      ⟨candidateExMatroid, candidateExRank, candidateExDirectSum, rfl⟩
  have hPsub : convexHull ℝ {f : (Fin 4 → ℝ) → ℝ | ∃ M : FinMatroid 4,
        matroidRank M = 2 ∧ isDirectSumOfUniform M ∧ f = symMatroidIndicator M} ⊆
      {f : (Fin 4 → ℝ) → ℝ | f candidateConstVec ≤ 1} := by
    apply convexHull_min
    · intro f hf
      obtain ⟨M, -, -, rfl⟩ := hf
      exact sym_le_one M candidateConstVec
    · intro x hx y hy a b ha hb hab
      have hx' : x candidateConstVec ≤ 1 := hx
      have hy' : y candidateConstVec ≤ 1 := hy
      show (a • x + b • y) candidateConstVec ≤ 1
      have hev : (a • x + b • y) candidateConstVec =
          a * x candidateConstVec + b * y candidateConstVec := by
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hev]
      calc a * x candidateConstVec + b * y candidateConstVec
          ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hx' ha)
              (mul_le_mul_of_nonneg_left hy' hb)
        _ = 1 := by rw [mul_one, mul_one, hab]
  obtain ⟨z, hz, θ, hθpos, hθlt, hxeq⟩ := hseg _ hfCmem
  have hzle : z candidateConstVec ≤ 1 := hPsub hz
  have hθz : θ * z candidateConstVec ≤ θ := by
    calc θ * z candidateConstVec ≤ θ * 1 :=
          mul_le_mul_of_nonneg_left hzle hθpos.le
      _ = θ := mul_one θ
  have hEval := congrFun hxeq candidateConstVec
  have eCat : symMatroidIndicator (catalanMatroidStd 2) candidateConstVec = 1 :=
    candidateSymCatConst
  have eEx : symMatroidIndicator candidateExMatroid candidateConstVec = 0 :=
    candidateSymExConst
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hEval
  rw [eCat, eEx] at hEval
  simp only [mul_zero, zero_add] at hEval
  linarith

lemma notClaimS : ¬ Audit.A1640s1.claim_1 := by
  intro hS
  have hspec := hS 0
    (fun _ => (0 : Audit.A1640s1.SchubertIndex 0 (2 * 0) → ℝ))
    (convexHull ℝ (Set.range
      (fun _ : Audit.A1640s1.RankMatroid 0 (2 * 0) =>
        (0 : Audit.A1640s1.SchubertIndex 0 (2 * 0) → ℝ)))) rfl
    (fun M M' _ => rfl)
  obtain ⟨hnot, -⟩ := hspec
  apply hnot
  have hΩsub : convexHull ℝ (Set.range
        (fun _ : Audit.A1640s1.RankMatroid 0 (2 * 0) =>
          (0 : Audit.A1640s1.SchubertIndex 0 (2 * 0) → ℝ))) ⊆
        {(0 : Audit.A1640s1.SchubertIndex 0 (2 * 0) → ℝ)} := by
    apply convexHull_min
    · intro f hf
      obtain ⟨M, rfl⟩ := hf
      simp
    · exact convex_singleton 0
  have hmem : (0 : Audit.A1640s1.SchubertIndex 0 (2 * 0) → ℝ) ∈
      convexHull ℝ (Set.range
        (fun _ : Audit.A1640s1.RankMatroid 0 (2 * 0) =>
          (0 : Audit.A1640s1.SchubertIndex 0 (2 * 0) → ℝ))) :=
    subset_convexHull ℝ _ ⟨Audit.A1640s1.catalanClass 0, rfl⟩
  refine ⟨hmem, ?_⟩
  intro y hy z hz _
  have hy0 : y = 0 := hΩsub hy
  exact hy0

theorem solution : Audit.A1640.claim_1 ↔ Audit.A1640s1.claim_1 := by
  constructor
  · intro h
    exact (notClaimA h).elim
  · intro h
    exact (notClaimS h).elim

end Sub.S1640s1
