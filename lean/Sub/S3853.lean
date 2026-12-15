import Mathlib
import Audit.A1640

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3853

open Audit.A1640

-- Catalan(2,1,1) bases via decidable bridge
def tailCap211 (x : Fin 4) : ℕ :=
  (({1, 3} : Finset (Fin 4)).filter (fun y => x ≤ y)).card

def indepDec211 (I : Finset (Fin 4)) : Prop :=
  ∀ x : Fin 4, (I.filter (fun y => x ≤ y)).card ≤ tailCap211 x

def basisDec211 (B : Finset (Fin 4)) : Prop :=
  indepDec211 B ∧ ∀ I : Finset (Fin 4), indepDec211 I → B ⊆ I → I = B

instance : DecidablePred basisDec211 := fun B => by
  unfold basisDec211 indepDec211
  infer_instance

theorem basis211_eq_explicit : ∀ B : Finset (Fin 4),
    isBasis (catalanMatroid 2 1 1) B ↔
      B ∈ ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}} :
        Finset (Finset (Fin 4))) := by
  intro B
  have hdec : ∀ B : Finset (Fin 4),
      basisDec211 B ↔
        B ∈ ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}} :
          Finset (Finset (Fin 4))) := by decide
  exact (Iff.rfl).trans (hdec B)

theorem catalan211_bases_card :
    (basesFinset (catalanMatroid 2 1 1)).card = 5 := by
  have hset : basesFinset (catalanMatroid 2 1 1)
      = ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}} :
        Finset (Finset (Fin 4))) := by
    ext B
    simp only [basesFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact basis211_eq_explicit B
  rw [hset]
  decide

-- Uniform matroid bases
theorem isBasis_uniform_iff {k N : ℕ} (hk : k ≤ N) (B : Finset (Fin N)) :
    isBasis (uniformMatroid k N) B ↔ B.card = k := by
  constructor
  · rintro ⟨hcard, hmax⟩
    by_contra hne
    have hlt : B.card < k := lt_of_le_of_ne hcard hne
    have hcardN : B.card < N := lt_of_lt_of_le hlt hk
    obtain ⟨e, he⟩ : ∃ e : Fin N, e ∉ B := by
      by_contra hall
      push Not at hall
      have hBu : B = Finset.univ := by
        ext x
        simp [hall x]
      rw [hBu, Finset.card_univ, Fintype.card_fin] at hcardN
      exact lt_irrefl _ hcardN
    have hIns : (uniformMatroid k N).indep (insert e B) := by
      show (insert e B).card ≤ k
      rw [Finset.card_insert_of_notMem he]
      omega
    have hEq := hmax (insert e B) hIns (Finset.subset_insert e B)
    exact he (hEq ▸ Finset.mem_insert_self e B)
  · intro hcard
    constructor
    · show B.card ≤ k
      omega
    · intro I hI hsub
      have hcardI : I.card ≤ k := hI
      have hEq : B = I := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact hEq.symm

theorem uniform_bases_card {k N : ℕ} (hk : k ≤ N) :
    (basesFinset (uniformMatroid k N)).card = Nat.choose N k := by
  have hset : basesFinset (uniformMatroid k N)
      = Finset.powersetCard k (Finset.univ : Finset (Fin N)) := by
    ext B
    simp only [basesFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard]
    exact ⟨fun h => ⟨Finset.subset_univ B, (isBasis_uniform_iff hk B).mp h⟩,
      fun h => (isBasis_uniform_iff hk B).mpr h.2⟩
  rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem uniform24_bases_card : (basesFinset (uniformMatroid 2 4)).card = 6 := by
  rw [uniform_bases_card (by norm_num)]
  decide

theorem uniform12_bases_card : (basesFinset (uniformMatroid 1 2)).card = 2 := by
  rw [uniform_bases_card (by norm_num)]
  decide

theorem basisVec_mem_matroidPolytope_iff {N : ℕ} (M : FinMatroid N)
    (B : Finset (Fin N)) :
    basisVec B ∈ matroidPolytope M ↔ isBasis M B := by
  constructor
  · intro hx
    rw [matroidPolytope, mem_convexHull_iff_exists_fintype] at hx
    obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hxsum⟩ := hx
    have hz' : ∀ i, ∃ B' : Finset (Fin N), isBasis M B' ∧ z i = basisVec B' :=
      fun i => hz i
    choose B' hB' hzB' using hz'
    have hcoord : ∀ j : Fin N,
        (∑ i, w i * (basisVec (B' i) j)) = basisVec B j := by
      intro j
      have hj := congrFun hxsum j
      simpa [hzB'] using hj
    obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < w i := by
      by_contra hcon
      push Not at hcon
      have hall : ∀ i, w i = 0 := fun i => le_antisymm (hcon i) (hw₀ i)
      simp [hall] at hw₁
    have hBeq : B' i₀ = B := by
      ext j
      have hj := hcoord j
      by_cases hjB : j ∈ B
      · have hjB' : j ∈ B' i₀ := by
          by_contra hjnot
          have hterm : ∀ i, 0 ≤ w i * (basisVec (B' i) j) := by
            intro i
            apply mul_nonneg (hw₀ i)
            by_cases hji : j ∈ B' i <;> simp [basisVec, hji]
          have hle : ∀ i, w i * (basisVec (B' i) j) ≤ w i := by
            intro i
            have h1 : basisVec (B' i) j ≤ 1 := by
              by_cases hji : j ∈ B' i <;> simp [basisVec, hji]
            calc w i * (basisVec (B' i) j) ≤ w i * 1 :=
                  mul_le_mul_of_nonneg_left h1 (hw₀ i)
              _ = w i := mul_one _
          have heq := (Finset.sum_eq_sum_iff_of_le
            (s := (Finset.univ : Finset ι))
            (f := fun i => w i * (basisVec (B' i) j)) (g := w)
            (fun i _ => hle i)).mp (by rw [hj, hw₁]; simp [basisVec, hjB]) i₀
            (Finset.mem_univ i₀)
          rw [show basisVec (B' i₀) j = 0 by simp [basisVec, hjnot], mul_zero] at heq
          linarith
        exact ⟨fun _ => hjB, fun _ => hjB'⟩
      · have hjB' : j ∉ B' i₀ := by
          intro hjmem
          have hterm : ∀ i, 0 ≤ w i * (basisVec (B' i) j) := by
            intro i
            apply mul_nonneg (hw₀ i)
            by_cases hji : j ∈ B' i <;> simp [basisVec, hji]
          have hzero := (Finset.sum_eq_zero_iff_of_nonneg
            (s := (Finset.univ : Finset ι))
            (f := fun i => w i * (basisVec (B' i) j))
            (fun i _ => hterm i)).mp (by rw [hj]; simp [basisVec, hjB]) i₀
            (Finset.mem_univ i₀)
          rw [show basisVec (B' i₀) j = 1 by simp [basisVec, hjmem], mul_one] at hzero
          linarith
        exact ⟨fun h => absurd h hjB', fun h => absurd h hjB⟩
    rw [← hBeq]
    exact hB' i₀
  · intro hB
    exact subset_convexHull ℝ _ ⟨B, hB, rfl⟩

theorem finset_map_inj {N : ℕ} (σ : Equiv.Perm (Fin N)) {X Y : Finset (Fin N)}
    (h : X.map σ.toEmbedding = Y.map σ.toEmbedding) : X = Y := by
  ext j
  constructor
  · intro hj
    have h1 : σ j ∈ X.map σ.toEmbedding :=
      Finset.mem_map.mpr ⟨j, hj, rfl⟩
    rw [h] at h1
    obtain ⟨a, ha, haj⟩ := Finset.mem_map.mp h1
    have : a = j := σ.injective haj
    exact this ▸ ha
  · intro hj
    have h1 : σ j ∈ Y.map σ.toEmbedding :=
      Finset.mem_map.mpr ⟨j, hj, rfl⟩
    rw [← h] at h1
    obtain ⟨a, ha, haj⟩ := Finset.mem_map.mp h1
    have : a = j := σ.injective haj
    exact this ▸ ha

theorem isBasis_map_transfer {N : ℕ} {Ma Mb : FinMatroid N} (τ : Equiv.Perm (Fin N))
    (h : ∀ I : Finset (Fin N), Ma.indep I ↔ Mb.indep (I.map τ.toEmbedding))
    {B : Finset (Fin N)} (hB : isBasis Mb (B.map τ.toEmbedding)) :
    isBasis Ma B := by
  constructor
  · exact (h B).mpr hB.1
  · intro I hI hsub
    have hImap : Mb.indep (I.map τ.toEmbedding) := (h I).mp hI
    have hsubmap : B.map τ.toEmbedding ⊆ I.map τ.toEmbedding :=
      Finset.map_subset_map.mpr hsub
    have heq := hB.2 _ hImap hsubmap
    exact finset_map_inj τ heq

theorem isBasis_map_iff {N : ℕ} {M1 M2 : FinMatroid N} (σ : Equiv.Perm (Fin N))
    (hiso : ∀ I : Finset (Fin N), M1.indep I ↔ M2.indep (I.map σ.toEmbedding))
    (B : Finset (Fin N)) :
    isBasis M2 (B.map σ.toEmbedding) ↔ isBasis M1 B := by
  constructor
  · intro hB
    exact isBasis_map_transfer σ hiso hB
  · intro hB
    have hiso' : ∀ J : Finset (Fin N),
        M2.indep J ↔ M1.indep (J.map σ.symm.toEmbedding) := by
      intro J
      have hJ := hiso (J.map σ.symm.toEmbedding)
      have hmap : (J.map σ.symm.toEmbedding).map σ.toEmbedding = J := by
        rw [Finset.map_map]
        simp
      rw [hmap] at hJ
      exact hJ.symm
    have hres := isBasis_map_transfer σ.symm hiso'
      (B := B.map σ.toEmbedding) (by
        have hmap : (B.map σ.toEmbedding).map σ.symm.toEmbedding = B := by
          rw [Finset.map_map]
          simp
        rw [hmap]
        exact hB)
    exact hres

theorem basesFinset_card_eq_of_iso {N : ℕ} {M1 M2 : FinMatroid N}
    (h : matroidIso M1 M2) :
    (basesFinset M1).card = (basesFinset M2).card := by
  obtain ⟨σ, hiso⟩ := h
  have hiso' : ∀ J : Finset (Fin N),
      M2.indep J ↔ M1.indep (J.map σ.symm.toEmbedding) := by
    intro J
    have hJ := hiso (J.map σ.symm.toEmbedding)
    have hmap : (J.map σ.symm.toEmbedding).map σ.toEmbedding = J := by
      rw [Finset.map_map]
      simp
    rw [hmap] at hJ
    exact hJ.symm
  refine Finset.card_bij (fun B _ => B.map σ.toEmbedding) ?_ ?_ ?_
  · intro B hB
    simp only [basesFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
    exact (isBasis_map_iff σ hiso B).mpr hB
  · intro B1 _ B2 _ heq
    exact finset_map_inj σ heq
  · intro B2 hB2
    simp only [basesFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hB2
    refine ⟨B2.map σ.symm.toEmbedding, ?_, ?_⟩
    · simp only [basesFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmap : (B2.map σ.symm.toEmbedding).map σ.toEmbedding = B2 := by
        rw [Finset.map_map]
        simp
      apply (isBasis_map_iff σ hiso _).mp
      rw [hmap]
      exact hB2
    · rw [Finset.map_map]
      simp

theorem valuative_two_basesCard :
    isValuativeInvariant
      (fun {N : ℕ} (M : FinMatroid N) => (2 : ℚ) * ((basesFinset M).card : ℚ)) := by
  constructor
  · intro N M1 M2 hIso
    simp only []
    rw [basesFinset_card_eq_of_iso hIso]
  · intro k N m Ms cs _hk hrel
    classical
    have hcard : ∀ i, ((basesFinset (Ms i)).card : ℚ)
        = ∑ B ∈ (Finset.univ : Finset (Finset (Fin N))),
          (if isBasis (Ms i) B then (1 : ℚ) else 0) := by
      intro i
      classical
      rw [Finset.sum_boole]
      simp [basesFinset]
    have hzeroB : ∀ B : Finset (Fin N),
        ∑ i, cs i • (if isBasis (Ms i) B then (1 : ℚ) else 0) = 0 := by
      intro B
      have hR := hrel (basisVec B)
      have hcast : (((∑ i, cs i • (if isBasis (Ms i) B then (1 : ℚ) else 0) : ℚ)) : ℝ)
          = ∑ i, (cs i : ℝ) * matroidIndicator (Ms i) (basisVec B) := by
        push_cast
        apply Finset.sum_congr rfl
        intro i _
        by_cases hB : isBasis (Ms i) B <;>
          simp [hB, matroidIndicator, setIndicator,
            basisVec_mem_matroidPolytope_iff, zsmul_eq_mul]
      have h0 : (((∑ i, cs i • (if isBasis (Ms i) B then (1 : ℚ) else 0) : ℚ)) : ℝ) = 0 := by
        rw [hcast]; exact hR
      exact_mod_cast h0
    calc ∑ i, cs i • ((2 : ℚ) * ((basesFinset (Ms i)).card : ℚ))
        = 2 * ∑ i, cs i • ((basesFinset (Ms i)).card : ℚ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp [zsmul_eq_mul]
          ring
      _ = 2 * ∑ i, cs i • (∑ B ∈ (Finset.univ : Finset (Finset (Fin N))),
            (if isBasis (Ms i) B then (1 : ℚ) else 0)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [hcard i]
      _ = 2 * ∑ B ∈ (Finset.univ : Finset (Finset (Fin N))),
            ∑ i, cs i • (if isBasis (Ms i) B then (1 : ℚ) else 0) := by
          congr 1
          simp_rw [Finset.smul_sum]
          exact Finset.sum_comm
      _ = 0 := by
          have hz : (∑ B ∈ (Finset.univ : Finset (Finset (Fin N))),
              ∑ i, cs i • (if isBasis (Ms i) B then (1 : ℚ) else 0)) = 0 :=
            Finset.sum_eq_zero (fun B _ => hzeroB B)
          rw [hz]
          norm_num

def part2 : Nat.Partition 2 :=
  ⟨{2}, by
    intro a ha
    rw [Multiset.mem_singleton] at ha
    omega, by simp⟩

def part11 : Nat.Partition 2 :=
  ⟨{1, 1}, by
    intro a ha
    have ha1 : a = 1 := by simpa using ha
    omega, by simp⟩

theorem univ_partition_two :
    (Finset.univ : Finset (Nat.Partition 2)) = {part2, part11} := by
  ext lam
  simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
  have hpos : ∀ a ∈ lam.parts, 0 < a := fun a ha => lam.parts_pos ha
  have hsum := lam.parts_sum
  have hcard_le_aux : ∀ s : Multiset ℕ, (∀ a ∈ s, 1 ≤ a) → s.card ≤ s.sum := by
    intro s
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      intro hs
      have ha : 1 ≤ a := hs a (by simp)
      have hs' : ∀ b ∈ s, 1 ≤ b := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
      have := ih hs'
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  have hcard_le : lam.parts.card ≤ 2 := by
    have h1 := hcard_le_aux lam.parts (fun a ha => hpos a ha)
    omega
  have hcard_pos : 0 < lam.parts.card := by
    by_contra hcon
    have h0 : lam.parts.card = 0 := Nat.eq_zero_of_not_pos hcon
    rw [Multiset.card_eq_zero] at h0
    rw [h0] at hsum
    simp only [Multiset.sum_zero] at hsum
    omega
  rcases (show lam.parts.card = 1 ∨ lam.parts.card = 2 by omega) with hc | hc
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc
    have ha2 : a = 2 := by
      rw [ha] at hsum
      simpa using hsum
    left
    apply Nat.Partition.ext_iff.mpr
    show lam.parts = part2.parts
    rw [ha, ha2]
    rfl
  · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc
    have hpa : 1 ≤ a := hpos a (by rw [hab]; simp)
    have hpb : 1 ≤ b := hpos b (by rw [hab]; simp)
    have habsum : a + b = 2 := by
      rw [hab] at hsum
      simpa using hsum
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    right
    apply Nat.Partition.ext_iff.mpr
    show lam.parts = part11.parts
    rw [hab, ha1, hb1]
    rfl

theorem zLambda_part2 : zLambda part2 = 2 := by decide

theorem zLambda_part11 : zLambda part11 = 2 := by decide

theorem part2_ne_part11 : part2 ≠ part11 := by
  intro hcon
  have hcard := congrArg (fun p : Nat.Partition 2 => p.parts.card) hcon
  simp [part2, part11] at hcard

theorem refute_claim_2 : ¬ Audit.A1640.claim_2 := by
  intro h
  have h1 := h (fun {N : ℕ} (M : FinMatroid N) => (2 : ℚ) * ((basesFinset M).card : ℚ))
    valuative_two_basesCard 2 1 1 (by norm_num) (by norm_num) (by norm_num)
  have hU24 : (basesFinset (uniformMatroid (2 * 1) (2 * (1 + 1)))).card = 6 :=
    uniform24_bases_card
  have hU12 : (basesFinset (uniformMatroid 1 (1 * (1 + 1)))).card = 2 :=
    uniform12_bases_card
  rw [univ_partition_two,
    Finset.sum_insert (by simp [part2_ne_part11]), Finset.sum_singleton] at h1
  rw [zLambda_part2, zLambda_part11] at h1
  simp only [part2, part11,
    catalan211_bases_card, hU24, Algebra.algebraMap_self, RingHom.id_apply,
    Multiset.map_singleton, Multiset.prod_singleton] at h1
  simp [hU12] at h1
  norm_num at h1

end Sub.S3853
