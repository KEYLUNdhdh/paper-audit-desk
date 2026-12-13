import Mathlib
import Audit.A2567
import Audit.A2567s3

set_option autoImplicit false

namespace Sub.S2567s3

lemma rep_ne_aux (A : List ℕ) (hpos : ∀ a ∈ A, 0 < a) (n : ℕ) :
    Audit.A2567.repCount2204 A n ≠ 0 ↔ ∃ c : Fin A.length → ℕ, ∑ j : Fin A.length, A.get j * c j = n := by
  induction A generalizing n with
  | nil =>
    simp only [Audit.A2567.repCount2204, List.length_nil]
    constructor
    · intro h
      split_ifs at h with hn0
      · exact ⟨fun j => Fin.elim0 j, by simp [hn0]⟩
      · exact absurd rfl h
    · rintro ⟨_, hc⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hc
      simp [← hc]
  | cons a as ih =>
    have ha : 0 < a := hpos a List.mem_cons_self
    have has : ∀ x ∈ as, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem a hx)
    simp only [Audit.A2567.repCount2204, Nat.ne_of_gt ha, ↓reduceIte, ne_eq, Finset.sum_eq_zero_iff,
      Finset.mem_range, not_forall]
    constructor
    · rintro ⟨k, hk, hrec⟩
      obtain ⟨c, hc⟩ := (ih has (n - a * k)).mp hrec
      refine ⟨Fin.cases k c, ?_⟩
      simp only [List.length_cons] at hc ⊢
      rw [Fin.sum_univ_succ]
      have hkn : a * k ≤ n := by
        by_contra hlt
        have h1 : n < a * k := Nat.lt_of_not_le hlt
        have h2 : n / a < k := Nat.div_lt_of_lt_mul h1
        exact absurd h2 (not_lt.mpr (Nat.le_of_lt_succ hk))
      simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ, Fin.cases_zero, Fin.cases_succ]
      simp only [List.get_eq_getElem] at hc
      omega
    · rintro ⟨c, hc⟩
      simp only [List.length_cons] at c hc
      rw [Fin.sum_univ_succ] at hc
      simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ] at hc
      refine ⟨c 0, ?_, (ih has (n - a * c 0)).mpr ⟨fun j => c j.succ, ?_⟩⟩
      · have hle : a * c 0 ≤ n := le_trans (Nat.le_add_right _ _) (le_of_eq hc)
        have := Nat.div_le_div_right hle (c := a)
        rw [Nat.mul_div_cancel_left _ ha] at this
        omega
      · simp only [List.get_eq_getElem]; omega

def invD2 (a d i : ℕ) : ℕ :=
  (i * (Nat.gcdA d a % (a : ℤ)).toNat) % a

lemma invD2_mul_d {a d : ℕ} (ha : 0 < a) (hgcd : Nat.gcd a d = 1) (i : ℕ) (hi : i < a) :
    (invD2 a d i * d) % a = i := by
  have haZ : (0 : ℤ) < a := by exact_mod_cast ha
  have hu_nn : 0 ≤ Nat.gcdA d a % (a : ℤ) := Int.emod_nonneg _ (ne_of_gt haZ)
  have hgab := Nat.gcd_eq_gcd_ab d a
  rw [Nat.gcd_comm, hgcd] at hgab
  have hcongr : ((d : ℤ) * (Nat.gcdA d a % (a : ℤ))) % (a : ℤ) = (1 : ℤ) % (a : ℤ) := by
    have h1 : ((d : ℤ) * Nat.gcdA d a + (a : ℤ) * Nat.gcdB d a) % (a : ℤ) = (1 : ℤ) % (a : ℤ) := by
      rw [← hgab]
      simp
    rw [Int.add_mul_emod_self_left] at h1
    rw [← h1, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have hZ : (((invD2 a d i * d) % a : ℕ) : ℤ) = (i : ℤ) := by
    unfold invD2
    push_cast
    rw [Int.toNat_of_nonneg hu_nn]
    calc (((i : ℤ) * (Nat.gcdA d a % (a : ℤ)) % (a : ℤ)) * (d : ℤ)) % (a : ℤ)
        = (((i : ℤ) * (Nat.gcdA d a % (a : ℤ))) * (d : ℤ)) % (a : ℤ) := by
          simp only [Int.mul_emod, Int.emod_emod]
      _ = ((i : ℤ) * ((d : ℤ) * (Nat.gcdA d a % (a : ℤ)))) % (a : ℤ) := by ring_nf
      _ = ((i : ℤ) * (((d : ℤ) * (Nat.gcdA d a % (a : ℤ))) % (a : ℤ))) % (a : ℤ) := by
          simp only [Int.mul_emod, Int.emod_emod]
      _ = ((i : ℤ) * ((1 : ℤ) % (a : ℤ))) % (a : ℤ) := by rw [hcongr]
      _ = ((i : ℤ) * 1) % (a : ℤ) := by
          simp only [Int.mul_emod, Int.emod_emod]
      _ = (i : ℤ) % (a : ℤ) := by ring_nf
      _ = (i : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi)
  exact_mod_cast hZ

lemma nr_eq_aux {a d k : ℕ} (ha : 0 < a) :
    Audit.A2567.nrSet (Audit.A2567.arithSeq a d k) = Audit.A2567s3.NRset a d k := by
  have hpos : ∀ x ∈ Audit.A2567.arithSeq a d k, 0 < x := by
    intro x hx
    simp only [Audit.A2567.arithSeq, List.mem_map, List.mem_range] at hx
    obtain ⟨i, _, rfl⟩ := hx
    omega
  have hlen : (Audit.A2567.arithSeq a d k).length = k := by simp [Audit.A2567.arithSeq]
  have hget : ∀ j : Fin (Audit.A2567.arithSeq a d k).length,
      (Audit.A2567.arithSeq a d k).get j = a + j.val * d := by
    intro j
    rw [List.get_eq_getElem]
    simp only [Audit.A2567.arithSeq, List.getElem_map, List.getElem_range]
  have hrep_iff : ∀ n : ℕ,
      Audit.A2567.repCount2204 (Audit.A2567.arithSeq a d k) n ≠ 0 ↔
        ∃ c : Fin k → ℕ, ∑ j : Fin k, c j * (a + j.val * d) = n := by
    intro n
    constructor
    · intro hne
      obtain ⟨cL, hcL⟩ := (rep_ne_aux _ hpos n).mp hne
      refine ⟨fun j => cL (finCongr hlen.symm j), ?_⟩
      show (∑ j : Fin k, cL (finCongr hlen.symm j) * (a + j.val * d)) = n
      have hsum : (∑ j : Fin k, cL (finCongr hlen.symm j) * (a + j.val * d)) =
          ∑ j : Fin (Audit.A2567.arithSeq a d k).length, (Audit.A2567.arithSeq a d k).get j * cL j := by
        refine Fintype.sum_equiv (finCongr hlen.symm) _ _ ?_
        intro j
        show cL (finCongr hlen.symm j) * (a + j.val * d) =
          (Audit.A2567.arithSeq a d k).get (finCongr hlen.symm j) * cL (finCongr hlen.symm j)
        have hv : (finCongr hlen.symm j).val = j.val := by simp [finCongr_apply]
        rw [hget (finCongr hlen.symm j), hv]
        ring
      rw [hsum, hcL]
    · rintro ⟨c, hc⟩
      apply (rep_ne_aux _ hpos n).mpr
      refine ⟨fun j => c (finCongr hlen j), ?_⟩
      show (∑ j : Fin (Audit.A2567.arithSeq a d k).length,
          (Audit.A2567.arithSeq a d k).get j * c (finCongr hlen j)) = n
      have hsum : (∑ j : Fin (Audit.A2567.arithSeq a d k).length,
            (Audit.A2567.arithSeq a d k).get j * c (finCongr hlen j)) =
          ∑ j : Fin k, c j * (a + j.val * d) := by
        refine Fintype.sum_equiv (finCongr hlen) _ _ ?_
        intro j
        show (Audit.A2567.arithSeq a d k).get j * c (finCongr hlen j) =
          c (finCongr hlen j) * (a + (finCongr hlen j).val * d)
        have hv : (finCongr hlen j).val = j.val := by simp [finCongr_apply]
        rw [hget j, hv]
        ring
      rw [hsum, hc]
  ext n
  simp only [Audit.A2567.nrSet, Audit.A2567s3.NRset, Set.mem_setOf_eq]
  constructor
  · intro hn
    obtain ⟨hnpos, hrep0⟩ := hn
    refine ⟨hnpos, ?_⟩
    intro hex
    exact (hrep_iff n).mpr hex hrep0
  · intro hn
    obtain ⟨hnpos, hnot⟩ := hn
    refine ⟨hnpos, ?_⟩
    by_contra hne
    exact hnot ((hrep_iff n).mp hne)

lemma nr_finite_aux {a d k : ℕ} (ha : 0 < a) (hd : 0 < d) (hgcd : Nat.gcd a d = 1) (hk : 2 ≤ k) :
    (Audit.A2567s3.NRset a d k).Finite := by
  refine Set.Finite.subset (Set.finite_Iio (a * (a + d))) ?_
  intro n hn
  have hn2 : 0 < n ∧ ¬ ∃ c : Fin k → ℕ, ∑ j, c j * (a + (j : ℕ) * d) = n := hn
  obtain ⟨hnpos, hnot⟩ := hn2
  simp only [Set.mem_Iio]
  by_contra hge
  push_neg at hge
  have hvlt : invD2 a d (n % a) < a := by
    unfold invD2
    exact Nat.mod_lt _ ha
  have hmod : (invD2 a d (n % a) * d) % a = n % a :=
    invD2_mul_d ha hgcd (n % a) (Nat.mod_lt n ha)
  have hXmod : (invD2 a d (n % a) * (a + d)) % a = n % a := by
    have hXeq : invD2 a d (n % a) * (a + d) =
        invD2 a d (n % a) * d + invD2 a d (n % a) * a := by ring
    rw [hXeq, Nat.add_mul_mod_self_right]
    exact hmod
  have hXle : invD2 a d (n % a) * (a + d) ≤ n :=
    le_trans (Nat.mul_le_mul hvlt.le le_rfl) hge
  have hdivle : (invD2 a d (n % a) * (a + d)) / a ≤ n / a :=
    Nat.div_le_div_right hXle
  have hmain : (n / a - (invD2 a d (n % a) * (a + d)) / a) * a +
      invD2 a d (n % a) * (a + d) = n := by
    have hn1 : a * (n / a) + n % a = n := Nat.div_add_mod n a
    have hX1 : a * ((invD2 a d (n % a) * (a + d)) / a) +
        (invD2 a d (n % a) * (a + d)) % a = invD2 a d (n % a) * (a + d) :=
      Nat.div_add_mod _ a
    rw [hXmod] at hX1
    have hsub : (n / a - (invD2 a d (n % a) * (a + d)) / a) * a =
        a * (n / a) - a * ((invD2 a d (n % a) * (a + d)) / a) := by
      rw [Nat.sub_mul, mul_comm (n / a) a, mul_comm ((invD2 a d (n % a) * (a + d)) / a) a]
    omega
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by
    intro hcon
    have hv := congrArg Fin.val hcon
    have e0 : i0.val = 0 := rfl
    have e1 : i1.val = 1 := rfl
    omega
  have h10 : i1 ≠ i0 := fun hcon => hne01 hcon.symm
  apply hnot
  refine ⟨fun j => if j = i0 then n / a - (invD2 a d (n % a) * (a + d)) / a
    else if j = i1 then invD2 a d (n % a) else 0, ?_⟩
  show (∑ j : Fin k, (if j = i0 then n / a - (invD2 a d (n % a) * (a + d)) / a
      else if j = i1 then invD2 a d (n % a) else 0) * (a + j.val * d)) = n
  have hpair : (∑ j : Fin k, (if j = i0 then n / a - (invD2 a d (n % a) * (a + d)) / a
        else if j = i1 then invD2 a d (n % a) else 0) * (a + j.val * d)) =
      ∑ j ∈ ({i0, i1} : Finset (Fin k)),
        (if j = i0 then n / a - (invD2 a d (n % a) * (a + d)) / a
          else if j = i1 then invD2 a d (n % a) else 0) * (a + j.val * d) := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [hj.1, hj.2]
  rw [hpair, Finset.sum_pair hne01]
  show (if i0 = i0 then n / a - (invD2 a d (n % a) * (a + d)) / a
        else if i0 = i1 then invD2 a d (n % a) else 0) * (a + i0.val * d) +
      (if i1 = i0 then n / a - (invD2 a d (n % a) * (a + d)) / a
        else if i1 = i1 then invD2 a d (n % a) else 0) * (a + i1.val * d) = n
  have e0 : i0.val = 0 := rfl
  have e1 : i1.val = 1 := rfl
  rw [e0, e1, if_pos rfl, if_neg h10, if_pos rfl]
  simp only [zero_mul, one_mul, add_zero]
  exact hmain

lemma lhs_eq_aux {a d k μ : ℕ} (ha : 0 < a) (hd : 0 < d) (hgcd : Nat.gcd a d = 1) (hk : 2 ≤ k) :
    Audit.A2567s3.sMu a d k μ = (Audit.A2567.sylvPowerSum (Audit.A2567.arithSeq a d k) μ : ℚ) := by
  have hset : Audit.A2567.nrSet (Audit.A2567.arithSeq a d k) = Audit.A2567s3.NRset a d k :=
    nr_eq_aux ha
  have hfinT : (Audit.A2567s3.NRset a d k).Finite := nr_finite_aux ha hd hgcd hk
  have hfinS : (Audit.A2567.nrSet (Audit.A2567.arithSeq a d k)).Finite := by
    rw [hset]; exact hfinT
  haveI := hfinS.fintype
  haveI := hfinT.fintype
  unfold Audit.A2567s3.sMu Audit.A2567.sylvPowerSum
  simp only [tsum_fintype]
  push_cast
  refine Fintype.sum_equiv (Set.equivOfEq hset.symm) _ _ ?_
  intro x
  show ((x.1 : ℚ) ^ μ) = (((Set.equivOfEq hset.symm x).1 : ℚ) ^ μ)
  simp

theorem solution : Audit.A2567.claim_3 ↔ Audit.A2567s3.claim_1 := by
  constructor
  · intro hP a d k μ ha hd hk0 hgcd hk2 hka
    have hPspec := hP a d k μ ha hd hgcd hk2 hka
    dsimp only at hPspec
    rw [lhs_eq_aux ha hd hgcd hk2, hPspec]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun kap _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · intro hQ a d k μ ha hd hgcd hk2 hka q
    have hq : q = (a - 1) / (k - 1) := rfl
    simp only [hq]
    rw [← lhs_eq_aux ha hd hgcd hk2]
    have hQspec := hQ a d k μ ha hd (by omega) hgcd hk2 hka
    rw [hQspec]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring

end Sub.S2567s3
