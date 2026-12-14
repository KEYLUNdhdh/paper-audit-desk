import Mathlib
import Audit.A3539
import Audit.A3539s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3539s1

open Polynomial

theorem solution : Audit.A3539.claim_1 ↔ Audit.A3539s1.claim_1 := by
  have hnot1 : ¬ Audit.A3539.claim_1 := Audit.A3539.refute_claim_1
  have hnot2 : ¬ Audit.A3539s1.claim_1 := by
    intro hs
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hsparse : Audit.A3539s1.IsThreeSparse (ZMod 3) 2 := by
      intro f hfirr hfdvd
      have hdegF : (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 3)).natDegree = 2 :=
        Polynomial.natDegree_X_pow_sub_C (1 : ZMod 3)
      have hFne : (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 3)) ≠ 0 := by
        intro hz
        rw [hz] at hdegF
        simp at hdegF
      have hle : f.natDegree ≤ 2 := by
        have h' := Polynomial.natDegree_le_of_dvd hfdvd hFne
        rwa [hdegF] at h'
      have hpos : 0 < f.natDegree := Irreducible.natDegree_pos hfirr
      obtain ⟨q, hq⟩ := hfdvd
      have hc0 : f.coeff 0 * q.coeff 0 = -1 := by
        have h1 : (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 3)).coeff 0 = -1 := by simp
        rw [← h1, hq, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      have hc0ne : f.coeff 0 ≠ 0 := by
        intro hzz
        rw [hzz, zero_mul] at hc0
        norm_num at hc0
      have hmem0 : 0 ∈ f.support := Polynomial.mem_support_iff.mpr hc0ne
      have hmemd : f.natDegree ∈ f.support := by
        rw [Polynomial.mem_support_iff, Polynomial.coeff_natDegree]
        exact Polynomial.leadingCoeff_ne_zero.mpr hfirr.ne_zero
      have hsub : ({0, f.natDegree} : Finset ℕ) ⊆ f.support := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hmem0
        · rw [Finset.mem_singleton] at hx
          rw [hx]
          exact hmemd
      have hcard2 : 2 ≤ f.support.card := by
        have hce : ({0, f.natDegree} : Finset ℕ).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simpa using (show (0 : ℕ) ≠ f.natDegree by omega)), Finset.card_singleton]
        calc 2 = ({0, f.natDegree} : Finset ℕ).card := hce.symm
          _ ≤ f.support.card := Finset.card_le_card hsub
      have hsubrange : f.support ⊆ Finset.range 3 := by
        intro a ha
        rw [Finset.mem_range]
        have ha_le := Polynomial.le_natDegree_of_mem_supp a ha
        omega
      have hcard3 : f.support.card ≤ 3 := by
        calc f.support.card ≤ (Finset.range 3).card := Finset.card_le_card hsubrange
          _ = 3 := Finset.card_range 3
      rcases lt_or_ge f.support.card 3 with hlt | hge
      · left
        omega
      · right
        omega
    have hspec := hs (ZMod 3) 3 2 (by norm_num) ⟨1, by norm_num⟩ ⟨1, by norm_num, by simp⟩ (by norm_num) (by norm_num)
    obtain ⟨e, he⟩ := hspec.mp hsparse
    have key : ∀ s : Finset ℕ, (∀ p ∈ s, Odd p) → Odd (∏ p ∈ s, p ^ e p) := by
      intro s
      induction s using Finset.induction with
      | empty =>
          intro _
          simp
      | insert a s ha ih =>
          intro hs'
          rw [Finset.prod_insert ha]
          apply Odd.mul
          · exact (hs' a (Finset.mem_insert_self a s)).pow
          · exact ih (fun p hp => hs' p (Finset.mem_insert_of_mem hp))
    have hodd_mem : ∀ p ∈ Audit.A3539s1.oddPrimeDivisors (Fintype.card (ZMod 3)), Odd p := by
      intro p hp
      have hp2 : p % 2 = 1 := by
        simp only [Audit.A3539s1.oddPrimeDivisors, Finset.mem_filter] at hp
        exact hp.2.2
      exact Nat.odd_iff.mpr hp2
    have hoddprod : Odd (∏ p ∈ Audit.A3539s1.oddPrimeDivisors (Fintype.card (ZMod 3)), p ^ e p) :=
      key _ hodd_mem
    have hodd2 : Odd (2 : ℕ) := by
      rw [he]
      exact hoddprod
    exact (by decide : ¬ Odd (2 : ℕ)) hodd2
  refine ⟨fun h => absurd h hnot1, fun h => absurd h hnot2⟩

end Sub.S3539s1
