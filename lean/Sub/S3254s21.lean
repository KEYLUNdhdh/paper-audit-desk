import Mathlib
import Audit.A3254
import Audit.A3254s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3254s21

theorem solution : Audit.A3254.claim_21 ↔ Audit.A3254s21.claim_1 := by
  constructor
  · intro h21 F instF P m hPfin hm q hq
    have hsq : ∀ a b : F × F, Audit.A3254.sqDist F a b = Audit.A3254s21.sqDist a b :=
      fun a b => rfl
    have hmem : ∀ x : F × F, x ∈ hPfin.toFinset ↔ x ∈ P :=
      fun x => Set.Finite.mem_toFinset hPfin
    have hpinned : Audit.A3254.pinnedDistSet F q hPfin.toFinset =
        Audit.A3254s21.pinnedDist P q := by
      ext d
      simp only [Audit.A3254.pinnedDistSet, Audit.A3254s21.pinnedDist, Set.mem_setOf_eq,
        hmem, hsq]
      constructor
      · rintro ⟨r, hr, hd⟩
        exact ⟨r, hr, hd.symm⟩
      · rintro ⟨r, hr, hd⟩
        exact ⟨r, hr, hd.symm⟩
    have hS1 : {rd : (F × F) × F | rd.1 ∈ hPfin.toFinset ∧
          rd.2 ∈ Audit.A3254.pinnedDistSet F q hPfin.toFinset ∧
          Audit.A3254.sqDist F q rd.1 = rd.2 ∧ rd.2 ≠ 0} =
        {p : (F × F) × F | p.1 ∈ P ∧ p.2 ∈ Audit.A3254s21.pinnedDist P q ∧
          Audit.A3254s21.sqDist q p.1 = p.2 ∧ p.2 ≠ 0} := by
      ext x
      simp only [Set.mem_setOf_eq, hmem, hpinned, hsq]
    have hS2 : {rs : (F × F) × (F × F) | rs.1 ∈ hPfin.toFinset ∧
          rs.2 ∈ hPfin.toFinset ∧
          Audit.A3254.sqDist F q rs.1 = Audit.A3254.sqDist F q rs.2 ∧
          Audit.A3254.sqDist F q rs.1 ≠ 0} =
        {p : (F × F) × (F × F) | p.1 ∈ P ∧ p.2 ∈ P ∧
          Audit.A3254s21.sqDist q p.1 = Audit.A3254s21.sqDist q p.2 ∧
          Audit.A3254s21.sqDist q p.1 ≠ 0} := by
      ext x
      simp only [Set.mem_setOf_eq, hmem, hsq]
    have hqfin : q ∈ hPfin.toFinset := (hmem q).mpr hq
    have key := h21 F hPfin.toFinset q hqfin
    rw [hS1, hpinned, hS2] at key
    exact key
  · intro h1 F instF Pf q hq
    have hsq : ∀ a b : F × F, Audit.A3254.sqDist F a b = Audit.A3254s21.sqDist a b :=
      fun a b => rfl
    have hmem : ∀ x : F × F, x ∈ (↑Pf : Set (F × F)) ↔ x ∈ Pf :=
      fun x => Finset.mem_coe
    have hpinned : Audit.A3254s21.pinnedDist (↑Pf : Set (F × F)) q =
        Audit.A3254.pinnedDistSet F q Pf := by
      ext d
      simp only [Audit.A3254.pinnedDistSet, Audit.A3254s21.pinnedDist, Set.mem_setOf_eq,
        hmem, hsq]
      constructor
      · rintro ⟨r, hr, hd⟩
        exact ⟨r, hr, hd.symm⟩
      · rintro ⟨r, hr, hd⟩
        exact ⟨r, hr, hd.symm⟩
    have hS1 : {p : (F × F) × F | p.1 ∈ (↑Pf : Set (F × F)) ∧
          p.2 ∈ Audit.A3254s21.pinnedDist (↑Pf : Set (F × F)) q ∧
          Audit.A3254s21.sqDist q p.1 = p.2 ∧ p.2 ≠ 0} =
        {rd : (F × F) × F | rd.1 ∈ Pf ∧
          rd.2 ∈ Audit.A3254.pinnedDistSet F q Pf ∧
          Audit.A3254.sqDist F q rd.1 = rd.2 ∧ rd.2 ≠ 0} := by
      ext x
      simp only [Set.mem_setOf_eq, hmem, hpinned, hsq]
    have hS2 : {p : (F × F) × (F × F) | p.1 ∈ (↑Pf : Set (F × F)) ∧
          p.2 ∈ (↑Pf : Set (F × F)) ∧
          Audit.A3254s21.sqDist q p.1 = Audit.A3254s21.sqDist q p.2 ∧
          Audit.A3254s21.sqDist q p.1 ≠ 0} =
        {rs : (F × F) × (F × F) | rs.1 ∈ Pf ∧ rs.2 ∈ Pf ∧
          Audit.A3254.sqDist F q rs.1 = Audit.A3254.sqDist F q rs.2 ∧
          Audit.A3254.sqDist F q rs.1 ≠ 0} := by
      ext x
      simp only [Set.mem_setOf_eq, hmem, hsq]
    have hqset : q ∈ (↑Pf : Set (F × F)) := Finset.mem_coe.mpr hq
    have hfin : Set.Finite (↑Pf : Set (F × F)) := by simp
    have hcard : Set.ncard (↑Pf : Set (F × F)) = Pf.card := by simp
    have key := h1 F (↑Pf : Set (F × F)) Pf.card hfin hcard q hqset
    rw [hS1, hpinned, hS2] at key
    exact key

end Sub.S3254s21
