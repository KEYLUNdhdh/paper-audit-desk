import Mathlib
import Audit.A2669
import Audit.A2669s1

set_option autoImplicit false

namespace Sub.S2669s1

theorem aux_rev_eq {p : ℕ} (k : Fin p) :
    Audit.A2669s1.revIdx k = Audit.A2669.revIdx k := by
  by_cases h : k.val = 0
  · have h1 : Audit.A2669s1.revIdx k = k := by simp [Audit.A2669s1.revIdx, h]
    have h2 : Audit.A2669.revIdx k = k := by simp [Audit.A2669.revIdx, h]
    rw [h1, h2]
  · apply Fin.ext
    have h1 : (Audit.A2669s1.revIdx k).val = p - k.val := by
      simp [Audit.A2669s1.revIdx, h]
    have h2 : (Audit.A2669.revIdx k).val = p - k.val := by
      simp [Audit.A2669.revIdx, h]
    rw [h1, h2]

theorem aux_sub_eq {p : ℕ} (t s : Fin p) :
    Audit.A2669s1.subMod t s = Audit.A2669.subIdx t s := by
  apply Fin.ext
  rfl

theorem aux_tProd_eq {a b c d : ℕ} (A : Fin a → Fin b → Fin d → ℝ)
    (B : Fin b → Fin c → Fin d → ℝ) :
    Audit.A2669s1.tProd A B = Audit.A2669.tProd A B := by
  funext i j t
  unfold Audit.A2669s1.tProd Audit.A2669.tProd Audit.A2669.circConv
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [aux_sub_eq]

theorem aux_conj_eq {a b d : ℕ} (A : Fin a → Fin b → Fin d → ℝ) :
    Audit.A2669s1.conjTrans A = Audit.A2669.tConjTranspose A := by
  funext i j t
  unfold Audit.A2669s1.conjTrans Audit.A2669.tConjTranspose
  simp [aux_rev_eq]

theorem aux_ident_eq {a d : ℕ} :
    Audit.A2669s1.identityTensor a d = Audit.A2669.tIdentity a d := by
  funext i j t
  unfold Audit.A2669s1.identityTensor Audit.A2669.tIdentity
  by_cases ht : t.val = 0 <;> by_cases hij : i = j <;> simp [ht, hij]

theorem aux_orth_iff {a d : ℕ} (Q : Fin a → Fin a → Fin d → ℝ) :
    Audit.A2669s1.IsOrthogonalTensor Q ↔ Audit.A2669.IsOrthogonalTensor Q := by
  unfold Audit.A2669s1.IsOrthogonalTensor Audit.A2669.IsOrthogonalTensor
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · simpa only [aux_tProd_eq, aux_conj_eq, aux_ident_eq] using h1
    · simpa only [aux_tProd_eq, aux_conj_eq, aux_ident_eq] using h2
  · rintro ⟨h1, h2⟩
    constructor
    · simpa only [aux_tProd_eq, aux_conj_eq, aux_ident_eq] using h1
    · simpa only [aux_tProd_eq, aux_conj_eq, aux_ident_eq] using h2

theorem aux_fdiag_iff {a b d : ℕ} (S : Fin a → Fin b → Fin d → ℝ) :
    Audit.A2669s1.IsFDiagonal S ↔ Audit.A2669.IsFDiagonal S := by
  unfold Audit.A2669s1.IsFDiagonal Audit.A2669.IsFDiagonal
  constructor
  · intro h i j t hij
    exact h t i j hij
  · intro h t i j hij
    exact h i j t hij

theorem aux_eq_first_zero {a d : ℕ} (f g : Fin 0 → Fin a → Fin d → ℝ) : f = g := by
  funext i j t
  exact Fin.elim0 i

theorem aux_eq_third_zero {a b : ℕ} (f g : Fin a → Fin b → Fin 0 → ℝ) : f = g := by
  funext i j t
  exact Fin.elim0 t

theorem aux_orth_first_zero {d : ℕ} (Q : Fin 0 → Fin 0 → Fin d → ℝ) :
    Audit.A2669s1.IsOrthogonalTensor Q := by
  unfold Audit.A2669s1.IsOrthogonalTensor
  exact ⟨aux_eq_first_zero _ _, aux_eq_first_zero _ _⟩

theorem aux_orth_third_zero {a : ℕ} (Q : Fin a → Fin a → Fin 0 → ℝ) :
    Audit.A2669s1.IsOrthogonalTensor Q := by
  unfold Audit.A2669s1.IsOrthogonalTensor
  exact ⟨aux_eq_third_zero _ _, aux_eq_third_zero _ _⟩

theorem solution : Audit.A2669.claim_1 ↔ Audit.A2669s1.claim_1 := by
  constructor
  · intro hA n1 n2 n3 A
    by_cases h3 : 0 < n3
    · by_cases h1 : 0 < n1
      · by_cases h2 : 0 < n2
        · obtain ⟨U, S, V, hU, hV, hSdiag, hEq⟩ := hA n1 n2 n3 h1 h2 h3 A
          refine ⟨U, V, S, Iff.mpr (aux_orth_iff U) hU, Iff.mpr (aux_orth_iff V) hV,
            Iff.mpr (aux_fdiag_iff S) hSdiag, ?_⟩
          simpa only [aux_tProd_eq, aux_conj_eq] using hEq
        · have hn2 : n2 = 0 := by omega
          subst hn2
          obtain ⟨Ux, Sx, Vx, hUx, hVx, hSdiagx, hEqx⟩ :=
            hA n1 n1 n3 h1 h1 h3 (fun _ _ _ => 0)
          refine ⟨Ux, fun _ _ _ => 0, fun _ _ _ => 0, Iff.mpr (aux_orth_iff Ux) hUx,
            aux_orth_first_zero _, ?_, ?_⟩
          · intro t i j hij
            exact Fin.elim0 j
          · funext i j t
            exact Fin.elim0 j
      · have hn1 : n1 = 0 := by omega
        subst hn1
        by_cases h2 : 0 < n2
        · obtain ⟨Ux, Sx, Vx, hUx, hVx, hSdiagx, hEqx⟩ :=
            hA n2 n2 n3 h2 h2 h3 (fun _ _ _ => 0)
          refine ⟨fun _ _ _ => 0, Ux, fun _ _ _ => 0, aux_orth_first_zero _,
            Iff.mpr (aux_orth_iff Ux) hUx, ?_, ?_⟩
          · intro t i j hij
            exact Fin.elim0 i
          · funext i j t
            exact Fin.elim0 i
        · have hn2 : n2 = 0 := by omega
          subst hn2
          refine ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0,
            aux_orth_first_zero _, aux_orth_first_zero _, ?_, ?_⟩
          · intro t i j hij
            exact Fin.elim0 i
          · funext i j t
            exact Fin.elim0 i
    · have hn3 : n3 = 0 := by omega
      subst hn3
      refine ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0,
        aux_orth_third_zero _, aux_orth_third_zero _, ?_, ?_⟩
      · intro t i j hij
        exact Fin.elim0 t
      · funext i j t
        exact Fin.elim0 t
  · intro hS n1 n2 n3 _ _ _ A
    obtain ⟨U, V, S, hU, hV, hSdiag, hEq⟩ := hS n1 n2 n3 A
    refine ⟨U, S, V, Iff.mp (aux_orth_iff U) hU, Iff.mp (aux_orth_iff V) hV,
      Iff.mp (aux_fdiag_iff S) hSdiag, ?_⟩
    simpa only [aux_tProd_eq, aux_conj_eq] using hEq

end Sub.S2669s1
