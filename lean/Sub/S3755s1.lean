import Mathlib
import Audit.A3755
import Audit.A3755s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3755s1

theorem solution : Audit.A3755.claim_1 ↔ Audit.A3755s1.claim_1 := by
  constructor
  · intro h
    exfalso
    have hne : (fun _ : Fin 1 => (1 : ZMod 2)) ≠ (0 : Fin 1 → ZMod 2) := by
      intro h0
      have hh := congrFun h0 0
      simp at hh
    have himgU : (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ZMod 2)) '' ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) = {fun _ : Fin 1 => (1 : ZMod 2)} := by
      ext y
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, Set.mem_singleton_iff]
      exact ⟨fun ⟨a, ha⟩ => ha.symm, fun hy => ⟨0, hy.symm⟩⟩
    have hrwU : Audit.A3755.space (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ZMod 2)) Finset.univ = Submodule.span (ZMod 2) {fun _ : Fin 1 => (1 : ZMod 2)} := by
      unfold Audit.A3755.space
      rw [himgU]
    have hrkU : Audit.A3755.rk (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ZMod 2)) Finset.univ = 1 := by
      rw [Audit.A3755.rk, hrwU, finrank_span_singleton hne]
    have h2 := h (ZMod 2) (Fin 2) 1 (fun _ => fun _ => 1) Nat.one_pos hrkU 1 Nat.one_pos (by simp)
    have hR : ∀ S : Finset (Fin 2), Audit.A3755.rk (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ZMod 2)) S ≤ 1 - 1 → S.card ≤ Fintype.card (Fin 2) - 1 := by
      intro S hS
      by_cases hS0 : S = ∅
      · simp [hS0]
      · rcases Finset.nonempty_iff_ne_empty.mpr hS0 with ⟨i, hi⟩
        have himg : (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ZMod 2)) '' (S : Set (Fin 2)) = {fun _ : Fin 1 => (1 : ZMod 2)} := by
          ext y
          simp only [Set.mem_image, Finset.mem_coe, Set.mem_singleton_iff]
          exact ⟨fun ⟨a, _, ha⟩ => ha.symm, fun hy => ⟨i, hi, hy.symm⟩⟩
        have hrw : Audit.A3755.space (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ZMod 2)) S = Submodule.span (ZMod 2) {fun _ : Fin 1 => (1 : ZMod 2)} := by
          unfold Audit.A3755.space
          rw [himg]
        have hrk : Audit.A3755.rk (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ZMod 2)) S = 1 := by
          rw [Audit.A3755.rk, hrw, finrank_span_singleton hne]
        rw [hrk] at hS
        omega
    have hL := h2.mpr hR
    rcases hL with ⟨_, x, hx, hcard⟩
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      funext j
      have hj : j = 0 := Fin.fin_one_eq_zero j
      subst hj
      exact h0
    have hcard2 : (Audit.A3755.nz (Audit.A3755.enc (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ZMod 2)) x)).card = 2 := by
      have hset : Audit.A3755.nz (Audit.A3755.enc (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ZMod 2)) x) = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro i
        simp only [Audit.A3755.nz, Finset.mem_filter, Finset.mem_univ, true_and]
        have henc : Audit.A3755.enc (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ZMod 2)) x i = x 0 := by
          simp [Audit.A3755.enc, dotProduct, Fin.sum_univ_one]
        rw [henc]
        exact hx0
      rw [hset]
      simp
    rw [hcard2] at hcard
    norm_num at hcard
  · intro h
    exfalso
    have hinj : Function.Injective (Fin.elim0 : Fin 0 → Fin 0 → ZMod 2) := by
      intro a
      exact Fin.elim0 a
    have hspan : Submodule.span (ZMod 2) (Set.range (Fin.elim0 : Fin 0 → Fin 0 → ZMod 2)) = ⊤ := by
      apply Submodule.eq_top_iff'.mpr
      intro x
      have hx0 : x = 0 := funext (fun j => Fin.elim0 j)
      rw [hx0]
      exact Submodule.zero_mem _
    have h2 := h (ZMod 2) 0 0 0 Fin.elim0 hinj hspan
    have hR : ∀ S : Finset (Fin 0 → ZMod 2), S ⊆ Finset.univ.image (Fin.elim0 : Fin 0 → Fin 0 → ZMod 2) → (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set (Fin 0 → ZMod 2))) : Int) ≤ (0 : Int) - 1 → (S.card : Int) ≤ (0 : Int) - (0 : Int) := by
      intro S _ hle
      have h0 : (0 : Int) ≤ (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set (Fin 0 → ZMod 2))) : Int) := Int.natCast_nonneg _
      omega
    have hL := h2.mpr hR
    rcases hL with ⟨_, x, hx, _⟩
    apply hx
    funext j
    exact Fin.elim0 j

end Sub.S3755s1
