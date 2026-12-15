import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3866

inductive RTree : Type
| node : List RTree → RTree

def rtSize : RTree → ℕ
| .node cs => (cs.map rtSize).sum + 1

def rtHook : RTree → ℕ
| .node cs => rtSize (.node cs) * (cs.map rtHook).prod

def multinomL : List ℕ → ℕ
| [] => 1
| a :: as => (a + as.sum).choose a * multinomL as

def rtNum : RTree → ℕ
| .node cs => multinomL (cs.map rtSize) * (cs.map rtNum).prod

theorem multinomL_spec (ns : List ℕ) :
    multinomL ns * (ns.map Nat.factorial).prod = ns.sum.factorial := by
  induction ns with
  | nil => simp [multinomL]
  | cons a as ih =>
    simp only [multinomL, List.map_cons, List.prod_cons, List.sum_cons]
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a as.sum)
    rw [Nat.add_sub_cancel_left] at hc
    rw [← hc, ← ih]
    ring

theorem list_prod_map (cs : List RTree)
    (h : ∀ c ∈ cs, rtNum c * rtHook c = (rtSize c).factorial) :
    (cs.map rtNum).prod * (cs.map rtHook).prod =
      ((cs.map rtSize).map Nat.factorial).prod := by
  induction cs with
  | nil => simp
  | cons a as ih =>
    have ha : rtNum a * rtHook a = (rtSize a).factorial := h a (by simp)
    have has : ∀ c ∈ as, rtNum c * rtHook c = (rtSize c).factorial :=
      fun c hc => h c (by simp [hc])
    simp only [List.map_cons, List.prod_cons]
    rw [show rtNum a * (as.map rtNum).prod * (rtHook a * (as.map rtHook).prod)
        = (rtNum a * rtHook a) * ((as.map rtNum).prod * (as.map rtHook).prod) from by ring,
      ha, ih has]

theorem list_le_sum (cs : List RTree) {c : RTree} (hc : c ∈ cs) :
    rtSize c ≤ (cs.map rtSize).sum := by
  induction cs with
  | nil => simp at hc
  | cons a as ih =>
    rcases List.mem_cons.mp hc with h | h
    · subst h; simp
    · simp only [List.map_cons, List.sum_cons]
      have := ih h
      omega

theorem main_aux (n : ℕ) : ∀ T : RTree, rtSize T = n →
    rtNum T * rtHook T = (rtSize T).factorial := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hn
    cases T with
    | node cs =>
      have hsz : rtSize (.node cs) = (cs.map rtSize).sum + 1 := by simp [rtSize]
      have hc : ∀ c ∈ cs, rtNum c * rtHook c = (rtSize c).factorial := by
        intro c hcmem
        have hle := list_le_sum cs hcmem
        exact ih (rtSize c) (by omega) c rfl
      have hlist := list_prod_map cs hc
      have hmulti := multinomL_spec (cs.map rtSize)
      simp only [rtNum, rtHook, rtSize]
      calc multinomL (cs.map rtSize) * (cs.map rtNum).prod *
            (((cs.map rtSize).sum + 1) * (cs.map rtHook).prod)
          = ((cs.map rtSize).sum + 1) * (multinomL (cs.map rtSize) *
              ((cs.map rtNum).prod * (cs.map rtHook).prod)) := by ring
        _ = ((cs.map rtSize).sum + 1) * (multinomL (cs.map rtSize) *
              ((cs.map rtSize).map Nat.factorial).prod) := by rw [hlist]
        _ = ((cs.map rtSize).sum + 1) * ((cs.map rtSize).sum).factorial := by rw [hmulti]
        _ = ((cs.map rtSize).sum + 1).factorial := by rw [Nat.factorial_succ]

theorem rtNum_mul_hook (T : RTree) : rtNum T * rtHook T = (rtSize T).factorial :=
  main_aux (rtSize T) T rfl

theorem rtHook_pos (T : RTree) : 0 < rtHook T := by
  have h := rtNum_mul_hook T
  have hpos : 0 < rtNum T * rtHook T := by rw [h]; exact Nat.factorial_pos _
  exact Nat.pos_of_mul_pos_left hpos

def claim_1 : Prop := ∀ T : RTree, (rtNum T : ℚ) = (rtSize T).factorial / rtHook T

theorem prove_claim_1 : claim_1 := by
  intro T
  have h := rtNum_mul_hook T
  have hcast : ((rtNum T : ℚ) * rtHook T) = (rtSize T).factorial := by
    rw [← h]
    push_cast
    rfl
  rw [← hcast]
  have hne : (rtHook T : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp (rtHook_pos T))
  exact (mul_div_cancel_right₀ _ hne).symm

end Audit.A3866
