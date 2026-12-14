import Mathlib
import Audit.A3499
import Audit.A3499s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3499s5

theorem lex_cons_iff {α : Type*} [LinearOrder α] {x y : α} {xs ys : List α} :
    List.Lex (· < ·) (x :: xs) (y :: ys) ↔
      x < y ∨ (x = y ∧ List.Lex (· < ·) xs ys) := by
  constructor
  · intro h
    cases h with
    | cons h => exact Or.inr ⟨rfl, h⟩
    | rel h => exact Or.inl h
  · intro h
    cases h with
    | inl h => exact List.Lex.rel h
    | inr h =>
      obtain ⟨rfl, h2⟩ := h
      exact List.Lex.cons h2

theorem lex_irrefl {α : Type*} [LinearOrder α] (l : List α) :
    ¬ List.Lex (· < ·) l l := by
  induction l with
  | nil =>
    intro h
    cases h
  | cons x xs ih =>
    intro h
    rw [lex_cons_iff] at h
    cases h with
    | inl h => exact (lt_irrefl x) h
    | inr h => exact ih h.2

theorem lex_not_of_gt {α : Type*} [LinearOrder α] {x y : α} (h : y < x)
    {xs ys : List α} : ¬ List.Lex (· < ·) (x :: xs) (y :: ys) := by
  intro hh
  rw [lex_cons_iff] at hh
  cases hh with
  | inl hh => exact (not_lt_of_gt h) hh
  | inr hh => exact (ne_of_gt h) hh.1

theorem replicate_eq_cons {α : Type*} {dollar : α} {w : ℕ} (hw : 1 ≤ w) :
    List.replicate w dollar = dollar :: List.replicate (w - 1) dollar := by
  cases w with
  | zero => exact absurd hw (by simp)
  | succ k => rfl

theorem key {α : Type*} [LinearOrder α] (dollar : α) (w : ℕ) (hw : 1 ≤ w) :
    ∀ (s t : List α), (∀ c ∈ s, dollar < c) → (∀ c ∈ t, dollar < c) →
      (List.Lex (· < ·) (s ++ List.replicate w dollar) (t ++ List.replicate w dollar) ↔
        List.Lex (· < ·) (s ++ [dollar]) (t ++ [dollar])) := by
  intro s
  induction s with
  | nil =>
    intro t hs ht
    cases t with
    | nil =>
      refine ⟨fun h => absurd h (lex_irrefl _), fun h => absurd h (lex_irrefl _)⟩
    | cons y ys =>
      have hy : dollar < y := ht y (by simp)
      have hrep := replicate_eq_cons (dollar := dollar) hw
      simp only [List.nil_append, List.cons_append, hrep]
      constructor <;> intro _
      · exact List.Lex.rel hy
      · exact List.Lex.rel hy
  | cons x xs ih =>
    intro t hs ht
    have hx : dollar < x := hs x (by simp)
    have hxs : ∀ c ∈ xs, dollar < c := fun c hc => hs c (List.mem_cons_of_mem x hc)
    cases t with
    | nil =>
      have hrep := replicate_eq_cons (dollar := dollar) hw
      simp only [List.cons_append, List.nil_append, hrep]
      constructor <;> intro h
      · exact absurd h (lex_not_of_gt hx)
      · exact absurd h (lex_not_of_gt hx)
    | cons y ys =>
      have hy : dollar < y := ht y (by simp)
      have hys : ∀ c ∈ ys, dollar < c := fun c hc => ht c (List.mem_cons_of_mem y hc)
      simp only [List.cons_append]
      rw [lex_cons_iff, lex_cons_iff]
      rcases lt_trichotomy x y with hxy | hxy | hxy
      · constructor <;> intro _
        · exact Or.inl hxy
        · exact Or.inl hxy
      · subst hxy
        simpa using ih ys hxs hys
      · have h1 : ¬ x < y := not_lt_of_gt hxy
        have h2 : x ≠ y := ne_of_gt hxy
        simp [h1, h2]

theorem drop_append_single {α : Type*} (T : List α) (d : α) (i : ℕ)
    (hi : i ≤ T.length) : (T ++ [d]).drop i = T.drop i ++ [d] := by
  induction T generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ k => exact absurd hi (by simp)
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      have hk : k ≤ xs.length := by simpa using hi
      exact ih k hk

theorem mem_of_drop {α : Type*} {a : α} {l : List α} {n : ℕ}
    (h : a ∈ l.drop n) : a ∈ l := by
  induction l generalizing n with
  | nil =>
    cases n <;> simp at h
  | cons x xs ih =>
    cases n with
    | zero => exact h
    | succ k => exact List.mem_cons_of_mem x (ih h)

theorem drop_cons_exists {α : Type*} (T : List α) (j : ℕ) (hj : j < T.length) :
    ∃ x xs, T.drop j = x :: xs := by
  cases hd : T.drop j with
  | nil =>
    exfalso
    have hlen := congrArg List.length hd
    simp [List.length_drop] at hlen
    omega
  | cons x xs => exact ⟨x, xs, rfl⟩

theorem directA {α : Type*} [LinearOrder α] (Sigma : Set α) (w : ℕ)
    (sharp dollar : α) (T : List α) (hw : 1 ≤ w)
    (hSig : ∀ c ∈ Sigma, sharp < c ∧ dollar < c)
    (hT : ∀ c ∈ T, c ∈ Sigma) (i j : ℕ) (hi : i ≤ T.length) (hj : j ≤ T.length) :
    List.Lex (· < ·) (Audit.A3499.EntA sharp dollar w T i)
        (Audit.A3499.EntA sharp dollar w T j) ↔
      List.Lex (· < ·) (Audit.A3499.EntB dollar T i)
        (Audit.A3499.EntB dollar T j) := by
  by_cases hi_eq : i = T.length <;> by_cases hj_eq : j = T.length
  · subst hi_eq
    subst hj_eq
    constructor <;> intro h
    · exact absurd h (lex_irrefl _)
    · exact absurd h (lex_irrefl _)
  · have hjlt : j < T.length := lt_of_le_of_ne hj hj_eq
    obtain ⟨x, xs, hdrop⟩ := drop_cons_exists T j hjlt
    have hxT : x ∈ T := mem_of_drop (by rw [hdrop]; simp)
    have hxgt := hSig x (hT x hxT)
    have hAi : Audit.A3499.EntA sharp dollar w T i =
        sharp :: (T ++ List.replicate w dollar) := by
      simp [Audit.A3499.EntA, hi_eq]
    have hAj : Audit.A3499.EntA sharp dollar w T j =
        x :: (xs ++ List.replicate w dollar) := by
      simp [Audit.A3499.EntA, hj_eq, hdrop]
    have hBi : Audit.A3499.EntB dollar T i = [dollar] := by
      unfold Audit.A3499.EntB
      rw [hi_eq, drop_append_single T dollar T.length le_rfl]
      simp
    have hBj : Audit.A3499.EntB dollar T j = x :: (xs ++ [dollar]) := by
      unfold Audit.A3499.EntB
      rw [drop_append_single T dollar j hj, hdrop]
      simp
    rw [hAi, hAj, hBi, hBj]
    constructor <;> intro _
    · exact List.Lex.rel hxgt.2
    · exact List.Lex.rel hxgt.1
  · have hilt : i < T.length := lt_of_le_of_ne hi hi_eq
    obtain ⟨x, xs, hdrop⟩ := drop_cons_exists T i hilt
    have hxT : x ∈ T := mem_of_drop (by rw [hdrop]; simp)
    have hxgt := hSig x (hT x hxT)
    have hAi : Audit.A3499.EntA sharp dollar w T i =
        x :: (xs ++ List.replicate w dollar) := by
      simp [Audit.A3499.EntA, hi_eq, hdrop]
    have hAj : Audit.A3499.EntA sharp dollar w T j =
        sharp :: (T ++ List.replicate w dollar) := by
      simp [Audit.A3499.EntA, hj_eq]
    have hBi : Audit.A3499.EntB dollar T i = x :: (xs ++ [dollar]) := by
      unfold Audit.A3499.EntB
      rw [drop_append_single T dollar i hi, hdrop]
      simp
    have hBj : Audit.A3499.EntB dollar T j = [dollar] := by
      unfold Audit.A3499.EntB
      rw [hj_eq, drop_append_single T dollar T.length le_rfl]
      simp
    rw [hAi, hAj, hBi, hBj]
    constructor <;> intro h
    · exact absurd h (lex_not_of_gt hxgt.1)
    · exact absurd h (lex_not_of_gt hxgt.2)
  · have hAi : Audit.A3499.EntA sharp dollar w T i =
        T.drop i ++ List.replicate w dollar := by
      simp [Audit.A3499.EntA, hi_eq]
    have hAj : Audit.A3499.EntA sharp dollar w T j =
        T.drop j ++ List.replicate w dollar := by
      simp [Audit.A3499.EntA, hj_eq]
    have hBi : Audit.A3499.EntB dollar T i = T.drop i ++ [dollar] := by
      unfold Audit.A3499.EntB
      exact drop_append_single T dollar i hi
    have hBj : Audit.A3499.EntB dollar T j = T.drop j ++ [dollar] := by
      unfold Audit.A3499.EntB
      exact drop_append_single T dollar j hj
    rw [hAi, hAj, hBi, hBj]
    refine key dollar w hw (T.drop i) (T.drop j) ?_ ?_
    · intro c hc
      have hcT : c ∈ T := mem_of_drop hc
      exact (hSig c (hT c hcT)).2
    · intro c hc
      have hcT : c ∈ T := mem_of_drop hc
      exact (hSig c (hT c hcT)).2

theorem entB_eq_small {α : Type} (dollar : α) (T : List α) (i : ℕ)
    (hi : i ≤ T.length) :
    Audit.A3499.EntB dollar T i = Audit.A3499s5.ElemSmall T dollar i := by
  unfold Audit.A3499.EntB Audit.A3499s5.ElemSmall
  by_cases h : i = T.length
  · rw [if_pos h, h, drop_append_single T dollar T.length le_rfl]
    simp
  · rw [if_neg h]

theorem solution : Audit.A3499.claim_5 ↔ Audit.A3499s5.claim_1 := by
  constructor
  · intro _ α _ Sigma w sharp dollar T n i j hw hSig hs hd hT hn hi hj
    subst hn
    unfold Audit.A3499s5.Prec
    have hdirect := directA Sigma w sharp dollar T hw hSig hT i j hi hj
    have eL1 : Audit.A3499s5.ElemLarge T w sharp dollar i =
        Audit.A3499.EntA sharp dollar w T i := rfl
    have eL2 : Audit.A3499s5.ElemLarge T w sharp dollar j =
        Audit.A3499.EntA sharp dollar w T j := rfl
    rw [eL1, eL2, ← entB_eq_small dollar T i hi, ← entB_eq_small dollar T j hj]
    exact hdirect
  · intro _ α _ sharp dollar Sigma w E D T hsetup i j hi hj
    obtain ⟨hwpos, hne, hsnot, hdnot, hSig, hE, hT, hexh, hD⟩ := hsetup
    exact directA Sigma w sharp dollar T (by omega) hSig hT i j hi hj

end Sub.S3499s5
