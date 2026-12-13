import Mathlib
import Audit.A3041
import Audit.A3041s1

set_option autoImplicit false

namespace Sub.S3041s1

def letterEquiv {k : ℕ} : (Fin k × Bool) ≃ (Fin k ⊕ Fin k) where
  toFun a := if a.2 then Sum.inl a.1 else Sum.inr a.1
  invFun s := match s with
    | Sum.inl j => (j, true)
    | Sum.inr j => (j, false)
  left_inv := by
    rintro ⟨j, b⟩
    cases b <;> rfl
  right_inv := by
    rintro (j | j) <;> rfl

def wordEquiv {k t : ℕ} : (Fin t → Fin k × Bool) ≃ (Fin t → Fin k ⊕ Fin k) where
  toFun w i := letterEquiv (w i)
  invFun w i := letterEquiv.symm (w i)
  left_inv w := by
    funext i
    simp
  right_inv w := by
    funext i
    simp

theorem letterVal_letterEquiv {k : ℕ} (a : Fin k × Bool) :
    Audit.A3041s1.letterVal (letterEquiv a) =
      if a.2 then FreeGroup.of a.1 else (FreeGroup.of a.1)⁻¹ := by
  rcases a with ⟨j, b⟩
  cases b <;> rfl

theorem mk_eq_prod {k : ℕ} (L : List (Fin k × Bool)) :
    FreeGroup.mk L =
      (L.map (fun a => if a.2 then FreeGroup.of a.1 else (FreeGroup.of a.1)⁻¹)).prod := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
      have hcons : FreeGroup.mk (a :: xs) = FreeGroup.mk [a] * FreeGroup.mk xs := rfl
      have hsingle : FreeGroup.mk [a] =
          if a.2 then FreeGroup.of a.1 else (FreeGroup.of a.1)⁻¹ := by
        rcases a with ⟨j, b⟩
        cases b <;> rfl
      rw [hcons, hsingle, ih]
      simp

theorem eval_eq {k t : ℕ} (w : Fin t → Fin k × Bool) :
    Audit.A3041.evalWord w = Audit.A3041s1.wordEval (wordEquiv w) := by
  have hlist : List.ofFn w = (List.finRange t).map w := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  unfold Audit.A3041.evalWord Audit.A3041s1.wordEval
  rw [hlist, mk_eq_prod]
  simp [wordEquiv, letterVal_letterEquiv, List.map_map, Function.comp_def]

def subtypeEquiv {k t : ℕ} :
    {w : Fin t → Fin k × Bool // Audit.A3041.evalWord w = 1} ≃
      {w : Fin t → Fin k ⊕ Fin k // Audit.A3041s1.wordEval w = 1} :=
  Equiv.subtypeEquiv wordEquiv (fun w => by rw [eval_eq w])

theorem card_eq (k t : ℕ) :
    Audit.A3041s1.reducesToOneCard k t = Audit.A3041.returnWords k t := by
  have hred : Audit.A3041s1.reducesToOneCard k t =
      Nat.card {w : Fin t → Fin k ⊕ Fin k // Audit.A3041s1.wordEval w = 1} := rfl
  have hret : Audit.A3041.returnWords k t =
      Nat.card {w : Fin t → Fin k × Bool // Audit.A3041.evalWord w = 1} := rfl
  rw [hred, hret]
  exact Nat.card_congr subtypeEquiv.symm

theorem cpt_eq (k t : ℕ) :
    Audit.A3041s1.cptZeroCard k t = Audit.A3041s1.reducesToOneCard k t := rfl

theorem solution : Audit.A3041.claim_1 ↔ Audit.A3041s1.claim_1 := by
  constructor
  · intro h1 d k hd hd3
    have hk : 1 ≤ k := by omega
    have h := h1 k hk
    refine ⟨?_, ?_⟩
    · have hfun : (fun t : ℕ => (Audit.A3041s1.cptZeroCard k t : ℝ) ^ ((1 : ℝ) / (t : ℝ))) =
          (fun t : ℕ => (Audit.A3041s1.reducesToOneCard k t : ℝ) ^ ((1 : ℝ) / (t : ℝ))) := by
        funext t
        rw [cpt_eq]
      rw [hfun]
    · have hfun : (fun t : ℕ => (Audit.A3041s1.reducesToOneCard k t : ℝ) ^ ((1 : ℝ) / (t : ℝ))) =
          (fun t : ℕ => (Audit.A3041.returnWords k t : ℝ) ^ ((1 : ℝ) / (t : ℝ))) := by
        funext t
        rw [card_eq]
      rw [hfun]
      exact h
  · intro _
    exact Audit.A3041.prove_claim_1

end Sub.S3041s1
