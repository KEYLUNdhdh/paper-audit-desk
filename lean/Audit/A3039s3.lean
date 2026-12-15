import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3039s3

open Filter Topology Finset

noncomputable def IsPolyFun {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin d) ℝ, ∀ x, f x = MvPolynomial.eval x P

noncomputable def AdjGraph {V : Type} (edges : Finset (V × V)) (a b : V) : Prop :=
  (a, b) ∈ edges ∨ (b, a) ∈ edges

noncomputable def IsTreeGraph {V : Type} [Fintype V] [DecidableEq V]
    (edges : Finset (V × V)) : Prop :=
  (∀ e ∈ edges, e.1 ≠ e.2) ∧
  (∀ e ∈ edges, (e.2, e.1) ∉ edges) ∧
  edges.card + 1 = Fintype.card V ∧
  ∀ a b : V, Relation.ReflTransGen (AdjGraph edges) a b

structure TNData (m d : ℕ) where
  edges : Finset (Fin m × Fin m)
  q : Fin m → (Fin d → ℝ) → ℝ
  poly : ∀ v, IsPolyFun (q v)
  tree : IsTreeGraph edges

noncomputable def tnVal {V : Type} [Fintype V] [DecidableEq V] {d n : ℕ}
    (edges : Finset (V × V)) (q : V → (Fin d → ℝ) → ℝ)
    (M : Fin n → Fin n → ℝ) (x : Fin d → Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ idx : V → Fin n,
    (∏ v, q v (fun j => x j (idx v))) *
    ∏ e ∈ edges, M (idx e.1) (idx e.2)

noncomputable def rowZ {n : ℕ} (Zseq Fseq : ℕ → Fin n → ℝ)
    (t k : ℕ) (i : Fin n) : Fin (t + k) → ℝ :=
  fun j => if j.val < t then Zseq (j.val + 1) i
    else Fseq (j.val - t + 1) i

noncomputable def rowCombined {n : ℕ} (Useq Zseq Fseq : ℕ → Fin n → ℝ)
    (t k : ℕ) (i : Fin n) : Fin (2 * t + k) → ℝ :=
  fun j => if j.val < t then Useq (j.val + 1) i
    else if j.val < 2 * t then Zseq (j.val - t + 1) i
    else Fseq (j.val - 2 * t + 1) i

noncomputable def xInput {n : ℕ} (uu : Fin n → ℝ) (Fseq : ℕ → Fin n → ℝ)
    (k : ℕ) : Fin (k + 1) → Fin n → ℝ :=
  fun j i => if j.val = 0 then uu i else Fseq j.val i

noncomputable def claim_1 : Prop :=
  ∀ t : ℕ, 1 ≤ t →
  ∀ k : ℕ,
  ∀ (uSeq : ∀ s : ℕ, (Fin (s + k) → ℝ) → ℝ)
    (b : ℕ → ℕ → ℝ),
    (∀ s : ℕ, IsPolyFun (uSeq s)) →
    ∀ p : (Fin (2 * t + k) → ℝ) → ℝ, IsPolyFun p →
    ∃ m : ℕ, ∃ F : Finset (TNData m (k + 1)),
      ∀ n : ℕ,
      ∀ (Wmat : Fin n → Fin n → ℝ)
        (uu1 : Fin n → ℝ) (Fseq Useq Zseq : ℕ → Fin n → ℝ),
        (∀ s ∈ Finset.Icc 1 t, ∀ i : Fin n,
          Zseq s i = (∑ j : Fin n, Wmat i j * Useq s j) -
            ∑ r ∈ Finset.Icc 1 s, b s r * Useq r i) ∧
        (∀ s : ℕ, 1 ≤ s → ∀ i : Fin n,
          Useq (s + 1) i = uSeq (s + 1) (rowZ Zseq Fseq (s + 1) k i)) →
        (n : ℝ)⁻¹ * (∑ i : Fin n,
          p (rowCombined Useq Zseq Fseq t k i)) =
        ∑ T ∈ F, tnVal T.edges T.q Wmat (xInput uu1 Fseq k)

end Audit.A3039s3
