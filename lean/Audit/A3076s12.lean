import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s12

structure BHyp (n : ℕ) where
  edges : Finset (Finset (Fin n))
  rel : Finset (Finset (Fin n) × Finset (Fin n))
def trivialBHyp : BHyp 2 := ⟨{{0, 1}}, ∅⟩
def indFn {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n) → ℝ :=
  fun T => if T = S then 1 else 0
def tFn {n : ℕ} (A B : Finset (Fin n)) : Finset (Fin n) → ℝ :=
  fun T => indFn (A ∪ B) T - indFn A T - indFn B T + indFn (A ∩ B) T
def frameEdgesOn {n : ℕ} (M : BHyp n) (V : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  M.edges.filter (fun e => e ⊆ V ∧ e.card = 2)
def degOn {n : ℕ} (M : BHyp n) (V : Finset (Fin n)) (v : Fin n) : ℕ :=
  (V.filter (fun u => u ≠ v ∧ ({v, u} : Finset (Fin n)) ∈ M.edges)).card
def hFn {n : ℕ} (M : BHyp n) (V : Finset (Fin n)) : Finset (Fin n) → ℝ :=
  fun T => -indFn V T
    + ∑ e ∈ frameEdgesOn M V, indFn e T
    - ∑ v ∈ V, ((degOn M V v : ℝ) - 1) * indFn {v} T
def wGens {n : ℕ} (M : BHyp n) (V : Finset (Fin n)) : Set (Finset (Fin n) → ℝ) :=
  {x | ∃ A B, (A, B) ∈ M.rel ∧ A ⊆ V ∧ B ⊆ V ∧ x = tFn A B}
def inQ {n : ℕ} (V : Finset (Fin n)) (q : Finset (Fin n) → ℝ) : Prop :=
  ∃ a : ℝ, ∃ c : Finset (Fin n) × Finset (Fin n) → ℝ, ∃ d : Finset (Fin n) → ℝ,
    (∀ A B, ¬ (A ⊆ V ∧ B ⊆ V) → c (A, B) = 0) ∧
    (∀ A, ¬ A ⊆ V → d A = 0) ∧
    (∀ A B, 0 ≤ c (A, B)) ∧ (∀ A, 0 ≤ d A) ∧
    q = fun T => a * indFn (∅ : Finset (Fin n)) T
      + ∑ p ∈ (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))), c p * tFn p.1 p.2 T
      + ∑ A ∈ (Finset.univ : Finset (Finset (Fin n))), d A * indFn A T
def ThickOn {n : ℕ} (M : BHyp n) (V : Finset (Fin n)) : Prop :=
  ∃ w q : Finset (Fin n) → ℝ,
    w ∈ Submodule.span ℝ (wGens M V) ∧ inQ V q ∧ w + q = hFn M V
def inducedFrameGraph {n : ℕ} (M : BHyp n) (X : Finset (Fin n)) : SimpleGraph ↥X :=
  SimpleGraph.fromRel (fun a b => a.1 ≠ b.1 ∧ ({a.1, b.1} : Finset (Fin n)) ∈ M.edges ∧ ({a.1, b.1} : Finset (Fin n)).card = 2)
def SpansForest {n : ℕ} (M : BHyp n) (X : Finset (Fin n)) : Prop :=
  ∀ (v : ↥X) (p : (inducedFrameGraph M X).Walk v v), ¬ p.IsCycle
def imgEdges {n m : ℕ} (tau : Fin n → Fin m) (E : Finset (Finset (Fin n))) : Finset (Finset (Fin m)) :=
  E.image (fun A => A.image tau)
def imgRel {n m : ℕ} (tau : Fin n → Fin m) (R : Finset (Finset (Fin n) × Finset (Fin n))) : Finset (Finset (Fin m) × Finset (Fin m)) :=
  R.image (fun p => (p.1.image tau, p.2.image tau))
def subEdges {n : ℕ} (M : BHyp n) (L : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  M.edges.filter (fun e => e ⊆ L)
def subRel {n : ℕ} (M : BHyp n) (L : Finset (Fin n)) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  M.rel.filter (fun p => p.1 ⊆ L ∧ p.2 ⊆ L)
def secondEdges {n m : ℕ} (M : BHyp n) (L X : Finset (Fin n)) (tau1 tau2 : Fin n → Fin m) : Finset (Finset (Fin m)) :=
  ((M.edges ×ˢ subEdges M L).filter (fun p => X ⊆ p.1 ∧ X ⊆ p.2)).image (fun p => p.1.image tau1 ∪ p.2.image tau2)
def secondRel {n m : ℕ} (M : BHyp n) (L X : Finset (Fin n)) (tau1 tau2 : Fin n → Fin m) : Finset (Finset (Fin m) × Finset (Fin m)) :=
  (((M.edges ×ˢ subEdges M L) ×ˢ (M.edges ×ˢ subEdges M L)).filter (fun p => X ⊆ p.1.1 ∧ X ⊆ p.1.2 ∧ X ⊆ p.2.1 ∧ X ⊆ p.2.2)).image (fun p => (p.1.1.image tau1 ∪ p.1.2.image tau2, p.2.1.image tau1 ∪ p.2.2.image tau2))
inductive InC : ∀ n : ℕ, BHyp n → Prop where
  | trivial : InC 2 trivialBHyp
  | step {n m : ℕ} {M : BHyp n} {N : BHyp m} (hM : InC n M)
      (L X : Finset (Fin n)) (tau1 tau2 : Fin n → Fin m)
      (hL : L ∈ M.edges) (hX : X ⊆ L)
      (htau1 : Function.Injective tau1)
      (htau2 : ∀ a ∈ L, ∀ b ∈ L, tau2 a = tau2 b → a = b)
      (hagree : ∀ x ∈ X, tau1 x = tau2 x)
      (hunion : ∀ y : Fin m, (∃ x, tau1 x = y) ∨ (∃ x ∈ L, tau2 x = y))
      (hforest : SpansForest M X)
      (hE : N.edges = imgEdges tau1 M.edges ∪ imgEdges tau2 (subEdges M L) ∪ secondEdges M L X tau1 tau2)
      (hB : N.rel = imgRel tau1 M.rel ∪ imgRel tau2 (subRel M L) ∪ secondRel M L X tau1 tau2) :
      InC m N
def claim_1 : Prop :=
  ∀ n (M : BHyp n), InC n M →
    (∀ K ∈ M.edges, ThickOn M K) ∧ ThickOn M Finset.univ

end Audit.A3076s12
