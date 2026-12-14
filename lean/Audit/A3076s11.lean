import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s11

def ind1 {V : Type} [DecidableEq V] (S : Finset V) : Finset V → ℝ :=
  fun T => if T = S then 1 else 0

def tAB {V : Type} [DecidableEq V] (A B : Finset V) : Finset V → ℝ :=
  ind1 (A ∪ B) - ind1 A - ind1 B + ind1 (A ∩ B)

noncomputable def frameFin {V : Type} [DecidableEq V] [Fintype V] (E : Set (Finset V)) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun K => K ∈ E ∧ K.card = 2

noncomputable def degReal {V : Type} [DecidableEq V] [Fintype V] (E : Set (Finset V)) (X : Finset V) (v : V) : ℝ := by
  classical
  exact ∑ e : Finset V, if e ∈ E ∧ e.card = 2 ∧ e ⊆ X ∧ v ∈ e then (1 : ℝ) else 0

noncomputable def hFun {V : Type} [DecidableEq V] [Fintype V] (E : Set (Finset V)) (X : Finset V) : Finset V → ℝ := by
  classical
  exact (- ind1 X) + (∑ e : Finset V, if e ∈ E ∧ e.card = 2 ∧ e ⊆ X then ind1 e else 0) - (∑ v ∈ X, (degReal E X v - 1) • ind1 {v})

def Wspace {V : Type} [DecidableEq V] [Fintype V] (B : Set (Finset V × Finset V)) : Submodule ℝ (Finset V → ℝ) :=
  Submodule.span ℝ {f | ∃ A C, (A, C) ∈ B ∧ f = tAB A C}

def Qset {V : Type} [DecidableEq V] [Fintype V] : Set (Finset V → ℝ) :=
  {f | ∃ c : ℝ, ∃ a : Finset V → ℝ, ∃ b : Finset V → Finset V → ℝ, (∀ A, 0 ≤ a A) ∧ (∀ A C, 0 ≤ b A C) ∧ f = c • ind1 ∅ + (∑ A, a A • ind1 A) + (∑ A, ∑ C, b A C • tAB A C)}

def thickPred {V : Type} [DecidableEq V] [Fintype V] (E : Set (Finset V)) (B : Set (Finset V × Finset V)) : Prop :=
  ∃ w ∈ Wspace B, ∃ q ∈ Qset (V := V), hFun E Finset.univ = w + q

def adjPred {V : Type} [DecidableEq V] (E : Set (Finset V)) (u v : V) : Prop :=
  ∃ e ∈ E, e.card = 2 ∧ e = {u, v}

def gluedStar {V1 V2 V F : Type} [DecidableEq V1] [DecidableEq V2] [DecidableEq V] [DecidableEq F] [Fintype F]
    (E1 : Set (Finset V1)) (B1 : Set (Finset V1 × Finset V1))
    (E2 : Set (Finset V2)) (B2 : Set (Finset V2 × Finset V2))
    (φ1 : F → V1) (φ2 : F → V2)
    (E : Set (Finset V)) (B : Set (Finset V × Finset V)) : Prop :=
  ∃ τ1 : V1 → V, ∃ τ2 : V2 → V,
    Function.Injective τ1 ∧ Function.Injective τ2 ∧
    (∀ v1 v2, τ1 v1 = τ2 v2 ↔ ∃ f, φ1 f = v1 ∧ φ2 f = v2) ∧
    (∀ v, (∃ v1, τ1 v1 = v) ∨ (∃ v2, τ2 v2 = v)) ∧
    E = {K | ∃ K1 ∈ E1, K = K1.image τ1} ∪ {K | ∃ K2 ∈ E2, K = K2.image τ2} ∪
      {K | ∃ K1 ∈ E1, ∃ K2 ∈ E2, Finset.univ.image φ1 ⊆ K1 ∧ Finset.univ.image φ2 ⊆ K2 ∧ K = K1.image τ1 ∪ K2.image τ2} ∧
    B = {p | ∃ A C, (A, C) ∈ B1 ∧ p = (A.image τ1, C.image τ1)} ∪
      {p | ∃ A C, (A, C) ∈ B2 ∧ p = (A.image τ2, C.image τ2)} ∪
      {p | ∃ K1 ∈ E1, ∃ K2 ∈ E2, Finset.univ.image φ1 ⊆ K1 ∧ Finset.univ.image φ2 ⊆ K2 ∧ p = (K1.image τ1, K2.image τ2)}

def claim_1 : Prop :=
  ∀ (V1 V2 F V : Type) [DecidableEq V1] [DecidableEq V2] [DecidableEq V] [DecidableEq F]
    [Fintype V1] [Fintype V2] [Fintype V] [Fintype F],
    ∀ (E1 : Set (Finset V1)) (B1 : Set (Finset V1 × Finset V1))
      (E2 : Set (Finset V2)) (B2 : Set (Finset V2 × Finset V2))
      (φ1 : F → V1) (φ2 : F → V2),
      Function.Injective φ1 → Function.Injective φ2 →
      thickPred E1 B1 → thickPred E2 B2 →
      (∀ f g, adjPred E1 (φ1 f) (φ1 g) ↔ adjPred E2 (φ2 f) (φ2 g)) →
      (∀ S ⊆ Finset.univ.image φ1, S.Nonempty →
        (((frameFin E1).filter fun e => e ⊆ Finset.univ.image φ1).filter fun e => e ⊆ S).card + 1 ≤ S.card) →
      ∀ (E : Set (Finset V)) (B : Set (Finset V × Finset V)),
        gluedStar E1 B1 E2 B2 φ1 φ2 E B → thickPred E B

end Audit.A3076s11
