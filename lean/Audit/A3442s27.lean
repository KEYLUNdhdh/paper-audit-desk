import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3442s27

def Ymat {q : ℕ} {F : Type*} [Field F] (I J : Finset (Fin q)) (a : Fin q → Fin q → F) : Matrix I {j // j ∈ Jᶜ} F :=
  fun i j => (if (j : Fin q) = (i : Fin q) then 1 else 0) + a i j
noncomputable def rRank {q : ℕ} {F : Type*} [Field F] (I J : Finset (Fin q)) (a : Fin q → Fin q → F) : ℕ :=
  (Ymat I J a).rank
def ABEdge {q : ℕ} {F K : Type*} [Field F] [Field K] [Algebra F K] (I I' J : Finset (Fin q)) (hJ : J ⊆ I') (a : Fin q → Fin q → F) (x : I → K) (x' : I' → K) : Prop :=
  ∃ w : Fin q → K, (∀ i, ∃ t : F, algebraMap F K t = w i) ∧ (∀ i : I, w i + ∑ j, algebraMap F K (a i j) * w j = x i) ∧ ∀ j : J, w j = x' ⟨j, hJ j.property⟩
def claim_1 : Prop :=
  ∀ {q r p : ℕ} {F K V : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq V] [Fintype V],
    ∀ (I I' J : Finset (Fin q)) (hJ : J ⊆ I') (hI : I.card = r) (hI' : I'.card = r),
    ∀ (φ' : Fin q → Fin q × Fin p) (hp : 0 < p),
    (∀ i, i ∈ J ↔ φ' i = (i, ⟨0, hp⟩)) →
    ∀ (a : Fin q → Fin q → F),
    ∀ (fe : Finset V → (I → K)) (fe' : Finset V → (I' → K)),
    ∀ (Casc : Type*) (absEdge targetEdge : Casc → Finset V) (wOf : Casc → Fin q → K),
    (∀ c, (∀ i, ∃ t : F, algebraMap F K t = wOf c i) ∧ (∀ i : I, wOf c i + ∑ j, algebraMap F K (a i j) * wOf c j = fe (absEdge c) i) ∧ ∀ j : J, wOf c j = fe' (targetEdge c) ⟨j, hJ j.property⟩) →
    (∀ e e' : Finset V, (∃ c, e = absEdge c ∧ e' = targetEdge c) → ABEdge I I' J hJ a (fe e) (fe' e')) ∧
    (∀ x : I → K, (∃ x', ABEdge I I' J hJ a x x') → ∃ S : AffineSubspace K (I' → K), (∀ x', x' ∈ S ↔ ABEdge I I' J hJ a x x') ∧ Module.finrank K S.direction = rRank I J a) ∧
    (∀ x' : I' → K, (∃ x, ABEdge I I' J hJ a x x') → ∃ S : AffineSubspace K (I → K), (∀ x, x ∈ S ↔ ABEdge I I' J hJ a x x') ∧ Module.finrank K S.direction = rRank I J a)

end Audit.A3442s27
