import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3442s27

def castZP {p : Nat} {K : Type} [Field K] (z : ZMod p) : K :=
  (z.val : K)

def dotCast {p q : Nat} {K : Type} [Field K]
    (ai : Fin q → ZMod p) (w : Fin q → ZMod p) : K :=
  ∑ j : Fin q, castZP (ai j * w j)

def dotK {p q : Nat} {K : Type} [Field K]
    (ai : Fin q → ZMod p) (w : Fin q → K) : K :=
  ∑ j : Fin q, castZP (ai j) * w j

def ABEdge {p q : Nat} {K : Type} [Field K]
    (I I' J : Finset (Fin q)) (a : Fin q → Fin q → ZMod p)
    (x : {idx // idx ∈ I} → K) (x' : {idx // idx ∈ I'} → K) : Prop :=
  ∃ w : Fin q → ZMod p,
    (∀ ii : {idx // idx ∈ I},
      castZP (w ii.val) + dotCast (a ii.val) w = x ii) ∧
    (∀ idx : Fin q, idx ∈ J → ∀ hI' : idx ∈ I',
      castZP (w idx) = x' ⟨idx, hI'⟩)

def Ymat {p q : Nat} (I J : Finset (Fin q))
    (a : Fin q → Fin q → ZMod p) :
    Matrix {idx // idx ∈ I} {idx // idx ∉ J} (ZMod p) :=
  fun ii jj => (if ii.val = jj.val then (1 : ZMod p) else 0) + a ii.val jj.val

noncomputable def rRankVal {p q : Nat} (I J : Finset (Fin q))
    (a : Fin q → Fin q → ZMod p) : Nat :=
  Module.finrank (ZMod p)
    (LinearMap.range (Matrix.mulVecLin (Ymat I J a)))

def IsNbhdRight {p q : Nat} {K : Type} [Field K]
    (I I' J : Finset (Fin q)) (a : Fin q → Fin q → ZMod p)
    (x : {idx // idx ∈ I} → K) : Prop :=
  ∃ A : AffineSubspace K ({idx // idx ∈ I'} → K),
    (∀ x' : {idx // idx ∈ I'} → K, x' ∈ A ↔ ABEdge I I' J a x x') ∧
    Module.finrank K A.direction = rRankVal I J a

def IsNbhdLeft {p q : Nat} {K : Type} [Field K]
    (I I' J : Finset (Fin q)) (a : Fin q → Fin q → ZMod p)
    (x' : {idx // idx ∈ I'} → K) : Prop :=
  ∃ A : AffineSubspace K ({idx // idx ∈ I} → K),
    (∀ x : {idx // idx ∈ I} → K, x ∈ A ↔ ABEdge I I' J a x x') ∧
    Module.finrank K A.direction = rRankVal I J a

def claim_1 : Prop :=
  ∀ {p q r : Nat} {K : Type} [Field K]
    (Mmat : Matrix (Fin q) (Fin r) (ZMod p))
    (I I' J : Finset (Fin q))
    (a : Fin q → Fin q → ZMod p)
    (φ' : Fin q → Fin q × Fin p) (stem : Fin p)
    (UpPrime : (Fin q → Fin q × Fin p) → Prop)
    (Edge : Type) (Casc : Type)
    (fje : Edge → Fin q → K)
    (B : Edge → Edge → Prop)
    (CascadePred : Casc → Prop)
    (baseEdge : Casc → Edge),
    I.card = r →
    I'.card = r →
    (∀ idx : Fin q, idx ∈ J ↔ φ' idx = (idx, stem)) →
    J ⊆ I' →
    UpPrime φ' →
    (∀ idx : Fin q, idx ∈ I → ∀ col : Fin r,
      ∑ row : Fin q, a idx row * Mmat row col = 0) →
    (∀ e e' : Edge, B e e' ↔
      ∃ (c : Casc) (w : Fin q → K), CascadePred c ∧ baseEdge c = e' ∧
        (∀ idx : Fin q, idx ∈ I → fje e idx = w idx + dotK (a idx) w) ∧
        (∀ idx : Fin q, idx ∈ J → fje e' idx = w idx)) →
    (∀ e e' : Edge, B e e' →
      ABEdge I I' J a (fun ii : {idx // idx ∈ I} => fje e ii.val)
        (fun ii : {idx // idx ∈ I'} => fje e' ii.val)) ∧
    (∀ x : {idx // idx ∈ I} → K, IsNbhdRight I I' J a x) ∧
    (∀ x' : {idx // idx ∈ I'} → K, IsNbhdLeft I I' J a x')

end Audit.A3442s27
