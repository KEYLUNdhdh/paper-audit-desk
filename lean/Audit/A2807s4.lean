import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2807s4

universe u

structure LemmaSetting (I : Type u) where
  k : Type u
  instField : Field k
  χ : (I → ℤ) → (I → ℤ) → k
  U_plus : Type u
  instRing : Ring U_plus
  instAlg : Algebra k U_plus
  U_p_plus : Type u
  instRingP : Ring U_p_plus
  instAlgP : Algebra k U_p_plus
  p : I
  E_p : U_p_plus
  II : Ideal U_p_plus
  Q : Type u
  instRingQ : Ring Q
  instAlgQ : Algebra k Q
  proj : U_p_plus →+* Q
  kerProj : ∀ x : U_p_plus, proj x = 0 ↔ x ∈ II
  ad : U_p_plus → U_p_plus → U_p_plus
  adQ : Q → Q → Q
  adE_p : Q → Q
  compat : ∀ x y : U_p_plus, proj (ad x y) = adQ (proj x) (proj y)
  compatE : ∀ x : U_p_plus, proj (ad E_p x) = adE_p (proj x)
  bracket : Q → Q → Q
  deg : Q → (I → ℤ)
  α : I → (I → ℤ)
  α_basis : ∀ i j : I, α i j = @ite ℤ (j = i) (Classical.propDecidable _) 1 0
  nondeg : ∀ x : Q, ∀ i : I, 0 ≤ deg x i

def claim_1 : Prop :=
  ∀ (I : Type u) (D : LemmaSetting I),
    letI := D.instField
    letI := D.instRing
    letI := D.instAlg
    letI := D.instRingP
    letI := D.instAlgP
    letI := D.instRingQ
    letI := D.instAlgQ
    ∀ (Y Z : D.Q) (β γ : I → ℤ),
      D.deg Y = β → D.deg Z = γ → D.adE_p Y = 0 →
      (D.bracket (D.adE_p Z) Y = D.adE_p (D.bracket Z Y)) ∧
      (D.χ (D.α D.p) β * D.χ β (D.α D.p) = 1 →
        D.χ (D.α D.p) β • D.bracket Y (D.adE_p Z) = D.adE_p (D.bracket Y Z))

end Audit.A2807s4
