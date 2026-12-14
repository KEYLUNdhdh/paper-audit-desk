import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s5

def cDerivative {F : Type*} [AddGroup F] [Mul F] (c : F) (a : F) (f : F → F) (x : F) : F :=
  f (x + a) - c * f x

def cDelta {F : Type*} [Fintype F] [DecidableEq F] [AddGroup F] [Mul F] (c : F) (f : F → F) : ℕ :=
  Finset.sup (Finset.univ ×ˢ Finset.univ) (fun (a, b) =>
    Finset.card (Finset.filter (fun x => cDerivative c a f x = b) Finset.univ))

def isPcN {F : Type*} [Fintype F] [DecidableEq F] [AddGroup F] [Mul F] (c : F) (f : F → F) : Prop :=
  cDelta c f = 1

def isZeroLinearStructure {F : Type*} [AddGroup F] (γ : F) (f : F → F) : Prop :=
  ∀ x : F, f (x + γ) - f x = 0

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (q : ℕ)
    (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    (hq : Fintype.card Fq = q)
    (c : Fq) (hc : c ≠ 1)
    (G : Fq → Fq) (hG : isPcN c G)
    (f : Fq → ZMod p)
    (γ : Fq),
    let f_ext : Fq → Fq := fun x => algebraMap (ZMod p) Fq (f x)
    let cDf : Fq → Fq → Fq := fun a x => f_ext (x + a) - c * f_ext x
    let G_plus_γf : Fq → Fq := fun x => G x + γ * f_ext x
    isPcN c G_plus_γf ↔
      ((p = 2 →
        ∀ (a : Fq),
          ∃ (invD : Fq → Fq),
            Function.LeftInverse invD (cDerivative c a G) ∧
            Function.RightInverse invD (cDerivative c a G) ∧
            isZeroLinearStructure γ ((cDf a) ∘ invD)) ∧
      (p % 2 = 1 →
        ∀ (lam : Fq) (β : (ZMod p)ˣ),
          Algebra.trace (ZMod p) Fq (γ * lam) = (β : ZMod p) →
          ∀ (a : Fq),
            ∃ (Ha : Fq → Fq),
              (∀ x, cDf a x = algebraMap (ZMod p) Fq (Algebra.trace (ZMod p) Fq (Ha x))) ∧
              ∃ (invD : Fq → Fq),
                Function.LeftInverse invD (cDerivative c a G) ∧
                Function.RightInverse invD (cDerivative c a G) ∧
                let Ra := Ha ∘ invD
                ∀ (ζ : ℂ), IsPrimitiveRoot ζ p →
                  ∑ y : Fq, ζ ^ (Algebra.trace (ZMod p) Fq ((algebraMap (ZMod p) Fq (β : ZMod p)) * Ra y + lam * y)).val = 0))

end Audit.A3475s5
