import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s9

def claim_1 : Prop :=
  ∀ {A ModA Sig Pres ι : Type} [Ring A] (sigma : Sig) (T : ModA)
    (Dsigma : ModA → Prop)
    (SurjectiveHom : Sig → ModA → Prop)
    (Perp1 : ModA → ModA → Prop)
    (CokernelOf : Sig → ModA → Prop)
    (EpiImageOf : ModA → ModA → Prop)
    (ExtensionOf : ModA → ModA → ModA → Prop)
    (PiMod : (ι → ModA) → ModA)
    (Shift : Pres → Pres)
    (PresentationOf : Pres → ModA → Prop)
    (HomZero : Sig → Pres → Prop),
    CokernelOf sigma T →
    (∀ X : ModA, Dsigma X ↔ SurjectiveHom sigma X) →
    ((∀ X Y : ModA, Dsigma Y → EpiImageOf X Y → Dsigma X) ∧
     (∀ X Y Z : ModA, Dsigma X → Dsigma Z → ExtensionOf X Y Z → Dsigma Y) ∧
     (∀ F : ι → ModA, (∀ i : ι, Dsigma (F i)) → Dsigma (PiMod F))) ∧
    ((∀ X : ModA, Dsigma X → Perp1 T X) ∧
     (∀ X : ModA, (Dsigma X ↔ ∃ omega : Pres, PresentationOf omega X ∧ HomZero sigma (Shift omega)) ∧
       (Dsigma X ↔ ∀ omega : Pres, PresentationOf omega X → HomZero sigma (Shift omega))))

end Audit.A2919s9
