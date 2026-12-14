import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s14

def HasCompleteBehavior {Xi Omega : Type} {TX TO : ℕ → Type}
    (typXi : (n : ℕ) → (Fin n → Xi) → TX n) (typOmega : (n : ℕ) → (Fin n → Omega) → TO n)
    (f : Xi → Omega) : Prop :=
  ∀ n, ∃ g : TX n → TO n, ∀ a : Fin n → Xi,
    typOmega n (fun i => f (a i)) = g (typXi n a)
def claim_1 : Prop :=
  ∀ (Xi Omega : Type) (TX TO : ℕ → Type)
    (typXi : (n : ℕ) → (Fin n → Xi) → TX n) (typOmega : (n : ℕ) → (Fin n → Omega) → TO n)
    (f : Xi → Omega), HasCompleteBehavior typXi typOmega f →
    ∃ G : ∀ n, TX n → TO n, ∀ n (a : Fin n → Xi),
      typOmega n (fun i => f (a i)) = G n (typXi n a)

end Audit.A3422s14
