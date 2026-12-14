import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3418s8

noncomputable def character (N : Nat) (gamma x : Fin N) : Complex :=
  Complex.exp (((2 * Real.pi) * (x.val : Real)) * Complex.I)

noncomputable def bohrSet (N : Nat) (Gamma : Finset (Fin N)) (w : Fin N → Real) : Finset (Fin N) :=
  Finset.univ.filter (fun x => ∀ gamma ∈ Gamma, ‖1 - character N gamma x‖ < w gamma)

noncomputable def wedge (N : Nat) (Gamma Gamma' : Finset (Fin N)) (rho rho' : Fin N → Real)
    (gamma : Fin N) : Real :=
  if hgamma' : gamma ∈ Gamma' then
    if hgamma : gamma ∈ Gamma then min (rho gamma) (rho' gamma) else rho' gamma
  else rho gamma

def claim_1 : Prop :=
  ∀ (N : Nat) (hN : N.Prime)
    (Gamma Gamma' : Finset (Fin N))
    (rho rho' : Fin N → Real)
    (B : Finset (Fin N))
    (hB : B = bohrSet N Gamma rho)
    (d : Nat)
    (hd : d = Gamma.card)
    (hrho : ∀ gamma ∈ Gamma, 0 ≤ rho gamma ∧ rho gamma ≤ 2)
    (hrho' : ∀ gamma' ∈ Gamma', 0 ≤ rho' gamma' ∧ rho' gamma' ≤ 2),
    (bohrSet N (Gamma ∪ Gamma') (wedge N Gamma Gamma' rho rho')).card
        ≥ (Gamma'.prod fun gamma' => rho' gamma' / 4) * B.card
    ∧ ∀ lam : Real, 0 < lam → lam ≤ 1 →
        ∃ C : Real, 0 < C ∧
          (bohrSet N Gamma (fun gamma => lam * rho gamma)).card
            ≥ (lam ^ (C * d)) * B.card

end Audit.A3418s8
