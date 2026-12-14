import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s17

noncomputable def IsFracMatching {n : Nat} (F : Finset (Finset (Fin n)))
    (w : Finset (Fin n) -> Real) : Prop :=
  (∀ G ∈ F, 0 ≤ w G ∧ w G ≤ 1) ∧
  (∀ i : Fin n, (∑ G ∈ F.filter (fun G => i ∈ G), w G) ≤ 1)

noncomputable def nuStar {n : Nat} (F : Finset (Finset (Fin n))) : Real :=
  sSup {x : Real | ∃ w : Finset (Fin n) -> Real,
    IsFracMatching F w ∧ x = (∑ G ∈ F, w G)}

def deltaD {n : Nat} (d : Nat) (F : Finset (Finset (Fin n))) : Nat :=
  let A := (Finset.univ.powersetCard d).image
    (fun S => (F.filter (fun G => S ⊆ G)).card)
  if h : A.Nonempty then A.min' h else 0

noncomputable def mDStar (n k s d : Nat) : Nat :=
  Finset.univ.sup (fun F : Finset (Finset (Fin n)) =>
    if (∀ G ∈ F, G.card = k) ∧ nuStar F < ((s : Real) + 1) then
      deltaD d F
    else 0)

noncomputable def mStar (n k s : Nat) : Nat :=
  Finset.univ.sup (fun F : Finset (Finset (Fin n)) =>
    if (∀ G ∈ F, G.card = k) ∧ nuStar F < ((s : Real) + 1) then
      F.card
    else 0)

def claim_1 : Prop :=
  ∀ n k s d : Nat, 0 < n -> 0 < k -> 0 < s ->
    k * (s + 1) ≤ n -> d ≤ k - 1 ->
    mDStar n k s d ≤ mStar (n - d) (k - d) s

end Audit.A3526s17
