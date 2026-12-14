import Mathlib

set_option autoImplicit false

namespace Audit.A3348s34

def binRat (n k : Nat) : Rat :=
  (Nat.choose n k : Rat)

def R1fun (q p k : Nat) : Rat :=
  -((-1 : Rat) ^ (k / p)) * binRat (q / p - 1) (k / p)

def R2fun (q p k : Nat) : Rat :=
  ∑ j ∈ Finset.range (k + 1), R1fun q p j

def Sfun (F : Type) [Field F] [DecidableEq F] (p q k : Nat) (t : F) : Rat :=
  ∑ i ∈ Finset.range (k + 1), if ((i % p : Nat) : F) = t then R1fun q p i else 0

def Nfun (F : Type) [Field F] [DecidableEq F] (D : Finset F) (k : Nat) (b : F) : Rat :=
  (((D.powersetCard k).filter (fun s => (∑ x ∈ s, x) = b)).card : Rat)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p : Nat) [Fact p.Prime] [CharP F p],
    2 < Fintype.card F →
    ∀ (k : Nat) (b : F), 1 ≤ k → k ≤ Fintype.card F - 2 →
      let q := Fintype.card F;
      Nfun F (Finset.univ \ {0, 1}) k b =
        (1 / (q : Rat)) * binRat (q - 2) k +
        (1 / (q : Rat)) * ((-1 : Rat) ^ k) * R2fun q p k -
        ((-1 : Rat) ^ k) * Sfun F p q k ((k : F) - b)

end Audit.A3348s34
