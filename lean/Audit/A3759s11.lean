import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s11

def LocLE {n kk : ℕ} {K : Type} [Field K] (c : Fin n → Fin kk → K) (i : Fin n) (r : ℕ) : Prop :=
  ∃ R : Finset (Fin n), i ∉ R ∧ R.card ≤ r ∧ c i ∈ Submodule.span K (c '' ↑R)

def InfoLoc {n kk r : ℕ} {K : Type} [Field K] (c : Fin n → Fin kk → K) : Prop :=
  ∃ I : Finset (Fin n), Submodule.span K (c '' ↑I) = ⊤ ∧ ∀ i ∈ I, LocLE c i r

def DistanceD {n kk d : ℕ} {K : Type} [Field K] (c : Fin n → Fin kk → K) : Prop :=
  ∀ S : Finset (Fin n), Submodule.span K (c '' ↑S) ≠ ⊤ → S.card + d ≤ n

def Systematic {n kk : ℕ} {K : Type} [Field K] (c : Fin n → Fin kk → K) : Prop :=
  ∃ f : Fin kk → Fin n, Function.Injective f ∧ ∀ j : Fin kk, c (f j) = Pi.single j 1

def LocEq {n kk : ℕ} {K : Type} [Field K] (c : Fin n → Fin kk → K) (i : Fin n) (r : ℕ) : Prop :=
  LocLE c i r ∧ ∀ s : ℕ, s < r → ¬ LocLE c i s

def claim_1 : Prop :=
  ∀ (n kk r d : ℕ) (K : Type) [Field K] (c : Fin n → Fin kk → K),
    d < r + 3 → r < kk → r ∣ kk →
    Systematic c → InfoLoc (r := r) c → DistanceD (d := d) c →
    n = kk + kk / r + d - 2 →
    ∃ f : Fin kk → Fin n,
      Function.Injective f ∧ (∀ j : Fin kk, c (f j) = Pi.single j 1) ∧
      ∃ P1 P2 : Finset (Fin n),
        P1.card = kk / r ∧ P2.card = d - 2 ∧
        Disjoint P1 P2 ∧
        Disjoint P1 (Finset.image f Finset.univ) ∧
        Disjoint P2 (Finset.image f Finset.univ) ∧
        (∀ i ∈ P1, LocEq c i r) ∧
        (∀ i ∈ P2, ∀ s : ℕ,
          (s : ℤ) < (kk : ℤ) - (((kk / r : ℕ) : ℤ) - 1) * ((d : ℤ) - 3) →
          ¬ LocLE c i s)

end Audit.A3759s11
