import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s22

def LocLe {k : Nat} {F : Type*} [Field F] (C : Set (Fin k → F)) (c : Fin k → F) (r : Nat) : Prop :=
  ∃ R : Set (Fin k → F), R ⊆ C ∧ R.Finite ∧ Set.ncard R ≤ r ∧ c ∈ Submodule.span F R
def LocEq {k : Nat} {F : Type*} [Field F] (C : Set (Fin k → F)) (c : Fin k → F) (r : Nat) : Prop :=
  LocLe C c r ∧ ∀ s : Nat, s < r → ¬ LocLe C c s
def PrimePower (q : Nat) : Prop :=
  ∃ p : Nat, p.Prime ∧ ∃ e : Nat, 0 < e ∧ q = p ^ e
def claim_1 : Prop :=
  ∀ (r k q n : Nat) (F : Type*) [Field F] [Fintype F],
    0 < r → 0 < k → r < k → r ∣ k → q ≥ r + 2 → PrimePower q →
    Fintype.card F = q → n = k + k / r + 2 →
    ∃ C : Set (Fin k → F), ∃ I : Set (Fin k → F),
      C.Finite ∧ I.Finite ∧ Set.ncard C = n ∧ Set.ncard I = k ∧ I ⊆ C ∧
      Submodule.span F I = ⊤ ∧ LinearIndependent F (fun i : Fin k => Pi.single i (1 : F)) ∧
      (∀ c ∈ I, LocLe C c r) ∧
      (∃ e : Fin k → (Fin k → F), (∀ i, e i = Pi.single i (1 : F)) ∧ Set.range e = I) ∧
      ∃ T : Set (Fin k → F), T ⊆ C \ I ∧ Set.ncard T = k / r ∧
        (∀ c ∈ T, LocEq C c r) ∧
        ∃ U : Set (Fin k → F), U ⊆ (C \ I) \ T ∧ Set.ncard U = 2 ∧
          (∀ c ∈ U, LocEq C c (k - k / r + 1))

end Audit.A3759s22
