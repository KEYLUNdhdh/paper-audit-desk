import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s17

def hamWeight {ι : Type*} {F : Type*} [Zero F] [DecidableEq F] [Fintype ι] (v : ι → F) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card
def isHermSelfOrth {ι : Type*} {F : Type*} [Field F] [Fintype ι] (q : ℕ)
    (C : Submodule F (ι → F)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∑ i, a i * b i ^ q = 0
def rowCode {k ι F : Type*} [Field F] (G : Matrix k ι F) : Submodule F (ι → F) :=
  Submodule.span F (Set.range fun i j => G i j)
def isParams {ι F : Type*} [Field F] [DecidableEq F] [Fintype ι] (C : Submodule F (ι → F))
    (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧ (∀ v ∈ C, v ≠ 0 → d ≤ hamWeight v) ∧
    ∃ v ∈ C, v ≠ 0 ∧ hamWeight v = d
def claim_1 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → 0 < m →
  ∀ F : Type*, ∀ (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
    Fintype.card F = (p ^ m) ^ 2 →
  ∀ (n k d : ℕ) (hk : k ≤ n) (P : Matrix (Fin k) (Fin (n - k)) F)
    (C : Submodule F ((Fin k ⊕ Fin (n - k)) → F)),
    C = rowCode (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) P) →
    isParams C k d →
    (isHermSelfOrth (p ^ m) C ↔
      P * (P.map fun x => x ^ (p ^ m)).transpose = -(1 : Matrix (Fin k) (Fin k) F))

end Audit.A3454s17
