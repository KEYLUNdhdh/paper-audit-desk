import Mathlib

set_option autoImplicit false

namespace Audit.A2823s6

noncomputable def PrimePower (q : Nat) : Prop :=
  ∃ p : Nat, Nat.Prime p ∧ ∃ n : Nat, q = p ^ n

noncomputable def FBasis (F K : Type) [Field F] [Field K] [Algebra F K]
    (m : Nat) (G : Fin m → K) : Prop :=
  (∀ x : K, ∃ c : Fin m → F, x = ∑ i, c i • G i) ∧
  (∀ c : Fin m → F, (∑ i, c i • G i = 0) →
    ∀ i, c i = 0)

noncomputable def OrthogonalBases (F K : Type) [Field F] [Field K] [Algebra F K]
    (m : Nat) (G G' : Fin m → K) : Prop :=
  FBasis F K m G ∧ FBasis F K m G' ∧
  ∀ i j : Fin m,
    Algebra.trace F K (G' i * G j) = if i = j then 1 else 0

noncomputable def AssociatedMatrix (F K : Type) [Field F] [Field K] [Algebra F K]
    (k m : Nat) (G : Fin m → K) (α : Fin k → K)
    (N : Matrix (Fin k) (Fin m) F) : Prop :=
  ∀ i : Fin k,
    (∑ j : Fin m, N i j • G j) = α i

noncomputable def AssociatedCode (F K : Type) [Field F] [Field K] [Algebra F K]
    (k m : Nat) (G : Fin m → K) (C : Set (Fin k → K)) :
    Set (Matrix (Fin k) (Fin m) F) :=
  {N | ∃ α : Fin k → K, α ∈ C ∧ AssociatedMatrix F K k m G α N}

noncomputable def GabidulinDual (F K : Type) [Field F] [Field K] [Algebra F K]
    (k : Nat) (C : Set (Fin k → K)) : Set (Fin k → K) :=
  {β | ∀ α ∈ C, (∑ i, α i * β i) = 0}

noncomputable def DelsarteInner (F : Type) [Field F]
    (k m : Nat) (N P : Matrix (Fin k) (Fin m) F) : F :=
  ∑ i : Fin k, ∑ j : Fin m, N i j * P i j

noncomputable def DelsarteDual (F : Type) [Field F]
    (k m : Nat) (C : Set (Matrix (Fin k) (Fin m) F)) :
    Set (Matrix (Fin k) (Fin m) F) :=
  {P | ∀ N ∈ C, DelsarteInner F k m N P = 0}

noncomputable def GabidulinRank (F K : Type) [Field F] [Field K] [Algebra F K]
    (k : Nat) (α : Fin k → K) : Nat :=
  Module.finrank F (Submodule.span F (Set.range (fun i : Fin k => α i)))

noncomputable def RankDistribution (X : Type) [Fintype X]
    (S : Set X) (rank : X → Nat) (i : Nat) : Nat :=
  Nat.card {x ∈ S | rank x = i}

def claim_1 : Prop :=
  ∀ (F K : Type) [Field F] [Field K] [Algebra F K]
    [Fintype F] [Fintype K]
    (q k m : Nat),
    Nat.card F = q ∧ Nat.card K = q ^ m ∧
    PrimePower q ∧ 0 < k ∧ 0 < m →
    ∀ (C : Submodule K (Fin k → K))
      (G G' : Fin m → K),
      OrthogonalBases F K m G G' →
      AssociatedCode F K k m G' (GabidulinDual F K k (↑C)) =
        DelsarteDual F k m (AssociatedCode F K k m G (↑C)) →
      ∀ i : Nat,
        RankDistribution (Fin k → K) (↑C)
            (GabidulinRank F K k) i =
          RankDistribution (Matrix (Fin k) (Fin m) F)
            (AssociatedCode F K k m G (↑C))
            (fun N => Matrix.rank N) i ∧
        RankDistribution (Fin k → K)
            (GabidulinDual F K k (↑C))
            (GabidulinRank F K k) i =
          RankDistribution (Matrix (Fin k) (Fin m) F)
            (DelsarteDual F k m (AssociatedCode F K k m G (↑C)))
            (fun N => Matrix.rank N) i

end Audit.A2823s6
