import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s6

noncomputable def assocMat (K L : Type*) [Field K] [Field L] [Algebra K L] {k m : ℕ}
    (e : (Fin m → K) ≃ₗ[K] L) (α : Fin k → L) : Matrix (Fin k) (Fin m) K :=
  fun i j => e.symm (α i) j

noncomputable def delsarteAssoc (K L : Type*) [Field K] [Field L] [Algebra K L] {k m : ℕ}
    (e : (Fin m → K) ≃ₗ[K] L) (S : Set (Fin k → L)) : Set (Matrix (Fin k) (Fin m) K) :=
  {M | ∃ α ∈ S, assocMat K L e α = M}

noncomputable def gabDual (K L : Type*) [Field K] [Field L] [Algebra K L] {k : ℕ}
    (C : Submodule L (Fin k → L)) : Set (Fin k → L) :=
  {β | ∀ α ∈ C, ∑ i, α i * β i = 0}

noncomputable def delsDual (K : Type*) [Field K] {k m : ℕ}
    (S : Set (Matrix (Fin k) (Fin m) K)) : Set (Matrix (Fin k) (Fin m) K) :=
  {N | ∀ M ∈ S, (M * N.transpose).trace = 0}

noncomputable def gabRank (K L : Type*) [Field K] [Field L] [Algebra K L] {k : ℕ}
    (α : Fin k → L) : ℕ :=
  Module.finrank K (Submodule.span K (Set.range α))

noncomputable def matRank (K : Type*) [Field K] {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) K) : ℕ :=
  Module.finrank K (LinearMap.range M.mulVecLin)

noncomputable def rankDistGab (K L : Type*) [Field K] [Field L] [Algebra K L] {k : ℕ}
    (S : Set (Fin k → L)) (i : ℕ) : ℕ :=
  Nat.card {α // α ∈ S ∧ gabRank K L α = i}

noncomputable def rankDistDels (K : Type*) [Field K] {k m : ℕ}
    (S : Set (Matrix (Fin k) (Fin m) K)) (i : ℕ) : ℕ :=
  Nat.card {M // M ∈ S ∧ matRank K M = i}

def stdVec (K : Type*) [Zero K] [One K] {m : ℕ} (i : Fin m) : Fin m → K :=
  Function.update 0 i 1

def claim_1 : Prop :=
  ∀ (k m : ℕ), 0 < k → 0 < m →
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [Finite K] [Finite L],
  (∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ Nat.card K = p ^ e) →
  ∀ (G G' : (Fin m → K) ≃ₗ[K] L),
  (∀ i j : Fin m, Algebra.trace K L (G' (stdVec K i) * G (stdVec K j)) = if i = j then 1 else 0) →
  ∀ (C : Submodule L (Fin k → L)),
    delsarteAssoc K L G' (gabDual K L C) = delsDual K (delsarteAssoc K L G (C : Set (Fin k → L))) ∧
    (∀ i : ℕ, rankDistGab K L (C : Set (Fin k → L)) i =
      rankDistDels K (delsarteAssoc K L G (C : Set (Fin k → L))) i) ∧
    (∀ i : ℕ, rankDistGab K L (gabDual K L C) i =
      rankDistDels K (delsDual K (delsarteAssoc K L G (C : Set (Fin k → L)))) i)

end Audit.A2823s6
