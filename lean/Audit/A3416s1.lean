import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s1

def IsMDSCode (n : ℕ) (E : Type) [Field E] (C : Submodule E (Fin n → E)) : Prop :=
  ∀ S : Finset (Fin n), S.card = Module.finrank E C →
    ∀ c ∈ C, ∀ d ∈ C, (∀ i ∈ S, c i = d i) → c = d

def InDualCode (n : ℕ) (E : Type) [Field E] (C : Submodule E (Fin n → E)) (x : Fin n → E) : Prop :=
  ∀ c ∈ C, ∑ i : Fin n, x i * c i = 0

def HasLinearRepair (n b : ℕ) (E : Type) [Field E] (F : Subfield E)
    (C : Submodule E (Fin n → E)) (i : Fin n) : Prop :=
  ∃ (download : ({j // j ≠ i} → E) →ₗ[↥F] (Fin b → ↥F)),
    ∃ (decode : (Fin b → ↥F) →ₗ[↥F] E),
      ∀ c ∈ C, decode (download (fun j => c j.1)) = c i

def claim_1 : Prop :=
  ∀ (n l b : ℕ) (E : Type) [Field E] [Finite E] (F : Subfield E),
    Module.finrank ↥F E = l →
    ∀ (C : Submodule E (Fin n → E)), IsMDSCode n E C →
    ∀ i : Fin n,
      (HasLinearRepair n b E F C i ↔
        ∃ P : Finset (Fin n → E), P.card = l ∧
          (∀ x ∈ P, InDualCode n E C x) ∧
          Module.finrank ↥F (Submodule.span ↥F {y : E | ∃ x ∈ P, x i = y}) = l ∧
          b ≥ ∑ j ∈ Finset.univ \ {i},
            Module.finrank ↥F (Submodule.span ↥F {y : E | ∃ x ∈ P, x j = y}))

end Audit.A3416s1
