import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s5

open Finset Matrix Module Submodule

def orthBases {m : ℕ} {F E : Type*} [Field F] [Field E] [Algebra F E]
    (G G' : Basis (Fin m) F E) : Prop :=
  ∀ i j, Algebra.trace F E (G' i * G j) = if i = j then 1 else 0

def claim_1 : Prop :=
  ∀ (q m : ℕ) (F E : Type*) [Field F] [Field E] [Algebra F E] [Fintype F] [Fintype E]
    [FiniteDimensional F E],
    IsPrimePow q → 0 < m → Fintype.card F = q → Module.finrank F E = m →
    ∀ G : Basis (Fin m) F E, ∃! G' : Basis (Fin m) F E, orthBases G G'

end Audit.A2823s5
