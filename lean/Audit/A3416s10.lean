import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s10

noncomputable def dimSpan2 (F E : Type*) [Field F] [Field E] [Algebra F E] (s : Set E) : ℕ :=
  Module.finrank F (Submodule.span F s)
noncomputable def claim_1 : Prop :=
  ∀ (E F : Type*) [Field E] [Field F] [Algebra F E] (m n l : ℕ)
    (A : Fin m → Fin n → E), Module.finrank F E = l →
    Module.finrank F (Submodule.span F (Set.range fun i => A i)) ≤
      ∑ j : Fin n, dimSpan2 F E (Set.range fun i => A i j) ∧
    (Module.finrank F (Submodule.span F (Set.range fun i => A i)) =
      ∑ j : Fin n, dimSpan2 F E (Set.range fun i => A i j) →
      ∀ J : Finset (Fin n),
        Module.finrank F (Submodule.span F (Set.range fun i => fun j : ↥J => A i j.1)) =
          ∑ j ∈ J, dimSpan2 F E (Set.range fun i => A i j))

end Audit.A3416s10
