import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3137s1

def claim_1 : Prop :=
  ∀ (q m n k r : ℕ) (F E : Type) [Field F] [Field E] [Algebra F E],
    0 < m → 0 < n → k < n → r ≤ n → r ≤ n - k - 1 →
    ∀ (α : E)
      (H : Matrix (Fin (n - k - 1)) (Fin n) E)
      (Cm : Matrix (Fin r) (Fin n) F)
      (Sm : Matrix (Fin m) (Fin r) F)
      (ev : Fin n → E),
      LinearIndependent F (fun i : Fin m => α ^ (i.val)) →
      Module.finrank F E = m →
      (ev = fun j => ∑ i : Fin m, ∑ t : Fin r,
        α ^ (i.val) * algebraMap F E (Sm i t) * algebraMap F E (Cm t j)) →
      Module.finrank F (Submodule.span F (Set.range ev)) = r →
      (∀ t : Fin (n - k - 1), ∑ j : Fin n, ev j * H t j = 0) →
      ∀ s : Fin r → Fin (n - k - 1), Function.Injective s →
        Matrix.det (Matrix.of (fun i j =>
          ∑ l : Fin n, algebraMap F E (Cm i l) * H (s j) l)) = 0

end Audit.A3137s1
