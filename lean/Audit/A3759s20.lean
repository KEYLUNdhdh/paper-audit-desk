import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s20

def dotv {r : ℕ} {F : Type} [Field F] [DecidableEq F] (p y : Fin r → F) : F :=
  ∑ j : Fin r, p j * y j
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F], ∀ (r : ℕ) (hr : 0 < r),
    ∀ p0 p1 p2 : Fin r → F,
      (∀ j, p0 j ≠ 0) → (∀ j, p1 j ≠ 0) → (∀ j, p2 j ≠ 0) →
      (∃ E : (Fin r → F) → Fin (r + 3) → F,
        ∀ y : Fin r → F, E y =
          Fin.addCases y (fun s : Fin 3 =>
            if s = 0 then dotv p0 y else if s = 1 then dotv p1 y else dotv p2 y)) →
      ∃ α : Fin r → F, (∀ j, α j ≠ 0) ∧
        p1 = (∑ j : Fin r, if j.val + 1 < r then α j • Pi.single j (1 : F) else 0) +
          α ⟨r - 1, Nat.sub_lt hr (by norm_num)⟩ • p2

end Audit.A3759s20
