import Mathlib
import Audit.A2862
import Audit.A2862s5

set_option autoImplicit false

namespace Sub.S2862s5

theorem solution : Audit.A2862.claim_5 ↔ Audit.A2862s5.claim_1 := by
  have hs5false : ¬ Audit.A2862s5.claim_1 := by
    intro h
    obtain ⟨x, hx1, -, hx3⟩ := h 4 3
      (fun j => if j = 1 then {4} else if j = 2 then {3, 4} else if j = 3 then {2, 3, 4} else ∅)
      (fun j => j)
      (fun j => if j = 1 then 4 else if j = 2 then 3 else if j = 3 then 2 else 0)
      (fun _ => 0)
      (by norm_num)
      (by norm_num)
      (by decide)
      (by
        intro j hj1 hj2
        interval_cases j <;> decide)
      (by
        intro j hj1 hj2
        interval_cases j <;> decide)
      (by
        intro j hj1 hj2
        interval_cases j <;> decide)
      (by
        intro j hj1 hj2
        interval_cases j <;> decide)
      (by decide)
      (by decide)
      (by
        intro a b ha1 hab hb2
        exact hab)
    have hx3val : x 3 = 3 := by
      have hmem : (3 : ℕ) ∈
          (fun j => if j = 1 then ({4} : Finset ℕ) else if j = 2 then {3, 4} else if j = 3 then {2, 3, 4} else ∅) 2 \
            (fun j => if j = 1 then ({4} : Finset ℕ) else if j = 2 then {3, 4} else if j = 3 then {2, 3, 4} else ∅) (2 - 1) := by
        decide
      have htmp := hx1 2 (by norm_num) (by norm_num) 3 hmem
      norm_num at htmp
      exact htmp
    have hcon := congr_fun hx3 3
    norm_num [Audit.A2862s5.eVec] at hcon
    linarith
  constructor
  · intro h
    exact absurd h Audit.A2862.refute_claim_5
  · intro h
    exact absurd h hs5false

end Sub.S2862s5
