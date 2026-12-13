import Mathlib

set_option autoImplicit false

namespace Audit.A2892s101

-- Restriction identity for conjugate rho_7 (as printed, page 31)
-- The printed formula preserves two separate sigma_9-tilde terms: +25 and -41 (uncombined).

/-- The Co_0 irreps indexed 1..20 (sigma) and 1..12 (tilde sigma). -/
def sigma : ℕ → ℕ → ℤ
  | i, j => if j = i then 1 else 0

/-- The tilde sigma basis elements (spinor Co_0 irreps). -/
def tsigma : ℕ → ℕ → ℤ
  | i, j => if j = i then 1 else 0

/-- The restriction of conjugate rho_7 to M_24 expressed as a Co_0 virtual representation,
    exactly as printed (with +25 tsigma_9 and -41 tsigma_9 kept separate). -/
def rho7bar_restriction : (ℕ → ℤ) → (ℕ → ℤ) → ℤ := fun sigma_coeffs tsigma_coeffs =>
  sigma_coeffs 17 + sigma_coeffs 14
  + 41 * sigma_coeffs 13 + 39 * sigma_coeffs 12
  + 25 * tsigma_coeffs 9          -- first sigma_9-tilde term (printed)
  + 12 * sigma_coeffs 11 + 23 * tsigma_coeffs 8
  + 39 * sigma_coeffs 10 + 27 * sigma_coeffs 9
  + 2 * sigma_coeffs 5 + 307 * tsigma_coeffs 4 + 40 * tsigma_coeffs 3
  + 181 * sigma_coeffs 3 + 343 * tsigma_coeffs 1
  - 28 * sigma_coeffs 18 - 12 * tsigma_coeffs 12
  - 41 * tsigma_coeffs 9          -- second sigma_9-tilde term (printed, NOT combined with above)
  - 47 * tsigma_coeffs 6 - 52 * sigma_coeffs 8 - 31 * tsigma_coeffs 5
  - 61 * sigma_coeffs 7 - 49 * sigma_coeffs 6 - 278 * sigma_coeffs 2 - 155 * sigma_coeffs 1 - 85

/-- The printed identity: overline(rho_7) equals the following Co_0 virtual character.
    The coefficient of tsigma_9 is 25 + (-41) = -16 when combined, but the paper prints them separately. -/
def claim_1 : Prop :=
  -- The formula as printed has two tsigma_9 entries: +25 and -41
  -- If we evaluate at the standard basis where tsigma 9 = 1 and all others = 0:
  rho7bar_restriction (fun _ => 0) (fun j => if j = 9 then 1 else 0) = 25 + (-41)
  ∧
  -- All sigma coefficients as printed:
  rho7bar_restriction (fun j => if j = 17 then 1 else if j = 14 then 1 else if j = 13 then 1 else if j = 12 then 1 else if j = 11 then 1 else if j = 10 then 1 else if j = 9 then 1 else if j = 5 then 1 else if j = 3 then 1 else if j = 18 then 1 else if j = 8 then 1 else if j = 7 then 1 else if j = 6 then 1 else if j = 2 then 1 else if j = 1 then 1 else 0) (fun _ => 0)
    = 1 + 1 + 41 + 39 + 12 + 39 + 27 + 2 + 181 - 28 - 52 - 61 - 49 - 278 - 155 - 85

end Audit.A2892s101
