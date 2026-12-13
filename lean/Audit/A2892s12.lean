import Mathlib

set_option autoImplicit false

namespace Audit.A2892s12

def table4Rho : List Nat := [1, 1, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
def table4N : List Nat := [720, 720, 120, 720, 240, 144, 144, 720, 360, 720, 180, 18, 240, 120, 120, 16]
def table4MDiv6 : List Nat := [288, 288, 48, 288, 96, 48, 48, 288, 144, 288, 72, 6, 96, 48, 48, 48]
def gamma0Index16 : Nat := 16 * 3 / 2
def maTable4Last : Prop := table4N.getLast (by decide) = 2 ^ 4 ∧ table4MDiv6.getLast (by decide) = 48 ∧ gamma0Index16 = 24 ∧ gamma0Index16 / 6 = 4 ∧ table4MDiv6.getLast (by decide) ≠ gamma0Index16 / 6
def claim_1 : Prop := table4Rho = [1, 1, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] ∧ table4N = [2 ^ 4 * 3 ^ 2 * 5, 2 ^ 4 * 3 ^ 2 * 5, 2 ^ 3 * 3 * 5, 2 ^ 4 * 3 ^ 2 * 5, 2 ^ 4 * 3 * 5, 2 ^ 4 * 3 ^ 2, 2 ^ 4 * 3 ^ 2, 2 ^ 4 * 3 ^ 2 * 5, 2 ^ 3 * 3 ^ 2 * 5, 2 ^ 4 * 3 ^ 2 * 5, 2 ^ 2 * 3 ^ 2 * 5, 2 * 3 ^ 2, 2 ^ 4 * 3 * 5, 2 ^ 3 * 3 * 5, 2 ^ 3 * 3 * 5, 2 ^ 4] ∧ table4MDiv6 = [288, 288, 48, 288, 96, 48, 48, 288, 144, 288, 72, 6, 96, 48, 48, 48] ∧ maTable4Last

end Audit.A2892s12
