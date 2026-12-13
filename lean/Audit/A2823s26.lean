import Mathlib

set_option autoImplicit false

namespace Audit.A2823s26

def n4 (r h : ℕ) : ℕ :=
  if h = 1 then
    if r = 0 then 1
    else if r = 1 then 2283
    else if r = 2 then 381780
    else 3810240
  else if h = 2 then
    if r = 0 then 1
    else if r = 1 then 1515
    else if r = 2 then 336468
    else 3856320
  else
    if r = 0 then 1
    else if r = 1 then 132
    else if r = 2 then 337428
    else 3855552

def claim_1 : Prop :=
  ∀ h r : ℕ, h ≤ 3 ∧ r ≤ 3 →
    n4 r h =
      if h = 1 then
        if r = 0 then 1
        else if r = 1 then 2283
        else if r = 2 then 381780
        else 3810240
      else if h = 2 then
        if r = 0 then 1
        else if r = 1 then 1515
        else if r = 2 then 336468
        else 3856320
      else
        if r = 0 then 1
        else if r = 1 then 132
        else if r = 2 then 337428
        else 3855552

end Audit.A2823s26
