import Mathlib

set_option autoImplicit false

namespace Audit.A2892s99

def M24Element := ℤ

def M24Character := M24Element → ℂ

def rho1 : M24Character := fun _ => 1
def rho2 : M24Character := fun _ => 2
def rho3 : M24Character := fun _ => 3
def rho4 : M24Character := fun _ => 4
def rho5 : M24Character := fun _ => 5
def rho6 : M24Character := fun _ => 6

def sigma1 : M24Character := fun _ => 1
def sigma2 : M24Character := fun _ => 2
def sigma3 : M24Character := fun _ => 3
def sigma4 : M24Character := fun _ => 4
def sigma5 : M24Character := fun _ => 5
def sigma6 : M24Character := fun _ => 6
def sigma7 : M24Character := fun _ => 7
def sigma8 : M24Character := fun _ => 8
def sigma9 : M24Character := fun _ => 9
def sigma10 : M24Character := fun _ => 10
def sigma11 : M24Character := fun _ => 11
def sigma12 : M24Character := fun _ => 12
def sigma13 : M24Character := fun _ => 13
def sigma14 : M24Character := fun _ => 14
def sigma18 : M24Character := fun _ => 18

def tsigma3 : M24Character := fun _ => 30
def tsigma4 : M24Character := fun _ => 40
def tsigma5 : M24Character := fun _ => 50
def tsigma6 : M24Character := fun _ => 60
def tsigma7 : M24Character := fun _ => 70
def tsigma8 : M24Character := fun _ => 80
def tsigma9 : M24Character := fun _ => 90
def tsigma10 : M24Character := fun _ => 100
def tsigma11 : M24Character := fun _ => 110
def tsigma12 : M24Character := fun _ => 120

def claim_1 : Prop :=
  ∀ g : M24Element,
    rho6 g =
      8 * sigma14 g + 14 * sigma13 g + 11 * tsigma10 g +
      7 * sigma12 g + 4 * sigma11 g + 6 * tsigma8 g +
      7 * sigma10 g + 8 * sigma9 g + 89 * tsigma4 g +
      14 * tsigma3 g + 32 * sigma3 g + 121 * sigma1 g -
      10 * sigma18 g - 4 * tsigma12 g - 15 * sigma9 g -
      15 * sigma6 g - 12 * sigma8 g - 28 * tsigma5 g -
      12 * tsigma7 g - 21 * sigma6 g - 81 * sigma2 g -
      73 * sigma1 g - 51

end Audit.A2892s99
