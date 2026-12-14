import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1633s3

def dCount {K : Type*} [Field K] [Fintype K] [DecidableEq K] (f : K → K) (a b : K) : ℕ :=
  Fintype.card {x : K // f (x + a) - f x = b}

def diffUnif {K : Type*} [Field K] [Fintype K] [DecidableEq K] (f : K → K) : ℕ :=
  Finset.sup Finset.univ (fun a : K => if a = 0 then 0 else Finset.sup Finset.univ (fun b : K => dCount f a b))

def omegaBar {K : Type*} [Field K] [Fintype K] [DecidableEq K] (f : K → K) (i : ℕ) : ℕ :=
  Fintype.card {b : K // dCount f 1 b = i}

def claim_1 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], Odd p → 0 < n →
    ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K] [CharP K p],
      Fintype.card K = p ^ n →
      (p = 3 →
        diffUnif (fun x : K => x ^ (p ^ n - 2)) = 3 ∧
        omegaBar (fun x : K => x ^ (p ^ n - 2)) 0 = (3 ^ n - 1) / 2 ∧
        omegaBar (fun x : K => x ^ (p ^ n - 2)) 1 = 0 ∧
        omegaBar (fun x : K => x ^ (p ^ n - 2)) 2 = (3 ^ n - 3) / 2 ∧
        omegaBar (fun x : K => x ^ (p ^ n - 2)) 3 = 1) ∧
      (p ^ n % 3 = 2 →
        diffUnif (fun x : K => x ^ (p ^ n - 2)) = 2 ∧
        omegaBar (fun x : K => x ^ (p ^ n - 2)) 0 = (p ^ n - 1) / 2 ∧
        omegaBar (fun x : K => x ^ (p ^ n - 2)) 1 = 1 ∧
        omegaBar (fun x : K => x ^ (p ^ n - 2)) 2 = (p ^ n - 1) / 2) ∧
      (p ^ n % 3 = 1 →
        diffUnif (fun x : K => x ^ (p ^ n - 2)) = 4 ∧
        omegaBar (fun x : K => x ^ (p ^ n - 2)) 0 = (p ^ n + 1) / 2 ∧
        omegaBar (fun x : K => x ^ (p ^ n - 2)) 1 = 1 ∧
        omegaBar (fun x : K => x ^ (p ^ n - 2)) 2 = (p ^ n - 5) / 2 ∧
        omegaBar (fun x : K => x ^ (p ^ n - 2)) 3 = 0 ∧
        omegaBar (fun x : K => x ^ (p ^ n - 2)) 4 = 1)

end Audit.A1633s3
