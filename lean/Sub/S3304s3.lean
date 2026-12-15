import Mathlib
import Audit.A3304
import Audit.A3304s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3304s3

theorem solution : Audit.A3304.claim_3 ↔ Audit.A3304s3.claim_1 := by
  constructor
  · intro h m
    obtain ⟨ε, hεpos, hε⟩ := h m
    refine ⟨(ε : ℝ), by exact_mod_cast hεpos, ?_⟩
    intro n hn U hU
    obtain ⟨hcard, hdense⟩ := hU
    have hUq : Audit.A3304.InU n m ε U := ⟨hcard, fun i hi => by
      have hc := hdense i hi
      unfold Audit.A3304s3.binomial at hc
      exact_mod_cast hc⟩
    obtain ⟨φ, hmem, hinj, hiff⟩ := (hε n hn).1 U hUq
    refine ⟨⟨φ, hinj, hmem, fun A B => (hiff A B).symm⟩, ?_⟩
    intro D hD
    obtain ⟨hcardD, hdenseD⟩ := hD
    have hDq : Audit.A3304.InD n m ε D := ⟨hcardD, fun i hi => by
      have hc := hdenseD i hi
      unfold Audit.A3304s3.binomial at hc
      exact_mod_cast hc⟩
    obtain ⟨φ, hmem, hinj, hiff⟩ := (hε n hn).2 D hDq
    exact ⟨φ, hinj, hmem, fun A B => (hiff B A).symm⟩
  · intro h m
    obtain ⟨eps, hepspos, hp⟩ := h m
    obtain ⟨ε, hεposR, hεlt⟩ := exists_rat_btwn hepspos
    refine ⟨ε, by exact_mod_cast hεposR, ?_⟩
    intro n hn
    constructor
    · intro U hU
      obtain ⟨hcard, hdense⟩ := hU
      have hge : ∀ i : ℕ, i ≤ m →
          ((1 - eps) * (Audit.A3304s3.binomial n i) : ℝ) ≤
            (((U.filter (fun A => A.card = i)).card : ℕ) : ℝ) := by
        intro i hi
        have hrat := hdense i hi
        have hcast : (1 - (ε : ℝ)) * ((n.choose i : ℕ) : ℝ) ≤
            (((U.filter (fun A => A.card = i)).card : ℕ) : ℝ) := by
          exact_mod_cast hrat
        unfold Audit.A3304s3.binomial
        have hnonneg : (0 : ℝ) ≤ ((n.choose i : ℕ) : ℝ) := by positivity
        have hle : (1 - eps) * ((n.choose i : ℕ) : ℝ) ≤
            (1 - (ε : ℝ)) * ((n.choose i : ℕ) : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hnonneg
          linarith [hεlt.le]
        exact le_trans hle hcast
      have hreal : Audit.A3304s3.isUDense n m eps U := ⟨hcard, hge⟩
      obtain ⟨φ, hinj, hmem, hiff⟩ := (hp n hn U hreal).1
      exact ⟨φ, hmem, hinj, fun A B => (hiff A B).symm⟩
    · intro D hD
      obtain ⟨hcard, hdense⟩ := hD
      have hge : ∀ i : ℕ, i ≤ m →
          ((1 - eps) * (Audit.A3304s3.binomial n i) : ℝ) ≤
            (((D.filter (fun A => A.card = i)).card : ℕ) : ℝ) := by
        intro i hi
        have hrat := hdense i hi
        have hcast : (1 - (ε : ℝ)) * ((n.choose i : ℕ) : ℝ) ≤
            (((D.filter (fun A => A.card = i)).card : ℕ) : ℝ) := by
          exact_mod_cast hrat
        unfold Audit.A3304s3.binomial
        have hnonneg : (0 : ℝ) ≤ ((n.choose i : ℕ) : ℝ) := by positivity
        have hle : (1 - eps) * ((n.choose i : ℕ) : ℝ) ≤
            (1 - (ε : ℝ)) * ((n.choose i : ℕ) : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hnonneg
          linarith [hεlt.le]
        exact le_trans hle hcast
      have hrealU : Audit.A3304s3.isUDense n m eps D := ⟨hcard, hge⟩
      have hrealD : Audit.A3304s3.isDDense n m eps D := ⟨hcard, hge⟩
      obtain ⟨φ, hinj, hmem, hiff⟩ := (hp n hn D hrealU).2 D hrealD
      exact ⟨φ, hmem, hinj, fun A B => (hiff B A).symm⟩

end Sub.S3304s3
