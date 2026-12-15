import Mathlib
import Audit.A3065
import Audit.A3065s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3065s3

theorem zero_of_all_trace_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ X : Matrix (Fin n) (Fin n) ℂ, Matrix.trace (X * M) = 0) : M = 0 := by
  ext i j
  have hi := h (Matrix.of fun a b => if a = j ∧ b = i then (1 : ℂ) else 0)
  have hcalc : Matrix.trace ((Matrix.of fun a b => if a = j ∧ b = i then (1 : ℂ) else 0) * M) = M i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  rw [hcalc] at hi
  simpa using hi

theorem zero_of_all_trace_mul_right {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ X : Matrix (Fin n) (Fin n) ℂ, Matrix.trace (M * X) = 0) : M = 0 :=
  zero_of_all_trace_mul (fun X => by
    rw [Matrix.trace_mul_comm X M]
    exact h X)

theorem trace_rotate {n : ℕ} (P Q R : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (P * (Q * R)) = Matrix.trace ((R * P) * Q) := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (P * Q) R, ← Matrix.mul_assoc]

theorem trace_comm_one {n : ℕ} (P X Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (P * (X * Q - Q * X)) = Matrix.trace ((Q * P - P * Q) * X) := by
  simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.sub_mul]
  rw [trace_rotate P X Q, ← Matrix.mul_assoc P Q X]

theorem trace_comm_two {n : ℕ} (P Q X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (P * (Q * X - X * Q)) = Matrix.trace ((P * Q - Q * P) * X) := by
  simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.sub_mul]
  rw [← Matrix.mul_assoc P Q X, trace_rotate P X Q]

theorem deriv_eq_zero_iff {n : ℕ} (A B C X₁ X₂ X₃ : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℂ => Audit.A3065.trW3 n (A + t • X₁, B + t • X₂, C + t • X₃)) 0 0 ↔
      Matrix.trace (X₁ * (B * C - C * B) + A * (X₂ * C - C * X₂) +
        A * (B * X₃ - X₃ * B)) = 0 := by
  set C0 := Matrix.trace (A * (B * C - C * B)) with hC0
  set L := Matrix.trace (X₁ * (B * C - C * B) + A * (X₂ * C - C * X₂) +
    A * (B * X₃ - X₃ * B)) with hL
  set C2 := Matrix.trace (X₁ * (X₂ * C - C * X₂) + X₁ * (B * X₃ - X₃ * B) +
    A * (X₂ * X₃ - X₃ * X₂)) with hC2
  set C3 := Matrix.trace (X₁ * (X₂ * X₃ - X₃ * X₂)) with hC3
  have hexp : (fun t : ℂ => Audit.A3065.trW3 n (A + t • X₁, B + t • X₂, C + t • X₃)) =
      fun t : ℂ => C0 + t * L + t ^ 2 * C2 + t ^ 3 * C3 := by
    funext t
    simp only [Audit.A3065.trW3, Audit.A3065.matComm, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hC0, hL, hC2, hC3]
    ring
  have hder : HasDerivAt (fun t : ℂ => C0 + t * L + t ^ 2 * C2 + t ^ 3 * C3) L 0 := by
    have e0 : HasDerivAt (fun _t : ℂ => C0) 0 0 := hasDerivAt_const 0 C0
    have e1 : HasDerivAt (fun t : ℂ => t * L) L 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const L
    have e2 : HasDerivAt (fun t : ℂ => t ^ 2 * C2) 0 0 := by
      have hh := (hasDerivAt_pow 2 (0 : ℂ)).mul_const C2
      simpa using hh
    have e3 : HasDerivAt (fun t : ℂ => t ^ 3 * C3) 0 0 := by
      have hh := (hasDerivAt_pow 3 (0 : ℂ)).mul_const C3
      simpa using hh
    have hh := ((e0.add e1).add e2).add e3
    simp only [zero_add, add_zero] at hh
    exact hh
  constructor
  · intro hd
    rw [hexp] at hd
    exact HasDerivAt.unique hder hd
  · intro hL0
    rw [hexp]
    simpa only [hL0] using hder

theorem traceLin_iff_comm {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℂ) :
    (∀ X₁ X₂ X₃ : Matrix (Fin n) (Fin n) ℂ,
      Matrix.trace (X₁ * (B * C - C * B) + A * (X₂ * C - C * X₂) +
        A * (B * X₃ - X₃ * B)) = 0) ↔
      (A * B = B * A ∧ B * C = C * B ∧ A * C = C * A) := by
  constructor
  · intro h
    have hAB : A * B = B * A := by
      have h' : ∀ X : Matrix (Fin n) (Fin n) ℂ, Matrix.trace ((A * B - B * A) * X) = 0 := by
        intro X
        have hx := h 0 0 X
        simpa [trace_comm_two] using hx
      exact sub_eq_zero.mp (zero_of_all_trace_mul_right h')
    have hBC : B * C = C * B := by
      have h' : ∀ X : Matrix (Fin n) (Fin n) ℂ, Matrix.trace (X * (B * C - C * B)) = 0 := by
        intro X
        have hx := h X 0 0
        simpa using hx
      exact sub_eq_zero.mp (zero_of_all_trace_mul h')
    have hAC : A * C = C * A := by
      have h' : ∀ X : Matrix (Fin n) (Fin n) ℂ, Matrix.trace ((C * A - A * C) * X) = 0 := by
        intro X
        have hx := h 0 X 0
        simpa [trace_comm_one] using hx
      exact (sub_eq_zero.mp (zero_of_all_trace_mul_right h')).symm
    exact ⟨hAB, hBC, hAC⟩
  · intro hcomm
    obtain ⟨hAB, hBC, hAC⟩ := hcomm
    intro X₁ X₂ X₃
    have h1 : Matrix.trace (X₁ * (B * C - C * B)) = 0 := by
      rw [sub_eq_zero.mpr hBC]
      simp
    have h2 : Matrix.trace (A * (X₂ * C - C * X₂)) = 0 := by
      rw [trace_comm_one A X₂ C, sub_eq_zero.mpr hAC.symm]
      simp
    have h3 : Matrix.trace (A * (B * X₃ - X₃ * B)) = 0 := by
      rw [trace_comm_two A B X₃, sub_eq_zero.mpr hAB]
      simp
    simp [Matrix.trace_add, h1, h2, h3]

theorem crit_iff_comm {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℂ) :
    (∀ X₁ X₂ X₃ : Matrix (Fin n) (Fin n) ℂ,
      Matrix.trace (X₃ * (A * B - B * A) + C * (X₁ * B - B * X₁) +
        C * (A * X₂ - X₂ * A)) = 0) ↔
      (A * B = B * A ∧ B * C = C * B ∧ A * C = C * A) := by
  constructor
  · intro h
    have hAB : A * B = B * A := by
      have h' : ∀ X : Matrix (Fin n) (Fin n) ℂ, Matrix.trace (X * (A * B - B * A)) = 0 := by
        intro X
        have hx := h 0 0 X
        simpa using hx
      exact sub_eq_zero.mp (zero_of_all_trace_mul h')
    have hBC : B * C = C * B := by
      have h' : ∀ X : Matrix (Fin n) (Fin n) ℂ, Matrix.trace ((B * C - C * B) * X) = 0 := by
        intro X
        have hx := h X 0 0
        simpa [trace_comm_one] using hx
      exact sub_eq_zero.mp (zero_of_all_trace_mul_right h')
    have hAC : A * C = C * A := by
      have h' : ∀ X : Matrix (Fin n) (Fin n) ℂ, Matrix.trace ((C * A - A * C) * X) = 0 := by
        intro X
        have hx := h 0 X 0
        simpa [trace_comm_two] using hx
      exact (sub_eq_zero.mp (zero_of_all_trace_mul_right h')).symm
    exact ⟨hAB, hBC, hAC⟩
  · intro hcomm
    obtain ⟨hAB, hBC, hAC⟩ := hcomm
    intro X₁ X₂ X₃
    have h1 : Matrix.trace (X₃ * (A * B - B * A)) = 0 := by
      rw [sub_eq_zero.mpr hAB]
      simp
    have h2 : Matrix.trace (C * (X₁ * B - B * X₁)) = 0 := by
      rw [trace_comm_one C X₁ B, sub_eq_zero.mpr hBC]
      simp
    have h3 : Matrix.trace (C * (A * X₂ - X₂ * A)) = 0 := by
      rw [trace_comm_two C A X₂, sub_eq_zero.mpr hAC.symm]
      simp
    simp [Matrix.trace_add, h1, h2, h3]

theorem solution : Audit.A3065.claim_3 ↔ Audit.A3065s3.claim_1 := by
  constructor
  · intro h3 n
    ext B
    have ht : ∀ A : Matrix (Fin n) (Fin n) ℂ,
        Audit.A3065s3.traceMatrix n A = Matrix.trace A := fun A => rfl
    simp only [Audit.A3065s3.criticalLocus, Audit.A3065s3.firstMatrix,
      Audit.A3065s3.secondMatrix, Audit.A3065s3.thirdMatrix, Set.mem_setOf_eq, ht]
    exact crit_iff_comm B.1 B.2.1 B.2.2
  · intro h1 n B
    constructor
    · intro hd
      have hlin : ∀ X₁ X₂ X₃ : Matrix (Fin n) (Fin n) ℂ,
          Matrix.trace (X₁ * (B.2.1 * B.2.2 - B.2.2 * B.2.1) +
            B.1 * (X₂ * B.2.2 - B.2.2 * X₂) + B.1 * (B.2.1 * X₃ - X₃ * B.2.1)) = 0 := by
        intro X₁ X₂ X₃
        exact (deriv_eq_zero_iff B.1 B.2.1 B.2.2 X₁ X₂ X₃).mp (hd X₁ X₂ X₃)
      have hcomm := (traceLin_iff_comm B.1 B.2.1 B.2.2).mp hlin
      have g1 : B.1 * B.2.1 - B.2.1 * B.1 = 0 := sub_eq_zero.mpr hcomm.1
      have g2 : B.2.1 * B.2.2 - B.2.2 * B.2.1 = 0 := sub_eq_zero.mpr hcomm.2.1
      have g3 : B.1 * B.2.2 - B.2.2 * B.1 = 0 := sub_eq_zero.mpr hcomm.2.2
      exact ⟨g1, g2, g3⟩
    · intro hm
      have hm1 : B.1 * B.2.1 - B.2.1 * B.1 = 0 := hm.1
      have hm2 : B.2.1 * B.2.2 - B.2.2 * B.2.1 = 0 := hm.2.1
      have hm3 : B.1 * B.2.2 - B.2.2 * B.1 = 0 := hm.2.2
      have hcomm : B.1 * B.2.1 = B.2.1 * B.1 ∧ B.2.1 * B.2.2 = B.2.2 * B.2.1 ∧
          B.1 * B.2.2 = B.2.2 * B.1 := by
        refine ⟨?_, ?_, ?_⟩
        · exact sub_eq_zero.mp hm1
        · exact sub_eq_zero.mp hm2
        · exact sub_eq_zero.mp hm3
      have hlin := (traceLin_iff_comm B.1 B.2.1 B.2.2).mpr hcomm
      intro X₁ X₂ X₃
      exact (deriv_eq_zero_iff B.1 B.2.1 B.2.2 X₁ X₂ X₃).mpr (hlin X₁ X₂ X₃)

end Sub.S3065s3
