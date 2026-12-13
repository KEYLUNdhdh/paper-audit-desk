import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

set_option autoImplicit false

namespace Audit.A3111

theorem sign_sq {k : ℕ} (π : Equiv.Perm (Fin k)) : ((Equiv.Perm.sign π : ℤˣ) : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

theorem perm_sq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (π₁ π₂ : Equiv.Perm (Fin k)) :
    ((A.submatrix π₁ π₂).det) ^ 2 = A.det ^ 2 := by
  have h : A.submatrix ⇑π₁ ⇑π₂ = (A.submatrix ⇑π₁ id).submatrix id ⇑π₂ := by
    rw [Matrix.submatrix_submatrix]; rfl
  rw [h, Matrix.det_permute', Matrix.det_permute]
  have h1 := sign_sq π₁
  have h2 := sign_sq π₂
  simp only [sq] at h1 h2
  have h3 : (((Equiv.Perm.sign π₂ : ℤˣ) : ℝ) * (((Equiv.Perm.sign π₁ : ℤˣ) : ℝ) * A.det)) *
      (((Equiv.Perm.sign π₂ : ℤˣ) : ℝ) * (((Equiv.Perm.sign π₁ : ℤˣ) : ℝ) * A.det)) =
      (((Equiv.Perm.sign π₂ : ℤˣ) : ℝ) * ((Equiv.Perm.sign π₂ : ℤˣ) : ℝ)) *
        (((Equiv.Perm.sign π₁ : ℤˣ) : ℝ) * ((Equiv.Perm.sign π₁ : ℤˣ) : ℝ)) * (A.det * A.det) := by
    ring
  rw [pow_succ, pow_one, pow_succ, pow_one]
  rw [h3, h1, h2, one_mul, one_mul]

/-- 若有一组行只在一组更少的列上非零，则行列式为零 -/
theorem det_eq_zero_of_row_support {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (P C : Finset (Fin k))
    (h : C.card < P.card) (hz : ∀ i ∈ P, ∀ j ∉ C, A i j = 0) : A.det = 0 := by
  rw [Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨i, hiP, hiC⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (s := C.image σ) (t := P) (by
      rw [Finset.card_image_of_injective C σ.injective]; exact h)
  simp only [Finset.mem_image] at hiC
  have htC : σ.symm i ∉ C := by
    intro hc
    exact hiC ⟨σ.symm i, hc, σ.apply_symm_apply i⟩
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) ?_)
  rw [σ.apply_symm_apply]
  exact hz i hiP _ htC

/-- 长为 k 的圈上顶点 i 与边 j 的关联关系（第 j 条边连接第 j 个与第 j+1 个顶点） -/
def cycleEntry (k : ℕ) (i j : Fin k) : ℝ :=
  if ((i : ℕ) = (j : ℕ) ∨ ((i : ℕ) = (j : ℕ) + 1 ∧ (j : ℕ) + 1 < k) ∨
      ((j : ℕ) + 1 = k ∧ (i : ℕ) = 0) : Prop) then 1 else 0

theorem det_cycleMat (r : ℕ) :
    (Matrix.of fun (i j : Fin (r + 3)) => cycleEntry (r + 3) i j).det = 1 + (-1) ^ (r + 4) := by
  classical
  set A : Matrix (Fin (r + 3)) (Fin (r + 3)) ℝ :=
    Matrix.of fun i j => cycleEntry (r + 3) i j with hA
  have hAe : ∀ i j : Fin (r + 3), A i j = cycleEntry (r + 3) i j := fun i j => rfl
  have e0 : ∀ j : Fin (r + 3),
      cycleEntry (r + 3) 0 j = if (j : ℕ) = 0 ∨ (j : ℕ) = r + 2 then (1 : ℝ) else 0 := by
    intro j
    have hj := Fin.isLt j
    simp only [cycleEntry, Fin.val_zero, Nat.zero_ne_add_one, false_and, and_true, false_or]
    simp [eq_comm]
  have eM1 : ∀ i j : Fin (r + 2), cycleEntry (r + 3) i.succ j.succ =
      (if (i : ℕ) = (j : ℕ) ∨ ((i : ℕ) = (j : ℕ) + 1 ∧ (j : ℕ) < r + 1) then (1 : ℝ) else 0) := by
    intro i j
    have hi := Fin.isLt i
    have hj := Fin.isLt j
    simp only [cycleEntry, Fin.val_succ]
    congr 1 <;> first | apply propext; omega | omega
  have eM2 : ∀ i j : Fin (r + 2), cycleEntry (r + 3) i.succ j.castSucc =
      (if (i : ℕ) = (j : ℕ) ∨ (j : ℕ) = (i : ℕ) + 1 then (1 : ℝ) else 0) := by
    intro i j
    have hi := Fin.isLt i
    have hj := Fin.isLt j
    simp only [cycleEntry, Fin.val_succ, Fin.val_castSucc]
    congr 1 <;> first | apply propext; omega | omega
  have h00 : A 0 0 = 1 := by rw [hAe, e0]; simp
  have h0l : A 0 (Fin.last (r + 2)) = 1 := by rw [hAe, e0]; simp
  have h0z : ∀ j : Fin (r + 3), (j : ℕ) ≠ 0 → (j : ℕ) ≠ r + 2 → A 0 j = 0 := by
    intro j hj hj'
    rw [hAe, e0]; simp [hj, hj']
  have hM1 : (A.submatrix (Fin.succ : Fin (r + 2) → Fin (r + 3)) Fin.succ).det = 1 := by
    have e : A.submatrix (Fin.succ : Fin (r + 2) → Fin (r + 3)) Fin.succ =
        Matrix.of fun (i j : Fin (r + 2)) =>
          (if (i : ℕ) = (j : ℕ) ∨ ((i : ℕ) = (j : ℕ) + 1 ∧ (j : ℕ) < r + 1) then (1 : ℝ) else 0) := by
      ext i j
      simp only [Matrix.submatrix_apply, hAe, Matrix.of_apply]
      exact eM1 i j
    rw [e]
    refine (Matrix.det_of_isLowerTriangular _ ?_).trans ?_
    · intro i j hij
      simp only [OrderDual.toDual_lt_toDual, id_eq] at hij
      simp only [Matrix.of_apply, id_eq]
      have hc : ¬ ((i : ℕ) = (j : ℕ) ∨ ((i : ℕ) = (j : ℕ) + 1 ∧ (j : ℕ) < r + 1)) := by omega
      exact if_neg hc
    · simp
  have hM2 : (A.submatrix (Fin.succ : Fin (r + 2) → Fin (r + 3)) Fin.castSucc).det = 1 := by
    have e : A.submatrix (Fin.succ : Fin (r + 2) → Fin (r + 3)) Fin.castSucc =
        Matrix.of fun (i j : Fin (r + 2)) =>
          (if (i : ℕ) = (j : ℕ) ∨ (j : ℕ) = (i : ℕ) + 1 then (1 : ℝ) else 0) := by
      ext i j
      simp only [Matrix.submatrix_apply, hAe, Matrix.of_apply]
      exact eM2 i j
    rw [e]
    refine (Matrix.det_of_isUpperTriangular ?_).trans ?_
    · intro i j hij
      simp only [id_eq] at hij
      simp only [Matrix.of_apply, id_eq]
      have hc : ¬ ((i : ℕ) = (j : ℕ) ∨ (j : ℕ) = (i : ℕ) + 1) := by omega
      exact if_neg hc
    · simp
  have hs : ((Fin.last (r + 1) : Fin (r + 2)).succ : Fin (r + 3)) = Fin.last (r + 2) :=
    Fin.ext rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Finset.sum_eq_single_of_mem (Fin.last (r + 1)) (Finset.mem_univ _)]
  · rw [hs, Fin.succAbove_last, Fin.succAbove_zero, h00, h0l, hM1, hM2]
    simp only [Fin.val_zero, Fin.val_last, pow_zero, one_pow, one_mul, mul_one]
    rw [pow_add, pow_add]
    ring
  · intro b _ hb
    have hb1 : ((b.succ : Fin (r + 3)) : ℕ) ≠ 0 := by
      have h1 : ((b.succ : Fin (r + 3)) : ℕ) = (b : ℕ) + 1 := rfl
      rw [h1]
      simp
    have hb2 : ((b.succ : Fin (r + 3)) : ℕ) ≠ r + 2 := by
      have h1 : ((b.succ : Fin (r + 3)) : ℕ) = (b : ℕ) + 1 := rfl
      rw [h1]
      have := Fin.isLt b
      have hbne : b.val ≠ r + 1 := fun h => hb (Fin.ext h)
      omega
    rw [h0z b.succ hb1 hb2]
    simp

/-- 列子矩阵的行列式：列按 S 的递增编号 -/
def detCols {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) (h : S.card = m) : ℝ :=
  (A.submatrix id (fun j => (S.orderIsoOfFin h j : Fin n))).det

/-- 由 S 和置换 π 给出的单射 -/
def mkInj {n m : ℕ} (S : Finset (Fin n)) (h : S.card = m) (π : Equiv.Perm (Fin m)) : Fin m → Fin n :=
  fun i => (S.orderIsoOfFin h (π i) : Fin n)

theorem mkInj_injective {n m : ℕ} (S : Finset (Fin n)) (h : S.card = m) (π : Equiv.Perm (Fin m)) :
    Function.Injective (mkInj S h π) := by
  intro x y hxy
  have h2 : ((S.orderIsoOfFin h).toEquiv) (π x) = ((S.orderIsoOfFin h).toEquiv) (π y) :=
    Subtype.ext hxy
  exact π.injective ((S.orderIsoOfFin h).toEquiv.injective h2)

theorem mkInj_inj2 {n m : ℕ} (S : Finset (Fin n)) (h : S.card = m) (π π' : Equiv.Perm (Fin m))
    (he : mkInj S h π = mkInj S h π') : π = π' := by
  ext t
  have h2 : ((S.orderIsoOfFin h).toEquiv) (π t) = ((S.orderIsoOfFin h).toEquiv) (π' t) :=
    Subtype.ext (congrFun he t)
  exact congrArg Fin.val ((S.orderIsoOfFin h).toEquiv.injective h2)

theorem mem_of_mkInj {n m : ℕ} (S : Finset (Fin n)) (h : S.card = m) (π : Equiv.Perm (Fin m)) :
    ∀ x, x ∈ Set.range (mkInj S h π) ↔ x ∈ S := by
  intro x
  simp only [Set.mem_range, mkInj]
  constructor
  · rintro ⟨i, hi⟩
    rw [← hi]
    exact ((S.orderIsoOfFin h) (π i)).property
  · intro hx
    refine ⟨π.symm ((S.orderIsoOfFin h).symm ⟨x, hx⟩), ?_⟩
    simp

theorem card_image_of_inj {n m : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f) :
    (Finset.univ.image f).card = m := by
  rw [Finset.card_image_of_injective Finset.univ hf, Finset.card_univ, Fintype.card_fin]

theorem inj_eq_mkInj {n m : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f) :
    ∃ π : Equiv.Perm (Fin m), f = mkInj (Finset.univ.image f) (card_image_of_inj f hf) π := by
  set S := Finset.univ.image f with hS
  set o := S.orderIsoOfFin (card_image_of_inj f hf) with ho
  have hmem : ∀ i : Fin m, f i ∈ S := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
  set g : Fin m → Fin m := fun i => (o.symm ⟨f i, hmem i⟩ : Fin m) with hg
  have hginj : Function.Injective g := by
    intro x y hxy
    apply hf
    have h3 : (o.symm ⟨f x, hmem x⟩ : Fin m) = o.symm ⟨f y, hmem y⟩ := hxy
    have h4 : (⟨f x, hmem x⟩ : ↥S) = ⟨f y, hmem y⟩ := o.symm.toEquiv.injective h3
    exact congrArg Subtype.val h4
  refine ⟨Equiv.ofBijective g (hginj.bijective_of_finite), funext fun i => ?_⟩
  show f i = ↑(o ((Equiv.ofBijective g _) i))
  rw [Equiv.ofBijective_apply, hg]
  simp

/-- 取逆作为置换之间的等价 -/
def permInvEquiv (m : ℕ) : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) :=
  ⟨fun π => π⁻¹, fun π => π⁻¹, fun _ => inv_inv _, fun _ => inv_inv _⟩

theorem coe_permInvEquiv (m : ℕ) (π : Equiv.Perm (Fin m)) :
    ((permInvEquiv m π : Equiv.Perm (Fin m))) = π⁻¹ := by simp [permInvEquiv]

theorem detCols_eq_sum {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) (h : S.card = m) :
    detCols A S h = ∑ π : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign π : ℤˣ) : ℝ) * ∏ i, A i (mkInj S h π i) := by
  rw [detCols, Matrix.det_apply']
  refine (Fintype.sum_equiv (permInvEquiv m) _ _ ?_).symm
  intro σ
  rw [coe_permInvEquiv]
  have h0 : (∏ i, A.submatrix id (fun j => (S.orderIsoOfFin h j : Fin n)) (σ⁻¹ i) i) =
      ∏ i, A i (mkInj S h σ i) := by
    refine (Finset.prod_equiv σ ?_ ?_).symm
    · intro i; simp
    · intro i _
      simp [mkInj]
  rw [h0, Equiv.Perm.sign_inv]

/-- 柯西–比内公式 -/
theorem cauchy_binet {n m : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A * Matrix.transpose B).det =
      ∑ S : {S : Finset (Fin n) // S.card = m}, detCols A S.1 S.2 * detCols B S.1 S.2 := by
  classical
  -- 按列选取 f 的那一项
  set F : (Fin m → Fin n) → ℝ :=
    fun f => (∏ i, A i (f i)) * (Matrix.of fun (i j : Fin m) => B i (f j)).det with hF
  have hstep : (A * Matrix.transpose B).det = ∑ f : Fin m → Fin n, F f := by
    rw [← Matrix.det_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.det_apply']
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [hF, Matrix.det_apply', Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  have hzero : ∀ f : Fin m → Fin n, ¬ Function.Injective f → F f = 0 := by
    intro f hf
    rw [Function.not_injective_iff] at hf
    obtain ⟨x, y, hxy, hne⟩ := hf
    refine mul_eq_zero_of_right _ ?_
    refine Matrix.det_zero_of_column_eq hne ?_
    intro k
    simp [hxy]
  have hsplit : ∑ f : Fin m → Fin n, F f =
      ∑ f ∈ Finset.univ.filter (fun f => Function.Injective f), F f := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : Function.Injective f
    · simp [hf]
    · simp [hf, hzero f hf]
  have hterm : ∀ (S : {S : Finset (Fin n) // S.card = m}) (π : Equiv.Perm (Fin m)),
      (((Equiv.Perm.sign π : ℤˣ) : ℝ) * (∏ i, A i (mkInj S.1 S.2 π i))) * detCols B S.1 S.2
        = F (mkInj S.1 S.2 π) := by
    intro S π
    have hcol : (Matrix.of fun (i j : Fin m) => B i (mkInj S.1 S.2 π j)) =
        (Matrix.of fun (i j : Fin m) => B i ((S.1.orderIsoOfFin S.2 j : Fin n))).submatrix id π := by
      ext i j; simp [mkInj]
    have hdet : (Matrix.of fun (i j : Fin m) => B i (mkInj S.1 S.2 π j)).det =
        ((Equiv.Perm.sign π : ℤˣ) : ℝ) * detCols B S.1 S.2 := by
      rw [hcol, Matrix.det_permute']
      rfl
    simp only [hF]
    rw [hdet]
    ring
  have hgroup : ∑ S : {S : Finset (Fin n) // S.card = m}, detCols A S.1 S.2 * detCols B S.1 S.2 =
      ∑ f ∈ Finset.univ.filter (fun f => Function.Injective f), F f := by
    have hprod : ∑ S : {S : Finset (Fin n) // S.card = m}, detCols A S.1 S.2 * detCols B S.1 S.2 =
        ∑ p : {S : Finset (Fin n) // S.card = m} × Equiv.Perm (Fin m),
            (((Equiv.Perm.sign p.2 : ℤˣ) : ℝ) * (∏ i, A i (mkInj p.1.1 p.1.2 p.2 i))) *
              detCols B p.1.1 p.1.2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [detCols_eq_sum A S.1 S.2, Finset.sum_mul]
    rw [hprod]
    refine Finset.sum_nbij
      (fun p : {S : Finset (Fin n) // S.card = m} × Equiv.Perm (Fin m) => mkInj p.1.1 p.1.2 p.2)
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, mkInj_injective _ _ _⟩) ?_ ?_ ?_
    · intro p hp q hq hpq
      rcases p with ⟨⟨Sp, hpp⟩, πp⟩
      rcases q with ⟨⟨Sq, hqq⟩, πq⟩
      have hpq' : mkInj Sp hpp πp = mkInj Sq hqq πq := hpq
      have hS : Sp = Sq := by
        refine Finset.ext fun x => ?_
        rw [← mem_of_mkInj Sp hpp πp x, ← mem_of_mkInj Sq hqq πq x, hpq']
      subst Sq
      exact Prod.ext (Subtype.ext rfl) (mkInj_inj2 Sp hpp πp πq hpq')
    · intro f hf
      obtain ⟨π, hπ⟩ := inj_eq_mkInj f (Finset.mem_filter.mp hf).2
      refine ⟨⟨⟨Finset.univ.image f, card_image_of_inj f (Finset.mem_filter.mp hf).2⟩, π⟩,
        Finset.mem_univ _, ?_⟩
      exact hπ.symm
    · intro p _
      exact hterm p.1 p.2
  rw [hstep, hsplit, hgroup]


abbrev GM (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ

def SimpleN {n m} (N : GM n m) : Prop :=
  (∀ j, ∃ a b : Fin n, a ≠ b ∧ ∀ i, N i j = if i = a ∨ i = b then 1 else 0) ∧
  Function.Injective N.col

def degN {n m} (N : GM n m) : GM n n :=
  Matrix.diagonal fun i => ∑ j, N i j

def adjN {n m} (N : GM n m) : GM n n :=
  Matrix.of fun i k => if i = k then 0 else ∑ j, N i j * N k j

def qN {n m} (N : GM n m) := degN N + adjN N
def lN {n m} (N : GM n m) := degN N - adjN N

theorem qprod {n m} {N : GM n m} (h : SimpleN N) : qN N = N * N.transpose := by
  ext i k
  by_cases hik : i = k
  · subst k
    simp [qN,degN,adjN,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨a,b,_,hm⟩ := h.1 j
    rw [hm]
    split <;> norm_num
  · simp [qN,degN,adjN,Matrix.mul_apply,hik]

abbrev Picks (m k : ℕ) := {S : Finset (Fin m) // S.card = k}

def pickN {n m k} (N : GM n m) (S : Picks m k) : GM n k :=
  N.submatrix id (fun j => (S.val.orderIsoOfFin S.property j : Fin m))

def dropN {n m} (N : GM (n+1) m) (i : Fin (n+1)) : GM n m :=
  N.submatrix i.succAbove id

def minorN {n} (Q : GM (n+1) (n+1)) (i : Fin (n+1)) : GM n n :=
  Q.submatrix i.succAbove i.succAbove

def claim_5 : Prop := ∀ n m, m ≤ n → ∀ A B : GM m n,
  (A * B.transpose).det = ∑ S : Picks n m, (pickN A S).det * (pickN B S).det

theorem prove_claim_5 : claim_5 := fun _ _ _ A B => cauchy_binet A B

theorem squaresN {n m} (N : GM n m) :
    (N * N.transpose).det = ∑ S : Picks m n, (pickN N S).det ^ 2 := by
  simp only [sq]
  exact cauchy_binet N N

def claim_6 : Prop := ∀ n m, 1 ≤ n → n ≤ m → ∀ N : GM (n+1) m, SimpleN N →
  qN N = N * N.transpose ∧ ∀ i, minorN (qN N) i = dropN N i * (dropN N i).transpose ∧
    (minorN (qN N) i).det = (dropN N i * (dropN N i).transpose).det ∧
    (minorN (qN N) i).det = ∑ S : Picks m n, (pickN (dropN N i) S).det ^ 2

theorem prove_claim_6 : claim_6 := by
  intro n m _ _ N h
  refine ⟨qprod h, fun i => ?_⟩
  have hh : minorN (qN N) i = dropN N i * (dropN N i).transpose := by
    rw [qprod h]
    exact Matrix.submatrix_mul _ _ _ id _ Function.bijective_id
  exact ⟨hh, congrArg Matrix.det hh, (congrArg Matrix.det hh).trans (squaresN _)⟩

def cycleN (r : ℕ) : GM (r+3) (r+3) := Matrix.of (cycleEntry (r+3))

def relabelN {n} (A B : GM n n) : Prop :=
  ∃ p q : Equiv.Perm (Fin n), A.submatrix p q = B

theorem relabelSq {n} {A B : GM n n} (h : relabelN A B) : A.det ^ 2 = B.det ^ 2 := by
  obtain ⟨p,q,rfl⟩ := h
  exact (perm_sq A p q).symm

def claim_8 : Prop := ∀ r (N : GM (r+3) (r+3)), relabelN N (cycleN r) →
  (Odd (r+3) → N.det = 2 ∨ N.det = -2) ∧ (Even (r+3) → N.det = 0)

theorem cycleSq (r : ℕ) : (cycleN r).det ^ 2 = if Even (r+3) then 0 else 4 := by
  unfold cycleN
  rw [det_cycleMat]
  split
  · rename_i he
    rw [show r+4 = r+3+1 by omega, pow_succ (-1 : ℝ) (r+3), he.neg_one_pow]
    norm_num
  · rename_i ho
    rw [show r+4 = r+3+1 by omega, pow_succ (-1 : ℝ) (r+3), (Nat.not_even_iff_odd.mp ho).neg_one_pow]
    norm_num

theorem prove_claim_8 : claim_8 := by
  intro r N h
  have hs := (relabelSq h).trans (cycleSq r)
  constructor
  · intro ho
    rw [if_neg (Nat.not_even_iff_odd.mpr ho)] at hs
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by norm_num; exact hs)
  · intro he
    rw [if_pos he] at hs
    exact sq_eq_zero_iff.mp hs

def rootedN {n} (A : GM n n) : Prop :=
  ∃ p q : Equiv.Perm (Fin n), (A.submatrix p q).IsUpperTriangular ∧
    ∀ i, A (p i) (q i) = 1

def treeN {n} (N : GM (n+1) n) := SimpleN N ∧ ∀ i, rootedN (dropN N i)

def claim_10 : Prop := ∀ n, 1 ≤ n → ∀ N : GM (n+1) n, treeN N →
  ∀ i, (dropN N i).det = 1 ∨ (dropN N i).det = -1

theorem rootSq {n} {A : GM n n} (h : rootedN A) : A.det ^ 2 = 1 := by
  obtain ⟨p,q,ht,hd⟩ := h
  rw [← perm_sq A p q, Matrix.det_of_isUpperTriangular ht]
  simp [Matrix.submatrix_apply, hd]

theorem prove_claim_10 : claim_10 := by
  intro n _ N h i
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [rootSq (h.2 i), one_pow]

def pawN : GM 4 4 := !![1,0,0,0;1,1,0,1;0,1,1,0;0,0,1,1]
def pawQn : GM 4 4 := !![1,1,0,0;1,3,1,1;0,1,2,1;0,1,1,2]

def claim_4 : Prop := qN pawN = pawQn ∧ (minorN (qN pawN) 0).det = 7 ∧
  (7 : ℝ) ≠ 3 ∧ ∀ i : Fin 4, i ≠ 0 → (minorN (qN pawN) i).det = 3

theorem prove_claim_4 : claim_4 := by
  have h : qN pawN = pawQn := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [qN,pawN,pawQn,degN,adjN,Matrix.diagonal_apply,Fin.sum_univ_succ]
  unfold claim_4
  rw [h]
  refine ⟨rfl, ?_, by norm_num, ?_⟩
  · norm_num [minorN,pawQn,Matrix.det_fin_three,Fin.succAbove]
  · intro i hi
    fin_cases i <;> norm_num [minorN,pawQn,Matrix.det_fin_three,Fin.succAbove] at *



def linkedN {n m} (N : GM n m) (i k : Fin n) :=
  i ≠ k ∧ ∃ j, N i j = 1 ∧ N k j = 1

def connN {n m} (N : GM n m) := ∀ P : Fin n → Prop,
  (∀ i k, linkedN N i k → P i → P k) → ∀ i, P i → ∀ k, P k

def twoN {n m} (N : GM n m) := ∃ c : Fin n → ℝ,
  (∀ i, c i = 1 ∨ c i = -1) ∧ ∀ i k, linkedN N i k → c i + c k = 0

def eigN {n} (Q : GM n n) (t : ℝ) := ∃ x, x ≠ 0 ∧ Q.mulVec x = t • x

def claim_2 : Prop := ∀ n m, 0 < n → ∀ N : GM n m, SimpleN N → connN N →
  (IsLeast {t | eigN (qN N) t} 0 ↔ twoN N) ∧
  (twoN N → ∀ x y, x ≠ 0 → (qN N).mulVec x = 0 → (qN N).mulVec y = 0 → ∃ a : ℝ, y = a • x)

theorem quadraticN {n m} {N : GM n m} (h : SimpleN N) (x : Fin n → ℝ) :
    dotProduct x ((qN N).mulVec x) = ∑ j, (N.transpose.mulVec x j)^2 := by
  rw [qprod h, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp [dotProduct, sq]

theorem edgeSumN {n m} {N : GM n m} {j : Fin m} {a b : Fin n}
    (hab : a ≠ b) (hj : ∀ i, N i j = if i = a ∨ i = b then 1 else 0) (x : Fin n → ℝ) :
    N.transpose.mulVec x j = x a + x b := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,hj]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  rw [Finset.sum_eq_single b]
  · simp
  · intro i hi hib
    simp [hib,(Finset.mem_erase.mp hi).1]
  · simp [hab.symm]

theorem kernelN {n m} {N : GM n m} (h : SimpleN N) (x : Fin n → ℝ) :
    (qN N).mulVec x = 0 ↔ ∀ i k, linkedN N i k → x i + x k = 0 := by
  constructor
  · intro hz i k hik
    have H := quadraticN h x
    rw [hz, dotProduct_zero] at H
    obtain ⟨hne,j,hi,hk⟩ := hik
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (N.transpose.mulVec x j))).mp
      H.symm j (Finset.mem_univ j)
    obtain ⟨a,b,hab,he⟩ := h.1 j
    rw [edgeSumN hab he, sq_eq_zero_iff] at hj
    have hi' : i = a ∨ i = b := by by_contra hn; simp [he,hn] at hi
    have hk' : k = a ∨ k = b := by by_contra hn; simp [he,hn] at hk
    rcases hi' with rfl|rfl <;> rcases hk' with rfl|rfl <;> first | contradiction | linarith
  · intro H
    have hz : N.transpose.mulVec x = 0 := by
      funext j
      obtain ⟨a,b,hab,he⟩ := h.1 j
      rw [edgeSumN hab he]
      exact H a b ⟨hab,j,by simp [he],by simp [he]⟩
    rw [qprod h, ← Matrix.mulVec_mulVec,hz, Matrix.mulVec_zero]

theorem prove_claim_2 : claim_2 := by
  intro n m hn N h hc
  let u : Fin n := ⟨0,hn⟩
  have nonzero (x : Fin n → ℝ) (hx : x ≠ 0) (hz : (qN N).mulVec x = 0) (i : Fin n) :
      x i ≠ 0 := by
    intro hi
    apply hx
    exact funext (hc (fun k => x k = 0) (fun a b hab ha => by
      have hh := (kernelN h x).mp hz a b hab
      linarith) i hi)
  constructor
  · constructor
    · rintro ⟨⟨x,hx,hz⟩,_⟩
      rw [zero_smul] at hz
      have hx' := nonzero x hx hz u
      have H := (kernelN h x).mp hz
      refine ⟨fun i => x i / x u, ?_, fun a b hab => by rw [← add_div,H a b hab,zero_div]⟩
      apply hc (fun i => x i / x u = 1 ∨ x i / x u = -1) _ u (Or.inl (div_self hx'))
      intro a b hab ha
      rw [show x b = -x a by linarith [H a b hab],neg_div]
      rcases ha with ha|ha <;> simp [ha]
    · rintro ⟨c,hc1,hc2⟩
      refine ⟨⟨c,?_,by rw [zero_smul]; exact (kernelN h c).mpr hc2⟩,?_⟩
      · intro H
        have h1 := hc1 u
        simp [H] at h1
      · rintro t ⟨x,hx,he⟩
        have H := quadraticN h x
        rw [he,dotProduct_smul,smul_eq_mul] at H
        exact nonneg_of_mul_nonneg_left (H.symm ▸ Finset.sum_nonneg (fun j _ => sq_nonneg _))
          (by
            obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
            exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
              ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩)
  · intro _ x y hx h1 h2
    let a := y u / x u
    refine ⟨a, funext ?_⟩
    apply hc (fun i => y i = a * x i) _ u (div_mul_cancel₀ _ (nonzero x hx h1 u)).symm
    intro i j hij hi
    rw [show y j = -y i by linarith [(kernelN h y).mp h2 i j hij],
      show x j = -x i by linarith [(kernelN h x).mp h1 i j hij],hi,mul_neg]



def blockN {r s} (A : GM r r) (B : GM r s) (D : GM s s) : GM (r+s) (r+s) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B 0 D)

theorem blockDetN {r s} (A : GM r r) (B : GM r s) (D : GM s s) :
    (blockN A B D).det = A.det * D.det := by
  rw [blockN, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

def uniN {n} (N : GM n n) (r : ℕ) : Prop :=
  SimpleN N ∧ connN N ∧ ∃ (s : ℕ) (e : Fin n ≃ Fin (r+3+s))
    (B : GM (r+3) s) (D : GM s s), rootedN D ∧
      relabelN N ((blockN (cycleN r) B D).submatrix e e)

theorem uniSq {n r} {N : GM n n} (h : uniN N r) :
    N.det ^ 2 = if Even (r+3) then 0 else 4 := by
  obtain ⟨_,_,s,e,B,D,hd,hr⟩ := h
  rw [relabelSq hr, Matrix.det_submatrix_equiv_self, blockDetN, mul_pow, rootSq hd,mul_one,cycleSq]

def claim_9 : Prop := ∀ n r (N : GM n n), uniN N r →
  (Odd (r+3) → N.det = 2 ∨ N.det = -2) ∧ (Even (r+3) → N.det = 0)

theorem prove_claim_9 : claim_9 := by
  intro n r N h
  have hs := uniSq h
  constructor
  · intro ho
    rw [if_neg (Nat.not_even_iff_odd.mpr ho)] at hs
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by norm_num; exact hs)
  · intro he
    rw [if_pos he] at hs
    exact sq_eq_zero_iff.mp hs

inductive oddBlocks : ∀ {n : ℕ}, GM n n → ℕ → Prop where
  | empty : oddBlocks (0 : GM 0 0) 0
  | cons {n s k r} {A : GM n n} {B : GM s s} {N : GM (n+s) (n+s)} :
      uniN A r → Odd (r+3) → oddBlocks B k →
      relabelN N (blockN A 0 B) → oddBlocks N (k+1)

theorem blocksSq {n k} {N : GM n n} (h : oddBlocks N k) : N.det ^ 2 = 4 ^ k := by
  induction h with
  | empty => simp
  | cons ha ho _ hr ih =>
    rw [relabelSq hr, blockDetN, mul_pow, uniSq ha, if_neg (Nat.not_even_iff_odd.mpr ho), ih,
      pow_succ,mul_comm]

def allOddN {n} (N : GM n n) := ∃ k, oddBlocks N k

noncomputable def ousSet {n m} (N : GM n m) : Finset (Picks m n) := by
  classical
  exact Finset.univ.filter fun S => allOddN (pickN N S)

def claim_22 : Prop := ∀ n m, 0 < n → ∀ N : GM n m, SimpleN N →
  (qN N).det ≥ 4 * ((ousSet N).card : ℝ)

theorem prove_claim_22 : claim_22 := by
  classical
  intro n m hn N hs
  rw [qprod hs,squaresN]
  calc
    _ = ∑ _S ∈ ousSet N, (4 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ S ∈ ousSet N, (pickN N S).det ^ 2 := by
      refine Finset.sum_le_sum fun S hS => ?_
      obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hS).2
      rw [blocksSq hk]
      have hp : k ≠ 0 := by
        intro hz
        subst k
        generalize pickN N S = A at hk
        cases hk
        omega
      exact le_self_pow₀ (by norm_num) hp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

def closedN {n m} (N : GM n m) (P : Finset (Fin n)) (C : Finset (Fin m)) :=
  ∀ i j, N i j ≠ 0 → (i ∈ P ↔ j ∈ C)

def compN {n m} (N : GM n m) (P : Finset (Fin n)) (C : Finset (Fin m)) :=
  P.Nonempty ∧ closedN N P C ∧ ∀ U : Fin n → Prop,
    (∀ i ∈ P, ∀ k ∈ P, linkedN N i k → U i → U k) → ∀ i ∈ P, U i → ∀ k ∈ P, U k

def treePart {n m} (N : GM n m) (P : Finset (Fin n)) (C : Finset (Fin m)) :=
  compN N P C ∧ P.card = C.card + 1

def claim_19 : Prop := ∀ n (N : GM n n), SimpleN N → ∀ P C, treePart N P C →
  (∃ j, j ∉ C) → N.det = 0

theorem prove_claim_19 : claim_19 := by
  intro n N _ P C h _
  apply det_eq_zero_of_row_support N P C (by rw [h.2]; omega)
  intro i hi j hj
  by_contra hz
  exact hj ((h.1.2.1 i j hz).mp hi)

def claim_11 : Prop := ∀ n (N : GM (n+1) n), SimpleN N → ∀ P C, treePart N P C →
  (∃ j, j ∉ C) → ∀ i ∉ P, (dropN N i).det = 0

theorem prove_claim_11 : claim_11 := by
  intro n N _ P C h _ i hi
  let R := Finset.univ.filter fun a => i.succAbove a ∈ P
  have hr : R.card = P.card := by
    apply Finset.card_bij (fun a _ => i.succAbove a)
    · exact fun a ha => (Finset.mem_filter.mp ha).2
    · exact fun _ _ _ _ he => i.succAbove_right_injective he
    · intro b hb
      have hh : b ∈ Set.range i.succAbove := by
        rw [Fin.range_succAbove]
        exact fun he => hi ((show b = i from he) ▸ hb)
      obtain ⟨a,rfl⟩ := hh
      exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,rfl⟩
  apply det_eq_zero_of_row_support _ R C (by rw [hr,h.2]; omega)
  intro a ha b hb
  by_contra hz
  exact hb ((h.1.2.1 _ b hz).mp (Finset.mem_filter.mp ha).2)


def cyclicEdges {n m} (N : GM n m) (S : Finset (Fin m)) (V : Finset (Fin n)) (r : ℕ) :=
  ∃ (v : Fin (r+3) ↪ Fin n) (e : Fin (r+3) ↪ Fin m),
    V = Finset.univ.image v ∧ S = Finset.univ.image e ∧
      ∀ i j, N (v i) (e j) = cycleEntry (r+3) i j

def evenIn {n m} (N : GM n m) :=
  ∃ S V r, cyclicEdges N S V r ∧ Even (r+3)

def profileN {n m d} (N : GM n m) (v b a : Fin d → ℕ) :=
  (∃ (P : Fin d → Finset (Fin n)) (C : Fin d → Finset (Fin m)),
    (∀ i, compN N (P i) (C i) ∧ (P i).card = v i ∧ (C i).card = b i) ∧
    (∀ x, ∃! i, x ∈ P i) ∧ (∀ y, ∃! i, y ∈ C i)) ∧
  (∑ i, v i) = n ∧ (∑ i, b i) = m ∧ ∀ i, b i + 1 = v i + a i

def treesN {d} (a : Fin d → ℕ) := (Finset.univ.filter fun i => a i = 0).card
def extraN {d} (a : Fin d → ℕ) := ∑ i, (a i - 1)
def tuN {n m d} (N : GM n m) (a : Fin d → ℕ) := ¬ evenIn N ∧ ∀ i, a i ≤ 1

theorem balanceN {n m d} {N : GM n m} {v b a : Fin d → ℕ} (h : profileN N v b a) :
    m + treesN a = n + extraN a := by
  obtain ⟨_,hv,hb,he⟩ := h
  unfold treesN extraN
  have hh := Finset.sum_boole (R := ℕ) (fun i => a i = 0) Finset.univ
  rw [Nat.cast_id] at hh
  rw [← hb, ← hv, ← hh, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := he i
  split <;> omega

theorem noExtraN {d} {a : Fin d → ℕ} : extraN a = 0 ↔ ∀ i, a i ≤ 1 := by
  simp [extraN,Finset.sum_eq_zero_iff_of_nonneg, Nat.sub_eq_zero_iff_le]

def claim_7 : Prop := ∀ n m d k c s (N : GM n m) (v b a : Fin d → ℕ),
  SimpleN N → profileN N v b a → tuN N a → m+k=n →
  c = (Finset.univ.filter fun i => a i = 1).card → s = treesN a → s=k

theorem prove_claim_7 : claim_7 := by
  intro n m d k c s N v b a _ h ht hmn _ hs
  have hb := balanceN h
  rw [noExtraN.mpr ht.2] at hb
  omega

def claim_12 : Prop := ∀ n d (N : GM (n+1) n) (v b a : Fin d → ℕ),
  SimpleN N → profileN N v b a →
    (d = 1 ∧ treesN a = 1) ∨
    (∃ S V r, cyclicEdges N S V r ∧ Even (r+3) ∧ ∃ i, i ∉ V) ∨
    (¬ evenIn N ∧ (∃ i, 2 ≤ a i) ∧ 2 ≤ treesN a) ∨
    (tuN N a ∧ treesN a = 1)

theorem prove_claim_12 : claim_12 := by
  intro n d N v b a _ h
  have hb := balanceN h
  by_cases he : evenIn N
  · obtain ⟨S,V,r,hcy,hpar⟩ := he
    refine Or.inr (Or.inl ⟨S,V,r,hcy,hpar,?_⟩)
    obtain ⟨w,e,rfl,_⟩ := hcy
    have hl := Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_fin] at hl
    have hh : (Finset.univ.image w).card < (Finset.univ : Finset (Fin (n+1))).card := by
      rw [Finset.card_image_of_injective _ w.injective]
      simp
      omega
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
    exact ⟨i,hi⟩
  · right; right
    by_cases ha : ∀ i, a i ≤ 1
    · have := noExtraN.mpr ha
      exact Or.inr ⟨⟨he,ha⟩,by omega⟩
    · have := mt noExtraN.mp ha
      push Not at ha
      exact Or.inl ⟨he,ha,by omega⟩

def claim_18 : Prop := ∀ n d (N : GM n n) (v b a : Fin d → ℕ),
  SimpleN N → profileN N v b a →
    (∃ i, a i = 0) ∨ ((∀ i, a i = 1) ∧ evenIn N) ∨ ((∀ i, a i = 1) ∧ ¬ evenIn N)

theorem prove_claim_18 : claim_18 := by
  intro n d N v b a _ h
  by_cases ht : ∃ i, a i = 0
  · exact Or.inl ht
  push Not at ht
  have hb := balanceN h
  have hz : treesN a = 0 := by simp [treesN,ht]
  have ha : ∀ i, a i = 1 := fun i => by
    have := ht i
    have := noExtraN.mp (by omega : extraN a = 0) i
    omega
  by_cases he : evenIn N
  · exact Or.inr (Or.inl ⟨ha,he⟩)
  · exact Or.inr (Or.inr ⟨ha,he⟩)

def oddSetN {n m} (N : GM n m) : Set (Finset (Fin m)) :=
  {S | ∃ V r, cyclicEdges N S V r ∧ Odd (r+3)}

def oddSingleN {n m} (N : GM n m) :=
  connN N ∧ m = n ∧ (oddSetN N).Nonempty

def claim_23 : Prop := ∀ n m, 0 < n → ∀ N : GM n m, SimpleN N →
  (qN N).det / 4 ≥ ((oddSetN N).ncard : ℝ) ∧
  ((qN N).det / 4 = ((oddSetN N).ncard : ℝ) ↔ twoN N ∨ oddSingleN N)

def triIso : GM 4 3 := !![1,0,1;1,1,0;0,1,1;0,0,0]

theorem refute_claim_23 : ¬ claim_23 := by
  intro H
  have hs : SimpleN triIso := by
    constructor
    · intro j
      fin_cases j
      · refine ⟨0,1,by decide,?_⟩
        intro i; fin_cases i <;> norm_num [triIso]
      · refine ⟨1,2,by decide,?_⟩
        intro i; fin_cases i <;> norm_num [triIso]
      · refine ⟨2,0,by decide,?_⟩
        intro i; fin_cases i <;> norm_num [triIso]
    · intro j k h
      have ha := congrFun h 0
      have hb := congrFun h 1
      fin_cases j <;> fin_cases k <;> norm_num [Matrix.col,triIso] at *
  have hn : (oddSetN triIso).Nonempty := by
    refine ⟨Finset.univ, Finset.univ.image (Fin.castSucc : Fin 3 → Fin 4),0,?_,by decide⟩
    refine ⟨⟨Fin.castSucc,Fin.castSucc_injective _⟩, Function.Embedding.refl _,rfl,?_,?_⟩
    · decide
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [triIso,cycleEntry]
  have hd : (qN triIso).det = 0 := by
    rw [qprod hs]
    apply Matrix.det_eq_zero_of_row_eq_zero 3
    intro j
    norm_num [Matrix.mul_apply,triIso,Fin.sum_univ_succ]
  have hpos : 0 < ((oddSetN triIso).ncard : ℝ) := by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hn
  have he := (H 4 3 (by decide) triIso hs).1
  rw [hd] at he
  linarith



def spectrumN {n} (Q : GM n n) (x : Fin n → ℝ) :=
  Monotone x ∧ ∀ t : ℝ, (t • (1 : GM n n) - Q).det = ∏ i, (t - x i)

def claim_1 : Prop := ∀ n m, 0 < n → ∀ N : GM n m, SimpleN N →
  ∀ x y, spectrumN (lN N) x → spectrumN (qN N) y → (twoN N ↔ x = y)

noncomputable def spanCountN {n m} (N : GM (n+1) m) : ℕ :=
  Set.ncard {S : Picks m n | connN (pickN N S)}

def claim_3 : Prop := ∀ n m (N : GM (n+1) m), SimpleN N → ∀ x,
  spectrumN (lN N) x → x 0 = 0 → ∀ i,
    (spanCountN N : ℝ) = (minorN (lN N) i).det ∧
    (minorN (lN N) i).det = (∏ j : Fin n, x j.succ) / (n+1 : ℝ)

def wholeCycleN {n m} (N : GM n m) :=
  ∃ r, cyclicEdges N Finset.univ Finset.univ r ∧ Odd (r+3)

def claim_17 : Prop := ∀ n m, 1 ≤ n → ∀ N : GM (n+1) m, SimpleN N → connN N →
  ∀ x, spectrumN (qN N) x →
  (∀ i, (minorN (qN N) i).det ≥ (spanCountN N : ℝ) ∧
    ((minorN (qN N) i).det = (spanCountN N : ℝ) ↔
      ∀ S V r, cyclicEdges N S V r → Odd (r+3) → i ∈ V)) ∧
  (∏ j : Fin n, x j.castSucc) / (n+1 : ℝ) =
    (∑ i, (minorN (qN N) i).det) / (n+1 : ℝ) ∧
  (∑ i, (minorN (qN N) i).det) / (n+1 : ℝ) ≥ (spanCountN N : ℝ) ∧
  ((∑ i, (minorN (qN N) i).det) / (n+1 : ℝ) = (spanCountN N : ℝ) ↔ wholeCycleN N ∨ twoN N)

theorem refute_claim_17 : ¬ claim_17 := by
  intro H
  let N : GM 2 1 := Matrix.of fun _ _ => 1
  have hs : SimpleN N := by
    refine ⟨fun j => ⟨0,1,by decide,?_⟩,fun i j _ => Subsingleton.elim _ _⟩
    intro i; fin_cases i <;> norm_num [N]
  have hc : connN N := by
    intro P h i hi k
    by_cases hik : i = k
    · exact hik ▸ hi
    exact h i k ⟨hik,0,rfl,rfl⟩ hi
  have hq : qN N = !![1,1;1,1] := by
    rw [qprod hs]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,N]
  have hx : spectrumN (qN N) ![0,2] := by
    constructor
    · intro i j hij; fin_cases i <;> fin_cases j <;> norm_num at *
    · intro t
      rw [hq]
      norm_num [Matrix.det_fin_two,Fin.prod_univ_succ,Matrix.one_apply]
      ring
  have hf := (H 1 1 le_rfl N hs hc _ hx).2.1
  rw [hq] at hf
  norm_num [minorN,Matrix.det_fin_one,Fin.sum_univ_succ,Fin.prod_univ_succ,Fin.succAbove] at hf

def pawSub (j : Fin 4) : GM 4 3 := pawN.submatrix id j.succAbove

def claim_16 : Prop :=
  (∀ j : Fin 4, j ≠ 0 → rootedN (dropN (pawSub j) 0)) ∧
  (∀ k, pawSub 0 0 k = 0) ∧ dropN (pawSub 0) 0 = cycleN 0 ∧
  (minorN (qN pawN) 0).det = ∑ j : Fin 4, (dropN (pawSub j) 0).det ^ 2 ∧
  (∑ j : Fin 4, (dropN (pawSub j) 0).det ^ 2) = 4^0 + 4^0 + 4^0 + 4^1 ∧
  (minorN (qN pawN) 0).det = 7

set_option maxHeartbeats 1200000 in
theorem prove_claim_16 : claim_16 := by
  have ht : ∀ j : Fin 4, j ≠ 0 → rootedN (dropN (pawSub j) 0) := by
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · refine ⟨Equiv.swap 1 2, Equiv.swap 1 2,?_,?_⟩
      · intro i k hik; fin_cases i <;> fin_cases k <;>
          norm_num [dropN,pawSub,pawN,Fin.succAbove,show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide] at *
      · intro i; fin_cases i <;> norm_num [dropN,pawSub,pawN,Fin.succAbove,show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]
    · refine ⟨1,1,?_,?_⟩
      · intro i k hik; fin_cases i <;> fin_cases k <;>
          norm_num [dropN,pawSub,pawN,Fin.succAbove] at *
      · intro i; fin_cases i <;> norm_num [dropN,pawSub,pawN,Fin.succAbove]
    · refine ⟨1,1,?_,?_⟩
      · intro i k hik; fin_cases i <;> fin_cases k <;>
          norm_num [dropN,pawSub,pawN,Fin.succAbove] at *
      · intro i; fin_cases i <;> norm_num [dropN,pawSub,pawN,Fin.succAbove]
  have he : dropN (pawSub 0) 0 = cycleN 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [dropN,pawSub,pawN,Fin.succAbove,cycleN,cycleEntry]
  have hs : (∑ j : Fin 4, (dropN (pawSub j) 0).det ^ 2) = 7 := by
    rw [Fin.sum_univ_four,he,cycleSq,rootSq (ht 1 (by decide)),rootSq (ht 2 (by decide)),
      rootSq (ht 3 (by decide))]
    norm_num
  refine ⟨ht,?_,he,prove_claim_4.2.1.trans hs.symm,by rw [hs]; norm_num,prove_claim_4.2.1⟩
  intro k; fin_cases k <;> norm_num [pawSub,pawN,Fin.succAbove]


noncomputable def countUni {n m} (N : GM n m) : ℕ :=
  Set.ncard {P : Finset (Fin n) | ∃ C, compN N P C ∧ P.card = C.card}

def goodTU {n m} (N : GM n m) :=
  ¬ evenIn N ∧ ∀ P C, compN N P C → P.card = C.card + 1 ∨ P.card = C.card

def treeAt {n m} (N : GM n m) (i : Fin n) := ∃ P C, treePart N P C ∧ i ∈ P

def tuDet {n} (N : GM (n+1) n) (i : Fin (n+1)) :=
  (treeAt N i → (dropN N i).det = 2 ^ countUni N ∨ (dropN N i).det = -(2 ^ countUni N)) ∧
  (¬ treeAt N i → (dropN N i).det = 0)

def claim_13 : Prop := ∀ n m, 1 ≤ n → ∀ N : GM (n+1) m, SimpleN N → connN N →
  ∀ (i : Fin (n+1)) (S : Picks m n), let H := pickN N S
  (treeN H ∧ ((dropN H i).det = 1 ∨ (dropN H i).det = -1)) ∨
  ((∃ T V r, cyclicEdges H T V r ∧ Even (r+3) ∧ ∃ x, x ∉ V) ∧ (dropN H i).det = 0) ∨
  (¬ evenIn H ∧ (∃ P C, compN H P C ∧ P.card < C.card) ∧
    (∃ P Q C D, treePart H P C ∧ treePart H Q D ∧ P ≠ Q) ∧ (dropN H i).det = 0) ∨
  (goodTU H ∧ tuDet H i)

def claim_14 : Prop := ∀ n m, 1 ≤ n → ∀ N : GM (n+1) m, SimpleN N → connN N →
  ∀ (i : Fin (n+1)) (S : Picks m n), let H := pickN N S
  (¬ goodTU H → (dropN H i).det = 0) ∧ (goodTU H → tuDet H i)

noncomputable def rootedSet {n m} (N : GM (n+1) m) (i : Fin (n+1)) : Finset (Picks m n) := by
  classical
  exact Finset.univ.filter fun S => goodTU (pickN N S) ∧ treeAt (pickN N S) i

def claim_15 : Prop := ∀ n m, 1 ≤ n → ∀ N : GM (n+1) m, SimpleN N → connN N →
  ∀ i, (minorN (qN N) i).det = ∑ S ∈ rootedSet N i, 4 ^ countUni (pickN N S)

def claim_20 : Prop := ∀ n m, n ≤ m → ∀ N : GM n m, SimpleN N → ∀ S : Picks m n,
  let H := pickN N S
  ((∃ P C, treePart H P C) ∧ H.det = 0) ∨
  ((∀ P C, compN H P C → P.card = C.card) ∧ evenIn H ∧ H.det = 0) ∨
  (∃ k, oddBlocks H k ∧ (H.det = 2^k ∨ H.det = -(2^k)))

def claim_21 : Prop := ∀ n m, 0 < n → ∀ N : GM n m, SimpleN N →
  (qN N).det = ∑ S ∈ ousSet N, 4 ^ countUni (pickN N S)

end Audit.A3111
