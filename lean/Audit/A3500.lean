import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3500

/-- 两个布尔向量不同坐标组成的集合。 -/
def diffSet {n : ℕ} (x y : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ y i

/-- 汉明距离为不同坐标个数。 -/
def ham {n : ℕ} (x y : Fin n → Bool) : ℕ := (diffSet x y).card

/-- 超立方体相邻：汉明距离为一。 -/
def cubeAdj {n : ℕ} (x y : Fin n → Bool) : Prop := ham x y = 1

/-- 一族顶点出现分歧的坐标集合。 -/
def coordDiff {n : ℕ} (S : Finset (Fin n → Bool)) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ v ∈ S, ∃ w ∈ S, v i ≠ w i

/-- 包含该族的最小子方块的顶点集。 -/
def cubeOf {n : ℕ} (S : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun v => ∀ u ∈ S, ∀ i ∉ coordDiff S, v i = u i

/-- 在单个坐标翻转。 -/
def flipAt {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then !(x j) else x j

def isCubeSub {n : ℕ} (B : (Fin n → Bool) → (Fin n → Bool) → Bool) : Prop :=
  (∀ x y, B x y = B y x) ∧ ∀ x y, B x y = true → cubeAdj x y

def c4Free {n : ℕ} (B : (Fin n → Bool) → (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin 4 → (Fin n → Bool), Function.Injective x →
    ¬ (B (x 0) (x 1) = true ∧ B (x 1) (x 2) = true ∧ B (x 2) (x 3) = true ∧ B (x 3) (x 0) = true)

def c6Free {n : ℕ} (B : (Fin n → Bool) → (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin 6 → (Fin n → Bool), Function.Injective x →
    ¬ (B (x 0) (x 1) = true ∧ B (x 1) (x 2) = true ∧ B (x 2) (x 3) = true ∧
      B (x 3) (x 4) = true ∧ B (x 4) (x 5) = true ∧ B (x 5) (x 0) = true)

def eCnt {n : ℕ} (B : (Fin n → Bool) → (Fin n → Bool) → Bool) : ℕ :=
  ∑ x : Fin n → Bool, (Finset.univ.filter fun y => B x y = true).card

def eCube (n : ℕ) : ℕ :=
  ∑ x : Fin n → Bool, (Finset.univ.filter fun y => ham x y = 1).card

noncomputable def exQ (n : ℕ) (free : ((Fin n → Bool) → (Fin n → Bool) → Bool) → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun B => isCubeSub B ∧ free B).sup fun B => eCnt B

def claim_1 : Prop :=
  ∃ L : ℝ, Filter.Tendsto (fun n => (exQ n c4Free : ℝ) / (eCube n : ℝ)) Filter.atTop (nhds L) ∧ L ≤ 0.6068

def claim_2 : Prop :=
  ∃ L : ℝ, Filter.Tendsto (fun n => (exQ n c6Free : ℝ) / (eCube n : ℝ)) Filter.atTop (nhds L) ∧ L ≤ 0.3755

def size3 {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  (F.image Finset.card).card ≤ 3

def q2Free {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ ((a ⊆ b ∧ a ≠ b) ∧ (c ⊆ d ∧ c ≠ d))

noncomputable def maxCard3 (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun F : Finset (Finset (Fin n)) => size3 F ∧ q2Free F).sup Finset.card

def claim_3 : Prop :=
  ∀ n : ℕ, (maxCard3 n : ℝ) ≤ 2.15121 * (n.choose (n / 2) : ℝ)

def claim_4 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
    (maxCard3 n : ℝ) ≤ (2.15121 + ε) * (n.choose (n / 2) : ℝ)

def feasibleMap {m n : ℕ} (f : (Fin m → Bool) → (Fin n → Bool))
    (V : Finset (Fin m → Bool)) (U : Finset (Fin n → Bool)) : Prop :=
  (∀ v ∈ V, f v ∈ U) ∧ ∃ ft : (Fin m → Bool) → (Fin n → Bool),
    (∀ x ∈ cubeOf V, ft x ∈ cubeOf U) ∧
    (∀ x ∈ cubeOf V, ∀ y ∈ cubeOf V, ham (ft x) (ft y) = ham x y) ∧
    ∀ v ∈ V, ft v = f v

def claim_5 : Prop :=
  ∀ {m n : ℕ} (V : Finset (Fin m → Bool)) (U : Finset (Fin n → Bool))
    (f : (Fin m → Bool) → (Fin n → Bool)), feasibleMap f V U →
    ∃ φ : coordDiff V → coordDiff U, Function.Injective φ ∧
      (∀ V' ⊆ V, ∀ j : Fin n, j ∈ coordDiff (V'.image f) ↔
        ∃ i : Fin m, ∃ _ : i ∈ coordDiff V', ∃ _ : i ∈ coordDiff V, (φ ⟨i, ‹i ∈ coordDiff V›⟩ : Fin n) = j) ∧
      (∀ v0 ∈ V, ∀ g : (Fin m → Bool) → (Fin n → Bool),
        (∀ V' ⊆ V, ∀ j : Fin n, j ∈ coordDiff (V'.image g) ↔
          ∃ i : Fin m, ∃ _ : i ∈ coordDiff V', ∃ _ : i ∈ coordDiff V, (φ ⟨i, ‹i ∈ coordDiff V›⟩ : Fin n) = j) →
        g v0 = f v0 → ∀ v ∈ V, g v = f v)

def claim_7 : Prop :=
  ∀ {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool)),
    (∀ x y, ham (f x) (f y) = ham x y) → Function.Injective f

theorem prove_claim_7 : claim_7 := by
  intro n f hf x y hxy
  have hself : ∀ z : Fin n → Bool, ham z z = 0 := fun z => by simp [ham, diffSet]
  have h1 : ham x y = 0 := by rw [← hf x y, hxy]; exact hself (f y)
  unfold ham diffSet at h1
  have hempty : Finset.univ.filter (fun i => x i ≠ y i) = ∅ := Finset.card_eq_zero.mp h1
  funext i
  by_contra hne
  have hi : i ∈ Finset.univ.filter (fun i => x i ≠ y i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
  rw [hempty] at hi
  simp at hi

def claim_11 : Prop :=
  ∀ {ι : Type*} [Fintype ι] (d p : ι → ℝ) (M : ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, d i ≤ M) → (∑ i, d i * p i) ≤ M

theorem prove_claim_11 : claim_11 := by
  intro ι _ d p M hp hsum hd
  calc (∑ i, d i * p i) ≤ ∑ i, M * p i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (hd i) (hp i)
    _ = M := by rw [← Finset.mul_sum, hsum, mul_one]

def claim_12 : Prop :=
  ∀ x y : ℝ, 0 ≤ (2 / 3) * x ^ 2 + 2 * (-(1 / 3)) * x * y + (1 / 6) * y ^ 2

theorem prove_claim_12 : claim_12 := by
  intro x y
  nlinarith [sq_nonneg (x - y / 2)]

def claim_13 : Prop :=
  (0 : ℝ) + 2 / 3 ≤ 2 / 3 ∧ (1 / 4 : ℝ) + (2 / 3) / 2 + (-(1 / 3)) / 2 ≤ 2 / 3 ∧
  (1 / 2 : ℝ) + (-(1 / 3)) ≤ 2 / 3 ∧ (1 / 2 : ℝ) + (2 / 3) / 4 + (-(1 / 3)) / 2 + (1 / 6) / 4 ≤ 2 / 3 ∧
  (3 / 4 : ℝ) + (-(1 / 3)) / 2 + (1 / 6) / 2 ≤ 2 / 3

theorem prove_claim_13 : claim_13 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

def claim_16 : Prop :=
  ∀ q pA pB pAB : ℝ, 0 ≤ pB → pB ≤ 1 → 0 ≤ pAB → pAB ≤ pA → pA ≤ pAB + (1 - pB) →
    q * pB = pAB → |q * pB - pA| ≤ 1 - pB

theorem prove_claim_16 : claim_16 := by
  intro q pA pB pAB _ _ _ h1 h2 hq
  rw [hq]
  rw [abs_le]
  constructor <;> linarith

/-- 翻转一个坐标后得到的点与原点只在该坐标不同。 -/
theorem diffSet_flipAt {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    diffSet x (flipAt x i) = {i} := by
  ext j
  by_cases hj : j = i
  · rw [hj]
    cases hx : x i <;> simp [diffSet, flipAt, hx]
  · simp [diffSet, flipAt, hj]

def claim_18 : Prop :=
  ∀ {n : ℕ} (x : Fin n → Bool) (i : Fin n), diffSet x (flipAt x i) = {i}

theorem prove_claim_18 : claim_18 := by
  intro n x i
  exact diffSet_flipAt x i

def claim_6 : Prop :=
  ∀ n : ℕ, eCube n = n * 2 ^ n

theorem prove_claim_6 : claim_6 := by
  intro n
  have hneigh : ∀ x : Fin n → Bool,
      (Finset.univ.filter fun y => ham x y = 1).card = n := by
    intro x
    have hcard : (Finset.univ : Finset (Fin n)).card = (Finset.univ.filter fun y => ham x y = 1).card := by
      apply Finset.card_bij (fun i _ => flipAt x i)
      · intro i _
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [ham, diffSet_flipAt]; simp⟩
      · intro i _ k _ hik
        by_contra hne
        have h1 := congrFun hik i
        cases hx : x i <;> simp [flipAt, hne, hx] at h1
      · intro y hy
        rw [Finset.mem_filter] at hy
        have hham : ham x y = 1 := hy.2
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hham
        refine ⟨i, Finset.mem_univ i, ?_⟩
        funext j
        by_cases hj : j = i
        · rw [hj]
          have hmem : i ∈ diffSet x y := by rw [hi]; exact Finset.mem_singleton_self i
          have hne : x i ≠ y i := (Finset.mem_filter.mp hmem).2
          cases hx : x i <;> cases hyi : y i <;> simp [flipAt, hx, hyi] at hne ⊢
        · have hnot : j ∉ diffSet x y := by
            rw [hi]
            simp [hj]
          have heq : x j = y j := by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [flipAt, hj, heq]
    rw [← hcard]
    simp
  unfold eCube
  rw [Finset.sum_congr rfl (fun x _ => hneigh x)]
  simp [Finset.sum_const, Finset.card_univ]
  ring

def claim_8 : Prop :=
  ∀ {n : ℕ} (a b c : Fin n → Bool), diffSet a c = ((diffSet a b) \ (diffSet b c)) ∪ ((diffSet b c) \ (diffSet a b))

theorem prove_claim_8 : claim_8 := by
  intro n a b c
  ext i
  cases ha : a i <;> cases hb : b i <;> cases hc : c i <;>
    simp [diffSet, ha, hb, hc]

def claim_9 : Prop :=
  ∀ {n : ℕ} (S : Finset (Fin n → Bool)) (x : Fin n → Bool) (i : Fin n),
    x ∈ cubeOf S → i ∈ coordDiff S → flipAt x i ∈ cubeOf S

theorem prove_claim_9 : claim_9 := by
  intro n S x i hx hi
  rw [cubeOf, Finset.mem_filter] at hx ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  intro u hu j hj
  by_cases hji : j = i
  · subst hji
    exact absurd hi hj
  · simp only [flipAt, if_neg hji]
    exact hx.2 u hu j hj

def claim_10 : Prop :=
  ∀ {n : ℕ} (S T : Finset (Fin n → Bool)), S ⊆ T → coordDiff S ⊆ coordDiff T

theorem prove_claim_10 : claim_10 := by
  intro n S T hST i hi
  rw [coordDiff, Finset.mem_filter] at hi ⊢
  obtain ⟨v, hv, w, hw, hne⟩ := hi.2
  exact ⟨Finset.mem_univ i, v, hST hv, w, hST hw, hne⟩

def claim_17 : Prop :=
  ∀ n : ℕ, Fintype.card (Fin n → Bool) = 2 ^ n

theorem prove_claim_17 : claim_17 := by
  intro n
  simp

def claim_19 : Prop :=
  ∀ {n : ℕ} (x y : Fin n → Bool), coordDiff {x, y} = diffSet x y

theorem prove_claim_19 : claim_19 := by
  intro n x y
  ext i
  simp only [coordDiff, diffSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨v, (rfl | rfl), w, (rfl | rfl), hne⟩
    · simp at hne
    · exact hne
    · exact Ne.symm hne
    · simp at hne
  · intro hne
    exact ⟨x, Or.inl rfl, y, Or.inr rfl, hne⟩

def claim_14 : Prop :=
  ∀ x y : ℝ, 0 ≤ ((Real.sqrt 2 - 1) / 2) * x ^ 2 + 2 * ((Real.sqrt 2 - 2) / 2) * x * y +
    (Real.sqrt 2 - 1) * y ^ 2

theorem prove_claim_14 : claim_14 := by
  intro x y
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : (0 : ℝ) < (Real.sqrt 2 - 1) / 2 := by linarith
  have key : ((Real.sqrt 2 - 1) / 2) * (((Real.sqrt 2 - 1) / 2) * x ^ 2 +
        2 * ((Real.sqrt 2 - 2) / 2) * x * y + (Real.sqrt 2 - 1) * y ^ 2) =
      (((Real.sqrt 2 - 1) / 2) * x + ((Real.sqrt 2 - 2) / 2) * y) ^ 2 := by
    linear_combination (y ^ 2 / 4) * h2
  have hnn : 0 ≤ ((Real.sqrt 2 - 1) / 2) * (((Real.sqrt 2 - 1) / 2) * x ^ 2 +
        2 * ((Real.sqrt 2 - 2) / 2) * x * y + (Real.sqrt 2 - 1) * y ^ 2) := by
    rw [key]
    exact sq_nonneg _
  nlinarith [hnn, hpos]

def claim_15 : Prop :=
  0 ≤ ((3 + Real.sqrt 2) / 2) ∧
  1 + 1/2 * ((Real.sqrt 2 - 1) / 2) ≤ ((3 + Real.sqrt 2) / 2) ∧
  1 + 1/2 * ((Real.sqrt 2 - 1) / 2) ≤ ((3 + Real.sqrt 2) / 2) ∧
  (1/2) ≤ ((3 + Real.sqrt 2) / 2) ∧
  1 ≤ ((3 + Real.sqrt 2) / 2) ∧
  (3/2) + 1/4 * (2 * ((Real.sqrt 2 - 2) / 2)) ≤ ((3 + Real.sqrt 2) / 2) ∧
  (3/2) + 1/4 * (2 * ((Real.sqrt 2 - 2) / 2)) ≤ ((3 + Real.sqrt 2) / 2) ∧
  2 + 1 * ((Real.sqrt 2 - 1) / 2) ≤ ((3 + Real.sqrt 2) / 2) ∧
  (5/2) + 1/2 * (2 * ((Real.sqrt 2 - 2) / 2)) ≤ ((3 + Real.sqrt 2) / 2) ∧
  2 + 1/2 * (Real.sqrt 2 - 1) ≤ ((3 + Real.sqrt 2) / 2) ∧
  2 + 1/2 * (Real.sqrt 2 - 1) ≤ ((3 + Real.sqrt 2) / 2)

theorem prove_claim_15 : claim_15 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h15 : Real.sqrt 2 ≤ 3 / 2 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2, sq_nonneg (Real.sqrt 2 - 1)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Audit.A3500
