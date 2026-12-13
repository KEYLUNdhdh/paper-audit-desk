import Mathlib

set_option autoImplicit false

namespace Audit.A3350

open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def nb (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => G.Adj v u

noncomputable def dg (G : SimpleGraph V) (v : V) : ℕ := (nb G v).card

theorem mem_nb {G : SimpleGraph V} {v u : V} : u ∈ nb G v ↔ G.Adj v u := by
  classical
  simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and]

noncomputable def R (G : SimpleGraph V) : ℝ :=
  (1 / 2) * (∑ u : V, (nb G u).sum (fun v => 1 / Real.sqrt ((dg G u : ℝ) * (dg G v : ℝ))))

theorem sum_const_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ℝ) :
    s.sum (fun _ => c) = (s.card : ℝ) * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, ih, Finset.card_insert_of_notMem ha]
                        push_cast; ring

noncomputable def hgt (G : SimpleGraph V) (v : V) : ℝ := 1 / Real.sqrt (dg G v)

theorem hgt_mul_eq (G : SimpleGraph V) (u v : V) :
    hgt G u * hgt G v = 1 / Real.sqrt ((dg G u : ℝ) * (dg G v : ℝ)) := by
  unfold hgt
  rw [Real.sqrt_mul (by positivity), div_mul_div_comm]
  simp

theorem hgt_sq (G : SimpleGraph V) (v : V) : hgt G v ^ 2 = (1 : ℝ) / (dg G v) := by
  unfold hgt
  rw [div_pow, one_pow]
  congr 1
  exact Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (dg G v : ℝ))

theorem sum_nb_swap (G : SimpleGraph V) (f : V → ℝ) :
    (∑ u : V, (nb G u).sum (fun v => f v)) = ∑ v : V, (dg G v : ℝ) * f v := by
  classical
  have key : ∀ u : V, (nb G u).sum (fun v => f v)
      = ∑ v : V, (if G.Adj u v then f v else 0) := by
    intro u
    rw [nb, Finset.sum_filter]
  rw [Finset.sum_congr rfl fun u _ => key u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter]
  have hcard : (Finset.univ.filter (fun u : V => G.Adj u v)).card = dg G v := by
    unfold dg nb
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (G.adj_comm u v).mp h, fun h => (G.adj_comm u v).mpr h⟩
  rw [sum_const_real, hcard, mul_comm]

theorem sum_inv_deg (G : SimpleGraph V) (hne : ∀ v : V, dg G v ≠ 0) :
    (∑ u : V, (nb G u).sum (fun _ => (1 : ℝ) / (dg G u))) = Fintype.card V := by
  classical
  have h : ∀ u : V, (nb G u).sum (fun _ => (1 : ℝ) / (dg G u)) = 1 := by
    intro u
    have hc : ((nb G u).card : ℝ) = (dg G u : ℝ) := by simp [dg]
    have hp : (0 : ℝ) < (dg G u : ℝ) := by
      have := hne u
      exact_mod_cast Nat.pos_of_ne_zero this
    rw [sum_const_real, hc]
    field_simp
  rw [Finset.sum_congr rfl (fun u _ => h u), sum_const_real, Finset.card_univ, mul_one]

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), (∀ v : V, dg G v ≠ 0) →
    R G = (Fintype.card V : ℝ) / 2 -
      (1 / 4) * ∑ u : V, (nb G u).sum (fun v => (hgt G u - hgt G v) ^ 2)

theorem prove_claim_1 : claim_1 := by
  intro V _ _ G hne
  have hR : (∑ u : V, (nb G u).sum (fun v => hgt G u * hgt G v)) = 2 * R G := by
    have h : (∑ u : V, (nb G u).sum (fun v => hgt G u * hgt G v))
        = ∑ u : V, (nb G u).sum (fun v => 1 / Real.sqrt ((dg G u : ℝ) * (dg G v : ℝ))) :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hgt_mul_eq G u v
    unfold R
    rw [h]
    ring
  have h1 : (∑ u : V, (nb G u).sum (fun v => hgt G u ^ 2)) = Fintype.card V := by
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hgt_sq G u))]
    exact sum_inv_deg G hne
  have h2 : (∑ u : V, (nb G u).sum (fun v => hgt G v ^ 2)) = Fintype.card V := by
    rw [sum_nb_swap G (fun v => hgt G v ^ 2)]
    have hstep : ∀ v : V, (dg G v : ℝ) * hgt G v ^ 2 = 1 := by
      intro v
      rw [hgt_sq]
      have hp : (0 : ℝ) < (dg G v : ℝ) := by
        have := hne v
        exact_mod_cast Nat.pos_of_ne_zero this
      field_simp
    rw [Finset.sum_congr rfl (fun v _ => hstep v), sum_const_real, Finset.card_univ, mul_one]
  have h3 : (∑ u : V, (nb G u).sum (fun v => (hgt G u - hgt G v) ^ 2))
      = (∑ u : V, (nb G u).sum (fun v => hgt G u ^ 2))
        + (∑ u : V, (nb G u).sum (fun v => hgt G v ^ 2))
        - 2 * (∑ u : V, (nb G u).sum (fun v => hgt G u * hgt G v)) := by
    have hterm : ∀ u : V, (nb G u).sum (fun v => (hgt G u - hgt G v) ^ 2)
        = (nb G u).sum (fun v => hgt G u ^ 2) + (nb G u).sum (fun v => hgt G v ^ 2)
          - 2 * (nb G u).sum (fun v => hgt G u * hgt G v) := by
      intro u
      have h1 : ∀ v ∈ nb G u, (hgt G u - hgt G v) ^ 2
          = hgt G u ^ 2 + hgt G v ^ 2 - 2 * (hgt G u * hgt G v) := fun v _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun u _ => hterm u), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h3, h1, h2, hR]
  ring

def claim_2 : Prop :=
  ∀ x y z : ℝ, 1 ≤ x → x < y → y < z →
    (1 / Real.sqrt x - 1 / Real.sqrt z) ^ 2 >
      (1 / Real.sqrt x - 1 / Real.sqrt y) ^ 2 + (1 / Real.sqrt y - 1 / Real.sqrt z) ^ 2

theorem prove_claim_2 : claim_2 := by
  intro x y z hx hxy hyz
  have hx0 : (0 : ℝ) < x := by linarith
  have hy0 : (0 : ℝ) < y := by linarith
  have hz0 : (0 : ℝ) < z := by linarith
  have hxy' : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt (by linarith) hxy
  have hyz' : Real.sqrt y < Real.sqrt z := Real.sqrt_lt_sqrt (by linarith) hyz
  have h1 : 1 / Real.sqrt y < 1 / Real.sqrt x :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hx0) hxy'
  have h2 : 1 / Real.sqrt z < 1 / Real.sqrt y :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hy0) hyz'
  have hkey : (1 / Real.sqrt x - 1 / Real.sqrt z)
      = (1 / Real.sqrt x - 1 / Real.sqrt y) + (1 / Real.sqrt y - 1 / Real.sqrt z) := by ring
  rw [hkey]
  nlinarith [h1, h2]

theorem key_ineq (d D i j : ℕ) (hd : 0 < d) (hdi : d ≤ i) (hiD : i ≤ D) (hdj : d ≤ j)
    (hjD : j ≤ D) :
    Real.sqrt ((d : ℝ) * (D : ℝ)) * ((i : ℝ) + (j : ℝ)) ≤
      ((d : ℝ) + (D : ℝ)) * Real.sqrt ((i : ℝ) * (j : ℝ)) := by
  have ha : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hx1 : (d : ℝ) ≤ (i : ℝ) := by exact_mod_cast hdi
  have hx2 : (i : ℝ) ≤ (D : ℝ) := by exact_mod_cast hiD
  have hy1 : (d : ℝ) ≤ (j : ℝ) := by exact_mod_cast hdj
  have hy2 : (j : ℝ) ≤ (D : ℝ) := by exact_mod_cast hjD
  have hD0 : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le ha (le_trans hx1 hx2)
  have h1 : (0 : ℝ) ≤ (D : ℝ) * (i : ℝ) - (d : ℝ) * (j : ℝ) := by nlinarith
  have h2 : (d : ℝ) * (i : ℝ) - (D : ℝ) * (j : ℝ) ≤ 0 := by nlinarith
  have hprod : ((D : ℝ) * (i : ℝ) - (d : ℝ) * (j : ℝ)) * ((d : ℝ) * (i : ℝ) - (D : ℝ) * (j : ℝ))
      = (d : ℝ) * (D : ℝ) * ((i : ℝ) + (j : ℝ)) ^ 2
        - ((d : ℝ) + (D : ℝ)) ^ 2 * ((i : ℝ) * (j : ℝ)) := by ring
  have hkey : (d : ℝ) * (D : ℝ) * ((i : ℝ) + (j : ℝ)) ^ 2
      ≤ ((d : ℝ) + (D : ℝ)) ^ 2 * ((i : ℝ) * (j : ℝ)) := by
    have := mul_nonpos_of_nonneg_of_nonpos h1 h2
    linarith [hprod, this]
  have hab : (0 : ℝ) ≤ (d : ℝ) * (D : ℝ) := by positivity
  have hsum : (0 : ℝ) ≤ (d : ℝ) + (D : ℝ) := by positivity
  have hs := Real.sqrt_le_sqrt hkey
  rw [Real.sqrt_mul hab, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (i : ℝ) + (j : ℝ)),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((d : ℝ) + (D : ℝ)) ^ 2),
    Real.sqrt_sq hsum] at hs
  linarith [hs]

def IsBiregular (G : SimpleGraph V) (d D : ℕ) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Finset.univ ∧
    (∀ v ∈ A, dg G v = d) ∧ (∀ v ∈ B, dg G v = D) ∧
    (∀ u v : V, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))

def claim_3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d D : ℕ), 0 < d → d < D →
    (∀ v : V, d ≤ dg G v) → (∀ v : V, dg G v ≤ D) →
    (∃ v : V, dg G v = d) → (∃ v : V, dg G v = D) →
    (Fintype.card V : ℝ) * Real.sqrt ((d : ℝ) * (D : ℝ)) / ((d : ℝ) + (D : ℝ)) ≤ R G ∧
      (R G = (Fintype.card V : ℝ) * Real.sqrt ((d : ℝ) * (D : ℝ)) / ((d : ℝ) + (D : ℝ)) →
        IsBiregular G d D)

theorem key_eq_case (d D i j : ℕ) (hd : 0 < d) (hdi : d ≤ i) (hiD : i ≤ D) (hdj : d ≤ j)
    (hjD : j ≤ D)
    (heq : Real.sqrt ((d : ℝ) * (D : ℝ)) / ((d : ℝ) + (D : ℝ)) *
        ((1 : ℝ) / (i : ℝ) + 1 / (j : ℝ)) = 1 / Real.sqrt ((i : ℝ) * (j : ℝ))) :
    (i = d ∧ j = D) ∨ (i = D ∧ j = d) := by
  have ha : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hx1 : (d : ℝ) ≤ (i : ℝ) := by exact_mod_cast hdi
  have hx2 : (i : ℝ) ≤ (D : ℝ) := by exact_mod_cast hiD
  have hy1 : (d : ℝ) ≤ (j : ℝ) := by exact_mod_cast hdj
  have hy2 : (j : ℝ) ≤ (D : ℝ) := by exact_mod_cast hjD
  have hD0 : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le ha (le_trans hx1 hx2)
  have hi0 : (0 : ℝ) < (i : ℝ) := lt_of_lt_of_le ha hx1
  have hj0 : (0 : ℝ) < (j : ℝ) := lt_of_lt_of_le ha hy1
  have hsum : (0 : ℝ) < (d : ℝ) + (D : ℝ) := by positivity
  have hij : (0 : ℝ) < (i : ℝ) * (j : ℝ) := by positivity
  have hsj : (0 : ℝ) < Real.sqrt ((i : ℝ) * (j : ℝ)) := Real.sqrt_pos.mpr hij
  have hstep : Real.sqrt ((d : ℝ) * (D : ℝ)) * ((i : ℝ) + (j : ℝ))
      = ((d : ℝ) + (D : ℝ)) * Real.sqrt ((i : ℝ) * (j : ℝ)) := by
    have h1 : (1 : ℝ) / (i : ℝ) + 1 / (j : ℝ) = ((i : ℝ) + (j : ℝ)) / ((i : ℝ) * (j : ℝ)) := by
      field_simp
      ring
    have h2 : (1 : ℝ) / Real.sqrt ((i : ℝ) * (j : ℝ))
        = Real.sqrt ((i : ℝ) * (j : ℝ)) / ((i : ℝ) * (j : ℝ)) := by
      rw [div_eq_div_iff (ne_of_gt hsj) (ne_of_gt hij), one_mul, ← sq]
      exact (Real.sq_sqrt (le_of_lt hij)).symm
    rw [h1, h2] at heq
    have hmul := congrArg (fun t => t * ((i : ℝ) * (j : ℝ))) heq
    field_simp at hmul
    nlinarith [hmul]
  have hprod : ((D : ℝ) * (i : ℝ) - (d : ℝ) * (j : ℝ)) * ((d : ℝ) * (i : ℝ) - (D : ℝ) * (j : ℝ))
      = (d : ℝ) * (D : ℝ) * ((i : ℝ) + (j : ℝ)) ^ 2
        - ((d : ℝ) + (D : ℝ)) ^ 2 * ((i : ℝ) * (j : ℝ)) := by ring
  have hsq : (d : ℝ) * (D : ℝ) * ((i : ℝ) + (j : ℝ)) ^ 2
      = ((d : ℝ) + (D : ℝ)) ^ 2 * ((i : ℝ) * (j : ℝ)) := by
    have h1 : (Real.sqrt ((d : ℝ) * (D : ℝ)) * ((i : ℝ) + (j : ℝ))) ^ 2
        = (((d : ℝ) + (D : ℝ)) * Real.sqrt ((i : ℝ) * (j : ℝ))) ^ 2 := by rw [hstep]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) * (D : ℝ)),
      Real.sq_sqrt (le_of_lt hij)] at h1
    linarith [h1]
  have hzero : ((D : ℝ) * (i : ℝ) - (d : ℝ) * (j : ℝ)) * ((d : ℝ) * (i : ℝ) - (D : ℝ) * (j : ℝ)) = 0 := by
    rw [hprod]
    linarith [hsq]
  rcases mul_eq_zero.mp hzero with hc | hc
  · left
    have hyb : (j : ℝ) = (D : ℝ) := by nlinarith
    have hxa : (i : ℝ) = (d : ℝ) := by nlinarith
    exact ⟨by exact_mod_cast hxa, by exact_mod_cast hyb⟩
  · right
    have hxb : (i : ℝ) = (D : ℝ) := by nlinarith
    have hya : (j : ℝ) = (d : ℝ) := by nlinarith
    exact ⟨by exact_mod_cast hxb, by exact_mod_cast hya⟩

theorem prove_claim_3 : claim_3 := by
  intro V _ _ G d D hd hdD hmin hmax hexd hexD
  have hne : ∀ v : V, dg G v ≠ 0 := by
    intro v hv
    have := hmin v
    omega
  have hD0 : (0 : ℝ) < (D : ℝ) := by
    have : 0 < D := lt_trans hd hdD
    exact_mod_cast this
  have hsum : (0 : ℝ) < (d : ℝ) + (D : ℝ) := by positivity
  have hc0 : (0 : ℝ) ≤ Real.sqrt ((d : ℝ) * (D : ℝ)) := Real.sqrt_nonneg _
  set c : ℝ := Real.sqrt ((d : ℝ) * (D : ℝ)) / ((d : ℝ) + (D : ℝ)) with hcdef
  have hcs : (0 : ℝ) ≤ c := by
    rw [hcdef]
    positivity
  -- 把 R 写成 c*n 加上误差项
  have hR := prove_claim_1 V G hne
  have hpoint : ∀ u v : V, G.Adj u v →
      c * ((1 : ℝ) / (dg G u) + 1 / (dg G v)) ≤ hgt G u * hgt G v := by
    intro u v huv
    rw [hgt_mul_eq]
    have h1 : d ≤ dg G u := hmin u
    have h2 : dg G u ≤ D := hmax u
    have h3 : d ≤ dg G v := hmin v
    have h4 : dg G v ≤ D := hmax v
    have hk := key_ineq d D (dg G u) (dg G v) hd h1 h2 h3 h4
    have hu0 : (0:ℝ) < (dg G u : ℝ) := by
      have := hne u
      exact_mod_cast Nat.pos_of_ne_zero this
    have hv0 : (0:ℝ) < (dg G v : ℝ) := by
      have := hne v
      exact_mod_cast Nat.pos_of_ne_zero this
    have hsq : (0:ℝ) < Real.sqrt ((dg G u : ℝ) * (dg G v : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hsqq : Real.sqrt ((dg G u : ℝ) * (dg G v : ℝ)) * Real.sqrt ((dg G u : ℝ) * (dg G v : ℝ))
        = (dg G u : ℝ) * (dg G v : ℝ) := by
      rw [← sq]
      exact Real.sq_sqrt (by positivity)
    rw [show c = Real.sqrt ((d : ℝ) * (D : ℝ)) / ((d : ℝ) + (D : ℝ)) from hcdef]
    field_simp
    nlinarith [hk, hsq, hsqq, hu0, hv0]
  have hbase : (∑ u : V, (nb G u).sum (fun v => c * ((1 : ℝ) / (dg G u) + 1 / (dg G v))))
      = 2 * ((Fintype.card V : ℝ) * c) := by
    have hsplit : ∀ u : V, (nb G u).sum (fun v => c * ((1 : ℝ) / (dg G u) + 1 / (dg G v)))
        = c * (nb G u).sum (fun _ => (1 : ℝ) / (dg G u))
          + c * (nb G u).sum (fun v => (1 : ℝ) / (dg G v)) := by
      intro u
      have h1 : (nb G u).sum (fun v => c * ((1 : ℝ) / (dg G u) + 1 / (dg G v)))
          = (nb G u).sum (fun v => c * ((1 : ℝ) / (dg G u)) + c * ((1 : ℝ) / (dg G v))) :=
        Finset.sum_congr rfl fun v _ => by ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h2 : (∑ u : V, (nb G u).sum (fun v => (1 : ℝ) / (dg G v))) = Fintype.card V := by
      rw [sum_nb_swap G (fun v => (1 : ℝ) / (dg G v))]
      have hstep : ∀ v : V, (dg G v : ℝ) * ((1 : ℝ) / (dg G v)) = 1 := by
        intro v
        have hp : (0 : ℝ) < (dg G v : ℝ) := by
          have := hne v
          exact_mod_cast Nat.pos_of_ne_zero this
        field_simp
      rw [Finset.sum_congr rfl (fun v _ => hstep v), sum_const_real, Finset.card_univ, mul_one]
    rw [Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_inv_deg G hne, h2]
    ring
  have hdec : R G = (Fintype.card V : ℝ) * c +
      (1 / 2) * ∑ u : V, (nb G u).sum (fun v => (hgt G u * hgt G v -
        c * ((1 : ℝ) / (dg G u) + 1 / (dg G v)))) := by
    have hR2 : R G = (1 / 2) * ∑ u : V, (nb G u).sum (fun v => hgt G u * hgt G v) := by
      unfold R
      congr 1
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => (hgt_mul_eq G u v).symm
    have hsub : (∑ u : V, (nb G u).sum (fun v => (hgt G u * hgt G v -
        c * ((1 : ℝ) / (dg G u) + 1 / (dg G v)))))
        = (∑ u : V, (nb G u).sum (fun v => hgt G u * hgt G v))
          - (∑ u : V, (nb G u).sum (fun v => c * ((1 : ℝ) / (dg G u) + 1 / (dg G v)))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_sub_distrib _ _
    rw [hR2, hsub, hbase]
    ring
  have hnonneg : ∀ u : V, ∀ v ∈ nb G u,
      0 ≤ hgt G u * hgt G v - c * ((1 : ℝ) / (dg G u) + 1 / (dg G v)) := by
    intro u v hv
    have := hpoint u v (mem_nb.mp hv)
    linarith
  have hsumε : 0 ≤ ∑ u : V, (nb G u).sum (fun v => (hgt G u * hgt G v -
      c * ((1 : ℝ) / (dg G u) + 1 / (dg G v)))) := by
    refine Finset.sum_nonneg fun u _ => ?_
    exact Finset.sum_nonneg fun v hv => hnonneg u v hv
  constructor
  · have h1 : (Fintype.card V : ℝ) * c
        = (Fintype.card V : ℝ) * Real.sqrt ((d : ℝ) * (D : ℝ)) / ((d : ℝ) + (D : ℝ)) := by
      rw [hcdef]
      ring
    have h2 : (0 : ℝ) ≤ (1 / 2) * ∑ u : V, (nb G u).sum (fun v => (hgt G u * hgt G v - c * ((1 : ℝ) / (dg G u) + 1 / (dg G v)))) := by
      have := hsumε
      linarith
    linarith [hdec, h1, h2]
  · intro heq
    have hzero : ∀ u : V, (nb G u).sum (fun v => (hgt G u * hgt G v -
        c * ((1 : ℝ) / (dg G u) + 1 / (dg G v)))) = 0 := by
      have hzero' : (∑ u : V, (nb G u).sum (fun v => (hgt G u * hgt G v -
          c * ((1 : ℝ) / (dg G u) + 1 / (dg G v))))) = 0 := by
        have h1 : (Fintype.card V : ℝ) * c
            = (Fintype.card V : ℝ) * Real.sqrt ((d : ℝ) * (D : ℝ)) / ((d : ℝ) + (D : ℝ)) := by
          rw [hcdef]
          ring
        linarith [heq, hdec, h1]
      intro u
      exact ((Finset.sum_eq_zero_iff_of_nonneg
        (fun u _ => Finset.sum_nonneg (fun v hv => hnonneg u v hv))).mp hzero') u
        (Finset.mem_univ u : u ∈ (Finset.univ : Finset V))
    have hterm : ∀ u v : V, G.Adj u v →
        0 = hgt G u * hgt G v - c * ((1 : ℝ) / (dg G u) + 1 / (dg G v)) := by
      intro u v huv
      have hmem : v ∈ nb G u := mem_nb.mpr huv
      exact ((Finset.sum_eq_zero_iff_of_nonneg (fun v hv => hnonneg u v hv)).mp
        (hzero u) v hmem).symm
    have hedge : ∀ u v : V, G.Adj u v → (dg G u = d ∧ dg G v = D) ∨ (dg G u = D ∧ dg G v = d) := by
      intro u v huv
      have h0 := hterm u v huv
      have heq2 : Real.sqrt ((d : ℝ) * (D : ℝ)) / ((d : ℝ) + (D : ℝ)) *
          ((1 : ℝ) / (dg G u) + 1 / (dg G v)) = 1 / Real.sqrt ((dg G u : ℝ) * (dg G v : ℝ)) := by
        have h1 : hgt G u * hgt G v = c * ((1 : ℝ) / (dg G u) + 1 / (dg G v)) := by linarith
        rw [← h1, hgt_mul_eq]
      exact key_eq_case d D (dg G u) (dg G v) hd (hmin u) (hmax u) (hmin v) (hmax v) heq2
    refine ⟨Finset.univ.filter (fun v : V => dg G v = d),
      Finset.univ.filter (fun v : V => dg G v = D), ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
      exact absurd (hv.symm.trans hv') (ne_of_lt hdD)
    · ext v
      have hv : dg G v = d ∨ dg G v = D := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hne v))
        have huv : G.Adj v u := mem_nb.mp hu
        rcases hedge v u huv with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h1
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => hv⟩
    · intro v hv
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hv
    · intro v hv
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hv
    · intro u v huv
      rcases hedge u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        exact ⟨by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h1,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h2⟩
      · right
        exact ⟨by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h1,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h2⟩

def InFamily (G : SimpleGraph V) (d D : ℕ) : Prop :=
  ∀ i : ℕ, d ≤ i → i ≤ D - 1 →
    ∃! v : V, dg G v = i ∧ ((nb G v).filter (fun w => dg G w = i + 1)).card = 1

/-- Theorem 2.7 的上界一半：连通图的 Randic 指数不超过 `n/2` 减去 `d` 到 `D-1` 的增量平方和。 -/
def claim_4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d D : ℕ), 0 < d → d < D → G.Connected →
    (∀ v : V, d ≤ dg G v) → (∀ v : V, dg G v ≤ D) →
    (∃ v : V, dg G v = d) → (∃ v : V, dg G v = D) →
    R G ≤ (Fintype.card V : ℝ) / 2 -
        ∑ i ∈ Finset.Icc d (D - 1),
          (1 / 2) * (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i : ℝ) + 1)) ^ 2

/-- Theorem 2.7 的等号情形：上界取等时 `G` 落在 Construction 2.2 的族 `F_{d,D}` 里。 -/
def claim_6 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d D : ℕ), 0 < d → d < D → G.Connected →
    (∀ v : V, d ≤ dg G v) → (∀ v : V, dg G v ≤ D) →
    (∃ v : V, dg G v = d) → (∃ v : V, dg G v = D) →
    R G = (Fintype.card V : ℝ) / 2 -
        ∑ i ∈ Finset.Icc d (D - 1),
          (1 / 2) * (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i : ℝ) + 1)) ^ 2 →
      InFamily G d D

/-! ## Lemma 2.5 -/

noncomputable def gs (t : ℕ) : ℝ := 1 / Real.sqrt (t : ℝ)

theorem gs_succ (i : ℕ) : gs (i + 1) = 1 / Real.sqrt ((i : ℝ) + 1) := by
  unfold gs
  rw [Nat.cast_add, Nat.cast_one]

theorem hgt_eq_gs (G : SimpleGraph V) (v : V) : hgt G v = gs (dg G v) := by
  unfold hgt gs
  rfl
/-! ### Lemma 2.5：族 `F_{d,D}` 的刻画与计数 -/

/-- `IsF`：Construction 2.2 / Example 2.3 里 `F_{d,D}` 族的一般成员的刻画。

* 最小度 `d`、最大度 `D`（都取到）；
* 对每个 `i ∈ [d, D-1]` 有一条「相邻层」边 `conn i`，两端度数为 `i` 和 `i+1`；
* 每条两端度数不同的边都是某个 `conn i` 或它的反向。

最后一条正是原文 Lemma 2.5 证明里用的结构：「恰有 `D-d` 条两端度数不同的边，且每条这样的边两端度数为 `i` 与 `i+1`」。 -/
def IsF (G : SimpleGraph V) (d D : ℕ) : Prop :=
  (∀ v : V, d ≤ dg G v ∧ dg G v ≤ D) ∧
  (∃ v : V, dg G v = d) ∧
  (∃ v : V, dg G v = D) ∧
  (∃ conn : ℕ → V × V,
    (∀ i ∈ Finset.Icc d (D - 1),
      dg G (conn i).1 = i ∧ dg G (conn i).2 = i + 1 ∧ G.Adj (conn i).1 (conn i).2) ∧
    (∀ u v : V, G.Adj u v → dg G u ≠ dg G v →
      ∃ i ∈ Finset.Icc d (D - 1),
        (u = (conn i).1 ∧ v = (conn i).2) ∨ (u = (conn i).2 ∧ v = (conn i).1)))

/-- 定理 2.4 恒等式右边的有序相邻对误差和 `Σ_u Σ_{v∈N(u)} (gs d(u) - gs d(v))²`。 -/
noncomputable def Dsum (G : SimpleGraph V) : ℝ :=
  ∑ u : V, (nb G u).sum (fun v => (gs (dg G u) - gs (dg G v)) ^ 2)

/-- 两端度数不同的有序对。 -/
noncomputable def mixedPairs (G : SimpleGraph V) : Finset (V × V) := by
  classical
  exact (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2 ∧ dg G p.1 ≠ dg G p.2)

theorem mem_mixed {G : SimpleGraph V} {p : V × V} :
    p ∈ mixedPairs G ↔ G.Adj p.1 p.2 ∧ dg G p.1 ≠ dg G p.2 := by
  classical
  simp only [mixedPairs, Finset.mem_filter, Finset.mem_univ, true_and]

/-- 把 `Dsum` 写成全体有序对上的和（不相邻的对贡献 0）。 -/
theorem dsum_mixed (G : SimpleGraph V) :
    Dsum G = ∑ p ∈ mixedPairs G, (gs (dg G p.1) - gs (dg G p.2)) ^ 2 := by
  classical
  have hzero : ∀ p ∈ (Finset.univ : Finset (V × V)), p ∉ mixedPairs G →
      (if G.Adj p.1 p.2 then (gs (dg G p.1) - gs (dg G p.2)) ^ 2 else 0) = 0 := by
    intro p _ hp
    have hcond : ¬ (G.Adj p.1 p.2 ∧ dg G p.1 ≠ dg G p.2) := fun h => hp (mem_mixed.mpr h)
    by_cases hadj : G.Adj p.1 p.2
    · have heq : dg G p.1 = dg G p.2 := by
        by_contra hne
        exact hcond ⟨hadj, hne⟩
      rw [if_pos hadj, heq]
      ring
    · rw [if_neg hadj]
  have hsub : ∀ p ∈ mixedPairs G,
      (if G.Adj p.1 p.2 then (gs (dg G p.1) - gs (dg G p.2)) ^ 2 else 0)
        = (gs (dg G p.1) - gs (dg G p.2)) ^ 2 := by
    intro p hp
    rw [if_pos (mem_mixed.mp hp).1]
  have hpair : Dsum G = ∑ p : V × V,
      (if G.Adj p.1 p.2 then (gs (dg G p.1) - gs (dg G p.2)) ^ 2 else 0) := by
    have h1 : ∀ u : V, (nb G u).sum (fun v => (gs (dg G u) - gs (dg G v)) ^ 2)
        = ∑ v : V, (if G.Adj u v then (gs (dg G u) - gs (dg G v)) ^ 2 else 0) := by
      intro u
      rw [nb, Finset.sum_filter]
    have hprod : (∑ u : V, ∑ v : V,
          (if G.Adj u v then (gs (dg G u) - gs (dg G v)) ^ 2 else 0))
        = ∑ p : V × V,
          (if G.Adj p.1 p.2 then (gs (dg G p.1) - gs (dg G p.2)) ^ 2 else 0) :=
      (Fintype.sum_prod_type
        (fun p : V × V => (if G.Adj p.1 p.2 then
          (gs (dg G p.1) - gs (dg G p.2)) ^ 2 else 0))).symm
    exact (Finset.sum_congr rfl fun u _ => h1 u).trans hprod
  have hsub_set : mixedPairs G ⊆ (Finset.univ : Finset (V × V)) := fun p _ => Finset.mem_univ p
  rw [hpair, ← Finset.sum_subset hsub_set hzero]
  exact Finset.sum_congr rfl hsub

/-- 核心计数：混合有序对恰好是 `conn i` 与它的反向（每个 `i` 两个方向），其余有序对差为 0，
于是 `Dsum = 2 Σ_i (gs i - gs (i+1))²`。 -/
theorem dsum_main (G : SimpleGraph V) (d D : ℕ) (conn : ℕ → V × V)
    (hconn : ∀ i ∈ Finset.Icc d (D - 1),
      dg G (conn i).1 = i ∧ dg G (conn i).2 = i + 1 ∧ G.Adj (conn i).1 (conn i).2)
    (hcover : ∀ u v : V, G.Adj u v → dg G u ≠ dg G v →
      ∃ i ∈ Finset.Icc d (D - 1),
        (u = (conn i).1 ∧ v = (conn i).2) ∨ (u = (conn i).2 ∧ v = (conn i).1)) :
    Dsum G = 2 * ∑ i ∈ Finset.Icc d (D - 1), (gs i - gs (i + 1)) ^ 2 := by
  classical
  have hmem1 : ∀ i ∈ Finset.Icc d (D - 1), conn i ∈ mixedPairs G := by
    intro i hi
    obtain ⟨h1, h2, hadj⟩ := hconn i hi
    refine mem_mixed.mpr ⟨hadj, ?_⟩
    rw [h1, h2]
    omega
  have hmem2 : ∀ i ∈ Finset.Icc d (D - 1), (conn i).swap ∈ mixedPairs G := by
    intro i hi
    obtain ⟨h1, h2, hadj⟩ := hconn i hi
    refine mem_mixed.mpr ⟨?_, ?_⟩
    · show G.Adj (conn i).2 (conn i).1
      exact (G.adj_comm _ _).mp hadj
    · show dg G (conn i).2 ≠ dg G (conn i).1
      rw [h1, h2]
      omega
  have hcov : ∀ p ∈ mixedPairs G, p ∈ (Finset.Icc d (D - 1)).image (fun i => conn i) ∪
      (Finset.Icc d (D - 1)).image (fun i => (conn i).swap) := by
    intro p hp
    obtain ⟨hadj, hne⟩ := mem_mixed.mp hp
    obtain ⟨i, hi, hcase⟩ := hcover p.1 p.2 hadj hne
    rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, (Prod.ext e1 e2).symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, (Prod.ext e1 e2).symm⟩)
  have heq : mixedPairs G = (Finset.Icc d (D - 1)).image (fun i => conn i) ∪
      (Finset.Icc d (D - 1)).image (fun i => (conn i).swap) := by
    ext p
    constructor
    · exact hcov p
    · intro hp
      rcases Finset.mem_union.mp hp with h | h
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
        exact hmem1 i hi
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
        exact hmem2 i hi
  have hdisj : Disjoint ((Finset.Icc d (D - 1)).image (fun i => conn i))
      ((Finset.Icc d (D - 1)).image (fun i => (conn i).swap)) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp hq
    obtain ⟨h1i, h2i, -⟩ := hconn i hi
    obtain ⟨h1j, h2j, -⟩ := hconn j hj
    have e1 : dg G (conn i).1 = j + 1 := by
      have h := congrArg (fun q : V × V => dg G q.1) hj'
      simp only [Prod.fst_swap, h2j] at h
      exact h.symm
    have e2 : dg G (conn i).2 = j := by
      have h := congrArg (fun q : V × V => dg G q.2) hj'
      simp only [Prod.snd_swap, h1j] at h
      exact h.symm
    rw [h1i] at e1
    rw [h2i] at e2
    omega
  have hinj : ∀ i ∈ Finset.Icc d (D - 1), ∀ j ∈ Finset.Icc d (D - 1),
      conn i = conn j → i = j := by
    intro i hi j hj he
    obtain ⟨h1i, -, -⟩ := hconn i hi
    obtain ⟨h1j, -, -⟩ := hconn j hj
    have h := congrArg (fun q : V × V => dg G q.1) he
    rw [h1i, h1j] at h
    exact h
  have hinjS : Set.InjOn conn (↑(Finset.Icc d (D - 1)) : Set ℕ) := by
    intro i hi j hj he
    exact hinj i hi j hj he
  have hinjS2 : Set.InjOn (fun i => (conn i).swap) (↑(Finset.Icc d (D - 1)) : Set ℕ) := by
    intro i hi j hj he
    exact hinj i hi j hj (Prod.swap_injective he)
  have hsum1 : (∑ i ∈ Finset.Icc d (D - 1),
        (gs (dg G (conn i).1) - gs (dg G (conn i).2)) ^ 2)
      = ∑ i ∈ Finset.Icc d (D - 1), (gs i - gs (i + 1)) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2, -⟩ := hconn i hi
    rw [h1, h2]
  have hsum2 : (∑ i ∈ Finset.Icc d (D - 1),
        (gs (dg G (conn i).swap.1) - gs (dg G (conn i).swap.2)) ^ 2)
      = ∑ i ∈ Finset.Icc d (D - 1), (gs i - gs (i + 1)) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2, -⟩ := hconn i hi
    rw [Prod.fst_swap, Prod.snd_swap, h1, h2]
    ring
  have hmain : Dsum G
      = (∑ i ∈ Finset.Icc d (D - 1),
          (gs (dg G (conn i).1) - gs (dg G (conn i).2)) ^ 2)
        + (∑ i ∈ Finset.Icc d (D - 1),
          (gs (dg G (conn i).swap.1) - gs (dg G (conn i).swap.2)) ^ 2) := by
    rw [dsum_mixed G, heq, Finset.sum_union hdisj, Finset.sum_image hinjS,
      Finset.sum_image hinjS2]
  rw [hmain, hsum1, hsum2, two_mul]

/-- Lemma 2.5（`gs` 写法）：由定理 2.4，只要数出混合对的贡献，就得到等式。 -/
theorem lemma25_gs (G : SimpleGraph V) (d D : ℕ) (hd : 0 < d) (hdD : d < D) (hF : IsF G d D) :
    R G = (Fintype.card V : ℝ) / 2 -
      ∑ i ∈ Finset.Icc d (D - 1), (1 / 2) * (gs i - gs (i + 1)) ^ 2 := by
  obtain ⟨hdeg, -, -, conn, hconn, hcover⟩ := hF
  have hne : ∀ v : V, dg G v ≠ 0 := by
    intro v hv
    have h1 : d ≤ dg G v := (hdeg v).1
    omega
  have hR := prove_claim_1 V G hne
  have hbridge : (∑ u : V, (nb G u).sum (fun v => (hgt G u - hgt G v) ^ 2)) = Dsum G := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [hgt_eq_gs G u, hgt_eq_gs G v]
  have hD := dsum_main G d D conn hconn hcover
  rw [hR, hbridge, hD, ← Finset.mul_sum]
  ring

/-- **Lemma 2.5**：若 Example 2.3 里的图 `F_{d,D}` 有 `n` 个顶点，则
`R(F_{d,D}) = n/2 - Σ_{i=d}^{D-1} ½ (1/√i - 1/√(i+1))²`。 -/
theorem lemma25 (G : SimpleGraph V) (d D : ℕ) (hd : 0 < d) (hdD : d < D) (hF : IsF G d D) :
    R G = (Fintype.card V : ℝ) / 2 -
      ∑ i ∈ Finset.Icc d (D - 1),
        (1 / 2) * (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i : ℝ) + 1)) ^ 2 := by
  rw [lemma25_gs G d D hd hdD hF]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show (1 / 2 : ℝ) * (gs i - gs (i + 1)) ^ 2
      = (1 / 2) * (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i : ℝ) + 1)) ^ 2
  rw [gs_succ]
  simp only [gs]

/-- `IsF` 蕴含 Construction 2.2 的刻画：对每个 `i ∈ [d, D-1]`，恰有一个度为 `i` 的顶点在
`V_{i+1}` 中恰有一个邻居（就是 `conn i` 的第一个端点）。 -/
theorem isF_construction (G : SimpleGraph V) (d D : ℕ) (hF : IsF G d D) :
    ∀ i : ℕ, d ≤ i → i ≤ D - 1 →
      ∃! v : V, dg G v = i ∧ ((nb G v).filter (fun w => dg G w = i + 1)).card = 1 := by
  classical
  obtain ⟨-, -, -, conn, hconn, hcover⟩ := hF
  intro i hdi hiD
  have hi : i ∈ Finset.Icc d (D - 1) := Finset.mem_Icc.mpr ⟨hdi, hiD⟩
  obtain ⟨h1, h2, hadj⟩ := hconn i hi
  have key : ∀ y z : V, G.Adj y z → dg G y = i → dg G z = i + 1 →
      y = (conn i).1 ∧ z = (conn i).2 := by
    intro y z hyz hy hz
    have hne : dg G y ≠ dg G z := by rw [hy, hz]; omega
    obtain ⟨j, hj, hcase⟩ := hcover y z hyz hne
    obtain ⟨j1, j2, -⟩ := hconn j hj
    rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have hji : j = i := by
        have h : dg G y = j := by rw [e1]; exact j1
        omega
      rw [hji] at e1 e2
      exact ⟨e1, e2⟩
    · exfalso
      have hy' : dg G y = j + 1 := by rw [e1]; exact j2
      have hz' : dg G z = j := by rw [e2]; exact j1
      omega
  have hfilter : (nb G (conn i).1).filter (fun z => dg G z = i + 1) = {(conn i).2} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_singleton.mpr (key (conn i).1 z (mem_nb.mp hz1) h1 hz2).2
    · intro hz
      rw [Finset.mem_singleton] at hz
      subst hz
      exact Finset.mem_filter.mpr ⟨mem_nb.mpr hadj, h2⟩
  refine ⟨(conn i).1, ⟨h1, ?_⟩, ?_⟩
  · rw [hfilter]
    simp
  · intro y hy
    obtain ⟨hydeg, hycard⟩ := hy
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hycard
    have hz' : z ∈ (nb G y).filter (fun w => dg G w = i + 1) := by
      rw [hz]
      exact Finset.mem_singleton_self z
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz'
    exact (key y z (mem_nb.mp hz1) hydeg hz2).1

/-! ## Example 2.3 的具体图 `F_{d,D}`

`d`、`D` 为奇数。第 `i` 层 `V_i` 的构造照原文：`d = 1` 时 `V_d = K_1`；`i = d` 或 `i = D` 时
`V_i` 取 `P_3 + ((i-1)/2) K_2` 的补图（在 `i+2` 个点上）；`d < i < D` 时取 `K_{i+1} - e`。
再把相邻两层各用一条边连起来（`D - d` 条边），使每个顶点在整张图里的度数正好是它所在的层号。
原文对 V_D 写的是 (d-1)/2 K_2，但同一段又说每个顶点在 V_i 里的度数是 i，
所以 V_D 只能按 (D-1)/2 K_2 读；这里就按这个自洽的读法写。 -/

/-- 第 `i` 层的顶点数。 -/
def lay (d D i : ℕ) : ℕ :=
  if i < d then 0
  else if i = 1 then 1
  else if i = d ∨ i = D then i + 2
  else i + 1

/-- `F_{d,D}` 的顶点：层号加层内编号。 -/
def Vtx (d D : ℕ) : Type := Σ i : Fin (D + 1), Fin (lay d D i.val)

instance instFintypeVtx (d D : ℕ) : Fintype (Vtx d D) := by
  unfold Vtx
  infer_instance

instance instDecidableEqVtx (d D : ℕ) : DecidableEq (Vtx d D) := by
  unfold Vtx
  infer_instance

/-- 层内去掉的边：`{0,1}`；端点层再去掉 P_3 的 `{1,2}` 与所有 `{2k+1,2k+2}`。 -/
def forbid (d D i j j' : ℕ) : Prop :=
  (j = 0 ∧ j' = 1) ∨ (j = 1 ∧ j' = 0) ∨
    ((i = d ∨ i = D) ∧ ((j % 2 = 1 ∧ j' = j + 1) ∨ (j' % 2 = 1 ∧ j = j' + 1)))

theorem forbid_symm (d D i j j') : forbid d D i j j' → forbid d D i j' j := by
  unfold forbid
  tauto

/-- 层内相邻：不同顶点且不是去掉的边。 -/
def same (d D i j j' : ℕ) : Prop := j ≠ j' ∧ ¬ forbid d D i j j'

theorem same_symm (d D i j j') : same d D i j j' → same d D i j' j := by
  intro h
  exact ⟨h.1.symm, fun hc => h.2 (forbid_symm d D i j' j hc)⟩

/-- 第 `i` 层连向上一层的顶点编号。 -/
def upIdx (i : ℕ) : ℕ := if i = 1 then 0 else 1

/-- 第 `j` 层接收下一层的顶点编号。 -/
def downIdx (D j : ℕ) : ℕ := if j = D then 1 else 0

/-- `F_{d,D}` 的邻接关系。 -/
def rel (d D : ℕ) (x y : Vtx d D) : Prop :=
  (x.1 = y.1 ∧ same d D x.1.val x.2.val y.2.val) ∨
    (y.1.val = x.1.val + 1 ∧ (x.2.val : ℕ) = upIdx x.1.val ∧
      (y.2.val : ℕ) = downIdx D y.1.val) ∨
      (x.1.val = y.1.val + 1 ∧ (y.2.val : ℕ) = upIdx y.1.val ∧
        (x.2.val : ℕ) = downIdx D x.1.val)

theorem rel_symm (d D : ℕ) : Std.Symm (rel d D) :=
  ⟨fun x y h => by
    obtain ⟨i, j⟩ := x
    obtain ⟨i', j'⟩ := y
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1
      exact Or.inl ⟨rfl, same_symm d D i.val j.val j'.val h2⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)⟩

theorem rel_irrefl (d D : ℕ) : Std.Irrefl (rel d D) :=
  ⟨fun x h => by
    obtain ⟨i, j⟩ := x
    rcases h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h.1 rfl
    · omega
    · omega⟩

/-- Example 2.3 的具体图 `F_{d,D}`。 -/
noncomputable def Fgraph (d D : ℕ) : SimpleGraph (Vtx d D) where
  Adj := rel d D
  symm := rel_symm d D
  loopless := rel_irrefl d D

def claim_5 : Prop :=
  ∀ d D : ℕ, Odd d → Odd D → 1 ≤ d → d < D →
    R (Fgraph d D) = (Fintype.card (Vtx d D) : ℝ) / 2 -
      ∑ i ∈ Finset.Icc d (D - 1),
        (1 / 2) * (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i : ℝ) + 1)) ^ 2

/-! ## Theorem 2.7 的上界

`F` 是 `½ (gs i - gs (i+1))²` 的前缀和；`core` 说明一段区间上的前缀和不超过端点差平方的一半；
沿一条从度为 `d` 的顶点到度为 `D` 的顶点的路径做望远镜求和，就得到整条路径上误差和的下界，
再与全图的误差和比较。 -/

theorem gs_anti {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) : gs q ≤ gs p := by
  unfold gs
  have hp0 : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  have hle : Real.sqrt (p : ℝ) ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hpq)
  exact one_div_le_one_div_of_le hp0 hle

theorem gs_nonneg_step (i : ℕ) (hi : 1 ≤ i) : (0 : ℝ) ≤ gs i - gs (i + 1) := by
  have := gs_anti hi (Nat.le_succ i)
  linarith

/-- 区间上的增量平方和不超过端点差平方的一半。 -/
theorem core {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    ∑ i ∈ Finset.Icc p (q - 1), (1 / 2) * (gs i - gs (i + 1)) ^ 2
      ≤ (1 / 2) * (gs p - gs q) ^ 2 := by
  have hnn : ∀ i ∈ Finset.Icc p (q - 1), (0 : ℝ) ≤ gs i - gs (i + 1) := by
    intro i hi
    have h1 : 1 ≤ i := le_trans hp (Finset.mem_Icc.mp hi).1
    exact gs_nonneg_step i h1
  have htel : ∑ i ∈ Finset.Icc p (q - 1), (gs i - gs (i + 1)) = gs p - gs q := by
    have hIcc : Finset.Icc p (q - 1) = Finset.Ico p q := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    have h1 := Finset.sum_range_sub (fun j => gs (p + j)) (q - p)
    have h2 : (∑ j ∈ Finset.range (q - p), (gs (p + j) - gs (p + j + 1)))
        = - ∑ j ∈ Finset.range (q - p), (gs (p + j + 1) - gs (p + j)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    simp only [Nat.add_assoc]
    rw [h1]
    have hpq' : p + (q - p) = q := by omega
    rw [hpq']
    ring
  have hsq := Finset.sum_sq_le_sq_sum_of_nonneg hnn
  rw [htel] at hsq
  have h2 : ∑ i ∈ Finset.Icc p (q - 1), (1 / 2) * (gs i - gs (i + 1)) ^ 2
      = (1 / 2) * ∑ i ∈ Finset.Icc p (q - 1), (gs i - gs (i + 1)) ^ 2 := by
    rw [Finset.mul_sum]
  rw [h2]
  linarith [hsq]

/-- `F t`：`½ (gs i - gs (i+1))²` 的前缀和。 -/
noncomputable def F (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 t, (1 / 2) * (gs i - gs (i + 1)) ^ 2

theorem F_nonneg (t : ℕ) : (0 : ℝ) ≤ F t := by
  unfold F
  exact Finset.sum_nonneg fun i _ => by positivity

theorem F_sub_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    F b - F a = ∑ i ∈ Finset.Ico a b, (1 / 2) * (gs i - gs (i + 1)) ^ 2 := by
  have hsub : Finset.Ico 1 b = Finset.Ico 1 a ∪ Finset.Ico a b := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ico 1 a) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_Ico] at hi hj
    omega
  unfold F
  rw [hsub, Finset.sum_union hdisj]
  ring

theorem F_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : F a ≤ F b := by
  have hsub := F_sub_of_le ha hab
  have hnn : (0 : ℝ) ≤ ∑ i ∈ Finset.Ico a b, (1 / 2) * (gs i - gs (i + 1)) ^ 2 :=
    Finset.sum_nonneg fun i _ => by positivity
  linarith

theorem ico_eq_icc {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : Finset.Ico a b = Finset.Icc a (b - 1) := by
  ext i
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- 单步：一段增量的平方和不超过这一步差平方的一半，也就是前缀和之差被这一步控制。 -/
theorem step_ge_Fdiff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |F b - F a| ≤ (1 / 2) * (gs a - gs b) ^ 2 := by
  have hterm : ∀ i : ℕ, (0 : ℝ) ≤ (1 / 2) * (gs i - gs (i + 1)) ^ 2 := fun i => by positivity
  rcases le_total a b with hab | hba
  · rw [F_sub_of_le ha hab, ico_eq_icc ha hab,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => hterm i)]
    exact core ha hab
  · have hsub := F_sub_of_le hb hba
    have hnn : (0 : ℝ) ≤ ∑ i ∈ Finset.Ico b a, (1 / 2) * (gs i - gs (i + 1)) ^ 2 :=
      Finset.sum_nonneg fun i _ => hterm i
    have hle : F b - F a ≤ 0 := by linarith
    have hneg : -(F b - F a) = ∑ i ∈ Finset.Ico b a, (1 / 2) * (gs i - gs (i + 1)) ^ 2 := by
      rw [← hsub]
      ring
    rw [abs_of_nonpos hle, hneg, ico_eq_icc hb hba,
      show (1 / 2) * (gs a - gs b) ^ 2 = (1 / 2) * (gs b - gs a) ^ 2 from by ring]
    exact core hb hba

open Classical

/-- 一条边的有序误差项；两端度数相同时为 0。 -/
noncomputable def E (G : SimpleGraph V) (a b : V) : ℝ :=
  if G.Adj a b then (gs (dg G a) - gs (dg G b)) ^ 2 else 0
theorem E_nonneg (G : SimpleGraph V) (a b : V) : (0 : ℝ) ≤ E G a b := by
  unfold E
  split_ifs with h
  · positivity
  · exact le_rfl

/-- 把 `Dsum` 写成全体有序对上的求和（不相邻的对贡献 0）。 -/
theorem dsum_pair (G : SimpleGraph V) :
    Dsum G = ∑ q : V × V, E G q.1 q.2 := by
  classical
  have h1 : ∀ u : V, (nb G u).sum (fun v => (gs (dg G u) - gs (dg G v)) ^ 2)
      = ∑ v : V, E G u v := by
    intro u
    rw [nb, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : G.Adj u v
    · rw [if_pos h]
      unfold E
      rw [if_pos h]
    · rw [if_neg h]
      unfold E
      rw [if_neg h]
  unfold Dsum
  rw [Finset.sum_congr rfl fun u _ => h1 u]
  exact (Fintype.sum_prod_type (fun q : V × V => E G q.1 q.2)).symm

/-- 路径（顶点不重复的走法）上的有向边都在 `Dsum` 里各出现一次，两个方向各一次。 -/
theorem walk_le_dsum (G : SimpleGraph V) {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    2 * (∑ k ∈ Finset.range p.length,
        (gs (dg G (p.getVert k)) - gs (dg G (p.getVert (k + 1)))) ^ 2) ≤ Dsum G := by
  classical
  have hinj : ∀ a b : ℕ, a ≤ p.length → b ≤ p.length → p.getVert a = p.getVert b → a = b := by
    intro a b ha hb hab
    exact hp.getVert_injOn ha hb hab
  have hstep1 : ∀ k ∈ Finset.range p.length,
      E G (p.getVert k) (p.getVert (k + 1))
        = (gs (dg G (p.getVert k)) - gs (dg G (p.getVert (k + 1)))) ^ 2 := by
    intro k hk
    have hadj : G.Adj (p.getVert k) (p.getVert (k + 1)) :=
      p.adj_getVert_succ (Finset.mem_range.mp hk)
    unfold E
    rw [if_pos hadj]
  have hstep2 : ∀ k ∈ Finset.range p.length,
      E G (p.getVert (k + 1)) (p.getVert k)
        = (gs (dg G (p.getVert k)) - gs (dg G (p.getVert (k + 1)))) ^ 2 := by
    intro k hk
    have hadj : G.Adj (p.getVert (k + 1)) (p.getVert k) :=
      (p.adj_getVert_succ (Finset.mem_range.mp hk)).symm
    unfold E
    rw [if_pos hadj]
    ring
  have hinj1 : ∀ a ∈ Finset.range p.length, ∀ b ∈ Finset.range p.length,
      (p.getVert a, p.getVert (a + 1)) = (p.getVert b, p.getVert (b + 1)) → a = b := by
    intro a ha b hb hab
    have h1 : p.getVert a = p.getVert b := congrArg Prod.fst hab
    exact hinj a b (Finset.mem_range.mp ha).le (Finset.mem_range.mp hb).le h1
  have hinj2 : ∀ a ∈ Finset.range p.length, ∀ b ∈ Finset.range p.length,
      (p.getVert (a + 1), p.getVert a) = (p.getVert (b + 1), p.getVert b) → a = b := by
    intro a ha b hb hab
    have ha' : a < p.length := Finset.mem_range.mp ha
    have hb' : b < p.length := Finset.mem_range.mp hb
    have h1 : p.getVert (a + 1) = p.getVert (b + 1) := congrArg Prod.fst hab
    have h2 : a + 1 = b + 1 := hinj (a + 1) (b + 1) (by omega) (by omega) h1
    omega
  have himg1 : ((Finset.range p.length).image (fun k => (p.getVert k, p.getVert (k + 1)))).sum
        (fun q => E G q.1 q.2)
      = ∑ k ∈ Finset.range p.length,
          (gs (dg G (p.getVert k)) - gs (dg G (p.getVert (k + 1)))) ^ 2 := by
    rw [Finset.sum_image hinj1]
    exact Finset.sum_congr rfl hstep1
  have himg2 : ((Finset.range p.length).image (fun k => (p.getVert (k + 1), p.getVert k))).sum
        (fun q => E G q.1 q.2)
      = ∑ k ∈ Finset.range p.length,
          (gs (dg G (p.getVert k)) - gs (dg G (p.getVert (k + 1)))) ^ 2 := by
    rw [Finset.sum_image hinj2]
    exact Finset.sum_congr rfl hstep2
  have hdisj : Disjoint ((Finset.range p.length).image (fun k => (p.getVert k, p.getVert (k + 1))))
      ((Finset.range p.length).image (fun k => (p.getVert (k + 1), p.getVert k))) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨b, hb, hbq⟩ := Finset.mem_image.mp hq'
    have ha' : a < p.length := Finset.mem_range.mp ha
    have hb' : b < p.length := Finset.mem_range.mp hb
    have e1 : p.getVert (b + 1) = p.getVert a := congrArg Prod.fst hbq
    have e2 : p.getVert b = p.getVert (a + 1) := congrArg Prod.snd hbq
    have h1 : b + 1 = a := hinj (b + 1) a (by omega) (by omega) e1
    have h2 : b = a + 1 := hinj b (a + 1) (by omega) (by omega) e2
    omega
  have hunion : (((Finset.range p.length).image (fun k => (p.getVert k, p.getVert (k + 1))))
        ∪ ((Finset.range p.length).image (fun k => (p.getVert (k + 1), p.getVert k)))).sum
        (fun q => E G q.1 q.2)
      = 2 * (∑ k ∈ Finset.range p.length,
          (gs (dg G (p.getVert k)) - gs (dg G (p.getVert (k + 1)))) ^ 2) := by
    rw [Finset.sum_union hdisj, himg1, himg2, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hle : (((Finset.range p.length).image (fun k => (p.getVert k, p.getVert (k + 1))))
        ∪ ((Finset.range p.length).image (fun k => (p.getVert (k + 1), p.getVert k)))).sum
        (fun q => E G q.1 q.2)
      ≤ ∑ q : V × V, E G q.1 q.2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun q _ _ => E_nonneg G q.1 q.2)
  rw [← hunion, dsum_pair G]
  exact hle

/-- 望远镜：沿路径把前缀和之差求和，得到两端之差。 -/
theorem walk_sum_ge (G : SimpleGraph V) {u v : V} (p : G.Walk u v) {d D : ℕ}
    (hd : 1 ≤ d) (hmin : ∀ w : V, d ≤ dg G w) (hu : dg G u = d) (hv : dg G v = D)
    (hdD : d ≤ D) :
    F D - F d ≤ ∑ k ∈ Finset.range p.length,
      (1 / 2) * (gs (dg G (p.getVert k)) - gs (dg G (p.getVert (k + 1)))) ^ 2 := by
  have hstep : ∀ k ∈ Finset.range p.length,
      |F (dg G (p.getVert (k + 1))) - F (dg G (p.getVert k))| ≤
        (1 / 2) * (gs (dg G (p.getVert k)) - gs (dg G (p.getVert (k + 1)))) ^ 2 := by
    intro k hk
    exact step_ge_Fdiff (le_trans hd (hmin _)) (le_trans hd (hmin _))
  have h1 : (∑ k ∈ Finset.range p.length,
        |F (dg G (p.getVert (k + 1))) - F (dg G (p.getVert k))|)
      ≤ ∑ k ∈ Finset.range p.length,
        (1 / 2) * (gs (dg G (p.getVert k)) - gs (dg G (p.getVert (k + 1)))) ^ 2 :=
    Finset.sum_le_sum hstep
  have h2 : |F (dg G v) - F (dg G u)| ≤ ∑ k ∈ Finset.range p.length,
      |F (dg G (p.getVert (k + 1))) - F (dg G (p.getVert k))| := by
    have h := Finset.abs_sum_le_sum_abs
      (fun k => F (dg G (p.getVert (k + 1))) - F (dg G (p.getVert k))) (Finset.range p.length)
    rw [Finset.sum_range_sub (fun k => F (dg G (p.getVert k))) p.length] at h
    simpa using h
  have h3 : F D - F d = |F (dg G v) - F (dg G u)| := by
    rw [hu, hv, abs_of_nonneg (sub_nonneg.mpr (F_mono hd hdD))]
  calc F D - F d = |F (dg G v) - F (dg G u)| := h3
    _ ≤ ∑ k ∈ Finset.range p.length,
          |F (dg G (p.getVert (k + 1))) - F (dg G (p.getVert k))| := h2
    _ ≤ ∑ k ∈ Finset.range p.length,
          (1 / 2) * (gs (dg G (p.getVert k)) - gs (dg G (p.getVert (k + 1)))) ^ 2 := h1

/-- **Theorem 2.7 的上界**。 -/
theorem prove_claim_4 : claim_4 := by
  intro V _ _ G d D hd hdD hconn hmin hmax hexd hexD
  have hd1 : 1 ≤ d := by omega
  have hdDle : d ≤ D := by omega
  have hne : ∀ v : V, dg G v ≠ 0 := by
    intro v hv
    have h1 := hmin v
    omega
  obtain ⟨u, hu⟩ := hexd
  obtain ⟨v, hv⟩ := hexD
  obtain ⟨p, hp⟩ := hconn.exists_isPath u v
  set S : ℝ := ∑ i ∈ Finset.Icc d (D - 1),
    (1 / 2) * (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i : ℝ) + 1)) ^ 2 with hSdef
  have hSeq : S = F D - F d := by
    rw [hSdef, F_sub_of_le hd1 hdDle, ico_eq_icc hd1 hdDle]
    exact Finset.sum_congr rfl fun i _ => by
      rw [gs_succ]
      rfl
  have hW : 4 * (∑ k ∈ Finset.range p.length,
        (1 / 2) * (gs (dg G (p.getVert k)) - gs (dg G (p.getVert (k + 1)))) ^ 2) ≤ Dsum G := by
    have heq : 4 * (∑ k ∈ Finset.range p.length,
          (1 / 2) * (gs (dg G (p.getVert k)) - gs (dg G (p.getVert (k + 1)))) ^ 2)
        = 2 * (∑ k ∈ Finset.range p.length,
          (gs (dg G (p.getVert k)) - gs (dg G (p.getVert (k + 1)))) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [heq]
    exact walk_le_dsum G p hp
  have hFW : F D - F d ≤ ∑ k ∈ Finset.range p.length,
      (1 / 2) * (gs (dg G (p.getVert k)) - gs (dg G (p.getVert (k + 1)))) ^ 2 :=
    walk_sum_ge G p hd1 hmin hu hv hdDle
  have hR := prove_claim_1 V G hne
  have hbridge : (∑ u : V, (nb G u).sum (fun v => (hgt G u - hgt G v) ^ 2)) = Dsum G := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hgt_eq_gs G u, hgt_eq_gs G v]
  have hquarter : S ≤ (1 / 4) * Dsum G := by linarith
  rw [hR, hbridge]
  rw [hSeq] at hquarter ⊢
  linarith

end Audit.A3350
