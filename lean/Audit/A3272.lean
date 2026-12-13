import Mathlib

set_option autoImplicit false

namespace Audit.A3272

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

def claim_4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d D : ℕ), 0 < d → d < D → G.Connected →
    (∀ v : V, d ≤ dg G v) → (∀ v : V, dg G v ≤ D) →
    (∃ v : V, dg G v = d) → (∃ v : V, dg G v = D) →
    R G ≤ (Fintype.card V : ℝ) / 2 -
        ∑ i ∈ Finset.Icc d (D - 1),
          (1 / 2) * (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i : ℝ) + 1)) ^ 2 ∧
      (R G = (Fintype.card V : ℝ) / 2 -
        ∑ i ∈ Finset.Icc d (D - 1),
          (1 / 2) * (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i : ℝ) + 1)) ^ 2 →
        InFamily G d D)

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

def claim_5 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d D : ℕ), 0 < d → d < D →
    IsF G d D →
    R G = (Fintype.card V : ℝ) / 2 -
      ∑ i ∈ Finset.Icc d (D - 1),
        (1 / 2) * (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i : ℝ) + 1)) ^ 2

theorem prove_claim_5 : claim_5 := by
  intro V _ _ G d D hd hdD hF
  exact lemma25 G d D hd hdD hF

end Audit.A3272
