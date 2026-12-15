import Audit.A4011
import Audit.A4011s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4044

open Audit.A4011 Audit.A4011s4
open scoped Classical Topology
open Filter Finset

theorem comparison (a : ℕ) (p q : ℤ) :
    LinearIndependent ℚ (citedFamily a ((p : ℝ)/q)) ↔
      LinearIndependent ℚ (fun j : Fin (a+1) =>
        if j.val = 0 then (1:ℂ) else nikL j.val ((p:ℂ)/q)) := by
  let f := Complex.ofRealLI.toLinearMap.restrictScalars ℚ
  have eq : (fun j : Fin (a+1) =>
        if j.val = 0 then (1:ℂ) else nikL j.val ((p:ℂ)/q)) =
      f ∘ citedFamily a ((p:ℝ)/q) := by
    funext i
    change _ = ((citedFamily _ _ i : ℝ) : ℂ)
    simp [citedFamily,nikL,rivoalPolylog,apply_ite (fun x : ℝ => (x:ℂ)),Complex.ofReal_tsum]
  rw [eq]
  exact ⟨fun hi => hi.map' f (LinearMap.ker_eq_bot.mpr Complex.ofReal_injective),
    LinearIndependent.of_comp f⟩

theorem solution : Audit.A4011.claim_4 ↔ Audit.A4011s4.claim_1 := by
  constructor
  · intro h a ha p q hp
    exact (comparison a p q).mp (h a ha p q
      (fun e => by subst q; simp only [abs_zero] at hp; exact (not_lt.mpr (by positivity)) hp) hp)
  · intro h a ha p q _ hp
    exact (comparison a p q).mpr (h a ha p q hp)

end Sub.S4044
