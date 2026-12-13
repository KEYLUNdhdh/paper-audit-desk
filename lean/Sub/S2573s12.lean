import Mathlib
import Audit.A2573
import Audit.A2573s12

set_option autoImplicit false

namespace Sub.S2573s12

theorem solution : Audit.A2573.claim_12 ↔ Audit.A2573s12.claim_1 := by
  have h12 : Audit.A2573.claim_12 := Audit.A2573.prove_claim_12
  have h1 : Audit.A2573s12.claim_1 := by
    refine ⟨fun c h p =>
      if c = 104302 then
        match p with
        | Audit.A2573s12.Phase.cube =>
            match h with
            | Audit.A2573s12.Heuristic.ptn => 152.98
            | Audit.A2573s12.Heuristic.rnd => 608.46
            | Audit.A2573s12.Heuristic.binCount => 263.23
            | Audit.A2573s12.Heuristic.varCount => 789.43
        | Audit.A2573s12.Phase.conquer =>
            match h with
            | Audit.A2573s12.Heuristic.ptn => 75.50
            | Audit.A2573s12.Heuristic.rnd => 174.94
            | Audit.A2573s12.Heuristic.binCount => 150.71
            | Audit.A2573s12.Heuristic.varCount => 263.79
        | Audit.A2573s12.Phase.total =>
            match h with
            | Audit.A2573s12.Heuristic.ptn => 228.48
            | Audit.A2573s12.Heuristic.rnd => 783.40
            | Audit.A2573s12.Heuristic.binCount => 413.94
            | Audit.A2573s12.Heuristic.varCount => 1053.22
        | Audit.A2573s12.Phase.pureCdcl => 1372.87
      else if c = 268551 then
        match p with
        | Audit.A2573s12.Phase.cube =>
            match h with
            | Audit.A2573s12.Heuristic.ptn => 74.03
            | Audit.A2573s12.Heuristic.rnd => 92.09
            | Audit.A2573s12.Heuristic.binCount => 98.93
            | Audit.A2573s12.Heuristic.varCount => 487.45
        | Audit.A2573s12.Phase.conquer =>
            match h with
            | Audit.A2573s12.Heuristic.ptn => 33.83
            | Audit.A2573s12.Heuristic.rnd => 48.82
            | Audit.A2573s12.Heuristic.binCount => 55.83
            | Audit.A2573s12.Heuristic.varCount => 220.27
        | Audit.A2573s12.Phase.total =>
            match h with
            | Audit.A2573s12.Heuristic.ptn => 107.86
            | Audit.A2573s12.Heuristic.rnd => 140.91
            | Audit.A2573s12.Heuristic.binCount => 154.76
            | Audit.A2573s12.Heuristic.varCount => 707.72
        | Audit.A2573s12.Phase.pureCdcl => 150.06
      else if c = 934589 then
        match p with
        | Audit.A2573s12.Phase.cube =>
            match h with
            | Audit.A2573s12.Heuristic.ptn => 136.94
            | Audit.A2573s12.Heuristic.rnd => 206.28
            | Audit.A2573s12.Heuristic.binCount => 156.78
            | Audit.A2573s12.Heuristic.varCount => 529.21
        | Audit.A2573s12.Phase.conquer =>
            match h with
            | Audit.A2573s12.Heuristic.ptn => 74.44
            | Audit.A2573s12.Heuristic.rnd => 121.99
            | Audit.A2573s12.Heuristic.binCount => 107.16
            | Audit.A2573s12.Heuristic.varCount => 235.70
        | Audit.A2573s12.Phase.total =>
            match h with
            | Audit.A2573s12.Heuristic.ptn => 211.38
            | Audit.A2573s12.Heuristic.rnd => 328.27
            | Audit.A2573s12.Heuristic.binCount => 263.94
            | Audit.A2573s12.Heuristic.varCount => 764.91
        | Audit.A2573s12.Phase.pureCdcl => 631.91
      else if c = 950025 then
        match p with
        | Audit.A2573s12.Phase.cube =>
            match h with
            | Audit.A2573s12.Heuristic.ptn => 143.69
            | Audit.A2573s12.Heuristic.rnd => 152.49
            | Audit.A2573s12.Heuristic.binCount => 203.18
            | Audit.A2573s12.Heuristic.varCount => 550.47
        | Audit.A2573s12.Phase.conquer =>
            match h with
            | Audit.A2573s12.Heuristic.ptn => 74.09
            | Audit.A2573s12.Heuristic.rnd => 99.67
            | Audit.A2573s12.Heuristic.binCount => 138.09
            | Audit.A2573s12.Heuristic.varCount => 226.99
        | Audit.A2573s12.Phase.total =>
            match h with
            | Audit.A2573s12.Heuristic.ptn => 217.78
            | Audit.A2573s12.Heuristic.rnd => 252.16
            | Audit.A2573s12.Heuristic.binCount => 341.27
            | Audit.A2573s12.Heuristic.varCount => 777.46
        | Audit.A2573s12.Phase.pureCdcl => 330.61
      else if c = 980757 then
        match p with
        | Audit.A2573s12.Phase.cube =>
            match h with
            | Audit.A2573s12.Heuristic.ptn => 112.22
            | Audit.A2573s12.Heuristic.rnd => 170.34
            | Audit.A2573s12.Heuristic.binCount => 181.14
            | Audit.A2573s12.Heuristic.varCount => 685.04
        | Audit.A2573s12.Phase.conquer =>
            match h with
            | Audit.A2573s12.Heuristic.ptn => 30.41
            | Audit.A2573s12.Heuristic.rnd => 53.90
            | Audit.A2573s12.Heuristic.binCount => 60.53
            | Audit.A2573s12.Heuristic.varCount => 160.93
        | Audit.A2573s12.Phase.total =>
            match h with
            | Audit.A2573s12.Heuristic.ptn => 142.63
            | Audit.A2573s12.Heuristic.rnd => 224.24
            | Audit.A2573s12.Heuristic.binCount => 241.67
            | Audit.A2573s12.Heuristic.varCount => 845.97
        | Audit.A2573s12.Phase.pureCdcl => 155.57
      else 0, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Audit.A2573s12.rowTimes
      exact ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by intro h; cases h <;> rfl, by show (228.48 : ℚ) = 152.98 + 75.50; norm_num, by show (783.40 : ℚ) = 608.46 + 174.94; norm_num, by show (413.94 : ℚ) = 263.23 + 150.71; norm_num, by show (1053.22 : ℚ) = 789.43 + 263.79; norm_num⟩
    · unfold Audit.A2573s12.rowTimes
      exact ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by intro h; cases h <;> rfl, by show (107.86 : ℚ) = 74.03 + 33.83; norm_num, by show (140.91 : ℚ) = 92.09 + 48.82; norm_num, by show (154.76 : ℚ) = 98.93 + 55.83; norm_num, by show (707.72 : ℚ) = 487.45 + 220.27; norm_num⟩
    · unfold Audit.A2573s12.rowTimes
      exact ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by intro h; cases h <;> rfl, by show (211.38 : ℚ) = 136.94 + 74.44; norm_num, by show (328.27 : ℚ) = 206.28 + 121.99; norm_num, by show (263.94 : ℚ) = 156.78 + 107.16; norm_num, by show (764.91 : ℚ) = 529.21 + 235.70; norm_num⟩
    · unfold Audit.A2573s12.rowTimes
      exact ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by intro h; cases h <;> rfl, by show (217.78 : ℚ) = 143.69 + 74.09; norm_num, by show (252.16 : ℚ) = 152.49 + 99.67; norm_num, by show (341.27 : ℚ) = 203.18 + 138.09; norm_num, by show (777.46 : ℚ) = 550.47 + 226.99; norm_num⟩
    · unfold Audit.A2573s12.rowTimes
      exact ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by intro h; cases h <;> rfl, by show (142.63 : ℚ) = 112.22 + 30.41; norm_num, by show (224.24 : ℚ) = 170.34 + 53.90; norm_num, by show (241.67 : ℚ) = 181.14 + 60.53; norm_num, by show (845.97 : ℚ) = 685.04 + 160.93; norm_num⟩
  exact ⟨fun _ => h1, fun _ => h12⟩

end Sub.S2573s12
