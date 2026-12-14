import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3355s9

inductive TableFile
  | cere
  | cereNoNs
  | dna0011
  | einsteinEn
  | influenza
  | kernel
  | worldLeaders
  | worldLeadersNoDots
  deriving DecidableEq

structure TableEntry where
  file : TableFile
  uncompressedSize : Nat
  dictionarySize : Nat
  parseSize : Nat
  reportedPercentage : Nat

def table3 : List TableEntry :=
  [ { file := .cere, uncompressedSize := 440, dictionarySize := 61, parseSize := 77, reportedPercentage := 31 },
    { file := .cereNoNs, uncompressedSize := 409, dictionarySize := 33, parseSize := 77, reportedPercentage := 27 },
    { file := .dna0011, uncompressedSize := 100, dictionarySize := 8, parseSize := 20, reportedPercentage := 27 },
    { file := .einsteinEn, uncompressedSize := 446, dictionarySize := 2, parseSize := 87, reportedPercentage := 20 },
    { file := .influenza, uncompressedSize := 148, dictionarySize := 16, parseSize := 28, reportedPercentage := 30 },
    { file := .kernel, uncompressedSize := 247, dictionarySize := 14, parseSize := 52, reportedPercentage := 26 },
    { file := .worldLeaders, uncompressedSize := 45, dictionarySize := 5, parseSize := 5, reportedPercentage := 21 },
    { file := .worldLeadersNoDots, uncompressedSize := 23, dictionarySize := 4, parseSize := 2, reportedPercentage := 23 } ]

def percentage (entry : TableEntry) : Nat :=
  100 * (entry.dictionarySize + entry.parseSize) / entry.uncompressedSize

def claim_1 : Prop :=
  ∀ entry ∈ table3,
    entry.reportedPercentage = percentage entry ∧
    5 ≤ entry.reportedPercentage ∧
    entry.reportedPercentage ≤ 31

end Audit.A3355s9
