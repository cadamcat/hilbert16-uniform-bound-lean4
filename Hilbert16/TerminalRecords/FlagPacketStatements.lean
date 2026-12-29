import Hilbert16.Blueprint.Matching.UnboundedRecords.CommonFlagPacketSystem
/-!
# Common flag packets: assembly statements

A divergent enlarged terminal graph compiles to one saturated independent
flag carrying actual residual packets, current leading monomials, a positive
sum of squares, and a recoverable original free input. The helpers below
split that compilation into flag construction, per-call routing, finite
expression packets, leading normalization with the scalar sum of squares,
and anchor recovery. Sources: `11-counting.tex:838-879`;
`02-flags.tex:92-188`; `10-terminal.tex:846-946`.
-/

noncomputable section

namespace Hilbert16.TerminalRecords

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

/-- A saturated flag persists along a tail shift: scales, backgrounds and
all height comparisons reindex; eventual properties by cofinality and
limits by composition. Lets anchor domains drop finitely many bad
reference points while keeping saturation. -/
def ShiftedFlagStatement : Prop :=
  ∀ {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F),
    Saturated A →
    ∀ (N₀ : ℕ),
    ∃ B : FlagSequence F, Saturated B ∧
      (∀ q, B.scale q = A.scale (q + N₀)) ∧
      (∀ q, B.background q = A.background (q + N₀)) ∧
      B.backgroundLimit = A.backgroundLimit

end Hilbert16.TerminalRecords
