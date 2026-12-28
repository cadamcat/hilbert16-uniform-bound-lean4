import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # The complete comparison on all prefixes of a calculation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft Hilbert16.FlagSequences Hilbert16.LocalElimination
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}


namespace ScheduledPreparedRetention

variable {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)

/-- Every matched position uses its own pair of reached stages and
the input and clock of their actual suffixes.
Source: `04-calculus.tex:1107–1137`; `05-elimination.tex:254–269,410–435`. -/
def PositionMatch (sub : ℕ → ℕ) (old : ScheduledPreparedPosition source (E.n + E.k))
    (new : ScheduledPreparedPosition source (D.n + D.k))
    (compare : SlotComparison source := fun _ _ g => g.arrays) : Prop :=
  p.PrefixMatch sub old new compare (fun _ _ g s => g.EarlierPairs s)

/-- The synchronized retest may first select a common cofinal reference.
All other operations in this comparison occur at matched positions. -/
def Chronological (sub : ℕ → ℕ) (compare : SlotComparison source := fun _ _ g => g.arrays) : Prop :=
  p.SameStage sub (compare E D p) ∧ p.Passive ∧
    ∃ skip : ℕ, skip ≤ 1 ∧ (skip = 1 → D.instructions[0]? = some .select) ∧
      List.Forall₂ (fun old new => p.PositionMatch sub old new compare) E.path (D.path.drop skip)


variable {p} {s : ℕ → ℕ} {compare : SlotComparison source}

theorem Chronological.earlier (whole : p.Chronological s compare) : p.EarlierPairs s := by
  obtain ⟨skip, bound, selected, matched⟩ := whole.2.2
  exact earlier_of_matches (compare := compare) bound selected matched

theorem EarlierPairs.chronological {c : Fin (E.d+1) → Prop} (deep : p.EarlierPairs s)
    (same : p.SameStage s c) (pass : p.Passive) : p.Chronological s (noSlots source) :=
  ⟨⟨same.strict, same.anchors, same.clock, same.common, fun _ => True.intro⟩, pass, deep.open_layer⟩

#print axioms Chronological.earlier
#print axioms EarlierPairs.chronological

end ScheduledPreparedRetention

end Hilbert16.CleanRoom
