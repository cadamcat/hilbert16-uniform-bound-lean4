import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.FixedRegularContinuation
/-! # The compatible regular continuation of a selected matched start

Only the chosen matched starting chart is continued. Its actual
chronological completion retains the original added positions,
reference clock and power room at the prescribed realized width.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J : Endpoint source}

/-- The actual completion needed on one specified initial chart.
It is stated at the selected initial chart and its actual
completed continuation. -/
def RegularContinuationReceipt (B : Segment X X W) (p : Retention X J) (ρ : ℕ → ℝ) : Prop :=
  Reached source fun K => ∃ (g : Retention W K) (s : ℕ → ℕ) (earlier : J.Earlier K),
    J.path.length + W.path.length = K.path.length + X.path.length ∧
    g.chronological s ∧ g.sameInsertion p ∧
    (∃ (q : Retention W.first K.first) (u : ℕ → ℕ), q.Primitive u ∧ g.sameInsertion q) ∧
    J.AnchorsKept K earlier ∧ ∃ power : ℕ, 1 ≤ power ∧ RoomIn K.anchors.point (ρ ∘ J.indexAt K earlier) power
      (frozenSlice g.free K.anchors.point) K.field.core.realDomain

end Hilbert16.CleanRoom.InductionCases
