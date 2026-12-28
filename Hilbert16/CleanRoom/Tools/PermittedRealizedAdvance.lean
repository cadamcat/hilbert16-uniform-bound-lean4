import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.NamedReplaySuffix
import Hilbert16.CleanRoom.Tools.PermittedRealization
import Hilbert16.CleanRoom.Tools.RealizationSelectTail
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The block replayed on the realization of a permitted plan

The realization of a permitted plan carries the named replay data of its start
against the selected primitive chart, with the corrections of the block on the
same clocks. The whole block, adjustments included, is therefore replayed on the
realization, with the closed pairing passed to the end.
Source: `05-elimination.tex:593–605,636–659,870–909,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The block of a permitted plan is replayed on the admitted realization of
the plan, through the named data of its start. -/
theorem Permitted.realized_advance (calculus : Packages.FormulaPacketClosure source)
    (arrays : PureSelectedGraphArrays source) {X I V : Endpoint source} {R : FloorPlan I}
    {B : Segment X I V} {centers : List (ActiveCenter source)} (allowed : R.Permitted B centers)
    (lim : Tendsto R.value atTop (𝓝 0)) :
    ∃ (U : Type) (Y : Fin (I.d+1) → RealPacketField U R.extension.signature R.extension.ordinaryCount
        R.extension.flag.ordinaryLimit) (D : PacketRegimeWitness (Y 0).core) (H : StageHistory source Y D)
      (p : Retention I H.endpoint) (z : ℕ → ℕ) (J : Endpoint source) (u : ℕ → ℕ),
      StrictMono z ∧ p.Admitted (I.indexAt V B.earlier ∘ z) ∧
      (∀ strict : Bool, p.ClosedThrough (I.indexAt V B.earlier ∘ z) strict) ∧
      (∀ strict : Bool, p.ClosedThroughFront (I.indexAt V B.earlier ∘ z) strict) ∧
      p.ClosedAdvance V J (I.indexAt V B.earlier ∘ z) z u := by
  obtain ⟨U,Y,D,H,p,r,z,_,hz,_,_,_,_,adm,closed,closedFront,_,_,_,_,_,_,_,J,u,g,first,ins,data,corrected⟩ :=
    allowed.realized_named calculus arrays lim
  exact ⟨U,Y,D,H,p,z,J,u,hz,adm,closed,closedFront,
    Endpoint.Earlier.replay_named_suffix_closed B.earlier p calculus arrays hz first data g ins corrected⟩

#print axioms Permitted.realized_advance

end Hilbert16.CleanRoom.FloorPlan
