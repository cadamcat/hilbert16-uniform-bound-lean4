import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.HeldPreparationLists
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LaterWordJoinLoose
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.InversePackets.ImplicitTrial.BackgroundTailData.Transport
import Hilbert16.InversePackets.ImplicitTrial.FullPacketTailData
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailAtlas
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Construction
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.History
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Pending.TailKeepsHeldDemands
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.Tails
/-! # Source data of actual operational tails at their original band -/

noncomputable section

namespace Hilbert16.InversePackets

open Hilbert16.Blueprint Hilbert16.OwningSymbols

/-- Retain the source data of the actual zero-prefix tail at its own band.
The original context and tail cuts precede each family, including the
entering-fringe use of the root when there is an earlier band.
The base pays the backward interval and the chosen summands are supported
at the exposed cutoffs. Source: 03-separation.tex:91–147,174–205,1380–1392
and 04-calculus.tex:46–77,95–158,245–313,356–402,407–429. -/
theorem exists_source_truncated_later_tail_data {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (D : PacketData C) (p : Fin m)
    (g : Bool → LiftedFunction Tag (n + k))
    (T : PacketTailCore C D p 0 g)
    (laws : T.KeepsHeldDemands) (reads : TailDemandReadsWords T) (planHeld : PlanKeepsHeld D)
    (stable : Hilbert16.IndependentDerivatives.TailBackstepStable T)
    (hsrc : OperationalLaterTailData.History.SupportedChoices stable) :
    Nonempty (LaterTailData C (operationalLaterTailAtlas T)) := by
  exact ⟨OperationalLaterTailData.tailData T laws reads planHeld stable hsrc⟩

end Hilbert16.InversePackets
