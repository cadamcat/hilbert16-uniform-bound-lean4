import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChildSelection
import Hilbert16.CleanRoom.Calculus.ScheduledGapFromJets
import Hilbert16.CleanRoom.Calculus.ScheduledGapService
import Hilbert16.CleanRoom.Calculus.ScheduledNonnegativeChildren
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGaps
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedChildren
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeAll
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeLimit
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The common geometry of a positive occurrence

Use the same marked estimates for the ordinary gap readings and
for the second trials. They can be used at every backstep after
the common numerical orders and request classes have been chosen.
Source: `04-calculus.tex:34–77,223–231,494–537,540–605,795–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint JointGrowth JointGrowth.ReserveDraft.PreparedListAnswerData

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C}

theorem ScheduledSourcedChart.scalarGeometry_of_children (H : ScheduledSourcedChart V near order Y)
    (e : Fin v) (positive : (Y e).core.tree.array.IsPositive)
    (children : GapChildren (Y e).core V) : ScalarGeometry V (Y e).core := by
  refine ⟨H.floors.gapsOfChildren H.shape e (H.datum e) positive children (wedgeDelay_nonneg m)
    (gapInterior (H.datum e).regime), fun _ => ?_⟩
  have carried : CarriedOn (H.datum e) V.chart V.power := by
    unfold CarriedOn
    rw [H.carriers]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨r, low, replies⟩ := H.floors.secondTrials H.shape e (H.datum e) carried children
  exact ⟨H.datum e, H.paths e, r, low, H.data e, carried, replies⟩

#print axioms ScheduledSourcedChart.scalarGeometry_of_children

end Hilbert16.CleanRoom.Route
