import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorAvailability
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorProduction
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledDirectPlan
import Hilbert16.CleanRoom.Calculus.ScheduledDirectProduction
import Hilbert16.CleanRoom.Calculus.ScheduledDirectRebase
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSlot
import Hilbert16.CleanRoom.Calculus.ScheduledDirectState
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSupply
import Hilbert16.CleanRoom.Calculus.ScheduledGuardedEvolution
import Hilbert16.CleanRoom.Calculus.ScheduledSampleSupply
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAdditionalSampleHistories
import Hilbert16.CleanRoom.Tools.JointLawAnalyticPreparedRebase
import Hilbert16.OneRateLayers.PathSupply.Continuation
/-! # Continuation of the native and the direct window histories

At every held entrance the previous history pays the words, the
items, and their entering prefixes. The direct window construction
retains the whole collar, and its common shift keeps the rooms nested.
Source: `03-separation.tex:91–147,191–205,1211–1299,1335–1354`,
`04-calculus.tex:34–77,704–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint JointGrowth JointGrowth.ReserveDraft Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem usesPaidContinuations (C : PacketCore Tag F n b) : UsesPaidContinuations C := by
  intro K carrier growth area ctx P B paid
  exact ⟨paid.anchors, ⟨paid.selected, paid.families paid.anchors⟩, paid.samples⟩

theorem directWindowEvolution (C : PacketCore Tag F n b) : DirectWindowEvolution C := by
  intro V near growth P B
  have advance : DirectWindowState.Continues P near := by
    intro h R later kept
    obtain ⟨t, continued, collars, constant⟩ :=
      h.continues B.selected B.service B.regime B.below R later kept.items kept.entries
    exact ⟨t, continued, fun sign j held low _ inside _ => collars sign j held low inside, constant⟩
  refine ⟨advance, ?_⟩
  intro R old selected Q later kept range fit _
  obtain ⟨W, refines, extension, fits, joins, collar, minimum, positive, backstep, moved⟩ :=
    B.guardedRebase advance R old selected Q later kept.items kept.entries range fit
  refine ⟨W, refines, extension, fits, joins, collar, minimum, positive, backstep, fun shift allowed => ?_⟩
  obtain ⟨next, exactStates, floor, successor, names, clock, phase, certified, labels, rooms⟩ := moved shift allowed
  exact ⟨next, exactStates, floor, successor, names, clock, phase, certified, labels, fun _ => rooms⟩

#print axioms usesPaidContinuations
#print axioms directWindowEvolution

end Hilbert16.CleanRoom.Route
