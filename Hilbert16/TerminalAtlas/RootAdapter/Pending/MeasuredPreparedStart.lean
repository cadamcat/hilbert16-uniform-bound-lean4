import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticCore
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticRule
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOperations
import Hilbert16.CleanRoom.Calculus.ScheduledSweptRecut
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.WeightedCurves.SweptListedLaw
import Hilbert16.FramePolynomial.Atom
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredLibrary
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredNativeRecipe
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativePreparedStart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptNativeRecipe
/-! # The recorded scalar on a measured primitive library -/

set_option autoImplicit false
open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open JointGrowth JointGrowth.LaterWordsDraft

variable {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Select the scalar of the extended recipe, retaining the very
chart and estimates used to read that occurrence.
Source: `04-calculus.tex:34–77,95–127,223–241,662–673,1107–1144`. -/
def measuredStartLists (F : FlagSignature m k) (b : Space n) : NativeStartLists F b where
  law L T := MeasuredLibrary L T
  receipt L := MeasuredLibrary L (fun _ : Fin 1 => FrameAtom.context L)
  rules K := by
    constructor
    · exact fun h => MeasuredLibrary.listed h
    · rintro _ _ ⟨V, near, order, h⟩ c context j
      exact ⟨V, near, order, h.coordinate K c context j⟩
    · rintro _ _ ⟨V, near, order, h⟩ c γ
      exact ⟨V, near, order, h.monomial c γ⟩
    · rintro _ _ ⟨V, near, order, h⟩ c context L inside
      exact ⟨V, near, order, h.ordinaryAnalytic c context L inside⟩
    · rintro _ _ _ ⟨V, near, order, h⟩ X p c context input same
      exact ⟨V, near, order, h.polynomial X p c context input same⟩
  swept h := by
    obtain ⟨_, _, _, law⟩ := h
    exact law.swept
  select h := MeasuredLibrary.select h
  restrict := by
    rintro v L T ⟨V, near, order, law⟩ O W context inside nonempty regime
    exact ⟨V.recut context, near, order, law.recut context inside nonempty regime⟩

/-- The selected scalar has a scheduled record, including the three
selectors for the same finite list. -/
theorem measuredStartLists_recorded {L : PacketCore (FlagLift F) F n b}
    (receipt : (measuredStartLists F b).receipt L) :
    ScheduledPreparedRecorded L (fun _ : Fin 1 => L) := by
  obtain ⟨_, _, _, law⟩ := receipt
  exact law.recorded (fun _ => subset_rfl)

#print axioms measuredStartLists
#print axioms measuredStartLists_recorded

end Hilbert16.CleanRoom.Refinement
