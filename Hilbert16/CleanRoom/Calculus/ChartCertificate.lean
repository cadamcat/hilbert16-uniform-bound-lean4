import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.PlannedRequests
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
/-! # The three facts of a chart packet

A chart packet is certified by three facts. Its plans read the angles only by keeping them, keep the named domains,
have closed demands, read only the data before the ceiling and raise the orders at most to a fixed floor
(`ChartPlans`). On every family in the angular rooms of controls which pay a plan it has bounds whose columns are safe
where the column window lies in a good set, fixed with the request before the family (`PlannedChartBoundsOn`). And the
good set of every request meets the slow real curves in every interval of a fixed length far along the paths, in a
neighbourhood fixed with the request, as the columns of the answers of a list read it (`ChartGoodMeetsCurves`). The source chooses the safe columns
(`04-calculus.tex:118–122`, `03-separation.tex:155–160`); on the good set of all inputs the third fact holds for every
packet, and the second is that every ready column is safe (`plannedBounds_univ_iff`), so a packet with chart plans and
those bounds is certified (`ChartCertificate.ofBounds`).
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:90–158`; `07-regular.tex:511–641`;
`08-mixed.tex:606–644,1285–1297`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {κ : ScalarKernel a} {model : PrimitiveCertificate κ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {G : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)}

/-- The good sets of a chart packet meet the slow real curves as the columns of the answers of a list read them: for
every request an open neighbourhood of the base point and an order, such that at every length from three and from the
safe interval length of its working request on, the good set of the request at the lifts which any mark gives to the
free logs meets every slow real curve of the core in each interval of that length far along the paths, with the collar
window constant of the request, band by band: the column in the set of the column, and the entering window of a band
in the set of that band only. Only far along the paths: the meeting is asked past a common far threshold. One set per
request: the good set belongs to the request, not to a label or a derivative. The neighbourhood per request: the source
lets the ordinary neighbourhood shrink with each finite request. A band is read on its own window only.
Source: `03-separation.tex:92–94,149–172`; `04-calculus.tex:72–75,101–127`; `08-mixed.tex:606–644,1285–1297`. -/
def ChartGoodMeetsCurves (U : ChartFramePacket G word E V)
    (Good : PacketRequest m n k b → (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k))) : Prop :=
  ∀ R : PacketRequest m n k b, ∃ near : Set (ComplexSpace n), IsOpen near ∧ complexify b ∈ near ∧ ∃ order : ℕ,
    ∀ length : ℝ, 3 ≤ length → (U.data.plan R).working.safeIntervalLength ≤ length →
      ∀ mark : (ℂ → Fin k → ℂ) → Bool → Fin m → FlagLift F,
        MeetsCurves U.core (fun f => Good R (mark f)) near order length R.collarWindowConstant

/-- The good set of all inputs meets every curve. -/
theorem chartGoodMeetsCurves_univ (U : ChartFramePacket G word E V) :
    ChartGoodMeetsCurves U (fun _ _ _ => univ) :=
  fun R => ⟨univ, isOpen_univ, mem_univ _, 0, fun length three _ _ =>
    univ_meetsCurves_length R.collarWindowConstant (by linarith)⟩

/-- The three facts of a chart packet: chart plans, and for one good set fixed with each request bounds whose columns
are safe on it and the curves met by it.
Source: `03-separation.tex:91–112,149–204`; `04-calculus.tex:90–158`; `07-regular.tex:511–641`. -/
def ChartCertificate (U : ChartFramePacket G word E V) : Prop :=
  ChartPlans U ∧ ∃ Good : PacketRequest m n k b → (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k)),
    PlannedChartBoundsOn U Good ∧ ChartGoodMeetsCurves U Good

/-- A packet with chart plans and every ready column safe is certified on the good set of all inputs. -/
theorem ChartCertificate.ofBounds {U : ChartFramePacket G word E V} (plans : ChartPlans U)
    (bounds : PlannedChartBounds U) : ChartCertificate U :=
  ⟨plans, fun _ _ _ => univ, bounds.toPlannedBounds _, chartGoodMeetsCurves_univ U⟩

/-- A certificate on the good set of all inputs gives every ready column safe. -/
theorem ChartCertificate.bounds_of_univ {U : ChartFramePacket G word E V}
    (bounds : PlannedChartBoundsOn U fun _ _ _ => univ) : PlannedChartBounds U :=
  plannedBounds_univ_iff.mp bounds

#print axioms chartGoodMeetsCurves_univ
#print axioms ChartCertificate.ofBounds
#print axioms ChartCertificate.bounds_of_univ

end Hilbert16.CleanRoom.JointGrowth
