import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedLowerThicknessFamily
import Hilbert16.CleanRoom.Tools.CenterRecordAtInitial
import Hilbert16.CleanRoom.Tools.MeasuredWidthCalibration
import Hilbert16.CleanRoom.Tools.ReferenceTransverseTransport
import Hilbert16.CleanRoom.Tools.ThicknessReferenceCalibration
/-! # Calibrating the fixed lower family before lifting

A sufficiently accurate lower member controls the logarithmic
width at its own selected corrected reference. The specified
physical transverse coordinate is negligible at all ambient
width powers, so the chosen fixed thickness exponent is calibrated
for every such lower member. Source: `05-elimination.tex:870–950`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e count : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I V J K E : Endpoint source} {i : Fin (Y.d+1)}
  {B : Segment Y I V} {refs : Fin count ↪ Fin (I.n+I.k)} {plan : List (PendingStep I.m I.k)}
  {p : Retention I J} {s : ℕ → ℕ} {u : StageWidth J}
  {D : PrefixData J} {M order accuracy st : ℕ}
  {C : Segment Y J E} {L : Layout C e count} {R : LiftRequest X K L}

/-- The measured logarithmic comparison pays both actual calibration
and the ratio to the physical-hit width at the fixed thickness. -/
theorem calibrated_of_lower_start (calculus : Packages.FormulaPacketClosure source)
    (reg : u.Regular J) (lower : MeasuredMember i B plan refs p s u M order accuracy D C L st)
    (startError : L.RecordError (C.hitScale (u.current J ∘ J.anchors.point))
      (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy)
    (exo : L.ExogenousAnchorsKept) (large : max 1 (D.powers 0).availableSource < accuracy)
    (width : EqOn (u.current J) (R.width.current K ∘ K.inputAt J R.augmented.2.2.2.1) J.field.core.realDomain)
    {d l : ℕ} {a : Space l} {floor : ThicknessFloor d l K.m K.k}
    (mode : R.mode = .thickness a 0 floor)
    (small : ∀ N : ℕ, ∀ᶠ i in atTop, |R.physicalWidth i| ≤ (R.width.current K (K.anchors.point i))^N) :
    R.Calibrated ∧ Tendsto (fun t => R.physicalWidth (R.referenceIndex t) / R.hitScale t) atTop (𝓝 0) := by
  have error := R.reference_width_error_of_accurate_member_of_start calculus reg width lower startError exo large
  have tiny := reference_transverse_negligible (R := R) calculus reg width small error
  exact R.thickness_calibrates_of_reference_negligible calculus mode (tiny (floor.power+1))

/-- Calibration from an accurate member of an aligned block. -/
theorem calibrated_of_aligned_lower (calculus : Packages.FormulaPacketClosure source)
    (reg : u.Regular J) (aligned : I.AnchorsKept V B.earlier) (start : p.Starts s)
    (lower : MeasuredMember i B plan refs p s u M order accuracy D C L st)
    (exo : L.ExogenousAnchorsKept) (large : max 1 (D.powers 0).availableSource < accuracy)
    (width : EqOn (u.current J) (R.width.current K ∘ K.inputAt J R.augmented.2.2.2.1) J.field.core.realDomain)
    {d l : ℕ} {a : Space l} {floor : ThicknessFloor d l K.m K.k}
    (mode : R.mode = .thickness a 0 floor)
    (small : ∀ N : ℕ, ∀ᶠ i in atTop, |R.physicalWidth i| ≤ (R.width.current K (K.anchors.point i))^N) :
    R.Calibrated ∧ Tendsto (fun t => R.physicalWidth (R.referenceIndex t) / R.hitScale t) atTop (𝓝 0) :=
  calibrated_of_lower_start calculus reg lower (lower.record_error_at_initial aligned start) exo large width mode small

#print axioms calibrated_of_lower_start
#print axioms calibrated_of_aligned_lower

end Hilbert16.CleanRoom.LiftRequest
