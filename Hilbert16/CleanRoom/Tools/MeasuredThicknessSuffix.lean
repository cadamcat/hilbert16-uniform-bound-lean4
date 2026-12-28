import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonEnd
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CenterRecordWidthTransfer
import Hilbert16.CleanRoom.Tools.CorrectedPrecision
import Hilbert16.CleanRoom.Tools.CorrectedThicknessExogenous
import Hilbert16.CleanRoom.Tools.CorrectedThicknessRecords
import Hilbert16.CleanRoom.Tools.FixedThicknessCorrection
import Hilbert16.CleanRoom.Tools.InverseRecordImageCut
import Hilbert16.CleanRoom.Tools.InverseTangentRoom
import Hilbert16.CleanRoom.Tools.LowerInverseAccuracyAtWidth
import Hilbert16.CleanRoom.Tools.MeasuredPrecision
import Hilbert16.CleanRoom.Tools.PrefixWidthTransfer
import Hilbert16.CleanRoom.Tools.ThicknessMeasuredInverse
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
import Hilbert16.CleanRoom.WidthScale
/-! # The measured suffix at its fixed corrected width

The lower family pays the selected inverse-record and record-value
precisions at its original width. The bounded logarithmic comparison
transfers these to the corrected reference. Increasing the finite
replay precision pays the full inverse-record tangent estimate,
leaving all chosen source and image powers fixed.
Source: `05-elimination.tex:636–685,891–909,931–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r order lowerPrecision replay inverseAccuracy recordPrecision : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {M : Layout V e r} {u : StageWidth J}
  {fixed : PrefixData J} {profile : PrefixData I} {N trial : ℕ → ℕ}

/-- The measured terminal powers depend only on the fixed lower
and lifted profiles and the final comparison radius. -/
def measuredSuffixPowers (fixed : PrefixData J) (profile : PrefixData I) (N : ℕ → ℕ) : Powers :=
  let old := (fixed.weakenWidth 2).powers fixed.shape.length
  let new := profile.powers profile.shape.length
  new.recordImage (measuredSource old new (N fixed.shape.length))

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual selected correction supplies measured inverse
bounds, record-value accuracy, and the unchanged exogenous inputs
at the fixed common corrected width. -/
theorem FixedThicknessSelection.measured_suffix (calculus : Packages.FormulaPacketClosure source)
    (h : FixedThicknessSelection R V M (fixed.weakenWidth 2) profile N order replay replay)
    (thick : R.mode.fresh=1) (records : M.records=R.liftSlots L.records)
    (extra : M.exogenous=R.liftSlots L.exogenous)
    (one : 1≤order) (lowerShape : C.shape=fixed.shape)
    (reg : u.Regular J)
    (logError : ∀ᶠ i in atTop, |Real.log (R.referenceWidth i)-
      Real.log (C.hitScale (u.current J ∘ J.anchors.point) i)|≤1)
    (lowerBounds : L.Bounds (C.hitScale (u.current J ∘ J.anchors.point)) (max order 2+1)
      (fixed.powers fixed.shape.length) (some (2*lowerPrecision)))
    (lowerError : L.RecordError (C.hitScale (u.current J ∘ J.anchors.point))
      (fun a j => J.anchors.point (J.indexAt D C.earlier a) (L.records j)) (2*lowerPrecision))
    (lowerExo : L.ExogenousAnchorsKept)
    (large : ((fixed.weakenWidth 2).powers fixed.shape.length).tangentSource < replay)
    (enough : lowerPrecision≤replay) (recordEnough : recordPrecision≤lowerPrecision)
    (depth : inverseAccuracy + ((fixed.weakenWidth 2).powers fixed.shape.length).record 1 +
      ((fixed.weakenWidth 2).powers fixed.shape.length).inverseDerivative 1 +
        (profile.powers profile.shape.length).inverseDerivative 1 ≤ lowerPrecision) :
    M.Bounds (V.hitScale R.ambientReferenceWidth) order (measuredSuffixPowers fixed profile N) (some inverseAccuracy) ∧
    M.RecordError (V.hitScale R.ambientReferenceWidth)
      (fun a j => I.anchors.point (I.indexAt E V.earlier a) (M.records j)) recordPrecision ∧
    M.ExogenousAnchorsKept := by
  obtain ⟨keep,correct,_,_,upper,chron,compare,_⟩ := h
  have units := (keep.common_scale calculus).2
  have lower := lower_inverse_accuracy_at_width (R := R) calculus reg logError lowerBounds
  have measured := measured_inverse_of_thickness_from_final (R := R) calculus thick records extra one (by omega : 1≤max order 2+1)
    lower upper correct chron compare large enough depth
  have bounds : M.Bounds (V.hitScale R.ambientReferenceWidth) order (measuredSuffixPowers fixed profile N) (some inverseAccuracy) := by
    unfold measuredSuffixPowers
    rw [lowerShape] at measured
    exact measured
  have lowerUnit : ∀ᶠ i in atTop, 0≤C.hitScale (u.current J ∘ J.anchors.point) i ∧
      C.hitScale (u.current J ∘ J.anchors.point) i≤1 :=
    (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually
      ((reg.vanishes.1.mono fun _ h => h.le).and (reg.vanishes.2.eventually (ge_mem_nhds one_pos)))
  have low := lower_record_error_at_reference (R := R) calculus reg recordPrecision logError
    (lowerError.weaken_precision lowerUnit (Nat.mul_le_mul_left 2 recordEnough))
  have corr := correct.weaken_precision (units.mono fun _ h => h.2) (recordEnough.trans enough)
  exact ⟨bounds,corr.record_error_of_lower rfl low,correct.exogenous_anchors_kept lowerExo⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual selected correction supplies measured inverse
bounds, record-value accuracy, and the unchanged exogenous inputs
at the fixed common corrected width. -/
theorem FixedThicknessMember.measured_suffix (calculus : Packages.FormulaPacketClosure source)
    (h : FixedThicknessMember R V M (fixed.weakenWidth 2) profile N trial order replay replay)
    (thick : R.mode.fresh=1) (records : M.records=R.liftSlots L.records)
    (extra : M.exogenous=R.liftSlots L.exogenous)
    (one : 1≤order) (lowerShape : C.shape=fixed.shape)
    (reg : u.Regular J)
    (logError : ∀ᶠ i in atTop, |Real.log (R.referenceWidth i)-
      Real.log (C.hitScale (u.current J ∘ J.anchors.point) i)|≤1)
    (lowerBounds : L.Bounds (C.hitScale (u.current J ∘ J.anchors.point)) (max order 2+1)
      (fixed.powers fixed.shape.length) (some (2*lowerPrecision)))
    (lowerError : L.RecordError (C.hitScale (u.current J ∘ J.anchors.point))
      (fun a j => J.anchors.point (J.indexAt D C.earlier a) (L.records j)) (2*lowerPrecision))
    (lowerExo : L.ExogenousAnchorsKept)
    (large : ((fixed.weakenWidth 2).powers fixed.shape.length).tangentSource < replay)
    (enough : lowerPrecision≤replay) (recordEnough : recordPrecision≤lowerPrecision)
    (depth : inverseAccuracy + ((fixed.weakenWidth 2).powers fixed.shape.length).record 1 +
      ((fixed.weakenWidth 2).powers fixed.shape.length).inverseDerivative 1 +
        (profile.powers profile.shape.length).inverseDerivative 1 ≤ lowerPrecision) :
    M.Bounds (V.hitScale R.ambientReferenceWidth) order (measuredSuffixPowers fixed profile N) (some inverseAccuracy) ∧
    M.RecordError (V.hitScale R.ambientReferenceWidth)
      (fun a j => I.anchors.point (I.indexAt E V.earlier a) (M.records j)) recordPrecision ∧
    M.ExogenousAnchorsKept :=
  h.selection.measured_suffix calculus thick records extra one lowerShape reg logError lowerBounds lowerError lowerExo
    large enough recordEnough depth

#print axioms FixedThicknessSelection.measured_suffix
#print axioms FixedThicknessMember.measured_suffix

end Hilbert16.CleanRoom.LiftRequest
