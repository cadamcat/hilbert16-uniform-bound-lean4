import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.SharedPowers
import Hilbert16.CleanRoom.SmallerScale
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedThicknessMember
import Hilbert16.CleanRoom.Tools.AlignedLowerCalibration
import Hilbert16.CleanRoom.Tools.ComparisonsAcross
import Hilbert16.CleanRoom.Tools.CompositeControlledProfile
import Hilbert16.CleanRoom.Tools.CompositeMeasuredPowers
import Hilbert16.CleanRoom.Tools.CorrectedCenterProfile
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.FixedCenterFamily
import Hilbert16.CleanRoom.Tools.FixedProfileBoundaries
import Hilbert16.CleanRoom.Tools.FixedThicknessCorrection
import Hilbert16.CleanRoom.Tools.InverseTangentRoom
import Hilbert16.CleanRoom.Tools.LowerInverseAccuracyAtWidth
import Hilbert16.CleanRoom.Tools.MeasuredThicknessSuffix
import Hilbert16.CleanRoom.Tools.MeasuredWidthCalibration
import Hilbert16.CleanRoom.Tools.PrefixWidthTransfer
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RegularPrefixAcross
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.SharedSelectedThickness
import Hilbert16.CleanRoom.Tools.ThicknessMeasuredAcross
import Hilbert16.CleanRoom.Tools.ThicknessOrdinaryReadings
import Hilbert16.CleanRoom.WidthScale
/-! # The measured stored family on the original free slice

The lower selected members and the actual calibrated lift use two
fixed comparable widths. The inverse record estimates on the larger
free slice are measured before the last field cut, then transferred
through that cut and the regular physical prefix at fixed powers.
Source: 05-elimination.tex:636–673,870–1036.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination LiftRequest
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The measured families of a selected stored thickness, when the lower
members have rooms and inverse record bounds on their original free slices. -/
def ThicknessMeasurementsOnSlices (source : RootCertificate P A) : Prop :=
  ∀ {X Y I V J K U : Endpoint source} {center : ActiveCenter source} {e pw base order tolerance : ℕ}
    {B : Segment X I V} {A₀ : Segment X X Y} {G : Segment X J K} {p : Retention I J} {t : ℕ → ℕ}
    {w : StageWidth J} {data : PrefixData J} {refs : Fin center.count ↪ Fin (I.n+I.k)}
    {i : Fin (X.d+1)} {u : StageWidth U} {plan : List (PendingStep I.m I.k)}
    {q : Retention center.augmented U} {s : ℕ → ℕ} {fixed : PrefixData U} {st : ℕ → ℕ},
    Packages.FormulaPacketClosure source →
    (matched : AdmittedThicknessPrefix B A₀ G p t w data refs pw) →
    Y.history.chain.cutsKeepSlices → K.history.chain.cutsKeepSlices →
    ∀ (E : ℕ → Endpoint source) (C : ∀ a, Segment center.physical U (E a))
      (L : ∀ a, Layout (C a) e center.count) (R : ∀ a, LiftRequest Y K (L a)),
    (∀ a, AdmittedThicknessLift (R a) matched i u plan tolerance) → u.Regular U →
    max 1 (fixed.powers 0).availableSource < 2*(4*base) →
    (∀ a, MeasuredMember center.slot center.block center.pending center.references q s u
      ((tolerance+3)*(2*center.multiple)) (max order 2+1) (2*(4*(a+base))) fixed (C a) (L a) (st a)) →
    (∀ a, (L a).RecordError ((C a).hitScale (u.current U ∘ U.anchors.point))
      (fun b j => U.anchors.point (U.indexAt (E a) (C a).earlier b) ((L a).records j)) (2*(4*(a+base)))) →
    (∀ a, RoomIn (E a).anchors.point (fun _ => 1) 0
      (frozenSlice (E a).oldFree (E a).anchors.point) (E a).field.core.realDomain) →
    (∀ a, (R a).mode = (R 0).mode) → (∀ a, (R a).width = (R 0).width) →
    (∀ a, (R a).retention = (R 0).retention) → 1 ≤ order →
    ∀ π₀ : ℕ,
      (∀ a, (L a).RoomAcrossAdded ((C a).hitScale (u.current U ∘ U.anchors.point)) π₀ ∧
        (L a).RecordsAcrossAdded ((C a).hitScale (u.current U ∘ U.anchors.point)) π₀ (2*(4*(a+base)))) →
      ∃ (D : PrefixData J) (π : ℕ), ∀ accuracy : ℕ,
        Reached source fun Z => ∃ (Q : Segment X J Z) (M : Layout Q e center.count),
          MeasuredMember i B plan refs p t w tolerance order accuracy D Q M ∧
          List.Forall₂ (Shape.extended p.node p.free) B.shape
            ((Q.changes.take B.changes.length).filterMap Change.shape) ∧
          M.RoomAcrossAdded (Q.hitScale (w.current J ∘ J.anchors.point)) π ∧
          M.RecordsAcrossAdded (Q.hitScale (w.current J ∘ J.anchors.point)) π accuracy ∧
          RoomIn Z.anchors.point (fun _ => 1) 0 (frozenSlice Z.oldFree Z.anchors.point) Z.field.core.realDomain

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each corrected member gives the measured upper member at a common power
chosen from the two profiles and the lower slice power. -/
theorem thicknessMeasurementsOnSlices (source : RootCertificate P A) :
    ThicknessMeasurementsOnSlices source := by
  intro X Y I V J K U center e pw base order tolerance B A₀ G p t w data refs i u plan q s fixed st
    calculus matched cutsY cutsK E C L R geometry lowerReg largeBase lower lowerError lowerRoom
    sameMode sameWidth sameRetention one π₀ lowerAcross
  let accuracies (a : ℕ) := 2*(4*(a+base))
  have large (a : ℕ) : max 1 (fixed.powers 0).availableSource < accuracies a := by
    dsimp [accuracies]
    omega
  have exo (a : ℕ) : (L a).ExogenousAnchorsKept := by
    obtain ⟨_,_,_,_,_,_,_,h,_⟩ := lower a
    exact h
  have thick : (R 0).mode.fresh = 1 := by
    obtain ⟨_,_,_,_,mode,_⟩ := (geometry 0).mode
    rw [mode]
    rfl
  have calibrated (a : ℕ) : (R a).Calibrated := by
    obtain ⟨_,_,_,_,mode,_⟩ := (geometry a).mode
    exact ((R a).calibrated_of_lower_start calculus lowerReg (lower a) (lowerError a) (exo a)
      (large a) (geometry a).centerWidth mode (geometry a).small).1
  have error (a : ℕ) := (R a).reference_width_error_of_accurate_member_of_start calculus lowerReg
    (geometry a).centerWidth (lower a) (lowerError a) (exo a) (large a)
  have controlled (a : ℕ) : (L a).Regular ∧
      (L a).Controlled (fixed.weakenWidth 2) (R a).centerClockWidth (max order 2+1) none := by
    obtain ⟨ok,control⟩ := (lower a).controlled_unmeasured
    exact ⟨ok,(R a).controlled_at_corrected_width calculus u lowerReg control (error a)⟩
  obtain ⟨profile, margin, produce⟩ := shared_selection_on_original_slice
    (R := R) (order := order) (fixed := fixed.weakenWidth 2) calculus thick sameMode sameWidth sameRetention
    controlled calibrated cutsY cutsK lowerRoom
  let N := fun _ : ℕ => (R 0).commonRadius (fixed.weakenWidth 2)
  let D := (G.compositeSchema data profile matched.dimension).withBoundaryPowers
    (Layout.compositeMeasuredPowers (measuredSuffixPowers fixed profile N) 4 order)
  let old := (fixed.weakenWidth 2).powers fixed.shape.length
  let new := profile.powers profile.shape.length
  let π := measuredSourceAcross old new (2*π₀) (N fixed.shape.length)
  refine ⟨D, 4*π, fun accuracy => ?_⟩
  let a := accuracy+old.tangentSource+old.record 1+old.inverseDerivative 1+new.inverseDerivative 1+pw+1
  let precision := a+base
  have replay : old.tangentSource<2*(4*precision) := by dsimp [precision,a]; omega
  have loss : 4*accuracy+old.record 1+old.inverseDerivative 1+new.inverseDerivative 1≤4*precision := by
    dsimp [precision,a]; omega
  have big : pw<precision := by dsimp [precision,a]; omega
  have enough : accuracy≤precision := by dsimp [precision,a]; omega
  apply Reached.elim (produce a (2*(4*precision)) (2*(4*precision)) 1 le_rfl)
  rintro Z ⟨S,M,member,compare,read,recs,exos,saved,records,extras,cuts⟩
  have fresh : (R a).mode.fresh = 1 := by rw [sameMode a]; exact thick
  obtain ⟨_,_,_,_,_,_,control,_,_⟩ := lower a
  have lowerShape : (C a).shape = fixed.shape := control.2.1.1.1
  let θ := (C a).hitScale (u.current U ∘ U.anchors.point)
  let η := (R a).referenceWidth
  have lowerBounds : (L a).Bounds η (max order 2 + 1) old (some (4 * precision)) :=
    lower_inverse_accuracy_at_width (R := R a) calculus lowerReg (error a) control.2.2.2.2
  have lowerPos := (Endpoint.indexAt_strictMono (C a).earlier).tendsto_atTop.eventually lowerReg.vanishes.1
  have lowerLim := lowerReg.vanishes.2.comp (Endpoint.indexAt_strictMono (C a).earlier).tendsto_atTop
  obtain ⟨refPos,refLim⟩ := (R a).selected_width_limits calculus
  have left := square_le_of_log_error (lowerPos.and refPos) refLim (error a)
  have right := square_le_of_log_error (refPos.and lowerPos) lowerLim ((error a).mono fun _ h => by rwa [abs_sub_comm])
  have comparable : ∀ᶠ i in atTop, 0 < η i ∧ 0 < θ i ∧ η i ^ 2 ≤ θ i ∧ θ i ^ 2 ≤ η i := by
    filter_upwards [refPos,lowerPos,left,right] with i hη hθ hl hr
    exact ⟨hη,hθ,hl,hr⟩
  have broad : (L a).RoomAcrossAdded η (2 * π₀) ∧
      (L a).RecordsAcrossAdded η (2 * π₀) (4 * precision) :=
    (L a).across_weaken_width comparable (lowerAcross a).1 (lowerAcross a).2
  have measured : M.RoomAcrossAdded (S.hitScale (R a).ambientReferenceWidth) π ∧
      M.RecordsAcrossAdded (S.hitScale (R a).ambientReferenceWidth) π (4 * accuracy) := by
    have paid := measured_inverse_of_thickness_across calculus fresh recs exos one (by omega : 1 ≤ max order 2 + 1)
      lowerBounds broad member.2.2.2.2.1 member.2.1 compare replay (by omega) loss
    simpa only [π, lowerShape] using paid
  apply Reached.elim (matched.selected_member calculus (geometry a) lowerReg (lower a) (lowerError a) (large a)
    replay loss one big enough member read recs exos records extras saved margin)
  rintro E' ⟨Q,L',result,first,across,fixedRoom⟩
  obtain ⟨room, bound⟩ := across π measured.1 measured.2
  exact E'.reached _ ⟨Q,L',result,first,room,bound,fixedRoom cuts⟩

#print axioms thicknessMeasurementsOnSlices

end Hilbert16.CleanRoom
