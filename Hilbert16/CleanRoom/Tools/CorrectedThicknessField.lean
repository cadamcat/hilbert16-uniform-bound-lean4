import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryAdmission
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionDirect
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionSectionProjection
import Hilbert16.CleanRoom.Tools.RegularParentFactor
import Hilbert16.CleanRoom.Tools.StoredCenterRead
import Hilbert16.CleanRoom.Tools.ThicknessFieldNormalization
import Hilbert16.CleanRoom.Tools.ThicknessOrdinaryField
import Hilbert16.CleanRoom.Tools.ThicknessOrdinaryReadings
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.PrefixSupport
/-! # The coarse scalar bound on the actual corrected thickness

The ordinary readings of the completed lift determine a positive
normalized quotient of its original scalar before the final anchor
correction. Both the actual lower scalar and the parent factor come
from the regular derivative chart of the prescribed center. The
field estimate thus holds on every regime of the corrected lift.
Source: `05-elimination.tex:636–673,870–909,943–950`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {W : Segment X I E} {pw l M : ℕ}
  {i : Fin (X.d+1)} {j : Fin (Y.d+1)}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected thickness calculation has the original coarse
field estimate on every regime after the final correction. -/
theorem ThicknessOrdinaryReadings.coarse_field_on_regime_of_regular_read (readings : R.ThicknessOrdinaryReadings W pw 1)
    (calculus : Packages.FormulaPacketClosure source) (center : Endpoint.RegularCenterRead X Y i.val j l R.center)
    (lowerHits : C.Hits) (hits : W.Hits) (w : StageWidth J)
    (width : EqOn (w.current J) (R.width.current I ∘ I.inputAt J R.augmented.2.2.2.1) J.field.core.realDomain)
    (power : R.mode.power = M+3)
    (field : ∀ x ∈ D.field.core.realDomain,
      0 < w.current J (C.atStart x) ∧ |(D.slots (C.outputSlot j lowerHits.slots)).value x| ≤
        (w.current J (C.atStart x)) ^ (R.mode.power*(2*l)))
    (B : PacketRegimeWitness E.field.core) :
    ∀ᶠ a in atTop,
      let ρ := R.width.current I (W.atStart (B.point a))
      0 < ρ ∧ |(E.slots (W.outputSlot i hits.slots)).value (B.point a)| ≤ ρ^M := by
  obtain ⟨O₁,O₂,V,tail,time,s,p,proj,selected,fields,retain,initial,equation,_,placement,inputs,track,admit,τ,values⟩ := readings
  obtain ⟨f,depth,positiveDepth,hl,multiple,geometry⟩ := center
  apply Reached.elim geometry
  intro Y₀ hY₀
  obtain ⟨z,start,normal,slot,read,coarse⟩ := hY₀
  obtain ⟨γ,nonneg,factor⟩ := normal.retained_parent_factor start f i slot rfl
  have centerBound : ∀ x ∈ Y.field.core.realDomain, ∀ ρ : ℝ, 0 ≤ ρ →
      (Y.slots j).value x ≤ ρ^(2*l) → |(X.slots f).value (X.inputAt Y R.center.2.2.2.1 x)| ≤ ρ^depth := by
    intro x hx ρ hρ bound
    simpa only [one_mul] using coarse x hx ρ 1 hρ (by simpa only [one_mul] using bound)
  obtain ⟨K,hK,small⟩ := R.ordinary_regular_field calculus equation placement inputs track admit lowerHits w width
    (by omega : 0 < depth) centerBound field
  let j₀ := Fin.castLE (Nat.succ_le_succ V.earlier.d_le) (V.retention.slot i)
  have tested : ∀ (U : Endpoint source) (after : O₁.Earlier U), after.fixedFree →
      ∀ᶠ a in atTop, |(O₁.slots j₀).value (O₁.inputAt U after (U.anchors.point a))| ≤
        K*(R.width.current I (I.inputAt U (V.earlier.trans after) (U.anchors.point a)))^(M+3) := by
    intro U after fixed
    let xE := O₁.inputAt U after ∘ U.anchors.point
    let xI := I.inputAt U (V.earlier.trans after) ∘ U.anchors.point
    let x := R.retention.project ∘ xI
    have input (a : ℕ) : V.input (xE a) = x a := by
      rw [Segment.input,retain,Segment.atStart]
      change R.retention.project (I.inputAt O₁ V.earlier (xE a)) = R.retention.project (xI a)
      rw [show xI a = I.inputAt O₁ V.earlier (xE a) from congrFun (Endpoint.inputAt_trans V.earlier after) (U.anchors.point a)]
    have inside : ∀ᶠ a in atTop, x a ∈ X.field.core.realDomain := Eventually.of_forall fun a =>
      input a ▸ (initial _ (after.inside _ (U.anchors.admissible a))).1
    have tracking := R.starts.project_tracks (V.earlier.trans after).tracks_anchors
    have monomial := tracking.test inside (fun x => |monomialValue X.field γ x| ≤ 1) fun A => by
      simpa only [monomialValue,RealPacketField.monomial,exponentCoordinates_ofCoordinates] using
        monomial_eventually_le X.field A nonneg
    filter_upwards [small U after fixed,inside,monomial,equation.current_units calculus after] with a hs hx hm hp
    have read₀ := V.earlier.slot (V.retention.slot i) j₀ rfl (xE a) (after.inside _ (U.anchors.admissible a))
    have read₁ := (initial _ (after.inside _ (U.anchors.admissible a))).2.2 i
    change |(O₁.slots j₀).value (xE a)| ≤ K*(R.width.current I (xI a))^(M+3)
    have read' : (O₁.slots j₀).value (xE a) = (X.slots i).value (x a) :=
      read₀.trans (read₁.trans (congrArg (X.slots i).value (input a)))
    rw [read',factor _ hx,abs_mul]
    have eq : R.currentPower (V.earlier.trans after) a =
        (R.width.current I (xI a))^(M+3) := by rw [currentPower,widthPower,power]; rfl
    rw [← eq]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans hs
  have names : j₀.val = (W.outputSlot i hits.slots).val := by
    change (V.retention.slot i).val = (W.retention.slot i).val
    rw [retain, selected.2.1.1]
  have all := Endpoint.coarse_of_ordinary_width_bound calculus R.regular fields V.earlier W.earlier
    V.sameFlag W.sameFlag j₀ (W.outputSlot i hits.slots) names M K hK tested B
  exact all

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem ThicknessOrdinaryReadings.coarse_field_on_regime (readings : R.ThicknessOrdinaryReadings W pw 1)
    (calculus : Packages.FormulaPacketClosure source) (center : X.DerivativeCenter Y i.val j l)
    (lowerHits : C.Hits) (hits : W.Hits) (w : StageWidth J)
    (width : EqOn (w.current J) (R.width.current I ∘ I.inputAt J R.augmented.2.2.2.1) J.field.core.realDomain)
    (power : R.mode.power = M+3)
    (field : ∀ x ∈ D.field.core.realDomain,
      0 < w.current J (C.atStart x) ∧ |(D.slots (C.outputSlot j lowerHits.slots)).value x| ≤
        (w.current J (C.atStart x)) ^ (R.mode.power*(2*l)))
    (B : PacketRegimeWitness E.field.core) :
    ∀ᶠ a in atTop,
      let ρ := R.width.current I (W.atStart (B.point a))
      0 < ρ ∧ |(E.slots (W.outputSlot i hits.slots)).value (B.point a)| ≤ ρ^M :=
  readings.coarse_field_on_regime_of_regular_read calculus (center.regular_read R.center) lowerHits hits w width power field B

#print axioms ThicknessOrdinaryReadings.coarse_field_on_regime_of_regular_read
#print axioms ThicknessOrdinaryReadings.coarse_field_on_regime

end Hilbert16.CleanRoom.LiftRequest
