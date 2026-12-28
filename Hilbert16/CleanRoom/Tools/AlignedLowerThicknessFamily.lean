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
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SmallerScale
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CorrectedCenterProfile
import Hilbert16.CleanRoom.Tools.FixedCenterFamily
import Hilbert16.CleanRoom.Tools.FixedThicknessCorrection
import Hilbert16.CleanRoom.Tools.FixedThicknessOrdinaryCorrection
import Hilbert16.CleanRoom.Tools.MeasuredProfileWeakening
import Hilbert16.CleanRoom.Tools.MeasuredWidthCalibration
import Hilbert16.CleanRoom.Tools.PrefixWidthTransfer
import Hilbert16.CleanRoom.Tools.ReferenceTransverseTransport
import Hilbert16.CleanRoom.Tools.ThicknessOrdinaryReadings
/-! # The common corrected family at its fixed lower profile

The lower family has its own common profile at the chosen width.
After increasing the fixed source exponent and taking sufficiently
accurate lower references, the corrected-width comparison and the
literal thickness calibration hold for every such member. The
common-domain selection then fixes a lifted profile and its trial
powers before either requested replay accuracy. Source:
`05-elimination.tex:636–685,870–909,931–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e count : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I V J K : Endpoint source} {i : Fin (Y.d+1)}
  {B : Segment Y I V} {refs : Fin count ↪ Fin (I.n+I.k)} {plan : List (PendingStep I.m I.k)}
  {p : Retention I J} {s : ℕ → ℕ} {u : StageWidth J}
  {D : PrefixData J} {M order : ℕ} {cs : List (ActiveCenter source)} {family : CenterRequests cs}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The measured lower members and calibrated lifts share one
weakened lower profile and one lifted profile, with all conditioning
powers fixed before the final accuracy. -/
theorem fixed_family_of_aligned_lower_with_orders (calculus : Packages.FormulaPacketClosure source)
    (E : ℕ → Endpoint source) (C : ∀ a, Segment Y J (E a))
    (L : ∀ a, Layout (C a) e count) (R : ∀ a, LiftRequest X K (L a))
    (accuracies : ℕ → ℕ) (large : ∀ a, max 1 (D.powers 0).availableSource < accuracies a)
    (reg : u.Regular J) (aligned : I.AnchorsKept V B.earlier) (start : p.Starts s)
    (lower : ∀ a, (MeasuredMember i B plan refs p s u M (max order 2+1) (accuracies a) D (C a) (L a) ∧
      NestedReplay family M (max order 2+1) (accuracies a) (C a) u B.changes.length))
    (exo : ∀ a, (L a).ExogenousAnchorsKept)
    (width : ∀ a, EqOn (u.current J) ((R a).width.current K ∘ K.inputAt J (R a).augmented.2.2.2.1) J.field.core.realDomain)
    (thick : (R 0).mode.fresh = 1) (mode : ∀ a, (R a).mode = (R 0).mode)
    (sameWidth : ∀ a, (R a).width = (R 0).width) (placement : ∀ a, (R a).retention = (R 0).retention)
    (calibrated : ∀ a, (R a).Calibrated) :
    ∃ (profile : PrefixData K) (N trial : ℕ → ℕ),
      (profile.powers profile.shape.length).availableSource < (profile.powers profile.shape.length).inverseSource ∧
      (∀ a, MeasuredMember i B plan refs p s u M (max order 2+1) (accuracies a)
        (D.weakenWidth 2) (C a) (L a) ∧
        NestedReplay family M (max order 2+1) (accuracies a) (C a) u B.changes.length) ∧
      ∀ a precision accuracy ordinary : ℕ, accuracy ≤ precision →
        Reached source fun G => ∃ (V : Segment X K G) (Q : Layout V e count),
          FixedThicknessMember (R a) V Q (D.weakenWidth 2) profile N trial order precision accuracy ∧
          (R a).ThicknessOrdinaryReadings V (liftRadius ((D.weakenWidth 2).powers (D.weakenWidth 2).shape.length).smallerScale) ordinary ∧
          Q.records = (R a).liftSlots (L a).records ∧ Q.exogenous = (R a).liftSlots (L a).exogenous ∧ V.StoredStart ∧
          List.ofFn Q.records = profile.recordOrder profile.shape.length ∧
          List.ofFn Q.exogenous = profile.exogenousOrder profile.shape.length := by
  have controlled (a : ℕ) : (L a).Regular ∧
      (L a).Controlled (D.weakenWidth 2) (R a).centerClockWidth (max order 2+1) none := by
    obtain ⟨ok,control⟩ := (lower a).1.controlled_unmeasured
    have err := (R a).reference_width_error_of_accurate_member calculus reg (width a) (lower a).1
      aligned start (exo a) (large a)
    exact ⟨ok,(R a).controlled_at_corrected_width calculus u reg control err⟩
  obtain ⟨profile,N,trial,margin,produce⟩ := fixed_thickness_correction_with_orders calculus E C L R order
    (D.weakenWidth 2) thick mode sameWidth placement controlled calibrated
  exact ⟨profile,N,trial,margin,fun a => ⟨(lower a).1.weaken_profile reg (by omega : 1≤2), (lower a).2⟩,produce⟩

theorem fixed_family_of_aligned_lower (calculus : Packages.FormulaPacketClosure source)
    (E : ℕ → Endpoint source) (C : ∀ a, Segment Y J (E a))
    (L : ∀ a, Layout (C a) e count) (R : ∀ a, LiftRequest X K (L a))
    (accuracies : ℕ → ℕ) (large : ∀ a, max 1 (D.powers 0).availableSource < accuracies a)
    (reg : u.Regular J) (aligned : I.AnchorsKept V B.earlier) (start : p.Starts s)
    (lower : ∀ a, (MeasuredMember i B plan refs p s u M (max order 2+1) (accuracies a) D (C a) (L a) ∧
      NestedReplay family M (max order 2+1) (accuracies a) (C a) u B.changes.length))
    (exo : ∀ a, (L a).ExogenousAnchorsKept)
    (width : ∀ a, EqOn (u.current J) ((R a).width.current K ∘ K.inputAt J (R a).augmented.2.2.2.1) J.field.core.realDomain)
    (thick : (R 0).mode.fresh = 1) (mode : ∀ a, (R a).mode = (R 0).mode)
    (sameWidth : ∀ a, (R a).width = (R 0).width) (placement : ∀ a, (R a).retention = (R 0).retention)
    (calibrated : ∀ a, (R a).Calibrated) :
    ∃ (profile : PrefixData K) (N trial : ℕ → ℕ),
      (∀ a, MeasuredMember i B plan refs p s u M (max order 2+1) (accuracies a)
        (D.weakenWidth 2) (C a) (L a) ∧
        NestedReplay family M (max order 2+1) (accuracies a) (C a) u B.changes.length) ∧
      ∀ a precision accuracy ordinary : ℕ, accuracy ≤ precision →
        Reached source fun G => ∃ (V : Segment X K G) (Q : Layout V e count),
          FixedThicknessMember (R a) V Q (D.weakenWidth 2) profile N trial order precision accuracy ∧
          (R a).ThicknessOrdinaryReadings V (liftRadius ((D.weakenWidth 2).powers (D.weakenWidth 2).shape.length).smallerScale) ordinary ∧
          Q.records = (R a).liftSlots (L a).records ∧ Q.exogenous = (R a).liftSlots (L a).exogenous ∧ V.StoredStart := by
  obtain ⟨profile,N,trial,_,members,produce⟩ := fixed_family_of_aligned_lower_with_orders calculus E C L R
    accuracies large reg aligned start lower exo width thick mode sameWidth placement calibrated
  refine ⟨profile,N,trial,members,fun a precision accuracy ordinary le => ?_⟩
  apply Reached.elim (produce a precision accuracy ordinary le)
  intro E hE
  obtain ⟨V,Q,member,read,recs,extra,saved,_,_⟩ := hE
  exact E.reached _ ⟨V,Q,member,read,recs,extra,saved⟩

#print axioms fixed_family_of_aligned_lower_with_orders
#print axioms fixed_family_of_aligned_lower

end Hilbert16.CleanRoom.LiftRequest
