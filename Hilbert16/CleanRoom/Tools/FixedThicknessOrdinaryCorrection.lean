import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SharedPowers
import Hilbert16.CleanRoom.SmallerScale
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.FixedThicknessCorrection
import Hilbert16.CleanRoom.Tools.SharedThicknessOrdinarySelection
import Hilbert16.CleanRoom.Tools.ThicknessOrdinaryReadings
/-! # The common corrected thickness and the ordinary field readings

For the fixed lower family choose the common radius and conditioning
profile before either precision request. The actual corrected member
retains its assigned ordinary input comparison and the literal opening
equation from the same finite history. Source:
`05-elimination.tex:439–493,891–909,943–950`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 6000000 in
/-- The selected common-domain correction includes the full actual
ordinary comparison used to test the field before the final anchor
adjustment. Both comparison precisions may be increased independently. -/
theorem fixed_thickness_correction_with_orders (calculus : Packages.FormulaPacketClosure source)
    {X I Y J : Endpoint source} (D : ℕ → Endpoint source) (C : ∀ a, Segment Y J (D a))
    (L : ∀ a, Layout (C a) e r) (R : ∀ a, LiftRequest X I (L a))
    (order : ℕ) (fixed : PrefixData J) (thick : (R 0).mode.fresh = 1)
    (mode : ∀ a, (R a).mode = (R 0).mode) (width : ∀ a, (R a).width = (R 0).width)
    (placement : ∀ a, (R a).retention = (R 0).retention)
    (lower : ∀ a, (L a).Regular ∧ (L a).Controlled fixed (R a).centerClockWidth (max order 2 + 1) none)
    (calibrated : ∀ a, (R a).Calibrated) :
    ∃ (profile : PrefixData I) (N trial : ℕ → ℕ),
      (profile.powers profile.shape.length).availableSource < (profile.powers profile.shape.length).inverseSource ∧
      ∀ a precision accuracy ordinary : ℕ, accuracy ≤ precision →
        Reached source fun E => ∃ (V : Segment X I E) (M : Layout V e r),
          FixedThicknessMember (R a) V M fixed profile N trial order precision accuracy ∧
          (R a).ThicknessOrdinaryReadings V (liftRadius (fixed.powers fixed.shape.length).smallerScale) ordinary ∧
          M.records = (R a).liftSlots (L a).records ∧ M.exogenous = (R a).liftSlots (L a).exogenous ∧ V.StoredStart ∧
          List.ofFn M.records = profile.recordOrder profile.shape.length ∧
          List.ofFn M.exogenous = profile.exogenousOrder profile.shape.length := by
  obtain ⟨profile,margin,produce⟩ := shared_selection_with_ordinary_orders (R := R) (order := order) (fixed := fixed)
    calculus thick mode width placement lower
  let N := fun _ : ℕ => (R 0).commonRadius fixed
  refine ⟨profile,N,N,margin,fun a precision accuracy ordinary le => ?_⟩
  apply Reached.elim (produce a precision ordinary)
  intro E hE
  obtain ⟨V,M,keeps,compare,tubes,args,valid,moderate,records,invariant,bounds,correction,reading,recs,extra,saved,finalRecords,finalExos⟩ := hE
  have fresh : (R a).mode.fresh = 1 := by rw [mode a]; exact thick
  have corrected := (correction (calibrated a)).2 accuracy le (by
    simpa only [zero_add] using (R a).calibratedAt_of_fresh fresh accuracy)
  exact E.reached _ ⟨V,M,⟨keeps,corrected,moderate (calibrated a),invariant,bounds,records,compare,tubes,args,valid⟩,reading,recs,extra,saved,finalRecords,finalExos⟩

theorem fixed_thickness_correction_with_ordinary (calculus : Packages.FormulaPacketClosure source)
    {X I Y J : Endpoint source} (D : ℕ → Endpoint source) (C : ∀ a, Segment Y J (D a))
    (L : ∀ a, Layout (C a) e r) (R : ∀ a, LiftRequest X I (L a))
    (order : ℕ) (fixed : PrefixData J) (thick : (R 0).mode.fresh = 1)
    (mode : ∀ a, (R a).mode = (R 0).mode) (width : ∀ a, (R a).width = (R 0).width)
    (placement : ∀ a, (R a).retention = (R 0).retention)
    (lower : ∀ a, (L a).Regular ∧ (L a).Controlled fixed (R a).centerClockWidth (max order 2 + 1) none)
    (calibrated : ∀ a, (R a).Calibrated) :
    ∃ (profile : PrefixData I) (N trial : ℕ → ℕ),
      ∀ a precision accuracy ordinary : ℕ, accuracy ≤ precision →
        Reached source fun E => ∃ (V : Segment X I E) (M : Layout V e r),
          FixedThicknessMember (R a) V M fixed profile N trial order precision accuracy ∧
          (R a).ThicknessOrdinaryReadings V (liftRadius (fixed.powers fixed.shape.length).smallerScale) ordinary ∧
          M.records = (R a).liftSlots (L a).records ∧ M.exogenous = (R a).liftSlots (L a).exogenous ∧ V.StoredStart := by
  obtain ⟨profile,N,trial,_,produce⟩ := fixed_thickness_correction_with_orders calculus D C L R order
    fixed thick mode width placement lower calibrated
  refine ⟨profile,N,trial,fun a precision accuracy ordinary le => ?_⟩
  apply Reached.elim (produce a precision accuracy ordinary le)
  intro E hE
  obtain ⟨V,M,member,read,recs,extra,saved,_,_⟩ := hE
  exact E.reached _ ⟨V,M,member,read,recs,extra,saved⟩

#print axioms fixed_thickness_correction_with_orders
#print axioms fixed_thickness_correction_with_ordinary

end Hilbert16.CleanRoom.LiftRequest
