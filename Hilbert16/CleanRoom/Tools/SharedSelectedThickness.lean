import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonCharge
import Hilbert16.CleanRoom.CommonCorrection
import Hilbert16.CleanRoom.CommonEnd
import Hilbert16.CleanRoom.CommonEstimates
import Hilbert16.CleanRoom.CommonModerate
import Hilbert16.CleanRoom.CommonRadii
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrespondingSites
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FamilyGeneratorBounds
import Hilbert16.CleanRoom.FamilySites
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.GeneratedCharges
import Hilbert16.CleanRoom.GeneratedFactor
import Hilbert16.CleanRoom.GeneratedSteps
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InitialEquations
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixProfiles
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.SelectedSites
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.SharedPowers
import Hilbert16.CleanRoom.SharedProfile
import Hilbert16.CleanRoom.SmallerScale
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessResult
import Hilbert16.CleanRoom.Tools.ComparisonsAcross
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.FixedRoomAfterCut
import Hilbert16.CleanRoom.Tools.FixedThicknessCorrection
import Hilbert16.CleanRoom.Tools.FullFreezePositions
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.Sel.AllChanges
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedPrefix
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.MatchesThrough
import Hilbert16.CleanRoom.Tools.Sel.PairedPrefix
import Hilbert16.CleanRoom.Tools.Sel.PrefixTests
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.SelectedThicknessOrdinary
import Hilbert16.CleanRoom.Tools.SharedUniformPowers
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
import Hilbert16.CleanRoom.Tools.ThicknessOrdinaryReadings
/-! # The common corrected thickness on the original free slice

The family fixes its conditioning profile from the structural list and
the analytic argument tuples. Each member then uses one selected
chronological replay to pay the ordinary readings and the quantitative
input comparison at its requested accuracies.
Source: 05-elimination.tex:439–493,636–673,891–909,943–950.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J : Endpoint source}
  {D : ℕ → Endpoint source} {C : ∀ a, Segment Y J (D a)} {L : ∀ a, Layout (C a) e r}
  {R : ∀ a, LiftRequest X I (L a)} {fixed : PrefixData J}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected common-domain correction gives the ordinary field
comparison and the broader quantitative comparison on the same layout. -/
theorem shared_selection_on_original_slice (calculus : Packages.FormulaPacketClosure source)
    (thick : (R 0).mode.fresh = 1) (mode : ∀ a, (R a).mode = (R 0).mode)
    (width : ∀ a, (R a).width = (R 0).width)
    (place : ∀ a, (R a).retention = (R 0).retention)
    (old : ∀ a, (L a).Regular ∧
      (L a).Controlled fixed (R a).centerClockWidth (max order 2 + 1) none)
    (calibrated : ∀ a, (R a).Calibrated)
    (cutsX : X.history.chain.cutsKeepSlices) (cutsI : I.history.chain.cutsKeepSlices)
    (root : ∀ a, RoomIn (D a).anchors.point (fun _ => 1) 0
      (frozenSlice (D a).oldFree (D a).anchors.point) (D a).field.core.realDomain) :
    let N := fun _ : ℕ => (R 0).commonRadius fixed
    ∃ profile : PrefixData I,
      (profile.powers profile.shape.length).availableSource < (profile.powers profile.shape.length).inverseSource ∧
      ∀ a precision accuracy ordinary : ℕ, accuracy ≤ precision → Reached source fun E =>
      ∃ (V : Segment X I E) (M : Layout V e r),
        FixedThicknessSelection (R a) V M fixed profile N order precision accuracy ∧
        (R a).ComparisonsSel X.oldFree V (R a).ambientReferenceWidth N N order precision ∧
        (R a).ThicknessOrdinaryReadings V (liftRadius (fixed.powers fixed.shape.length).smallerScale) ordinary ∧
        M.records = (R a).liftSlots (L a).records ∧ M.exogenous = (R a).liftSlots (L a).exogenous ∧
        V.StoredStart ∧ List.ofFn M.records = profile.recordOrder profile.shape.length ∧
        List.ofFn M.exogenous = profile.exogenousOrder profile.shape.length ∧ E.history.chain.cutsKeepSlices := by
  intro N
  let center := (fixed.powers fixed.shape.length).smallerScale
  let args := thicknessArguments (R 0).width (R 0).mode.baseValue fixed
  have startSlices (a : ℕ) : (R a).StartSlices := ⟨cutsX, cutsI⟩
  have lowerSlices (a : ℕ) : (R a).LowerRoomAcross X.oldFree (R a).referenceTransverse center.availableSource :=
    lowerRoomAcross_root_of_fixed_room (old a).1.1 (root a) ((R a).reference_scale calculus).1 _
  letI := startSlices 0
  letI := lowerSlices 0
  have initial := (R 0).moderate_of_controlled calculus (old 0).1 (old 0).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, H₀, W, _, _, _, _, _, _, lift, _⟩ :=
    assignedPrefixSel.complete (fr := X.oldFree) calculus initial 1 1
  have ref : (R 0).orderedThrough W (C 0).changes.length := lift.2.2.2.1
  obtain ⟨profile, margin, finish⟩ := ref.shared_powers_with_orders calculus (old 0).2.2.1.1 order args
  refine ⟨profile, margin, fun a precision accuracy ordinary le => ?_⟩
  have fresh : (R a).mode.fresh = 1 := by rw [mode, thick]
  obtain ⟨regular, controlled⟩ := old a
  let target := profile.powers profile.shape.length
  let prec := commonPrecision target precision
  have moderate := (R a).moderate_of_controlled calculus regular controlled
  letI := startSlices a
  letI := lowerSlices a
  obtain ⟨B,low⟩ := moderate.common_charge ((R a).reference_scale calculus).1
  let budget := max (requiredBudget center order (liftRadius center) 1 prec)
    (readingBudget (liftRadius center) (B+B) (ordinary+1))
  have done := assignedPrefixSel.through_all (fr := X.oldFree) calculus moderate low (le_max_left _ _)
    (by unfold liftRadius; omega : 1 ≤ liftRadius center) (t := (C a).changes.length) le_rfl prec budget
  obtain ⟨T', m', k', n', d', F', b', Y', B', H, V, M, keep, recs, extra, free,
    compare, valid, saved, made, history, charges, eqs, tuples, _, bounds, correct, reading, cuts⟩ :=
    done.thickness_selection_with_ordinary calculus fresh (calibrated a) moderate (le_max_left _ _)
      ordinary (le_max_right _ _)
  obtain ⟨room, jac⟩ := keep.common_end calculus free bounds
  have ⟨high, sourceRoom, imageRoom⟩ : precision ≤ prec ∧ target.inverseSource < prec ∧ target.image < prec := by
    simp only [prec, commonPrecision]
    omega
  have compare := compare.in_width calculus keep high
  have power : (R a).mode.power * liftRadius center = (R 0).commonRadius fixed := by rw [mode]; rfl
  rw [power] at compare
  have paid : moderateOutput V (R a).ambientReferenceWidth := by
    apply (V.chargesAtHits_iff _).mp
    intro γ seen
    have entry := made.inventory calculus moderate ((R a).unit_order calculus) history seen
    obtain ⟨b, bound⟩ := charges γ entry.1
    refine ⟨(R a).mode.power * b, ?_⟩
    filter_upwards [bound] with i hi
    rw [(R a).hit_radius]
    exact hi
  have agree := controlled.2.1.1
  have tuple (i : ℕ) : AnalyticSite.signatures (V.sites (V.shape.length - (C a).shape.length + i))
      (replayArguments (R a).mode.baseValue fixed i) := by
    rw [replayArguments, ← agree.1]
    exact (tuples i).signatures (agree.2.2.1 i)
  have sites := history.all_sites calculus fresh valid tuple
  rw [width a, mode a] at sites
  obtain ⟨inv, bounds', finalRecords, finalExos⟩ := finish (R a) M fresh (mode a) (width a) (place a) regular controlled
    keep recs extra free valid saved made history charges (history.all_equations fresh valid eqs agree) sites room jac
  have correction := correct.common_width calculus fresh bounds' sourceRoom imageRoom high
  have corrected := (correction (calibrated a)).2 accuracy le (by
    simpa only [zero_add] using (R a).calibratedAt_of_fresh fresh accuracy)
  exact ⟨T',m',k',n',d',F',b',Y',B',H,V,M,
    ⟨keep,corrected,paid,inv,bounds',compare.1,compare.2.1.full_freeze,valid⟩,
    compare,reading,recs,extra,saved,finalRecords,finalExos,cuts⟩

#print axioms shared_selection_on_original_slice

end Hilbert16.CleanRoom.LiftRequest
