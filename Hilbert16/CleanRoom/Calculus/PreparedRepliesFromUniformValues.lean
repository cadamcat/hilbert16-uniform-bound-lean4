import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveBoundedCleanup
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCleanedGaps
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveFringeSymbolDemands
import Hilbert16.CleanRoom.Calculus.PositiveNegativeAfter
import Hilbert16.CleanRoom.Calculus.PositiveNegativeJetsParts
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
import Hilbert16.CleanRoom.Calculus.PositiveNegativeReduction
import Hilbert16.CleanRoom.Calculus.PositiveNegativeSubseq
import Hilbert16.CleanRoom.Calculus.PositiveNegativeWordBounds
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedBoundedAngularLaw
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Prepared angular replies from the uniform negative-prefix values -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} {hm : 0 < m}

/-- The selected negative raws pay the differentiated cleanup rate. The
side floor pays the symbols of the finite words without reducing the
reading angle when their length grows.
Source: `04-calculus.tex:417–429,458–481,494–537`. -/
theorem UniformNegativePrefixValues.negativeRateBelowLastAfter
    (values : UniformNegativePrefixValues hm D S mark) : NegativeRateBelowLastAfter D S mark := by
  intro positive pruned request germ asked
  obtain ⟨rate, angle, rate0, angle0, replies⟩ := values positive pruned request germ
  let read := min angle (rate / 4)
  have read0 : 0 < read := lt_min angle0 (div_pos rate0 four_pos)
  let N := asked.sum List.length
  let η : ℝ := 1 / ((N : ℝ) + 1)
  have denominator : 0 < (N : ℝ) + 1 := by positivity
  have η0 : 0 < η := div_pos one_pos denominator
  obtain ⟨E, J, U, lead, side, opened, centre, lead0, pay⟩ := replies asked
  obtain ⟨E', J', U', side', open', germ', growth⟩ :=
    JointGrowth.fringeSymbolGrowth_of_retained_at_rate hm C D S positive N η0
  refine ⟨max J J', E ++ E', U ∩ U', lead, opened.inter open', ⟨centre, germ'⟩, lead0, ?_⟩
  intro words same asks jet taylor
  refine ⟨rate / 2, read, max side side', half_pos rate0, read0, ?_⟩
  intro c angles sideC demands asksC marks within
  let c₀ : CoreConfiguration D S U words :=
    { c with closed := c.closed.trans inter_subset_left }
  have a₀ : c₀.AnglesBelow angle := angles.mono (min_le_left _ _)
  have jets : max J J' ≤ (D.plan c.Q).working.jetOrder := by
    have bound := c.working.2.2.2.2.2.2.2.2.1
    rw [c.before.jetOrder] at bound
    exact jet.trans bound
  have taylors : max J J' ≤ (D.plan c.Q).working.taylorOrder := by
    have bound := c.working.2.2.2.2.2.2.2.2.2.1
    rw [c.before.taylorOrder] at bound
    exact taylor.trans bound
  have length : OwningSymbols.wordBound c.request' ≤ N := by
    unfold OwningSymbols.wordBound
    rw [c.before.derivatives]
    exact Finset.sup_le fun word hw =>
      Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) (asks hw)
  have lengthReal : (OwningSymbols.wordBound c.request' : ℝ) ≤ N := by exact_mod_cast length
  have loss : (OwningSymbols.wordBound c.request' : ℝ) * η ≤ 1 := by
    unfold η
    rw [mul_one_div]
    exact (div_le_one denominator).2 (lengthReal.trans (by linarith))
  have spin : read ≤ rate / 4 := min_le_right _ _
  have fit : (D.plan c.Q).working.ordinary.larger ⊆ U' := subset_closure.trans (c.closed.trans inter_subset_right)
  have vals : c.NegativeValuesAtOn (retainedChain hm C D positive) rate (c.PastLead lead) := by
    intro p sign j hj band kept targets joins
    exact pay words same asks ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor) c₀
      ((le_max_left _ _).trans sideC) a₀ (fun e he => demands e (List.mem_append_left _ he)) asksC marks within
      (fun q => { p q with }) sign j hj band kept targets joins
  have grows := growth (U ∩ U') words c length ((le_max_right _ _).trans jets) ((le_max_right _ _).trans taylors)
    fit ((le_max_right _ _).trans sideC) asksC (fun e he => demands e (List.mem_append_right _ he)) c.rateGap
  have decay := c.childDecayAtOn_of_parts (retainedChain hm C D positive) pruned read0.le η0.le angles vals grows
    (show rate / 2 ≤ rate - (OwningSymbols.wordBound c.request' : ℝ) * (2 * read * η) by
      nlinarith only [spin, mul_le_mul_of_nonneg_left loss read0.le])
  intro p remaining after
  exact decay p remaining (fun q => by
    have h := after q
    unfold familyLead at h
    unfold CoreConfiguration.PastLead
    linarith)

/-- The ceiling for cleanup is selected from the transition inventory before
any words or orders. The later word preparation fits the terminal domains
and pays the symbol growth at that ceiling. -/
theorem UniformNegativePrefixValues.negativeCoreAskedAfter
    (values : UniformNegativePrefixValues hm D S mark) : NegativeCoreAskedAfter D S mark := by
  intro positive pruned request germ
  obtain ⟨angle, angle0, normalized⟩ := values.normalized positive pruned request germ
  obtain ⟨T, openT, germT, fitsT⟩ := exists_terminalChildren_room C 0
  intro asked
  obtain ⟨E, J, U, U₁, lead, lower, openU, germU, openU₁, germU₁, lead0, serve⟩ := normalized asked
  refine ⟨J, E, (U ∩ U₁) ∩ T, lead, (openU.inter openU₁).inter openT, ⟨⟨germU, germU₁⟩, germT⟩, lead0, ?_⟩
  intro words same includes jet taylor
  refine ⟨lower, fun bound => ⟨fun _ => angle, fun _ => angle0, ?_⟩⟩
  intro request' before retained joinGaps
  refine ⟨angle, 1, angle0, one_pos, ?_⟩
  intro demand Q W refines ready working jetBound taylorBound closed side angles coefficients agree labels demands
    ι A seed covers angular carried within marked cap rooms taylorO₀ rateGap O keepsO accepts roomsO taylorO cuts atTargets askedO
  let c : CoreConfiguration D S U words :=
    { request' := request', before := before, joinGaps := joinGaps, demand := demand, Q := Q, refines := refines,
      ready := ready, working := working, bound := bound, jetBound := jetBound, taylorBound := taylorBound,
      closed := closed.trans (inter_subset_left.trans inter_subset_left),
      backstep := working.2.2.2.2.2.2.2.2.2.2.1, coefficients := coefficients, agree := agree, labels := labels,
      ι := ι, A := A, seed := seed, covers := covers, angular := angular, carried := carried, cap := cap,
      rooms := rooms, taylor := taylorO₀, rateGap := rateGap, O := O, keeps := keepsO, accepts := accepts,
      roomsO := roomsO, taylorO := taylorO, cuts := cuts, atTargets := atTargets }
  have fit : W.ordinary.larger ⊆ U₁ := subset_closure.trans (closed.trans (inter_subset_left.trans inter_subset_right))
  have terminal : W.ordinary.larger ⊆ T := subset_closure.trans (closed.trans inter_subset_right)
  obtain ⟨q₀, estimate⟩ := serve words same includes jet taylor c fit side ⟨retained, angles⟩
    demands askedO marked within fitsT terminal
  refine ⟨1, rateGapLevelThreshold m q₀, zero_le_one, rateGapLevelThreshold_commonFar A q₀, ?_⟩
  intro i t ht selected zero word hword z hz target after
  apply estimate ⟨i, t, ht, selected, zero, word, hword, z, hz⟩ _ target
  unfold familyLead at after
  change (A.test i).workingAnchor - W.backstep + lead ≤ z.re
  linarith

/-- The selected working class can read the original datum's uniform
negative-prefix values at its actual retained angles. -/
theorem selectedBoundedPreparedRepliesInClasses_of_uniformNegativeValues
    (forward : ForwardContinuation D S) (prepared : PreparedRetainedReplyInputsInClasses D S)
    (rebase : Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True)
    (certified : CertifiedBoundedThrough D mark) (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C)
    (inside : ∀ L, InsideCoreMarkWith .bounded (some L) D S mark) (values : UniformNegativePrefixValues hm D S mark) :
    SelectedBoundedPreparedRepliesInClasses D S mark :=
  selectedBoundedPreparedRepliesInClasses_of_replies
    (positiveAngularRepliesBounded_of_partsAfter forward values.negativeCoreAskedAfter inside)
    forward certified rebase positive pruned prepared

/-- The selected native reply keeps the bound on the actual datum's
reserve together with the common negative value rate. -/
theorem selectedBoundedPreparedRepliesInReservedClasses_of_uniformNegativeValues
    (forward : ForwardContinuation D S) (prepared : PreparedRetainedReplyInputsInReservedClasses D S)
    (rebase : Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True)
    (certified : CertifiedBoundedThrough D mark) (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C)
    (inside : ∀ L, InsideCoreMarkWith .bounded (some L) D S mark) (values : UniformNegativePrefixValues hm D S mark) :
    SelectedBoundedPreparedRepliesInReservedClasses D S mark :=
  selectedBoundedPreparedRepliesInReservedClasses_of_replies
    (positiveAngularRepliesBounded_of_partsAfter forward values.negativeCoreAskedAfter inside)
    forward certified rebase positive pruned prepared

#print axioms UniformNegativePrefixValues.negativeRateBelowLastAfter
#print axioms UniformNegativePrefixValues.negativeCoreAskedAfter
#print axioms selectedBoundedPreparedRepliesInClasses_of_uniformNegativeValues
#print axioms selectedBoundedPreparedRepliesInReservedClasses_of_uniformNegativeValues

end Hilbert16.CleanRoom
