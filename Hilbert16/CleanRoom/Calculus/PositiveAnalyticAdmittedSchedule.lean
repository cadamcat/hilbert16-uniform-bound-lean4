import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmittedMemberWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReply
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticProbeAdmission
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticProbeSchedule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindowFrameLead
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveDerivInduction
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Finite admitted probe schedules for analytic operands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.InversePackets.DatumEstimates
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ e, ZeroCoefficientData (A.core e)}

/-- At each reserved key, the probe schedule fixes the reserve and settles
all admitted control requests before the ordinary member read is supplied. -/
abbrev ReservedAdmittedAnalyticOperandReadsAtOrder (H : RegularOperation A B) (V : ServedChart C)
    {Key : Type} (keys : Finset (Fin s × Key)) (nominal : Fin s × Key → PacketRequest m n k b)
    (room : Set (ComplexSpace n)) (cap : Fin m → ℝ) (jetBound : ℕ)
    (reserve : ℝ) (reserve0 : 0 ≤ reserve) : Prop :=
  (∀ j, 0 < cap j) ∧
  ∀ key : Fin s → Key, (∀ e, (e, key e) ∈ keys) →
  ∀ O Q : PacketRequest m n k b,
    (∀ e, (nominal (e, key e)).retainedJoins = O.retainedJoins) →
    (∀ e, (memberDemand H O Q).derivatives ⊆ (nominal (e, key e)).derivatives) →
    (∀ e t, t ∈ (memberDemand H O Q).transitions → t ∈ (nominal (e, key e)).transitions) →
    (∀ j ∈ O.retainedJoins, O.maximumJoinEpsilon j ≤ cap j) →
    jetBound ≤ O.jetOrder → max (V.order + 2) jetBound ≤ O.taylorOrder →
    ∀ (backstepSlack : ℝ), 0 ≤ backstepSlack →
    ∃ settled : PacketRequest m n k b, O.SameBeforeCeiling settled ∧ LaterRequestExtension O settled ∧
      settled.backstep = O.backstep ∧
      ∀ W : PacketRequest m n k b, ControlsIn settled W → W.backstep ≤ O.backstep + backstepSlack →
        ∀ U : Set (ComplexSpace n), LiteralAdmittedMemberWindowAndCleanupIn H V (fun _ => room) U →
          AnalyticOperandReadsOnReference V H W Q U reserve reserve0

abbrev ReservedAdmittedAnalyticOperandReads (H : RegularOperation A B) (V : ServedChart C)
    {Key : Type} (keys : Finset (Fin s × Key)) (nominal : Fin s × Key → PacketRequest m n k b)
    (room : Set (ComplexSpace n)) (cap : Fin m → ℝ) : Prop :=
  ∃ (reserve : ℝ) (reserve0 : 0 ≤ reserve) (jetBound : ℕ),
    ReservedAdmittedAnalyticOperandReadsAtOrder H V keys nominal room cap jetBound reserve reserve0

/-- The selected frame probes fix the reserve and settle the request before
reading its exact analytic member demands in a supplied ordinary set.
Source: `03-separation.tex:91–147`; `04-calculus.tex:34–77,494–537,540–605,795–855`. -/
theorem exists_admittedAnalyticOperandReads_of_reservedFrames_atOrder (H : RegularOperation A B) (V : ServedChart C)
    {power : ℝ} (powerFit : V.power < power)
    {depth : RayDepth V.chart} {Key : Type} {keys : Finset (Fin s × Key)}
    (representative : Fin s × Key → PacketRequest m n k b) (rooms : Fin s × Key → Set (ComplexSpace n))
    (jets : Fin s × Key → ℕ) {jetBound : ℕ} (orderBound : (∑ _ : Fin s, keys.sup jets) ≤ jetBound)
    (frame : AnalyticFrameStartsOnClasses V.chart V.mark V.order power depth keys representative rooms jets)
    (opened : ∀ i ∈ keys, IsOpen (rooms i)) (contains : ∀ i ∈ keys, Blueprint.complexify b ∈ rooms i)
    (datum : ∀ e, PacketData (A.core e)) (continuation : ∀ e, RoomComplexPathSupply (A.core e) (datum e))
    (nominal selected : Fin s × Key → PacketRequest m n k b) (bound : Fin s × Key → ℝ)
    (ceiling : Fin s × Key → Fin m → ℝ) (positive : ∀ i ∈ keys, ∀ j, 0 < ceiling i j)
    (lead : Fin s × Key → ℝ)
    (classes : ∀ i ∈ keys, (selected i).SameBeforeCeiling (representative i))
    (reply : ∀ i ∈ keys, CleanupProbeReplyWithReserve (datum i.1) (continuation i.1) V.mark (nominal i)
      (selected i) (ceiling i) (lead i) (datum i.1).familyReserve (bound i))
    (background : ∀ e, (A.core e).background = V.chart.background)
    (logarithm : ∀ e, (A.core e).logarithm = V.chart.logarithm)
    (full : ∀ e, FullForwardData (datum e))
    (carries : ∀ e (Q : PacketRequest m n k b) {ι : Type}
      (fam : ControlledPacketTests F b
        (((datum e).plan Q).working.familyAdmission ((datum e).familyReserve Q)
          ((datum e).familyReserve_nonnegative Q)) ι),
      ChartCarries V.chart power fam → (datum e).carrier.Carries fam)
    (reads : ∀ e, ReadsAtMarks V.carrier V.mark (A.core e)) :
    let cap := analyticProbeCeiling keys representative ceiling
    let room := analyticProbeRoom keys representative rooms
    ∃ (reserve : ℝ) (reserve0 : 0 ≤ reserve),
      ReservedAdmittedAnalyticOperandReadsAtOrder H V keys nominal room cap jetBound reserve reserve0 := by
  intro cap room
  let near := analyticFrameRoom keys rooms
  obtain ⟨frameLead, span, step, reserve, lead0, span0, step0, reserve0,
    openNear, inNear, cap0, backStep, backEarly, enough, schedule⟩ :=
    exists_reservedFramedNativeProbes_withAdmission representative rooms jets frame opened contains datum continuation
      nominal selected ceiling positive lead bound (fun e => (datum e).familyReserve)
      (fun e => (datum e).familyReserve_nonnegative) classes reply
  refine ⟨reserve, reserve0, cap0, ?_⟩
  intro key reserved O Q joins words cuts held jetFit taylorFit backstepSlack slack0
  obtain ⟨_, probes⟩ := schedule key reserved
  obtain ⟨settled, probe, prepared, side, shape, later, back, sideFit, leadEarly, framed⟩ :=
    probes O joins held backstepSlack slack0
  choose actualClass into angles time derives transitions serves respond using framed
  have roomFit (e : Fin s) :
      room ⊆ ((datum e).plan (prepared e)).working.ordinary.larger ∩ near := by
    rw [(actualClass e).ordinary]
    exact subset_inter
      (inter_subset_left.trans (iInter_subset (fun i : keys => (representative i.val).ordinary.larger)
        (⟨(e, key e), reserved e⟩ : keys))) inter_subset_right
  have jetsLe : (∑ e : Fin s, jets (e, key e)) ≤ jetBound :=
    (Finset.sum_le_sum fun e _ => Finset.le_sup (f := jets) (reserved e)).trans orderBound
  have cutScope (e : Fin s) (t : TransitionRequest m) (ht : t ∈ Q.transitions) :
      (⟨t.sign, t.band, 0, memberBudget A t⟩ : TransitionRequest m) ∈ (probe e).transitions :=
    transitions e _ (cuts e _ (memberDemand_transitions H O Q ht (zero_mem_memberTransitions t)))
  refine ⟨settled, shape, later, back, ?_⟩
  intro W controls backFits U useWindow
  have timeAtReply (e : Fin s) : W.backstep + reserve + 1 ≤ (probe e).backstep :=
    (show W.backstep + reserve + 1 ≤ settled.backstep + reserve + backstepSlack + 1 by
      linarith only [back, backFits]).trans (time e)
  intro ι
  exact useWindow
    (O := W) Q datum continuation probe prepared powerFit (join := settled.maximumJoinEpsilon)
    (fun _ => near) (fun e => jets (e, key e)) side (fun _ => frameLead) (fun e => lead (e, key e))
    (fun _ => openNear) (fun _ => inNear) roomFit background logarithm into angles full
    (fun e {_} {fam} => carries e (prepared e) fam) respond (fun _ => lead0) serves reads
    reserve0 span0 step0 backStep backEarly leadEarly enough timeAtReply (fun e => (words e).trans (derives e))
    (fun e t ht _ _ => cutScope e t ht) ((shape.taylorOrder ▸ (le_max_left _ _).trans taylorFit).trans controls.taylor)
    (sideFit.trans controls.side) controls.angle ((shape.jetOrder ▸ jetsLe.trans jetFit).trans controls.jet)
    ((shape.taylorOrder ▸ jetsLe.trans ((le_max_right _ _).trans taylorFit)).trans controls.taylor) (ι := ι)

theorem exists_admittedAnalyticOperandReads_of_reservedFrames (H : RegularOperation A B) (V : ServedChart C)
    {power : ℝ} (powerFit : V.power < power)
    {depth : RayDepth V.chart} {Key : Type} {keys : Finset (Fin s × Key)}
    (representative : Fin s × Key → PacketRequest m n k b) (rooms : Fin s × Key → Set (ComplexSpace n))
    (jets : Fin s × Key → ℕ)
    (frame : AnalyticFrameStartsOnClasses V.chart V.mark V.order power depth keys representative rooms jets)
    (opened : ∀ i ∈ keys, IsOpen (rooms i)) (contains : ∀ i ∈ keys, Blueprint.complexify b ∈ rooms i)
    (datum : ∀ e, PacketData (A.core e)) (continuation : ∀ e, RoomComplexPathSupply (A.core e) (datum e))
    (nominal selected : Fin s × Key → PacketRequest m n k b) (bound : Fin s × Key → ℝ)
    (ceiling : Fin s × Key → Fin m → ℝ) (positive : ∀ i ∈ keys, ∀ j, 0 < ceiling i j)
    (lead : Fin s × Key → ℝ)
    (classes : ∀ i ∈ keys, (selected i).SameBeforeCeiling (representative i))
    (reply : ∀ i ∈ keys, CleanupProbeReplyWithReserve (datum i.1) (continuation i.1) V.mark (nominal i)
      (selected i) (ceiling i) (lead i) (datum i.1).familyReserve (bound i))
    (background : ∀ e, (A.core e).background = V.chart.background)
    (logarithm : ∀ e, (A.core e).logarithm = V.chart.logarithm)
    (full : ∀ e, FullForwardData (datum e))
    (carries : ∀ e (Q : PacketRequest m n k b) {ι : Type}
      (fam : ControlledPacketTests F b
        (((datum e).plan Q).working.familyAdmission ((datum e).familyReserve Q)
          ((datum e).familyReserve_nonnegative Q)) ι),
      ChartCarries V.chart power fam → (datum e).carrier.Carries fam)
    (reads : ∀ e, ReadsAtMarks V.carrier V.mark (A.core e)) :
    let cap := analyticProbeCeiling keys representative ceiling
    let room := analyticProbeRoom keys representative rooms
    ReservedAdmittedAnalyticOperandReads H V keys nominal room cap := by
  intro cap room
  obtain ⟨reserve, reserve0, read⟩ :=
    exists_admittedAnalyticOperandReads_of_reservedFrames_atOrder H V powerFit representative rooms jets
      le_rfl frame opened contains datum continuation nominal selected bound ceiling positive lead classes reply
      background logarithm full carries reads
  exact ⟨reserve, reserve0, ∑ _ : Fin s, keys.sup jets, read⟩

/-- At the settled probe schedule, read the caller's ordinary box when
its closure is contained in the selected probe and chart domains.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,494–537,795–855`. -/
theorem admittedAnalyticOperandReads_of_compactProbeRoom (H : RegularOperation A B) (V : ServedChart C)
    {Key : Type} (keys : Finset Key) (representative : Key → PacketRequest m n k b)
    (rooms : Key → Set (ComplexSpace n)) (opened : ∀ i ∈ keys, IsOpen (rooms i))
    (caller : OrdinaryRoom n b)
    (fit : closure caller.larger ⊆
      analyticProbeRoom keys representative rooms ∩ {z | (fun j => (z j).re) ∈ V.chart.ordinaryDomain})
    (admitted : caller.larger ⊆ Metric.closedBall (Blueprint.complexify b) (admissionRadius H))
    {S : FlagSequence F} (sat : Saturated S) {W Q : PacketRequest m n k b} {reserve : ℝ} {reserve0 : 0 ≤ reserve}
    (serve : ∀ U : Set (ComplexSpace n),
      LiteralAdmittedMemberWindowAndCleanupIn H V (fun _ => analyticProbeRoom keys representative rooms) U →
        AnalyticOperandReadsOnReference V H W Q U reserve reserve0) :
    AnalyticOperandReadsOnReference V H W Q caller.larger reserve reserve0 := by
  intro ι
  have inside : closure caller.larger ⊆
      (⋂ _ : Fin s, analyticProbeRoom keys representative rooms) ∩
        {z | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} :=
    fit.trans (inter_subset_inter (subset_iInter fun _ => subset_rfl) subset_rfl)
  exact serve caller.larger
    (fun {O} => literalAdmittedMemberWindowAndCleanup_of_compactRoom H V
      (fun _ => analyticProbeRoom keys representative rooms) caller
      (fun _ => analyticProbeRoom_open keys representative rooms opened) inside admitted sat (O := O))
    (ι := ι)

/-- The selected frame datum supplies the forward data and operand carriage
for the settled reads in each admitted ordinary set.
Source: `03-separation.tex:43–54,91–112,142–147` and
`04-calculus.tex:34–77,223–241,540–605,795–855`. -/
theorem exists_admittedAnalyticOperandReads_of_fixedFrameDatum_atOrder (H : RegularOperation A B) (V : ServedChart C)
    {power : ℝ} (powerFit : V.power < power)
    {depth : RayDepth V.chart} {Key : Type} {keys : Finset (Fin s × Key)}
    (datum : ∀ e, PacketData (A.core e)) (continuation : ∀ e, RoomComplexPathSupply (A.core e) (datum e))
    (nominal selected representative : Fin s × Key → PacketRequest m n k b) (bound : Fin s × Key → ℝ)
    (rooms : Fin s × Key → Set (ComplexSpace n)) (jets : Fin s × Key → ℕ)
    {jetBound : ℕ} (orderBound : (∑ _ : Fin s, keys.sup jets) ≤ jetBound)
    (classes : ∀ i ∈ keys, (selected i).SameBeforeCeiling (representative i))
    (opened : ∀ i ∈ keys, IsOpen (rooms i)) (contains : ∀ i ∈ keys, Blueprint.complexify b ∈ rooms i)
    (frame : AnalyticFrameStartsOnClasses V.chart V.mark V.order power depth keys representative rooms jets)
    (ceiling : Fin s × Key → Fin m → ℝ) (positive : ∀ i ∈ keys, ∀ j, 0 < ceiling i j)
    (lead : Fin s × Key → ℝ)
    (reply : ∀ i ∈ keys, CleanupProbeReplyWithReserve (datum i.1) (continuation i.1) V.mark (nominal i)
      (selected i) (ceiling i) (lead i) (datum i.1).familyReserve (bound i))
    (operand : ∀ e, ServedChart (A.core e)) (operandDatum : ∀ e, FrameDatum (operand e) (datum e))
    (chart : ∀ e, (operand e).chart = V.chart) (operandPower : ∀ e, power ≤ (operand e).power)
    (reads : ∀ e, ReadsAtMarks V.carrier V.mark (A.core e)) :
    ∃ (reserve : ℝ) (reserve0 : 0 ≤ reserve),
      ReservedAdmittedAnalyticOperandReadsAtOrder H V keys nominal (analyticProbeRoom keys representative rooms)
        (analyticProbeCeiling keys representative ceiling) jetBound reserve reserve0 := by
  refine exists_admittedAnalyticOperandReads_of_reservedFrames_atOrder H V powerFit representative rooms jets
    orderBound frame opened contains datum continuation nominal selected bound ceiling positive lead classes reply
    (fun e => (A.background e).trans V.background.symm)
    (fun e => (A.logarithm e).trans V.logarithm.symm) (fun e => (operandDatum e).receipts.2.2.2.2) ?_ reads
  intro e Q ι fam carried
  have within : ChartCarries (operand e).chart (operand e).power fam := by
    rw [chart e]
    exact ⟨carried.tuned, fun i => (carried.side_power i).trans (operandPower e),
      carried.references, carried.taylor⟩
  rw [(operandDatum e).carrier]
  exact ⟨within.tuned, within.side_power, within.references, within.taylor⟩

/-- The selected frame data supply literal operand reads on a common
ordinary neighbourhood of the germ within the operation's admission ball.
Source: `03-separation.tex:91–147`; `04-calculus.tex:34–77,494–537,540–605,795–855`. -/
theorem exists_admittedAnalyticOperandReads_of_fixedFrameDatum (H : RegularOperation A B) (V : ServedChart C)
    {power : ℝ} (powerFit : V.power < power) {S : FlagSequence F} (sat : Saturated S)
    {depth : RayDepth V.chart} {Key : Type} {keys : Finset (Fin s × Key)}
    (datum : ∀ e, PacketData (A.core e)) (continuation : ∀ e, RoomComplexPathSupply (A.core e) (datum e))
    (nominal selected representative : Fin s × Key → PacketRequest m n k b) (bound : Fin s × Key → ℝ)
    (rooms : Fin s × Key → Set (ComplexSpace n)) (jets : Fin s × Key → ℕ)
    (classes : ∀ i ∈ keys, (selected i).SameBeforeCeiling (representative i))
    (opened : ∀ i ∈ keys, IsOpen (rooms i)) (contains : ∀ i ∈ keys, Blueprint.complexify b ∈ rooms i)
    (frame : AnalyticFrameStartsOnClasses V.chart V.mark V.order power depth keys representative rooms jets)
    (ceiling : Fin s × Key → Fin m → ℝ) (positive : ∀ i ∈ keys, ∀ j, 0 < ceiling i j)
    (lead : Fin s × Key → ℝ)
    (reply : ∀ i ∈ keys, CleanupProbeReplyWithReserve (datum i.1) (continuation i.1) V.mark (nominal i)
      (selected i) (ceiling i) (lead i) (datum i.1).familyReserve (bound i))
    (operand : ∀ e, ServedChart (A.core e)) (operandDatum : ∀ e, FrameDatum (operand e) (datum e))
    (chart : ∀ e, (operand e).chart = V.chart) (operandPower : ∀ e, power ≤ (operand e).power)
    (reads : ∀ e, ReadsAtMarks V.carrier V.mark (A.core e)) :
    let cap := analyticProbeCeiling keys representative ceiling
    ∃ (reserve : ℝ) (reserve0 : 0 ≤ reserve) (U : Set (ComplexSpace n)) (jetBound : ℕ),
      IsOpen U ∧ Blueprint.complexify b ∈ U ∧
      U ⊆ Metric.closedBall (Blueprint.complexify b) (admissionRadius H) ∧ (∀ j, 0 < cap j) ∧
      ∀ key : Fin s → Key, (∀ e, (e, key e) ∈ keys) →
      ∀ O Q : PacketRequest m n k b,
        (∀ e, (nominal (e, key e)).retainedJoins = O.retainedJoins) →
        (∀ e, (memberDemand H O Q).derivatives ⊆ (nominal (e, key e)).derivatives) →
        (∀ e t, t ∈ (memberDemand H O Q).transitions → t ∈ (nominal (e, key e)).transitions) →
        (∀ j ∈ O.retainedJoins, O.maximumJoinEpsilon j ≤ cap j) →
        jetBound ≤ O.jetOrder → max (V.order + 2) jetBound ≤ O.taylorOrder →
        ∀ (backstepSlack : ℝ), 0 ≤ backstepSlack →
        ∃ settled : PacketRequest m n k b, O.SameBeforeCeiling settled ∧ LaterRequestExtension O settled ∧
          settled.backstep = O.backstep ∧
          ∀ W : PacketRequest m n k b, ControlsIn settled W → W.backstep ≤ O.backstep + backstepSlack →
            AnalyticOperandReadsOnReference V H W Q U reserve reserve0 := by
  intro cap
  let room := analyticProbeRoom keys representative rooms
  let realRoom : Set (ComplexSpace n) := {z | (fun j => (z j).re) ∈ V.chart.ordinaryDomain}
  let domain := (room ∩ realRoom) ∩ Metric.ball (Blueprint.complexify b) (admissionRadius H)
  have openRoom : IsOpen room := analyticProbeRoom_open keys representative rooms opened
  have inRoom : Blueprint.complexify b ∈ room := analyticProbeRoom_contains keys representative rooms contains
  have openReal : IsOpen realRoom :=
    V.chart.ordinaryDomain_open.preimage (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j))
  have inReal : Blueprint.complexify b ∈ realRoom := by
    simpa [realRoom, Blueprint.complexify] using V.chart.ordinary_contains
  have openDomain : IsOpen domain := (openRoom.inter openReal).inter Metric.isOpen_ball
  obtain ⟨radius, radius0, fitRadius⟩ := Metric.isOpen_iff.mp openDomain _
    ⟨⟨inRoom, inReal⟩, Metric.mem_ball_self (admissionRadius_pos H)⟩
  let caller := concentricRoom b (div_pos radius0 (by norm_num : (0 : ℝ) < 3))
  have boxed : closure caller.larger ⊆ Metric.closedBall (Blueprint.complexify b) (2 * (radius / 3)) :=
    Metric.closure_ball_subset_closedBall
  have fit : closure caller.larger ⊆ domain :=
    boxed.trans ((Metric.closedBall_subset_ball (by linarith)).trans fitRadius)
  have admitted : caller.larger ⊆ Metric.closedBall (Blueprint.complexify b) (admissionRadius H) :=
    subset_closure.trans (fit.trans (inter_subset_right.trans Metric.ball_subset_closedBall))
  let jetBound : ℕ := ∑ _ : Fin s, keys.sup jets
  obtain ⟨reserve, reserve0, cap0, serve⟩ :=
    exists_admittedAnalyticOperandReads_of_fixedFrameDatum_atOrder H V powerFit datum continuation
      nominal selected representative bound rooms jets (show _ ≤ jetBound from le_rfl) classes opened contains frame
      ceiling positive lead reply operand operandDatum chart operandPower reads
  refine ⟨reserve, reserve0, caller.larger, jetBound, caller.larger_open,
    caller.closure_inside (subset_closure caller.contains_germ), admitted, cap0, ?_⟩
  intro key reserved O Q joins words cuts held jetFit taylorFit backstepSlack slack0
  obtain ⟨settled, shape, later, back, read⟩ :=
    serve key reserved O Q joins words cuts held jetFit taylorFit backstepSlack slack0
  refine ⟨settled, shape, later, back, fun W controls backFits => ?_⟩
  exact admittedAnalyticOperandReads_of_compactProbeRoom H V keys representative rooms opened caller
    (fit.trans inter_subset_left) admitted sat (read W controls backFits)

#print axioms exists_admittedAnalyticOperandReads_of_reservedFrames_atOrder
#print axioms exists_admittedAnalyticOperandReads_of_reservedFrames
#print axioms admittedAnalyticOperandReads_of_compactProbeRoom
#print axioms exists_admittedAnalyticOperandReads_of_fixedFrameDatum_atOrder
#print axioms exists_admittedAnalyticOperandReads_of_fixedFrameDatum

end Hilbert16.CleanRoom.PositiveAnalytic
