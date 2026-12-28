import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.CleanRoom.Tools.JointLawFittedFamilyReadiness
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawSelectedReplyFamily
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.RequestRooms.AngularRooms
/-! # The source certificate of a selected reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Filter

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {K : PacketCore Tag' F n b} {Ctx : PacketData C}
  {plan : ∀ R, PlannedPacketRequest K R} {V : PacketAvailability K plan}
  {R Q requested : PacketRequest m n k b}

local notation "rate" => Ctx.uniform_forward_anchors.rateConstant

/-- Put a selected reply on its exact output histories. The native
certificate supplies the comparison expressions and the forward controls,
while the reply supplies the differentiated bounds and fixed label growth.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287,1335–1392;
04-calculus.tex:34–77,95–122,245–313. -/
theorem selectedReplyFamily_with_nativeImage
    (native : SelectedHistoryFamily Ctx.availability rate Q)
    (A : ControlledPacketTests F b R ℕ) (angular : A.InAngularRooms)
    (backstep : R.backstep ≤ Q.backstep) (paid : requested.Refines R)
    (same : ∀ q, (native.family.test q).SameInputs (A.test q))
    (anchor : ∀ q, (native.family.test q).workingAnchor ≤ (A.test q).workingAnchor)
    (nativeNames : ExpressionsKept A native.family) (outputNames : ExpressionsKept native.family A)
    {seed : ∀ q, PacketFlagEvaluation K (A.test q)} (O : FlagPacketResponse A seed) (keeps : O.KeepsJoins)
    (history : ℕ → V.History) (base : V.History → Ctx.availability.History)
    (projected : ∀ q, base (history q) = native.history q)
    (recorded : ∀ q, V.state (history q) =
      ⟨R, O.family.reindex (fun _ => q), fun _ => O.evaluation q, O.bounds.reindex (fun _ => q)⟩)
    (growth : PacketRequest m n k b → ℝ)
    (grows : ∀ L, L.Refines R → PacketLabelGrowth O.family O.evaluation L (growth L)) :
    ∃ S : SelectedHistoryFamily V rate R,
      S.family = O.family ∧ HEq S.evaluation O.evaluation ∧ S.Exact ∧ S.StartFloor ∧ S.GrowthAt requested growth ∧
      native.ImageAlong base S ∧ S.LabelGrowth growth := by
  obtain ⟨parameters, _, common⟩ := angular
  let geometry : UniformFamilyControls A := {
    start := 0
    start_bound := fun q => (A.test q).geometry_backstep.le.trans
      ((le_max_right _ _).trans (le_max_left _ _))
    path_bound := fun q => (A.test q).path_backstep.trans (le_max_left _ _)
    polylogPower := A.polylogBound
    polylog_bound := A.polylog_bound
    bufferPower := A.bufferBound
    buffer_bound := A.buffer_bound
    sideWeight := parameters.side
    side_weight_bound := fun q => (common q).2.1.le
    epsilon := parameters.epsilon
    epsilon_positive := fun j => (common 0).1 j ▸ (A.test 0).geometry.epsilon_positive j
    epsilon_fixed := fun q => (common q).1 }
  have forward : A.UniformClockFreeThresholds :=
    uniformClockFreeThresholds_of_fitted_family native.forward backstep nativeNames same anchor
  have clock (e : RateExpression m × ℝ) (present : e ∈ A.threshold.comparisons) :
      e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor := by
    obtain ⟨d, hd, names⟩ := nativeNames e present
    rw [names]
    exact native.clock_split d hd
  have recedes : Tendsto (fun q => (A.test q).workingAnchor) atTop atTop :=
    tendsto_atTop_mono anchor native.anchors_far
  have rates (q : ℕ) (j : Fin m) (u : ℝ) (past : (A.test q).geometry.commonStart < u) :
      (A.test q).path.referenceLog j u ≤ rate * (A.test q).path.rate j u := by
    have starts : (native.family.test q).geometry.commonStart ≤ (A.test q).geometry.commonStart := by
      rw [(native.family.test q).geometry_backstep, (A.test q).geometry_backstep]
      exact sub_le_sub (anchor q) backstep
    unfold FreePath.rate
    rw [← (same q).2.1]
    exact native.rate q j u (starts.trans_lt past)
  have request (q : ℕ) : (V.state (history q)).request = R := by
    rw [recorded q]
  have tests (q : ℕ) : HEq ((V.state (history q)).family.test ()) (O.family.test q) := by
    rw [recorded q]
    rfl
  have lifts (q : ℕ) : ((V.state (history q)).evaluation ()).lift = (O.evaluation q).lift := by
    rw [recorded q]
  let S := selectedHistoryFamilyOnReply O keeps history request tests lifts forward clock geometry recedes rates
  refine ⟨S, rfl, HEq.rfl, fun q => ⟨O.bounds.reindex (fun _ => q), recorded q⟩, ?_, ?_, ?_⟩
  · refine Eventually.of_forall fun q => ?_
    change (O.family.test q).workingAnchor - R.backstep - 2 ≤ (O.family.test q).geometry.commonStart
    rw [(O.family.test q).geometry_backstep]
    linarith
  · intro L ext
    have within := ext.refines.trans paid
    refine ⟨grows L within, fun q => ?_⟩
    change PacketLabelGrowth (V.state (history q)).family (V.state (history q)).evaluation L (growth L)
    have exactGrowth := congrArg (fun state : PacketPathState K =>
      PacketLabelGrowth state.family state.evaluation L (growth L)) (recorded q)
    exact exactGrowth.mpr (Hilbert16.FramePolynomial.framePolyLabelGrowth_reindex O.family O.evaluation
      (fun _ : Unit => q) L _ (grows L within))
  · refine ⟨⟨projected, ?_, ?_⟩, fun L ext => grows L ext.refines⟩
    · intro e present
      obtain ⟨d, hd, ed⟩ := outputNames e present
      obtain ⟨f, hf, df⟩ := O.retained_threshold_expressions d hd
      exact ⟨f, hf, ed.trans df⟩
    · intro e present
      obtain ⟨d, hd, ed⟩ := O.family_threshold_expressions e present
      obtain ⟨f, hf, df⟩ := nativeNames d hd
      exact ⟨f, hf, ed.trans df⟩

/-- Certify a reply over a cofinal readback of an actual native family.
Its exact output states retain the original native certificate and the
indices selected from that family.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287,1335–1392;
04-calculus.tex:34–77,95–122,245–313. -/
theorem certifiedFamily_of_selected_reply_onCofinal
    (source : SelectedHistoryFamily Ctx.availability rate Q)
    (certified : Ctx.uniform_forward_anchors.certified Q source)
    (index : ℕ → ℕ) (cofinal : Tendsto index atTop atTop)
    (A : ControlledPacketTests F b R ℕ) (angular : A.InAngularRooms)
    (backstep : R.backstep ≤ Q.backstep) (paid : requested.Refines R)
    (same : ∀ q, (source.family.test (index q)).SameInputs (A.test q))
    (anchor : ∀ q, (source.family.test (index q)).workingAnchor ≤ (A.test q).workingAnchor)
    (nativeNames : ExpressionsKept A source.family) (outputNames : ExpressionsKept source.family A)
    {seed : ∀ q, PacketFlagEvaluation K (A.test q)} (O : FlagPacketResponse A seed) (keeps : O.KeepsJoins)
    (history : ℕ → V.History) (base : V.History → Ctx.availability.History)
    (projected : ∀ q, base (history q) = source.history (index q))
    (recorded : ∀ q, V.state (history q) =
      ⟨R, O.family.reindex (fun _ => q), fun _ => O.evaluation q, O.bounds.reindex (fun _ => q)⟩)
    (growth : PacketRequest m n k b → ℝ)
    (grows : ∀ L, L.Refines R → PacketLabelGrowth O.family O.evaluation L (growth L)) :
    ∃ S : SelectedHistoryFamily V rate R,
      S.family = O.family ∧ HEq S.evaluation O.evaluation ∧ S.Exact ∧ S.StartFloor ∧ S.GrowthAt requested growth ∧
      Ctx.uniform_forward_anchors.CofinalTransportCertificate base S growth := by
  obtain ⟨S, family, evaluation, exactStates, floor, growsAt, image, labels⟩ :=
    selectedReplyFamily_with_nativeImage (source.reindexCofinal index cofinal) A angular backstep paid same anchor
      nativeNames outputNames O keeps history base projected recorded growth grows
  exact ⟨S, family, evaluation, exactStates, floor, growsAt, ⟨⟨Q, source, index, cofinal, image, certified⟩, labels⟩⟩

#print axioms certifiedFamily_of_selected_reply_onCofinal

end Hilbert16.CleanRoom.JointGrowth
