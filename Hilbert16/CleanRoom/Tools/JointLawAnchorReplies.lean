import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.OwningRoomsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReadyAngularGrowth
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Exact anchors on the uniform tail of a packet reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C L : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {A : ControlledPacketTests F b R ℕ} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- A reply to a uniform forward anchor family keeps the exact working
anchors of one whole tail. Source: 03-separation.tex:91–112,1335–1392;
04-calculus.tex:34–77. -/
theorem ResponseAtTargets.retains_uniform_anchor_tail (O : FlagPacketResponse A seed)
    {far : RateThreshold m} (numeric : CommonFar A far) (targets : ResponseAtTargets O far)
    (uniform : A.UniformForwardThresholds) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      (O.family.test q).workingAnchor = (A.test q).workingAnchor := by
  obtain ⟨H, numericalH, window⟩ := targets.numerical_seed_window O numeric
  obtain ⟨N, ready⟩ := uniform H numericalH.expressions R.backstep (by linarith)
  refine ⟨N, fun q hq => le_antisymm ?_ (FlagPacketResponse.workingAnchor_le_of_domain O q)⟩
  have starts := window q ((A.test q).workingAnchor - R.backstep)
    ⟨le_rfl, ready q hq _ le_rfl⟩
  linarith

/-- One actual narrowed reply on a selected anchor family supplies a
new anchor family through the same points and lifts on its uniform tail.
The same bounds are used on the tail, and each working anchor is unchanged.
Source: 03-separation.tex:91–112,1211–1287,1335–1392;
04-calculus.tex:34–77,95–127. -/
theorem independentAnchors_of_numerical_reply_with_profile
    {oldTargets : PacketTargets L R} {oldExpressions : List (RateExpression m)}
    (I : IndependentAnchorTests oldTargets oldExpressions)
    {newTargets : PacketTargets C R} (point : newTargets.point = oldTargets.point)
    {expressions : List (RateExpression m)} (planRates : ∀ e ∈ expressions, RateGapExpression e)
    {flags : ∀ i, PacketFlagEvaluation C (I.family.test i)} (O : FlagPacketResponse I.family flags)
    (keeps : O.KeepsJoins)
    (seedLifts : ∀ i sign, (flags i).lift sign newTargets.firstBand = newTargets.lift (I.subsequence i))
    {far : RateThreshold m} (numeric : CommonFar I.family far) (targets : ResponseAtTargets O far)
    (uniform : I.family.UniformForwardThresholds) :
    ∃ (N : ℕ) (J : IndependentAnchorTests newTargets expressions),
      J.subsequence = (fun q => I.subsequence (q + N)) ∧ J.family = O.family.reindex (fun q => q + N) ∧
      (∀ q, (J.family.test q).workingAnchor = (I.family.test (q + N)).workingAnchor) ∧
      Nonempty (DifferentiatedPacketBounds J.family J.evaluation) ∧ J.family.UniformForwardThresholds ∧
      (OrdinaryAnchorProfileData I → Nonempty (OrdinaryAnchorProfileData J)) ∧
      (UniformAnchorGeometry I → Nonempty (UniformAnchorGeometry J)) ∧
      (∀ L K, PacketLabelGrowth O.family O.evaluation L K → PacketLabelGrowth J.family J.evaluation L K) ∧
      (∀ q, (J.evaluation q).lift = (flags (q + N)).lift) := by
  obtain ⟨N, anchor⟩ := targets.retains_uniform_anchor_tail O numeric uniform
  let index := fun q : ℕ => q + N
  have later (q : ℕ) : N ≤ index q := Nat.le_add_left _ _
  have time (q : ℕ) := anchor (index q) (later q)
  let J : IndependentAnchorTests newTargets expressions := {
    subsequence := fun q => I.subsequence (index q)
    strictMono := I.strictMono.comp (fun _ _ h => Nat.add_lt_add_right h N)
    family := O.family.reindex index
    evaluation := fun q => O.evaluation (index q)
    comparisons := fun e he => (planRates e he).mem_threshold (O.family.reindex index)
    coverage := ⟨O.bounds.threshold, O.bounds.threshold_expressions, fun q => O.bounds.coverage (index q)⟩
    anchor_input := by
      intro q
      change (O.family.test (index q)).input (O.family.test (index q)).workingAnchor = _
      rw [time q, ← (O.same_inputs (index q)).input_eq, I.anchor_input, point]
    anchor_room := fun q sign =>
      (O.family.test (index q)).root_ray_of_cut_lt newTargets.firstBand newTargets.firstBand_zero sign
        (sub_lt_self _ R.backstep_positive)
    anchor_lift := fun q sign =>
      (O.lifts (index q) sign newTargets.firstBand).trans (seedLifts (index q) sign)
    anchors_far := by
      intro e he
      obtain ⟨d, hd, names⟩ := O.family_threshold_expressions e he
      apply ((I.anchors_far d hd).comp (tendsto_add_atTop_nat N)).congr
      intro q
      change d.1.eval (I.family.test (index q)).path (I.family.test (index q)).workingAnchor =
        e.1.eval (O.family.test (index q)).path (O.family.test (index q)).workingAnchor
      rw [time q, names]
      have same := O.same_inputs (index q)
      exact RateExpression.eval_congr same.2.1 same.2.2.2.2.1 d.1 _
    threshold_clockFree := by
      intro e he
      obtain ⟨d, hd, names⟩ := O.family_threshold_expressions e he
      rw [names]
      exact I.threshold_clockFree d hd }
  have forward : J.family.UniformForwardThresholds := by
    intro H names step bound
    have reads : ∀ e ∈ H.comparisons, ∃ d ∈ I.family.threshold.comparisons, e.1 = d.1 := by
      intro e he
      obtain ⟨c, hc, ec⟩ := names e he
      obtain ⟨d, hd, cd⟩ := O.family_threshold_expressions c hc
      exact ⟨d, hd, ec.trans cd⟩
    obtain ⟨M, ready⟩ := uniform H reads step bound
    refine ⟨M, fun q hq u past => ?_⟩
    change (O.family.test (index q)).workingAnchor - step ≤ u at past
    rw [time q] at past
    exact (PacketTest.SameInputs.ready_iff (O.same_inputs (index q)) H u).mpr
      (ready (index q) (hq.trans (Nat.le_add_right q N)) u past)

  have below (q : ℕ) (sign : Bool) (j : Fin m) :
      ((J.family.test q).geometry.room sign j).domain ⊆
        ((I.family.test (index q)).geometry.room sign j).domain :=
    O.domain_subset (index q) sign j
  refine ⟨N, J, rfl, rfl, time, ⟨O.bounds.reindex index⟩, forward, ?_, ?_, ?_, ?_⟩
  · intro profile
    refine ⟨{
      scalar := fun q => profile.scalar (index q)
      domain := fun q sign j => (below q sign j).trans (profile.domain (index q) sign j)
      start := fun q => by
        change _ ≤ (O.family.test (index q)).workingAnchor - R.backstep
        rw [time q]
        exact profile.start (index q)
      anchor := fun q => by
        change (profile.scalar (index q)).value (O.family.test (index q)).workingAnchor 0 = 1
        rw [time q]
        exact profile.anchor (index q)
      range := fun q sign j z hz => profile.range (index q) sign j z (below q sign j hz)
      values := fun q z j => by
        change (O.family.test (index q)).ordinary.value z j = _
        rw [← (O.same_inputs (index q)).2.2.2.2.2]
        rw [profile.values]
        simp only [J, point]
      control := {
        constant := profile.control.constant
        constant_positive := profile.control.constant_positive
        smallJets := profile.control.smallJets
        real_jet_bound := fun q j a ha u mem past =>
          profile.control.real_jet_bound (index q) j a ha u mem (by simpa only [J, ControlledPacketTests.reindex, time q] using past)
        positive_jet_small := fun L q j a ha ha' u mem past near =>
          profile.control.positive_jet_small L (index q) j a ha ha' u mem
            (by simpa only [J, ControlledPacketTests.reindex, time q] using past) (by simpa only [J, ControlledPacketTests.reindex, time q] using near)
        comparison := fun q sign band j u v mem past =>
          profile.control.comparison (index q) sign band j u v (below q sign band mem)
            (by simpa only [J, ControlledPacketTests.reindex, time q] using past) }
      scalar_taylor := fun M => (profile.scalar_taylor M).restrict index
        (fun _ => rfl) (fun _ => rfl) below le_rfl
      scalar_deriv := by
        obtain ⟨B, bound⟩ := profile.scalar_deriv
        exact ⟨B, fun q sign j z mem past => bound (index q) sign j z (below q sign j mem)
          (by simpa only [J, ControlledPacketTests.reindex, time q] using past)⟩
      scalar_complex_jets := by
        obtain ⟨B, pos, bound⟩ := profile.scalar_complex_jets
        exact ⟨B, pos, fun a ha q sign j z mem past => bound a ha (index q) sign j z (below q sign j mem)
          (by simpa only [J, ControlledPacketTests.reindex, time q] using past)⟩ }⟩
  · intro G
    refine ⟨{
      start := G.start
      path_bound := fun q => ?_
      polylogPower := O.family.polylogBound
      polylog_bound := fun q => O.family.polylog_bound (index q)
      bufferPower := O.family.bufferBound
      buffer_bound := fun q => O.family.buffer_bound (index q)
      sideWeight := G.sideWeight
      side_weight_bound := fun q => ?_
      epsilon := G.epsilon
      epsilon_positive := G.epsilon_positive
      epsilon_fixed := fun q j => (keeps.1 (index q) j).trans (G.epsilon_fixed (index q) j) }⟩
    · have h := (O.family.test (index q)).geometry.path_start
      rw [(O.family.test (index q)).geometry_backstep] at h
      exact h.trans (le_max_left _ _)
    · exact (O.side_weight (index q)).le.trans (G.side_weight_bound (index q))
  · intro demand K h
    obtain ⟨H, comparison, bounds⟩ := h
    exact ⟨H, comparison, {
      raw_growth := fun q => bounds.raw_growth (index q)
      side_growth := fun q => bounds.side_growth (index q)
      background_raw_growth := fun q => bounds.background_raw_growth (index q)
      background_raw_side := fun q => bounds.background_raw_side (index q) }⟩

  · intro q
    funext sign j
    exact O.lifts (index q) sign j

#print axioms ResponseAtTargets.retains_uniform_anchor_tail
#print axioms independentAnchors_of_numerical_reply_with_profile
end Hilbert16.CleanRoom
