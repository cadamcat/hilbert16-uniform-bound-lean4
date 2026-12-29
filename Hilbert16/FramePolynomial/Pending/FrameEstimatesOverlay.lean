import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.FramePolynomial.Pending.OverlayMonoLeft
import Hilbert16.FramePolynomial.RequestBoundsRestriction
/-! # Joint frame estimates restrict to smaller overlays

Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:34–39,59–63,95–127.
-/

noncomputable section

namespace Hilbert16.Blueprint

/- Proof sketch. Both families are weakenings of the same family `A` of `O` (same tests, same paths, rooms and
geometry); the smaller overlay `R₂.frameOverlay O` has fewer labels, uses, transitions and derivative words and the same
numerical controls as `R₁.frameOverlay O` (both are `O`'s). Restrict every member's data:
- `evaluation e i := (B.evaluation e i).weaken (PacketRequest.frameOverlay_mono_left O h₂)`
  (`PacketEvaluation.weaken`, PreparedWeakeningData.lean:110: same domains, raws, lifts and jets), so
  `same_lifts` from `B.same_lifts`; `good_evaluation` is `trivial`;
- `growthBound := B.growthBound`, `growth e L hL := B.growth e L (hL.trans (frameOverlay_mono_left O h₂))` read on the
  same tests and jets;
- `bounds e`: the bounds of `B.bounds e` restricted to the smaller request, field by field, as the bounds `B'` built in
  `PreparedBoundsTransport.identity` (Pending/IdentityBoundsTransport.lean:72–401; its base family is here
  `A.weaken (frameOverlay_refines_right h₁) rfl`, its request `R₂`, and `R₂.frameOverlay (R₁.frameOverlay O)` is `R₂.frameOverlay O` by
  projections), keeping the threshold, constants, fixed source data, join reserve and every source of the smaller request
  (each is a source of the larger one with the same member, sign, band, active set and cost);
- `commonThreshold`, `common_threshold_expressions`, `common_comparisons_diverge`: `B`'s (same paths); `bounds_ready`
  from `B.bounds_ready` (thresholds kept);
- `crossJoinWeight` and numerical cross-loss events: `B`'s; a source of the restricted bounds of
  `e'` is a source of `B.bounds e'` with the same data, and the factors in `CrossLossAt (bounds e) …` range over the
  smaller request's labels, background labels, words and normalizations, which are among the larger one's with the
  same jets;
- `common_safe_columns`: `B`'s (the safe interval length is `O`'s on both sides; a safe column of the larger request
  is one of the smaller, fewer labels and words).
Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:34–39,59–63,95–127. -/
open RequestBoundsRestriction

namespace FrameEstimateRestriction

/-- The factor losses of a restricted family at one point, for the restricted labels, words and
normalizations, which are among those of `Q`. -/
theorem lossFactorsAt_refines {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength)
    (hback : S.backstep = Q.backstep) {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    (B : DifferentiatedPacketBounds (A.weaken hQO htQ) E) (eta c : ℝ)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (U : ℝ)
    (h : LossFactorsAt B eta c i sign j z U) :
    LossFactorsAt (restrictBounds A hSO hSQ hcw hsil hback htS B) eta c i sign j z U := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun sign' α hα word hw hz => h1 sign' α (mainLossDemandAt_refines (T := (A.weaken hQO htQ).test i) (U := (A.weaken hSO htS).test i) hSQ ((A.test i).ownerRegion_weaken_mono hSO hQO hback.le) hα) word
      (refines_derivatives hSQ hw)
      ((congrArg (fun D => z ∈ D) (lossDomain_weaken_of_backstep (E i) hSQ hback sign' α)).mp hz),
    fun sign' j' α l hl word hw hdem hz => h2 sign' j' α l
      (requestedBackgroundLabel_refines hSQ hl) word (refines_derivatives hSQ hw)
      (backgroundDemandAt_refines (T := (A.weaken hQO htQ).test i) (U := (A.weaken hSO htS).test i) hSQ ((A.test i).ownerRegion_weaken_mono hSO hQO hback.le) hdem) hz,
    fun l word hw => h3 l word (refines_derivatives hSQ hw),
    fun r hr hb word hw => h4 r (refines_normalizations hSQ hr) hb word
      (refines_derivatives hSQ hw)⟩

/-- The join losses of a restricted family at one point, as in `lossFactorsAt_refines`. -/
theorem joinLossFactorsAt_refines {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength)
    (hback : S.backstep = Q.backstep) {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    (B : DifferentiatedPacketBounds (A.weaken hQO htQ) E) (eta c w : ℝ)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (h : JoinLossFactorsAt B eta c w i sign j z) :
    JoinLossFactorsAt (restrictBounds A hSO hSQ hcw hsil hback htS B) eta c w i sign j z := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun r hr hb word hw hcol => h1 r (refines_normalizations hSQ hr) hb word
      (refines_derivatives hSQ hw) (by rw [family_room_eq_of_backstep A hQO hSO hSQ htQ htS hback i] at hcol; exact hcol),
    fun r hr hj word hw hdom => h2 r (refines_normalizations hSQ hr) hj word
      (refines_derivatives hSQ hw) (by rw [family_room_eq_of_backstep A hQO hSO hSQ htQ htS hback i] at hdom; exact hdom),
    joinFactorsBoundedAt_refines A hSO hSQ htS hback h3⟩

/-- Request-level growth transfers from a family to its restriction, at the same constant. -/
theorem packetLabelGrowth_refines {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hback : S.backstep = Q.backstep)
    {htQ : Q.taylorOrder = O.taylorOrder} (htS : S.taylorOrder = O.taylorOrder)
    {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)} {L : PacketRequest m n k b}
    {K : ℝ} (h : PacketLabelGrowth (A.weaken hQO htQ) E L K) :
    PacketLabelGrowth (A.weaken hSO htS) (fun i => (E i).weaken hSQ) L K := by
  obtain ⟨H, hH, hA⟩ := h
  have hb : S.backstep ≤ Q.backstep := refines_backstep hSQ
  exact ⟨H, hH, {
    raw_growth := fun i sign j α word hw z hz => hA.raw_growth i sign j α word hw z
      (PacketTest.mainRegion_mono (T := (A.weaken hQO htQ).test i) (U := (A.weaken hSO htS).test i) ((A.test i).ownerRegion_weaken_mono hSO hQO hback.le) (sub_le_sub_left hb _)
        (fun _ h => h) hz)
    side_growth := fun i sign j α word hw z hz hdem => hA.side_growth i sign j α word hw z
      (PacketTest.admittedRegion_mono (T := (A.weaken hQO htQ).test i) (U := (A.weaken hSO htS).test i) ((A.test i).ownerRegion_weaken_mono hSO hQO hb sign j .fringe) (sub_le_sub_left hb _)
        (fun _ h => h) hz)
      (PacketTest.mainDemandAt_mono (T := (A.weaken hQO htQ).test i) (U := (A.weaken hSO htS).test i) ((A.test i).ownerRegion_weaken_mono hSO hQO hback.le) hdem)
    background_raw_growth := fun i sign j α l hα word hw z hz hwin hdem =>
      hA.background_raw_growth i sign j α l hα word hw z
        ((A.test i).ownerRegion_weaken_mono hSO hQO hb sign j .band hz)
        ⟨(sub_le_sub_left hb _).trans hwin.1, hwin.2⟩
        (PacketTest.backgroundDemandAt_mono (T := (A.weaken hQO htQ).test i) (U := (A.weaken hSO htS).test i) ((A.test i).ownerRegion_weaken_mono hSO hQO hback.le) hdem)
    background_raw_side := fun i sign j α l hα word hw z hz hwin hdem =>
      hA.background_raw_side i sign j α l hα word hw z
        ((A.test i).ownerRegion_weaken_mono hSO hQO hb sign j .fringe hz)
        ⟨(sub_le_sub_left hb _).trans hwin.1, hwin.2⟩
        (PacketTest.backgroundDemandAt_mono (T := (A.weaken hQO htQ).test i) (U := (A.weaken hSO htS).test i) ((A.test i).ownerRegion_weaken_mono hSO hQO hback.le) hdem) }⟩

/-- The cross clause of the restricted packets: the factor losses of the restricted packet at the
restricted sources of the restricted source packet, transferred from the original bounds. -/
theorem crossLossAt_refines {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C C' : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength)
    (hback : S.backstep = Q.backstep) {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    {E' : ∀ i, PacketEvaluation C' ((A.weaken hQO htQ).test i)}
    (Bf : DifferentiatedPacketBounds (A.weaken hQO htQ) E)
    (Bs : DifferentiatedPacketBounds (A.weaken hQO htQ) E')
    (s : PacketSourceIndex (restrictUniform A hSO hSQ hcw hsil hback htS Bs))
    (H : RateThreshold m) (eta c w : ℝ)
    (h : CrossLossAt Bf (restrictIndex A hSO hSQ hcw hsil hback htS Bs s) H eta c w) :
    CrossLossAt (restrictBounds A hSO hSQ hcw hsil hback htS Bf) s H eta c w := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨fun hj z hz hr => lossFactorsAt_refines A hSO hSQ hcw hsil hback htS Bf eta c s.member s.sign
      s.band z (s.term.cost z) (h1 hj z (restrictIndex_active A hSO hSQ hcw hsil hback htS Bs s hz) hr),
    fun j hj z hz hr => joinLossFactorsAt_refines A hSO hSQ hcw hsil hback htS Bf eta c w s.member s.sign j z
      (h2 j hj z (restrictIndex_active A hSO hSQ hcw hsil hback htS Bs s hz) hr)⟩

theorem crossLossEvent_refines {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C C' : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength)
    (hback : S.backstep = Q.backstep) {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    {E' : ∀ i, PacketEvaluation C' ((A.weaken hQO htQ).test i)}
    (Bf : DifferentiatedPacketBounds (A.weaken hQO htQ) E)
    (Bs : DifferentiatedPacketBounds (A.weaken hQO htQ) E')
    (w : ℝ)
    (h : FixedCrossLossEvent Bf.toUniformPacketBounds Bf.fixedSourceLossData
      Bs.toUniformPacketBounds w) :
    FixedCrossLossEvent (restrictBounds A hSO hSQ hcw hsil hback htS Bf).toUniformPacketBounds
      (restrictBounds A hSO hSQ hcw hsil hback htS Bf).fixedSourceLossData
      (restrictBounds A hSO hSQ hcw hsil hback htS Bs).toUniformPacketBounds w := by
  intro eta heta
  obtain ⟨K₀, H₀, hfamily, htail⟩ := h eta heta
  refine ⟨K₀, H₀, hfamily, ?_⟩
  intro K H hK hH
  obtain ⟨hK0, hbounds⟩ := htail K H hK hH
  refine ⟨hK0, ?_⟩
  intro hbase hbase' src
  exact crossLossAt_refines A hSO hSQ hcw hsil hback htS Bf Bs src H eta K w
    (hbounds hbase hbase' (restrictIndex A hSO hSQ hcw hsil hback htS Bs src))

end FrameEstimateRestriction

open FrameEstimateRestriction

/-- The restriction transports numerical factor bounds with fixed coefficients (1, 0);
the join clauses pass at the same weight. -/
theorem FrameEstimateRestriction.restrictBounds_crossFactor {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength)
    (hback : S.backstep = Q.backstep) {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    (B : DifferentiatedPacketBounds (A.weaken hQO htQ) E) :
    CrossFactorTransport B (restrictBounds A hSO hSQ hcw hsil hback htS B) := by
  refine ⟨1, 0, by norm_num, by norm_num, ?_, ?_⟩
  · intro eta c etaS cS heta hc hetaS hcS i sign j z cost hz hs h
    have hscale : 0 ≤ etaS * cost + cS :=
      (add_nonneg (abs_nonneg _) (Real.log_nonneg (le_max_left 1 ‖_‖))).trans (hs sign j j le_rfl hz)
    have hbudget : eta * cost + c ≤
        (1 * (eta + etaS)) * cost + (1 * (c + cS) + 0) := by nlinarith
    obtain ⟨h1, h2, h3, h4⟩ := lossFactorsAt_refines A hSO hSQ hcw hsil hback htS B eta c
      i sign j z cost h
    exact ⟨fun sign' alpha halpha word hword hdom => (h1 sign' alpha halpha word hword hdom).trans hbudget,
      fun sign' j' alpha l hl word hword hdem hdom =>
        (h2 sign' j' alpha l hl word hword hdem hdom).trans hbudget,
      fun l word hword => (h3 l word hword).trans hbudget,
      fun r hr hb word hword => (h4 r hr hb word hword).trans hbudget⟩
  · intro eta c _ _ w i sign j z h
    simpa only [one_mul, add_zero, JoinLossFactorsAt] using
      joinLossFactorsAt_refines A hSO hSQ hcw hsil hback htS B eta c w i sign j z h

/- The construction restricts the same evaluations and sources. Numerical loss events
retain their threshold tails, comparison expressions and both baselines. Factor transport
uses the fixed coefficient pair (1, 0), and current join weights are copied unchanged.
Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:34–39,59–63,95–127. -/

end Hilbert16.Blueprint
