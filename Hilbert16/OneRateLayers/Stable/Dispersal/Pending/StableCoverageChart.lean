import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartCoveredCases
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmall
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxRoomGerm
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableClockSector
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableCoverageAssembly
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableExtractDomain
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-! # Coverage of the stable raw jet on every request -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/- Proof sketch. COVER-2 (fit form): take the fixed box `B := the stable chart box of
`stablePlanRoom` (StablePlan.lean)` (open, contains the germ) and the same `w`. A room `O` with
`O.larger ⊆ B` that fits `R₀` (`OrdinaryRoomFits` of the core from `PacketRequest.empty O` to `R₀`
with its ordinary domain requirements cleared; only the `NewLabel` clause is read) lies in
`stablePlanRoom … P.working`: `O.larger` is convex (`OrdinaryRoom.larger_convex`), contains the
germ, lies in `B`, and its closure lies in the coefficient domain of every terminal label and use of
`P.working` (each is a label or use of `R₀`, a main child of one of its transitions below its
budget, or a background child at the zero prefix: the two branches of the third case of
`PacketRequest.NewLabel`), so it lies in each connected component that `leafComponentRoom`
intersects (`IsPreconnected.subset_connectedComponentIn`). Below, "rooms in `U`" reads "rooms in
`O.larger`", which lies in that plan room.
As `layerJet_coverage_chart` (OneRateLayers/Pending/LayerCoverageChart.lean), for
the stable jet. Given `R₀`, let
`P := (buildInitialSourcePlan (stableCore X C hC A word) R₀).toPlannedPacketRequest`,
`U := stablePlanRoom X C hC A word P.working` (`isOpen_stablePlanRoom`, `germ_mem_stablePlanRoom`),
`w := (stableRequestPlan X C hC A word R₀).working.minimumSideWeight`;
Given a request `R'` inside `R₀` and a controlled family `Tf` of chart-room tests of `R'` (rooms in
`U`, side weights at least `w`), put `M := Tf.commonBound`, `p := max Tf.bufferBound
Tf.polylogBound`,
`ε := Tf.geometry_error` (`geometry_bound`, `buffer_bound`, `polylog_bound`,
`geometry_error_bound`):
every member satisfies the geometry controls at which the threshold below is built. The threshold is
that of
`stableJet_coverage` (Stable/Dispersal/StableDispersal.lean) at `R₀`, from `stable_clock_sector`,
`stable_presentation_coverage` and `stableRawJet_coverage`. Re-run them for each member `T :=
Tf.test i`: (i) ordinary values in `U` from the room premise in
place of `fitPlanRoom_inside`; (ii) the side weight from `w ≤ T.geometry.sideWeight` and
`stableRequestPlan_sideWeight` at `R₀`; (iii) the covered labels and uses are those of `R'`, hence
of
`P.working`, whose terminal coefficient domains `leafComponentRoom … P.working` intersects. The
derivative premise is not used. Uniformity: `U`, `w` depend on `R₀` only (04-calculus.tex:46–50).
Source: 04-calculus.tex:46–50,90–158; 07-regular.tex:62–136,433–509. -/

/-- A test of a request, read as a test of the request with ordinary room `O` and side-weight
floor `v`, when the ordinary values of its rooms lie in `O.larger` and its side weight reaches `v`. -/
private def chartRetarget {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (O : OrdinaryRoom n b) (v : ℝ) (hv : 0 < v) (hsw : v ≤ T.geometry.sideWeight)
    (hO : ∀ (sign : Bool) (j : Fin m) (z : ℂ), z ∈ (T.geometry.room sign j).domain →
      z ∈ T.ordinary.domain ∧ T.ordinary.value z ∈ O.larger) :
    PacketTest F n b { R with ordinary := O, minimumSideWeight := v, minimumSideWeight_positive := hv } where
  path := T.path
  ordinary := T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := hsw
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := fun sign j z hz _ => hO sign j z hz
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

/-- The ordinary room `O` of a request `R`, inside the box, lies in the connected terminal
coefficient room of every request whose labels and domain uses are among those of `R`: each such
terminal label or use is a new label of the empty request with room `O`, so the fit gives the
closure of `O.larger` in its coefficient domain. -/
private theorem chartFit_leaf (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    {R : PacketRequest m n k b} (O : OrdinaryRoom n b)
    (hO : O.larger ⊆ stableBoxRoom B (stableChartData A))
    (hfit : OrdinaryRoomFits (stableCore X C hC A word) (PacketRequest.empty O)
      { R with ordinaryDomainRequirements := [] })
    (R' : PacketRequest m n k b) (hl : R'.labels ⊆ R.labels)
    (hu : ∀ u ∈ R'.domainUses, u ∈ R.domainUses) :
    O.larger ⊆ leafComponentRoom (stableJet X C hC A word).toPacketAtlas R'
      (stableBoxRoom B (stableChartData A)) := by
  have hpc : IsPreconnected O.larger := O.larger_convex.isPreconnected
  have hgerm : (fun j => (b j : ℂ)) ∈ O.larger := O.closure_inside (subset_closure O.contains_germ)
  have hcl : ∀ (sign : Bool) (α : PacketLabel m) (h : α.1 = Fin.last m),
      PacketRequest.NewLabel (stableCore X C hC A word) (PacketRequest.empty O)
        { R with ordinaryDomainRequirements := [] } sign α →
      O.larger ⊆ ((stableCore X C hC A word).coefficient sign (α.terminalExponent h)).domain :=
    fun sign α h hn => (subset_closure).trans (hfit.1 sign α h hn)
  unfold leafComponentRoom
  refine Set.subset_inter (Set.subset_iInter₂ fun u hu' => ?_) (Set.subset_iInter₂ fun l hl' => ?_)
  · by_cases h : u.label.1 = Fin.last m
    · rw [dif_pos h]
      refine hpc.subset_connectedComponentIn hgerm (Set.subset_inter ?_ hO)
      exact hcl u.sign u.label h (Or.inr (Or.inl ⟨u, hu u hu', by simp [PacketRequest.empty], rfl, rfl⟩))
    · rw [dif_neg h]
      exact Set.subset_univ _
  · by_cases h : l.2.1 = Fin.last m
    · rw [dif_pos h]
      refine hpc.subset_connectedComponentIn hgerm (Set.subset_inter ?_ hO)
      exact hcl l.1 l.2 h (Or.inl ⟨hl hl', by simp [PacketRequest.empty]⟩)
    · rw [dif_neg h]
      exact Set.subset_univ _

/-- The stable presentation argument on a family of chart-room tests of one request `W` whose
ordinary rooms lie in the box and whose side weights reach the stable plan's floor. -/
private theorem stablePresentation_chartFamily (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (W : PacketRequest m n k b)
    (hW : stablePlanSideWeight A + stablePresentationSideWeight A ≤ W.minimumSideWeight)
    (hO : ∀ (T : PacketTest F n b W) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ stableBoxRoom B (stableChartData A))
    (M : ℝ) (p : ℕ) (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W, ChartTestRooms (stableChartExtension A) T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ (sign : Bool) (j : Fin m) (z : ℂ), (stableLeadNode A).val < j.val →
          z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          T.input z ∈ (stablePresentation X C word (stableChartData A) 0 0).extractDomain j.val := by
  have hball : Metric.ball (complexify b) (2 * stableChartRadius A) ⊆
      (stableBaseChartData A).ordinaryDomain :=
    (Metric.ball_subset_ball (by linarith [stableChartRadius_pos A])).trans (ball_stableChartRadius A)
  obtain ⟨K₀, hK₀⟩ := StableChartData.exists_restrict_clock_bound (stableBaseChartData A)
    (stableChartRadius_pos A) hball
  obtain ⟨K₁, hK₁⟩ := exists_stableFactor_restrict_bound (stableBaseChartData A)
    (stableChartRadius_pos A) hball
  have hop : ∀ (T : PacketTest F n b W) (z : ℂ),
      complexOrdinaryPart (T.input z) = T.ordinary.value z := fun T z => by
    funext l
    simp [complexOrdinaryPart, PacketTest.input]
  have hK₀' : ∀ w ∈ (stableChartData A).ordinaryDomain,
      ‖(stableChartData A).clock.value w‖ ≤ max K₀ 0 := fun w hw => (hK₀ w hw).trans (le_max_left _ _)
  have hδ : 0 < 1 / (4 * (1 + ∑ l, |stableRatioCoeff A l| + max K₀ 0)) := by
    positivity
  obtain ⟨H, hHc, hH⟩ := presentation_argument_small (stablePresentation X C word (stableChartData A) 0 0)
    W K₁ (fun T sign j z hz t => hK₁ _ (hO T sign j z hz).1 t)
    (fun t h => ((le_stablePresentationSideWeight A t h).trans
      (le_add_of_nonneg_left (stablePlanSideWeight_nonneg A))).trans hW)
    M p ε hδ
  refine ⟨H, hHc, fun T hT hM hb hp hε sign j z _ hz hR => ?_⟩
  refine stablePresentation_mem_extractDomain X C word (stableChartData A) j.val (K₀ := max K₀ 0) ?_ ?_
    (fun t ht => hH T hT hM hb hp hε sign j z hz hR t ht)
  · rw [hop]
    exact hO T sign j z hz
  · rw [hop]
    exact hK₀' _ (hO T sign j z hz).1

/-- The stable raw jet covers the chart-room test `T` of a request `R`, with a threshold built from
the sector and presentation thresholds of the test's family, when the labels and domain uses of `R`
have their leaf components containing the test's ordinary values. -/
private theorem stableRawJet_chartTest_covered (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (E : FlagChartExtension D) (Y : StableChartData A E) (hsm : StablePrefixSmooth X C word Y)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) {Hs Hp : RateThreshold m}
    (hord : ∀ (sign : Bool) (j : Fin m) (z : ℂ), z ∈ (T.geometry.room sign j).domain →
      T.ordinary.value z ∈ stableBoxRoom B Y ∩
        leafComponentRoom (stableRawJet X C hC A word E Y hsm).toPacketAtlas R (stableBoxRoom B Y))
    (hsec : ∀ (sign : Bool) (j : Fin m) (z : ℂ), j.val ≤ (stableLeadNode A).val →
      z ∈ (T.geometry.room sign j).domain → Hs.Ready T.path z.re →
      flagComplexClock E (A.clockExpression 0) Y.clock (T.input z) ∈
        clockSector Φ.sectorThreshold Φ.sectorSlope)
    (hpre : ∀ (sign : Bool) (j : Fin m) (z : ℂ), (stableLeadNode A).val < j.val →
      z ∈ (T.geometry.room sign j).domain → Hp.Ready T.path z.re →
      T.input z ∈ (stablePresentation X C word Y 0 0).extractDomain j.val) :
    ChartCovered (stableRawJet X C hC A word E Y hsm) T ⟨Hs.comparisons ++ Hp.comparisons⟩ := by
  apply ChartCovered.of_requests
  · intro sign j α z _ hz hwin _
    have hready := hwin.2
    have hroom := hord sign j z hz
    have hinputOrd : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
      funext i
      simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
    have hboxSmall : stableBoundedPointAt Y (T.ordinary.value z) ∈
        stableBoundedBox S (B.inputRadius - stableBoxMargin B A)
          (B.parameterRadius - stableBoxMargin B A) := hroom.1.2
    have hmarg : 0 ≤ stableBoxMargin B A := le_max_left _ _
    have hbox : stableBoundedPointAt Y (T.ordinary.value z) ∈
        stableBoundedBox S B.inputRadius B.parameterRadius := by
      change ‖(stableBoundedPointAt Y (T.ordinary.value z)).1‖ <
          B.inputRadius - stableBoxMargin B A ∧
        ‖(stableBoundedPointAt Y (T.ordinary.value z)).2 - complexify S.parameterCenter‖ <
          B.parameterRadius - stableBoxMargin B A at hboxSmall
      change ‖(stableBoundedPointAt Y (T.ordinary.value z)).1‖ < B.inputRadius ∧
        ‖(stableBoundedPointAt Y (T.ordinary.value z)).2 - complexify S.parameterCenter‖ <
          B.parameterRadius
      exact ⟨by linarith, by linarith⟩
    have hboxWide : stableBoundedPointAt Y (T.ordinary.value z) ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) := by
      change ‖(stableBoundedPointAt Y (T.ordinary.value z)).1‖ < B.inputRadius ∧
        ‖(stableBoundedPointAt Y (T.ordinary.value z)).2 - complexify S.parameterCenter‖ <
          B.parameterRadius at hbox
      change ‖(stableBoundedPointAt Y (T.ordinary.value z)).1‖ < 3 / 2 * B.inputRadius ∧
        ‖(stableBoundedPointAt Y (T.ordinary.value z)).2 - complexify S.parameterCenter‖ <
          3 / 2 * B.parameterRadius
      exact ⟨by linarith [B.input_positive], by linarith [B.parameter_positive]⟩
    have hordinary : complexOrdinaryPart (T.input z) ∈ Y.ordinaryDomain := by
      have h := hroom.1.1
      change T.ordinary.value z ∈ Y.ordinaryDomain at h
      simpa only [hinputOrd] using h
    have hboxInput : (Y.point (T.input z)).2 ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) := by
      simpa only [StableChartData.point, stableBoundedPointAt, hinputOrd] using hboxWide
    have hcentralCover (hlead : j.val ≤ (stableLeadNode A).val) :
        ∃ r, (stableCentral Φ Y word).tag r = flagBandLift T.path j ∧
          T.input z ∈ (stableCentral Φ Y word).domain r := by
      have hreadyS : Hs.Ready T.path z.re := by
        intro e he
        apply hready e
        change e ∈ Hs.comparisons ++ Hp.comparisons
        exact List.mem_append.mpr (Or.inl he)
      have hclock := hsec sign j z hlead hz hreadyS
      have hpass : Y.point (T.input z) ∈ stableCentralPassageDomain Φ := by
        change (Y.point (T.input z)).1 ∈ clockSector Φ.sectorThreshold Φ.sectorSlope ∧
          (Y.point (T.input z)).2 ∈
            stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius)
        exact ⟨hclock, hboxInput⟩
      have hcentralDomain : T.input z ∈ stableCentralDomain Φ Y := by
        change complexOrdinaryPart (T.input z) ∈ Y.ordinaryDomain ∧
          Y.point (T.input z) ∈ stableCentralPassageDomain Φ
        exact ⟨hordinary, hpass⟩
      refine ⟨flagBandLift T.path j, ?_, ?_⟩
      · simp [stableCentral, ExactZeroCharts.holomorphicLiftedFunction]
      · simpa [stableCentral, ExactZeroCharts.holomorphicLiftedFunction] using hcentralDomain
    have hnotLast : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m :=
      Fin.ne_of_lt (Fin.castSucc_lt_last j)
    by_cases hroot : (⟨j.castSucc, α⟩ : PacketLabel m).1 = 0
    · have hj0 : j.val = 0 := by
        have hv := congrArg Fin.val hroot
        simpa using hv
      have hraw : (stableRawJet X C hC A word E Y hsm).raw sign ⟨j.castSucc, α⟩ =
          stableCentral Φ Y word := by
        change stableRaw Φ Y word (stableTree X C A word)
          (stablePrefixRaw X C hC A word E Y hsm) sign ⟨j.castSucc, α⟩ = _
        simp only [stableRaw, if_pos hroot]
      rw [hraw]
      exact hcentralCover (by rw [hj0]; exact Nat.zero_le _)
    · by_cases habs : labelAbsent (stableTree X C A word) sign ⟨j.castSucc, α⟩
      · have hraw : (stableRawJet X C hC A word E Y hsm).raw sign ⟨j.castSucc, α⟩ =
            zeroLifted (FlagLift F) (n + k) := by
          change stableRaw Φ Y word (stableTree X C A word)
            (stablePrefixRaw X C hC A word E Y hsm) sign ⟨j.castSucc, α⟩ = _
          simp only [stableRaw, if_neg hroot, if_pos habs]
        rw [hraw]
        refine ⟨flagBandLift T.path j, ?_, ?_⟩ <;>
          simp [zeroLifted, ExactZeroCharts.holomorphicLiftedFunction]
      · have hraw : (stableRawJet X C hC A word E Y hsm).raw sign ⟨j.castSucc, α⟩ =
            stablePrefixRaw X C hC A word E Y hsm sign ⟨j.castSucc, α⟩ := by
          change stableRaw Φ Y word (stableTree X C A word)
            (stablePrefixRaw X C hC A word E Y hsm) sign ⟨j.castSucc, α⟩ = _
          simp only [stableRaw, if_neg hroot, if_neg habs, dif_neg hnotLast]
        by_cases hlead : j.val ≤ (stableLeadNode A).val
        · have hprelead : (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤
              (stableLeadNode A).val := by simpa using hlead
          have hprefix : stablePrefixRaw X C hC A word E Y hsm sign ⟨j.castSucc, α⟩ =
              stableCentral Φ Y word := by
            unfold stablePrefixRaw
            rw [dif_pos hprelead]
          rw [hraw, hprefix]
          exact hcentralCover hlead
        · have hlate : (stableLeadNode A).val < j.val := by omega
          have hprelead : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤
              (stableLeadNode A).val := by simpa using hlead
          have hreadyP : Hp.Ready T.path z.re := by
            intro e he
            apply hready e
            change e ∈ Hs.comparisons ++ Hp.comparisons
            exact List.mem_append.mpr (Or.inr he)
          have hextract := hpre sign j z hlate hz hreadyP
          have hprefixDomain : T.input z ∈ stablePrefixDomain X C word Y j.val := by
            unfold stablePrefixDomain
            constructor
            · exact hextract
            · simpa only [Set.mem_setOf_eq, hinputOrd] using hbox
          rw [hraw]
          rw [stablePrefixRaw]
          rw [dif_neg hprelead]
          exact ⟨flagBandLift T.path j, rfl, hprefixDomain⟩
  · intro u hu hterm z hz hwin _ _ _
    have hready := hwin.2
    have hroom := (hord u.sign u.owner z hz).2
    have hcoefComponent : T.ordinary.value z ∈
        connectedComponentIn
          (((stableRawJet X C hC A word E Y hsm).toPacketAtlas.coefficient u.sign
            (leafExponent u.label hterm)).domain ∩ stableBoxRoom B Y)
          (fun j => (b j : ℂ)) := by
      unfold leafComponentRoom at hroom
      have hroom1 := hroom.1
      rw [Set.mem_iInter₂] at hroom1
      have hu' := hroom1 u hu
      rw [dif_pos hterm] at hu'
      exact hu'
    have hcoefDomain : T.ordinary.value z ∈
        ((stableRawJet X C hC A word E Y hsm).toPacketAtlas.coefficient u.sign
          (leafExponent u.label hterm)).domain :=
      (connectedComponentIn_subset _ _ hcoefComponent).1
    have hinputOrd : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
      funext i
      simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
    have hlastNeZero : (Fin.last m : Fin (m + 1)) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      have hm := stableMap_nodes_pos A
      simp at hv
      omega
    have hroot : u.label.1 ≠ 0 := by
      rw [hterm]
      exact hlastNeZero
    by_cases habs : labelAbsent (stableTree X C A word) u.sign u.label
    · have hraw : (stableRawJet X C hC A word E Y hsm).raw u.sign u.label =
          zeroLifted (FlagLift F) (n + k) := by
        change stableRaw Φ Y word (stableTree X C A word)
          (stablePrefixRaw X C hC A word E Y hsm) u.sign u.label = _
        simp [stableRaw, hroot, habs]
      rw [hraw]
      refine ⟨some T.path, ?_, ?_⟩ <;>
        simp [zeroLifted, ExactZeroCharts.holomorphicLiftedFunction]
    · have hraw : (stableRawJet X C hC A word E Y hsm).raw u.sign u.label =
          ordinaryCoefficientLift
            ((stableRawJet X C hC A word E Y hsm).toPacketAtlas.coefficient u.sign
              (leafExponent u.label hterm)) (FlagLift F) := by
        change stableRaw Φ Y word (stableTree X C A word)
          (stablePrefixRaw X C hC A word E Y hsm) u.sign u.label = _
        simp only [stableRaw, if_neg hroot, if_neg habs, dif_pos hterm]
        rfl
      have hinputDomain : T.input z ∈
          {x | complexOrdinaryPart x ∈
            ((stableRawJet X C hC A word E Y hsm).toPacketAtlas.coefficient u.sign
              (leafExponent u.label hterm)).domain} := by
        simp only [Set.mem_setOf_eq, hinputOrd]
        exact hcoefDomain
      rw [hraw]
      refine ⟨some T.path, ?_, ?_⟩
      · simp [ordinaryCoefficientLift, ExactZeroCharts.holomorphicLiftedFunction]
      · simpa [ordinaryCoefficientLift, ExactZeroCharts.holomorphicLiftedFunction] using hinputDomain

/-- The stable raw jet covers the far rooms of the controlled families of chart-room tests of every
request inside a given one, with rooms in the plan room of that request and side weight at least its
plan's.
Source: `04-calculus.tex:46–50,90–158`; `07-regular.tex:62–136,433–509`. -/
theorem stableJet_coverage_chart (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    ChartCoverageAll (stableJet X C hC A word) (stableMap_nodes_pos A) := by
  refine ⟨stableBoxRoom B (stableChartData A), isOpen_stableBoxRoom B _,
    germ_mem_stableBoxRoom B hC _, 0, fun R => ⟨(stableRequestPlan X C hC A word R).working.minimumSideWeight, ?_⟩⟩
  intro O hOin hfit R' hl hu _ _ ι Tf hrooms hpos hw
  have hwpos : 0 < (stableRequestPlan X C hC A word R).working.minimumSideWeight :=
    (stableRequestPlan X C hC A word R).working.minimumSideWeight_positive
  have hside : stablePlanSideWeight A + stablePresentationSideWeight A ≤
      (stableRequestPlan X C hC A word R).working.minimumSideWeight :=
    stableRequestPlan_sideWeight X C hC A word R
  let W : PacketRequest m n k b := { R' with ordinary := O, minimumSideWeight := (stableRequestPlan X C hC A word R).working.minimumSideWeight, minimumSideWeight_positive := hwpos }
  have hWO : ∀ (T : PacketTest F n b W) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ stableBoxRoom B (stableChartData A) :=
    fun T sign j z hz => hOin (T.room_ordinary_range hz).2
  have hball : Metric.ball (complexify b) (2 * stableChartRadius A) ⊆
      (stableBaseChartData A).ordinaryDomain :=
    (Metric.ball_subset_ball (by linarith [stableChartRadius_pos A])).trans (ball_stableChartRadius A)
  obtain ⟨K₀, hK₀⟩ := StableChartData.exists_restrict_clock_bound (stableBaseChartData A)
    (stableChartRadius_pos A) hball
  have hsideW : stablePlanSideWeight A ≤ W.minimumSideWeight :=
    (le_add_of_nonneg_right (stablePresentationSideWeight_nonneg A)).trans hside
  obtain ⟨Hs, hHsC, hHs⟩ := stableClock_sector Φ A (stableChartExtension A) (stableChartData A) W hsideW K₀
    (fun T sign j z hz => hK₀ _ (hWO T sign j z hz).1)
    (Tf.commonBound) (max Tf.bufferBound Tf.polylogBound) Tf.geometry_error
  obtain ⟨Hp, hHpC, hHp⟩ := stablePresentation_chartFamily X C hC A word W hside
    (fun T sign j z hz => hWO T sign j z hz)
    (Tf.commonBound) (max Tf.bufferBound Tf.polylogBound) Tf.geometry_error
  let hT : ∀ i, PacketTest F n b W := fun i =>
    chartRetarget (Tf.test i) O _ hwpos (hw i) (fun sign j z hz => hpos i sign j hz)
  have hmemO : ∀ i (sign : Bool) (j : Fin m) (z : ℂ), z ∈ ((Tf.test i).geometry.room sign j).domain →
      (Tf.test i).ordinary.value z ∈ O.larger := fun i sign j z hz => (hpos i sign j hz).2
  have hleaf := chartFit_leaf X C hC A word O hOin hfit R' hl hu
  refine ⟨⟨Hs.comparisons ++ Hp.comparisons⟩, ?_, fun i => ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHsC e he
    · exact hHpC e he
  · refine stableRawJet_chartTest_covered X C hC A word (stableChartExtension A) (stableChartData A)
      (stablePrefixSmooth_chartData X C word A) (Tf.test i)
      (fun sign j z hz => ⟨hOin (hmemO i sign j z hz), hleaf (hmemO i sign j z hz)⟩)
      (fun sign j z hl hz hr => hHs (hT i).errorFromStart (hrooms i) (Tf.geometry_bound i)
        (le_max_of_le_left (Tf.buffer_bound i)) (le_max_of_le_right (Tf.polylog_bound i))
        (Tf.errorFromStart_error_le i) sign j z hl hz hr)
      (fun sign j z hl hz hr => hHp (hT i).errorFromStart (hrooms i) (Tf.geometry_bound i)
        (le_max_of_le_left (Tf.buffer_bound i)) (le_max_of_le_right (Tf.polylog_bound i))
        (Tf.errorFromStart_error_le i) sign j z hl hz hr)

end Hilbert16.OneRateLayers
