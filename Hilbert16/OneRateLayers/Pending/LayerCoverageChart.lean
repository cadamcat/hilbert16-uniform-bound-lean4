import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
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
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartCoveredCases
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPrefixRaw
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerBoxRoomGerm
import Hilbert16.OneRateLayers.Pending.LayerBoxRoomOpen
import Hilbert16.OneRateLayers.Pending.LayerClockSector
import Hilbert16.OneRateLayers.Pending.LayerExtractDomain
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.PrefixDomainOpen
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmall
import Hilbert16.OneRateLayers.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Pending.RestrictFactorBound
import Hilbert16.Retest.FormalArray
/-! # Coverage of the layer raw jet on every request -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem layerCovered_input {W : PacketRequest m n k b} (T : PacketTest F n b W) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext j
  simp [complexOrdinaryPart, PacketTest.input]

private theorem layerCovered_last_ne_zero {m : ℕ} (hm : 0 < m) : Fin.last m ≠ 0 := by
  intro h
  have hval := congr_arg Fin.val h
  simp only [Fin.val_last, Fin.val_zero] at hval
  omega

private theorem layerCovered_boxed_mono {a i p a' i' p' : ℝ} (ha : a ≤ a') (hi : i ≤ i')
    (hp : p ≤ p') {w : LayerBoundedPoint S} (hw : w ∈ layerBoundedBox S a i p) :
    w ∈ layerBoundedBox S a' i' p' :=
  ⟨hw.1.trans_le ha, hw.2.1.trans_le ha, hw.2.2.1.trans_le hi, hw.2.2.2.trans_le hp⟩

/-- The side weight floor of the chart families of a layer jet: at least one, and at least the
plan and presentation side weights. -/
private def layerFamilyWeight {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) : ℝ :=
  max 1 (layerPlanSideWeight A + layerPresentationSideWeight A)

private theorem layerFamilyWeight_pos {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) : 0 < layerFamilyWeight A :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

/-- The request `Q` with ordinary room `O` and minimal side weight `w`; everything else is kept. -/
private def layerFamilyRequest (Q : PacketRequest m n k b) (O : OrdinaryRoom n b) (w : ℝ)
    (hw : 0 < w) : PacketRequest m n k b :=
  { Q with ordinary := O, minimumSideWeight := w, minimumSideWeight_positive := hw }

/-- A test of `Q` whose ordinary values lie in `O` and whose side weight is at least `w`, viewed as
a test of `layerFamilyRequest Q O w hw`. Its geometry and path are those of the original test. -/
private def layerFamilyTest {Q : PacketRequest m n k b} (O : OrdinaryRoom n b) (w : ℝ) (hw : 0 < w)
    (T : PacketTest F n b Q) (hsw : w ≤ T.geometry.sideWeight)
    (hr : ∀ (sign : Bool) (j : Fin m) (z : ℂ), z ∈ (T.geometry.room sign j).domain →
      z ∈ T.ordinary.domain ∧ T.ordinary.value z ∈ O.larger) :
    PacketTest F n b (layerFamilyRequest Q O w hw) :=
  { path := T.path
    ordinary := T.ordinary
    workingAnchor := T.workingAnchor
    working_anchor_after_tuning := T.working_anchor_after_tuning
    geometry := T.geometry
    geometry_order := T.geometry_order
    side_weight_guard := hsw
    join_epsilon_guard := T.join_epsilon_guard
    full_ordinary_range := fun sign j z hz _ => hr sign j z hz
    backstep_room := T.backstep_room
    path_backstep := T.path_backstep
    geometry_backstep := T.geometry_backstep }

/-- The layer raw jet covers one chart-room test, given its sector and presentation estimates on
the far rooms, its ordinary values in the layer box, and the terminal coefficient domains of its
domain uses. The labels of the test play no role. -/
private theorem layerRawJet_covers_test (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (E : FlagChartExtension D) (Y : LayerChartData A E) (hsm : LayerPrefixSmooth X C word Y)
    {Q : PacketRequest m n k b} (T : PacketTest F n b Q) (Hs Hp : RateThreshold m)
    (hbox : ∀ (sign : Bool) (j : Fin m) (z : ℂ), z ∈ (T.geometry.room sign j).domain →
      T.ordinary.value z ∈ layerBoxRoom B Y)
    (hsT : ∀ (sign : Bool) (j : Fin m) (z : ℂ), j.val ≤ (layerLeadNode A).val →
      z ∈ (T.geometry.room sign j).domain → Hs.Ready T.path z.re →
      flagComplexClock E (A.clockExpression 0) Y.clock (T.input z) ∈
        clockSector Φ.sectorThreshold Φ.sectorSlope)
    (hpT : ∀ (sign : Bool) (j : Fin m) (z : ℂ), (layerLeadNode A).val < j.val →
      z ∈ (T.geometry.room sign j).domain → Hp.Ready T.path z.re →
      T.input z ∈ (layerPresentation X C word Y 0 0).extractDomain j.val)
    (huse : ∀ u ∈ Q.domainUses, ∀ h : u.label.1 = Fin.last m, ∀ z : ℂ,
      z ∈ (T.geometry.room u.sign u.owner).domain →
      complexOrdinaryPart (T.input z) ∈
        ((layerRawJet X C hC A word E Y hsm).coefficient u.sign (leafExponent u.label h)).domain) :
    ChartCovered (layerRawJet X C hC A word E Y hsm) T ⟨Hs.comparisons ++ Hp.comparisons⟩ := by
  have hReady_s : ∀ {u : ℝ}, (⟨Hs.comparisons ++ Hp.comparisons⟩ : RateThreshold m).Ready T.path u →
      Hs.Ready T.path u :=
    fun {u} hR e he => hR e (List.mem_append_left _ he)
  have hReady_p : ∀ {u : ℝ}, (⟨Hs.comparisons ++ Hp.comparisons⟩ : RateThreshold m).Ready T.path u →
      Hp.Ready T.path u :=
    fun {u} hR e he => hR e (List.mem_append_right _ he)
  apply ChartCovered.of_requests
  · intro sign j α z _ hz hwin _
    have hR := hwin.2
    have hop := layerCovered_input T z
    have hord_box := hbox sign j z hz
    have hord_ord : T.ordinary.value z ∈ Y.ordinaryDomain := hord_box.1
    have hord_bp : layerBoundedPointAt Y (T.ordinary.value z) ∈
        layerBoundedBox S (B.amplitude - layerBoxMargin B A)
          (B.inputRadius - layerBoxMargin B A) (B.parameterRadius - layerBoxMargin B A) := hord_box.2
    have hmargin : 0 ≤ layerBoxMargin B A := le_max_left 0 _
    have hbp_single : layerBoundedPointAt Y (T.ordinary.value z) ∈
        layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius :=
      layerCovered_boxed_mono (sub_le_self _ hmargin) (sub_le_self _ hmargin)
        (sub_le_self _ hmargin) hord_bp
    have hbp_double : layerBoundedPointAt Y (T.ordinary.value z) ∈
        layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) :=
      layerCovered_boxed_mono
        ((sub_le_self _ hmargin).trans (by linarith [B.amplitude_positive]))
        ((sub_le_self _ hmargin).trans (by linarith [B.input_positive]))
        ((sub_le_self _ hmargin).trans (by linarith [B.parameter_positive]))
        hord_bp
    have hj_ne_last : (j.castSucc : Fin (m + 1)) ≠ Fin.last m :=
      ne_of_lt (Fin.castSucc_lt_last j)
    have hraw : (layerRawJet X C hC A word E Y hsm).raw sign ⟨j.castSucc, α⟩ =
        layerRaw Φ Y word (layerTree X C A word) (layerPrefixRaw X C hC A word E Y hsm)
          sign ⟨j.castSucc, α⟩ := rfl
    rw [hraw]
    unfold layerRaw
    by_cases hj0 : (j.castSucc : Fin (m + 1)) = 0
    · have hj0' : (⟨j.castSucc, α⟩ : PacketLabel m).1 = 0 := hj0
      rw [if_pos hj0']
      refine ⟨flagBandLift T.path j, rfl, ?_⟩
      have hjval0 : j.val = 0 := by
        have := congr_arg Fin.val hj0
        exact this
      have hjle : j.val ≤ (layerLeadNode A).val := by
        rw [hjval0]
        exact Nat.zero_le _
      refine ⟨by rw [hop]; exact hord_ord, ?_⟩
      refine ⟨hsT sign j z hjle hz (hReady_s hR), ?_⟩
      change (layerComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart (T.input z)))).2 ∈ _
      change layerBoundedPointAt Y (complexOrdinaryPart (T.input z)) ∈ _
      rw [hop]
      exact hbp_double
    · have hj0' : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := hj0
      rw [if_neg hj0']
      by_cases habs : labelAbsent (layerTree X C A word) sign ⟨j.castSucc, α⟩
      · rw [if_pos habs]
        exact ⟨flagBandLift T.path j, rfl, trivial⟩
      · rw [if_neg habs]
        have hj_ne_last' : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := hj_ne_last
        rw [dif_neg hj_ne_last']
        by_cases hle : (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ (layerLeadNode A).val
        · have heq : layerPrefixRaw X C hC A word E Y hsm sign ⟨j.castSucc, α⟩ =
              layerCentral Φ Y word := by
            unfold layerPrefixRaw
            exact dif_pos hle
          rw [heq]
          refine ⟨flagBandLift T.path j, rfl, ?_⟩
          have hle' : j.val ≤ (layerLeadNode A).val := hle
          refine ⟨by rw [hop]; exact hord_ord, ?_⟩
          refine ⟨hsT sign j z hle' hz (hReady_s hR), ?_⟩
          change (layerComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart (T.input z)))).2 ∈ _
          change layerBoundedPointAt Y (complexOrdinaryPart (T.input z)) ∈ _
          rw [hop]
          exact hbp_double
        · have heq : layerPrefixRaw X C hC A word E Y hsm sign ⟨j.castSucc, α⟩ =
              { Representative := FlagLift F
                tag := id
                domain := fun _ => layerPrefixDomain X C word Y (⟨j.castSucc, α⟩ : PacketLabel m).1.val
                domain_open := fun _ => isOpen_layerPrefixDomain X C word Y (⟨j.castSucc, α⟩ : PacketLabel m).1.val
                value := fun _ => layerPrefixValue X C word Y (⟨j.castSucc, α⟩ : PacketLabel m).1.val
                  (Nat.lt_succ_iff.mp (⟨j.castSucc, α⟩ : PacketLabel m).1.isLt) (⟨j.castSucc, α⟩ : PacketLabel m).2
                smooth := fun _ => (hsm (⟨j.castSucc, α⟩ : PacketLabel m).1.val _ (⟨j.castSucc, α⟩ : PacketLabel m).2 (by omega)).of_le le_top
                overlap := fun _ _ _ _ _ => rfl } := by
            unfold layerPrefixRaw
            exact dif_neg hle
          rw [heq]
          refine ⟨flagBandLift T.path j, rfl, ?_⟩
          dsimp only
          have hlt : (layerLeadNode A).val < j.val := not_le.mp hle
          refine ⟨hpT sign j z hlt hz (hReady_p hR), ?_⟩
          change layerBoundedPointAt Y (complexOrdinaryPart (T.input z)) ∈
            layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius
          rw [hop]
          exact hbp_single
  · intro u hu hlast z hz hwin _ _ _
    have hR := hwin.2
    have hraw : (layerRawJet X C hC A word E Y hsm).raw u.sign u.label =
        layerRaw Φ Y word (layerTree X C A word) (layerPrefixRaw X C hC A word E Y hsm)
          u.sign u.label := rfl
    rw [hraw]
    unfold layerRaw
    have hlast_ne_0 : (u.label.1 : Fin (m + 1)) ≠ 0 := by
      rw [hlast]
      exact layerCovered_last_ne_zero (layerMap_nodes_pos A)
    rw [if_neg hlast_ne_0]
    by_cases habs : labelAbsent (layerTree X C A word) u.sign u.label
    · rw [if_pos habs]
      exact ⟨some T.path, rfl, trivial⟩
    · rw [if_neg habs]
      rw [dif_pos hlast]
      refine ⟨some T.path, rfl, ?_⟩
      have heq : (ordinaryCoefficientLift (k := k) (flagCoefficient (((layerTree X C A word).array u.sign).coeff
          (exponentOfCoordinates m (leafExponent u.label hlast)))) (FlagLift F)).domain (some T.path) =
          {x | complexOrdinaryPart x ∈ (flagCoefficient (((layerTree X C A word).array u.sign).coeff
            (exponentOfCoordinates m (leafExponent u.label hlast)))).domain} := rfl
      rw [heq]
      change complexOrdinaryPart (T.input z) ∈
        ((layerRawJet X C hC A word E Y hsm).coefficient u.sign (leafExponent u.label hlast)).domain
      exact huse u hu hlast z hz

/- Proof sketch. COVER-2 (fit form): take the fixed box `B := layerBoxRoom B (layerChartData A)`
(open, contains the germ) and the same `w`. A room `O` with `O.larger ⊆ B` that fits `R₀`
(`OrdinaryRoomFits` of the core from `PacketRequest.empty O` to `R₀` with its ordinary domain
requirements cleared; only the `NewLabel` clause is read) lies in `layerPlanRoom X C hC A word
P.working`: `O.larger` is convex (`OrdinaryRoom.larger_convex`), contains the germ, lies in `B`, and
its closure lies in the coefficient domain of every terminal label and use of `P.working` (each is a
label or use of `R₀`, a main child of one of its transitions below its budget, or a background child
at the zero prefix: the two branches of the third case of `PacketRequest.NewLabel`), so it lies in
each connected component that `leafComponentRoom` intersects
(`IsPreconnected.subset_connectedComponentIn`). Below, "rooms in `U`" reads "rooms in `O.larger`",
which lies in that plan room.
Given a request `R₀`, let
`P := (buildInitialSourcePlan (layerCore X C hC A word) R₀).toPlannedPacketRequest` and take
`U := layerPlanRoom X C hC A word P.working` (`isOpen_layerPlanRoom`, `germ_mem_layerPlanRoom`) and
`w := (layerRequestPlan X C hC A word R₀).working.minimumSideWeight`.
Given a request `R'` inside `R₀` and a controlled family `Tf` of chart-room tests of `R'` (rooms in
`U`, side weights at least `w`), put `M := Tf.commonBound`, `p := max Tf.bufferBound
Tf.polylogBound`,
`ε := Tf.geometry_error` (`geometry_bound`, `buffer_bound`, `polylog_bound`,
`geometry_error_bound`):
every member satisfies the geometry controls at which the threshold below is built. Take the
threshold that `layerJet_coverage` (LayerDispersal.lean) gives at `R₀`: the concatenation of those
of
`layer_clock_sector` and `layer_presentation_coverage` at `R₀`, as in `layerRawJet_coverage`
(Pending/LayerCoverageAssembly.lean). Re-run these three proofs for each member `T := Tf.test i`, in
place of a test of the plan of `R₀`. They read the test only through:
(i) the ordinary values on its rooms, which lay in `layerPlanRoom … P.working` by
`fitPlanRoom_inside` and `T.full_ordinary_range`; here they lie in `U` by the room premise
(`chartPreimage T U`);
(ii) the side weight, through `layerRequestPlan_sideWeight` and `T.side_weight_guard` (side
dominance of the leading node in `layerClock_sector`, the presentation exponents in
`presentation_argument_small`); here `w ≤ T.geometry.sideWeight` and `layerRequestPlan_sideWeight`
at `R₀`;
(iii) the labels and domain uses that are covered, now those of `R'`: they are labels and uses of
`R₀`, hence of `P.working` (`P.refines`), so their terminal coefficient domains are among those
whose
components `leafComponentRoom … P.working` intersects (the domain-use factor: `.1`,
`Set.mem_iInter₂`, `dif_pos`, `connectedComponentIn_subset`).
State the generalized sector and presentation lemmas in this file for such tests, or prove
`ChartCovered` directly by the case split of `layerRawJet_coverage`. The derivative premise is not
used. Uniformity: `U` and `w` depend on `R₀` only, the threshold on `R₀` and the family's common
controls, as the
compact box of a controlled family is fixed with its finite request (04-calculus.tex:46–50).
Source: 04-calculus.tex:46–50,90–158; 07-regular.tex:62–136,433–509. -/
/-- The layer raw jet covers the far rooms of the controlled families of chart-room tests of every
request inside a given one, with rooms in the plan room of that request and side weight at least its
plan's.
Source: `04-calculus.tex:46–50,90–158`; `07-regular.tex:62–136,433–509`. -/
theorem layerJet_coverage_chart (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    ChartCoverageAll (layerJet X C hC A word) (layerMap_nodes_pos A) := by
  unfold ChartCoverageAll
  refine ⟨layerBoxRoom B (layerChartData A), isOpen_layerBoxRoom B _,
    germ_mem_layerBoxRoom B hC _, 0, ?_⟩
  intro Q
  refine ⟨layerFamilyWeight A, ?_⟩
  intro O hOB hfit Q' _ hdom _ _ ι Tf hTR hrooms hside
  let W : PacketRequest m n k b :=
    layerFamilyRequest Q' O (layerFamilyWeight A) (layerFamilyWeight_pos A)
  have hbox : ∀ (T : PacketTest F n b W) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ layerBoxRoom B (layerChartData A) :=
    fun T sign j z hz => hOB (T.room_ordinary_range hz).2
  have hball : Metric.ball (complexify b) (2 * layerChartRadius A) ⊆
      (layerBaseChartData A).ordinaryDomain :=
    (Metric.ball_subset_ball (by linarith [layerChartRadius_pos A])).trans (ball_layerChartRadius A)
  obtain ⟨K₀, hK₀⟩ := LayerChartData.exists_restrict_clock_bound (layerBaseChartData A)
    (layerChartRadius_pos A) hball
  obtain ⟨K₁, hK₁⟩ := exists_layerFactor_restrict_bound (layerBaseChartData A)
    (layerChartRadius_pos A) hball
  have hK₀W : ∀ (T : PacketTest F n b W) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ (T.geometry.room sign j).domain →
        ‖(layerChartData A).clock.value (T.ordinary.value z)‖ ≤ K₀ :=
    fun T sign j z hz => hK₀ _ (hbox T sign j z hz).1
  have hWplan : layerPlanSideWeight A ≤ W.minimumSideWeight :=
    (le_add_of_nonneg_right (layerPresentationSideWeight_nonneg A)).trans (le_max_right _ _)
  obtain ⟨Hs, hHsc, hHs⟩ := layerClock_sector Φ A (layerChartExtension A) (layerChartData A) W
    hWplan K₀ hK₀W Tf.commonBound (max Tf.bufferBound Tf.polylogBound) Tf.geometry_error
  have hδ : 0 < 1 / (4 * (1 + ∑ l, |layerRatioCoeff A l| + max K₀ 0)) := by positivity
  obtain ⟨Hp, hHpc, hHp⟩ := presentation_argument_small
    (layerPresentation X C word (layerChartData A) 0 0) W K₁
    (fun T sign j z hz t => hK₁ _ (hbox T sign j z hz).1 t)
    (fun t h => ((le_layerPresentationSideWeight A t h).trans
      (le_add_of_nonneg_left (layerPlanSideWeight_nonneg A))).trans (le_max_right _ _))
    Tf.commonBound (max Tf.bufferBound Tf.polylogBound) Tf.geometry_error hδ
  refine ⟨⟨Hs.comparisons ++ Hp.comparisons⟩, ?_, fun i => ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact hHsc e h
    · exact hHpc e h
  · have hval : ∀ (sign : Bool) (j : Fin m) (z : ℂ), z ∈ ((Tf.test i).geometry.room sign j).domain →
        (Tf.test i).ordinary.value z ∈ O.larger :=
      fun sign j z hz => (hrooms i sign j hz).2
    let T' : PacketTest F n b W :=
      layerFamilyTest O (layerFamilyWeight A) (layerFamilyWeight_pos A) (Tf.test i) (hside i)
        (fun sign j z hz => hrooms i sign j hz)
    have hsT : ∀ (sign : Bool) (j : Fin m) (z : ℂ), j.val ≤ (layerLeadNode A).val →
        z ∈ ((Tf.test i).geometry.room sign j).domain → Hs.Ready (Tf.test i).path z.re →
        flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock
          ((Tf.test i).input z) ∈ clockSector Φ.sectorThreshold Φ.sectorSlope :=
      fun sign j z hj hz hR => hHs T'.errorFromStart (hTR i) (Tf.geometry_bound i)
        ((Tf.buffer_bound i).trans (le_max_left _ _))
        ((Tf.polylog_bound i).trans (le_max_right _ _))
        (Tf.errorFromStart_error_le i) sign j z hj hz hR
    have hK₀' : ∀ w ∈ (layerChartData A).ordinaryDomain,
        ‖(layerChartData A).clock.value w‖ ≤ max K₀ 0 :=
      fun w hw => (hK₀ w hw).trans (le_max_left _ _)
    have hpT : ∀ (sign : Bool) (j : Fin m) (z : ℂ), (layerLeadNode A).val < j.val →
        z ∈ ((Tf.test i).geometry.room sign j).domain → Hp.Ready (Tf.test i).path z.re →
        (Tf.test i).input z ∈
          (layerPresentation X C word (layerChartData A) 0 0).extractDomain j.val := by
      intro sign j z _ hz hR
      refine layerPresentation_mem_extractDomain X C word (layerChartData A) j.val
        (K₀ := max K₀ 0) ?_ ?_
        (fun t ht => hHp T'.errorFromStart (hTR i) (Tf.geometry_bound i)
          ((Tf.buffer_bound i).trans (le_max_left _ _))
          ((Tf.polylog_bound i).trans (le_max_right _ _))
          (Tf.errorFromStart_error_le i) sign j z hz hR t ht)
      · rw [layerCovered_input]
        exact hbox T' sign j z hz
      · rw [layerCovered_input]
        exact hK₀' _ (hbox T' sign j z hz).1
    have huse : ∀ u ∈ Q'.domainUses, ∀ h : u.label.1 = Fin.last m, ∀ z : ℂ,
        z ∈ ((Tf.test i).geometry.room u.sign u.owner).domain →
        complexOrdinaryPart ((Tf.test i).input z) ∈
          ((layerRawJet X C hC A word (layerChartExtension A) (layerChartData A)
            (layerPrefixSmooth_chartData X C word A)).coefficient u.sign
              (leafExponent u.label h)).domain := by
      intro u hu h z hz
      have hmem := hfit.1 u.sign u.label h
        (Or.inr (Or.inl ⟨u, hdom u hu, by simp [PacketRequest.empty], rfl, rfl⟩))
      rw [layerCovered_input]
      exact hmem (subset_closure (hval u.sign u.owner z hz))
    exact layerRawJet_covers_test X C hC A word (layerChartExtension A) (layerChartData A)
      (layerPrefixSmooth_chartData X C word A) (Tf.test i) Hs Hp
      (fun sign j z hz => hOB (hval sign j z hz)) hsT hpT huse

end Hilbert16.OneRateLayers
