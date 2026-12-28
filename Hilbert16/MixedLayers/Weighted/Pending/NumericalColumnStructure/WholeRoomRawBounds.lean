import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.CentralJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.FinalJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.WholeRoomPoleMargin
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.WholeRoomWeightedBound
import Hilbert16.MixedLayers.Weighted.Pending.WeightedJetIdentity
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.ExponentialBallJetBound
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogNormAlgebra
import Hilbert16.Retest.FormalArray
/-!
# Whole-room affine raw jet bounds for nonterminal labels on weighted chart overlays

Source: `08-mixed.tex:579–613,1138–1225,1285–1303`; `03-separation.tex:149–204`;
`04-calculus.tex:291–312,407–429`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem wholeRoom_jet_cast {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g₁ = g₂) (E : LiftedEvaluation g₁ D' input) : (h ▸ E).jet = E.jet := by
  cases h; rfl

private theorem wholeRoom_jet_zero {d : ℕ} (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w (fun _ : ComplexSpace d => (0 : ℂ)) = 0 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => funext x; rw [complexIndependentJet, ih]; simp

private theorem wholeRoom_absent_jet_zero (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {seed E' : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T}
    (hE : ChartReevaluation (X.jet array) X.nodes_pos T seed E')
    {sign : Bool} {j : Fin m} {α : Space j.val} (hl : R'.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (habs : X.LabelAbsent array sign j α) (w : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ E'.domain sign ⟨j.castSucc, α⟩) :
    (E'.raw sign ⟨j.castSucc, α⟩).jet w z = 0 := by
  let label : PacketLabel m := ⟨j.castSucc, α⟩
  have hseed : z ∈ seed.domain sign label := by rwa [← hE.domain]
  have hroot : label.1 ≠ 0 := fun h => habs.1 (congrArg Fin.val h)
  have habsent : labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign label := habs.2
  have hraw : ((X.jet array).toCore X.nodes_pos).raw sign label =
      zeroLifted (FlagLift F) (n + k) := by
    change mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
      X.prefixRaw sign label = _
    simp [mixedRaw, hroot, habsent]
  let seedZ : LiftedEvaluation (zeroLifted (FlagLift F) (n + k))
      (seed.domain sign label) T.input := hraw ▸ seed.raw sign label
  obtain ⟨W, r, _, hzW, _, hloc⟩ := seedZ.locally_represented z hseed
  have hjet := (hloc z ⟨hzW, hseed⟩).2 w
  rw [wholeRoom_jet_cast hraw] at hjet
  rw [hE.raw_jet sign label w z hseed, hjet]
  change complexIndependentJet w (fun _ => (0 : ℂ)) (T.input z) = 0
  rw [wholeRoom_jet_zero, Pi.zero_apply]

private theorem wholeRoom_scales_of_budget (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    (Ev : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    {sign : Bool} {j : Fin m} {z : ℂ} {V : ℝ} (hz : z ∈ (T.geometry.room sign j).domain)
    (hscale : ∀ l, j ≤ l → |((T.geometry.determination sign j).scale l z).re| +
      logPlusNorm ((T.geometry.determination sign j).scale l z) ≤ V) :
    (∀ l, j ≤ l → ‖flagScales X.baseExtension (T.input z) l‖ ≤ Real.exp V) ∧
    (∀ l, j ≤ l → |(flagScales X.baseExtension (T.input z) l).re| ≤ V) := by
  have hbg := chartBackground_of_evaluation (X.jet array) X.nodes_pos Ev sign j z hz
  have hin : ∀ l, flagScales X.baseExtension (T.input z) l =
      (T.geometry.determination sign j).scale l z := fun l =>
    flagScales_input_eq_scale X.extension T hz hbg l
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rw [hin l]
    have hlog : logPlusNorm ((T.geometry.determination sign j).scale l z) ≤ V := by
      linarith [hscale l hl, abs_nonneg ((T.geometry.determination sign j).scale l z).re]
    calc ‖(T.geometry.determination sign j).scale l z‖
        ≤ max 1 ‖(T.geometry.determination sign j).scale l z‖ := le_max_right _ _
      _ = Real.exp (logPlusNorm ((T.geometry.determination sign j).scale l z)) := by
          rw [logPlusNorm, Real.exp_log (by positivity)]
      _ ≤ Real.exp V := Real.exp_le_exp.mpr hlog
  · rw [hin l]
    have h0 : 0 ≤ logPlusNorm ((T.geometry.determination sign j).scale l z) := Real.log_nonneg (le_max_left 1 _)
    linarith [hscale l hl]

private theorem wholeRoom_expBall_radius {C₀ ε₀ c₀ V : ℝ} (hC₀ : 1 ≤ C₀) (hε₀ : 0 < ε₀) :
    let ε := min 1 (ε₀ / C₀ ^ (m + 1))
    let c := c₀ + ((m + 1 : ℕ) : ℝ)
    0 < ε ∧ ε ≤ 1 ∧
      ε * Real.exp (-(c * V)) ≤ ε₀ * Real.exp (-(c₀ * V)) / (C₀ * Real.exp V) ^ (m + 1) := by
  dsimp
  have hCpos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  have hdiv : 0 < ε₀ / C₀ ^ (m + 1) := div_pos hε₀ (pow_pos hCpos _)
  refine ⟨lt_min one_pos hdiv, min_le_left _ _, ?_⟩
  have hle : min 1 (ε₀ / C₀ ^ (m + 1)) ≤ ε₀ / C₀ ^ (m + 1) := min_le_right _ _
  have heq : (ε₀ / C₀ ^ (m + 1)) * Real.exp (-((c₀ + ((m + 1 : ℕ) : ℝ)) * V)) =
      ε₀ * Real.exp (-(c₀ * V)) / (C₀ * Real.exp V) ^ (m + 1) := by
    rw [show -((c₀ + ((m + 1 : ℕ) : ℝ)) * V) = -(c₀ * V) - ((m + 1 : ℕ) : ℝ) * V by ring,
      Real.exp_sub, Real.exp_nat_mul, mul_pow, div_mul_div_comm]
  exact (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans_eq heq

private theorem wholeRoom_single_rawBound (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R O : PacketRequest m n k b}
    (hO : (X.plan array R).working.Refines O) {ι : Type}
    (T : ControlledPacketTests F b O ι) (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hl : ((X.plan array R).working.frameOverlay O).RequestedMainLabel sign ⟨j.castSucc, α⟩) :
    let Tf := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
    ∃ (Kl : ℝ) (Hl : RateThreshold m), 0 ≤ Kl ∧
      (∀ e ∈ Hl.comparisons, ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1) ∧
      ∀ i z (V : ℝ), 0 ≤ V → z ∈ ((Tf.test i).geometry.room sign j).domain →
        z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → Hl.Ready (Tf.test i).path z.re →
        (∀ l, j ≤ l → |(((Tf.test i).geometry.determination sign j).scale l z).re| +
          logPlusNorm (((Tf.test i).geometry.determination sign j).scale l z) ≤ V) →
        (z ∈ ((Tf.test i).geometry.room sign j).belowSide →
          z ∉ ((Tf.test i).geometry.room sign j).fringe →
          (Tf.test i).path.enteringExceptional j ≤ V) →
        ∀ w ∈ ((X.plan array R).working.frameOverlay O).derivatives,
          logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet w z) ≤ Kl * V + Kl := by
  classical
  intro Tf
  let P := (X.plan array R).working.frameOverlay O
  let Nw := P.derivatives.sup List.length
  rcases X.label_cover array sign j α with hc | hw | hf | ha
  · have hjlead : j ≤ X.lead := by
      rcases hc with h0 | ⟨_, hle⟩
      · exact Fin.le_def.mpr (by omega)
      · exact hle
    obtain ⟨C₀, ε₀, M, hC₀, hε₀, hM, hcball⟩ := X.central_ball
    obtain ⟨hε, hε1, _⟩ := wholeRoom_expBall_radius (m := m) (c₀ := 0) (V := 0) hC₀ hε₀
    let c : ℝ := 0 + ((m + 1 : ℕ) : ℝ)
    obtain ⟨Kc, hKc, hjet⟩ :=
      exists_expBall_logJetBound (d := n + k) Nw (min 1 (ε₀ / C₀ ^ (m + 1))) M c hε hε1 hM (by positivity)
    refine ⟨Kc, ⟨[]⟩, hKc, by simp, fun i z V hV hz admitted _ hscale _ w hw => ?_⟩
    obtain ⟨hx₀, hjeq⟩ := X.central_jet_eq array (hE i) hl hc admitted
    obtain ⟨hsc, _⟩ := wholeRoom_scales_of_budget X array (E' i) hz hscale
    obtain ⟨_, _, hrad⟩ := wholeRoom_expBall_radius (m := m) (c₀ := 0) (V := V) hC₀ hε₀
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hrad
    obtain ⟨hana, hbnd⟩ := hcball j hjlead (Real.exp V) (Real.one_le_exp hV) _ hx₀ hsc
    rw [hjeq w]
    exact hjet V hV X.centralValue _ (hana.mono (Metric.ball_subset_ball hrad))
      (fun x hx => (hbnd x (Metric.ball_subset_ball hrad hx)).trans
        (le_mul_of_one_le_right hM (Real.one_le_exp (mul_nonneg (by dsimp [c]; positivity) hV))))
      w (Finset.le_sup (f := List.length) hw)
  · by_cases hν : 0 ≤ X.charge α
    · by_cases hmerom : j ≤ X.binNode
      · obtain ⟨Ka, Hm, hKa, hHm, hpm⟩ :=
          X.overlay_meromorphic_poleMargin array hO T hrooms E' j hw.2.2.1 hmerom (X.charge α) hν
        obtain ⟨Kw, hKw, hwjet⟩ :=
          X.weightedValue_logJetBound j α hν hw.2.2.1 hw.2.2.2 Nw Ka hKa
        refine ⟨Kw, Hm, hKw, hHm, fun i z V hV hz admitted hready hscale henter w hwd => ?_⟩
        obtain ⟨hx₀, hjeq⟩ := (X.weighted_jet_eq array (hE i) hl hw admitted).1 hν
        obtain ⟨hsc, hre⟩ := wholeRoom_scales_of_budget X array (E' i) hz hscale
        have hRej : |(((Tf.test i).geometry.determination sign j).scale j z).re| ≤ V := by
          have h0 : 0 ≤ logPlusNorm (((Tf.test i).geometry.determination sign j).scale j z) :=
            Real.log_nonneg (le_max_left 1 _)
          linarith [hscale j le_rfl]
        obtain ⟨hreg, hsec, delta, hδ0, hδ1, hsep, hlogδ⟩ :=
          hpm i sign z V hV hz hready hRej henter
        rw [hjeq w]
        exact hwjet _ V delta hV hδ0 hδ1 hx₀ hsc hre (fun _ => ⟨hreg, hsec, hsep⟩) hlogδ
          w (Finset.le_sup (f := List.length) hwd)
      · have hstage : bandStage X.binNode j.val = true := by
          have := Fin.not_le.mp hmerom; simp [bandStage]; omega
        obtain ⟨Kw, hKw, hwjet⟩ :=
          X.weightedValue_logJetBound j α hν hw.2.2.1 hw.2.2.2 Nw 0 le_rfl
        refine ⟨Kw, ⟨[]⟩, hKw, by simp, fun i z V hV hz admitted _ hscale _ w hwd => ?_⟩
        obtain ⟨hx₀, hjeq⟩ := (X.weighted_jet_eq array (hE i) hl hw admitted).1 hν
        obtain ⟨hsc, hre⟩ := wholeRoom_scales_of_budget X array (E' i) hz hscale
        rw [hjeq w]
        exact hwjet _ V 1 hV one_pos le_rfl hx₀ hsc hre (fun h => by rw [hstage] at h; cases h)
          (by simp) w (Finset.le_sup (f := List.length) hwd)
    · refine ⟨0, ⟨[]⟩, le_rfl, by simp, fun i z V _ hz admitted _ _ _ w _ => ?_⟩
      rw [(X.weighted_jet_eq array (hE i) hl hw admitted).2 hν w]; simp [logPlusNorm]
  · by_cases hν : 0 ≤ X.charge α
    · obtain ⟨C₀, ε₀, M, c₀, hC₀, hε₀, hM, hc₀, hfball⟩ := X.final_ball j α hf.2.2.2 hν
      obtain ⟨hε, hε1, _⟩ := wholeRoom_expBall_radius (m := m) (c₀ := c₀) (V := 0) hC₀ hε₀
      let c : ℝ := c₀ + ((m + 1 : ℕ) : ℝ)
      obtain ⟨Kf, hKf, hjet⟩ := exists_expBall_logJetBound (d := n + k) Nw
        (min 1 (ε₀ / C₀ ^ (m + 1))) M c hε hε1 hM (by dsimp [c]; positivity)
      refine ⟨Kf, ⟨[]⟩, hKf, by simp, fun i z V hV hz admitted _ hscale _ w hwd => ?_⟩
      obtain ⟨hx₀, hjeq⟩ := (X.final_jet_eq array (hE i) hl hf admitted).1 hν
      obtain ⟨hsc, hre⟩ := wholeRoom_scales_of_budget X array (E' i) hz hscale
      obtain ⟨_, _, hrad⟩ := wholeRoom_expBall_radius (m := m) (c₀ := c₀) (V := V) hC₀ hε₀
      obtain ⟨hana, hbnd⟩ := hfball (Real.exp V) V (Real.one_le_exp hV) hV _ hx₀ hsc hre
      have heq : (X.rawPres (X.charge α) hν true (X.finalBin α)).extract j.val j.isLt.le α =
          ((X.basePres (X.charge α) hν).withRoomValue (X.room (X.charge α) hν true (X.finalBin α))
            (X.room_open (X.charge α) hν true (X.finalBin α))
            (X.value (X.charge α) hν true (X.finalBin α))
            (X.value_analytic (X.charge α) hν true (X.finalBin α))).extract j.val j.isLt.le α := by
        simpa [MixedWeightedChart.pres, MixedWeightedChart.charge] using
          X.rawPres_extract_eq (X.charge α) hν true (X.finalBin α) j α
      rw [hjeq w, heq]
      exact hjet V hV _ _ (hana.mono (Metric.ball_subset_ball hrad))
        (fun x hx => (hbnd x (Metric.ball_subset_ball hrad hx)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) hV)) hM))
        w (Finset.le_sup (f := List.length) hwd)
    · refine ⟨0, ⟨[]⟩, le_rfl, by simp, fun i z V _ hz admitted _ _ _ w _ => ?_⟩
      rw [(X.final_jet_eq array (hE i) hl hf admitted).2 hν w]; simp [logPlusNorm]
  · refine ⟨0, ⟨[]⟩, le_rfl, by simp, fun i z V _ hz admitted _ _ _ w _ => ?_⟩
    rw [wholeRoom_absent_jet_zero X array (hE i) hl ha w admitted]; simp [logPlusNorm]

/-- Uniform whole-room affine bound for all requested nonterminal raw labels on a weighted chart
frame overlay, under a common scale-and-guarded-entering budget `V ≥ 0`.
Source: `08-mixed.tex:579–613,1138–1225,1285–1303`; `03-separation.tex:149–204`. -/
theorem MixedWeightedChart.overlay_nonterminal_rawBounds (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R O : PacketRequest m n k b}
    (hO : (X.plan array R).working.Refines O) {ι : Type}
    (T : ControlledPacketTests F b O ι) (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i)) :
    ∃ (Kr : ℝ) (H_dom : RateThreshold m), 0 ≤ Kr ∧
      (∀ e ∈ H_dom.comparisons, ∃ t ∈ (T.weaken (PacketRequest.frameOverlay_refines_right hO)
        rfl).threshold.comparisons, e.1 = t.1) ∧
      ∀ sign (j : Fin m) (α : Space j.val),
        ((X.plan array R).working.frameOverlay O).RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ i z (V : ℝ), 0 ≤ V → z ∈ (((T.weaken (PacketRequest.frameOverlay_refines_right hO)
            rfl).test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H_dom.Ready ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).path z.re →
          (∀ l, j ≤ l → |((((T.weaken (PacketRequest.frameOverlay_refines_right hO)
              rfl).test i).geometry.determination sign j).scale l z).re| +
            logPlusNorm ((((T.weaken (PacketRequest.frameOverlay_refines_right hO)
              rfl).test i).geometry.determination sign j).scale l z) ≤ V) →
          (z ∈ (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.room
              sign j).belowSide → z ∉ (((T.weaken (PacketRequest.frameOverlay_refines_right hO)
                rfl).test i).geometry.room sign j).fringe →
            ((T.weaken (PacketRequest.frameOverlay_refines_right hO)
              rfl).test i).path.enteringExceptional j ≤ V) →
          ∀ w ∈ ((X.plan array R).working.frameOverlay O).derivatives,
            logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet w z) ≤ Kr * V + Kr := by
  classical
  let P := (X.plan array R).working.frameOverlay O
  let Tf := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  suffices ∀ (L : List (Bool × PacketLabel m)), (∀ x ∈ L, x ∈ requestedMainLabels P) →
      ∃ (Kr : ℝ) (H_dom : RateThreshold m), 0 ≤ Kr ∧
        (∀ e ∈ H_dom.comparisons, ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1) ∧
        ∀ sign (j : Fin m) (α : Space j.val), (sign, ⟨j.castSucc, α⟩) ∈ L →
          ∀ i z (V : ℝ), 0 ≤ V → z ∈ ((Tf.test i).geometry.room sign j).domain →
            z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H_dom.Ready (Tf.test i).path z.re →
            (∀ l, j ≤ l → |(((Tf.test i).geometry.determination sign j).scale l z).re| +
              logPlusNorm (((Tf.test i).geometry.determination sign j).scale l z) ≤ V) →
            (z ∈ ((Tf.test i).geometry.room sign j).belowSide →
              z ∉ ((Tf.test i).geometry.room sign j).fringe →
              (Tf.test i).path.enteringExceptional j ≤ V) →
            ∀ w ∈ P.derivatives,
              logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet w z) ≤ Kr * V + Kr by
    obtain ⟨Kr, H_dom, hKr, hH, hb⟩ := this (requestedMainLabels P).toList (fun _ hx => Finset.mem_toList.mp hx)
    exact ⟨Kr, H_dom, hKr, hH, fun sign j α hl => hb sign j α (Finset.mem_toList.mpr (mem_requestedMainLabels.mpr hl))⟩
  intro L hL
  induction L with
  | nil => exact ⟨0, ⟨[]⟩, le_rfl, by simp, fun _ _ _ h => by simp at h⟩
  | cons hd tl ih =>
    obtain ⟨Kt, Ht, hKt, hHt, hbt⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    rcases hd with ⟨s₀, ⟨k₀, α₀⟩⟩
    by_cases hlt : k₀.val < m
    · let j₀ : Fin m := ⟨k₀.val, hlt⟩
      let α₀' : Space j₀.val := α₀
      have hhdEq : (s₀, (⟨j₀.castSucc, α₀'⟩ : PacketLabel m)) = (s₀, ⟨k₀, α₀⟩) :=
        Prod.ext rfl (Sigma.ext (Fin.ext rfl) HEq.rfl)
      obtain ⟨Kh, Hh, hKh, hHh, hbh⟩ := wholeRoom_single_rawBound X array hO T hrooms seed E' hE
        s₀ j₀ α₀' (mem_requestedMainLabels.mp (hhdEq.symm ▸ hL _ List.mem_cons_self))
      refine ⟨max Kh Kt, ⟨Hh.comparisons ++ Ht.comparisons⟩, hKh.trans (le_max_left _ _), ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hHh e he
        · exact hHt e he
      · intro sign j α hmem i z V hV hz admitted hready hscale henter w hw
        rcases List.mem_cons.mp hmem with heq | htl
        · have hp : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) = (s₀, ⟨j₀.castSucc, α₀'⟩) :=
            heq.trans hhdEq.symm
          have hs : sign = s₀ := congrArg Prod.fst hp; subst hs
          have hsig := Sigma.mk.inj_iff.mp (congrArg Prod.snd hp)
          have hj : j = j₀ := Fin.castSucc_inj.mp hsig.1; subst hj
          have hα : α = α₀' := eq_of_heq hsig.2; subst hα
          have h1 := hbh i z V hV hz admitted (fun e he => hready e (List.mem_append_left _ he))
            hscale henter w hw
          have hle : Kh ≤ max Kh Kt := le_max_left _ _
          exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right hle hV) hle)
        · have h2 := hbt sign j α htl i z V hV hz admitted
            (fun e he => hready e (List.mem_append_right _ he)) hscale henter w hw
          have hle : Kt ≤ max Kh Kt := le_max_right _ _
          exact h2.trans (add_le_add (mul_le_mul_of_nonneg_right hle hV) hle)
    · refine ⟨Kt, Ht, hKt, hHt, fun sign j α hmem => ?_⟩
      rcases List.mem_cons.mp hmem with heq | htl
      · have hk : j.val = k₀.val := congrArg (fun p : Bool × PacketLabel m => p.2.1.val) heq
        omega
      · exact hbt sign j α htl

end Hilbert16.MixedLayers
