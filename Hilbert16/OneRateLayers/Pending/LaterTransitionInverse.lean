import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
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
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.InitialPlanUses
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerTransitionDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.AnalyticStepBound
import Hilbert16.OneRateLayers.Pending.AnalyticStepDecay
import Hilbert16.OneRateLayers.Pending.BackgroundBound
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
import Hilbert16.OneRateLayers.Pending.InverseClockArgument
import Hilbert16.OneRateLayers.Pending.LatePointMotion
import Hilbert16.OneRateLayers.Pending.LaterArgumentBounds
import Hilbert16.OneRateLayers.Pending.LaterFringeGeometry
import Hilbert16.OneRateLayers.Pending.LaterTransitionJets.AnalyticStepNearOne
import Hilbert16.OneRateLayers.Pending.LaterTransitionJets.GevreyWeightedTail
import Hilbert16.OneRateLayers.Pending.LaterTransitionJets.WeightedExtractBound
import Hilbert16.OneRateLayers.Pending.LaterTransitionLate
import Hilbert16.OneRateLayers.Pending.LaterTransitionRaw
import Hilbert16.OneRateLayers.Pending.LaterTransitionWeighted
import Hilbert16.OneRateLayers.Pending.LayerExponentPos
import Hilbert16.OneRateLayers.Pending.LayerJetGevreyWide
import Hilbert16.OneRateLayers.Pending.LeadChildIdentity
import Hilbert16.OneRateLayers.Pending.LeadScaleMotionRel
import Hilbert16.OneRateLayers.Pending.PolarizedJetBound
import Hilbert16.OneRateLayers.Pending.PrefixDomainOpen
import Hilbert16.OneRateLayers.Pending.PrefixValueSmoothEarly
import Hilbert16.OneRateLayers.Pending.ProportionPos
import Hilbert16.OneRateLayers.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.PacketDesign.SumCore
import Hilbert16.Retest.PrefixSupport
set_option maxHeartbeats 40000000

/-!
# Transitions of a layer jet at the first index of the inverse leading clock

At the band `j = σ(i)` the inverse leading clock `h₀` is a current argument: the parent is the
weighted inverse-clock series, the children are finite sums. Up to a fixed degree `D` the series
is holomorphic and its transition is bounded as after `σ(i)`. Beyond, `∑_{d > D} ψ_d ext_d` costs
`C_D |h₀|^{D+1}` by the Gevrey estimate, and `∑_{d ≤ D} (ψ_d - 1) ext_d` is doubly exponentially
small; their independent derivatives follow from the polarized weights, whose loss is absorbed by
the choice of `D`.

Source: `07-regular.tex:478–509,535–557`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- An exponential eventually dominates every affine function. -/
theorem exp_dominates_affine (c₁ c₂ A₁ B₁ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ x, R₀ ≤ x → A₁ * x + B₁ ≤ c₁ * Real.exp (c₂ * x) := by
  have hc : 0 < c₁ * c₂ ^ 2 := mul_pos hc₁ (pow_pos hc₂ 2)
  refine ⟨max 1 (2 * (|A₁| + |B₁| + 1) / (c₁ * c₂ ^ 2)), le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 * (|A₁| + |B₁| + 1) / (c₁ * c₂ ^ 2) ≤ x := (le_max_right _ _).trans hx
  have hcx : 0 ≤ c₂ * x := mul_nonneg hc₂.le (by linarith)
  have hq := Real.quadratic_le_exp_of_nonneg hcx
  have h1 : 2 * (|A₁| + |B₁| + 1) ≤ x * (c₁ * c₂ ^ 2) := (div_le_iff₀ hc).mp hx2
  have h1' := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ x)
  have h2 : (|A₁| + |B₁| + 1) * x ≤ c₁ * ((c₂ * x) ^ 2 / 2) := by nlinarith [h1']
  have hA := mul_le_mul_of_nonneg_right (le_abs_self A₁) (by linarith : (0 : ℝ) ≤ x)
  have hB := mul_le_mul_of_nonneg_left hx1 (abs_nonneg B₁)
  have h3 : A₁ * x + B₁ ≤ (|A₁| + |B₁| + 1) * x := by
    nlinarith [le_abs_self B₁, abs_nonneg A₁, abs_nonneg B₁]
  have h4 : c₁ * ((c₂ * x) ^ 2 / 2) ≤ c₁ * Real.exp (c₂ * x) :=
    mul_le_mul_of_nonneg_left (by nlinarith [hq]) hc₁.le
  linarith

/-- **The weighted remainder at the first index of `h₀`.** For `j = σ(i)` there is a degree `D₀` such
that for every `D ≥ D₀` the prefix function of band `j` minus its inverse-clock degrees `d ≤ D` has all
requested independent derivatives bounded by `K exp (-budget Re Z_j)` on the fringe, beyond a threshold
of family expressions. Source: `07-regular.tex:478–509,535–557`. -/
theorem layer_inverseRemainder_jets (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (t : TransitionRequest m) (ht : t ∈ (layerRequestPlan X C hC A word R').working.transitions)
    (hj : layerLeadNode A < t.band) (hσ : t.band.val = layerInverseIndex A) :
    ∃ D₀ : ℕ, ∀ Dt : ℕ, D₀ ≤ Dt → EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (layerRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word' (fun x =>
            layerPrefixValue X C word (layerChartData A) t.band.val t.band.isLt.le t.prefixValues x -
              ∑ d ∈ Finset.range (Dt + 1), (layerPresentation X C word (layerChartData A)
                (layerCharge A t.prefixValues) d).extract t.band.val t.band.isLt.le t.prefixValues x)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  set jn : ℕ := t.band.val with hjn_def
  have hjn : jn < m := t.band.isLt
  have hlj : (layerLeadNode A).val < jn := hj
  have hσle : jn ≤ layerInverseIndex A := hσ.le
  set α := t.prefixValues with hαdef
  set κ := layerCharge A α with hκ
  set cut : ℝ := max 0 t.budget + 1 with hcut
  have hcut1 : 1 ≤ cut := by rw [hcut]; linarith [le_max_left 0 t.budget]
  set Yb := layerBaseChartData A with hYb
  have hA0 : 0 < layerLeadCoeff A := layerLeadCoeff_pos A
  have hρc : 0 < layerChartRadius A := layerChartRadius_pos A
  have h2ρc : 0 < 2 * layerChartRadius A := by linarith
  have hball4 : Metric.ball (complexify b) (2 * (2 * layerChartRadius A)) ⊆ Yb.ordinaryDomain := by
    rw [show 2 * (2 * layerChartRadius A) = 4 * layerChartRadius A by ring]
    exact ball_layerChartRadius A
  obtain ⟨K₀, hK₀⟩ := LayerChartData.exists_restrict_clock_bound Yb h2ρc hball4
  set K₀' : ℝ := max K₀ 0 with hK₀'
  have hK₀'0 : 0 ≤ K₀' := le_max_right _ _
  obtain ⟨Kfac, hKfac⟩ := exists_layerFactor_restrict_bound Yb h2ρc hball4
  set Kf' : ℝ := max Kfac 0 with hKf'
  have hKf'0 : 0 ≤ Kf' := le_max_right _ _
  have hballE : Metric.ball (complexify b) (2 * (2 * layerChartRadius A)) ⊆ (layerBaseExtension D).domain :=
    fun w hw => (hball4 hw).1.1
  obtain ⟨K_B, hK_B⟩ := exists_background_ball_bound (layerBaseExtension D) h2ρc hballE
  set Sr : ℝ := ∑ l, |layerRatioCoeff A l| with hSr
  have hSr0 : 0 ≤ Sr := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Y2 := Yb.restrict (2 * layerChartRadius A) h2ρc with hY2
  obtain ⟨CbP, NbP, hCbP0, hextP⟩ := layerExtract_weighted_bound X C word Y2 κ jn hlj hσle hjn.le α hK₀
  -- the exponent of `h₀` at its first index
  have hpos2 : 0 < exponentOfCoordinates m (layerExponent A (2 : Fin (m + 3))) := layerExponent_positive A 2
  have hfi2 : flagFirstIndex (layerExponent A (2 : Fin (m + 3))) = layerInverseIndex A := by
    rw [lcExponentTwo]
    rfl
  have hf2 : (⟨flagFirstIndex (layerExponent A (2 : Fin (m + 3))), flagFirstIndex_lt_of_pos hpos2⟩ : Fin m) =
      t.band := Fin.ext (by
        show flagFirstIndex (layerExponent A (2 : Fin (m + 3))) = t.band.val
        rw [hfi2]
        exact hσ.symm)
  set μ₂ : ℝ := layerExponent A (2 : Fin (m + 3)) t.band with hμ₂
  have hμ₂pos : 0 < μ₂ := by
    have h := exponent_pos_at_flagFirstIndex hpos2
    rw [hf2] at h
    exact h
  -- the masses and the degree bound
  set mass : ℝ := ∑ s : Fin (m + 3), ∑ l, |layerExponent A s l| with hmass
  have hmass0 : 0 ≤ mass := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set nmax : ℕ := (layerRequestPlan X C hC A word R').working.derivatives.sup List.length with hnmax
  set Kt : ℝ := max 0 t.budget + nmax * mass + 1 + NbP * mass with hKt
  have hKt0 : 0 ≤ Kt := by
    have h1 := mul_nonneg (Nat.cast_nonneg nmax : (0 : ℝ) ≤ nmax) hmass0
    have h2 := mul_nonneg (Nat.cast_nonneg NbP : (0 : ℝ) ≤ NbP) hmass0
    have h3 := le_max_left 0 t.budget
    linarith
  refine ⟨⌈Kt / (3 / 4 * μ₂)⌉₊, fun Dt hDt => ?_⟩
  have hDtμ : Kt ≤ (Dt + 1 : ℝ) * (3 / 4 * μ₂) := by
    have h1 : Kt / (3 / 4 * μ₂) ≤ (Dt : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hDt)
    have h2 : Kt ≤ (Dt : ℝ) * (3 / 4 * μ₂) := (div_le_iff₀ (mul_pos (by norm_num) hμ₂pos)).mp h1
    linarith
  -- weights and Gevrey sums
  set pκ : ℝ := layerProportion X C word κ with hpκ
  obtain ⟨hp0, hpG⟩ := layerProportion_pos X C word κ
  set Gg : ℝ := (exists_layerJetCoefficient_gevrey_wide X C word κ).choose with hGg
  have hGg0 : 0 < Gg := (exists_layerJetCoefficient_gevrey_wide X C word κ).choose_spec.1
  obtain ⟨SP, -, hSP⟩ := gevrey_step_sum Gg pκ 1 NbP hGg0 hp0 hpG one_pos
  obtain ⟨Stail, hStail0, hStail⟩ := gevrey_weighted_tail_bound Gg pκ 1 NbP Dt hGg0 hp0 hpG one_pos
  -- motion of the leading scale
  obtain ⟨C₁, hC₁, hlead⟩ := layerLeadScale_motion_rel A (layerBaseExtension D) jn hσle
  obtain ⟨C₀', hC₀', hmot'⟩ := layerLatePoint_motion (D := D) A
  have hpA : 0 < pκ * layerLeadCoeff A := mul_pos hp0 hA0
  have hden2 : 0 < 12 * (pκ * layerLeadCoeff A + 1) * C₁ :=
    mul_pos (mul_pos (by norm_num) (by linarith)) hC₁
  set ε₂ : ℝ := min 1 (min (1 / C₁) (Real.pi / (12 * (pκ * layerLeadCoeff A + 1) * C₁))) with hε₂
  have hε₂pos : 0 < ε₂ := lt_min one_pos (lt_min (div_pos one_pos hC₁) (div_pos Real.pi_pos hden2))
  have hε₂1 : ε₂ ≤ 1 := min_le_left _ _
  have hε₂C : ε₂ * C₁ ≤ 1 := by
    have h : ε₂ ≤ 1 / C₁ := (min_le_right _ _).trans (min_le_left _ _)
    calc ε₂ * C₁ ≤ 1 / C₁ * C₁ := mul_le_mul_of_nonneg_right h hC₁.le
      _ = 1 := one_div_mul_cancel hC₁.ne'
  set El : ℝ := C₁ * ε₂ with hEl
  have hEl0 : 0 ≤ El := (mul_pos hC₁ hε₂pos).le
  have hElπ : 3 * (pκ * layerLeadCoeff A) * El ≤ Real.pi / 4 := by
    have h : ε₂ ≤ Real.pi / (12 * (pκ * layerLeadCoeff A + 1) * C₁) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h1 : El ≤ Real.pi / (12 * (pκ * layerLeadCoeff A + 1)) := by
      calc El = C₁ * ε₂ := rfl
        _ ≤ C₁ * (Real.pi / (12 * (pκ * layerLeadCoeff A + 1) * C₁)) :=
            mul_le_mul_of_nonneg_left h hC₁.le
        _ = Real.pi / (12 * (pκ * layerLeadCoeff A + 1)) := by
            rw [mul_div_assoc', mul_comm C₁ Real.pi, mul_div_mul_right _ _ hC₁.ne']
    have hd : (0 : ℝ) < 12 * (pκ * layerLeadCoeff A + 1) := by linarith
    have h2 : 3 * (pκ * layerLeadCoeff A) * (Real.pi / (12 * (pκ * layerLeadCoeff A + 1))) ≤
        Real.pi / 4 := by
      rw [mul_div_assoc', div_le_iff₀ hd]
      linarith only [Real.pi_pos]
    calc 3 * (pκ * layerLeadCoeff A) * El ≤
        3 * (pκ * layerLeadCoeff A) * (Real.pi / (12 * (pκ * layerLeadCoeff A + 1))) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ Real.pi / 4 := h2
  -- the size of the arguments
  have hr₀den : 0 < 16 * (Sr + K₀' + 1) := by linarith
  have hden3 : 0 < 24 * layerLeadCoeff A * (El + 1) := mul_pos (mul_pos (by norm_num) hA0) (by linarith)
  set δ : ℝ := min (1 / (16 * (Sr + K₀' + 1))) (min (1 / (24 * layerLeadCoeff A * (El + 1))) (1 / 2)) with hδ
  have hδpos : 0 < δ := lt_min (div_pos one_pos hr₀den) (lt_min (div_pos one_pos hden3) (by norm_num))
  have hδZ : δ ≤ 1 / (24 * layerLeadCoeff A * (El + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδhalf : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hδΘ : (Sr + K₀') * δ ≤ 1 / 16 := by
    have h1 : δ ≤ 1 / (16 * (Sr + K₀' + 1)) := min_le_left _ _
    have hne : Sr + K₀' + 1 ≠ 0 := ne_of_gt (by linarith)
    have h2 : (Sr + K₀') * δ ≤ (Sr + K₀' + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδpos.le
    have h3 : (Sr + K₀' + 1) * δ ≤ (Sr + K₀' + 1) * (1 / (16 * (Sr + K₀' + 1))) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h4 : (Sr + K₀' + 1) * (1 / (16 * (Sr + K₀' + 1))) = 1 / 16 := by field_simp
    linarith
  -- the fringe ball, the ratio for the side weights, and the threshold level
  obtain ⟨C₀, ε₁, Rr, εF, Kc, Wc, hC₀, hε₁, hε₁1, hRr2, hεF, hKc, hWc, hballF⟩ :=
    layer_fringeBall X C hC A word R' t.band δ hδpos
  set sP : ℝ := layerPresentationSideWeight A with hsP
  have hsP0 : 0 ≤ sP := layerPresentationSideWeight_nonneg A
  set εm : ℝ := 1 / (sP + 1) with hεm
  have hεmpos : 0 < εm := by rw [hεm]; exact div_pos one_pos (by linarith)
  have hεmP : εm * sP ≤ 1 := by
    rw [hεm, div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
    linarith
  set εmin : ℝ := min εF εm with hεmin
  have hεmin : 0 < εmin := lt_min hεF hεmpos
  have hKf'1 : 0 < Kf' + 1 := by linarith
  set c₁ : ℝ := pκ / (4 * (Kf' + 1)) with hc₁
  have hc₁pos : 0 < c₁ := div_pos hp0 (by linarith)
  obtain ⟨Rstar, hRstar1, hRstar⟩ := exp_dominates_affine c₁ (3 / 4 * μ₂) (Kt / Real.sqrt 2)
    (Dt + mass) hc₁pos (mul_pos (by norm_num) hμ₂pos)
  set Rr' : ℝ := max Rr Rstar with hRr'
  obtain ⟨H₀, hH₀, hfr⟩ := layer_bandFringe X C hC A word R' T seed t.sign t.band Rr' εmin hεmin
  -- the bidisk of the parent
  obtain ⟨C₀p, ε₀p, Mp, cp, hC₀p, hε₀p, -, -, hbP⟩ :=
    layerPrefixWeighted_bidisk X C word A t.band α hlj hσle (η := 1) one_pos
  set εall : ℝ := min (min ε₁ ε₂) ε₀p with hεall
  have hεall_pos : 0 < εall := lt_min (lt_min hε₁ hε₂pos) hε₀p
  have hεall1 : εall ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hεall2 : εall ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hεallP : εall ≤ ε₀p := min_le_right _ _
  set Call : ℝ := max (max C₀ C₀') C₀p with hCall
  have hCall0 : C₀ ≤ Call := (le_max_left _ _).trans (le_max_left _ _)
  have hCall0' : C₀' ≤ Call := (le_max_right _ _).trans (le_max_left _ _)
  have hCallP : C₀p ≤ Call := le_max_right _ _
  have hCall1 : 1 ≤ Call := hC₀.trans hCall0
  -- constants of the final bound
  set Gm : ℝ := max Gg 1 with hGm
  have hGm1 : 1 ≤ Gm := le_max_right _ _
  set CF : ℝ := (Dt + 1 : ℝ) * 2 * ((1 + Dt : ℝ) ^ NbP * Gm ^ (Dt + 1) * (Dt.factorial : ℝ) * 2 ^ Dt) with hCF
  have hCF0 : 0 ≤ CF := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg
    (pow_nonneg (by positivity) _) (pow_nonneg (by linarith) _)) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _))
  set Wfix : ℝ := (max 1 (Kf' * Real.exp mass)) ^ NbP with hWfix
  have hWfix1 : 1 ≤ Wfix := one_le_pow₀ (le_max_left _ _)
  set Ch : ℝ := ((4 / 3) * (Kf' * Real.exp mass + 1)) ^ (Dt + 1) with hCh
  have hKe0 : 0 ≤ Kf' * Real.exp mass := mul_nonneg hKf'0 (Real.exp_pos mass).le
  have hCh0 : 0 ≤ Ch := pow_nonneg (mul_nonneg (by norm_num) (by linarith)) _
  set Mr : ℝ := CbP * Wfix * (Stail * Ch + CF) with hMr
  have hMr0 : 0 ≤ Mr := mul_nonneg (mul_nonneg hCbP0 (by linarith)) (add_nonneg (mul_nonneg hStail0 hCh0) hCF0)
  set Pexp : ℕ := 2 * ((m + 1) * nmax) with hPexp
  obtain ⟨Kabs, hKabs0, hKabs⟩ := exists_pow_mul_exp_neg_bound Pexp (by norm_num : (0 : ℝ) < 1 / 4)
  set Cr : ℝ := (2 * ((nmax : ℝ) + 1) / εall) ^ nmax * Call ^ ((m + 1) * nmax) *
    (2 * Real.exp K_B) ^ nmax with hCr
  have hCr0 : 0 ≤ Cr := mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (by positivity) hεall_pos.le) _)
    (pow_nonneg (by linarith) _)) (pow_nonneg (by positivity) _)
  set Kfin : ℝ := Mr * Cr * Kabs with hKfin
  refine ⟨Kfin, H₀, hH₀, ?_⟩
  intro Knew H hKnew hHH i word' hword z hz hready
  have hready₀ : H₀.Ready (T.test i).path z.re := fun e he => hready e (hHH e he)
  obtain ⟨hscale, hReGe', hside, hsw, hratio', hnorm, hplan⟩ := hfr i z hz hready₀
  set x₀ : ComplexSpace (n + k) := (T.test i).input z with hx₀
  set Rej : ℝ := (flagScales (layerChartExtension A) x₀ t.band).re with hRej
  have hReGe : ∀ q, t.band ≤ q → Rr ≤ (flagScales (layerChartExtension A) x₀ q).re :=
    fun q hq => (le_max_left _ _).trans (hReGe' q hq)
  have hRejStar : Rstar ≤ Rej := (le_max_right _ _).trans (hReGe' t.band le_rfl)
  have hRej2 : 2 ≤ Rej := hRr2.trans (hReGe t.band le_rfl)
  have hRej0 : 0 ≤ Rej := by linarith
  have hratioF : ∀ f l : Fin m, t.band < f → f < l →
      (flagScales (layerChartExtension A) x₀ l).re ≤ εF * (flagScales (layerChartExtension A) x₀ f).re := by
    intro f l hf hl
    have h := hratio' f l hf hl
    have hf0 : 0 ≤ (flagScales (layerChartExtension A) x₀ f).re := le_trans (by linarith) (hReGe f hf.le)
    exact h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hf0)
  have hratioM : ∀ f l : Fin m, t.band < f → f < l →
      (flagScales (layerChartExtension A) x₀ l).re ≤ εm * (flagScales (layerChartExtension A) x₀ f).re := by
    intro f l hf hl
    have h := hratio' f l hf hl
    have hf0 : 0 ≤ (flagScales (layerChartExtension A) x₀ f).re := le_trans (by linarith) (hReGe f hf.le)
    exact h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hf0)
  have hW1 : 1 ≤ Rej ^ 2 := by nlinarith only [hRej2]
  have hCR0 : 0 < C₀ * Rej ^ 2 := mul_pos (by linarith only [hC₀]) (pow_pos (by linarith only [hRej2]) 2)
  have hfacts := hballF x₀ (T.test i).geometry.sideWeight hsw hReGe hside hratioF hnorm hplan
  have hbox0 : complexOrdinaryPart x₀ ∈ layerBoxRoom B (layerChartData A) := hplan.1
  have hdom0r := (LayerChartData.restrict_ordinaryDomain (layerBaseChartData A) (layerChartRadius A) hρc) hbox0.1
  have hx₀b : ‖x₀ - x₀‖ < ε₁ / (C₀ * Rej ^ 2) ^ (m + 1) := by
    rw [sub_self, norm_zero]
    exact div_pos hε₁ (pow_pos hCR0 _)
  obtain ⟨hdom0, hb20, hbox032, -, -, hargs0, -⟩ := hfacts x₀ hx₀b
  have hcl0 : ‖Yb.clock.value (complexOrdinaryPart x₀)‖ ≤ K₀' :=
    (hK₀ _ (LayerChartData.mem_restrict_ordinaryDomain Yb _ h2ρc hdom0 hb20)).trans (le_max_left _ _)
  have hsWt : 0 < (T.test i).geometry.sideWeight :=
    lt_of_lt_of_le (layerRequestPlan X C hC A word R').working.minimumSideWeight_positive hsw
  have hsPW : sP ≤ (T.test i).geometry.sideWeight := by
    have h := layerRequestPlan_sideWeight X C hC A word R'
    rw [← hsP] at h
    have h0 := layerPlanSideWeight_nonneg A
    linarith
  -- the inverse leading clock and the leading scale
  set Zl : ComplexSpace (n + k) → ℂ := fun y => flagScales (layerChartExtension A) y (layerLeadNode A) with hZl
  have hh0ne : ∀ y, (layerBasePres X C word A 0 0).argument (2 : Fin (m + 3)) y ≠ 0 := by
    intro y
    unfold FlagPresentation.argument
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    show layerFactor Yb (2 : Fin (m + 3)) (complexOrdinaryPart y) ≠ 0
    rw [lcFactorTwo]
    exact div_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast hA0.ne')
  have hh0 : ∀ y, ‖(layerBasePres X C word A 0 0).argument (2 : Fin (m + 3)) y‖ =
      1 / (layerLeadCoeff A * ‖Zl y‖) := by
    intro y
    have h := layerArgument_two_eq X C word Yb y
    rw [h, norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0]
    rfl
  have hZlpos : ∀ y, 0 < ‖Zl y‖ := by
    intro y
    have h1 := norm_pos_iff.mpr (hh0ne y)
    rw [hh0 y] at h1
    by_contra hle
    have h0 : ‖Zl y‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, mul_zero, div_zero] at h1
    exact lt_irrefl _ h1
  have hZh : ∀ y, ‖Zl y‖ =
      1 / (layerLeadCoeff A * ‖(layerBasePres X C word A 0 0).argument (2 : Fin (m + 3)) y‖) := by
    intro y
    rw [hh0 y]
    have h1 := (hZlpos y).ne'
    have h2 := hA0.ne'
    first | (field_simp; ring) | field_simp
  have hfi2' : jn ≤ flagFirstIndex (layerExponent A (2 : Fin (m + 3))) := by rw [hfi2]; exact hσle
  have hh0x₀ : ‖(layerBasePres X C word A 0 0).argument (2 : Fin (m + 3)) x₀‖ ≤ δ := hargs0 2 hfi2'
  set Z0 : ℝ := ‖Zl x₀‖ with hZ0
  have hZ0pos : 0 < Z0 := hZlpos x₀
  have hAZ : 1 / δ ≤ layerLeadCoeff A * Z0 := by
    have h := hh0 x₀
    rw [← hZ0] at h
    rw [h] at hh0x₀
    have hpos : 0 < layerLeadCoeff A * Z0 := mul_pos hA0 hZ0pos
    rw [div_le_iff₀ hpos] at hh0x₀
    rw [div_le_iff₀ hδpos]
    linarith
  have hAZ2 : 2 ≤ layerLeadCoeff A * Z0 := by
    have : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδpos]; linarith
    linarith
  have hZ0big : 24 * (El + 1) ≤ Z0 := by
    have h1 : 24 * layerLeadCoeff A * (El + 1) ≤ 1 / δ := by
      rw [le_one_div hden3 hδpos]
      exact hδZ
    have h2 : layerLeadCoeff A * (24 * (El + 1)) ≤ layerLeadCoeff A * Z0 := by
      linarith only [h1, hAZ]
    exact le_of_mul_le_mul_left h2 hA0
  have hZ0one : 1 ≤ Z0 := by linarith only [hZ0big, hEl0]
  -- the exponent sum of `h₀` from node `j` on
  have hlow2 : 3 / 4 * (μ₂ * Rej) ≤ ∑ l : Fin m, layerExponent A (2 : Fin (m + 3)) l *
      (flagScales (layerChartExtension A) x₀ l).re := by
    have hsP' := le_layerPresentationSideWeight A 2 (flagFirstIndex_lt_of_pos hpos2)
    rw [← hsP] at hsP'
    have h := exponent_sum_lower (layerExponent A (2 : Fin (m + 3)))
      (fun l => (flagScales (layerChartExtension A) x₀ l).re) t.band
      ⟨flagFirstIndex (layerExponent A (2 : Fin (m + 3))), flagFirstIndex_lt_of_pos hpos2⟩
      (le_of_eq hf2.symm) (fun l hl => exponent_eq_zero_of_lt_flagFirstIndex l hl)
      (exponent_pos_at_flagFirstIndex hpos2) sP (T.test i).geometry.sideWeight εm (by linarith)
      hsPW hsWt (fun l hl => le_trans (by linarith) (hReGe l hl)) hside hratioM hεmpos.le hεmP
    beta_reduce at h
    rw [hf2] at h
    exact h
  -- the moduli of `h₀` and of the leading scale at `x₀`
  have hfac2 : ∀ y : ComplexSpace (n + k),
      complexOrdinaryPart y ∈ (Yb.restrict (2 * layerChartRadius A) h2ρc).ordinaryDomain →
      ‖(layerBasePres X C word A 0 0).factor (2 : Fin (m + 3)) (complexOrdinaryPart y)‖ ≤ Kf' + 1 :=
    fun y hy => ((hKfac _ hy 2).trans (le_max_left _ _)).trans (by linarith)
  have hordR0 : complexOrdinaryPart x₀ ∈ (Yb.restrict (2 * layerChartRadius A) h2ρc).ordinaryDomain :=
    LayerChartData.mem_restrict_ordinaryDomain Yb _ h2ρc hdom0 hb20
  have hh0dec0 : ‖(layerBasePres X C word A 0 0).argument (2 : Fin (m + 3)) x₀‖ ≤
      (Kf' + 1) * Real.exp (-(3 / 4 * (μ₂ * Rej))) :=
    FlagPresentation.norm_argument_le (layerBasePres X C word A 0 0) (2 : Fin (m + 3)) x₀ (Kf' + 1) _ (hfac2 x₀ hordR0) hlow2
  have hZ0lo : Real.exp (3 / 4 * (μ₂ * Rej)) / (layerLeadCoeff A * (Kf' + 1)) ≤ Z0 := by
    have h := hZh x₀
    rw [← hZ0] at h
    rw [h]
    have hpos : 0 < ‖(layerBasePres X C word A 0 0).argument (2 : Fin (m + 3)) x₀‖ := norm_pos_iff.mpr (hh0ne x₀)
    rw [div_le_div_iff₀ (mul_pos hA0 hKf'1) (mul_pos hA0 hpos)]
    have h2 : Real.exp (3 / 4 * (μ₂ * Rej)) * ‖(layerBasePres X C word A 0 0).argument (2 : Fin (m + 3)) x₀‖ ≤
        Kf' + 1 := by
      calc Real.exp (3 / 4 * (μ₂ * Rej)) * ‖(layerBasePres X C word A 0 0).argument (2 : Fin (m + 3)) x₀‖
          ≤ Real.exp (3 / 4 * (μ₂ * Rej)) * ((Kf' + 1) * Real.exp (-(3 / 4 * (μ₂ * Rej)))) :=
            mul_le_mul_of_nonneg_left hh0dec0 (Real.exp_pos _).le
        _ = Kf' + 1 := by
            rw [mul_comm (Kf' + 1), ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    nlinarith only [h2, hA0]
  -- an upper bound of the leading scale
  have hplus : ∀ l : Fin m, jn ≤ l.val →
      0 ≤ (flagScales (layerChartExtension A) x₀ l).re ∧ (flagScales (layerChartExtension A) x₀ l).re ≤ Rej := by
    intro l hl
    have hl' : t.band ≤ l := Fin.le_def.mpr hl
    have h0 : 0 ≤ (flagScales (layerChartExtension A) x₀ l).re := le_trans (by linarith) (hReGe l hl')
    refine ⟨h0, ?_⟩
    rcases eq_or_lt_of_le hl' with heq | hlt
    · rw [← heq]
    · have hsum0 : ∀ q ∈ Finset.univ.filter (t.band < ·),
          0 ≤ (flagScales (layerChartExtension A) x₀ q).re :=
        fun q hq => le_trans (by linarith) (hReGe q (le_of_lt (Finset.mem_filter.mp hq).2))
      have hle : (flagScales (layerChartExtension A) x₀ l).re ≤
          ∑ q ∈ Finset.univ.filter (t.band < ·), (flagScales (layerChartExtension A) x₀ q).re :=
        Finset.single_le_sum hsum0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have hsW1 : 1 ≤ (T.test i).geometry.sideWeight := le_trans (by norm_num) (T.test i).geometry.sideWeight_large
      have hsum0' : 0 ≤ ∑ q ∈ Finset.univ.filter (t.band < ·), (flagScales (layerChartExtension A) x₀ q).re :=
        Finset.sum_nonneg hsum0
      have h1 : ∑ q ∈ Finset.univ.filter (t.band < ·), (flagScales (layerChartExtension A) x₀ q).re ≤
          (T.test i).geometry.sideWeight *
            ∑ q ∈ Finset.univ.filter (t.band < ·), (flagScales (layerChartExtension A) x₀ q).re := by
        nlinarith only [hsW1, hsum0']
      linarith
  have hZ0up : Z0 ≤ Real.exp K_B * Real.exp (mass * Rej) := by
    have hexpsum : ∑ l : Fin m, layerExponent A (2 : Fin (m + 3)) l *
        (flagScales (layerBaseExtension D) x₀ l).re ≤ mass * Rej := by
      have hpt : ∀ l : Fin m, layerExponent A (2 : Fin (m + 3)) l *
          (flagScales (layerBaseExtension D) x₀ l).re ≤ |layerExponent A (2 : Fin (m + 3)) l| * Rej := by
        intro l
        by_cases hl : jn ≤ l.val
        · obtain ⟨h0, h1⟩ := hplus l hl
          have h2 : layerExponent A (2 : Fin (m + 3)) l * (flagScales (layerBaseExtension D) x₀ l).re ≤
              |layerExponent A (2 : Fin (m + 3)) l| * (flagScales (layerBaseExtension D) x₀ l).re :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
          exact h2.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        · have hzero : layerExponent A (2 : Fin (m + 3)) l = 0 :=
            exponent_eq_zero_of_lt_flagFirstIndex l (by rw [hfi2]; omega)
          rw [hzero, zero_mul, abs_zero, zero_mul]
      have hsum := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin m))) => hpt l
      rw [← Finset.sum_mul] at hsum
      have hmass2 : ∑ l, |layerExponent A (2 : Fin (m + 3)) l| ≤ mass :=
        Finset.single_le_sum (f := fun t => ∑ l, |layerExponent A t l|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)
      have h3 := mul_le_mul_of_nonneg_right hmass2 hRej0
      linarith
    have hfacl : Real.exp (-K_B) / layerLeadCoeff A ≤
        ‖layerFactor Yb (2 : Fin (m + 3)) (complexOrdinaryPart x₀)‖ := by
      rw [lcFactorTwo, norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0]
      apply div_le_div_of_nonneg_right _ hA0.le
      apply Real.exp_le_exp.mpr
      have hB := hK_B (complexOrdinaryPart x₀) (Metric.ball_subset_ball (by linarith) hdom0r.2) (layerLeadNode A)
      have hre := Complex.abs_re_le_norm ((layerBaseExtension D).background (complexOrdinaryPart x₀) (layerLeadNode A))
      rw [Complex.neg_re]
      linarith [(abs_le.mp (hre.trans hB)).2]
    have hlow : Real.exp (-K_B) / layerLeadCoeff A * Real.exp (-(mass * Rej)) ≤
        ‖(layerBasePres X C word A 0 0).argument (2 : Fin (m + 3)) x₀‖ := by
      unfold FlagPresentation.argument
      rw [norm_mul, norm_flagShiftFrom_eq]
      have hs : (∑ l : Fin m, if 0 ≤ l.val then (layerBasePres X C word A 0 0).exponent (2 : Fin (m + 3)) l *
          (flagScales (layerBaseExtension D) x₀ l).re else 0) =
          ∑ l : Fin m, layerExponent A (2 : Fin (m + 3)) l * (flagScales (layerBaseExtension D) x₀ l).re :=
        Finset.sum_congr rfl fun l _ => if_pos (Nat.zero_le _)
      rw [hs, mul_comm (Real.exp (-K_B) / layerLeadCoeff A)]
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hfacl
        (div_nonneg (Real.exp_pos _).le hA0.le) (Real.exp_pos _).le
    have hZ0eq := hZh x₀
    rw [← hZ0] at hZ0eq
    rw [hZ0eq]
    have hden : 0 < layerLeadCoeff A * (Real.exp (-K_B) / layerLeadCoeff A * Real.exp (-(mass * Rej))) :=
      mul_pos hA0 (mul_pos (div_pos (Real.exp_pos _) hA0) (Real.exp_pos _))
    calc 1 / (layerLeadCoeff A * ‖(layerBasePres X C word A 0 0).argument (2 : Fin (m + 3)) x₀‖)
        ≤ 1 / (layerLeadCoeff A * (Real.exp (-K_B) / layerLeadCoeff A * Real.exp (-(mass * Rej)))) :=
          one_div_le_one_div_of_le hden (mul_le_mul_of_nonneg_left hlow hA0.le)
      _ = Real.exp K_B * Real.exp (mass * Rej) := by
          rw [Real.exp_neg, Real.exp_neg]
          have h1 := hA0.ne'
          have h2 := (Real.exp_pos K_B).ne'
          have h3 := (Real.exp_pos (mass * Rej)).ne'
          first | (field_simp; ring) | field_simp
  -- the radius of the bidisk
  have hCW1 : 1 ≤ Call * Rej ^ 2 := one_le_mul_of_one_le_of_one_le hCall1 hW1
  set Rb : ℝ := εall / ((Call * Rej ^ 2) ^ (m + 1) * (1 + Z0)) with hRb
  have hRbden : 0 < (Call * Rej ^ 2) ^ (m + 1) * (1 + Z0) :=
    mul_pos (pow_pos (by linarith) _) (by linarith)
  have hRbpos : 0 < Rb := div_pos hεall_pos hRbden
  have hRbF : Rb ≤ ε₁ / (C₀ * Rej ^ 2) ^ (m + 1) :=
    (polRadius_mono (m + 1) hεall_pos.le hεall1 hC₀ hCall0 hW1 hZ0pos.le).trans
      (polRadius_le_of_one (m + 1) hε₁.le hC₀ hW1 hZ0pos.le)
  have hRb1 : Rb ≤ 1 := by
    refine hRbF.trans ?_
    rw [div_le_one (pow_pos hCR0 _)]
    exact hε₁1.trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC₀ hW1))
  have hRbM : Rb ≤ (ε₂ / (1 + Z0)) / (C₀' * Rej ^ 2) ^ (m + 1) := by
    have h := polRadius_mono (m + 1) hεall_pos.le hεall2 hC₀' hCall0' hW1 hZ0pos.le
    rw [div_div, mul_comm (1 + Z0)]
    exact h
  have hRbP : Rb ≤ ε₀p / ((C₀p * Rej ^ 2) ^ (m + 1) *
      (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖)) :=
    polRadius_mono (m + 1) hεall_pos.le hεallP hC₀p hCallP hW1 hZ0pos.le
  -- facts at the points of the ball
  set Wσ : ℝ := max 1 (Kf' * Real.exp ((Rej + 1) * mass)) with hWσ
  have hWσ1 : 1 ≤ Wσ := le_max_left _ _
  have hWσpow : Wσ ^ NbP ≤ Wfix * Real.exp (NbP * mass * Rej) := by
    have h1 : Wσ ≤ max 1 (Kf' * Real.exp mass) * Real.exp (mass * Rej) := by
      have he1 : 1 ≤ Real.exp (mass * Rej) := Real.one_le_exp (mul_nonneg hmass0 hRej0)
      apply max_le
      · calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ max 1 (Kf' * Real.exp mass) * Real.exp (mass * Rej) :=
              mul_le_mul (le_max_left _ _) he1 zero_le_one (by positivity)
      · calc Kf' * Real.exp ((Rej + 1) * mass) = Kf' * Real.exp mass * Real.exp (mass * Rej) := by
              rw [mul_assoc, ← Real.exp_add]
              congr 2
              ring
          _ ≤ max 1 (Kf' * Real.exp mass) * Real.exp (mass * Rej) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    calc Wσ ^ NbP ≤ (max 1 (Kf' * Real.exp mass) * Real.exp (mass * Rej)) ^ NbP :=
          pow_le_pow_left₀ (by linarith) h1 NbP
      _ = Wfix * Real.exp (NbP * mass * Rej) := by
          rw [mul_pow, hWfix, ← Real.exp_nat_mul]
          congr 2
          ring
  have hpt : ∀ y, ‖y - x₀‖ < Rb →
      complexOrdinaryPart y ∈ Yb.ordinaryDomain ∧
      complexOrdinaryPart y ∈ Metric.ball (complexify b) (2 * layerChartRadius A) ∧
      layerBoundedPointAt Yb (complexOrdinaryPart y) ∈
        layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) ∧
      ‖Yb.clock.value (complexOrdinaryPart y)‖ ≤ K₀' ∧
      (∀ s : Fin (m + 3), jn ≤ flagFirstIndex (layerExponent A s) →
        ‖(layerBasePres X C word A 0 0).argument s y‖ ≤ δ) ∧
      (∀ s : Fin (m + 3), ‖(layerBasePres X C word A 0 0).shifted jn s y‖ ≤ Wσ) ∧
      ‖(layerBasePres X C word A 0 0).argument (2 : Fin (m + 3)) y‖ ≤
        Kf' * Real.exp mass * Real.exp (-(3 / 4 * (μ₂ * Rej))) + Real.exp (-(3 / 4 * (μ₂ * Rej))) ∧
      ‖Zl y - Zl x₀‖ ≤ El := by
    intro y hy
    obtain ⟨hdom, hball2, hbox, -, hsmove, hargs, -⟩ := hfacts y (lt_of_lt_of_le hy hRbF)
    have hordR : complexOrdinaryPart y ∈ (Yb.restrict (2 * layerChartRadius A) h2ρc).ordinaryDomain :=
      LayerChartData.mem_restrict_ordinaryDomain Yb _ h2ρc hdom hball2
    have hclock : ‖Yb.clock.value (complexOrdinaryPart y)‖ ≤ K₀' := (hK₀ _ hordR).trans (le_max_left _ _)
    have hreB : ∀ l : Fin m, jn ≤ l.val → |(flagScales (layerBaseExtension D) y l).re| ≤ Rej + 1 := by
      intro l hl
      have hl' : t.band ≤ l := Fin.le_def.mpr hl
      have h1 := hsmove l hl'
      have h' : |(flagScales (layerBaseExtension D) y l).re -
          (flagScales (layerBaseExtension D) x₀ l).re| ≤ ε₁ := by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans h1
      obtain ⟨h0, hle⟩ := hplus l hl
      have h0' : 0 ≤ (flagScales (layerBaseExtension D) x₀ l).re := h0
      have hle' : (flagScales (layerBaseExtension D) x₀ l).re ≤ Rej := hle
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp h').1, (abs_le.mp h').2]
    have hshj : ∀ s : Fin (m + 3), ‖(layerBasePres X C word A 0 0).shifted jn s y‖ ≤ Wσ := by
      intro s
      have hfs : ‖(layerBasePres X C word A 0 0).factor s (complexOrdinaryPart y)‖ ≤ Kf' :=
        (hKfac _ hordR s).trans (le_max_left _ _)
      have h := FlagPresentation.norm_shifted_le_crude (layerBasePres X C word A 0 0) jn s y Kf'
        (Rej + 1) (by linarith) hfs hreB
      have hm : ∑ l, |(layerBasePres X C word A 0 0).exponent s l| ≤ mass :=
        Finset.single_le_sum (f := fun t => ∑ l, |layerExponent A t l|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)
      refine h.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hm (by linarith))) hKf'0).trans (le_max_right _ _))
    -- `h₀` decays at `y`
    have hpert : ∑ l : Fin m, layerExponent A (2 : Fin (m + 3)) l * (flagScales (layerBaseExtension D) x₀ l).re -
        mass * ε₁ ≤ ∑ l : Fin m, layerExponent A (2 : Fin (m + 3)) l * (flagScales (layerBaseExtension D) y l).re := by
      have hterm : ∀ l : Fin m, layerExponent A (2 : Fin (m + 3)) l * (flagScales (layerBaseExtension D) x₀ l).re -
          |layerExponent A (2 : Fin (m + 3)) l| * ε₁ ≤
          layerExponent A (2 : Fin (m + 3)) l * (flagScales (layerBaseExtension D) y l).re := by
        intro l
        by_cases hl : jn ≤ l.val
        · have h1 := hsmove l (Fin.le_def.mpr hl)
          have h' : |(flagScales (layerBaseExtension D) y l).re -
              (flagScales (layerBaseExtension D) x₀ l).re| ≤ ε₁ := by
            rw [← Complex.sub_re]
            exact (Complex.abs_re_le_norm _).trans h1
          have h2 : |layerExponent A (2 : Fin (m + 3)) l * ((flagScales (layerBaseExtension D) y l).re -
              (flagScales (layerBaseExtension D) x₀ l).re)| ≤ |layerExponent A (2 : Fin (m + 3)) l| * ε₁ := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left h' (abs_nonneg _)
          have h3 := neg_abs_le (layerExponent A (2 : Fin (m + 3)) l * ((flagScales (layerBaseExtension D) y l).re -
            (flagScales (layerBaseExtension D) x₀ l).re))
          linarith
        · have hzero : layerExponent A (2 : Fin (m + 3)) l = 0 :=
            exponent_eq_zero_of_lt_flagFirstIndex l (by rw [hfi2]; omega)
          rw [hzero]
          simp
      have hsum := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin m))) => hterm l
      have hrw : ∑ l, (layerExponent A (2 : Fin (m + 3)) l * (flagScales (layerBaseExtension D) x₀ l).re -
          |layerExponent A (2 : Fin (m + 3)) l| * ε₁) =
          ∑ l, layerExponent A (2 : Fin (m + 3)) l * (flagScales (layerBaseExtension D) x₀ l).re -
            (∑ l, |layerExponent A (2 : Fin (m + 3)) l|) * ε₁ := by
        rw [Finset.sum_sub_distrib, Finset.sum_mul]
      rw [hrw] at hsum
      have hmass2 : ∑ l, |layerExponent A (2 : Fin (m + 3)) l| ≤ mass :=
        Finset.single_le_sum (f := fun t => ∑ l, |layerExponent A t l|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)
      have : (∑ l, |layerExponent A (2 : Fin (m + 3)) l|) * ε₁ ≤ mass * ε₁ :=
        mul_le_mul_of_nonneg_right hmass2 hε₁.le
      linarith
    have hfsy : ‖(layerBasePres X C word A 0 0).factor (2 : Fin (m + 3)) (complexOrdinaryPart y)‖ ≤ Kf' :=
      (hKfac _ hordR 2).trans (le_max_left _ _)
    have hh0y := FlagPresentation.norm_argument_le (layerBasePres X C word A 0 0) (2 : Fin (m + 3)) y Kf'
      (3 / 4 * (μ₂ * Rej) - mass) hfsy (by
        have : mass * ε₁ ≤ mass := by nlinarith only [hmass0, hε₁1, hε₁]
        have hlow2' : 3 / 4 * (μ₂ * Rej) ≤ ∑ l : Fin m, layerExponent A (2 : Fin (m + 3)) l *
            (flagScales (layerBaseExtension D) x₀ l).re := hlow2
        show 3 / 4 * (μ₂ * Rej) - mass ≤ ∑ l : Fin m, layerExponent A (2 : Fin (m + 3)) l *
            (flagScales (layerBaseExtension D) y l).re
        linarith)
    have hh0y' : ‖(layerBasePres X C word A 0 0).argument (2 : Fin (m + 3)) y‖ ≤
        Kf' * Real.exp mass * Real.exp (-(3 / 4 * (μ₂ * Rej))) + Real.exp (-(3 / 4 * (μ₂ * Rej))) := by
      refine hh0y.trans ?_
      have he : Kf' * Real.exp (-(3 / 4 * (μ₂ * Rej) - mass)) = Kf' * Real.exp mass * Real.exp (-(3 / 4 * (μ₂ * Rej))) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [he]
      linarith [Real.exp_pos (-(3 / 4 * (μ₂ * Rej)))]
    -- the leading scale moves by at most `El`
    have hy' : ‖y - x₀‖ < (ε₂ / (1 + Z0)) / (C₀' * Rej ^ 2) ^ (m + 1) := lt_of_lt_of_le hy hRbM
    have hεZ : 0 < ε₂ / (1 + Z0) := div_pos hε₂pos (by linarith)
    have hεZ1 : ε₂ / (1 + Z0) ≤ ε₂ := div_le_self hε₂pos.le (by linarith)
    obtain ⟨-, -, -, hbg, -, hsc, -⟩ := hmot' t.band (Rej ^ 2) (ε₂ / (1 + Z0)) hW1 hεZ
      (hεZ1.trans hε₂1) x₀ y hdom0r.2 (fun l hl => hnorm l hl) hy'
    have hZ := hlead (ε₂ / (1 + Z0)) x₀ y hεZ.le
      ((mul_le_mul_of_nonneg_right hεZ1 hC₁.le).trans hε₂C) hbg (fun l hl => hsc l (Fin.le_def.mpr hl))
    have hZle : C₁ * (ε₂ / (1 + Z0)) * ‖flagScales (layerBaseExtension D) x₀ (layerLeadNode A)‖ ≤ El := by
      have hZ0' : ‖flagScales (layerBaseExtension D) x₀ (layerLeadNode A)‖ = Z0 := rfl
      rw [hZ0', hEl]
      have hq : ε₂ / (1 + Z0) * Z0 ≤ ε₂ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hZ0pos])]
        exact mul_le_mul_of_nonneg_left (by linarith only []) hε₂pos.le
      calc C₁ * (ε₂ / (1 + Z0)) * Z0 = C₁ * (ε₂ / (1 + Z0) * Z0) := by ring
        _ ≤ C₁ * ε₂ := mul_le_mul_of_nonneg_left hq hC₁.le
    exact ⟨hdom, hball2, hbox, hclock, hargs, hshj, hh0y', hZ.trans hZle⟩
  -- `x₀` lies in the prefix domain of band `j`
  have hcoords0 : ∀ s, ‖((layerPresentation X C word (layerChartData A) 0 0).pointAt jn x₀).1 s‖ ≤ δ := by
    intro s
    unfold FlagPresentation.pointAt
    by_cases hE : (layerPresentation X C word (layerChartData A) 0 0).Early jn s
    · simp only [hE, if_true, norm_zero]
      exact hδpos.le
    · simp only [hE, if_false]
      have hfi : jn ≤ flagFirstIndex (layerExponent A s) := by
        have : ¬ flagFirstIndex (layerExponent A s) < jn := hE
        omega
      exact hargs0 s hfi
  have hdomX : x₀ ∈ layerPrefixDomain X C word (layerChartData A) jn := by
    have hm0 : 0 ≤ layerBoxMargin B A := le_max_left 0 _
    obtain ⟨g1, g2, g3, g4⟩ := hbox0.2
    have := B.amplitude_positive
    have := B.input_positive
    have := B.parameter_positive
    refine ⟨⟨hbox0.1, hbox0.1, ?_, ?_⟩, ?_⟩
    · show layerBoundedPointAt (layerChartData A) (complexOrdinaryPart x₀) ∈
        layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · have hΘ := norm_layerTheta_le (layerChartData A)
        ((layerPresentation X C word (layerChartData A) 0 0).pointAt jn x₀) δ K₀' hcoords0 hcl0
      rw [← hSr] at hΘ
      exact lt_of_le_of_lt hΘ (by linarith)
    · show layerBoundedPointAt (layerChartData A) (complexOrdinaryPart x₀) ∈
        layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨hPana, hPdiag, -⟩ := hbP (Rej ^ 2) (Rej ^ 2) hW1 (by positivity) x₀ hdomX
    (fun l hl => hnorm l hl) (fun l hl => (Complex.abs_re_le_norm _).trans (hnorm l hl)) hZ0one
    (fun s _ => (hcoords0 s).trans (by linarith))
  -- the polarized remainder
  set Gr : ComplexSpace (n + k) × ComplexSpace (n + k) → ℂ := fun p =>
    layerPolarizedPrefix X C word A jn hjn.le α p - ∑ d ∈ Finset.range (Dt + 1),
      (layerPresentation X C word (layerChartData A) κ d).extract jn hjn.le α p.1 with hGr
  have hbid : ∀ p ∈ Metric.ball (x₀, star x₀) Rb, ‖p.1 - x₀‖ < Rb ∧ ‖star p.2 - x₀‖ < Rb := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
    refine ⟨by simpa [dist_eq_norm] using hp.1, ?_⟩
    have h2 := hp.2
    rw [dist_eq_norm] at h2
    have he : star p.2 - x₀ = star (p.2 - star x₀) := by rw [star_sub, star_star]
    rw [he, norm_star]
    exact h2
  have hcoordsP : ∀ y, ‖y - x₀‖ < Rb → ∀ (κ' d' : ℕ) (s : Fin (m + 3)),
      ‖((layerBasePres X C word A κ' d').pointAt jn y).1 s‖ ≤ δ := by
    intro y hy κ' d' s
    unfold FlagPresentation.pointAt
    by_cases hE : (layerBasePres X C word A κ' d').Early jn s
    · simp only [hE, if_true, norm_zero]
      exact hδpos.le
    · simp only [hE, if_false]
      have hfi : jn ≤ flagFirstIndex (layerExponent A s) := by
        have : ¬ flagFirstIndex (layerExponent A s) < jn := hE
        omega
      exact (hpt y hy).2.2.2.2.1 s hfi
  have hxjP : ∀ y, ‖y - x₀‖ < Rb → ∀ κ' d' : ℕ, y ∈ (layerBasePres X C word A κ' d').extractDomain jn := by
    intro y hy κ' d'
    obtain ⟨hdom1, -, hbox1, hcl1, -⟩ := hpt y hy
    refine ⟨hdom1, hdom1, ?_, ?_⟩
    · show layerBoundedPointAt Yb (complexOrdinaryPart y) ∈
        layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)
      obtain ⟨g1, g2, g3, g4⟩ := hbox1
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith [norm_nonneg (layerBoundedPointAt Yb (complexOrdinaryPart y)).1]
      · linarith [norm_nonneg (layerBoundedPointAt Yb (complexOrdinaryPart y)).2.1]
      · linarith [norm_nonneg ((layerBoundedPointAt Yb (complexOrdinaryPart y)).2.2.1 -
          (S.base.stateCenter : ℂ))]
      · linarith [norm_nonneg ((layerBoundedPointAt Yb (complexOrdinaryPart y)).2.2.2 -
          complexify S.base.parameterCenter)]
    · have hΘ := norm_layerTheta_le Yb ((layerBasePres X C word A κ' d').pointAt jn y) δ K₀'
        (hcoordsP y hy κ' d') hcl1
      rw [← hSr] at hΘ
      exact lt_of_le_of_lt hΘ (by linarith)
  have hGana : AnalyticOnNhd ℂ Gr (Metric.ball (x₀, star x₀) Rb) := by
    intro p hp
    have hp1 := (hbid p hp).1
    show AnalyticAt ℂ (fun p => layerPolarizedPrefix X C word A jn hjn.le α p - ∑ d ∈ Finset.range (Dt + 1),
      (layerPresentation X C word (layerChartData A) κ d).extract jn hjn.le α p.1) p
    apply AnalyticAt.sub (hPana p (Metric.ball_subset_ball hRbP hp))
    refine Finset.analyticAt_fun_sum _ fun d _ => ?_
    exact AnalyticAt.comp (g := (layerBasePres X C word A κ d).extract jn hjn.le α) (f := Prod.fst)
      ((layerBasePres X C word A κ d).analyticOnNhd_extract jn hjn.le α p.1 (hxjP p.1 hp1 κ d)) analyticAt_fst
  have hdiag : ∀ x ∈ Metric.ball x₀ Rb, (fun x =>
      layerPrefixValue X C word (layerChartData A) t.band.val t.band.isLt.le t.prefixValues x -
        ∑ d ∈ Finset.range (Dt + 1), (layerPresentation X C word (layerChartData A)
          (layerCharge A t.prefixValues) d).extract t.band.val t.band.isLt.le t.prefixValues x) x = Gr (x, star x) := by
    intro x hx
    show _ - _ = layerPolarizedPrefix X C word A jn hjn.le α (x, star x) - _
    rw [← hPdiag x (Metric.ball_subset_ball hRbP hx)]
  -- the bound on the bidisk
  have hGbound : ∀ p ∈ Metric.ball (x₀, star x₀) Rb,
      ‖Gr p‖ ≤ Mr * Real.exp (-((max 0 t.budget + nmax * mass + 1) * Rej)) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := hbid p hp
    obtain ⟨hdom1, hball1, hbox1, hcl1, hargs1, hshj1, hh0y1, hZ1⟩ := hpt p.1 hp1
    have hZ2 := (hpt (star p.2) hp2).2.2.2.2.2.2.2
    set w : ℂ := (Zl p.1 * star (Zl (star p.2))) ^ (1 / 2 : ℂ) with hw
    have hsq : ‖w - (Z0 : ℂ)‖ ≤ 3 * El :=
      polarized_sqrt_close (Zl p.1) (Zl (star p.2)) (Zl x₀) Z0 El rfl hZ0pos hEl0 (by linarith) hZ1 hZ2
    set v : ℂ := (pκ : ℂ) * ((layerLeadCoeff A : ℂ) * w) with hv
    have hvim : v.im = pκ * layerLeadCoeff A * w.im := by
      rw [hv]
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hvre : v.re = pκ * layerLeadCoeff A * w.re := by
      rw [hv]
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hwim : |w.im| ≤ 3 * El := by
      have h := Complex.abs_im_le_norm (w - (Z0 : ℂ))
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
      exact h.trans hsq
    have hwre : Z0 - 3 * El ≤ w.re ∧ w.re ≤ Z0 + 3 * El := by
      have h := Complex.abs_re_le_norm (w - (Z0 : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re] at h
      have h' := abs_le.mp (h.trans hsq)
      constructor <;> linarith [h'.1, h'.2]
    have hpA0 : 0 ≤ pκ * layerLeadCoeff A := hpA.le
    have hvim' : |v.im| ≤ Real.pi / 4 := by
      rw [hvim, abs_mul, abs_of_nonneg hpA0]
      calc pκ * layerLeadCoeff A * |w.im| ≤ pκ * layerLeadCoeff A * (3 * El) :=
            mul_le_mul_of_nonneg_left hwim hpA0
        _ = 3 * (pκ * layerLeadCoeff A) * El := by ring
        _ ≤ Real.pi / 4 := hElπ
    set Λ : ℝ := 3 / 2 * layerLeadCoeff A * ‖Zl p.1‖ with hΛ
    have hZp1 : Z0 - El ≤ ‖Zl p.1‖ := by
      have h1 := norm_le_insert' (Zl x₀) (Zl p.1)
      have h2 : ‖Zl x₀ - Zl p.1‖ ≤ El := by rw [norm_sub_rev]; exact hZ1
      have h3 : ‖Zl x₀‖ = Z0 := rfl
      linarith
    have hΛ1 : 1 ≤ Λ := by
      have h1 : layerLeadCoeff A * (Z0 - El) ≤ layerLeadCoeff A * ‖Zl p.1‖ :=
        mul_le_mul_of_nonneg_left hZp1 hA0.le
      have h2 : El ≤ Z0 / 24 := by linarith
      have h3 : layerLeadCoeff A * El ≤ layerLeadCoeff A * (Z0 / 24) := mul_le_mul_of_nonneg_left h2 hA0.le
      rw [hΛ]
      linarith only [h1, h3, hAZ2]
    have hvre' : v.re ≤ 9 / 8 * pκ * Λ := by
      rw [hvre, hΛ]
      have h3 : w.re ≤ 27 / 16 * ‖Zl p.1‖ := by linarith only [hwre.2, hZp1, hZ0big, hEl0]
      have h4 := mul_le_mul_of_nonneg_left h3 hpA0
      linarith only [h4]
    have h2Λ : (4 / 3) * ‖(layerBasePres X C word A 0 0).argument (2 : Fin (m + 3)) p.1‖ = 2 / Λ := by
      have hz := hZlpos p.1
      rw [hh0 p.1, hΛ]
      have h1 := hz.ne'
      have h2 := hA0.ne'
      first | (field_simp; ring) | field_simp
    -- the real part of the weight argument is large
    have hvreLo : 2 * c₁ * Real.exp (3 / 4 * μ₂ * Rej) ≤ v.re := by
      rw [hvre]
      have h1 : Z0 / 2 ≤ w.re := by linarith only [hwre.1, hZ0big, hEl0]
      have h2 : layerLeadCoeff A * (Z0 / 2) ≥ Real.exp (3 / 4 * (μ₂ * Rej)) / (Kf' + 1) / 2 := by
        have := mul_le_mul_of_nonneg_left hZ0lo hA0.le
        have he : layerLeadCoeff A * (Real.exp (3 / 4 * (μ₂ * Rej)) / (layerLeadCoeff A * (Kf' + 1))) =
            Real.exp (3 / 4 * (μ₂ * Rej)) / (Kf' + 1) := by
          have := hA0.ne'
          have := hKf'1.ne'
          first | (field_simp; ring) | field_simp
        rw [he] at this
        linarith
      have h3 : pκ * layerLeadCoeff A * (Z0 / 2) ≤ pκ * layerLeadCoeff A * w.re :=
        mul_le_mul_of_nonneg_left h1 hpA0
      have h4 : 2 * c₁ * Real.exp (3 / 4 * μ₂ * Rej) = pκ * (Real.exp (3 / 4 * (μ₂ * Rej)) / (Kf' + 1) / 2) := by
        rw [hc₁, show 3 / 4 * μ₂ * Rej = 3 / 4 * (μ₂ * Rej) by ring]
        have := hKf'1.ne'
        first | (field_simp; ring) | field_simp
      rw [h4]
      have h5 : pκ * (Real.exp (3 / 4 * (μ₂ * Rej)) / (Kf' + 1) / 2) ≤ pκ * (layerLeadCoeff A * (Z0 / 2)) :=
        mul_le_mul_of_nonneg_left h2 hp0.le
      linarith only [h3, h5]
    have hstar := hRstar Rej hRejStar
    have hvDt : Kt / Real.sqrt 2 * Rej + Dt ≤ v.re - Dt + Dt := by
      have hc1e : 0 ≤ c₁ * Real.exp (3 / 4 * μ₂ * Rej) := mul_nonneg hc₁pos.le (Real.exp_pos _).le
      linarith only [hvreLo, hstar, hc1e, hmass0]
    have hvDt' : Kt * Rej ≤ Real.sqrt 2 * (v.re - Dt) := by
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h1 : Kt / Real.sqrt 2 * Rej ≤ v.re - Dt := by linarith only [hvDt]
      have h2 := mul_le_mul_of_nonneg_left h1 hs2.le
      have h3 : Real.sqrt 2 * (Kt / Real.sqrt 2 * Rej) = Kt * Rej := by
        have := hs2.ne'
        first | (field_simp; ring) | field_simp
      linarith only [h2, h3]
    -- the extraction bounds at `p.1`
    have hord2 : complexOrdinaryPart p.1 ∈ Y2.ordinaryDomain :=
      LayerChartData.mem_restrict_ordinaryDomain Yb _ h2ρc hdom1 hball1
    have hΘ2 : ∀ d' : ℕ, ‖layerTheta Y2 ((layerPresentation X C word Y2 κ d').pointAt jn p.1)‖ ≤ 1 / 4 := by
      intro d'
      have hΘ := norm_layerTheta_le Y2 ((layerPresentation X C word Y2 κ d').pointAt jn p.1) δ K₀'
        (hcoordsP p.1 hp1 κ d') hcl1
      rw [← hSr] at hΘ
      linarith
    have hslot : ((layerPresentation X C word Y2 0 0).pointAt jn p.1).1 (2 : Fin (m + 3)) =
        (layerBasePres X C word A 0 0).argument (2 : Fin (m + 3)) p.1 :=
      lcPointAtFst X C word Y2 0 0 jn p.1 2 (by rw [hfi2]; omega)
    have hext : ∀ d : ℕ, ‖(layerPresentation X C word (layerChartData A) κ d).extract jn hjn.le α p.1‖ ≤
        CbP * Wσ ^ NbP * (1 + d : ℝ) ^ NbP * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d := by
      intro d
      have h := hextP d p.1 Wσ hWσ1 hord2 hbox1 (hΘ2 d) (fun s => hshj1 s)
      rw [hslot, h2Λ] at h
      exact h
    -- the weights
    have hvd : ∀ d : ℕ, |(v - (d : ℂ)).im| ≤ Real.pi / 4 := fun d => by simpa using hvim'
    have hw2 : ∀ d : ℕ, 0 ≤ ‖analyticStepC (v - d)‖ ∧ ‖analyticStepC (v - d)‖ ≤ 2 := fun d =>
      ⟨norm_nonneg _, norm_analyticStepC_le (hvd d)⟩
    have hdec : ∀ d : ℕ, v.re ≤ d →
        ‖analyticStepC (v - d)‖ ≤ 2 * Real.exp (Real.sqrt 2 * Real.sinh (v.re - d)) := by
      intro d hd
      have hre' : (v - (d : ℂ)).re ≤ 0 := by
        simp only [Complex.sub_re, Complex.natCast_re]
        linarith
      have h := norm_analyticStepC_le_of_re_nonpos (hvd d) hre'
      simpa using h
    obtain ⟨hsumT, -⟩ := hSP Λ v hΛ1 hvim' hvre'
    obtain ⟨hsumTail, htail⟩ := hStail Λ v.re (fun d => ‖analyticStepC (v - d)‖) hΛ1 hvre' hw2 hdec
    -- the series of the parent
    set f : ℕ → ℂ := fun d => analyticStepC (v - d) *
      (layerPresentation X C word (layerChartData A) κ d).extract jn hjn.le α p.1 with hf
    have hfn : ∀ d : ℕ, ‖f d‖ ≤ CbP * Wσ ^ NbP * ((1 + d : ℝ) ^ NbP * Gg ^ (d + 1) * (d.factorial : ℝ) *
        (2 / Λ) ^ d * ‖analyticStepC (v - d)‖) := by
      intro d
      rw [hf, norm_mul]
      calc ‖analyticStepC (v - d)‖ * ‖(layerPresentation X C word (layerChartData A) κ d).extract jn hjn.le α p.1‖
          ≤ ‖analyticStepC (v - d)‖ * (CbP * Wσ ^ NbP * (1 + d : ℝ) ^ NbP * Gg ^ (d + 1) *
              (d.factorial : ℝ) * (2 / Λ) ^ d) := mul_le_mul_of_nonneg_left (hext d) (norm_nonneg _)
        _ = CbP * Wσ ^ NbP * ((1 + d : ℝ) ^ NbP * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d *
              ‖analyticStepC (v - d)‖) := by ring
    have hsumf : Summable f := Summable.of_norm_bounded (hsumT.mul_left (CbP * Wσ ^ NbP)) hfn
    have hPser : layerPolarizedPrefix X C word A jn hjn.le α p = ∑' d : ℕ, f d := rfl
    -- split at the degree `Dt`
    have hfin : HasSum (fun d => if d ∈ Finset.range (Dt + 1) then f d else 0)
        (∑ d ∈ Finset.range (Dt + 1), f d) := by
      have h : HasSum (fun d => if d ∈ Finset.range (Dt + 1) then f d else 0)
          (∑ d ∈ Finset.range (Dt + 1), (if d ∈ Finset.range (Dt + 1) then f d else 0)) :=
        hasSum_sum_of_ne_finset_zero (fun d hd => by simp [hd])
      convert h using 1
      exact Finset.sum_congr rfl fun d hd => by simp [hd]
    have htl : HasSum (fun d : ℕ => if Dt < d then f d else 0)
        (layerPolarizedPrefix X C word A jn hjn.le α p - ∑ d ∈ Finset.range (Dt + 1), f d) := by
      have h := hsumf.hasSum.sub hfin
      rw [← hPser] at h
      convert h using 1
      funext d
      by_cases hd : Dt < d
      · have hd' : d ∉ Finset.range (Dt + 1) := by simp; omega
        simp [hd, hd']
      · have hd' : d ∈ Finset.range (Dt + 1) := by simp; omega
        simp [hd, hd']
    have hgtail : HasSum (fun d : ℕ => CbP * Wσ ^ NbP * (if Dt < d then (1 + d : ℝ) ^ NbP * Gg ^ (d + 1) *
        (d.factorial : ℝ) * (2 / Λ) ^ d * ‖analyticStepC (v - d)‖ else 0))
        (CbP * Wσ ^ NbP * ∑' d : ℕ, (if Dt < d then (1 + d : ℝ) ^ NbP * Gg ^ (d + 1) *
          (d.factorial : ℝ) * (2 / Λ) ^ d * ‖analyticStepC (v - d)‖ else 0)) :=
      hsumTail.hasSum.mul_left _
    have htlb : ‖layerPolarizedPrefix X C word A jn hjn.le α p - ∑ d ∈ Finset.range (Dt + 1), f d‖ ≤
        CbP * Wσ ^ NbP * (Stail * (2 / Λ) ^ (Dt + 1)) := by
      refine (htl.norm_le_of_bounded hgtail fun d => ?_).trans ?_
      · by_cases hd : Dt < d
        · simp only [hd, if_true]
          exact hfn d
        · simp only [hd, if_false, norm_zero]
          exact le_of_eq (by ring)
      · exact mul_le_mul_of_nonneg_left htail (mul_nonneg hCbP0 (pow_nonneg (by linarith) _))
    -- the finite part: the weights are doubly exponentially close to one
    have hfinb : ‖∑ d ∈ Finset.range (Dt + 1), (analyticStepC (v - d) - 1) *
        (layerPresentation X C word (layerChartData A) κ d).extract jn hjn.le α p.1‖ ≤
        CbP * Wσ ^ NbP * (CF * Real.exp (-(Kt * Rej))) := by
      refine (norm_sum_le _ _).trans ?_
      have hb : ∀ d ∈ Finset.range (Dt + 1), ‖(analyticStepC (v - d) - 1) *
          (layerPresentation X C word (layerChartData A) κ d).extract jn hjn.le α p.1‖ ≤
          2 * Real.exp (-(Kt * Rej)) * (CbP * Wσ ^ NbP * ((1 + Dt : ℝ) ^ NbP * Gm ^ (Dt + 1) *
            (Dt.factorial : ℝ) * 2 ^ Dt)) := by
        intro d hd
        have hdD : d ≤ Dt := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        have hdDr : (d : ℝ) ≤ Dt := by exact_mod_cast hdD
        rw [norm_mul]
        have hKR0 : 0 ≤ Kt / Real.sqrt 2 * Rej :=
          mul_nonneg (div_nonneg hKt0 (Real.sqrt_nonneg 2)) hRej0
        have hre0 : 0 ≤ (v - (d : ℂ)).re := by
          simp only [Complex.sub_re, Complex.natCast_re]
          linarith
        have h1 := norm_analyticStepC_sub_one_le (hvd d) hre0
        have hsinh : (v - (d : ℂ)).re ≤ Real.sinh (v - (d : ℂ)).re := Real.self_le_sinh_iff.mpr hre0
        have hvd' : (v - (d : ℂ)).re = v.re - d := by simp
        have h2 : 2 * Real.exp (-(Real.sqrt 2 * Real.sinh (v - (d : ℂ)).re)) ≤ 2 * Real.exp (-(Kt * Rej)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr
          have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
          have h3 : Real.sqrt 2 * (v.re - Dt) ≤ Real.sqrt 2 * Real.sinh (v - (d : ℂ)).re := by
            apply mul_le_mul_of_nonneg_left _ hs2
            rw [hvd'] at hsinh ⊢
            linarith
          linarith only [h3, hvDt']
        have hΛ2 : 0 ≤ 2 / Λ ∧ 2 / Λ ≤ 2 := ⟨div_nonneg (by norm_num) (by linarith),
          div_le_self (by norm_num) hΛ1⟩
        have h4 : ‖(layerPresentation X C word (layerChartData A) κ d).extract jn hjn.le α p.1‖ ≤
            CbP * Wσ ^ NbP * ((1 + Dt : ℝ) ^ NbP * Gm ^ (Dt + 1) * (Dt.factorial : ℝ) * 2 ^ Dt) := by
          refine (hext d).trans ?_
          have hCW0 : 0 ≤ CbP * Wσ ^ NbP := mul_nonneg hCbP0 (pow_nonneg (by linarith) _)
          have e1 : (1 + d : ℝ) ^ NbP ≤ (1 + Dt : ℝ) ^ NbP := pow_le_pow_left₀ (by positivity) (by linarith) _
          have e2 : Gg ^ (d + 1) ≤ Gm ^ (Dt + 1) :=
            (pow_le_pow_left₀ hGg0.le (le_max_left _ _) _).trans (pow_le_pow_right₀ hGm1 (by omega))
          have e3 : (d.factorial : ℝ) ≤ (Dt.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hdD
          have e4 : (2 / Λ) ^ d ≤ 2 ^ Dt :=
            (pow_le_pow_left₀ hΛ2.1 hΛ2.2 d).trans (pow_le_pow_right₀ (by norm_num) hdD)
          calc CbP * Wσ ^ NbP * (1 + d : ℝ) ^ NbP * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d
              = CbP * Wσ ^ NbP * ((1 + d : ℝ) ^ NbP * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d) := by ring
            _ ≤ CbP * Wσ ^ NbP * ((1 + Dt : ℝ) ^ NbP * Gm ^ (Dt + 1) * (Dt.factorial : ℝ) * 2 ^ Dt) := by
                apply mul_le_mul_of_nonneg_left _ hCW0
                apply mul_le_mul (mul_le_mul (mul_le_mul e1 e2 (pow_nonneg hGg0.le _) (by positivity))
                  e3 (Nat.cast_nonneg _) (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))) e4
                  (pow_nonneg hΛ2.1 _)
                exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) (Nat.cast_nonneg _)
        exact mul_le_mul (h1.trans h2) h4 (norm_nonneg _) (by positivity)
      refine (Finset.sum_le_sum hb).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hCF]
      apply le_of_eq
      push_cast
      ring
    -- the two parts together
    have hsplit : Gr p = ∑ d ∈ Finset.range (Dt + 1), (analyticStepC (v - d) - 1) *
          (layerPresentation X C word (layerChartData A) κ d).extract jn hjn.le α p.1 +
        (layerPolarizedPrefix X C word A jn hjn.le α p - ∑ d ∈ Finset.range (Dt + 1), f d) := by
      show layerPolarizedPrefix X C word A jn hjn.le α p - ∑ d ∈ Finset.range (Dt + 1),
        (layerPresentation X C word (layerChartData A) κ d).extract jn hjn.le α p.1 = _
      rw [hf]
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
      ring
    have hΛpow : (2 / Λ) ^ (Dt + 1) ≤ Ch * Real.exp (-(Kt * Rej)) := by
      have h1 : 2 / Λ ≤ (4 / 3) * (Kf' * Real.exp mass + 1) * Real.exp (-(3 / 4 * (μ₂ * Rej))) := by
        rw [← h2Λ]
        have := hh0y1
        linarith only [this]
      have h2 : (2 / Λ) ^ (Dt + 1) ≤ ((4 / 3) * (Kf' * Real.exp mass + 1) *
          Real.exp (-(3 / 4 * (μ₂ * Rej)))) ^ (Dt + 1) :=
        pow_le_pow_left₀ (div_nonneg (by norm_num) (by linarith)) h1 _
      refine h2.trans ?_
      rw [mul_pow, hCh, ← Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ hCh0
      apply Real.exp_le_exp.mpr
      have h3 : Kt * Rej ≤ (Dt + 1 : ℝ) * (3 / 4 * μ₂) * Rej := mul_le_mul_of_nonneg_right hDtμ hRej0
      push_cast
      nlinarith only [h3]
    calc ‖Gr p‖ ≤ CbP * Wσ ^ NbP * (CF * Real.exp (-(Kt * Rej))) +
          CbP * Wσ ^ NbP * (Stail * (2 / Λ) ^ (Dt + 1)) := by
          rw [hsplit]
          exact (norm_add_le _ _).trans (add_le_add hfinb htlb)
      _ ≤ CbP * Wσ ^ NbP * (CF * Real.exp (-(Kt * Rej))) +
          CbP * Wσ ^ NbP * (Stail * (Ch * Real.exp (-(Kt * Rej)))) := by
          apply add_le_add le_rfl
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΛpow hStail0)
            (mul_nonneg hCbP0 (pow_nonneg (by linarith) _))
      _ = CbP * Wσ ^ NbP * (Stail * Ch + CF) * Real.exp (-(Kt * Rej)) := by ring
      _ ≤ CbP * (Wfix * Real.exp (NbP * mass * Rej)) * (Stail * Ch + CF) * Real.exp (-(Kt * Rej)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_right _ (add_nonneg (mul_nonneg hStail0 hCh0) hCF0)
          exact mul_le_mul_of_nonneg_left hWσpow hCbP0
      _ = Mr * Real.exp (-((max 0 t.budget + nmax * mass + 1) * Rej)) := by
          have hexpeq : Real.exp (NbP * mass * Rej) * Real.exp (-(Kt * Rej)) =
              Real.exp (-((max 0 t.budget + nmax * mass + 1) * Rej)) := by
            rw [← Real.exp_add]
            congr 1
            rw [hKt]
            ring
          calc CbP * (Wfix * Real.exp (NbP * mass * Rej)) * (Stail * Ch + CF) * Real.exp (-(Kt * Rej))
              = CbP * Wfix * (Stail * Ch + CF) *
                  (Real.exp (NbP * mass * Rej) * Real.exp (-(Kt * Rej))) := by ring
            _ = Mr * Real.exp (-((max 0 t.budget + nmax * mass + 1) * Rej)) := by rw [hexpeq, hMr]
  -- Cauchy estimates through the polarization
  have hlen : word'.length ≤ nmax := Finset.le_sup hword
  set δc : ℝ := Rb / ((nmax : ℝ) + 1) with hδc
  have hδcpos : 0 < δc := div_pos hRbpos (by positivity)
  have hNδ : (word'.length : ℝ) * δc < Rb := by
    have hprod : (word'.length : ℝ) * δc ≤ (nmax : ℝ) * δc :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) hδcpos.le
    have hlt : (nmax : ℝ) * δc < Rb := by
      rw [hδc, mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith
    linarith
  have hpol := complexIndependentJet_bound_of_polarization (G := Gr) (x₀ := x₀) (R := Rb)
    (M := Mr * Real.exp (-((max 0 t.budget + nmax * mass + 1) * Rej)))
    hGana hdiag hGbound word' hδcpos hNδ
  have hMb0 : 0 ≤ Mr * Real.exp (-((max 0 t.budget + nmax * mass + 1) * Rej)) :=
    mul_nonneg hMr0 (Real.exp_pos _).le
  have hloss : (2 / δc) ^ word'.length ≤ Cr * (1 + Rej) ^ Pexp * Real.exp (nmax * mass * Rej) := by
    have hq1 : 1 ≤ 2 / δc := by
      rw [hδc, div_div_eq_mul_div, le_div_iff₀ hRbpos]
      have : (1 : ℝ) ≤ 2 * ((nmax : ℝ) + 1) := by have := (Nat.cast_nonneg nmax : (0 : ℝ) ≤ nmax); linarith
      linarith
    have h2 : (2 / δc) ^ word'.length ≤ (2 / δc) ^ nmax := pow_le_pow_right₀ hq1 hlen
    have h3 : 2 / δc = 2 * ((nmax : ℝ) + 1) / εall * (Call * Rej ^ 2) ^ (m + 1) * (1 + Z0) := by
      rw [hδc, hRb, div_div_eq_mul_div, div_div_eq_mul_div]
      ring
    have hZ1 : (1 + Z0) ^ nmax ≤ (2 * Real.exp K_B) ^ nmax * Real.exp (nmax * mass * Rej) := by
      have h4 : 1 + Z0 ≤ 2 * Real.exp K_B * Real.exp (mass * Rej) := by
        have := hZ0up
        have h5 : 1 ≤ Real.exp K_B * Real.exp (mass * Rej) := by linarith
        linarith
      calc (1 + Z0) ^ nmax ≤ (2 * Real.exp K_B * Real.exp (mass * Rej)) ^ nmax :=
            pow_le_pow_left₀ (by linarith) h4 nmax
        _ = (2 * Real.exp K_B) ^ nmax * Real.exp (nmax * mass * Rej) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            congr 2
            ring
    have h5 : Rej ^ (2 * ((m + 1) * nmax)) ≤ (1 + Rej) ^ Pexp := by
      rw [hPexp]
      exact pow_le_pow_left₀ hRej0 (by linarith) _
    rw [h3] at h2 ⊢
    refine h2.trans ?_
    have hX : (2 * ((nmax : ℝ) + 1) / εall * (Call * Rej ^ 2) ^ (m + 1) * (1 + Z0)) ^ nmax =
        (2 * ((nmax : ℝ) + 1) / εall) ^ nmax * (Call ^ ((m + 1) * nmax) * Rej ^ (2 * ((m + 1) * nmax))) *
          (1 + Z0) ^ nmax := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_pow, ← pow_mul]
    rw [hX]
    calc (2 * ((nmax : ℝ) + 1) / εall) ^ nmax * (Call ^ ((m + 1) * nmax) * Rej ^ (2 * ((m + 1) * nmax))) *
          (1 + Z0) ^ nmax
        ≤ (2 * ((nmax : ℝ) + 1) / εall) ^ nmax * (Call ^ ((m + 1) * nmax) * (1 + Rej) ^ Pexp) *
            ((2 * Real.exp K_B) ^ nmax * Real.exp (nmax * mass * Rej)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5
            (pow_nonneg (by linarith) _)) (pow_nonneg (div_nonneg (by positivity) hεall_pos.le) _)) hZ1
            (pow_nonneg (by linarith) _)
          exact mul_nonneg (pow_nonneg (div_nonneg (by positivity) hεall_pos.le) _)
            (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
      _ = Cr * (1 + Rej) ^ Pexp * Real.exp (nmax * mass * Rej) := by rw [hCr]; ring
  have habs := hKabs Rej hRej0
  have hfinal : ‖complexIndependentJet word' (fun x =>
        layerPrefixValue X C word (layerChartData A) t.band.val t.band.isLt.le t.prefixValues x -
          ∑ d ∈ Finset.range (Dt + 1), (layerPresentation X C word (layerChartData A)
            (layerCharge A t.prefixValues) d).extract t.band.val t.band.isLt.le t.prefixValues x) x₀‖ ≤
      Kfin * Real.exp (-t.budget * Rej) := by
    have hstep1 := hpol.trans (mul_le_mul_of_nonneg_left hloss hMb0)
    have hE : 0 < Real.exp (-(1 / 4 * Rej)) := Real.exp_pos _
    have hpos1 : (1 + Rej) ^ Pexp ≤ Kabs * (Real.exp (-(1 / 4 * Rej)))⁻¹ := by
      rw [le_mul_inv_iff₀ hE]
      exact habs
    have hexp : Real.exp (-((max 0 t.budget + nmax * mass + 1) * Rej)) * Real.exp (nmax * mass * Rej) *
        (Real.exp (-(1 / 4 * Rej)))⁻¹ ≤ Real.exp (-t.budget * Rej) := by
      rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hb : t.budget * Rej ≤ max 0 t.budget * Rej :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hRej0
      linarith only [hb, hRej0]
    calc ‖complexIndependentJet word' (fun x =>
          layerPrefixValue X C word (layerChartData A) t.band.val t.band.isLt.le t.prefixValues x -
            ∑ d ∈ Finset.range (Dt + 1), (layerPresentation X C word (layerChartData A)
              (layerCharge A t.prefixValues) d).extract t.band.val t.band.isLt.le t.prefixValues x) x₀‖
        ≤ Mr * Real.exp (-((max 0 t.budget + nmax * mass + 1) * Rej)) *
            (Cr * (1 + Rej) ^ Pexp * Real.exp (nmax * mass * Rej)) := hstep1
      _ ≤ Mr * Real.exp (-((max 0 t.budget + nmax * mass + 1) * Rej)) *
            (Cr * (Kabs * (Real.exp (-(1 / 4 * Rej)))⁻¹) * Real.exp (nmax * mass * Rej)) := by
          apply mul_le_mul_of_nonneg_left _ hMb0
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpos1 hCr0) (Real.exp_pos _).le
      _ = Kfin * (Real.exp (-((max 0 t.budget + nmax * mass + 1) * Rej)) * Real.exp (nmax * mass * Rej) *
            (Real.exp (-(1 / 4 * Rej)))⁻¹) := by rw [hKfin]; ring
      _ ≤ Kfin * Real.exp (-t.budget * Rej) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg hMr0 hCr0) hKabs0)
  have hscaleRe : (((T.test i).geometry.determination t.sign t.band).scale t.band z).re = Rej := by
    rw [← hscale t.band]
  rw [hscaleRe]
  exact hfinal.trans (mul_le_mul_of_nonneg_right hKnew (Real.exp_pos _).le)

/-- **Transitions at the first index of the inverse leading clock.** For `j = σ(i)`, the transition
remainders of the layer jet at present labels of band `j` have all requested independent derivatives
bounded by `K exp (-budget Re Z_j)` on the fringe, beyond a threshold of family expressions.
Source: `07-regular.tex:478–509,535–557`. -/
theorem layer_laterTransition_jets_inverse (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (t : TransitionRequest m) (ht : t ∈ (layerRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (layerTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : layerLeadNode A < t.band) (hσ : t.band.val = layerInverseIndex A) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (layerRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (layerTransitionFun X C A word t ((layerRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  set jn : ℕ := t.band.val with hjn_def
  have hjn : jn < m := t.band.isLt
  have hlj : (layerLeadNode A).val < jn := hj
  set α := t.prefixValues with hαdef
  set κ := layerCharge A α with hκ
  set terms := ((layerRequestPlan X C hC A word R').truncation t ht).terms with hterms
  set W0 := (buildInitialSourcePlan (layerCore X C hC A word) R').toPlannedPacketRequest.working with hW0
  have hchild : ∀ c ∈ terms,
      ¬ labelAbsent (layerTree X C A word) t.sign (PacketLabel.child t.band α c) := fun c hc =>
    not_labelAbsent_child _ t.sign t.band α c
      ((((layerRequestPlan X C hC A word R').truncation t ht).exact_terms c).mp hc).1
  have hWl : ∀ c ∈ terms, W0.RequestedMainLabel t.sign (PacketLabel.child t.band α c) := fun c hc =>
    initialPlan_childRequested (layerCore X C hC A word) R' t ht c hc
  set Ω : Set (ComplexSpace (n + k)) := {x | x ∈ layerWideDomain X C word (layerChartData A) jn ∧
      x ∈ layerWideDomain X C word (layerChartData A) (jn + 1) ∧
      complexOrdinaryPart x ∈ layerPlanRoom X C hC A word W0} with hΩ
  have hσ1 : layerInverseIndex A < t.band.val + 1 := by omega
  have hV : ∀ c ∈ terms, ∃ V : ℕ, ∀ D' : ℕ, V ≤ D' → ∀ x ∈ Ω,
      layerRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x =
        ∑ d ∈ Finset.range (D' + 1),
          (layerPresentation X C word (layerChartData A) (layerCharge A t.prefixValues) d).extract (t.band.val + 1)
            (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c) x := by
    intro c hc
    by_cases hterm : t.band.val + 1 = m
    · exact layer_child_range_of_eq X C hC word W0 t c hj hσ1 (hchild c hc) hterm (hWl c hc) Ω
        (fun x hx => hx.2.1) (fun x hx => hx.2.2)
    · exact layer_child_range_of_ne X C word t c hj hσ1 (hchild c hc) hterm Ω (fun x hx => hx.2.1)
  choose! Vc hVc using hV
  obtain ⟨D₀, hB⟩ := layer_inverseRemainder_jets X C hC A word R' T seed t ht hj hσ
  set Dt : ℕ := max D₀ (terms.sup Vc) with hDt
  set grest : ComplexSpace (n + k) → ℂ := fun x =>
    layerPrefixValue X C word (layerChartData A) t.band.val t.band.isLt.le t.prefixValues x -
      ∑ d ∈ Finset.range (Dt + 1), (layerPresentation X C word (layerChartData A)
        (layerCharge A t.prefixValues) d).extract t.band.val t.band.isLt.le t.prefixValues x with hgrest
  set ghol : ComplexSpace (n + k) → ℂ := fun x =>
    ∑ d ∈ Finset.range (Dt + 1), layerDegreeTransition X C word A t terms d x with hghol
  have hdecomp : ∀ x ∈ Ω, layerTransitionFun X C A word t terms x = ghol x + grest x := by
    intro x hx
    unfold layerTransitionFun
    rw [layerRawFun_of_later_parent X C A word t hpres hj]
    have hch : ∀ c ∈ terms, layerRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x =
        ∑ d ∈ Finset.range (Dt + 1),
          (layerPresentation X C word (layerChartData A) (layerCharge A t.prefixValues) d).extract (t.band.val + 1)
            (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c) x := fun c hc =>
      hVc c hc Dt ((Finset.le_sup hc).trans (le_max_right _ _)) x hx
    have hsum : ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (layerChartExtension A) x t.band) *
        layerRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x =
        ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (layerChartExtension A) x t.band) *
          ∑ d ∈ Finset.range (Dt + 1),
            (layerPresentation X C word (layerChartData A) (layerCharge A t.prefixValues) d).extract (t.band.val + 1)
              (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c) x :=
      Finset.sum_congr rfl fun c hc => by rw [hch c hc]
    rw [hsum]
    simp only [hghol, hgrest, layerDegreeTransition, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := terms)]
    ring
  set f : ComplexSpace (n + k) → ℂ := fun x => layerTransitionFun X C A word t terms x - grest x with hf
  have hfE : Set.EqOn f (fun x => ∑ d ∈ Finset.range (Dt + 1),
      layerDegreeTransition X C word A t ((layerRequestPlan X C hC A word R').truncation t ht).terms d x)
      {x | x ∈ layerWideDomain X C word (layerChartData A) t.band.val ∧
        x ∈ layerWideDomain X C word (layerChartData A) (t.band.val + 1) ∧
        complexOrdinaryPart x ∈ layerInitialPlanRoom X C hC A word R'} := by
    intro x hx
    show layerTransitionFun X C A word t terms x - grest x = ghol x
    rw [hdecomp x hx]
    ring
  obtain ⟨K₁, H₁, hH₁, h₁⟩ := layer_degreeSum_jets X C hC A word R' T seed t ht hj Dt f hfE
  obtain ⟨K₂, H₂, hH₂, h₂⟩ := hB Dt (le_max_left _ _)
  -- fringe facts placing the inputs in the smooth domain
  set Yb := layerBaseChartData A with hYb
  have hρc : 0 < layerChartRadius A := layerChartRadius_pos A
  have h2ρc : 0 < 2 * layerChartRadius A := by linarith
  have hball4 : Metric.ball (complexify b) (2 * (2 * layerChartRadius A)) ⊆ Yb.ordinaryDomain := by
    rw [show 2 * (2 * layerChartRadius A) = 4 * layerChartRadius A by ring]
    exact ball_layerChartRadius A
  obtain ⟨K₀, hK₀⟩ := LayerChartData.exists_restrict_clock_bound Yb h2ρc hball4
  set K₀' : ℝ := max K₀ 0 with hK₀'
  have hK₀'0 : 0 ≤ K₀' := le_max_right _ _
  set Sr : ℝ := ∑ l, |layerRatioCoeff A l| with hSr
  have hSr0 : 0 ≤ Sr := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hden : 0 < 8 * (Sr + K₀' + 1) := by linarith
  set δ : ℝ := 1 / (8 * (Sr + K₀' + 1)) with hδdef
  have hδpos : 0 < δ := div_pos one_pos hden
  have hδΘ : (Sr + K₀') * δ ≤ 1 / 8 := by
    have hne : Sr + K₀' + 1 ≠ 0 := ne_of_gt (by linarith)
    have h1 : (Sr + K₀') * δ ≤ (Sr + K₀' + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδpos.le
    have h2 : (Sr + K₀' + 1) * δ = 1 / 8 := by rw [hδdef]; field_simp
    linarith
  obtain ⟨C₀, ε₁, Rr, ε, Kc, Wc, hC₀, hε₁, hε₁1, hRr2, hε, hKc, hWc, hballF⟩ :=
    layer_fringeBall X C hC A word R' t.band δ hδpos
  obtain ⟨H₃, hH₃, hfr⟩ := layer_bandFringe X C hC A word R' T seed t.sign t.band Rr ε hε
  refine ⟨K₁ + K₂, ⟨H₁.comparisons ++ H₂.comparisons ++ H₃.comparisons⟩, ?_, ?_⟩
  · intro e he
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · exact hH₁ e he
    · exact hH₂ e he
    · exact hH₃ e he
  intro Knew H hKnew hHH i word' hword z hz hready
  have hHH₁ : ∀ e ∈ H₁.comparisons, e ∈ H.comparisons := fun e he => hHH e (by simp [he])
  have hHH₂ : ∀ e ∈ H₂.comparisons, e ∈ H.comparisons := fun e he => hHH e (by simp [he])
  have hready₃ : H₃.Ready (T.test i).path z.re := fun e he => hready e (hHH e (by simp [he]))
  have hj₁ := h₁ K₁ H le_rfl hHH₁ i word' hword z hz hready
  have hj₂ := h₂ K₂ H le_rfl hHH₂ i word' hword z hz hready
  obtain ⟨hscale, hReGe, hside, hsw, hratio, hnorm, hplan⟩ := hfr i z hz hready₃
  set x₀ : ComplexSpace (n + k) := (T.test i).input z with hx₀
  set Rej : ℝ := (flagScales (layerChartExtension A) x₀ t.band).re with hRej
  have hRej2 : 2 ≤ Rej := hRr2.trans (hReGe t.band le_rfl)
  have hCR0 : 0 < C₀ * Rej ^ 2 := mul_pos (by linarith only [hC₀]) (pow_pos (by linarith only [hRej2]) 2)
  have hfacts := hballF x₀ (T.test i).geometry.sideWeight hsw hReGe hside hratio hnorm hplan
  have hx₀b : ‖x₀ - x₀‖ < ε₁ / (C₀ * Rej ^ 2) ^ (m + 1) := by
    rw [sub_self, norm_zero]
    exact div_pos hε₁ (pow_pos hCR0 _)
  obtain ⟨hdom0, hb20, -, -, -, hargs0, -⟩ := hfacts x₀ hx₀b
  have hcl0 : ‖Yb.clock.value (complexOrdinaryPart x₀)‖ ≤ K₀' :=
    (hK₀ _ (LayerChartData.mem_restrict_ordinaryDomain Yb _ h2ρc hdom0 hb20)).trans (le_max_left _ _)
  have hbox0 : complexOrdinaryPart x₀ ∈ layerBoxRoom B (layerChartData A) := hplan.1
  have hcoords : ∀ j', jn ≤ j' → ∀ s,
      ‖((layerPresentation X C word (layerChartData A) 0 0).pointAt j' x₀).1 s‖ ≤ δ := by
    intro j' hj' s
    unfold FlagPresentation.pointAt
    by_cases hE : (layerPresentation X C word (layerChartData A) 0 0).Early j' s
    · simp only [hE, if_true, norm_zero]
      exact hδpos.le
    · simp only [hE, if_false]
      have hfi : jn ≤ flagFirstIndex (layerExponent A s) := by
        have : ¬ flagFirstIndex (layerExponent A s) < j' := hE
        omega
      exact hargs0 s hfi
  have hΘ0 : ∀ j', jn ≤ j' →
      ‖layerTheta (layerChartData A) ((layerPresentation X C word (layerChartData A) 0 0).pointAt j' x₀)‖ ≤ 1 / 8 := by
    intro j' hj'
    have hΘ := norm_layerTheta_le (layerChartData A)
      ((layerPresentation X C word (layerChartData A) 0 0).pointAt j' x₀) δ K₀' (hcoords j' hj') hcl0
    rw [← hSr] at hΘ
    linarith
  have hm0 : 0 ≤ layerBoxMargin B A := le_max_left 0 _
  have hbox2 : layerBoundedPointAt (layerChartData A) (complexOrdinaryPart x₀) ∈
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) := by
    obtain ⟨g1, g2, g3, g4⟩ := hbox0.2
    have := B.amplitude_positive
    have := B.input_positive
    have := B.parameter_positive
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hboxB : layerBoundedPointAt (layerChartData A) (complexOrdinaryPart x₀) ∈
      layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius := by
    obtain ⟨g1, g2, g3, g4⟩ := hbox0.2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hx₀Ω : x₀ ∈ Ω := by
    have hwide : ∀ j', jn ≤ j' → x₀ ∈ layerWideDomain X C word (layerChartData A) j' := fun j' hj' =>
      ⟨hbox0.1, hbox0.1, hbox2, lt_of_le_of_lt (hΘ0 j' hj') (by norm_num)⟩
    exact ⟨hwide jn le_rfl, hwide (jn + 1) (Nat.le_succ jn), hplan⟩
  have hx₀P : x₀ ∈ layerPrefixDomain X C word (layerChartData A) jn :=
    ⟨⟨hbox0.1, hbox0.1, hbox2, lt_of_le_of_lt (hΘ0 jn le_rfl) (by norm_num)⟩, hboxB⟩
  -- the smooth domain and the additivity of the jets
  set U : Set (ComplexSpace (n + k)) := Ω ∩ layerPrefixDomain X C word (layerChartData A) jn with hU
  have hΩopen : IsOpen Ω := by
    have h1 : IsOpen (layerWideDomain X C word (layerChartData A) jn) :=
      FlagPresentation.isOpen_extractDomain (layerWidePresentation X C word (layerChartData A) 0 0) jn
    have h2 : IsOpen (layerWideDomain X C word (layerChartData A) (jn + 1)) :=
      FlagPresentation.isOpen_extractDomain (layerWidePresentation X C word (layerChartData A) 0 0) (jn + 1)
    have h3 : IsOpen {x : ComplexSpace (n + k) | complexOrdinaryPart x ∈ layerPlanRoom X C hC A word W0} :=
      (isOpen_layerPlanRoom X C hC A word W0).preimage (continuous_pi fun i => continuous_apply _)
    exact h1.inter (h2.inter h3)
  have hUopen : IsOpen U := hΩopen.inter (isOpen_layerPrefixDomain X C word (layerChartData A) jn)
  have hx₀U : x₀ ∈ U := ⟨hx₀Ω, hx₀P⟩
  have hgholA : AnalyticOnNhd ℂ ghol Ω := by
    intro x hx
    have hEdom : complexOrdinaryPart x ∈ (layerBaseExtension D).domain := hx.1.1.1.1.1
    show AnalyticAt ℂ (fun y => ∑ d ∈ Finset.range (Dt + 1), layerDegreeTransition X C word A t terms d y) x
    refine Finset.analyticAt_fun_sum _ fun d _ => ?_
    show AnalyticAt ℂ (fun y => (layerWidePresentation X C word (layerChartData A) κ d).extract jn hjn.le α y -
          ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (layerBaseExtension D) y ⟨jn, hjn⟩) *
            (layerWidePresentation X C word (layerChartData A) κ d).extract (jn + 1) hjn (Fin.snoc α a) y) x
    apply AnalyticAt.sub
    · exact (layerWidePresentation X C word (layerChartData A) κ d).analyticOnNhd_extract jn hjn.le α x hx.1
    · refine Finset.analyticAt_fun_sum terms fun a _ => ?_
      apply AnalyticAt.mul
      · apply AnalyticAt.cexp
        apply AnalyticAt.mul
        · exact analyticAt_const
        · exact analyticOnNhd_flagScales (layerBaseExtension D) ⟨jn, hjn⟩ x hEdom
      · exact (layerWidePresentation X C word (layerChartData A) κ d).analyticOnNhd_extract (jn + 1) hjn
          (Fin.snoc α a) x hx.2.1
  have hfA : AnalyticOnNhd ℂ f Ω :=
    hgholA.congr hΩopen (fun x hx => (hfE hx).symm)
  have hfS : ContDiffOn ℝ (⊤ : ℕ∞) f U :=
    (hfA.mono Set.inter_subset_left).contDiffOn_of_completeSpace.restrict_scalars ℝ
  have hgS : ContDiffOn ℝ (⊤ : ℕ∞) grest U := by
    have hP := (contDiffOn_layerPrefixValue_early X C word A jn hjn.le α hlj hσ.le).mono
      (Set.inter_subset_right : U ⊆ _)
    have hE : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑ d ∈ Finset.range (Dt + 1), (layerPresentation X C word
        (layerChartData A) κ d).extract jn hjn.le α x) U := by
      have hA : AnalyticOnNhd ℂ (fun x => ∑ d ∈ Finset.range (Dt + 1), (layerPresentation X C word
          (layerChartData A) κ d).extract jn hjn.le α x) (layerPrefixDomain X C word (layerChartData A) jn) := by
        intro x hx
        refine Finset.analyticAt_fun_sum _ fun d _ => ?_
        exact (layerPresentation X C word (layerChartData A) κ d).analyticOnNhd_extract jn hjn.le α x hx.1
      exact (hA.mono Set.inter_subset_right).contDiffOn_of_completeSpace.restrict_scalars ℝ
    exact (hP.of_le le_top).sub hE
  have hsplit : layerTransitionFun X C A word t terms = f + grest := by
    funext x
    simp only [hf, Pi.add_apply]
    ring
  rw [hsplit, Hilbert16.PacketDesign.complexIndependentJet_add hUopen hfS hgS word' x₀ hx₀U]
  have hscaleRe : (((T.test i).geometry.determination t.sign t.band).scale t.band z).re = Rej := by
    rw [← hscale t.band]
  rw [hscaleRe] at hj₁ hj₂ ⊢
  calc ‖complexIndependentJet word' f x₀ + complexIndependentJet word' grest x₀‖
      ≤ ‖complexIndependentJet word' f x₀‖ + ‖complexIndependentJet word' grest x₀‖ := norm_add_le _ _
    _ ≤ K₁ * Real.exp (-t.budget * Rej) + K₂ * Real.exp (-t.budget * Rej) := add_le_add hj₁ hj₂
    _ = (K₁ + K₂) * Real.exp (-t.budget * Rej) := by ring
    _ ≤ Knew * Real.exp (-t.budget * Rej) := mul_le_mul_of_nonneg_right hKnew (Real.exp_pos _).le

end Hilbert16.OneRateLayers
