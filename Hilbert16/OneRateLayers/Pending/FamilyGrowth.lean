import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.CoveredGrowth
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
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
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.Pending.BackgroundBound
import Hilbert16.OneRateLayers.Pending.BackgroundJetsBounded
import Hilbert16.OneRateLayers.Pending.BelowGoodLaterRatio
import Hilbert16.OneRateLayers.Pending.BoxNear
import Hilbert16.OneRateLayers.Pending.ClockSectorOpen
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.LatePointMotion
import Hilbert16.OneRateLayers.Pending.LatePrefixFinite
import Hilbert16.OneRateLayers.Pending.LayerBoxOpen
import Hilbert16.OneRateLayers.Pending.LayerCentralAnalytic
import Hilbert16.OneRateLayers.Pending.LayerCentralOpen
import Hilbert16.OneRateLayers.Pending.LayerClockPrimary
import Hilbert16.OneRateLayers.Pending.LayerJetGevreyWide
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.LayerRawValue
import Hilbert16.OneRateLayers.Pending.LayerValueWide
import Hilbert16.OneRateLayers.Pending.LeadBandBelowSide
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Pending.ShiftBound
import Hilbert16.OneRateLayers.Pending.ThetaMotion
import Hilbert16.OneRateLayers.Pending.WeightedBidisk
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.GoodPhase
/-!
# Label growth of a layer jet on every controlled family
-/

noncomputable section

section PasteComplexJetCauchy
namespace Hilbert16.ExactZeroCharts

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d : ℕ}

/-- The unit direction of an independent slot. -/
private def slotDirection (slot : ComplexDerivativeSlot d) : ComplexSpace d :=
  Pi.single slot.1 (if slot.2 then Complex.I else 1)

/-- A real Fréchet derivative agrees with the complex one at a
complex-differentiable point. -/
private theorem fderiv_real_eq_complex_apply {g : ComplexSpace d → ℂ}
    {y v : ComplexSpace d} (hg : DifferentiableAt ℂ g y) :
    (fderiv ℝ g y) v = (fderiv ℂ g y) v := by
  have hrr : fderiv ℝ g y = (fderiv ℂ g y).restrictScalars ℝ :=
    hg.fderiv_restrictScalars ℝ
  rw [hrr]
  rfl

/-- A real Fréchet derivative along a fixed direction is the complex
derivative of the one-dimensional slice, at a complex-differentiable point. -/
private theorem fderiv_slice_deriv {g : ComplexSpace d → ℂ}
    {x v : ComplexSpace d} (hg : DifferentiableAt ℂ g x) :
    (fderiv ℝ g x) v = deriv (fun w : ℂ => g (x + w • v)) 0 := by
  have h1 : HasDerivAt (fun w : ℂ => w • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).smul_const v
    rw [one_smul] at h
    exact h
  have hline : HasDerivAt (fun w : ℂ => x + w • v) v 0 := by
    have h2 := (hasDerivAt_const (0 : ℂ) x).add h1
    rw [zero_add] at h2
    exact h2
  have hline_diff : DifferentiableAt ℂ (fun w : ℂ => x + w • v) 0 :=
    hline.differentiableAt
  have e0 : (fun w : ℂ => x + w • v) (0 : ℂ) = x := by simp
  have hg0 : DifferentiableAt ℂ g ((fun w : ℂ => x + w • v) 0) := by
    rw [e0]; exact hg
  have hcomp := fderiv_comp_deriv (f := fun w : ℂ => x + w • v) (x := 0)
    hg0 hline_diff
  rw [hline.deriv] at hcomp
  simp only [zero_smul, add_zero] at hcomp
  rw [fderiv_real_eq_complex_apply hg]
  simpa only [Function.comp_def] using hcomp.symm

/-- One independent jet step is the complex slice derivative. -/
private theorem complexIndependentJet_cons_slice {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {slot : ComplexDerivativeSlot d}
    {word : List (ComplexDerivativeSlot d)}
    (hf : DifferentiableAt ℂ (complexIndependentJet word f) x) :
    complexIndependentJet (slot :: word) f x =
      deriv (fun w : ℂ => complexIndependentJet word f
        (x + w • slotDirection slot)) 0 := by
  obtain ⟨j, im⟩ := slot
  simp only [complexIndependentJet, slotDirection]
  exact fderiv_slice_deriv hf

/-- Independent jets of an analytic function are analytic on open rooms. -/
private theorem analyticOnNhd_complexIndependentJet {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (word : List (ComplexDerivativeSlot d)) :
    AnalyticOnNhd ℂ (complexIndependentJet word f) U := by
  induction word with
  | nil => simpa only [complexIndependentJet] using hf
  | cons slot word ih =>
    obtain ⟨j, im⟩ := slot
    have hdiff : ∀ y ∈ U, DifferentiableAt ℂ (complexIndependentJet word f) y :=
      fun y hy => (ih y hy).differentiableAt
    have hCval : ∀ y ∈ U, (fderiv ℂ (complexIndependentJet word f) y)
        (slotDirection (j, im)) =
        complexIndependentJet ((j, im) :: word) f y := by
      intro y hy
      simp only [complexIndependentJet, slotDirection]
      exact (fderiv_real_eq_complex_apply (hdiff y hy)).symm
    have hfull : AnalyticOnNhd ℂ (fderiv ℂ (complexIndependentJet word f)) U :=
      AnalyticOnNhd.fderiv ih
    have happ : AnalyticOnNhd ℂ
        (fun y => (fderiv ℂ (complexIndependentJet word f) y)
          (slotDirection (j, im))) U :=
      (ContinuousLinearMap.apply ℂ ℂ (slotDirection (j, im))).comp_analyticOnNhd
        hfull
    have heq : Set.EqOn
        (fun y => (fderiv ℂ (complexIndependentJet word f) y)
          (slotDirection (j, im)))
        (complexIndependentJet ((j, im) :: word) f) U :=
      fun y hy => hCval y hy
    exact AnalyticOnNhd.congr' happ
      (Filter.eventuallyEq_of_mem hU.mem_nhdsSet_self heq)

/-- A coordinate direction has unit norm. -/
private theorem norm_slot_direction (slot : ComplexDerivativeSlot d) :
    ‖slotDirection slot‖ = 1 := by
  obtain ⟨j, im⟩ := slot
  simp only [slotDirection, Pi.norm_single]
  by_cases h : im <;> simp [h, Complex.norm_I]

/-- Cauchy estimate for independent jets on a ball: each order costs one
radius share. -/
private theorem complexIndependentJet_bound_of_ball {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {R M : ℝ}
    (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbnd : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M)
    (word : List (ComplexDerivativeSlot d)) {δ : ℝ} (hδ : 0 < δ)
    {y : ComplexSpace d} (hy : y ∈ Metric.ball x (R - word.length * δ)) :
    ‖complexIndependentJet word f y‖ ≤ M / δ ^ word.length := by
  induction word generalizing y with
  | nil =>
    simp only [complexIndependentJet, List.length_nil, Nat.cast_zero, zero_mul,
      sub_zero, pow_zero, div_one] at hy ⊢
    exact hbnd y hy
  | cons slot word ih =>
    obtain ⟨j, im⟩ := slot
    have hlen : ((((j, im) :: word).length : ℕ) : ℝ) = (word.length : ℝ) + 1 := by
      rw [List.length_cons]; push_cast; ring
    rw [hlen] at hy
    have hvn : ‖slotDirection (j, im)‖ = 1 := norm_slot_direction (j, im)
    have hjetana : AnalyticOnNhd ℂ (complexIndependentJet word f)
        (Metric.ball x R) :=
      analyticOnNhd_complexIndependentJet Metric.isOpen_ball hana word
    have hmem0 : dist y x < R - ((word.length : ℝ) + 1) * δ :=
      Metric.mem_ball.mp hy
    have hnn : (0 : ℝ) ≤ ((word.length : ℝ) + 1) * δ :=
      mul_nonneg (by positivity) hδ.le
    have hUmem : y ∈ Metric.ball x R := Metric.mem_ball.mpr (by linarith)
    have hdiffAtC : DifferentiableAt ℂ (complexIndependentJet word f) y :=
      (hjetana.differentiableOn).differentiableAt
        (Metric.isOpen_ball.mem_nhds hUmem)
    have hdiffR : DifferentiableAt ℂ (complexIndependentJet word f) y :=
      hdiffAtC
    have hstep : complexIndependentJet ((j, im) :: word) f y =
        deriv (fun w : ℂ => complexIndependentJet word f
          (y + w • slotDirection (j, im))) 0 :=
      complexIndependentJet_cons_slice hdiffR
    rw [hstep]
    have hSana : AnalyticOnNhd ℂ
        (fun t : ℂ => complexIndependentJet word f
          (y + t • slotDirection (j, im)))
        ((fun t : ℂ => y + t • slotDirection (j, im))
          ⁻¹' (Metric.ball x R)) := by
      intro t ht
      have hline : AnalyticAt ℂ
          (fun u : ℂ => y + u • slotDirection (j, im)) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hpt' : y + t • slotDirection (j, im) ∈ Metric.ball x R := ht
      have hcomp := AnalyticAt.comp (g := complexIndependentJet word f)
        (f := fun u : ℂ => y + u • slotDirection (j, im)) (x := t)
        (hjetana _ hpt') hline
      simpa only [Function.comp_def] using hcomp
    have hsub : Metric.closedBall (0 : ℂ) δ ⊆
        (fun t : ℂ => y + t • slotDirection (j, im))
          ⁻¹' (Metric.ball x R) := by
      intro t ht
      have htnorm : ‖t‖ ≤ δ := by
        have hmem := Metric.mem_closedBall.mp ht
        simpa [dist_eq_norm] using hmem
      have e : ((word.length : ℝ) + 1) * δ = (word.length : ℝ) * δ + δ := by
        ring
      show (fun t : ℂ => y + t • slotDirection (j, im)) t ∈ Metric.ball x R
      apply Metric.mem_ball.mpr
      have htri : dist (y + t • slotDirection (j, im)) x ≤
          dist y x + ‖t‖ * ‖slotDirection (j, im)‖ := by
        have e2 : (y + t • slotDirection (j, im)) - x =
            (y - x) + t • slotDirection (j, im) := by
          abel
        calc dist (y + t • slotDirection (j, im)) x
            = ‖(y + t • slotDirection (j, im)) - x‖ := dist_eq_norm _ _
          _ = ‖(y - x) + t • slotDirection (j, im)‖ := by rw [e2]
          _ ≤ ‖y - x‖ + ‖t • slotDirection (j, im)‖ := norm_add_le _ _
          _ = dist y x + ‖t‖ * ‖slotDirection (j, im)‖ := by
              rw [dist_eq_norm, norm_smul]
      rw [hvn] at htri
      have hle : ‖t‖ * 1 ≤ δ * 1 :=
        mul_le_mul_of_nonneg_right htnorm zero_le_one
      have hlδ : (0 : ℝ) ≤ (word.length : ℝ) * δ :=
        mul_nonneg (Nat.cast_nonneg _) hδ.le
      linarith
    have hdiffU : DifferentiableOn ℂ
        (fun t : ℂ => complexIndependentJet word f
          (y + t • slotDirection (j, im)))
        ((fun t : ℂ => y + t • slotDirection (j, im))
          ⁻¹' (Metric.ball x R)) :=
      hSana.differentiableOn
    have hdiffCl : DiffContOnCl ℂ
        (fun t : ℂ => complexIndependentJet word f
          (y + t • slotDirection (j, im)))
        (Metric.ball (0 : ℂ) δ) :=
      hdiffU.diffContOnCl_ball hsub
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) δ,
        ‖(fun t : ℂ => complexIndependentJet word f
          (y + t • slotDirection (j, im))) z‖ ≤
          M / δ ^ word.length := by
      intro z hz
      have hznorm : ‖z‖ = δ := by
        have hmem := Metric.mem_sphere.mp hz
        simpa [dist_eq_norm] using hmem
      have hzmem : y + z • slotDirection (j, im) ∈
          Metric.ball x (R - word.length * δ) := by
        apply Metric.mem_ball.mpr
        have htri : dist (y + z • slotDirection (j, im)) x ≤
            dist y x + ‖z‖ * ‖slotDirection (j, im)‖ := by
          have e2 : (y + z • slotDirection (j, im)) - x =
              (y - x) + z • slotDirection (j, im) := by
            abel
          calc dist (y + z • slotDirection (j, im)) x
              = ‖(y + z • slotDirection (j, im)) - x‖ := dist_eq_norm _ _
            _ = ‖(y - x) + z • slotDirection (j, im)‖ := by rw [e2]
            _ ≤ ‖y - x‖ + ‖z • slotDirection (j, im)‖ := norm_add_le _ _
            _ = dist y x + ‖z‖ * ‖slotDirection (j, im)‖ := by
                rw [dist_eq_norm, norm_smul]
        rw [hvn, hznorm] at htri
        have e : ((word.length : ℝ) + 1) * δ = (word.length : ℝ) * δ + δ := by
          ring
        linarith
      exact ih hzmem
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      hδ hdiffCl hsphere
    have hpow : (M / δ ^ word.length) / δ = M / δ ^ (word.length + 1) := by
      rw [pow_succ, div_div]
    rw [hpow] at hcauchy
    rw [List.length_cons]
    exact hcauchy


end Hilbert16.ExactZeroCharts
end PasteComplexJetCauchy

section PastePassageJetBound
namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {a : ℕ} {K : ScalarKernel a}

private lemma fderiv_slice_deriv (g : ℂ × LayerBoundedPoint S → ℂ)
    (y v : ℂ × LayerBoundedPoint S) (hg : DifferentiableAt ℂ g y) :
    fderiv ℂ g y v = deriv (fun t : ℂ => g (y + t • v)) 0 := by
  have h1 : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).smul_const v
    rw [one_smul] at h
    exact h
  have hline : HasDerivAt (fun t : ℂ => y + t • v) v 0 := by
    have h2 := (hasDerivAt_const (0 : ℂ) y).add h1
    rw [zero_add] at h2
    exact h2
  have e0 : (fun t : ℂ => y + t • v) (0 : ℂ) = y := by simp
  have hg0 : DifferentiableAt ℂ g ((fun t : ℂ => y + t • v) 0) := by
    rw [e0]; exact hg
  have hcomp := fderiv_comp_deriv (f := fun t : ℂ => y + t • v) (x := 0)
    hg0 hline.differentiableAt
  rw [hline.deriv] at hcomp
  simp only [zero_smul, add_zero] at hcomp
  simpa only [Function.comp_def] using hcomp.symm

private def layerOuterDomain (Φ : LayerComplexPassage B) : Set (ℂ × LayerBoundedPoint S) :=
  clockSector Φ.outerThreshold Φ.outerSlope ×ˢ
    layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)

private lemma isOpen_layerOuterDomain (Φ : LayerComplexPassage B) :
    IsOpen (layerOuterDomain Φ) :=
  (isOpen_clockSector Φ.outerThreshold_nonneg).prod (isOpen_layerBoundedBox S _ _ _)

private lemma analyticOnNhd_layerComplexJet_outer (Φ : LayerComplexPassage B)
    (C : LayerCertificate K S) (word : List (Fin a)) :
    AnalyticOnNhd ℂ (layerComplexJet Φ C word) (layerOuterDomain Φ) := by
  induction word with
  | nil =>
      exact Φ.outer_analytic
  | cons j rest ih =>
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ (layerComplexJet Φ C rest))
          (layerOuterDomain Φ) := ih.fderiv
      have happly : AnalyticOnNhd ℂ
          ((ContinuousLinearMap.apply ℂ ℂ
              (layerDirection (C.layout (Pi.single j 1)))) ∘
            fderiv ℂ (layerComplexJet Φ C rest)) (layerOuterDomain Φ) :=
        (ContinuousLinearMap.apply ℂ ℂ
          (layerDirection (C.layout (Pi.single j 1)))).comp_analyticOnNhd hderiv
      exact happly

private def jetDelta (B : LayerLibrarySize N) : ℝ :=
  min (1 / 2 : ℝ) (min (B.amplitude / 2) (min (B.inputRadius / 2) (B.parameterRadius / 2)))

private lemma jetDelta_pos (B : LayerLibrarySize N) : 0 < jetDelta B := by
  dsimp [jetDelta]
  have h1 : (0 : ℝ) < 1 / 2 := by norm_num
  have h2 : 0 < B.amplitude / 2 := by linarith [B.amplitude_positive]
  have h3 : 0 < B.inputRadius / 2 := by linarith [B.input_positive]
  have h4 : 0 < B.parameterRadius / 2 := by linarith [B.parameter_positive]
  exact lt_min h1 (lt_min h2 (lt_min h3 h4))

private lemma jetDelta_le_half (B : LayerLibrarySize N) : jetDelta B ≤ 1 / 2 :=
  min_le_left _ _

private lemma jetDelta_le_amp (B : LayerLibrarySize N) : jetDelta B ≤ B.amplitude / 2 :=
  (min_le_right _ _).trans (min_le_left _ _)

private lemma jetDelta_le_input (B : LayerLibrarySize N) : jetDelta B ≤ B.inputRadius / 2 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

private lemma jetDelta_le_param (B : LayerLibrarySize N) : jetDelta B ≤ B.parameterRadius / 2 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

private def jetDir (C : LayerCertificate K S) (j : Fin a) : ℂ × LayerBoundedPoint S :=
  layerDirection (C.layout (Pi.single j 1))

private def jetBoundV (C : LayerCertificate K S) : ℝ :=
  1 + ∑ j : Fin a, ‖jetDir C j‖

private lemma jetDir_norm_le_V (C : LayerCertificate K S) (j : Fin a) :
    ‖jetDir C j‖ ≤ jetBoundV C := by
  have he : ∑ i : Fin a, ‖jetDir C i‖ = ‖jetDir C j‖ + ∑ i ∈ Finset.univ.erase j, ‖jetDir C i‖ :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have hpos : 0 ≤ ∑ i ∈ Finset.univ.erase j, ‖jetDir C i‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  dsimp [jetBoundV]
  linarith

private lemma one_le_jetBoundV (C : LayerCertificate K S) : 1 ≤ jetBoundV C := by
  dsimp [jetBoundV]
  have : 0 ≤ ∑ j : Fin a, ‖jetDir C j‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  linarith

private lemma jetBoundV_pos (C : LayerCertificate K S) : 0 < jetBoundV C := by
  linarith [one_le_jetBoundV C]

private lemma ball_subset_layerOuterDomain (Φ : LayerComplexPassage B)
    {q₀ : ℂ} (hq₀ : q₀ ∈ clockSector Φ.sectorThreshold Φ.sectorSlope)
    {p : ℂ × LayerBoundedPoint S} (hp1 : ‖p.1 - q₀‖ < 1 / 2)
    (hp2 : p.2 ∈ layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius)) :
    Metric.ball p (jetDelta B) ⊆ layerOuterDomain Φ := by
  intro p' hp'
  have hdist : ‖p' - p‖ < jetDelta B := by
    rw [Metric.mem_ball, dist_eq_norm] at hp'
    exact hp'
  have hq_diff : ‖p'.1 - p.1‖ ≤ ‖p' - p‖ := norm_fst_le (p' - p)
  have hw1_diff : ‖p'.2.1 - p.2.1‖ ≤ ‖p' - p‖ :=
    (norm_fst_le (p' - p).2).trans (norm_snd_le (p' - p))
  have hw2_diff : ‖p'.2.2.1 - p.2.2.1‖ ≤ ‖p' - p‖ :=
    ((norm_fst_le (p' - p).2.2).trans (norm_snd_le (p' - p).2)).trans (norm_snd_le (p' - p))
  have hw3_diff : ‖p'.2.2.2.1 - p.2.2.2.1‖ ≤ ‖p' - p‖ :=
    (((norm_fst_le (p' - p).2.2.2).trans (norm_snd_le (p' - p).2.2)).trans
      (norm_snd_le (p' - p).2)).trans (norm_snd_le (p' - p))
  have hw4_diff : ‖p'.2.2.2.2 - p.2.2.2.2‖ ≤ ‖p' - p‖ :=
    (((norm_snd_le (p' - p).2.2.2).trans (norm_snd_le (p' - p).2.2)).trans
      (norm_snd_le (p' - p).2)).trans (norm_snd_le (p' - p))
  have hq_ball : p'.1 ∈ Metric.ball q₀ 1 := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖p'.1 - q₀‖ = ‖(p'.1 - p.1) + (p.1 - q₀)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖p'.1 - p.1‖ + ‖p.1 - q₀‖ := norm_add_le _ _
    _ < jetDelta B + 1 / 2 := by linarith
    _ ≤ 1 / 2 + 1 / 2 := by linarith [jetDelta_le_half B]
    _ = 1 := by norm_num
  have hq_sec : p'.1 ∈ clockSector Φ.outerThreshold Φ.outerSlope :=
    Φ.sector_margin q₀ hq₀ hq_ball
  rcases hp2 with ⟨hp2_1, hp2_2, hp2_3, hp2_4⟩
  have hw1 : ‖p'.2.1‖ < 2 * B.amplitude := by
    calc ‖p'.2.1‖ = ‖p.2.1 + (p'.2.1 - p.2.1)‖ := by rw [add_sub_cancel]
    _ ≤ ‖p.2.1‖ + ‖p'.2.1 - p.2.1‖ := norm_add_le _ _
    _ < 3 / 2 * B.amplitude + B.amplitude / 2 := by
      linarith [jetDelta_le_amp B]
    _ = 2 * B.amplitude := by ring
  have hw2 : ‖p'.2.2.1‖ < 2 * B.amplitude := by
    calc ‖p'.2.2.1‖ = ‖p.2.2.1 + (p'.2.2.1 - p.2.2.1)‖ := by rw [add_sub_cancel]
    _ ≤ ‖p.2.2.1‖ + ‖p'.2.2.1 - p.2.2.1‖ := norm_add_le _ _
    _ < 3 / 2 * B.amplitude + B.amplitude / 2 := by
      linarith [jetDelta_le_amp B]
    _ = 2 * B.amplitude := by ring
  have hw3 : ‖p'.2.2.2.1 - (S.base.stateCenter : ℂ)‖ < 2 * B.inputRadius := by
    calc ‖p'.2.2.2.1 - (S.base.stateCenter : ℂ)‖ =
        ‖(p'.2.2.2.1 - p.2.2.2.1) + (p.2.2.2.1 - (S.base.stateCenter : ℂ))‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖p'.2.2.2.1 - p.2.2.2.1‖ + ‖p.2.2.2.1 - (S.base.stateCenter : ℂ)‖ := norm_add_le _ _
    _ < B.inputRadius / 2 + 3 / 2 * B.inputRadius := by
      linarith [jetDelta_le_input B]
    _ = 2 * B.inputRadius := by ring
  have hw4 : ‖p'.2.2.2.2 - complexify S.base.parameterCenter‖ < 2 * B.parameterRadius := by
    calc ‖p'.2.2.2.2 - complexify S.base.parameterCenter‖ =
        ‖(p'.2.2.2.2 - p.2.2.2.2) + (p.2.2.2.2 - complexify S.base.parameterCenter)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖p'.2.2.2.2 - p.2.2.2.2‖ + ‖p.2.2.2.2 - complexify S.base.parameterCenter‖ := norm_add_le _ _
    _ < B.parameterRadius / 2 + 3 / 2 * B.parameterRadius := by
      linarith [jetDelta_le_param B]
    _ = 2 * B.parameterRadius := by ring
  exact ⟨hq_sec, hw1, hw2, hw3, hw4⟩

private lemma layerComplexJet_bound_of_ball (Φ : LayerComplexPassage B) (C : LayerCertificate K S)
    {x : ℂ × LayerBoundedPoint S} {R : ℝ}
    (hball : Metric.ball x R ⊆ layerOuterDomain Φ)
    (word : List (Fin a)) {δ : ℝ} (hδ : 0 < δ)
    {y : ℂ × LayerBoundedPoint S} (hy : y ∈ Metric.ball x (R - word.length * δ)) :
    ‖layerComplexJet Φ C word y‖ ≤ max 0 Φ.outputBound * (jetBoundV C / δ) ^ word.length := by
  induction word generalizing y with
  | nil =>
    simp only [layerComplexJet, List.length_nil, Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one] at hy ⊢
    have hy_outer : y ∈ layerOuterDomain Φ := hball hy
    exact (Φ.output_bounded y hy_outer).trans (le_max_right _ _)
  | cons j rest ih =>
    have hlen : ((((j :: rest).length : ℕ) : ℝ) : ℝ) = (rest.length : ℝ) + 1 := by
      rw [List.length_cons]; push_cast; ring
    rw [hlen] at hy
    have hjetana : AnalyticOnNhd ℂ (layerComplexJet Φ C rest) (layerOuterDomain Φ) :=
      analyticOnNhd_layerComplexJet_outer Φ C rest
    have hmem0 : dist y x < R - ((rest.length : ℝ) + 1) * δ :=
      Metric.mem_ball.mp hy
    have hle_R : R - ((rest.length : ℝ) + 1) * δ ≤ R := by
      have : 0 ≤ ((rest.length : ℝ) + 1) * δ := by positivity
      linarith
    have hUmem : y ∈ Metric.ball x R := Metric.mem_ball.mpr (lt_of_lt_of_le hmem0 hle_R)
    have hy_outer : y ∈ layerOuterDomain Φ := hball hUmem
    have hdiff : DifferentiableAt ℂ (layerComplexJet Φ C rest) y :=
      hjetana.differentiableOn.differentiableAt
        ((isOpen_layerOuterDomain Φ).mem_nhds hy_outer)
    have hstep : layerComplexJet Φ C (j :: rest) y =
        deriv (fun t : ℂ => layerComplexJet Φ C rest (y + t • jetDir C j)) 0 := by
      change fderiv ℂ (layerComplexJet Φ C rest) y (jetDir C j) = _
      exact fderiv_slice_deriv (layerComplexJet Φ C rest) y (jetDir C j) hdiff
    rw [hstep]
    by_cases hv0 : jetDir C j = 0
    · rw [hv0]
      have hconst : (fun t : ℂ => layerComplexJet Φ C rest (y + t • (0 : ℂ × LayerBoundedPoint S))) =
          fun _ : ℂ => layerComplexJet Φ C rest y := by
        ext t; simp
      rw [hconst, deriv_const]
      simp only [norm_zero]
      have hM_nonneg : 0 ≤ max 0 Φ.outputBound := le_max_left _ _
      have hV_pos : 0 ≤ jetBoundV C / δ := div_nonneg (jetBoundV_pos C).le hδ.le
      have : 0 ≤ max 0 Φ.outputBound * (jetBoundV C / δ) ^ (j :: rest).length :=
        mul_nonneg hM_nonneg (pow_nonneg hV_pos _)
      exact this
    · have hv_pos : 0 < ‖jetDir C j‖ := norm_pos_iff.mpr hv0
      let ρ : ℝ := δ / ‖jetDir C j‖
      have hρ : 0 < ρ := div_pos hδ hv_pos
      have hSana : AnalyticOnNhd ℂ
          (fun t : ℂ => layerComplexJet Φ C rest (y + t • jetDir C j))
          ((fun t : ℂ => y + t • jetDir C j) ⁻¹' (Metric.ball x R)) := by
        intro t ht
        have hline : AnalyticAt ℂ (fun u : ℂ => y + u • jetDir C j) t :=
          analyticAt_const.add
            ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (jetDir C j)).analyticAt t)
        have hpt' : y + t • jetDir C j ∈ layerOuterDomain Φ := hball ht
        have hcomp := AnalyticAt.comp (g := layerComplexJet Φ C rest)
          (f := fun u : ℂ => y + u • jetDir C j) (x := t)
          (hjetana _ hpt') hline
        simpa only [Function.comp_def] using hcomp
      have hsub : Metric.closedBall (0 : ℂ) ρ ⊆
          (fun t : ℂ => y + t • jetDir C j) ⁻¹' (Metric.ball x R) := by
        intro t ht
        have htnorm : ‖t‖ ≤ ρ := by
          rw [Metric.mem_closedBall, dist_zero_right] at ht
          exact ht
        have htri : dist (y + t • jetDir C j) x ≤ dist y x + ‖t‖ * ‖jetDir C j‖ := by
          have e2 : (y + t • jetDir C j) - x = (y - x) + t • jetDir C j := by abel
          calc dist (y + t • jetDir C j) x
              = ‖(y + t • jetDir C j) - x‖ := dist_eq_norm _ _
            _ = ‖(y - x) + t • jetDir C j‖ := by rw [e2]
            _ ≤ ‖y - x‖ + ‖t • jetDir C j‖ := norm_add_le _ _
            _ = dist y x + ‖t‖ * ‖jetDir C j‖ := by rw [dist_eq_norm, norm_smul]
        have hle_δ : ‖t‖ * ‖jetDir C j‖ ≤ δ := by
          calc ‖t‖ * ‖jetDir C j‖ ≤ ρ * ‖jetDir C j‖ :=
              mul_le_mul_of_nonneg_right htnorm (norm_nonneg _)
            _ = (δ / ‖jetDir C j‖) * ‖jetDir C j‖ := rfl
            _ = δ := div_mul_cancel₀ δ (ne_of_gt hv_pos)
        have he : ((rest.length : ℝ) + 1) * δ = (rest.length : ℝ) * δ + δ := by ring
        have hdist_lt : dist (y + t • jetDir C j) x < R := by
          have : (0 : ℝ) ≤ (rest.length : ℝ) * δ := by positivity
          linarith [htri, hle_δ, hmem0, he]
        exact Metric.mem_ball.mpr hdist_lt
      have hdiffU : DifferentiableOn ℂ
          (fun t : ℂ => layerComplexJet Φ C rest (y + t • jetDir C j))
          ((fun t : ℂ => y + t • jetDir C j) ⁻¹' (Metric.ball x R)) :=
        hSana.differentiableOn
      have hdiffCl : DiffContOnCl ℂ
          (fun t : ℂ => layerComplexJet Φ C rest (y + t • jetDir C j))
          (Metric.ball (0 : ℂ) ρ) :=
        hdiffU.diffContOnCl_ball hsub
      have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) ρ,
          ‖(fun t : ℂ => layerComplexJet Φ C rest (y + t • jetDir C j)) z‖ ≤
            max 0 Φ.outputBound * (jetBoundV C / δ) ^ rest.length := by
        intro z hz
        have hznorm : ‖z‖ = ρ := by
          rw [Metric.mem_sphere, dist_zero_right] at hz
          exact hz
        have hz_mul : ‖z‖ * ‖jetDir C j‖ = δ := by
          rw [hznorm]
          exact div_mul_cancel₀ δ (ne_of_gt hv_pos)
        have hzmem : y + z • jetDir C j ∈ Metric.ball x (R - rest.length * δ) := by
          apply Metric.mem_ball.mpr
          have htri : dist (y + z • jetDir C j) x ≤ dist y x + ‖z‖ * ‖jetDir C j‖ := by
            have e2 : (y + z • jetDir C j) - x = (y - x) + z • jetDir C j := by abel
            calc dist (y + z • jetDir C j) x
                = ‖(y + z • jetDir C j) - x‖ := dist_eq_norm _ _
              _ = ‖(y - x) + z • jetDir C j‖ := by rw [e2]
              _ ≤ ‖y - x‖ + ‖z • jetDir C j‖ := norm_add_le _ _
              _ = dist y x + ‖z‖ * ‖jetDir C j‖ := by rw [dist_eq_norm, norm_smul]
          rw [hz_mul] at htri
          have he : ((rest.length : ℝ) + 1) * δ = (rest.length : ℝ) * δ + δ := by ring
          linarith [htri, hmem0, he]
        exact ih hzmem
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        hρ hdiffCl hsphere
      have hV_le : ‖jetDir C j‖ / δ ≤ jetBoundV C / δ :=
        div_le_div_of_nonneg_right (jetDir_norm_le_V C j) hδ.le
      have hpow_succ : (jetBoundV C / δ) ^ rest.length * (jetBoundV C / δ) =
          (jetBoundV C / δ) ^ (rest.length + 1) := by
        rw [pow_succ]
      have hdiv_rho : (max 0 Φ.outputBound * (jetBoundV C / δ) ^ rest.length) / ρ =
          max 0 Φ.outputBound * ((jetBoundV C / δ) ^ rest.length * (‖jetDir C j‖ / δ)) := by
        dsimp [ρ]
        have hδ0 : δ ≠ 0 := ne_of_gt hδ
        have hv0' : ‖jetDir C j‖ ≠ 0 := ne_of_gt hv_pos
        field_simp
      have hstep_le : max 0 Φ.outputBound * ((jetBoundV C / δ) ^ rest.length * (‖jetDir C j‖ / δ)) ≤
          max 0 Φ.outputBound * (jetBoundV C / δ) ^ (rest.length + 1) := by
        rw [← hpow_succ]
        have hA : 0 ≤ max 0 Φ.outputBound := le_max_left _ _
        have hB : 0 ≤ (jetBoundV C / δ) ^ rest.length :=
          pow_nonneg (div_nonneg (jetBoundV_pos C).le hδ.le) _
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV_le hB) hA
      have hfinal : ‖deriv (fun t : ℂ => layerComplexJet Φ C rest (y + t • jetDir C j)) 0‖ ≤
          max 0 Φ.outputBound * (jetBoundV C / δ) ^ (j :: rest).length := by
        rw [List.length_cons]
        exact hcauchy.trans (hdiv_rho.le.trans hstep_le)
      exact hfinal

/-- The passage jets of a fixed word are bounded at points whose clock is within `1/2` of the passage sector and whose bounded arguments lie in the box of radii `3/2` times the library radii. -/
private theorem LayerComplexPassage.exists_jet_bound (Φ : LayerComplexPassage B) (C : LayerCertificate K S)
    (word : List (Fin a)) :
    ∃ M : ℝ, ∀ q₀ ∈ clockSector Φ.sectorThreshold Φ.sectorSlope, ∀ p : ℂ × LayerBoundedPoint S,
      ‖p.1 - q₀‖ < 1 / 2 →
      p.2 ∈ layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
        ‖layerComplexJet Φ C word p‖ ≤ M := by
  let δ₀ := jetDelta B
  have hδ₀ : 0 < δ₀ := jetDelta_pos B
  let δ := δ₀ / ((word.length : ℝ) + 1)
  have hδ : 0 < δ := div_pos hδ₀ (by positivity)
  let M := max 0 Φ.outputBound * (jetBoundV C / δ) ^ word.length
  use M
  intro q₀ hq₀ p hp1 hp2
  have hball : Metric.ball p δ₀ ⊆ layerOuterDomain Φ :=
    ball_subset_layerOuterDomain Φ hq₀ hp1 hp2
  have hdist : dist p p < δ₀ - (word.length : ℝ) * δ := by
    rw [dist_self]
    have he : δ₀ = ((word.length : ℝ) + 1) * δ := by
      dsimp [δ]
      have : ((word.length : ℝ) + 1) ≠ 0 := by positivity
      rw [mul_comm, div_mul_cancel₀ δ₀ this]
    have he2 : ((word.length : ℝ) + 1) * δ = (word.length : ℝ) * δ + δ := by ring
    rw [he, he2]
    linarith
  have hp_mem : p ∈ Metric.ball p (δ₀ - (word.length : ℝ) * δ) := Metric.mem_ball.mpr hdist
  exact layerComplexJet_bound_of_ball Φ C hball word hδ hp_mem

end Hilbert16.OneRateLayers
end PastePassageJetBound

section PasteCentralAnalyticOuter
namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

variable {C : LayerCertificate K S}

private theorem analyticAt_layerFlagScaleTransition (F : FlagSignature m k)
    (q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ (fun q => (q.1, flagScaleStep F q.1.1 q.1.2 q.2)) q := by
  apply AnalyticAt.prod
  · exact analyticAt_fst
  · apply analyticAt_pi_iff.mpr
    intro i
    change AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      flagScaleStep F q.1.1 q.1.2 q.2 i) q
    by_cases hi : i ∈ Set.range F.freeNode
    · have hX : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          q.1.2) q := analyticAt_snd.comp analyticAt_fst
      have hXi := (analyticAt_pi_iff.mp hX) (Classical.choose hi)
      simpa [flagScaleStep, hi] using hXi
    · have hB : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          q.1.1) q := analyticAt_fst.comp analyticAt_fst
      have hZ : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          q.2) q := analyticAt_snd
      have hsum : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          ∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) q :=
        Finset.analyticAt_fun_sum _ fun j _ =>
          analyticAt_const.mul ((analyticAt_pi_iff.mp hZ) j)
      have hdep : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          Complex.exp ((∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) + q.1.1 i)) q := by
        exact (hsum.add ((analyticAt_pi_iff.mp hB) i)).cexp
      simpa [flagScaleStep, hi] using hdep

private theorem analyticAt_layerFlagScaleTransition_iter (F : FlagSignature m k) (r : ℕ)
    (q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ
      (fun z => (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
        (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] z) q := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change AnalyticAt ℂ (fun z => T^[r] z) q
  induction r with
  | zero =>
      change AnalyticAt ℂ id q
      exact analyticAt_id
  | succ r ih =>
      have hexp : r + 1 = Nat.succ r := by omega
      rw [hexp]
      have heq : (fun z => T^[Nat.succ r] z) = (fun z => T (T^[r] z)) := by
        funext z
        exact Function.iterate_succ_apply' T r z
      rw [heq]
      exact (analyticAt_layerFlagScaleTransition F (T^[r] q)).comp ih

private theorem layerFlagScaleTransition_iter_fst (F : FlagSignature m k) (r : ℕ)
    (p : ComplexSpace m × ComplexSpace k) :
    ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] (p, (0 : ComplexSpace m))).1 = p := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change (T^[r] (p, (0 : ComplexSpace m))).1 = p
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      simp [T, ih]

private theorem layerFlagScaleTransition_iter_snd (F : FlagSignature m k) (r : ℕ)
    (p : ComplexSpace m × ComplexSpace k) :
    ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] (p, (0 : ComplexSpace m))).2 =
      (flagScaleStep F p.1 p.2)^[r] 0 := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change (T^[r] (p, (0 : ComplexSpace m))).2 = (flagScaleStep F p.1 p.2)^[r] 0
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [T]
      rw [layerFlagScaleTransition_iter_fst F r p, ih]

private theorem analyticAt_flagScaleVector (F : FlagSignature m k)
    (p : ComplexSpace m × ComplexSpace k) :
    AnalyticAt ℂ (fun z : ComplexSpace m × ComplexSpace k => flagScaleVector F z.1 z.2) p := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  let embed : (ComplexSpace m × ComplexSpace k) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun z => (z, 0)
  have hembed : AnalyticAt ℂ embed p := by
    change AnalyticAt ℂ (fun z => (z, (0 : ComplexSpace m))) p
    exact analyticAt_id.prod analyticAt_const
  have hiter := analyticAt_layerFlagScaleTransition_iter F m (p, (0 : ComplexSpace m))
  have hcompMap : AnalyticAt ℂ
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q) ∘ embed) p :=
    AnalyticAt.comp
      (g := fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q)
      (f := embed) (x := p) hiter hembed
  have hcompEq :
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q) ∘ embed) =
        (fun z => T^[m] (z, 0)) := by
    funext z
    rfl
  have hcomp : AnalyticAt ℂ (fun z => T^[m] (z, 0)) p := by
    rw [← hcompEq]
    exact hcompMap
  have houtMap : AnalyticAt ℂ
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.2) ∘
        (fun z => T^[m] (z, 0))) p := analyticAt_snd.comp hcomp
  have houtEq :
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.2) ∘
        (fun z => T^[m] (z, 0))) = (fun z => (T^[m] (z, 0)).2) := by
    funext z
    rfl
  have hout : AnalyticAt ℂ (fun z => (T^[m] (z, 0)).2) p := by
    rw [← houtEq]
    exact houtMap
  have heq : (fun z : ComplexSpace m × ComplexSpace k =>
      (T^[m] (z, 0)).2) =
      (fun z => flagScaleVector F z.1 z.2) := by
    funext z
    simpa [flagScaleVector] using layerFlagScaleTransition_iter_snd F m z
  rw [← heq]
  exact hout

private theorem analyticAt_complexOrdinaryPart (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ complexOrdinaryPart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.castAdd k j)).analyticAt x

private theorem analyticAt_complexFreePart (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ complexFreePart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.natAdd n j)).analyticAt x

private theorem analyticAt_flagScales (E : FlagChartExtension D) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z => flagScales E z) x := by
  have hbackground : AnalyticAt ℂ (fun w : ComplexSpace n => E.background w)
      (complexOrdinaryPart x) := by
    apply analyticAt_pi_iff.mpr
    intro l
    exact E.background_analytic l _ hx
  have hinput : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        (E.background (complexOrdinaryPart z), complexFreePart z)) x :=
    (hbackground.comp (analyticAt_complexOrdinaryPart x)).prod
      (analyticAt_complexFreePart x)
  let z₀ : ComplexSpace m × ComplexSpace k :=
    (E.background (complexOrdinaryPart x), complexFreePart x)
  have hscaleMap : AnalyticAt ℂ
      ((fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2) ∘
        (fun z : ComplexSpace (n + k) =>
          (E.background (complexOrdinaryPart z), complexFreePart z))) x :=
    AnalyticAt.comp
      (g := fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2)
      (f := fun z : ComplexSpace (n + k) =>
        (E.background (complexOrdinaryPart z), complexFreePart z)) (x := x)
      (analyticAt_flagScaleVector F z₀) hinput
  have hscaleEq :
      ((fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2) ∘
        (fun z : ComplexSpace (n + k) =>
          (E.background (complexOrdinaryPart z), complexFreePart z))) =
        (fun z : ComplexSpace (n + k) =>
          flagScaleVector F (E.background (complexOrdinaryPart z)) (complexFreePart z)) := by
    funext z
    rfl
  have hscale : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        flagScaleVector F (E.background (complexOrdinaryPart z)) (complexFreePart z)) x := by
    rw [← hscaleEq]
    exact hscaleMap
  simpa [flagScales] using hscale

private theorem analyticAt_layerChartPoint {A : PrimitiveFlagMap (.layer S C) D}
    {E : FlagChartExtension D} (Y : LayerChartData A E)
    (x : ComplexSpace (n + k)) (hx : complexOrdinaryPart x ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => Y.point z) x := by
  change complexOrdinaryPart x ∈
    (E.domain ∩ Y.clock.domain) ∩ (⋂ j, (Y.bounded j).domain) at hx
  rcases hx with ⟨⟨hE, hclock⟩, hbounded⟩
  have hscales := analyticAt_flagScales E x hE
  have hclockSum : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        ∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) * flagScales E z l) x :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hscales) l)
  have hclockRest : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) => Y.clock.value (complexOrdinaryPart z)) x :=
    (Y.clock.analytic _ hclock).comp (analyticAt_complexOrdinaryPart x)
  have hclockAll : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        flagComplexClock E (A.clockExpression 0) Y.clock z) x := by
    unfold flagComplexClock
    exact hclockSum.add hclockRest
  have hboundedValues : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        fun j : Fin a => (Y.bounded j).value (complexOrdinaryPart z)) x := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hj : complexOrdinaryPart x ∈ (Y.bounded j).domain := Set.mem_iInter.mp hbounded j
    exact ((Y.bounded j).analytic _ hj).comp (analyticAt_complexOrdinaryPart x)
  let layoutCLM : ComplexSpace a →L[ℂ] ℂ × LayerBoundedPoint S :=
    LinearMap.toContinuousLinearMap
      { toFun := layerComplexLayout C
        map_add' := by
          intro x y
          simp [layerComplexLayout, Finset.sum_add_distrib, add_smul]
        map_smul' := by
          intro c x
          simp [layerComplexLayout, Finset.smul_sum, smul_smul] }
  have hlayout : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        layerComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))) x :=
    layoutCLM.analyticAt _ |>.comp hboundedValues
  have hboundedPart : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        (layerComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))).2) x :=
    analyticAt_snd.comp hlayout
  change AnalyticAt ℂ
    (fun z : ComplexSpace (n + k) =>
      (flagComplexClock E (A.clockExpression 0) Y.clock z,
        (layerComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))).2)) x
  exact hclockAll.prod hboundedPart

private theorem analyticAt_layerComplexJet_outer (Φ : LayerComplexPassage B) (word : List (Fin a))
    (p : ℂ × LayerBoundedPoint S)
    (hp : p ∈ clockSector Φ.outerThreshold Φ.outerSlope ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) :
    AnalyticAt ℂ (fun z => layerComplexJet Φ C word z) p := by
  induction word with
  | nil =>
      change AnalyticAt ℂ (Function.uncurry Φ.output) p
      exact Φ.outer_analytic p hp
  | cons j rest ih =>
      have hrest := ih
      have hderiv : AnalyticAt ℂ
          (fderiv ℂ (fun z => layerComplexJet Φ C rest z)) p := hrest.fderiv
      have hOn : AnalyticOnNhd ℂ
          (fderiv ℂ (fun z => layerComplexJet Φ C rest z)) ({p} : Set (ℂ × LayerBoundedPoint S)) := by
        intro z hz
        have hzp : z = p := Set.mem_singleton_iff.mp hz
        subst z
        exact hderiv
      let evalCLM : ((ℂ × LayerBoundedPoint S) →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ (layerDirection (C.layout (Pi.single j 1)))
      have hEval := evalCLM.comp_analyticOnNhd hOn
      change AnalyticAt ℂ (fun z => layerComplexJet Φ C (j :: rest) z) p
      have hEvalAt := hEval p (Set.mem_singleton p)
      have hEvalEq :
          (evalCLM ∘ fderiv ℂ (fun z => layerComplexJet Φ C rest z)) =
            (fun z => (fderiv ℂ (fun z => layerComplexJet Φ C rest z) z)
              (layerDirection (C.layout (Pi.single j 1)))) := by
        funext z
        simp [evalCLM]
      rw [hEvalEq] at hEvalAt
      exact hEvalAt

/- Proof sketch. As `Pending/LayerCentralAnalytic.lean` (`analyticOnNhd_layerCentral`) but with `Φ.outer_analytic` on the open set `clockSector Φ.outerThreshold Φ.outerSlope ×ˢ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)` (open: `isOpen_clockSector Φ.outerThreshold_nonneg`, `isOpen_layerBoundedBox`): `layerComplexJet Φ C word` is analytic there (induction on `word`, `AnalyticOnNhd.fderiv`, evaluation at a fixed vector is continuous linear). `Y.point` is analytic at `x` because `complexOrdinaryPart x ∈ Y.ordinaryDomain` (open): flag scales are finite compositions of sums, products, `Complex.exp`, free coordinates and `E.background_analytic` (on `E.domain ⊇ Y.ordinaryDomain`), plus `Y.clock.analytic`, `(Y.bounded j).analytic` and the linear `layerComplexLayout`. Compose (`AnalyticAt.comp`). -/
/-- The central function of a layer jet is holomorphic at every point whose ordinary part lies in the chart data's domain and whose passage point lies in the wider passage domain. -/
private theorem analyticAt_layerCentral_outer (Φ : LayerComplexPassage B) {A : PrimitiveFlagMap (.layer S C) D}
    {E : FlagChartExtension D} (Y : LayerChartData A E) (word : List (Fin a)) {x : ComplexSpace (n + k)}
    (hx : complexOrdinaryPart x ∈ Y.ordinaryDomain)
    (hp : Y.point x ∈ clockSector Φ.outerThreshold Φ.outerSlope ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) :
    AnalyticAt ℂ (fun y => layerComplexJet Φ C word (Y.point y)) x := by
  have hpoint := analyticAt_layerChartPoint Y x hx
  have hjet := analyticAt_layerComplexJet_outer (K := K) (C := C) Φ word (Y.point x) hp
  exact hjet.comp hpoint

end Hilbert16.OneRateLayers
end PasteCentralAnalyticOuter

section PasteLogAbsorb
namespace Hilbert16.OneRateLayers

open Set Filter

/- Proof sketch. Choose `T₀ ≥ 1` with `P * L ^ 6 ≤ Real.exp L` for `L ≥ T₀` (`Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero` or `Real.add_pow_le_pow_mul_pow_of_sq_le_sq`-free route: `Real.pow_div_factorial_le_exp`-style bound `L^7/7! ≤ exp L`, so `T₀ := max 1 (P * 7!)` works). For `L ≥ T₀ ≥ 1` and `s ≤ 4`: `Real.rpow L (s + 1) ≤ L ^ 5` (`Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_natCast`), so `G ≥ exp L / (P L^5) ≥ L ≥ 1`. Take `K₀ := |A| + |c|`: `A + c L ≤ (|A| + |c|) L ≤ K₀ G`. -/
/-- For a buffer `G ≥ e^L / (P L^{s+1})` with `s ≤ 4`, any `A + c L` is at most `K₀ G` once `L` is large. -/
private theorem exists_log_absorb (A c P : ℝ) (hP : 0 < P) :
    ∃ T₀ K₀ : ℝ, 1 ≤ T₀ ∧ 0 ≤ K₀ ∧ ∀ L G s : ℝ, T₀ ≤ L → s ≤ 4 →
      Real.exp L / (P * Real.rpow L (s + 1)) ≤ G → A + c * L ≤ K₀ * G := by
  refine ⟨max 1 (P * (Nat.factorial 7 : ℝ)), |A| + |c|, le_max_left _ _, by positivity, ?_⟩
  intro L G s hL hs hG
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_left _ _) hL
  have hLP : P * (Nat.factorial 7 : ℝ) ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : 0 < L := by linarith
  -- `P * L ^ 6 ≤ exp L` for `L ≥ T₀`, from `L ^ 7 / 7! ≤ exp L`.
  have hexp : P * L ^ 6 ≤ Real.exp L := by
    have h1 : L ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp L :=
      Real.pow_div_factorial_le_exp L hL0.le 7
    have hF : (0 : ℝ) < (Nat.factorial 7 : ℝ) := by
      exact_mod_cast Nat.factorial_pos 7
    have h2 : P * L ^ 6 * (Nat.factorial 7 : ℝ) ≤ L ^ 7 := by
      calc P * L ^ 6 * (Nat.factorial 7 : ℝ)
          = (P * (Nat.factorial 7 : ℝ)) * L ^ 6 := by ring
        _ ≤ L * L ^ 6 := mul_le_mul_of_nonneg_right hLP (by positivity)
        _ = L ^ 7 := by ring
    have h3 : P * L ^ 6 ≤ L ^ 7 / (Nat.factorial 7 : ℝ) := (le_div_iff₀ hF).mpr h2
    exact le_trans h3 h1
  -- `rpow L (s + 1) ≤ L ^ 5` for `s ≤ 4` and `L ≥ 1`.
  have hr : Real.rpow L (s + 1) ≤ L ^ 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 (show s + 1 ≤ (5 : ℝ) by linarith)
    have h5 : L ^ (5 : ℝ) = L ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h.trans_eq h5
  have hQ : 0 < Real.rpow L (s + 1) := Real.rpow_pos_of_pos hL0 _
  have hPQ : 0 < P * Real.rpow L (s + 1) := mul_pos hP hQ
  have hG' : Real.exp L ≤ G * (P * Real.rpow L (s + 1)) :=
    (div_le_iff₀ hPQ).mp hG
  have hG0 : 0 ≤ G := le_trans (div_nonneg (Real.exp_pos L).le hPQ.le) hG
  have hGR : G * (P * Real.rpow L (s + 1)) ≤ G * (P * L ^ 5) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hP.le) hG0
  have hPL5 : 0 < P * L ^ 5 := mul_pos hP (pow_pos hL0 5)
  have hLG : L ≤ G := by
    refine le_of_mul_le_mul_right ?_ hPL5
    calc L * (P * L ^ 5) = P * L ^ 6 := by ring
      _ ≤ Real.exp L := hexp
      _ ≤ G * (P * Real.rpow L (s + 1)) := hG'
      _ ≤ G * (P * L ^ 5) := hGR
  have hA : A ≤ |A| * L :=
    le_trans (le_abs_self A) (le_mul_of_one_le_right (abs_nonneg A) hL1)
  have hc' : c * L ≤ |c| * L := mul_le_mul_of_nonneg_right (le_abs_self c) hL0.le
  have hK : 0 ≤ |A| + |c| := by positivity
  calc A + c * L ≤ |A| * L + |c| * L := add_le_add hA hc'
    _ = (|A| + |c|) * L := by ring
    _ ≤ (|A| + |c|) * G := mul_le_mul_of_nonneg_left hLG hK

end Hilbert16.OneRateLayers
end PasteLogAbsorb

section PasteRatioDominanceBelowSide
namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- On the part of the rooms of the non-root bands below their sides, every later real part is small against a retained one, for tests carrying the chart backgrounds, at thresholds in the logarithms, their gaps and the error modulus only. -/
private theorem chart_ratio_dominance_belowSide (i : Fin m) (K : ℝ) (hK : 0 ≤ K) (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ {R : PacketRequest m n k b} (E : FlagChartExtension C) (T : PacketTest F n b R),
        (∀ sign j z, z ∈ (T.geometry.room sign j).domain → ∀ l,
          (T.geometry.determination sign j).background z l = E.background (T.ordinary.value z) l) →
        K ≤ T.geometry.sideWeight → (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j ≤ i → 0 < j.val → z ∈ (T.geometry.room sign j).belowSide →
          H.Ready T.path z.re → ∀ l, i < l →
            K * (flagScales E (T.input z) l).re ≤ (flagScales E (T.input z) i).re := by
  have hK1 : (0 : ℝ) < K + 1 := by linarith
  set e₀ : ℝ := 1 / (10 * (K + 1)) with he₀
  have he₀pos : 0 < e₀ := by positivity
  have he₀le : e₀ ≤ 1 / 10 := by
    rw [he₀]; gcongr; linarith
  obtain ⟨U, hU⟩ : ∃ U, ∀ u ≥ U, ε.value u ≤ e₀ :=
    Filter.mem_atTop_sets.mp (ε.tends_zero (Iic_mem_nhds he₀pos))
  set g₀ : ℝ := Real.log (4 * (K + 1)) with hg₀
  have hg₀nn : 0 ≤ g₀ := Real.log_nonneg (by linarith)
  have hexpg₀ : Real.exp (-g₀) = 1 / (4 * (K + 1)) := by
    rw [Real.exp_neg, hg₀, Real.exp_log (by positivity), one_div]
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  let H : RateThreshold m :=
    ⟨(.logarithm i, 8 * (1 + K)) :: (.logarithm last, Real.exp U) :: allGapComparisons m g₀⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simp only [H, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inl ⟨last, rfl⟩
    · obtain ⟨a, b', hab, rfl⟩ := mem_allGapComparisons.mp he
      exact Or.inr ⟨a, b', hab, rfl⟩
  intro R E T hbgT hKw herr sign j z hji hj0 hz hr l hil
  have hdom : z ∈ (T.geometry.room sign j).domain := hz.1
  have hside : signedHeight sign z ≤ (T.geometry.room sign j).side z.re := hz.2
  -- Readiness at a point of any room.
  have facts : ∀ (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
      8 * (1 + K) ≤ T.path.referenceLog i z.re ∧ T.geometry.error.value z.re ≤ e₀ ∧
        ∀ a b' : Fin m, a < b' →
          Real.exp (-(T.path.referenceLog a z.re - T.path.referenceLog b' z.re)) ≤
            1 / (4 * (K + 1)) := by
    intro j z hz hr
    have hstart : T.path.start < z.re := by
      have h1 := hz.1
      rw [T.geometry.common_start] at h1
      exact lt_of_le_of_lt T.geometry.path_start h1
    refine ⟨hr (.logarithm i, 8 * (1 + K)) (by simp [H]), ?_, ?_⟩
    · have hlast : T.path.smallestNode = last := by
        apply Fin.ext
        have := T.path.smallest_last
        simp only [last]; omega
      have h2 := hr (.logarithm last, Real.exp U) (by simp [H])
      change Real.exp U ≤ T.path.referenceLog last z.re at h2
      rw [← hlast, T.path.smallest_log z.re hstart, Real.exp_le_exp] at h2
      exact (herr z.re).trans (hU z.re h2)
    · intro a b' hab
      have h3 := hr (gapExpression a b', g₀)
        (by simp only [H, List.mem_cons]; exact Or.inr (Or.inr
          (mem_allGapComparisons.mpr ⟨a, b', hab, rfl⟩)))
      change g₀ ≤ T.path.referenceLog a z.re + -1 * T.path.referenceLog b' z.re at h3
      rw [← hexpg₀, Real.exp_le_exp]
      linarith
  have retained_pos : ∀ (j x : Fin m) z, j ≤ x → z ∈ (T.geometry.room sign j).domain →
      0 < ((T.geometry.determination sign j).scale x z).re := by
    intro j x z hjx hz
    refine lt_of_lt_of_le ?_ (T.geometry.retained_buffer sign j x z hjx hz)
    have hL := T.geometry.reference_positive sign j x z.re hz.1
    exact div_pos (by simp only [FreePath.scale]; exact Real.exp_pos _)
      (pow_pos (by linarith) _)
  rcases hji.lt_or_eq with hlt | hjeq
  · have hbg := hbgT sign j z hdom
    obtain ⟨hLi, he, hgap⟩ := facts j z hdom hr
    rw [flagScales_input_eq_scale E T hdom hbg l, flagScales_input_eq_scale E T hdom hbg i]
    have hpi := retained_pos j i z hji hdom
    set Zi := ((T.geometry.determination sign j).scale i z).re
    set Zl := ((T.geometry.determination sign j).scale l z).re
    have hKe : K * e₀ ≤ 1 / 10 := by
      rw [he₀, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hKq : K * (1 / (4 * (K + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hpos := Hilbert16.Separation.signedHeight_positive_of_nonroot T.geometry hj0 hdom
    by_cases hf : (T.geometry.room sign j).good z.re -
        (T.geometry.room sign j).collarWidth z.re < signedHeight sign z
    · have hlr := T.geometry.later_ratio sign j i l z hlt hil ⟨hdom, hf, hside⟩
      have hKe' : K * T.geometry.error.value z.re ≤ 1 :=
        (mul_le_mul_of_nonneg_left he hK).trans (hKe.trans (by norm_num))
      calc K * Zl ≤ K * (T.geometry.error.value z.re * Zi) :=
            mul_le_mul_of_nonneg_left hlr hK
        _ = (K * T.geometry.error.value z.re) * Zi := by ring
        _ ≤ 1 * Zi := mul_le_mul_of_nonneg_right hKe' hpi.le
        _ = Zi := one_mul _
    · push Not at hf
      have hc := (T.geometry.room sign j).collar_positive z.re hdom.1
      have hb := belowGood_later_ratio T.geometry hlt hil hdom hpos.le (by linarith)
        (he.trans he₀le)
      have hx := hgap i l hil
      have hcoef : K * (2 * Real.exp (-(T.path.referenceLog i z.re -
          T.path.referenceLog l z.re)) + 2 * T.geometry.error.value z.re) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hx hK
        have h2 := mul_le_mul_of_nonneg_left he hK
        nlinarith
      calc K * Zl ≤ K * ((2 * Real.exp (-(T.path.referenceLog i z.re -
            T.path.referenceLog l z.re)) + 2 * T.geometry.error.value z.re) * Zi) :=
            mul_le_mul_of_nonneg_left hb hK
        _ = (K * (2 * Real.exp (-(T.path.referenceLog i z.re -
            T.path.referenceLog l z.re)) + 2 * T.geometry.error.value z.re)) * Zi := by
            ring
        _ ≤ 1 * Zi := mul_le_mul_of_nonneg_right hcoef hpi.le
        _ = Zi := one_mul _
  · subst hjeq
    have hbg := hbgT sign j z hdom
    rw [flagScales_input_eq_scale E T hdom hbg l, flagScales_input_eq_scale E T hdom hbg j]
    exact leadBand_ratio_belowSide T.geometry hil hdom hside hK hKw

end Hilbert16.OneRateLayers
end PasteRatioDominanceBelowSide

section PasteLayerTaylorBound
namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

private def sliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem sliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    sliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [sliceDirs]

private theorem sliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (sliceDirs (n := n) (i :: w)) = sliceDirs w := by
  funext r
  change sliceDirs (n := n) (i :: w) r.succ = sliceDirs (n := n) w r
  simp [sliceDirs]

private theorem profileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (sliceDirs word) := by
  induction word generalizing X with
  | nil =>
    simp [complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
    have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
      (hv (X, c) hX).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
      hAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
    have hev : complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[𝓝 X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (sliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    change fderiv ℂ (complexProfileJet rest (fun Z => v (Z, c))) X (Pi.single i 1) = _
    rw [hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (sliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (sliceDirs rest)
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc :=
      hdiff.iteratedFDeriv_succ_apply_left' (m := sliceDirs (n := n) (i :: rest))
    rw [sliceDirs_cons_zero, sliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

private theorem smallTaylorCoeff_eq_slice_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  have h := profileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β) (hyeta.symm ▸ hy)
  rw [h, ← hyeta]
  rfl

private theorem smallTaylorCoeff_norm_le {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y0 : (Fin p → ℂ) × ComplexSpace n} {ρ M : ℝ} (hρ : 0 < ρ)
    (hpoly : ∀ y : (Fin p → ℂ) × ComplexSpace n, y.2 = y0.2 →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M)
    (β : Fin p → ℕ) :
    ‖smallTaylorCoeff v y0 β‖ ≤ M * ρ⁻¹ ^ (∑ t, β t) := by
  have hy0 : y0 ∈ room ∧ ‖v y0‖ ≤ M := by
    apply hpoly y0 rfl
    intro t
    simpa using hρ.le
  let g : ComplexSpace p → ℂ := fun X => v (X, y0.2)
  let U : Set (ComplexSpace p) := {X | (X, y0.2) ∈ room}
  have hUopen : IsOpen U := hroom.preimage (Continuous.prodMk continuous_id continuous_const)
  have hg : AnalyticOnNhd ℂ g U := by
    intro X hX
    exact (hv (X, y0.2) hX).comp₂ analyticAt_id analyticAt_const
  have hUp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y0.1 i‖ ≤ ρ) → Y ∈ U := by
    intro Y hY
    exact (hpoly (Y, y0.2) rfl hY).1
  have hMp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y0.1 i‖ ≤ ρ) → ‖g Y‖ ≤ M := by
    intro Y hY
    exact (hpoly (Y, y0.2) rfl hY).2
  have hjet := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
    (c := y0.1) (r := fun _ : Fin p => ρ) hg (fun _ => hρ) hUp hMp β
  have hpow : (∏ i, ρ ^ β i)⁻¹ = ρ⁻¹ ^ ∑ i, β i := by
    rw [Finset.prod_pow_eq_pow_sum, inv_pow]
  rw [smallTaylorCoeff_eq_slice_jet hroom hv hy0.1 β]
  simpa [g, hpow, multiIndexList] using hjet

private lemma flagFirstIndex_eq_of_leading {m : ℕ} {ν : Space m} (i : Fin m)
    (hpos : ν i ≠ 0) (hzero : ∀ j : Fin m, j < i → ν j = 0) :
    flagFirstIndex ν = i.val := by
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := ⟨i.val, i.isLt, hpos⟩
  have hle : Nat.find hex ≤ i.val := Nat.find_min' hex ⟨i.isLt, hpos⟩
  have hge : i.val ≤ Nat.find hex := by
    by_contra hlt
    have hlt' : Nat.find hex < i.val := not_le.mp hlt
    obtain ⟨hl, hne⟩ := Nat.find_spec hex
    have hj : (⟨Nat.find hex, hl⟩ : Fin m) < i := hlt'
    exact hne (hzero ⟨Nat.find hex, hl⟩ hj)
  have heq : Nat.find hex = i.val := le_antisymm hle hge
  unfold flagFirstIndex
  split_ifs
  exact heq

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

private lemma layerBoundedBox_sub_doubled {N : LayerFormalNormalization R}
    {B : LayerLibrarySize N} {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius)) :
    w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have ha : 3 / 2 * B.amplitude < 2 * B.amplitude := by
    linarith [B.amplitude_positive]
  have hi : 3 / 2 * B.inputRadius < 2 * B.inputRadius := by
    linarith [B.input_positive]
  have hp : 3 / 2 * B.parameterRadius < 2 * B.parameterRadius := by
    linarith [B.parameter_positive]
  exact ⟨h1.trans ha, h2.trans ha, h3.trans hi, h4.trans hp⟩

private lemma layerTheta_sub_eq {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (y y' : (Fin (m + 3) → ℂ) × ComplexSpace n) (hy2 : y'.2 = y.2) :
    layerTheta Y y' - layerTheta Y y =
      (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * (y'.1 (layerRatioIndex l) - y.1 (layerRatioIndex l))) +
        (Y.clock.value y.2) * (y'.1 2 - y.1 2) := by
  unfold layerTheta
  rw [hy2]
  have hring : (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * y'.1 (layerRatioIndex l) +
        Y.clock.value y.2 * y'.1 2) -
      (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l) +
        Y.clock.value y.2 * y.1 2) =
      (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * y'.1 (layerRatioIndex l) -
        ∑ l : Fin m, (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l)) +
      (Y.clock.value y.2 * y'.1 2 -
        Y.clock.value y.2 * y.1 2) := by ring
  rw [hring, ← Finset.sum_sub_distrib]
  have h1 : ∀ l : Fin m, (layerRatioCoeff A l : ℂ) * y'.1 (layerRatioIndex l) -
      (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l) =
      (layerRatioCoeff A l : ℂ) * (y'.1 (layerRatioIndex l) - y.1 (layerRatioIndex l)) := fun l => by ring
  simp_rw [h1]
  ring

/- Proof sketch. (The clock term of `Θ` in `layerTheta` is `o · y₂`, 07-regular.tex:436–445.) For `lead < j` the arguments `ζ` (index 0, exponent the clock coefficients, first index `lead`) and `Z_i ζ` (index 1, exponent `c - F_i`, first index `lead` since `F_i` vanishes up to `lead` by `F.triangular`) are early, and so is `h₀` (index 2) by `hσ`; so `y.1 0 = y.1 1 = y.1 2 = 0`. Let `r := 1 / (16 * (1 + ∑ l, |layerRatioCoeff A l| + K₀ / layerLeadCoeff A))`. On the polydisc `{y + (v, 0) : ‖v‖ ≤ r}` the second component is fixed and `Θ` changes by at most `1/16` (`hK₀`), so `‖Θ‖ ≤ 7/16 < 1/2`, `‖1 + Θ‖ ≥ 1/2`, `‖y.1 0‖, ‖y.1 1‖, ‖y.1 2‖ ≤ r ≤ 1`; the derived coefficients `layerJetCoefficient C word X.coefficient κ ℓ d` are bounded by `G^(d+1) d!` on the `3/2` box (`exists_layerJetCoefficient_gevrey_wide`). Hence `‖layerValue … κ d‖ ≤ M₁ := (κ + 1) G (A₀ · 2)^κ 2^d` there, and the value is analytic on a neighbourhood (`analyticOnNhd_layerValue_wide`). Cauchy estimates for `iteratedFDeriv ℂ` along the coordinate directions (iterate the one-variable Cauchy estimate as in `complexIndependentJet_bound_of_ball`, `Hilbert16/ExactZeroCharts/ComplexJetCauchy.lean`) give `‖smallTaylorCoeff … y β‖ ≤ M₁ (|β| + 1)^{|β|} / r^{|β|}`. -/
/-- After the leading node and the first index of the inverse leading clock, the Taylor coefficients of the layer value at points with the early arguments at zero, bounded arguments in the `3/2` box and `|Θ| ≤ 3/8` are bounded. Source: `07-regular.tex:459–509,528–557`. -/
private theorem layerValue_smallTaylorCoeff_bound (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (κ d j : ℕ)
    (hl : (layerLeadNode A).val < j) (hσ : layerInverseIndex A < j) (β : Fin (m + 3) → ℕ) {K₀ : ℝ}
    (hK₀ : ∀ w ∈ Y.ordinaryDomain, ‖Y.clock.value w‖ ≤ K₀) :
    ∃ M : ℝ, ∀ y : (Fin (m + 3) → ℂ) × ComplexSpace n, y.2 ∈ Y.ordinaryDomain →
      layerBoundedPointAt Y y.2 ∈
        layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
      (∀ t, (layerPresentation X C word Y 0 0).Early j t → y.1 t = 0) → ‖layerTheta Y y‖ ≤ 3 / 8 →
      ‖smallTaylorCoeff (layerValue X C word Y κ d) y β‖ ≤ M := by
  obtain ⟨G, hGpos, hG⟩ := exists_layerJetCoefficient_gevrey_wide X C word κ
  have hA0 : 0 < layerLeadCoeff A := layerLeadCoeff_pos A
  have hsum : 0 ≤ ∑ l : Fin m, |layerRatioCoeff A l| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨denom, hdenom⟩ : ∃ r : ℝ,
      r = 1 + (∑ l : Fin m, |layerRatioCoeff A l|) + (max 0 K₀ + 1) := ⟨_, rfl⟩
  have hdenom_one : 1 ≤ denom := by
    rw [hdenom]
    linarith [le_max_left 0 K₀]
  have hdenom_pos : 0 < denom := by linarith
  have hdenom_ne : denom ≠ 0 := ne_of_gt hdenom_pos
  obtain ⟨ρ, hρdef⟩ : ∃ r : ℝ, r = (1 / 16) / denom := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    rw [hρdef]
    exact div_pos (by norm_num) hdenom_pos
  have hρ_denom : denom * ρ = 1 / 16 := by
    rw [hρdef]
    field_simp
  have hρ_le_one : ρ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hdenom_one hρ.le
    rw [one_mul, hρ_denom] at h
    linarith
  obtain ⟨termB, htermB⟩ : ∃ r : ℝ,
      r = G ^ (d + 1) * (d.factorial : ℝ) * (2 * layerLeadCoeff A + 1) ^ κ * (2 : ℝ) ^ d :=
    ⟨_, rfl⟩
  obtain ⟨M_poly, hM_poly⟩ : ∃ r : ℝ, r = (κ + 1 : ℝ) * termB := ⟨_, rfl⟩
  refine ⟨M_poly * ρ⁻¹ ^ (∑ t, β t), fun y hy2 hyb hearly hθ => ?_⟩
  set t0 : Fin (layerPresentation X C word Y 0 0).count := ⟨0, by change 0 < m + 3; omega⟩
  have hearly0 : y.1 t0 = 0 := by
    apply hearly t0
    have hpos : (layerPrimary A).coefficient (layerLeadNode A) ≠ 0 := ne_of_gt hA0
    have hzero : ∀ l : Fin m, l < layerLeadNode A → (layerPrimary A).coefficient l = 0 :=
      (layerPrimary A).positive_leading.choose_spec.2
    have hfirst : flagFirstIndex ((layerPrimary A).coefficient) = (layerLeadNode A).val :=
      flagFirstIndex_eq_of_leading (layerLeadNode A) hpos hzero
    have he : layerExponent A t0 = (layerPrimary A).coefficient := by
      unfold layerExponent; simp [t0]
    change flagFirstIndex (layerExponent A t0) < j
    rw [he, hfirst]
    exact hl
  set t1 : Fin (layerPresentation X C word Y 0 0).count := ⟨1, by change 1 < m + 3; omega⟩
  have hearly1 : y.1 t1 = 0 := by
    apply hearly t1
    let i := layerLeadNode A
    have hpos : ((layerPrimary A).coefficient - F.coefficient i) i ≠ 0 := by
      have h1 : F.coefficient i i = 0 := F.triangular i i (le_refl i)
      simp only [Pi.sub_apply, h1, sub_zero]
      exact ne_of_gt hA0
    have hzero : ∀ l : Fin m, l < i → ((layerPrimary A).coefficient - F.coefficient i) l = 0 := by
      intro l hl_i
      have h1 : (layerPrimary A).coefficient l = 0 :=
        (layerPrimary A).positive_leading.choose_spec.2 l hl_i
      have h2 : F.coefficient i l = 0 := F.triangular i l (le_of_lt hl_i)
      simp only [Pi.sub_apply, h1, h2, sub_zero]
    have hfirst : flagFirstIndex ((layerPrimary A).coefficient - F.coefficient i) = i.val :=
      flagFirstIndex_eq_of_leading i hpos hzero
    have he : layerExponent A t1 = (layerPrimary A).coefficient - F.coefficient i := by
      unfold layerExponent; simp [t1, i]
    change flagFirstIndex (layerExponent A t1) < j
    rw [he, hfirst]
    exact hl
  set t2 : Fin (layerPresentation X C word Y 0 0).count := ⟨2, by change 2 < m + 3; omega⟩
  have hearly2 : y.1 t2 = 0 := by
    apply hearly t2
    have he : layerExponent A t2 = F.coefficient (layerLeadNode A) := by
      unfold layerExponent; simp [t2]
    change flagFirstIndex (layerExponent A t2) < j
    rw [he]
    exact hσ
  have hy0_eq : y.1 0 = 0 := hearly0
  have hy1_eq : y.1 1 = 0 := hearly1
  have hy2_eq : y.1 2 = 0 := hearly2
  let room := {y | AnalyticAt ℂ (layerValue X C word Y κ d) y}
  have hroom : IsOpen room := isOpen_analyticAt ℂ (layerValue X C word Y κ d)
  have hv : AnalyticOnNhd ℂ (layerValue X C word Y κ d) room := fun _ h => h
  have hpoly : ∀ y' : (Fin (m + 3) → ℂ) × ComplexSpace n, y'.2 = y.2 →
      (∀ t, ‖y'.1 t - y.1 t‖ ≤ ρ) → y' ∈ room ∧ ‖layerValue X C word Y κ d y'‖ ≤ M_poly := by
    intro y' hy2' hyd
    have hy2_ord : y'.2 ∈ Y.ordinaryDomain := hy2' ▸ hy2
    -- The clock term contributes `|o · Δy₂| ≤ K₀ ρ`: no division by the leading coefficient.
    have hθ_diff : ‖layerTheta Y y' - layerTheta Y y‖ ≤ 1 / 16 := by
      have hnorm_le : ‖layerTheta Y y' - layerTheta Y y‖ ≤
          (∑ l : Fin m, |layerRatioCoeff A l| * ρ) + K₀ * ρ := by
        rw [layerTheta_sub_eq Y y y' hy2']
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)) ?_
        · rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (hyd (layerRatioIndex l)) (abs_nonneg _)
        · have hclk : ‖Y.clock.value y.2‖ ≤ K₀ := hK₀ y.2 hy2
          rw [norm_mul]
          exact mul_le_mul hclk (hyd 2) (norm_nonneg _) ((norm_nonneg _).trans hclk)
      have hcomb : (∑ l : Fin m, |layerRatioCoeff A l| * ρ) + K₀ * ρ =
          ((∑ l : Fin m, |layerRatioCoeff A l|) + K₀) * ρ := by
        rw [← Finset.sum_mul, ← add_mul]
      rw [hcomb] at hnorm_le
      have hle_denom : (∑ l : Fin m, |layerRatioCoeff A l|) + K₀ ≤ denom := by
        rw [hdenom]
        linarith [le_max_right 0 K₀]
      have h116 : ((∑ l : Fin m, |layerRatioCoeff A l|) + K₀) * ρ ≤ 1 / 16 := by
        calc ((∑ l : Fin m, |layerRatioCoeff A l|) + K₀) * ρ
            ≤ denom * ρ := mul_le_mul_of_nonneg_right hle_denom hρ.le
          _ = 1 / 16 := hρ_denom
      exact hnorm_le.trans h116
    have hθ_bound : ‖layerTheta Y y'‖ ≤ 7 / 16 := by
      have htri : ‖layerTheta Y y'‖ - ‖layerTheta Y y‖ ≤ ‖layerTheta Y y' - layerTheta Y y‖ :=
        norm_sub_norm_le _ _
      linarith
    have hθ_lt_half : ‖layerTheta Y y'‖ < 1 / 2 := by linarith
    have hbpt_eq : layerBoundedPointAt Y y'.2 = layerBoundedPointAt Y y.2 := by
      dsimp [layerBoundedPointAt]; rw [hy2']
    have hbpt_doubled : layerBoundedPointAt Y y'.2 ∈
        layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) := by
      rw [hbpt_eq]
      exact layerBoundedBox_sub_doubled hyb
    have hy'_wide : y' ∈ layerWideRoom (B := B) Y := ⟨hy2_ord, hbpt_doubled, hθ_lt_half⟩
    have hy'_ana : y' ∈ room := analyticOnNhd_layerValue_wide X C word Y κ d y' hy'_wide
    refine ⟨hy'_ana, ?_⟩
    have hy0_le : ‖y'.1 0‖ ≤ 1 := by
      have := hyd 0; rw [hy0_eq, sub_zero] at this; exact this.trans hρ_le_one
    have hy1_le : ‖y'.1 1‖ ≤ 1 := by
      have := hyd 1; rw [hy1_eq, sub_zero] at this; exact this.trans hρ_le_one
    have hy2_le : ‖y'.1 2‖ ≤ 1 := by
      have := hyd 2; rw [hy2_eq, sub_zero] at this; exact this.trans hρ_le_one
    have h1θ_le : ‖1 + layerTheta Y y'‖ ≤ 2 := by
      have := norm_add_le (1 : ℂ) (layerTheta Y y')
      simp only [norm_one] at this
      linarith
    have h1θ_ge : (1 : ℝ) / 2 ≤ ‖1 + layerTheta Y y'‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖-layerTheta Y y'‖ ≤ ‖(1 : ℂ) - (-layerTheta Y y')‖ :=
        norm_sub_norm_le _ _
      simp only [norm_one, norm_neg, sub_neg_eq_add] at htri
      linarith
    have h1θ_pos : 0 < ‖1 + layerTheta Y y'‖ := by linarith
    have h1θ_inv_le : ‖(1 + layerTheta Y y')⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      have hinv : ‖1 + layerTheta Y y'‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
        (inv_le_inv₀ h1θ_pos (by norm_num)).mpr h1θ_ge
      have htwo : (1 / 2 : ℝ)⁻¹ = (2 : ℝ) := by norm_num
      rwa [htwo] at hinv
    have hGnn : 0 ≤ G ^ (d + 1) * (d.factorial : ℝ) :=
      mul_nonneg (pow_nonneg hGpos.le _) (Nat.cast_nonneg _)
    have hL : 0 ≤ (2 * layerLeadCoeff A + 1) ^ κ := pow_nonneg (by linarith) _
    have hterm_le : ∀ ℓ ∈ Finset.range (κ + 1),
        ‖layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y'.2) *
            y'.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y'.1 1 * (1 + layerTheta Y y')) ^ ℓ *
            (y'.1 2 * (1 + layerTheta Y y')⁻¹) ^ d‖ ≤ termB := by
      intro ℓ hℓ
      have hℓκ : ℓ ≤ κ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
      rw [hbpt_eq]
      have hc_le : ‖layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y.2)‖ ≤
          G ^ (d + 1) * (d.factorial : ℝ) :=
        hG κ (le_refl κ) ℓ d (layerBoundedPointAt Y y.2) hyb
      have ha_le : ‖y'.1 0 ^ (κ - ℓ)‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hy0_le
      have hb_le : ‖((layerLeadCoeff A : ℂ) * y'.1 1 * (1 + layerTheta Y y')) ^ ℓ‖ ≤
          (2 * layerLeadCoeff A + 1) ^ κ := by
        rw [norm_pow]
        have hbase : ‖(layerLeadCoeff A : ℂ) * y'.1 1 * (1 + layerTheta Y y')‖ ≤
            2 * layerLeadCoeff A := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA0.le]
          calc layerLeadCoeff A * ‖y'.1 1‖ * ‖1 + layerTheta Y y'‖
              ≤ layerLeadCoeff A * 1 * 2 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hy1_le hA0.le) h1θ_le
                  (norm_nonneg _) (mul_nonneg hA0.le zero_le_one)
            _ = 2 * layerLeadCoeff A := by ring
        have hbase2 : ‖(layerLeadCoeff A : ℂ) * y'.1 1 * (1 + layerTheta Y y')‖ ≤
            2 * layerLeadCoeff A + 1 :=
          hbase.trans (by linarith)
        have hpow1 : ‖(layerLeadCoeff A : ℂ) * y'.1 1 * (1 + layerTheta Y y')‖ ^ ℓ ≤
            (2 * layerLeadCoeff A + 1) ^ ℓ :=
          pow_le_pow_left₀ (norm_nonneg _) hbase2 ℓ
        have hpow2 : (2 * layerLeadCoeff A + 1) ^ ℓ ≤ (2 * layerLeadCoeff A + 1) ^ κ :=
          pow_le_pow_right₀ (by linarith [hA0]) hℓκ
        exact hpow1.trans hpow2
      have hd_le : ‖(y'.1 2 * (1 + layerTheta Y y')⁻¹) ^ d‖ ≤ (2 : ℝ) ^ d := by
        rw [norm_pow]
        have hbase : ‖y'.1 2 * (1 + layerTheta Y y')⁻¹‖ ≤ 2 := by
          rw [norm_mul]
          calc ‖y'.1 2‖ * ‖(1 + layerTheta Y y')⁻¹‖
              ≤ 1 * 2 := mul_le_mul hy2_le h1θ_inv_le (norm_nonneg _) zero_le_one
            _ = 2 := by ring
        exact pow_le_pow_left₀ (norm_nonneg _) hbase d
      rw [norm_mul, norm_mul, norm_mul, htermB]
      have h1 : ‖layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y.2)‖ *
          ‖y'.1 0 ^ (κ - ℓ)‖ ≤ G ^ (d + 1) * (d.factorial : ℝ) * 1 :=
        mul_le_mul hc_le ha_le (norm_nonneg _) hGnn
      rw [mul_one] at h1
      have h2 : ‖layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y.2)‖ *
          ‖y'.1 0 ^ (κ - ℓ)‖ *
          ‖((layerLeadCoeff A : ℂ) * y'.1 1 * (1 + layerTheta Y y')) ^ ℓ‖ ≤
          G ^ (d + 1) * (d.factorial : ℝ) * (2 * layerLeadCoeff A + 1) ^ κ :=
        mul_le_mul h1 hb_le (norm_nonneg _) hGnn
      exact mul_le_mul h2 hd_le (norm_nonneg _) (mul_nonneg hGnn hL)
    unfold layerValue
    refine (norm_sum_le _ _).trans ?_
    have hsum_le : ∑ ℓ ∈ Finset.range (κ + 1),
        ‖layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y'.2) *
          y'.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y'.1 1 * (1 + layerTheta Y y')) ^ ℓ *
          (y'.1 2 * (1 + layerTheta Y y')⁻¹) ^ d‖ ≤ ∑ ℓ ∈ Finset.range (κ + 1), termB :=
      Finset.sum_le_sum hterm_le
    have hcard : ∑ ℓ ∈ Finset.range (κ + 1), termB = (κ + 1 : ℝ) * termB := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcard] at hsum_le
    rw [hM_poly]
    exact hsum_le
  exact smallTaylorCoeff_norm_le hroom hv hρ hpoly β

end Hilbert16.OneRateLayers
end PasteLayerTaylorBound

section PasteLayerPrefixLate
namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

/-- After the leading node and the first index of `h₀`, the prefix function of a
label is holomorphic and bounded by `M exp (c s)` on complex balls of radius
`ε₀ exp (-c s) (C₀ W)^{-(m+1)}` about every point of the prefix domain whose
scales from node `j` on are bounded by `W ≥ 1` and have real parts of modulus at
most `s`. Source: `07-regular.tex:459–509,528–557`. -/
private theorem layerPrefixLate_ball (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (j : Fin m) (α : Space j.val)
    (hl : (layerLeadNode A).val < j.val) (hσ : layerInverseIndex A < j.val) :
    ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ layerPrefixDomain X C word (layerChartData A) j.val,
        (∀ l, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ W) →
        (∀ l, j ≤ l → |(flagScales (layerChartExtension A) x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α)
          (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
          ‖layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α x‖ ≤ M * Real.exp (c * s) := by
  classical
  have hρ : 0 < layerChartRadius A := layerChartRadius_pos A
  have h2ρ : 0 < 2 * layerChartRadius A := by positivity
  set Yb := layerBaseChartData A with hYb
  set Y₂ := Yb.restrict (2 * layerChartRadius A) h2ρ with hY₂
  have hj : j.val ≤ m := j.isLt.le
  set κ := layerCharge A α with hκ
  have hball : Metric.ball (complexify b) (2 * (2 * layerChartRadius A)) ⊆ Yb.ordinaryDomain := by
    have h := ball_layerChartRadius A
    rwa [show 2 * (2 * layerChartRadius A) = 4 * layerChartRadius A by ring]
  obtain ⟨K₀, hK₀⟩ := LayerChartData.exists_restrict_clock_bound Yb h2ρ hball
  obtain ⟨K₁, hK₁⟩ := exists_layerFactor_restrict_bound Yb h2ρ hball
  obtain ⟨C₀, hC₀, hmot⟩ := layerLatePoint_motion A
  obtain ⟨c₁, κ₁, hc₁, hκ₁, hθ⟩ := layerTheta_pointAt_motion X C word Y₂ j.val (max 1 K₁) K₀
  obtain ⟨Dd, hDd⟩ := layerPrefixValue_late_eq_sum X C word Y₂ j.val hj α hσ
  have hfin := (layerPresentation X C word Y₂ 0 0).matches_finite j.val hj α
  choose Mb hMb using fun (d : ℕ) (β : Fin (m + 3) → ℕ) =>
    layerValue_smallTaylorCoeff_bound X C word Y₂ κ d j.val hl hσ β hK₀
  -- constants
  set nν : Fin (m + 3) → ℝ := fun t => ∑ l, |layerExponent A t l| with hnν
  have hnν0 : ∀ t, 0 ≤ nν t := fun t => Finset.sum_nonneg fun l _ => abs_nonneg _
  set cβ : (Fin (m + 3) → ℕ) → ℝ := fun β => ∑ t, (β t : ℝ) * nν t with hcβ
  have hcβ0 : ∀ β, 0 ≤ cβ β := fun β => Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (hnν0 t)
  set c := c₁ + ∑ β ∈ hfin.toFinset, cβ β with hc
  have hc0 : 0 ≤ c := add_nonneg hc₁ (Finset.sum_nonneg fun β _ => hcβ0 β)
  have hc₁c : c₁ ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg fun β _ => hcβ0 β)
  have hcβc : ∀ β ∈ hfin.toFinset, cβ β ≤ c := fun β hβ =>
    (Finset.single_le_sum (fun β _ => hcβ0 β) hβ).trans (le_add_of_nonneg_left hc₁)
  set K₁' := max 1 K₁ with hK₁'
  have hK₁'1 : 1 ≤ K₁' := le_max_left _ _
  set M := ∑ d ∈ Finset.range (Dd + 1), ∑ β ∈ hfin.toFinset,
    |Mb d β| * K₁' ^ (∑ t, β t) * Real.exp c with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun β _ => by positivity
  set μ := min B.amplitude (min B.inputRadius B.parameterRadius) / 2 with hμ
  have hμ0 : 0 < μ := by
    have := B.amplitude_positive; have := B.input_positive; have := B.parameter_positive
    simp only [hμ]; positivity
  set ε₀ := min 1 (min μ (1 / κ₁)) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min one_pos (lt_min hμ0 (by positivity))
  have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀μ : ε₀ ≤ μ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀κ : ε₀ * κ₁ ≤ 1 := by
    have h' : ε₀ ≤ 1 / κ₁ := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hκ₁] at h'
    linarith
  refine ⟨C₀, ε₀, M, c, hC₀, hε₀0, hM0, hc0, ?_⟩
  intro W s hW hs x₀ hx₀ hWx hsx
  set ε := ε₀ * Real.exp (-(c * s)) with hε
  have hεpos : 0 < ε := by positivity
  have hexp1 : Real.exp (-(c * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hεε₀ : ε ≤ ε₀ := by
    calc ε = ε₀ * Real.exp (-(c * s)) := rfl
      _ ≤ ε₀ * 1 := mul_le_mul_of_nonneg_left hexp1 hε₀0.le
      _ = ε₀ := mul_one _
  have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
  have hεκ : ε * κ₁ * Real.exp (c₁ * s) ≤ 1 := by
    have h1 : Real.exp (-(c * s)) * Real.exp (c₁ * s) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    calc ε * κ₁ * Real.exp (c₁ * s) = ε₀ * κ₁ * (Real.exp (-(c * s)) * Real.exp (c₁ * s)) := by
          rw [hε]; ring
      _ ≤ ε₀ * κ₁ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := by linarith
  -- facts at the center
  have hx₀ord : complexOrdinaryPart x₀ ∈ Yb.ordinaryDomain ∩
      Metric.ball (complexify b) (layerChartRadius A) :=
    LayerChartData.restrict_ordinaryDomain Yb _ hρ hx₀.1.1
  have hx₀Y : complexOrdinaryPart x₀ ∈ Y₂.ordinaryDomain :=
    LayerChartData.mem_restrict_ordinaryDomain Yb _ h2ρ hx₀ord.1
      (Metric.ball_subset_ball (by linarith) hx₀ord.2)
  have hx₀θ : ‖layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x₀)‖ < 1 / 4 :=
    hx₀.1.2.2.2
  have hx₀box : layerBoundedPointAt Yb (complexOrdinaryPart x₀) ∈
      layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius := hx₀.2
  -- facts on the ball
  have hfacts : ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
      complexOrdinaryPart x ∈ Y₂.ordinaryDomain ∧
      layerBoundedPointAt Y₂ (complexOrdinaryPart x) ∈
        layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) ∧
      ‖layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x)‖ ≤ 3 / 8 ∧
      (∀ l : Fin m, j.val ≤ l.val → |(flagScales (layerBaseExtension D) x l).re| ≤ s + 1) ∧
      x ∈ layerWideDomain X C word Y₂ j.val := by
    intro x hx
    have hd : ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) := by
      rw [Metric.mem_ball, dist_eq_norm] at hx; exact hx
    obtain ⟨hxo, hxb, hbpt, -, hclk, hsc, hfac⟩ := hmot j W ε hW hεpos hε1 x₀ x hx₀ord.2 hWx hd
    have hxY : complexOrdinaryPart x ∈ Y₂.ordinaryDomain :=
      LayerChartData.mem_restrict_ordinaryDomain Yb _ h2ρ hxo hxb
    have hbox : layerBoundedPointAt Y₂ (complexOrdinaryPart x) ∈
        layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) :=
      mem_layerBoundedBox_of_near hx₀box (hbpt.trans (hεε₀.trans hε₀μ))
    have hθx := hθ s ε x₀ x hs hεpos.le
      (fun l hl => hsx l (Fin.le_iff_val_le_val.mpr hl))
      (fun l hl => hsc l (Fin.le_iff_val_le_val.mpr hl))
      (fun t => (hK₁ _ hxY t).trans (le_max_right _ _)) hfac (hK₀ _ hx₀Y) hclk hεκ
    have hθ38 : ‖layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x)‖ ≤ 3 / 8 := by
      have := norm_sub_norm_le (layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x))
        (layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x₀))
      linarith
    refine ⟨hxY, hbox, hθ38, ?_, hxY, hxY,
      layerBoundedBox_mono (by linarith [B.amplitude_positive]) (by linarith [B.input_positive])
        (by linarith [B.parameter_positive]) hbox, by linarith⟩
    intro l hl
    have h1 := hsx l (Fin.le_iff_val_le_val.mpr hl)
    have h2 := hsc l (Fin.le_iff_val_le_val.mpr hl)
    have h3 : |(flagScales (layerBaseExtension D) x l).re - (flagScales (layerBaseExtension D) x₀ l).re| ≤ ε := by
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans h2
    have h4 := abs_sub_abs_le_abs_sub (flagScales (layerBaseExtension D) x l).re
      (flagScales (layerBaseExtension D) x₀ l).re
    change |(flagScales (layerChartExtension A) x₀ l).re| ≤ s at h1
    have h5 : |(flagScales (layerBaseExtension D) x₀ l).re| ≤ s := h1
    linarith
  have hU : IsOpen (layerWideDomain X C word Y₂ j.val) :=
    (layerWidePresentation X C word Y₂ 0 0).isOpen_extractDomain j.val
  have hval : layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α =
      layerPrefixValue X C word Y₂ j.val hj α := rfl
  rw [hval]
  constructor
  · intro x hx
    have hxU := (hfacts x hx).2.2.2.2
    have hg : AnalyticAt ℂ (fun y => ∑ d ∈ Finset.range (Dd + 1),
        (layerPresentation X C word Y₂ κ d).extract j.val hj α y) x := by
      refine (Finset.analyticAt_sum (Finset.range (Dd + 1)) fun d _ =>
        (layerWidePresentation X C word Y₂ κ d).analyticOnNhd_extract j.val hj α x hxU).congr
          (Filter.Eventually.of_forall fun y => ?_)
      rw [Finset.sum_apply]; rfl
    exact hg.congr (Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy => (hDd y hy).symm)
  · intro x hx
    obtain ⟨hxY, hbox, hθ38, hre, hxU⟩ := hfacts x hx
    rw [hDd x hxU, hM, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [(layerPresentation X C word Y₂ κ d).extract_eq_sum j.val hj α hfin x, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β hβ => ?_)
    have hearly : ∀ t, (layerPresentation X C word Y₂ 0 0).Early j.val t →
        ((layerPresentation X C word Y₂ 0 0).pointAt j.val x).1 t = 0 := fun t ht => by
      simp only [FlagPresentation.pointAt, if_pos ht]
    have hcoef : ‖smallTaylorCoeff (layerValue X C word Y₂ κ d)
        ((layerPresentation X C word Y₂ 0 0).pointAt j.val x) β‖ ≤ |Mb d β| :=
      (hMb d β ((layerPresentation X C word Y₂ 0 0).pointAt j.val x) hxY hbox hearly hθ38).trans
        (le_abs_self _)
    have hpt : (layerPresentation X C word Y₂ κ d).pointAt j.val x =
        (layerPresentation X C word Y₂ 0 0).pointAt j.val x := rfl
    have hsh : ∀ t, ‖(layerPresentation X C word Y₂ κ d).shifted j.val t x‖ ≤
        Real.exp (nν t * (s + 1)) * K₁' := by
      intro t
      simp only [FlagPresentation.shifted, norm_mul]
      exact mul_le_mul (norm_flagShiftFrom_le _ j.val (layerExponent A t) x (by linarith) hre)
        ((hK₁ _ hxY t).trans (le_max_right _ _)) (norm_nonneg _) (Real.exp_pos _).le
    have hprod : ‖∏ t, (layerPresentation X C word Y₂ κ d).shifted j.val t x ^ β t‖ ≤
        Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := by
      rw [norm_prod]
      have hprodEq : ∏ t, (Real.exp (nν t * (s + 1)) * K₁') ^ β t =
          Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := by
        rw [Finset.prod_congr rfl (fun t _ => mul_pow (Real.exp (nν t * (s + 1))) K₁' (β t)),
          Finset.prod_mul_distrib]
        congr 1
        · rw [Finset.prod_congr rfl (fun t _ => (Real.exp_nat_mul (nν t * (s + 1)) (β t)).symm),
            ← Real.exp_sum]
          congr 1
          show ∑ t, (β t : ℝ) * (nν t * (s + 1)) = (∑ t, (β t : ℝ) * nν t) * (s + 1)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
        · exact Finset.prod_pow_eq_pow_sum _ _ _
      calc ∏ t, ‖(layerPresentation X C word Y₂ κ d).shifted j.val t x ^ β t‖
          ≤ ∏ t, (Real.exp (nν t * (s + 1)) * K₁') ^ β t := by
            refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) (fun t _ => ?_)
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hsh t) _
        _ = Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := hprodEq
    have hexpc : Real.exp (cβ β * (s + 1)) ≤ Real.exp c * Real.exp (c * s) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hcβc β hβ, hcβ0 β])
    rw [norm_mul, hpt]
    calc ‖smallTaylorCoeff (layerPresentation X C word Y₂ κ d).value
          ((layerPresentation X C word Y₂ 0 0).pointAt j.val x) β‖ *
          ‖∏ t, (layerPresentation X C word Y₂ κ d).shifted j.val t x ^ β t‖
        ≤ |Mb d β| * (Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t)) :=
          mul_le_mul hcoef hprod (norm_nonneg _) (abs_nonneg _)
      _ ≤ |Mb d β| * (Real.exp c * Real.exp (c * s) * K₁' ^ (∑ t, β t)) := by
          gcongr
      _ = |Mb d β| * K₁' ^ (∑ t, β t) * Real.exp c * Real.exp (c * s) := by ring

end Hilbert16.OneRateLayers
end PasteLayerPrefixLate

section PastePolarizedJetBound
namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

open scoped Topology

section IteratedDirectionalJets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- At a complex-differentiable point the real Fréchet derivative agrees with the complex
one. -/
private theorem fderiv_real_apply_eq_fderiv_complex {g : V → ℂ} {y v : V}
    (hg : DifferentiableAt ℂ g y) : (fderiv ℝ g y) v = (fderiv ℂ g y) v := by
  rw [DifferentiableAt.fderiv_restrictScalars ℝ hg]
  rfl

/-- Iterated real derivative along a fixed finite list of directions. -/
private def iterDirJet (dirs : List V) (f : V → ℂ) : V → ℂ :=
  match dirs with
  | [] => f
  | d :: rest => fun x => fderiv ℝ (iterDirJet rest f) x d

/-- Iterated directional derivatives of an analytic function are analytic. -/
private theorem iterDirJet_analytic {U : Set V} (hU : IsOpen U) {f : V → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (dirs : List V) :
    AnalyticOnNhd ℂ (iterDirJet dirs f) U := by
  induction dirs with
  | nil => simpa only [iterDirJet] using hf
  | cons d rest ih =>
    have hdiff : ∀ y ∈ U, DifferentiableAt ℂ (iterDirJet rest f) y :=
      fun y hy => (ih y hy).differentiableAt
    have hCval : ∀ y ∈ U,
        (fderiv ℂ (iterDirJet rest f) y) d = iterDirJet (d :: rest) f y := by
      intro y hy
      simp only [iterDirJet]
      exact (fderiv_real_apply_eq_fderiv_complex (hdiff y hy)).symm
    have hfull : AnalyticOnNhd ℂ (fderiv ℂ (iterDirJet rest f)) U :=
      AnalyticOnNhd.fderiv ih
    have happ : AnalyticOnNhd ℂ
        (fun y => (fderiv ℂ (iterDirJet rest f) y) d) U :=
      (ContinuousLinearMap.apply ℂ ℂ d).comp_analyticOnNhd hfull
    have heq : Set.EqOn
        (fun y => (fderiv ℂ (iterDirJet rest f) y) d)
        (iterDirJet (d :: rest) f) U :=
      fun y hy => hCval y hy
    exact AnalyticOnNhd.congr' happ
      (Filter.eventuallyEq_of_mem hU.mem_nhdsSet_self heq)

/-- One complex derivative of a slice is the real directional derivative. -/
private theorem fderiv_apply_eq_deriv_slice {g : V → ℂ} {x v : V}
    (hg : DifferentiableAt ℂ g x) :
    (fderiv ℝ g x) v = deriv (fun w : ℂ => g (x + w • v)) 0 := by
  have h1 : HasDerivAt (fun w : ℂ => w • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).smul_const v
    rw [one_smul] at h
    exact h
  have hline : HasDerivAt (fun w : ℂ => x + w • v) v 0 := by
    have h2 := (hasDerivAt_const (0 : ℂ) x).add h1
    rw [zero_add] at h2
    exact h2
  have hline_diff : DifferentiableAt ℂ (fun w : ℂ => x + w • v) 0 :=
    hline.differentiableAt
  have e0 : (fun w : ℂ => x + w • v) (0 : ℂ) = x := by simp
  have hg0 : DifferentiableAt ℂ g ((fun w : ℂ => x + w • v) 0) := by
    rw [e0]; exact hg
  have hcomp := fderiv_comp_deriv (f := fun w : ℂ => x + w • v) (x := 0)
    hg0 hline_diff
  rw [hline.deriv] at hcomp
  simp only [zero_smul, add_zero] at hcomp
  rw [fderiv_real_apply_eq_fderiv_complex hg]
  simpa only [Function.comp_def] using hcomp.symm

/-- Cauchy estimate for iterated directional derivatives: each order costs one radius share,
for directions of norm at most one. -/
private theorem iterDirJet_bound {f : V → ℂ} {x : V} {R M : ℝ}
    (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbnd : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M)
    (dirs : List V) (hdirs : ∀ d ∈ dirs, ‖d‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    {y : V} (hy : y ∈ Metric.ball x (R - dirs.length * δ)) :
    ‖iterDirJet dirs f y‖ ≤ M / δ ^ dirs.length := by
  induction dirs generalizing y with
  | nil =>
    simp only [iterDirJet, List.length_nil, Nat.cast_zero, zero_mul, sub_zero,
      pow_zero, div_one] at hy ⊢
    exact hbnd y hy
  | cons d rest ih =>
    have hdirs' : ∀ e ∈ rest, ‖e‖ ≤ 1 :=
      fun e he => hdirs e (List.mem_cons_of_mem d he)
    have hlen : (((d :: rest).length : ℕ) : ℝ) = (rest.length : ℝ) + 1 := by
      rw [List.length_cons]; push_cast; ring
    rw [hlen] at hy
    have hd : ‖d‖ ≤ 1 := hdirs d (by simp)
    have hjetana : AnalyticOnNhd ℂ (iterDirJet rest f) (Metric.ball x R) :=
      iterDirJet_analytic Metric.isOpen_ball hana rest
    have hmem0 : dist y x < R - ((rest.length : ℝ) + 1) * δ :=
      Metric.mem_ball.mp hy
    have hnn : (0 : ℝ) ≤ ((rest.length : ℝ) + 1) * δ :=
      mul_nonneg (by positivity) hδ.le
    have hUmem : y ∈ Metric.ball x R := Metric.mem_ball.mpr (by linarith)
    have hdiffC : DifferentiableAt ℂ (iterDirJet rest f) y :=
      (hjetana.differentiableOn).differentiableAt
        (Metric.isOpen_ball.mem_nhds hUmem)
    have hstep : iterDirJet (d :: rest) f y =
        deriv (fun w : ℂ => iterDirJet rest f (y + w • d)) 0 := by
      simp only [iterDirJet]
      exact fderiv_apply_eq_deriv_slice hdiffC
    rw [hstep]
    have hsub : Metric.closedBall (0 : ℂ) δ ⊆
        (fun t : ℂ => y + t • d) ⁻¹' (Metric.ball x R) := by
      intro t ht
      have htnorm : ‖t‖ ≤ δ := by
        have hmem := Metric.mem_closedBall.mp ht
        simpa [dist_eq_norm] using hmem
      have e : ((rest.length : ℝ) + 1) * δ = (rest.length : ℝ) * δ + δ := by
        ring
      show y + t • d ∈ Metric.ball x R
      apply Metric.mem_ball.mpr
      have htri : dist (y + t • d) x ≤ dist y x + ‖t‖ * ‖d‖ := by
        have e2 : (y + t • d) - x = (y - x) + t • d := by abel
        calc dist (y + t • d) x = ‖(y + t • d) - x‖ := dist_eq_norm _ _
          _ = ‖(y - x) + t • d‖ := by rw [e2]
          _ ≤ ‖y - x‖ + ‖t • d‖ := norm_add_le _ _
          _ = dist y x + ‖t‖ * ‖d‖ := by rw [dist_eq_norm, norm_smul]
      have hle : ‖t‖ * ‖d‖ ≤ δ * 1 := by
        calc ‖t‖ * ‖d‖ ≤ δ * ‖d‖ := mul_le_mul_of_nonneg_right htnorm (norm_nonneg d)
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hd hδ.le
      have hlδ : (0 : ℝ) ≤ (rest.length : ℝ) * δ :=
        mul_nonneg (Nat.cast_nonneg _) hδ.le
      linarith
    have hSana : AnalyticOnNhd ℂ
        (fun t : ℂ => iterDirJet rest f (y + t • d))
        ((fun t : ℂ => y + t • d) ⁻¹' (Metric.ball x R)) := by
      intro t ht
      have hline : AnalyticAt ℂ (fun u : ℂ => y + u • d) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hpt' : y + t • d ∈ Metric.ball x R := ht
      have hcomp := AnalyticAt.comp (g := iterDirJet rest f)
        (f := fun u : ℂ => y + u • d) (x := t)
        (hjetana _ hpt') hline
      simpa only [Function.comp_def] using hcomp
    have hdiffU : DifferentiableOn ℂ
        (fun t : ℂ => iterDirJet rest f (y + t • d))
        ((fun t : ℂ => y + t • d) ⁻¹' (Metric.ball x R)) :=
      hSana.differentiableOn
    have hdiffCl : DiffContOnCl ℂ
        (fun t : ℂ => iterDirJet rest f (y + t • d))
        (Metric.ball (0 : ℂ) δ) :=
      hdiffU.diffContOnCl_ball hsub
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) δ,
        ‖(fun t : ℂ => iterDirJet rest f (y + t • d)) z‖ ≤
          M / δ ^ rest.length := by
      intro z hz
      have hznorm : ‖z‖ = δ := by
        have hmem := Metric.mem_sphere.mp hz
        simpa [dist_eq_norm] using hmem
      have hzmem : y + z • d ∈ Metric.ball x (R - rest.length * δ) := by
        apply Metric.mem_ball.mpr
        have htri : dist (y + z • d) x ≤ dist y x + ‖z‖ * ‖d‖ := by
          have e2 : (y + z • d) - x = (y - x) + z • d := by abel
          calc dist (y + z • d) x = ‖(y + z • d) - x‖ := dist_eq_norm _ _
            _ = ‖(y - x) + z • d‖ := by rw [e2]
            _ ≤ ‖y - x‖ + ‖z • d‖ := norm_add_le _ _
            _ = dist y x + ‖z‖ * ‖d‖ := by rw [dist_eq_norm, norm_smul]
        have hle : ‖z‖ * ‖d‖ ≤ δ * 1 := by
          calc ‖z‖ * ‖d‖ ≤ δ * ‖d‖ := by rw [hznorm]
            _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hd hδ.le
        have e : ((rest.length : ℝ) + 1) * δ = (rest.length : ℝ) * δ + δ := by
          ring
        linarith
      exact ih hdirs' hzmem
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      hδ hdiffCl hsphere
    have hpow : (M / δ ^ rest.length) / δ = M / δ ^ (rest.length + 1) := by
      rw [pow_succ, div_div]
    rw [hpow] at hcauchy
    rw [List.length_cons]
    exact hcauchy

end IteratedDirectionalJets

section DiagonalRestriction

variable {d : ℕ}

/-- The real-linear map `x ↦ (x, star x)` onto the diagonal. -/
private def pairMap : ComplexSpace d →L[ℝ] (ComplexSpace d × ComplexSpace d) :=
  (ContinuousLinearMap.id ℝ (ComplexSpace d)).prod ((starL' ℝ).toContinuousLinearMap)

private theorem pairMap_apply (v : ComplexSpace d) : pairMap v = (v, star v) := rfl

private theorem norm_pairMap (v : ComplexSpace d) : ‖pairMap v‖ = ‖v‖ := by
  rw [pairMap_apply, Prod.norm_def, norm_star, max_self]

private theorem pairMap_mem_ball {x : ComplexSpace d} {R : ℝ} {y : ComplexSpace d}
    (hy : y ∈ Metric.ball x R) : pairMap y ∈ Metric.ball (pairMap x) R := by
  rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
  rw [show pairMap y - pairMap x = pairMap (y - x) from (map_sub _ _ _).symm, norm_pairMap]
  exact hy

/-- The independent jets of a diagonal restriction are iterated real derivatives of the
polarized function along the lifted slot directions. -/
private theorem complexIndependentJet_eq_iterDirJet {f : ComplexSpace d → ℂ}
    {G : ComplexSpace d × ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {R : ℝ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (pairMap x₀) R))
    (hf : ∀ x ∈ Metric.ball x₀ R, f x = G (pairMap x))
    (word : List (ComplexDerivativeSlot d)) :
    ∀ y ∈ Metric.ball x₀ R,
      complexIndependentJet word f y =
        iterDirJet (word.map (fun s => pairMap
          (Hilbert16.ExactZeroCharts.slotDirection s))) G (pairMap y) := by
  induction word with
  | nil =>
    intro y hy
    simp only [complexIndependentJet, iterDirJet, List.map_nil]
    exact hf y hy
  | cons slot rest ih =>
    intro y hy
    set J : ComplexSpace d × ComplexSpace d → ℂ :=
      iterDirJet (rest.map (fun s => pairMap
        (Hilbert16.ExactZeroCharts.slotDirection s))) G with hJdef
    have hball : ∀ z ∈ Metric.ball x₀ R, complexIndependentJet rest f z = J (pairMap z) := ih
    have heq : complexIndependentJet rest f =ᶠ[𝓝 y] fun z => J (pairMap z) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz using hball z hz
    have hmemG : pairMap y ∈ Metric.ball (pairMap x₀) R := pairMap_mem_ball hy
    have hJana : AnalyticOnNhd ℂ J (Metric.ball (pairMap x₀) R) :=
      iterDirJet_analytic Metric.isOpen_ball hG _
    have hJdiff : DifferentiableAt ℝ J (pairMap y) :=
      ((hJana _ hmemG).differentiableAt).restrictScalars ℝ
    have hchain : HasFDerivAt (fun z => J (pairMap z))
        ((fderiv ℝ J (pairMap y)).comp pairMap) y :=
      hJdiff.hasFDerivAt.comp y pairMap.hasFDerivAt
    have hfe : fderiv ℝ (fun z => J (pairMap z)) y
        = (fderiv ℝ J (pairMap y)).comp pairMap := hchain.fderiv
    simp only [complexIndependentJet]
    rw [heq.fderiv_eq, hfe]
    simp only [ContinuousLinearMap.comp_apply, List.map_cons, hJdef, iterDirJet]
    simp only [Hilbert16.ExactZeroCharts.slotDirection]

end DiagonalRestriction

/-- If a function of complex independent inputs is the restriction `x ↦ G (x, x̄)` of a holomorphic function bounded by `M` on a bidisk of radius `R`, its real independent jets at the center are bounded by `M (2/δ)^N` for `N δ < R`. -/
private theorem complexIndependentJet_bound_of_polarization {d : ℕ} {f : ComplexSpace d → ℂ}
    {G : ComplexSpace d × ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {R M : ℝ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (x₀, star x₀) R))
    (hf : ∀ x ∈ Metric.ball x₀ R, f x = G (x, star x))
    (hM : ∀ p ∈ Metric.ball (x₀, star x₀) R, ‖G p‖ ≤ M)
    (word : List (ComplexDerivativeSlot d)) {δ : ℝ} (hδ : 0 < δ) (hR : word.length * δ < R) :
    ‖complexIndependentJet word f x₀‖ ≤ M * (2 / δ) ^ word.length := by
  have hlen0 : (0 : ℝ) ≤ word.length * δ :=
    mul_nonneg (Nat.cast_nonneg _) hδ.le
  have hR0 : 0 < R := lt_of_le_of_lt hlen0 hR
  have hG' : AnalyticOnNhd ℂ G (Metric.ball (pairMap x₀) R) := hG
  have hM' : ∀ p ∈ Metric.ball (pairMap x₀) R, ‖G p‖ ≤ M := hM
  have hM0 : 0 ≤ M := by
    have hp : pairMap x₀ ∈ Metric.ball (pairMap x₀) R := Metric.mem_ball_self hR0
    exact (norm_nonneg _).trans (hM' _ hp)
  have hjet := complexIndependentJet_eq_iterDirJet (d := d) hG' hf word x₀
    (Metric.mem_ball_self hR0)
  rw [hjet]
  have hdirs : ∀ e ∈ word.map (fun s => pairMap
      (Hilbert16.ExactZeroCharts.slotDirection s)), ‖e‖ ≤ 1 := by
    intro e he
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp he
    rw [norm_pairMap, Hilbert16.ExactZeroCharts.norm_slot_direction]
  have hlenmap : (word.map (fun s => pairMap
      (Hilbert16.ExactZeroCharts.slotDirection s))).length = word.length :=
    List.length_map _
  have hy : pairMap x₀ ∈ Metric.ball (pairMap x₀)
      (R - (word.map (fun s => pairMap
        (Hilbert16.ExactZeroCharts.slotDirection s))).length * δ) := by
    rw [hlenmap, Metric.mem_ball, dist_self]
    linarith
  have hbound := iterDirJet_bound hG' hM' _ hdirs hδ hy
  rw [hlenmap] at hbound
  refine hbound.trans ?_
  have hpow : (1 / δ) ^ word.length ≤ (2 / δ) ^ word.length := by
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_right (by norm_num) hδ.le
  calc M / δ ^ word.length = M * (1 / δ) ^ word.length := by
        rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ M * (2 / δ) ^ word.length := mul_le_mul_of_nonneg_left hpow hM0

end Hilbert16.OneRateLayers
end PastePolarizedJetBound

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private theorem familyGrowth_liftedEvaluationJet_cast {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g₁ = g₂) (E : LiftedEvaluation g₁ D' input) :
    (h ▸ E).jet = E.jet := by
  cases h
  rfl

private theorem familyGrowth_liftedDomain_eq_of_eq {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} (h : g₁ = g₂) (r : g₁.Representative) :
    g₁.domain r = g₂.domain (h ▸ r) := by
  cases h
  rfl

private theorem familyGrowth_liftedValue_eq_of_eq {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} (h : g₁ = g₂) (r : g₁.Representative) :
    g₁.value r = g₂.value (h ▸ r) := by
  cases h
  rfl

private theorem familyGrowth_complexIndependentJet_const_zero {d : ℕ}
    (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w (fun _ => (0 : ℂ)) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons slot rest ih =>
      funext x
      change fderiv ℝ (complexIndependentJet rest (fun _ => (0 : ℂ))) x _ = 0
      rw [ih]
      change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
      rw [fderiv_const_apply]
      rfl

private theorem familyGrowth_centralRawJet_eq (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
    (Ev : PacketEvaluation (layerCore X C hC A word) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hl : z ∈ Ev.domain sign ⟨j.castSucc, α⟩)
    (hc : layerLabelCentral X C A word sign j α)
    (hz : z ∈ (T.geometry.room sign j).domain) :
    T.input z ∈ layerCentralDomain Φ (layerChartData A) ∧ ∀ word',
      (Ev.raw sign ⟨j.castSucc, α⟩).jet word' z =
        complexIndependentJet word'
          (fun x => layerComplexJet Φ C word ((layerChartData A).point x)) (T.input z) := by
  have hraw : (layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩ =
      layerCentral Φ (layerChartData A) word := by
    change layerRaw Φ (layerChartData A) word (layerTree X C A word)
        (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
          (layerPrefixSmooth_chartData X C word A)) sign ⟨j.castSucc, α⟩ =
      layerCentral Φ (layerChartData A) word
    by_cases hroot : j.val = 0
    · have hidx : j.castSucc = 0 := by
        apply Fin.ext
        change j.val = 0
        exact hroot
      unfold layerRaw
      rw [if_pos hidx]
    · rcases hc with hzero | ⟨hnotabsent, hlead⟩
      · exact (hroot hzero).elim
      · have hidx : j.castSucc ≠ 0 := by
          intro h
          apply hroot
          have hv := congrArg Fin.val h
          simpa using hv
        have hlast : j.castSucc ≠ Fin.last m := ne_of_lt (Fin.castSucc_lt_last j)
        have hle : (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ (layerLeadNode A).val := hlead
        have hprefix : layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
            (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩ =
            layerCentral Φ (layerChartData A) word := by
          unfold layerPrefixRaw
          exact dif_pos hle
        unfold layerRaw
        rw [if_neg hidx, if_neg hnotabsent, dif_neg hlast]
        exact hprefix
  have hzEv : z ∈ Ev.domain sign ⟨j.castSucc, α⟩ :=
    hl
  let EvCentral : LiftedEvaluation (layerCentral Φ (layerChartData A) word)
      (Ev.domain sign ⟨j.castSucc, α⟩) T.input :=
    hraw ▸ (Ev.raw sign ⟨j.castSucc, α⟩)
  have hjetCast : EvCentral.jet = (Ev.raw sign ⟨j.castSucc, α⟩).jet :=
    familyGrowth_liftedEvaluationJet_cast hraw (Ev.raw sign ⟨j.castSucc, α⟩)
  obtain ⟨W, r, hWopen, hWz, htag, hlocal⟩ :=
    EvCentral.locally_represented z hzEv
  have hlocalAt := hlocal z ⟨hWz, hzEv⟩
  have hxcentral : T.input z ∈ layerCentralDomain Φ (layerChartData A) := by
    simpa [layerCentral, ExactZeroCharts.holomorphicLiftedFunction] using hlocalAt.1
  refine ⟨hxcentral, ?_⟩
  intro word'
  have hjet := hlocalAt.2 word'
  rw [hjetCast] at hjet
  simpa [layerCentral, ExactZeroCharts.holomorphicLiftedFunction] using hjet

private theorem familyGrowth_prefixRawJet_eq (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
    (Ev : PacketEvaluation (layerCore X C hC A word) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hl : z ∈ Ev.domain sign ⟨j.castSucc, α⟩)
    (hp : layerLabelPrefix X C A word sign j α)
    (hz : z ∈ (T.geometry.room sign j).domain) :
    T.input z ∈ layerPrefixDomain X C word (layerChartData A) j.val ∧ ∀ word',
      (Ev.raw sign ⟨j.castSucc, α⟩).jet word' z =
        complexIndependentJet word'
          (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α) (T.input z) := by
  have hle : ¬((⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ (layerLeadNode A).val) :=
    not_le.mpr hp.2.2
  have hraw : (layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩ =
      layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩ := by
    change layerRaw Φ (layerChartData A) word (layerTree X C A word)
        (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
          (layerPrefixSmooth_chartData X C word A)) sign ⟨j.castSucc, α⟩ = _
    unfold layerRaw
    have hidx : j.castSucc ≠ 0 := by
      intro h
      apply hp.1
      simpa using congrArg Fin.val h
    have hlast : j.castSucc ≠ Fin.last m := ne_of_lt (Fin.castSucc_lt_last j)
    rw [ite_eq_right hidx, ite_eq_right hp.2.1, dite_eq_right hlast]
  have hz' : z ∈ Ev.domain sign ⟨j.castSucc, α⟩ :=
    hl
  let EvPrefix : LiftedEvaluation (layerPrefixRaw X C hC A word (layerChartExtension A)
      (layerChartData A) (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩)
      (Ev.domain sign ⟨j.castSucc, α⟩) T.input :=
    hraw ▸ (Ev.raw sign ⟨j.castSucc, α⟩)
  have hjetCast : EvPrefix.jet = (Ev.raw sign ⟨j.castSucc, α⟩).jet :=
    familyGrowth_liftedEvaluationJet_cast hraw (Ev.raw sign ⟨j.castSucc, α⟩)
  obtain ⟨W, r, hWopen, hWz, htag, hlocal⟩ := EvPrefix.locally_represented z hz'
  have hlocalAt := hlocal z ⟨hWz, hz'⟩
  refine ⟨?_, fun word' => ?_⟩
  · have hdom : (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).domain r =
        layerPrefixDomain X C word (layerChartData A) j.val := by
      have hfun := (layerPrefixRaw.eq_1 X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).trans (dite_eq_right hle)
      exact (familyGrowth_liftedDomain_eq_of_eq hfun r).trans rfl
    rw [← hdom]
    exact hlocalAt.1
  · have hval : (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).value r =
        layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α := by
      have hfun := (layerPrefixRaw.eq_1 X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).trans (dite_eq_right hle)
      exact (familyGrowth_liftedValue_eq_of_eq hfun r).trans rfl
    have hjet := hlocalAt.2 word'
    rw [hjetCast, hval] at hjet
    exact hjet

private theorem familyGrowth_absentRawJet_zero (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
    (Ev : PacketEvaluation (layerCore X C hC A word) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hl : z ∈ Ev.domain sign ⟨j.castSucc, α⟩)
    (habs : layerLabelAbsent X C A word sign j α)
    (hz : z ∈ (T.geometry.room sign j).domain)
    (w : List (ComplexDerivativeSlot (n + k))) :
    (Ev.raw sign ⟨j.castSucc, α⟩).jet w z = 0 := by
  have hdom : z ∈ Ev.domain sign ⟨j.castSucc, α⟩ := hl
  have hidx : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    exact habs.1 (congrArg Fin.val h)
  let g := (layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩
  have hraw : g = zeroLifted (FlagLift F) (n + k) := by
    dsimp [g]
    change layerRaw Φ (layerChartData A) word (layerTree X C A word) _ sign ⟨j.castSucc, α⟩ = _
    unfold layerRaw
    rw [ite_eq_right hidx, ite_eq_left habs.2]
  obtain ⟨W, r, _, hW, _, hlocal⟩ :=
    (Ev.raw sign ⟨j.castSucc, α⟩).locally_represented z hdom
  have hjet := (hlocal z ⟨hW, hdom⟩).2 w
  have hvalue : g.value r = fun _ => (0 : ℂ) := by
    calc
      g.value r = (zeroLifted (FlagLift F) (n + k)).value
          (cast (congrArg LiftedFunction.Representative hraw) r) :=
        familyGrowth_liftedValue_eq_of_eq hraw r
      _ = fun _ => (0 : ℂ) := rfl
  calc
    (Ev.raw sign ⟨j.castSucc, α⟩).jet w z = complexIndependentJet w (g.value r) (T.input z) := by
      simpa [g] using hjet
    _ = 0 := by
      rw [hvalue]
      exact congrFun (familyGrowth_complexIndependentJet_const_zero w) (T.input z)

private theorem familyGrowth_scaleBounds (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    {Rq : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b Rq ι)
    (E : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).belowSide)
    (herr : (T.test i).geometry.error.value z.re ≤ 1)
    (hgap : ∀ l, j ≤ l → (T.test i).path.referenceLog l z.re ≤
      (T.test i).path.referenceLog j z.re) :
    ∀ l, j ≤ l →
      ‖flagScales (layerChartExtension A) ((T.test i).input z) l‖ ≤
        Real.exp ((T.test i).path.referenceLog j z.re + 1) ∧
      |(flagScales (layerChartExtension A) ((T.test i).input z) l).re| ≤
        (((T.test i).geometry.determination sign j).scale j z).re ∧
      0 ≤ (flagScales (layerChartExtension A) ((T.test i).input z) l).re := by
  let T' := T.test i
  have hroom : z ∈ (T'.geometry.room sign j).domain := BandRoom.belowSide_subset_domain _ hz
  have hroom' : (T'.geometry.room sign j).start < z.re ∧
      (T'.geometry.room sign j).lower z.re < signedHeight sign z ∧
      signedHeight sign z < (T'.geometry.room sign j).upper z.re := by
    simpa [BandRoom.domain] using hroom
  have hbg : ∀ q, (T'.geometry.determination sign j).background z q =
      (layerChartExtension A).background (T'.ordinary.value z) q :=
    chartBackground_of_evaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (E i)
      sign j z hroom
  have hscale : ∀ l, flagScales (layerChartExtension A) (T'.input z) l =
      (T'.geometry.determination sign j).scale l z := by
    intro l
    exact flagScales_input_eq_scale (layerChartExtension A) T' hroom hbg l
  have hrefpos : ∀ l, 1 < T'.path.referenceLog l z.re :=
    fun l => T'.geometry.reference_positive sign j l z.re hroom'.1
  intro l hjl
  have hlog : ((T'.geometry.determination sign j).logarithm l z).re ≤
      T'.path.referenceLog l z.re + T'.geometry.error.value z.re := by
    have hangular := T'.geometry.angular_real sign j l z hjl hroom
    have hangular' := abs_le.mp hangular
    linarith
  have hnorm : ‖(T'.geometry.determination sign j).scale l z‖ ≤
      Real.exp (T'.path.referenceLog j z.re + 1) := by
    rw [BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hgap' := hgap l hjl
    linarith
  have hrealNonneg : 0 ≤ ((T'.geometry.determination sign j).scale l z).re := by
    by_cases heq : l = j
    · subst l
      have hret := T'.geometry.retained_buffer sign j j z le_rfl hroom
      have hden : 0 < (1 + T'.path.referenceLog j z.re) ^ T'.geometry.bufferPower :=
        pow_pos (by linarith [hrefpos j]) _
      have htermpos : 0 < T'.path.scale j z.re /
          (1 + T'.path.referenceLog j z.re) ^ T'.geometry.bufferPower :=
        div_pos (by unfold FreePath.scale; positivity) hden
      exact (lt_of_lt_of_le htermpos hret).le
    · have hjl' : j < l := lt_of_le_of_ne hjl (Ne.symm heq)
      have hret := T'.geometry.retained_buffer sign j l z (le_of_lt hjl') hroom
      have hden : 0 < (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
        pow_pos (by linarith [hrefpos l]) _
      have hpos : 0 < T'.path.scale l z.re /
          (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
        div_pos (Real.exp_pos _) hden
      exact (lt_of_lt_of_le hpos hret).le
  have hreal : |((T'.geometry.determination sign j).scale l z).re| ≤
      ((T'.geometry.determination sign j).scale j z).re := by
    by_cases heq : l = j
    · subst l
      rw [abs_of_nonneg hrealNonneg]
    · have hjl' : j < l := lt_of_le_of_ne hjl (Ne.symm heq)
      have hlmem : l ∈ Finset.univ.filter (j < ·) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl'⟩
      have hsingle := Finset.single_le_sum
        (s := Finset.univ.filter (j < ·))
        (f := fun q => ((T'.geometry.determination sign j).scale q z).re)
        (fun q hq => by
          have hret := T'.geometry.retained_buffer sign j q z
            (le_of_lt (Finset.mem_filter.mp hq).2) hroom
          have hden : 0 < (1 + T'.path.referenceLog q z.re) ^ T'.geometry.bufferPower :=
            pow_pos (by linarith [hrefpos q]) _
          have htermpos : 0 < T'.path.scale q z.re / (1 + T'.path.referenceLog q z.re) ^
              T'.geometry.bufferPower := div_pos (by unfold FreePath.scale; positivity) hden
          exact (lt_of_lt_of_le htermpos hret).le) hlmem
      have hinw := T'.geometry.inward_buffer sign j z hroom hz.2
      have hsum_nonneg : 0 ≤ ∑ q ∈ Finset.univ.filter (j < ·),
          ((T'.geometry.determination sign j).scale q z).re := by
        apply Finset.sum_nonneg
        intro q hq
        have hret := T'.geometry.retained_buffer sign j q z
          (le_of_lt (Finset.mem_filter.mp hq).2) hroom
        have hden : 0 < (1 + T'.path.referenceLog q z.re) ^ T'.geometry.bufferPower :=
          pow_pos (by linarith [hrefpos q]) _
        have htermpos : 0 < T'.path.scale q z.re /
            (1 + T'.path.referenceLog q z.re) ^ T'.geometry.bufferPower :=
          div_pos (Real.exp_pos _) hden
        exact (lt_of_lt_of_le htermpos hret).le
      have hsumMul : 2 * ((T'.geometry.determination sign j).scale l z).re ≤
          T'.geometry.sideWeight * ∑ q ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale q z).re := by
        calc
          2 * ((T'.geometry.determination sign j).scale l z).re ≤
              2 * ∑ q ∈ Finset.univ.filter (j < ·),
                ((T'.geometry.determination sign j).scale q z).re :=
            mul_le_mul_of_nonneg_left hsingle (by norm_num)
          _ ≤ _ := mul_le_mul_of_nonneg_right T'.geometry.sideWeight_large hsum_nonneg
      have hhalf : ((T'.geometry.determination sign j).scale l z).re ≤
          ((T'.geometry.determination sign j).scale j z).re := by
        have hside : 0 ≤ T'.geometry.sideWeight *
            ∑ q ∈ Finset.univ.filter (j < ·),
              ((T'.geometry.determination sign j).scale q z).re :=
          mul_nonneg T'.geometry.sideWeight_positive.le hsum_nonneg
        have hbuffer : 0 ≤ T'.path.scale j z.re / (T'.geometry.constant *
            Real.rpow (T'.path.referenceLog j z.re) (T'.geometry.sidePower + 1)) := by
          apply div_nonneg
          · unfold FreePath.scale
            positivity
          · exact le_of_lt (mul_pos T'.geometry.constant_positive
              (Real.rpow_pos_of_pos (by linarith [hrefpos j]) _))
        nlinarith
      rw [abs_of_nonneg hrealNonneg]
      exact hhalf
  refine ⟨?_, ?_, ?_⟩
  · rw [hscale l]
    exact hnorm
  · rw [hscale l]
    exact hreal
  · rw [hscale l]
    exact hrealNonneg

private theorem familyGrowth_inwardFloor {Rq : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b Rq ι) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).belowSide) :
    Real.exp ((T.test i).path.referenceLog j z.re) /
        (T.commonBound * Real.rpow ((T.test i).path.referenceLog j z.re)
          ((T.test i).geometry.sidePower + 1)) ≤
      (((T.test i).geometry.determination sign j).scale j z).re := by
  let T' := T.test i
  have hroom : z ∈ (T'.geometry.room sign j).domain := BandRoom.belowSide_subset_domain _ hz
  have hstart : (T'.geometry.room sign j).start < z.re := by
    change (T'.geometry.room sign j).start < z.re ∧ _ ∧ _ at hroom
    exact hroom.1
  have hrefpos : ∀ l, 1 < T'.path.referenceLog l z.re :=
    fun l => T'.geometry.reference_positive sign j l z.re hstart
  have hsum : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·),
      ((T'.geometry.determination sign j).scale l z).re := by
    apply Finset.sum_nonneg
    intro l hl
    have hjl : j < l := (Finset.mem_filter.mp hl).2
    have hret := T'.geometry.retained_buffer sign j l z (le_of_lt hjl) hroom
    have hden : 0 < (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
      pow_pos (by linarith [hrefpos l]) _
    have hpositive : 0 < T'.path.scale l z.re /
        (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower := by
      unfold FreePath.scale
      exact div_pos (Real.exp_pos _) hden
    exact (lt_of_lt_of_le hpositive hret).le
  have hpow : 0 < Real.rpow (T'.path.referenceLog j z.re)
      (T'.geometry.sidePower + 1) :=
    Real.rpow_pos_of_pos (by linarith [hrefpos j]) _
  have hden : 0 < T'.geometry.constant *
      Real.rpow (T'.path.referenceLog j z.re) (T'.geometry.sidePower + 1) :=
    mul_pos T'.geometry.constant_positive hpow
  have hdenLe := mul_le_mul_of_nonneg_right (T.geometry_bound i) hpow.le
  have hfrac : Real.exp (T'.path.referenceLog j z.re) /
      (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
        (T'.geometry.sidePower + 1)) ≤
      Real.exp (T'.path.referenceLog j z.re) /
        (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
          (T'.geometry.sidePower + 1)) :=
    div_le_div_of_nonneg_left (Real.exp_nonneg _) hden hdenLe
  have hinward := T'.geometry.inward_buffer sign j z hroom hz.2
  rw [FreePath.scale] at hinward
  have hleft : 0 ≤ T'.geometry.sideWeight *
      ∑ l ∈ Finset.univ.filter (j < ·),
        ((T'.geometry.determination sign j).scale l z).re :=
    mul_nonneg T'.geometry.sideWeight_positive.le hsum
  have hpartial : Real.exp (T'.path.referenceLog j z.re) /
      (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
        (T'.geometry.sidePower + 1)) ≤
      ((T'.geometry.determination sign j).scale j z).re := by
    calc
      _ ≤ T'.geometry.sideWeight *
          ∑ l ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale l z).re +
          Real.exp (T'.path.referenceLog j z.re) /
            (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
              (T'.geometry.sidePower + 1)) := le_add_of_nonneg_left hleft
      _ ≤ ((T'.geometry.determination sign j).scale j z).re := hinward
  exact hfrac.trans hpartial

private theorem familyGrowth_exceptional_nonneg (P : FreePath F) (j : Fin m) :
    0 ≤ P.exceptional j := by
  classical
  cases h : P.uncappedAnchor j with
  | none => simp [FreePath.exceptional, h]
  | some x =>
      have hx := P.uncapped_positive j x h
      simp only [FreePath.exceptional, h]
      exact Real.log_nonneg (by linarith)

private theorem familyGrowth_enteringExceptional_nonneg (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  classical
  unfold FreePath.enteringExceptional
  split_ifs with hj
  · exact familyGrowth_exceptional_nonneg P ⟨j.val - 1, by omega⟩
  · exact le_rfl

private theorem familyGrowth_log_absorb (A c P : ℝ) (hP : 0 < P) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ L G s : ℝ, T₀ ≤ L → s ≤ 4 →
      Real.exp L / (P * Real.rpow L (s + 1)) ≤ G →
        A + c * L ≤ (|A| + |c|) * G := by
  refine ⟨max 1 (P * (Nat.factorial 7 : ℝ)), le_max_left _ _, ?_⟩
  intro L G s hL hs hG
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_left _ _) hL
  have hLP : P * (Nat.factorial 7 : ℝ) ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : 0 < L := by linarith
  have hexp : P * L ^ 6 ≤ Real.exp L := by
    have h1 : L ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp L :=
      Real.pow_div_factorial_le_exp L hL0.le 7
    have hF : (0 : ℝ) < (Nat.factorial 7 : ℝ) := by
      exact_mod_cast Nat.factorial_pos 7
    have h2 : P * L ^ 6 * (Nat.factorial 7 : ℝ) ≤ L ^ 7 := by
      calc P * L ^ 6 * (Nat.factorial 7 : ℝ)
          = (P * (Nat.factorial 7 : ℝ)) * L ^ 6 := by ring
        _ ≤ L * L ^ 6 := mul_le_mul_of_nonneg_right hLP (by positivity)
        _ = L ^ 7 := by ring
    have h3 : P * L ^ 6 ≤ L ^ 7 / (Nat.factorial 7 : ℝ) := (le_div_iff₀ hF).mpr h2
    exact le_trans h3 h1
  have hr : Real.rpow L (s + 1) ≤ L ^ 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 (show s + 1 ≤ (5 : ℝ) by linarith)
    have h5 : L ^ (5 : ℝ) = L ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h.trans_eq h5
  have hQ : 0 < Real.rpow L (s + 1) := Real.rpow_pos_of_pos hL0 _
  have hPQ : 0 < P * Real.rpow L (s + 1) := mul_pos hP hQ
  have hG' : Real.exp L ≤ G * (P * Real.rpow L (s + 1)) :=
    (div_le_iff₀ hPQ).mp hG
  have hG0 : 0 ≤ G := le_trans (div_nonneg (Real.exp_pos L).le hPQ.le) hG
  have hGR : G * (P * Real.rpow L (s + 1)) ≤ G * (P * L ^ 5) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hP.le) hG0
  have hPL5 : 0 < P * L ^ 5 := mul_pos hP (pow_pos hL0 5)
  have hLG : L ≤ G := by
    refine le_of_mul_le_mul_right ?_ hPL5
    calc L * (P * L ^ 5) = P * L ^ 6 := by ring
      _ ≤ Real.exp L := hexp
      _ ≤ G * (P * Real.rpow L (s + 1)) := hG'
      _ ≤ G * (P * L ^ 5) := hGR
  have hA : A ≤ |A| * L :=
    le_trans (le_abs_self A) (le_mul_of_one_le_right (abs_nonneg A) hL1)
  have hc' : c * L ≤ |c| * L := mul_le_mul_of_nonneg_right (le_abs_self c) hL0.le
  have hK : 0 ≤ |A| + |c| := by positivity
  calc A + c * L ≤ |A| * L + |c| * L := add_le_add hA hc'
    _ = (|A| + |c|) * L := by ring
    _ ≤ (|A| + |c|) * G := mul_le_mul_of_nonneg_left hLG hK

private theorem familyGrowth_backgroundJetBound (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
    (Ev : PacketEvaluation (layerCore X C hC A word) T)
    (hbg : ChartBackgroundEvaluation (layerJet X C hC A word) (layerMap_nodes_pos A) Ev)
    (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ chartPreimage T (layerChartExtension A).domain)
    (Mbg : ℝ) (hMbg : ∀ x, complexOrdinaryPart x ∈
      Metric.ball (fun j => (b j : ℂ)) (layerChartRadius A) →
      ‖complexIndependentJet w
        (fun y => (layerBaseExtension D).background (complexOrdinaryPart y) l) x‖ ≤ Mbg) :
    ‖(Ev.backgroundRaw l sign α).jet w z‖ ≤ max 1 Mbg := by
  have hOrdEq : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext j
    simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
  have hOrdBall : T.ordinary.value z ∈
      Metric.ball (fun j => (b j : ℂ)) (layerChartRadius A) := by
    have hmem : T.ordinary.value z ∈ (layerBaseExtension D).domain ∩
        Metric.ball (complexify b) (layerChartRadius A) := by
      simpa [layerChartExtension, FlagChartExtension.restrict] using hz.2
    rw [show complexify b = fun j => (b j : ℂ) from rfl] at hmem
    exact hmem.2
  have hxBall : complexOrdinaryPart (T.input z) ∈
      Metric.ball (fun j => (b j : ℂ)) (layerChartRadius A) := by
    rw [hOrdEq]
    exact hOrdBall
  have hjet := hbg.2 l sign α w z hz
  by_cases hzero : α.2 = 0
  · have hformula : (flagBackgroundRaw (layerChartExtension A) l α).value none =
        (fun y => (layerBaseExtension D).background (complexOrdinaryPart y) l) := by
      funext y
      simp [flagBackgroundRaw, ExactZeroCharts.holomorphicLiftedFunction, hzero,
        layerChartExtension, FlagChartExtension.restrict]
    rw [hjet, hformula]
    exact (hMbg (T.input z) hxBall).trans (le_max_right _ _)
  · rw [hjet]
    have hzeroFun : (flagBackgroundRaw (layerChartExtension A) l α).value none =
        (fun _ => (0 : ℂ)) := by
      funext y
      simp [flagBackgroundRaw, ExactZeroCharts.holomorphicLiftedFunction, hzero]
    rw [hzeroFun, familyGrowth_complexIndependentJet_const_zero]
    simp

private theorem familyGrowth_wideBall_subset (C : LayerCertificate K S)
    {q₀ : ℂ} (hq₀ : q₀ ∈ clockSector Φ.sectorThreshold Φ.sectorSlope)
    {p : ℂ × LayerBoundedPoint S} (hp1 : ‖p.1 - q₀‖ < 1 / 2)
    (hp2 : p.2 ∈ layerBoundedBox S (7 / 4 * B.amplitude) (7 / 4 * B.inputRadius)
      (7 / 4 * B.parameterRadius)) :
    let δ₀ : ℝ := min (1 / 8) (min (B.amplitude / 8)
      (min (B.inputRadius / 8) (B.parameterRadius / 8)))
    Metric.ball p δ₀ ⊆ layerOuterDomain Φ := by
  intro δ₀ p' hp'
  have hδamp : δ₀ ≤ B.amplitude / 8 := by
    dsimp [δ₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδinput : δ₀ ≤ B.inputRadius / 8 := by
    dsimp [δ₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδparam : δ₀ ≤ B.parameterRadius / 8 := by
    dsimp [δ₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδhalf : δ₀ ≤ 1 / 8 := by dsimp [δ₀]; exact min_le_left _ _
  have hdist : ‖p' - p‖ < δ₀ := by
    rw [Metric.mem_ball, dist_eq_norm] at hp'
    exact hp'
  have hq_ball : p'.1 ∈ Metric.ball q₀ 1 := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖p'.1 - q₀‖ = ‖(p'.1 - p.1) + (p.1 - q₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖p'.1 - p.1‖ + ‖p.1 - q₀‖ := norm_add_le _ _
      _ < δ₀ + 1 / 2 := by
          have hfst : ‖p'.1 - p.1‖ ≤ ‖p' - p‖ := norm_fst_le (p' - p)
          linarith
      _ ≤ 1 / 8 + 1 / 2 := by linarith
      _ < 1 := by norm_num
  have hq_sec : p'.1 ∈ clockSector Φ.outerThreshold Φ.outerSlope :=
    Φ.sector_margin q₀ hq₀ hq_ball
  rcases hp2 with ⟨hp2_1, hp2_2, hp2_3, hp2_4⟩
  have hmove1 : ‖p'.2.1 - p.2.1‖ ≤ ‖p' - p‖ :=
    (norm_fst_le (p' - p).2).trans (norm_snd_le (p' - p))
  have hmove2 : ‖p'.2.2.1 - p.2.2.1‖ ≤ ‖p' - p‖ :=
    ((norm_fst_le (p' - p).2.2).trans (norm_snd_le (p' - p).2)).trans (norm_snd_le (p' - p))
  have hmove3 : ‖p'.2.2.2.1 - p.2.2.2.1‖ ≤ ‖p' - p‖ :=
    (((norm_fst_le (p' - p).2.2.2).trans (norm_snd_le (p' - p).2.2)).trans
      (norm_snd_le (p' - p).2)).trans (norm_snd_le (p' - p))
  have hmove4 : ‖p'.2.2.2.2 - p.2.2.2.2‖ ≤ ‖p' - p‖ :=
    (((norm_snd_le (p' - p).2.2.2).trans (norm_snd_le (p' - p).2.2)).trans
      (norm_snd_le (p' - p).2)).trans (norm_snd_le (p' - p))
  have hw1 : ‖p'.2.1‖ < 2 * B.amplitude := by
    calc ‖p'.2.1‖ = ‖p.2.1 + (p'.2.1 - p.2.1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖p.2.1‖ + ‖p'.2.1 - p.2.1‖ := norm_add_le _ _
      _ < 7 / 4 * B.amplitude + B.amplitude / 8 := by linarith
      _ = 15 / 8 * B.amplitude := by ring
      _ < 2 * B.amplitude := by nlinarith [B.amplitude_positive]
  have hw2 : ‖p'.2.2.1‖ < 2 * B.amplitude := by
    calc ‖p'.2.2.1‖ = ‖p.2.2.1 + (p'.2.2.1 - p.2.2.1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖p.2.2.1‖ + ‖p'.2.2.1 - p.2.2.1‖ := norm_add_le _ _
      _ < 7 / 4 * B.amplitude + B.amplitude / 8 := by linarith
      _ = 15 / 8 * B.amplitude := by ring
      _ < 2 * B.amplitude := by nlinarith [B.amplitude_positive]
  have hw3 : ‖p'.2.2.2.1 - (S.base.stateCenter : ℂ)‖ < 2 * B.inputRadius := by
    calc ‖p'.2.2.2.1 - (S.base.stateCenter : ℂ)‖ =
        ‖(p'.2.2.2.1 - p.2.2.2.1) + (p.2.2.2.1 - (S.base.stateCenter : ℂ))‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖p'.2.2.2.1 - p.2.2.2.1‖ + ‖p.2.2.2.1 - (S.base.stateCenter : ℂ)‖ := norm_add_le _ _
      _ < B.inputRadius / 8 + 7 / 4 * B.inputRadius := by linarith
      _ = 15 / 8 * B.inputRadius := by ring
      _ < 2 * B.inputRadius := by nlinarith [B.input_positive]
  have hw4 : ‖p'.2.2.2.2 - complexify S.base.parameterCenter‖ < 2 * B.parameterRadius := by
    calc ‖p'.2.2.2.2 - complexify S.base.parameterCenter‖ =
        ‖(p'.2.2.2.2 - p.2.2.2.2) + (p.2.2.2.2 - complexify S.base.parameterCenter)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖p'.2.2.2.2 - p.2.2.2.2‖ + ‖p.2.2.2.2 - complexify S.base.parameterCenter‖ :=
          norm_add_le _ _
      _ < B.parameterRadius / 8 + 7 / 4 * B.parameterRadius := by linarith
      _ = 15 / 8 * B.parameterRadius := by ring
      _ < 2 * B.parameterRadius := by nlinarith [B.parameter_positive]
  exact ⟨hq_sec, hw1, hw2, hw3, hw4⟩

private theorem familyGrowth_wideJetBound (C : LayerCertificate K S) (word : List (Fin a)) :
    ∃ M : ℝ, ∀ q₀ : ℂ, q₀ ∈ clockSector Φ.sectorThreshold Φ.sectorSlope →
      ∀ p : ℂ × LayerBoundedPoint S, ‖p.1 - q₀‖ < 1 / 2 →
        p.2 ∈ layerBoundedBox S (7 / 4 * B.amplitude) (7 / 4 * B.inputRadius)
          (7 / 4 * B.parameterRadius) →
        ‖layerComplexJet Φ C word p‖ ≤ M := by
  let δ₀ : ℝ := min (1 / 8) (min (B.amplitude / 8)
    (min (B.inputRadius / 8) (B.parameterRadius / 8)))
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]
    positivity [B.amplitude_positive, B.input_positive, B.parameter_positive]
  let δ : ℝ := δ₀ / ((word.length : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlen : (word.length : ℝ) * δ < δ₀ := by
    dsimp [δ]
    have hfrac : (word.length : ℝ) / ((word.length : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).2 (by linarith)
    have := mul_lt_mul_of_pos_left hfrac hδ₀
    convert this using 1 <;> ring
  refine ⟨max 0 Φ.outputBound * (jetBoundV C / δ) ^ word.length, ?_⟩
  intro q₀ hq₀ p hp1 hp2
  have hsub : Metric.ball p δ₀ ⊆ layerOuterDomain Φ :=
    familyGrowth_wideBall_subset C hq₀ hp1 hp2
  have hy : p ∈ Metric.ball p (δ₀ - word.length * δ) := by
    apply Metric.mem_ball.mpr
    simpa [dist_self] using sub_pos.mpr hlen
  exact layerComplexJet_bound_of_ball (Φ := Φ) (C := C) hsub word hδ hy

private theorem familyGrowth_clockCoeff {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) :
    clockCoefficients (A.clockExpression 0) = (layerPrimary A).coefficient := by
  rw [(layer_clock_primary A).choose_spec]
  rfl

set_option maxHeartbeats 4000000 in
private theorem familyGrowth_centralGrowthEstimate (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) :
    ∃ A₀ c₁ : ℝ, 0 ≤ c₁ ∧
      ∀ (Rq : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b Rq ι)
        (Ev : ∀ i, PacketEvaluation (layerCore X C hC A word) (Tf.test i)),
        L.GrowthDemandRefines Rq →
        ∀ i sign (j : Fin m) (α : Space j.val),
          (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
          layerLabelCentral X C A word sign j α →
          ∀ w' ∈ L.derivatives, ∀ z,
            z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
              (Tf.test i).path.referenceLog j z.re) →
            logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
              A₀ + c₁ * (Tf.test i).path.referenceLog j z.re := by
  classical
  obtain ⟨Cmove, hCmove, hmove⟩ := layerLatePoint_motion A
  obtain ⟨Mpass, hMpass⟩ := familyGrowth_wideJetBound C word
  let M₁ : ℝ := max 1 Mpass
  have hM₁ : 1 ≤ M₁ := le_max_left _ _
  have hMpass' : Mpass ≤ M₁ := le_max_right _ _
  let nmax : ℕ := L.derivatives.sup List.length
  let δb : ℝ := min (1 / 8) (min (B.amplitude / 8)
    (min (B.inputRadius / 8) (B.parameterRadius / 8)))
  have hδb : 0 < δb := by
    dsimp [δb]
    positivity [B.amplitude_positive, B.input_positive, B.parameter_positive]
  have hδamp : δb ≤ B.amplitude / 8 := by
    dsimp [δb]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδinput : δb ≤ B.inputRadius / 8 := by
    dsimp [δb]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδparameter : δb ≤ B.parameterRadius / 8 := by
    dsimp [δb]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδb1 : δb ≤ 1 / 8 := by dsimp [δb]; exact min_le_left _ _
  let Sc : ℝ := ∑ l : Fin m, |(layerPrimary A).coefficient l|
  have hSc : 0 ≤ Sc := by
    dsimp [Sc]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  let ε : ℝ := δb / (1 + Sc)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεle : ε ≤ δb := by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [hδb, hSc]
  have hεle1 : ε ≤ 1 := hεle.trans (by linarith)
  have hεeq : (Sc + 1) * ε = δb := by
    dsimp [ε]
    field_simp
    ring
  let A₀ : ℝ := Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
    (nmax : ℝ) * (-Real.log ε + ((m : ℝ) + 1) * (Real.log Cmove + 1))
  let c₁ : ℝ := (nmax : ℝ) * ((m : ℝ) + 1)
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  refine ⟨A₀, c₁, hc₁, ?_⟩
  intro Rq ι Tf Ev _hL i sign j α hl hc w' hw z hz sampleMem herr hgap
  let T' := Tf.test i
  let x₀ : ComplexSpace (n + k) := T'.input z
  have hcentralJet := familyGrowth_centralRawJet_eq X C hC A word (Ev i) sampleMem hc
    (BandRoom.belowSide_subset_domain _ hz)
  have hcentral := hcentralJet.1
  have hxOrd : complexOrdinaryPart x₀ ∈ (layerChartData A).ordinaryDomain := hcentral.1
  have hxOrdBall : complexOrdinaryPart x₀ ∈
      Metric.ball (complexify b) (layerChartRadius A) :=
    (LayerChartData.restrict_ordinaryDomain (layerBaseChartData A)
      (layerChartRadius A) (layerChartRadius_pos A) hxOrd).2
  have hq₀ : ((layerBaseChartData A).point x₀).1 ∈
      clockSector Φ.sectorThreshold Φ.sectorSlope := by
    have hq := hcentral.2.1
    rw [layerChartData_point] at hq
    exact hq
  have hbox₀ : ((layerBaseChartData A).point x₀).2 ∈
      layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius)
        (3 / 2 * B.parameterRadius) := by
    have hb := hcentral.2.2
    rw [layerChartData_point] at hb
    exact hb
  have hlead : j.val ≤ (layerLeadNode A).val := by
    rcases hc with hroot | ⟨_, hle⟩
    · omega
    · exact hle
  have hcoeffZero : ∀ l : Fin m, l.val < j.val →
      clockCoefficients (A.clockExpression 0) l = 0 := by
    intro l hlj
    rw [familyGrowth_clockCoeff A]
    have hlt : l < layerLeadNode A := Fin.lt_def.mpr (by omega)
    simpa [layerLeadNode] using
      (layerPrimary A).positive_leading.choose_spec.2 l hlt
  let u : ℝ := T'.path.referenceLog j z.re
  let W : ℝ := Real.exp (u + 1)
  have hu : 1 < u := T'.geometry.reference_positive sign j j z.re
    (by
      have hroom := BandRoom.belowSide_subset_domain _ hz
      change (T'.geometry.room sign j).start < z.re ∧ _ ∧ _ at hroom
      exact hroom.1)
  have hW : 1 ≤ W := by
    dsimp [W]
    calc
      (1 : ℝ) = Real.exp 0 := by simp
      _ ≤ Real.exp (u + 1) := Real.exp_le_exp.mpr (by linarith)
  have hscaleW : ∀ l, j ≤ l → ‖flagScales (layerBaseExtension D) x₀ l‖ ≤ W := by
    intro l hjl
    simpa [flagScales, layerChartExtension, FlagChartExtension.restrict, T', x₀, u, W] using
      (familyGrowth_scaleBounds X C hC A word Tf Ev i sign j z hz herr hgap l hjl).1
  let r : ℝ := ε / (Cmove * W) ^ (m + 1)
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hdenge1 : 1 ≤ (Cmove * W) ^ (m + 1) := by
    apply one_le_pow₀
    exact le_of_eq_of_le (one_mul (1 : ℝ)).symm
      (mul_le_mul hCmove hW (by norm_num) (by positivity))
  have hrle1 : r ≤ 1 := by
    dsimp [r]
    exact (div_le_one (by positivity)).2 (by linarith [hεle1, hdenge1])
  have hpointMotion (x : ComplexSpace (n + k)) (hx : x ∈ Metric.ball x₀ r) := by
    have hdist : ‖x - x₀‖ < ε / (Cmove * W) ^ (m + 1) := by
      have h := Metric.mem_ball.mp hx
      simpa [dist_eq_norm, r] using h
    exact hmove j W ε hW hε hεle1 x₀ x hxOrdBall hscaleW hdist
  have hclockDelta (x : ComplexSpace (n + k)) (hx : x ∈ Metric.ball x₀ r) :
      ‖((layerBaseChartData A).point x).1 - ((layerBaseChartData A).point x₀).1‖ ≤ δb := by
    obtain ⟨-, -, -, -, hclk, hsc, -⟩ := hpointMotion x hx
    have hseries : ‖∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
        (flagScales (layerBaseExtension D) x l -
          flagScales (layerBaseExtension D) x₀ l)‖ ≤ Sc * ε := by
      calc
        _ ≤ ∑ l : Fin m, ‖(clockCoefficients (A.clockExpression 0) l : ℂ) *
            (flagScales (layerBaseExtension D) x l -
              flagScales (layerBaseExtension D) x₀ l)‖ := norm_sum_le _ _
        _ ≤ ∑ l : Fin m, |clockCoefficients (A.clockExpression 0) l| * ε := by
          apply Finset.sum_le_sum
          intro l _
          by_cases hbefore : l.val < j.val
          · have hzero := hcoeffZero l hbefore
            simp [hzero]
          · have hjl : j ≤ l := Fin.le_def.mpr (le_of_not_gt hbefore)
            have hmoveScale := hsc l hjl
            calc
              _ = ‖(clockCoefficients (A.clockExpression 0) l : ℂ)‖ *
                    ‖flagScales (layerBaseExtension D) x l -
                      flagScales (layerBaseExtension D) x₀ l‖ := norm_mul _ _
              _ = |clockCoefficients (A.clockExpression 0) l| *
                    ‖flagScales (layerBaseExtension D) x l -
                      flagScales (layerBaseExtension D) x₀ l‖ := by simp
              _ ≤ _ := mul_le_mul_of_nonneg_left hmoveScale (abs_nonneg _)
        _ = Sc * ε := by
          rw [familyGrowth_clockCoeff A]
          simp [Sc, Finset.sum_mul]
    have hclockFormula :
        flagComplexClock (layerBaseExtension D) (A.clockExpression 0)
            (layerBaseChartData A).clock x -
          flagComplexClock (layerBaseExtension D) (A.clockExpression 0)
            (layerBaseChartData A).clock x₀ =
        (∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
          (flagScales (layerBaseExtension D) x l -
            flagScales (layerBaseExtension D) x₀ l)) +
          ((layerBaseChartData A).clock.value (complexOrdinaryPart x) -
            (layerBaseChartData A).clock.value (complexOrdinaryPart x₀)) := by
      simp only [flagComplexClock]
      have hgroup :
          (∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
              flagScales (layerBaseExtension D) x l +
            (layerBaseChartData A).clock.value (complexOrdinaryPart x)) -
          (∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
              flagScales (layerBaseExtension D) x₀ l +
            (layerBaseChartData A).clock.value (complexOrdinaryPart x₀)) =
          ((∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
              flagScales (layerBaseExtension D) x l) -
            (∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
              flagScales (layerBaseExtension D) x₀ l)) +
            ((layerBaseChartData A).clock.value (complexOrdinaryPart x) -
              (layerBaseChartData A).clock.value (complexOrdinaryPart x₀)) := by abel
      rw [hgroup]
      have hsumDiff :
          (∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
              flagScales (layerBaseExtension D) x l) -
          (∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
              flagScales (layerBaseExtension D) x₀ l) =
          ∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
            (flagScales (layerBaseExtension D) x l -
              flagScales (layerBaseExtension D) x₀ l) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro l _
        ring
      rw [hsumDiff]
    calc
      _ = ‖flagComplexClock (layerBaseExtension D) (A.clockExpression 0)
            (layerBaseChartData A).clock x -
          flagComplexClock (layerBaseExtension D) (A.clockExpression 0)
            (layerBaseChartData A).clock x₀‖ := by simp [LayerChartData.point]
      _ = ‖(∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
            (flagScales (layerBaseExtension D) x l -
              flagScales (layerBaseExtension D) x₀ l)) +
          ((layerBaseChartData A).clock.value (complexOrdinaryPart x) -
            (layerBaseChartData A).clock.value (complexOrdinaryPart x₀))‖ := by
        rw [hclockFormula]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hseries hclk)
      _ ≤ δb := by linarith [hεeq, hSc, hε.le]
  have hbox74 (x : ComplexSpace (n + k)) (hx : x ∈ Metric.ball x₀ r) :
      ((layerBaseChartData A).point x).2 ∈
        layerBoundedBox S (7 / 4 * B.amplitude) (7 / 4 * B.inputRadius)
          (7 / 4 * B.parameterRadius) := by
    obtain ⟨-, -, hbd, -, -, -, -⟩ := hpointMotion x hx
    set w := ((layerBaseChartData A).point x).2
    set w₀ := ((layerBaseChartData A).point x₀).2
    have hbd' : ‖w - w₀‖ ≤ ε := by
      simpa [w, w₀, LayerChartData.point, layerBoundedPointAt] using hbd
    obtain ⟨ha, hb, hc, hd⟩ := hbox₀
    have hd1 : ‖w.1 - w₀.1‖ ≤ ‖w - w₀‖ := by
      rw [← Prod.fst_sub]
      exact norm_fst_le _
    have hd2 : ‖w.2.1 - w₀.2.1‖ ≤ ‖w - w₀‖ := by
      rw [← Prod.fst_sub, ← Prod.snd_sub]
      exact (norm_fst_le _).trans (norm_snd_le _)
    have hd3 : ‖w.2.2.1 - w₀.2.2.1‖ ≤ ‖w - w₀‖ := by
      rw [← Prod.fst_sub, ← Prod.snd_sub, ← Prod.snd_sub]
      exact ((norm_fst_le _).trans (norm_snd_le _)).trans (norm_snd_le _)
    have hd4 : ‖w.2.2.2 - w₀.2.2.2‖ ≤ ‖w - w₀‖ := by
      rw [← Prod.snd_sub, ← Prod.snd_sub, ← Prod.snd_sub]
      exact ((norm_snd_le _).trans (norm_snd_le _)).trans (norm_snd_le _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : ‖w.1‖ ≤ ‖w.1 - w₀.1‖ + ‖w₀.1‖ := by
        have hsum : w.1 - w₀.1 + w₀.1 = w.1 := by abel
        calc ‖w.1‖ = ‖w.1 - w₀.1 + w₀.1‖ := by rw [hsum]
          _ ≤ ‖w.1 - w₀.1‖ + ‖w₀.1‖ := norm_add_le _ _
      have hlt : ‖w.1‖ < 3 / 2 * B.amplitude + δb := by linarith [hεle]
      have hle : 3 / 2 * B.amplitude + δb ≤ 13 / 8 * B.amplitude := by
        nlinarith [hδamp]
      have h74 : 13 / 8 * B.amplitude < 7 / 4 * B.amplitude := by
        nlinarith [B.amplitude_positive]
      exact lt_trans (lt_of_lt_of_le hlt hle) h74
    · have h1 : ‖w.2.1‖ ≤ ‖w.2.1 - w₀.2.1‖ + ‖w₀.2.1‖ := by
        have hsum : w.2.1 - w₀.2.1 + w₀.2.1 = w.2.1 := by abel
        calc ‖w.2.1‖ = ‖w.2.1 - w₀.2.1 + w₀.2.1‖ := by rw [hsum]
          _ ≤ ‖w.2.1 - w₀.2.1‖ + ‖w₀.2.1‖ := norm_add_le _ _
      have hlt : ‖w.2.1‖ < 3 / 2 * B.amplitude + δb := by linarith [hεle]
      have hle : 3 / 2 * B.amplitude + δb ≤ 13 / 8 * B.amplitude := by
        nlinarith [hδamp]
      have h74 : 13 / 8 * B.amplitude < 7 / 4 * B.amplitude := by
        nlinarith [B.amplitude_positive]
      exact lt_trans (lt_of_lt_of_le hlt hle) h74
    · have h1 : ‖w.2.2.1 - (S.base.stateCenter : ℂ)‖ ≤
          ‖w.2.2.1 - w₀.2.2.1‖ + ‖w₀.2.2.1 - (S.base.stateCenter : ℂ)‖ := by
        have hsum : (w.2.2.1 - w₀.2.2.1) + (w₀.2.2.1 - (S.base.stateCenter : ℂ)) =
            w.2.2.1 - (S.base.stateCenter : ℂ) := by abel
        calc ‖w.2.2.1 - (S.base.stateCenter : ℂ)‖
            = ‖(w.2.2.1 - w₀.2.2.1) + (w₀.2.2.1 - (S.base.stateCenter : ℂ))‖ := by rw [hsum]
          _ ≤ ‖w.2.2.1 - w₀.2.2.1‖ + ‖w₀.2.2.1 - (S.base.stateCenter : ℂ)‖ := norm_add_le _ _
      have hlt : ‖w.2.2.1 - (S.base.stateCenter : ℂ)‖ < 3 / 2 * B.inputRadius + δb := by
        linarith [hεle]
      have hle : 3 / 2 * B.inputRadius + δb ≤ 13 / 8 * B.inputRadius := by
        nlinarith [hδinput]
      have h74 : 13 / 8 * B.inputRadius < 7 / 4 * B.inputRadius := by
        nlinarith [B.input_positive]
      exact lt_trans (lt_of_lt_of_le hlt hle) h74
    · have h1 : ‖w.2.2.2 - complexify S.base.parameterCenter‖ ≤
          ‖w.2.2.2 - w₀.2.2.2‖ + ‖w₀.2.2.2 - complexify S.base.parameterCenter‖ := by
        have hsum : (w.2.2.2 - w₀.2.2.2) +
            (w₀.2.2.2 - complexify S.base.parameterCenter) =
            w.2.2.2 - complexify S.base.parameterCenter := by abel
        calc ‖w.2.2.2 - complexify S.base.parameterCenter‖
            = ‖(w.2.2.2 - w₀.2.2.2) +
                (w₀.2.2.2 - complexify S.base.parameterCenter)‖ := by rw [hsum]
          _ ≤ ‖w.2.2.2 - w₀.2.2.2‖ +
              ‖w₀.2.2.2 - complexify S.base.parameterCenter‖ := norm_add_le _ _
      have hlt : ‖w.2.2.2 - complexify S.base.parameterCenter‖ <
          3 / 2 * B.parameterRadius + δb := by linarith [hεle]
      have hle : 3 / 2 * B.parameterRadius + δb ≤ 13 / 8 * B.parameterRadius := by
        nlinarith [hδparameter]
      have h74 : 13 / 8 * B.parameterRadius < 7 / 4 * B.parameterRadius := by
        nlinarith [B.parameter_positive]
      exact lt_trans (lt_of_lt_of_le hlt hle) h74
  have hbox2 (x : ComplexSpace (n + k)) (hx : x ∈ Metric.ball x₀ r) :
      ((layerBaseChartData A).point x).2 ∈
        layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) :=
    layerBoundedBox_mono (by nlinarith [B.amplitude_positive])
      (by nlinarith [B.input_positive]) (by nlinarith [B.parameter_positive]) (hbox74 x hx)
  let f : ComplexSpace (n + k) → ℂ := fun x =>
    layerComplexJet Φ C word ((layerBaseChartData A).point x)
  have hana : AnalyticOnNhd ℂ f (Metric.ball x₀ r) := by
    intro x hx
    obtain ⟨hordx, -, -, -, -, -, -⟩ := hpointMotion x hx
    have hclocklt : ‖((layerBaseChartData A).point x).1 -
        ((layerBaseChartData A).point x₀).1‖ < 1 :=
      lt_of_le_of_lt (hclockDelta x hx) (by linarith [hδb1])
    have hsec : ((layerBaseChartData A).point x).1 ∈
        clockSector Φ.outerThreshold Φ.outerSlope :=
      Φ.sector_margin _ hq₀ (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hclocklt))
    exact analyticAt_layerCentral_outer Φ (layerBaseChartData A) word hordx ⟨hsec, hbox2 x hx⟩
  have hbounded : ∀ x ∈ Metric.ball x₀ r, ‖f x‖ ≤ M₁ := by
    intro x hx
    have hclocklt : ‖((layerBaseChartData A).point x).1 -
        ((layerBaseChartData A).point x₀).1‖ < 1 / 2 :=
      lt_of_le_of_lt (hclockDelta x hx) (by linarith [hδb1])
    have hpass := hMpass _ hq₀ _ hclocklt (hbox74 x hx)
    exact hpass.trans hMpass'
  let N : ℝ := (w'.length : ℝ)
  let δ : ℝ := r / (N + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hNle : N ≤ (nmax : ℝ) := by
    have hwordle : w'.length ≤ L.derivatives.sup List.length := Finset.le_sup hw
    change (w'.length : ℝ) ≤ (nmax : ℝ)
    exact_mod_cast hwordle
  have hNδ : N * δ < r := by
    dsimp [δ]
    have hfrac : N / (N + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have := mul_lt_mul_of_pos_left hfrac hrpos
    convert this using 1 <;> ring
  have hcenter : x₀ ∈ Metric.ball x₀ (r - N * δ) := by
    apply Metric.mem_ball.mpr
    simpa [dist_self] using sub_pos.mpr hNδ
  have hcauchy := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
    (f := f) hana hbounded w' hδ (y := x₀) hcenter
  have hjetbound : ‖complexIndependentJet w' f x₀‖ ≤
      M₁ * ((N + 1) / r) ^ w'.length := by
    calc
      _ ≤ M₁ / δ ^ w'.length := hcauchy
      _ = M₁ * ((N + 1) / r) ^ w'.length := by
        dsimp [δ]
        rw [div_eq_mul_inv, ← inv_pow, inv_div]
  let Q : ℝ := (N + 1) / r
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    calc
      (1 : ℝ) ≤ N + 1 := by linarith
      _ = (N + 1) / 1 := by ring
      _ ≤ (N + 1) / r := div_le_div_of_nonneg_left (by positivity) hrpos hrle1
  have hprod : 1 ≤ M₁ * Q ^ w'.length := by
    have hpow : 1 ≤ Q ^ w'.length := one_le_pow₀ hQ
    exact one_le_mul_of_one_le_of_one_le hM₁ hpow
  have hmax : max 1 ‖complexIndependentJet w' f x₀‖ ≤ M₁ * Q ^ w'.length :=
    max_le hprod (by simpa [Q] using hjetbound)
  have hlogjet : logPlusNorm (complexIndependentJet w' f x₀) ≤
      Real.log M₁ + N * Real.log Q := by
    unfold logPlusNorm
    have hlog := Real.log_le_log (by positivity) hmax
    rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hM₁).ne' (by positivity), Real.log_pow] at hlog
    simpa [Q, N] using hlog
  have hlogQ : Real.log Q = Real.log (N + 1) - Real.log ε +
      ((m : ℝ) + 1) * (Real.log Cmove + u + 1) := by
    dsimp [Q, r, W]
    rw [Real.log_div (by positivity) hrpos.ne', Real.log_div hε.ne' (by positivity),
      Real.log_pow, Real.log_mul (lt_of_lt_of_le zero_lt_one hCmove).ne'
        (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    ring
  have hKterm : 0 ≤ -Real.log ε + ((m : ℝ) + 1) * (Real.log Cmove + 1) := by
    have hεlog : Real.log ε ≤ 0 := Real.log_nonpos hε.le hεle1
    have hC0log : 0 ≤ Real.log Cmove := Real.log_nonneg hCmove
    have hmul : 0 ≤ ((m : ℝ) + 1) * (Real.log Cmove + 1) := by positivity
    linarith
  have hNlogsmall : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith)
  have hlogbound : logPlusNorm (complexIndependentJet w' f x₀) ≤ A₀ + c₁ * u := by
    rw [hlogQ] at hlogjet
    have hlenlog : N * Real.log (N + 1) ≤ (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) :=
      mul_le_mul hNle (Real.log_le_log (by positivity) (by linarith)) hNlogsmall (by positivity)
    have hconst : N * (-Real.log ε + ((m : ℝ) + 1) * (Real.log Cmove + 1)) ≤
        (nmax : ℝ) * (-Real.log ε + ((m : ℝ) + 1) * (Real.log Cmove + 1)) :=
      mul_le_mul hNle le_rfl hKterm (by positivity)
    have hlin : N * (((m : ℝ) + 1) * u) ≤ (nmax : ℝ) * (((m : ℝ) + 1) * u) :=
      mul_le_mul_of_nonneg_right hNle (by positivity)
    dsimp [A₀, c₁]
    have hsplit : N * (Real.log (N + 1) - Real.log ε +
        ((m : ℝ) + 1) * (Real.log Cmove + u + 1)) =
        N * Real.log (N + 1) +
          N * (-Real.log ε + ((m : ℝ) + 1) * (Real.log Cmove + 1)) +
          N * (((m : ℝ) + 1) * u) := by ring
    rw [hsplit] at hlogjet
    linarith
  have hjetId := hcentralJet.2 w'
  rw [hjetId]
  simpa [f, layerChartData_point] using hlogbound

private theorem log_one_add_exp_le (u : ℝ) (hu : 0 ≤ u) :
    Real.log (1 + Real.exp u) ≤ u + 1 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hu1 : 1 ≤ Real.exp u := Real.one_le_exp hu
  calc 1 + Real.exp u ≤ Real.exp u + Real.exp u := by linarith
    _ = 2 * Real.exp u := by ring
    _ ≤ Real.exp 1 * Real.exp u := by nlinarith [Real.exp_pos u]
    _ = Real.exp (u + 1) := by rw [Real.exp_add]; ring

private theorem flagFirstIndex_eq_find {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν = Nat.find h := by
  classical
  rw [flagFirstIndex, dif_pos h]

private theorem flagFirstIndex_lt_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν < m := by
  rw [flagFirstIndex_eq_find h]
  exact (Nat.find_spec h).1

private theorem flagFirstIndex_ne_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    ν ⟨flagFirstIndex ν, flagFirstIndex_lt_of_exists h⟩ ≠ 0 := by
  have hidx : (⟨flagFirstIndex ν, flagFirstIndex_lt_of_exists h⟩ : Fin m) =
      ⟨Nat.find h, (Nat.find_spec h).1⟩ := Fin.ext (flagFirstIndex_eq_find h)
  rw [hidx]
  exact (Nat.find_spec h).2

private theorem flagFirstIndex_zero_of_lt {m : ℕ} {ν : Space m} {l : Fin m}
    (h : l.val < flagFirstIndex ν) : ν l = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l.val, l.isLt, by simpa using hne⟩
  rw [flagFirstIndex_eq_find hex] at h
  exact Nat.find_min hex h ⟨l.isLt, hne⟩
private theorem exponent_sum_nonneg {m : ℕ} (ν : Space m) (f : Fin m) (Z : Fin m → ℝ) (K : ℝ)
    (hf : 0 < ν f) (hzero : ∀ l, l.val < f.val → ν l = 0)
    (hZf : 0 ≤ Z f) (hZpos : ∀ l, f < l → 0 ≤ Z l)
    (hK : 0 < K)
    (hdom : ∀ l, f < l → K * Z l ≤ Z f)
    (hsumK : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| ≤ ν f * K) :
    0 ≤ ∑ l, ν l * Z l := by
  classical
  have hterm : ∀ l ∈ Finset.univ.erase f, -(|ν l| * Z l) ≤ ν l * Z l := by
    intro l hl
    have hne : l ≠ f := (Finset.mem_erase.mp hl).1
    by_cases hlt : l.val < f.val
    · rw [hzero l hlt]; simp
    · have hgt : f < l := Fin.lt_def.mpr (by omega)
      have hp : 0 ≤ Z l := hZpos l hgt
      have h1 : -|ν l| ≤ ν l := neg_abs_le _
      rw [show -(|ν l| * Z l) = (-|ν l|) * Z l by ring]
      exact mul_le_mul_of_nonneg_right h1 hp
  have hsum_split : ∑ l, ν l * Z l =
      ν f * Z f + ∑ l ∈ Finset.univ.erase f, ν l * Z l := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ f)]
    ring
  have hneg : -(∑ l ∈ Finset.univ.erase f, |ν l| * Z l) ≤
      ∑ l ∈ Finset.univ.erase f, ν l * Z l := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum hterm
  have habs_eq : ∑ l ∈ Finset.univ.erase f, |ν l| * Z l =
      ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l := by
    have hsub : Finset.univ.filter (f < ·) ⊆ Finset.univ.erase f := by
      intro l hl
      have hgt : f < l := (Finset.mem_filter.mp hl).2
      exact Finset.mem_erase.mpr ⟨ne_of_gt hgt, Finset.mem_univ l⟩
    have h := Finset.sum_sdiff (f := fun l => |ν l| * Z l) hsub
    have hz : ∑ x ∈ Finset.univ.erase f \ Finset.univ.filter (f < ·), |ν x| * Z x = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_sdiff] at hl
      obtain ⟨hl1, hl2⟩ := hl
      have hne : l ≠ f := (Finset.mem_erase.mp hl1).1
      have hnot : ¬ f < l := fun hlt =>
        hl2 (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
      have hlt : l.val < f.val := by
        have hle : l ≤ f := Fin.le_def.mpr (not_lt.mp hnot)
        exact lt_of_le_of_ne (Fin.le_def.mp hle) (fun h => hne (Fin.ext h))
      rw [hzero l hlt]; simp
    linarith [h, hz]
  have hcoef : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l ≤ ν f * Z f := by
    have hstep : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l ≤
        ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * (Z f / K) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hgt : f < l := (Finset.mem_filter.mp hl).2
      have hZl : Z l ≤ Z f / K := by
        rw [le_div_iff₀ hK]
        linarith [hdom l hgt]
      exact mul_le_mul_of_nonneg_left hZl (abs_nonneg _)
    refine hstep.trans ?_
    rw [← Finset.sum_mul]
    have hZk : 0 ≤ Z f / K := div_nonneg hZf hK.le
    refine (mul_le_mul_of_nonneg_right hsumK hZk).trans ?_
    have hcancel : (ν f * K) * (Z f / K) = ν f * Z f := by
      field_simp
    rw [hcancel]
  have h2 : ∑ l ∈ Finset.univ.erase f, |ν l| * Z l ≤ ν f * Z f := by
    rw [habs_eq]; exact hcoef
  linarith [hsum_split, hneg, h2]

private theorem familyGrowth_leadRow {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) :
    ∃ σ : Fin m, layerInverseIndex A = σ.val ∧ layerLeadNode A < σ ∧
      0 < F.coefficient (layerLeadNode A) σ ∧
      ∀ l : Fin m, l < σ → F.coefficient (layerLeadNode A) l = 0 := by
  have hdep : layerLeadNode A ∉ Set.range F.freeNode :=
    (layerPrimary A).primary_logs (layerLeadNode A) (ne_of_gt (layerLeadCoeff_pos A))
  obtain ⟨j', hlt, hpos, hzero⟩ := F.leading (layerLeadNode A) hdep
  have hex : ∃ l : ℕ, ∃ hl : l < m,
      F.coefficient (layerLeadNode A) ⟨l, hl⟩ ≠ 0 :=
    ⟨j'.val, j'.isLt, by simpa using hpos.ne'⟩
  have hfind_le : flagFirstIndex (F.coefficient (layerLeadNode A)) ≤ j'.val := by
    rw [flagFirstIndex_eq_find hex]
    exact Nat.find_min' hex ⟨j'.isLt, by simpa using hpos.ne'⟩
  let σ : Fin m := ⟨flagFirstIndex (F.coefficient (layerLeadNode A)),
    flagFirstIndex_lt_of_exists hex⟩
  have hσval : σ.val = j'.val := by
    apply le_antisymm hfind_le
    by_contra hnot
    have hltσ : σ.val < j'.val := lt_of_not_ge hnot
    exact flagFirstIndex_ne_of_exists hex
      (hzero σ (Fin.lt_def.mpr hltσ))
  have hσeq : σ = j' := Fin.ext hσval
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · simpa [layerInverseIndex, σ] using rfl
  · simpa [hσeq] using hlt
  · simpa [hσeq] using hpos
  · intro l hl
    exact hzero l (lt_of_lt_of_eq hl hσeq)

private noncomputable def familyGrowth_leadSigma {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) : Fin m :=
  Classical.choose (familyGrowth_leadRow A)

private theorem familyGrowth_leadSigma_spec {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) :
    layerInverseIndex A = (familyGrowth_leadSigma A).val ∧
      layerLeadNode A < familyGrowth_leadSigma A ∧
      0 < F.coefficient (layerLeadNode A) (familyGrowth_leadSigma A) ∧
      ∀ l : Fin m, l < familyGrowth_leadSigma A →
        F.coefficient (layerLeadNode A) l = 0 :=
  Classical.choose_spec (familyGrowth_leadRow A)

private noncomputable def familyGrowth_leadSlope {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) : ℝ :=
  (∑ l ∈ Finset.univ.filter (familyGrowth_leadSigma A < ·),
      |F.coefficient (layerLeadNode A) l|) /
    F.coefficient (layerLeadNode A) (familyGrowth_leadSigma A)

private theorem familyGrowth_leadSlope_nonneg {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) :
    0 ≤ familyGrowth_leadSlope A := by
  unfold familyGrowth_leadSlope
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (familyGrowth_leadSigma_spec A).2.2.1.le

private theorem familyGrowth_leadSlope_mul {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) :
    ∑ l ∈ Finset.univ.filter (familyGrowth_leadSigma A < ·),
        |F.coefficient (layerLeadNode A) l| =
      F.coefficient (layerLeadNode A) (familyGrowth_leadSigma A) *
        familyGrowth_leadSlope A := by
  have hne : F.coefficient (layerLeadNode A) (familyGrowth_leadSigma A) ≠ 0 :=
    ne_of_gt (familyGrowth_leadSigma_spec A).2.2.1
  simpa [familyGrowth_leadSlope] using
    (mul_div_cancel₀ (∑ l ∈ Finset.univ.filter (familyGrowth_leadSigma A < ·),
      |F.coefficient (layerLeadNode A) l|) hne).symm

private theorem familyGrowth_shiftFrom_eq (E : FlagChartExtension D) (j : ℕ) (ν : Space m)
    (x : ComplexSpace (n + k)) (hzero : ∀ l : Fin m, l.val < j → ν l = 0) :
    flagShiftFrom E 0 ν x = flagShiftFrom E j ν x := by
  unfold flagShiftFrom
  apply congrArg (fun t : ℂ => Complex.exp (-t))
  show (∑ l : Fin m, if 0 ≤ l.val then (ν l : ℂ) * flagScales E x l else (0 : ℂ)) =
    ∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x l else (0 : ℂ)
  refine Finset.sum_congr rfl ?_
  intro l _
  by_cases hl : j ≤ l.val
  · have h0 : 0 ≤ l.val := Nat.zero_le _
    simp [hl, h0]
  · have hlt : l.val < j := by omega
    simp [hl, hzero l hlt]

private theorem familyGrowth_factorNorm {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D)
    {KB Kclk : ℝ} (hKB : 0 ≤ KB) (hKclk : 0 ≤ Kclk) {w : ComplexSpace n}
    (hclock : ‖(layerChartData A).clock.value w‖ ≤ Kclk)
    (hbg : ∀ l, ‖(layerChartExtension A).background w l‖ ≤ KB) :
    ∀ t : Fin (m + 3), ‖layerFactor (layerChartData A) t w‖ ≤
      max (Real.exp (2 * KB + Kclk)) (Real.exp KB / layerLeadCoeff A) := by
  classical
  intro t
  let Kfac := max (Real.exp (2 * KB + Kclk)) (Real.exp KB / layerLeadCoeff A)
  have hExpClk : Real.exp Kclk ≤ Kfac := by
    refine le_trans ?_ (le_max_left _ _)
    exact Real.exp_le_exp.mpr (by linarith)
  have hExpTwo : Real.exp (2 * KB) ≤ Kfac := by
    refine le_trans ?_ (le_max_left _ _)
    exact Real.exp_le_exp.mpr (by linarith)
  have hLead : Real.exp KB / layerLeadCoeff A ≤ Kfac := le_max_right _ _
  have hReClock : (-(layerChartData A).clock.value w).re ≤ Kclk := by
    rw [Complex.neg_re]
    have habs := Complex.abs_re_le_norm ((layerChartData A).clock.value w)
    have hneg := neg_le_abs ((layerChartData A).clock.value w).re
    linarith
  unfold layerFactor
  split_ifs with h0 h1 h2 h3 hused
  · rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr hReClock).trans hExpClk
  · rw [Complex.norm_exp]
    have hre : ((layerChartExtension A).background w (layerLeadNode A) -
        (layerChartData A).clock.value w).re ≤ KB + Kclk := by
      rw [Complex.sub_re]
      have hB := Complex.abs_re_le_norm
        ((layerChartExtension A).background w (layerLeadNode A))
      have hC := Complex.abs_re_le_norm ((layerChartData A).clock.value w)
      have hBg := hbg (layerLeadNode A)
      have hBre := le_abs_self
        ((layerChartExtension A).background w (layerLeadNode A)).re
      have hCre := neg_le_abs ((layerChartData A).clock.value w).re
      linarith
    exact (Real.exp_le_exp.mpr hre).trans
      (le_trans (Real.exp_le_exp.mpr (by linarith)) (le_max_left _ _))
  · rw [norm_div, Complex.norm_exp]
    have hre : (-(layerChartExtension A).background w (layerLeadNode A)).re ≤ KB := by
      rw [Complex.neg_re]
      have hB := Complex.abs_re_le_norm
        ((layerChartExtension A).background w (layerLeadNode A))
      have hBg := hbg (layerLeadNode A)
      have hneg := neg_le_abs
        ((layerChartExtension A).background w (layerLeadNode A)).re
      linarith
    have hden : ‖(layerLeadCoeff A : ℂ)‖ = layerLeadCoeff A := by
      simp [abs_of_pos (layerLeadCoeff_pos A)]
    rw [hden]
    exact div_le_div_of_nonneg_right ((Real.exp_le_exp.mpr hre).trans
      (Real.exp_le_exp.mpr (by linarith))) (layerLeadCoeff_pos A).le |>.trans hLead
  · rw [Complex.norm_exp]
    have hre : ((layerChartExtension A).background w (layerRatioNode t h3) -
        (layerChartExtension A).background w (layerLeadNode A)).re ≤ 2 * KB := by
      rw [Complex.sub_re]
      have h1 := Complex.abs_re_le_norm
        ((layerChartExtension A).background w (layerRatioNode t h3))
      have h2 := Complex.abs_re_le_norm
        ((layerChartExtension A).background w (layerLeadNode A))
      have hb1 := hbg (layerRatioNode t h3)
      have hb2 := hbg (layerLeadNode A)
      have hre1 := le_abs_self
        ((layerChartExtension A).background w (layerRatioNode t h3)).re
      have hre2 := neg_le_abs
        ((layerChartExtension A).background w (layerLeadNode A)).re
      linarith
    exact (Real.exp_le_exp.mpr hre).trans hExpTwo
  · rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr hReClock).trans hExpClk
  · rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr hReClock).trans hExpClk

set_option maxHeartbeats 4000000 in
private theorem familyGrowth_lateGrowthEstimate (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (j : Fin m) (α : Space j.val)
    (hLead : (layerLeadNode A).val < j.val) (hLate : layerInverseIndex A < j.val) :
    ∃ A₀ B₀ C₀ : ℝ, 0 ≤ A₀ ∧ 0 ≤ B₀ ∧ 0 ≤ C₀ ∧
      ∀ (Rq : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b Rq ι)
        (Ev : ∀ i, PacketEvaluation (layerCore X C hC A word) (Tf.test i)),
        L.GrowthDemandRefines Rq →
        ∀ i sign, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
          layerLabelPrefix X C A word sign j α →
          ∀ w' ∈ L.derivatives, ∀ z,
            z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
              (Tf.test i).path.referenceLog j z.re) →
            logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
              A₀ + B₀ * (((Tf.test i).geometry.determination sign j).scale j z).re +
                C₀ * (Tf.test i).path.referenceLog j z.re := by
  classical
  obtain ⟨Cball, εball, Mball, cball, hCball, hεball, hMball, hcball, hball⟩ :=
    layerPrefixLate_ball X C word A j α hLead hLate
  let M₁ : ℝ := max 1 Mball
  have hM₁ : 1 ≤ M₁ := le_max_left _ _
  have hMball' : Mball ≤ M₁ := le_max_right _ _
  let nmax : ℕ := L.derivatives.sup List.length
  let A₀ : ℝ := Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
    (nmax : ℝ) * (|Real.log εball| + ((m : ℝ) + 1) * (Real.log Cball + 1))
  let B₀ : ℝ := cball + (nmax : ℝ) * cball
  let C₀ : ℝ := (nmax : ℝ) * ((m : ℝ) + 1)
  have hA₀ : 0 ≤ A₀ := by
    dsimp [A₀]
    have hMlog : 0 ≤ Real.log M₁ := Real.log_nonneg hM₁
    have hNlog : 0 ≤ Real.log ((nmax : ℝ) + 1) := by
      apply Real.log_nonneg
      have : 0 ≤ (nmax : ℝ) := Nat.cast_nonneg _
      linarith
    have hClog : 0 ≤ Real.log Cball := Real.log_nonneg hCball
    positivity
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨A₀, B₀, C₀, hA₀, hB₀, hC₀, ?_⟩
  intro Rq ι Tf Ev hL i sign hlabel hp w' hw z hz sampleMem herr hgap
  let T' := Tf.test i
  let x₀ : ComplexSpace (n + k) := T'.input z
  have hprefixId := familyGrowth_prefixRawJet_eq X C hC A word (Ev i) sampleMem hp
    (BandRoom.belowSide_subset_domain _ hz)
  have hrawjet := hprefixId.2 w'
  have hxdom : x₀ ∈ layerPrefixDomain X C word (layerChartData A) j.val := hprefixId.1
  let u : ℝ := T'.path.referenceLog j z.re
  let W : ℝ := Real.exp (u + 1)
  let s : ℝ := ((T'.geometry.determination sign j).scale j z).re
  have hu : 1 < u := T'.geometry.reference_positive sign j j z.re
    (by
      have hroom := BandRoom.belowSide_subset_domain _ hz
      change (T'.geometry.room sign j).start < z.re ∧ _ ∧ _ at hroom
      exact hroom.1)
  have hW : 1 ≤ W := by
    dsimp [W]
    calc
      (1 : ℝ) = Real.exp 0 := by simp
      _ ≤ Real.exp (u + 1) := Real.exp_le_exp.mpr (by linarith)
  have hscale := familyGrowth_scaleBounds X C hC A word Tf Ev i sign j z hz herr hgap
  have hscaleW : ∀ l, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ W := by
    intro l hjl
    simpa [T', x₀, u, W] using (hscale l hjl).1
  have hs : 0 ≤ s := by
    have habs := (hscale j le_rfl).2.1
    have hnn := (hscale j le_rfl).2.2
    exact le_trans hnn (le_trans (le_abs_self _) habs)
  have habsScale : ∀ l, j ≤ l →
      |(flagScales (layerChartExtension A) x₀ l).re| ≤ s := by
    intro l hjl
    simpa [s] using (hscale l hjl).2.1
  have hballInput := hball W s hW hs x₀ hxdom hscaleW habsScale
  let f : ComplexSpace (n + k) → ℂ :=
    layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α
  let r₀ : ℝ := εball * Real.exp (-(cball * s)) / (Cball * W) ^ (m + 1)
  let r : ℝ := min 1 r₀
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hr : 0 < r := lt_min zero_lt_one hr₀
  have hrle1 : r ≤ 1 := min_le_left _ _
  have hrle₀ : r ≤ r₀ := min_le_right _ _
  have hana : AnalyticOnNhd ℂ f (Metric.ball x₀ r) := by
    intro x hx
    exact hballInput.1 x (Metric.ball_subset_ball hrle₀ hx)
  have hbounded : ∀ x ∈ Metric.ball x₀ r, ‖f x‖ ≤ M₁ * Real.exp (cball * s) := by
    intro x hx
    have hb := hballInput.2 x (Metric.ball_subset_ball hrle₀ hx)
    exact (hb).trans (mul_le_mul_of_nonneg_right hMball' (Real.exp_nonneg _))
  let N : ℝ := (w'.length : ℝ)
  let δ : ℝ := r / (N + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hNle : N ≤ (nmax : ℝ) := by
    have hwordle : w'.length ≤ L.derivatives.sup List.length := Finset.le_sup hw
    change (w'.length : ℝ) ≤ (nmax : ℝ)
    exact_mod_cast hwordle
  have hNδ : N * δ < r := by
    dsimp [δ]
    have hfrac : N / (N + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have := mul_lt_mul_of_pos_left hfrac hr
    convert this using 1 <;> ring
  have hcenter : x₀ ∈ Metric.ball x₀ (r - N * δ) := by
    apply Metric.mem_ball.mpr
    simpa [dist_self] using sub_pos.mpr hNδ
  have hcauchy := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
    (f := f) hana hbounded w' hδ (y := x₀) hcenter
  have hjetbound : ‖complexIndependentJet w' f x₀‖ ≤
      M₁ * Real.exp (cball * s) * ((N + 1) / r) ^ w'.length := by
    calc
      _ ≤ M₁ * Real.exp (cball * s) / δ ^ w'.length := hcauchy
      _ = M₁ * Real.exp (cball * s) * ((N + 1) / r) ^ w'.length := by
        dsimp [δ]
        rw [div_eq_mul_inv, ← inv_pow, inv_div]
  let Q : ℝ := (N + 1) / r
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    calc
      (1 : ℝ) ≤ N + 1 := by linarith
      _ = (N + 1) / 1 := by ring
      _ ≤ (N + 1) / r := div_le_div_of_nonneg_left (by positivity) hr hrle1
  have hExpS : 1 ≤ Real.exp (cball * s) := Real.one_le_exp (mul_nonneg hcball hs)
  have hprod : 1 ≤ M₁ * Real.exp (cball * s) * Q ^ w'.length := by
    have hpow : 1 ≤ Q ^ w'.length := one_le_pow₀ hQ
    exact le_trans (by norm_num) (mul_le_mul (mul_le_mul hM₁ hExpS (by norm_num)
      (by positivity)) hpow (by norm_num) (by positivity))
  have hmax : max 1 ‖complexIndependentJet w' f x₀‖ ≤
      M₁ * Real.exp (cball * s) * Q ^ w'.length := max_le hprod hjetbound
  have hlogJet : logPlusNorm (complexIndependentJet w' f x₀) ≤
      Real.log M₁ + cball * s + N * Real.log Q := by
    unfold logPlusNorm
    have hlog := Real.log_le_log (by positivity) hmax
    rw [Real.log_mul (mul_pos (lt_of_lt_of_le zero_lt_one hM₁) (Real.exp_pos _)).ne'
        (pow_pos (lt_of_lt_of_le zero_lt_one hQ) _).ne'] at hlog
    rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hM₁).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_pow] at hlog
    simpa [N, Q] using hlog
  have hlogr₀ : Real.log r₀ = Real.log εball - cball * s -
      ((m : ℝ) + 1) * (Real.log Cball + u + 1) := by
    dsimp [r₀, W]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (ne_of_gt hεball) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_pow, Real.log_mul (ne_of_gt (lt_of_lt_of_le zero_lt_one hCball))
        (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    ring
  have hlogQle : Real.log Q ≤ Real.log (N + 1) + |Real.log εball| +
      cball * s + ((m : ℝ) + 1) * (Real.log Cball + u + 1) := by
    by_cases hsmall : r₀ ≤ 1
    · have hrEq : r = r₀ := min_eq_right hsmall
      dsimp [Q]
      rw [hrEq, Real.log_div (by positivity) hr₀.ne', hlogr₀]
      have hneg : -Real.log εball ≤ |Real.log εball| := neg_le_abs _
      linarith
    · have hrEq : r = 1 := min_eq_left (le_of_not_ge hsmall)
      dsimp [Q]
      rw [hrEq, Real.log_div (by positivity) one_ne_zero, Real.log_one, sub_zero]
      have hpos : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith)
      have hC : 0 ≤ Real.log Cball := Real.log_nonneg hCball
      have hεabs : 0 ≤ |Real.log εball| := abs_nonneg _
      have hcs : 0 ≤ cball * s := mul_nonneg hcball hs
      have hcoef : 0 ≤ ((m : ℝ) + 1) * (Real.log Cball + u + 1) := by
        have hlogu : 0 ≤ Real.log Cball + u + 1 := by linarith
        exact mul_nonneg (by positivity) hlogu
      linarith
  have hNlogsmall : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith)
  have hKconst : 0 ≤ |Real.log εball| + ((m : ℝ) + 1) * (Real.log Cball + 1) := by
    have hC : 0 ≤ Real.log Cball := Real.log_nonneg hCball
    positivity
  have hlogBound : logPlusNorm (complexIndependentJet w' f x₀) ≤
      A₀ + B₀ * s + C₀ * u := by
    have hterm1 : N * Real.log (N + 1) ≤ (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) :=
      mul_le_mul hNle (Real.log_le_log (by positivity) (by linarith)) hNlogsmall (by positivity)
    have hterm2 : N * (|Real.log εball| + ((m : ℝ) + 1) * (Real.log Cball + 1)) ≤
        (nmax : ℝ) * (|Real.log εball| + ((m : ℝ) + 1) * (Real.log Cball + 1)) :=
      mul_le_mul hNle le_rfl hKconst (by positivity)
    have hterm3 : N * (((m : ℝ) + 1) * u) ≤ (nmax : ℝ) * (((m : ℝ) + 1) * u) :=
      mul_le_mul_of_nonneg_right hNle (by positivity)
    have hterm4 : N * (cball * s) ≤ (nmax : ℝ) * (cball * s) :=
      mul_le_mul_of_nonneg_right hNle (mul_nonneg hcball hs)
    have hlogJet' : logPlusNorm (complexIndependentJet w' f x₀) ≤
        Real.log M₁ + cball * s +
          N * (Real.log (N + 1) + |Real.log εball| + cball * s +
            ((m : ℝ) + 1) * (Real.log Cball + u + 1)) := by
      exact hlogJet.trans (add_le_add_right (mul_le_mul_of_nonneg_left hlogQle hN) _)
    have hsplit :
        N * (Real.log (N + 1) + |Real.log εball| + cball * s +
          ((m : ℝ) + 1) * (Real.log Cball + u + 1)) =
        N * Real.log (N + 1) +
          N * (|Real.log εball| + ((m : ℝ) + 1) * (Real.log Cball + 1)) +
          N * (((m : ℝ) + 1) * u) + N * cball * s := by ring
    rw [hsplit] at hlogJet'
    dsimp [A₀, B₀, C₀]
    nlinarith [hlogJet', hterm1, hterm2, hterm3, hterm4]
  rw [hrawjet]
  simpa [f] using hlogBound

set_option maxHeartbeats 8000000 in
private theorem familyGrowth_weightedGrowthEstimate (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (j : Fin m) (α : Space j.val)
    (hLead : (layerLeadNode A).val < j.val) (hσle : j.val ≤ layerInverseIndex A) :
    ∃ A₀ B₀ C₀ : ℝ, 0 ≤ A₀ ∧ 0 ≤ B₀ ∧ 0 ≤ C₀ ∧
      ∀ (Rq : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b Rq ι)
        (Ev : ∀ i, PacketEvaluation (layerCore X C hC A word) (Tf.test i)),
        L.GrowthDemandRefines Rq →
        ∀ i sign, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
          layerLabelPrefix X C A word sign j α →
          ∀ w' ∈ L.derivatives, ∀ z,
            z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
              (Tf.test i).path.referenceLog j z.re) →
            (∀ l, familyGrowth_leadSigma A < l →
              familyGrowth_leadSlope A *
                (flagScales (layerChartExtension A) ((Tf.test i).input z) l).re ≤
                (flagScales (layerChartExtension A) ((Tf.test i).input z)
                  (familyGrowth_leadSigma A)).re) →
            logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
              A₀ + B₀ * (((Tf.test i).geometry.determination sign j).scale j z).re +
                C₀ * (Tf.test i).path.referenceLog j z.re := by
  classical
  let σ : Fin m := familyGrowth_leadSigma A
  let Kd : ℝ := familyGrowth_leadSlope A
  let ν : Fin m → ℝ := F.coefficient (layerLeadNode A)
  have hσspec := familyGrowth_leadSigma_spec A
  have hσpos : 0 < ν σ := hσspec.2.2.1
  have hσzero : ∀ l : Fin m, l < σ → ν l = 0 := hσspec.2.2.2
  have hKd0 : 0 ≤ Kd := familyGrowth_leadSlope_nonneg A
  have hKdMul := familyGrowth_leadSlope_mul A
  have hρ : 0 < layerChartRadius A := layerChartRadius_pos A
  have hball4 := ball_layerChartRadius A
  have hball2 : Metric.ball (complexify b) (2 * layerChartRadius A) ⊆
      (layerBaseExtension D).domain := by
    intro z hz
    exact (hball4 (Metric.ball_subset_ball (by linarith) hz)).1.1
  have hballOrd : Metric.ball (complexify b) (2 * layerChartRadius A) ⊆
      (layerBaseChartData A).ordinaryDomain := by
    intro z hz
    exact hball4 (Metric.ball_subset_ball (by linarith) hz)
  obtain ⟨KB₀, hKB₀⟩ := exists_background_ball_bound (layerBaseExtension D) hρ hball2
  obtain ⟨Kc₀, hKc₀⟩ :=
    LayerChartData.exists_restrict_clock_bound (layerBaseChartData A) hρ hballOrd
  let KB : ℝ := max 0 KB₀
  let Kclk : ℝ := max 0 Kc₀
  have hKB : 0 ≤ KB := le_max_left _ _
  have hKclk : 0 ≤ Kclk := le_max_left _ _
  let Kfac : ℝ := max (Real.exp (2 * KB + Kclk)) (Real.exp KB / layerLeadCoeff A)
  let Kfac' : ℝ := max 1 Kfac
  have hKfac' : 1 ≤ Kfac' := le_max_left _ _
  let Cexp : ℝ := ∑ t : Fin (m + 3), ∑ l : Fin m, |layerExponent A t l|
  let Cs : ℝ := ∑ l : Fin m, |ν l|
  have hCexp : 0 ≤ Cexp := by
    dsimp [Cexp]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCs : 0 ≤ Cs := by
    dsimp [Cs]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  let η : ℝ := Real.exp (-KB)
  have hη : 0 < η := Real.exp_pos _
  obtain ⟨Cball, εball, Mball, cball, hCball, hεball, _hMball, hcball, hbidisk⟩ :=
    layerPrefixWeighted_bidisk X C word A j α hLead hσle hη
  let ε' : ℝ := min εball 1
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  have hε'ball : ε' ≤ εball := min_le_left _ _
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  let M₁ : ℝ := max 1 Mball
  have hM₁ : 1 ≤ M₁ := le_max_left _ _
  have hMball' : Mball ≤ M₁ := le_max_right _ _
  let nmax : ℕ := L.derivatives.sup List.length
  let A₀ : ℝ := Real.log M₁ + (nmax : ℝ) * (Real.log 2 + Real.log ((nmax : ℝ) + 1) +
    |Real.log ε'| + ((m : ℝ) + 1) * (Real.log Cball + Real.log Kfac' + 1) + KB + 1)
  let B₀ : ℝ := cball + (nmax : ℝ) * (((m : ℝ) + 1) * Cexp + Cs)
  let C₀ : ℝ := (nmax : ℝ) * ((m : ℝ) + 1)
  have hA₀ : 0 ≤ A₀ := by
    dsimp [A₀]
    have hMlog : 0 ≤ Real.log M₁ := Real.log_nonneg hM₁
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hN : 0 ≤ Real.log ((nmax : ℝ) + 1) := by
      apply Real.log_nonneg
      have : 0 ≤ (nmax : ℝ) := Nat.cast_nonneg _
      linarith
    have hC : 0 ≤ Real.log Cball := Real.log_nonneg hCball
    have hK : 0 ≤ Real.log Kfac' := Real.log_nonneg hKfac'
    positivity
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨A₀, B₀, C₀, hA₀, hB₀, hC₀, ?_⟩
  intro Rq ι Tf Ev hL i sign hlabel hp w' hw z hz sampleMem herr hgap hdom
  let T' := Tf.test i
  let x₀ : ComplexSpace (n + k) := T'.input z
  have hprefixId := familyGrowth_prefixRawJet_eq X C hC A word (Ev i) sampleMem hp
    (BandRoom.belowSide_subset_domain _ hz)
  have hrawjet := hprefixId.2 w'
  have hxdom : x₀ ∈ layerPrefixDomain X C word (layerChartData A) j.val := hprefixId.1
  have hxOrd : complexOrdinaryPart x₀ ∈ (layerChartData A).ordinaryDomain := hxdom.1.1
  have hxBall : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (layerChartRadius A) :=
    (LayerChartData.restrict_ordinaryDomain (layerBaseChartData A) (layerChartRadius A) hρ hxOrd).2
  have hclockW : ‖(layerChartData A).clock.value (complexOrdinaryPart x₀)‖ ≤ Kclk := by
    exact (hKc₀ _ hxOrd).trans (le_max_right _ _)
  have hbgW : ∀ l, ‖(layerChartExtension A).background (complexOrdinaryPart x₀) l‖ ≤ KB := by
    intro l
    have hbase : ‖(layerBaseExtension D).background (complexOrdinaryPart x₀) l‖ ≤ KB₀ :=
      hKB₀ _ hxBall l
    have hbgEq : (layerChartExtension A).background (complexOrdinaryPart x₀) l =
        (layerBaseExtension D).background (complexOrdinaryPart x₀) l := by
      simp [layerChartExtension, FlagChartExtension.restrict]
    rw [hbgEq]
    exact hbase.trans (le_max_right _ _)
  let u : ℝ := T'.path.referenceLog j z.re
  let s : ℝ := ((T'.geometry.determination sign j).scale j z).re
  have hu : 1 < u := T'.geometry.reference_positive sign j j z.re
    (by
      have hroom := BandRoom.belowSide_subset_domain _ hz
      change (T'.geometry.room sign j).start < z.re ∧ _ ∧ _ at hroom
      exact hroom.1)
  have hscale := familyGrowth_scaleBounds X C hC A word Tf Ev i sign j z hz herr hgap
  have hs : 0 ≤ s := by
    have habs := (hscale j le_rfl).2.1
    have hnn := (hscale j le_rfl).2.2
    exact le_trans hnn (le_trans (le_abs_self _) habs)
  have hscaleWexp : ∀ l, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ Real.exp (u + 1) := by
    intro l hjl
    simpa [u] using (hscale l hjl).1
  have habsScale : ∀ l, j ≤ l → |(flagScales (layerChartExtension A) x₀ l).re| ≤ s := by
    intro l hjl
    simpa [s] using (hscale l hjl).2.1
  have hnonnegScale : ∀ l, j ≤ l → 0 ≤ (flagScales (layerChartExtension A) x₀ l).re :=
    fun l hjl => (hscale l hjl).2.2
  have hjσ : j ≤ σ := Fin.le_def.mpr (by simpa [σ, hσspec.1] using hσle)
  let W : ℝ := max (Real.exp (u + 1)) (Kfac' * Real.exp (Cexp * s))
  have hWexp : Real.exp (u + 1) ≤ W := le_max_left _ _
  have hscaleW : ∀ l, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ W :=
    fun l hjl => (hscaleWexp l hjl).trans hWexp
  have hnotFree : layerLeadNode A ∉ Set.range F.freeNode :=
    (layerPrimary A).primary_logs (layerLeadNode A) (ne_of_gt (layerLeadCoeff_pos A))
  have hroom : z ∈ (T'.geometry.room sign j).domain := BandRoom.belowSide_subset_domain _ hz
  have hbgDet := chartBackground_of_evaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
    (Ev i) sign j z hroom
  have hscaleEq : ∀ l, flagScales (layerChartExtension A) x₀ l =
      (T'.geometry.determination sign j).scale l z :=
    fun l => flagScales_input_eq_scale (layerChartExtension A) T' hroom hbgDet l
  have hlogEq : (T'.geometry.determination sign j).logarithm (layerLeadNode A) z =
      ∑ l : Fin m, (ν l : ℂ) * flagScales (layerChartExtension A) x₀ l +
        (layerChartExtension A).background (complexOrdinaryPart x₀) (layerLeadNode A) := by
    have hident := (T'.geometry.determination sign j).dependency_identity z
      (T'.geometry.domain_inside sign j hroom) (layerLeadNode A) hnotFree
    have hord : complexOrdinaryPart x₀ = T'.ordinary.value z := by
      funext q
      simp [complexOrdinaryPart, PacketTest.input, x₀, T']
    rw [hident, hbgDet (layerLeadNode A), hord]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [← BandDetermination.scale, ← hscaleEq l]
  have hleadNorm : ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ =
      Real.exp ((∑ l : Fin m, (ν l : ℂ) * flagScales (layerChartExtension A) x₀ l +
        (layerChartExtension A).background (complexOrdinaryPart x₀) (layerLeadNode A)).re) := by
    rw [hscaleEq (layerLeadNode A), BandDetermination.scale, Complex.norm_exp, hlogEq]
  have hsumRe : (∑ l : Fin m, (ν l : ℂ) * flagScales (layerChartExtension A) x₀ l).re =
      ∑ l : Fin m, ν l * (flagScales (layerChartExtension A) x₀ l).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl ?_
    intro l _
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hsumNonneg : 0 ≤ ∑ l : Fin m, ν l * (flagScales (layerChartExtension A) x₀ l).re := by
    by_cases hKd : Kd = 0
    · have hlater : ∀ l : Fin m, σ < l → ν l = 0 := by
        intro l hl
        have hsum0 : ∑ q ∈ Finset.univ.filter (σ < ·), |ν q| = 0 := by
          have hmul := hKdMul
          simp [Kd, hKd] at hmul
          exact hmul
        have hterm : |ν l| = 0 := by
          have hmem : l ∈ Finset.univ.filter (σ < ·) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
          have hnn : ∀ q ∈ Finset.univ.filter (σ < ·), 0 ≤ |ν q| := fun _ _ => abs_nonneg _
          have hsingle := Finset.single_le_sum hnn hmem
          rw [hsum0] at hsingle
          exact le_antisymm hsingle (abs_nonneg _)
        exact abs_eq_zero.mp hterm
      have honly : ∑ l : Fin m, ν l * (flagScales (layerChartExtension A) x₀ l).re =
          ν σ * (flagScales (layerChartExtension A) x₀ σ).re := by
        rw [← Finset.sum_erase_add (Finset.univ) _ (Finset.mem_univ σ)]
        have hrest : ∑ l ∈ Finset.univ.erase σ,
            ν l * (flagScales (layerChartExtension A) x₀ l).re = 0 := by
          refine Finset.sum_eq_zero ?_
          intro l hl
          by_cases hlt : l < σ
          · simp [hσzero l hlt]
          · have hgt : σ < l := by
              have hne : l ≠ σ := (Finset.mem_erase.mp hl).1
              have hle : σ ≤ l := Fin.le_def.mpr (not_lt.mp hlt)
              exact Fin.lt_def.mpr (lt_of_le_of_ne (Fin.le_def.mp hle) (fun h => hne (Fin.ext h.symm)))
            simp [hlater l hgt]
        simp [hrest]
      rw [honly]
      exact mul_nonneg hσpos.le (hnonnegScale σ hjσ)
    · have hKdpos : 0 < Kd := lt_of_le_of_ne hKd0 (Ne.symm hKd)
      refine exponent_sum_nonneg ν σ (fun l => (flagScales (layerChartExtension A) x₀ l).re) Kd
        hσpos ?_ ?_ ?_ hKdpos ?_ ?_
      · intro l hl
        exact hσzero l (Fin.lt_def.mpr hl)
      · exact hnonnegScale σ hjσ
      · intro l hl
        exact hnonnegScale l (hjσ.trans (le_of_lt hl))
      · intro l hl
        simpa [σ, Kd, x₀] using hdom l hl
      · simpa [ν, σ, Kd] using hKdMul.le
  have hBre : -KB ≤
      ((layerChartExtension A).background (complexOrdinaryPart x₀) (layerLeadNode A)).re := by
    have habs := Complex.abs_re_le_norm
      ((layerChartExtension A).background (complexOrdinaryPart x₀) (layerLeadNode A))
    have hnorm := hbgW (layerLeadNode A)
    have hlow := neg_abs_le
      ((layerChartExtension A).background (complexOrdinaryPart x₀) (layerLeadNode A)).re
    linarith
  have hηle : η ≤ ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ := by
    rw [hleadNorm, Complex.add_re, hsumRe]
    have hre : -KB ≤ (∑ l : Fin m, ν l * (flagScales (layerChartExtension A) x₀ l).re) +
        ((layerChartExtension A).background (complexOrdinaryPart x₀) (layerLeadNode A)).re := by
      linarith
    exact Real.exp_le_exp.mpr hre |>.trans_eq (by simp [η, Real.exp_neg])
  have hZupper : ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ ≤
      Real.exp (Cs * s + KB) := by
    rw [hleadNorm, Complex.add_re, hsumRe]
    apply Real.exp_le_exp.mpr
    have hsumLe : ∑ l : Fin m, ν l * (flagScales (layerChartExtension A) x₀ l).re ≤ Cs * s := by
      have habsLe : ∑ l : Fin m, ν l * (flagScales (layerChartExtension A) x₀ l).re ≤
          ∑ l : Fin m, |ν l| * |(flagScales (layerChartExtension A) x₀ l).re| := by
        refine Finset.sum_le_sum ?_
        intro l _
        exact le_trans (le_abs_self _) (by rw [abs_mul])
      have hslot : ∑ l : Fin m, |ν l| * |(flagScales (layerChartExtension A) x₀ l).re| ≤
          ∑ l : Fin m, |ν l| * s := by
        refine Finset.sum_le_sum ?_
        intro l _
        by_cases hlt : l < σ
        · simp [hσzero l hlt]
        · have hge : j ≤ l := by
            have hleσ : σ ≤ l := Fin.le_def.mpr (not_lt.mp hlt)
            exact hjσ.trans hleσ
          exact mul_le_mul_of_nonneg_left (habsScale l hge) (abs_nonneg _)
      have hCsEq : ∑ l : Fin m, |ν l| * s = Cs * s := by simp [Cs, Finset.sum_mul]
      linarith
    have hBup : ((layerChartExtension A).background (complexOrdinaryPart x₀)
        (layerLeadNode A)).re ≤ KB := by
      let zbg : ℂ := (layerChartExtension A).background (complexOrdinaryPart x₀) (layerLeadNode A)
      exact (le_abs_self zbg.re).trans ((Complex.abs_re_le_norm zbg).trans (hbgW (layerLeadNode A)))
    linarith
  have hlogZ : Real.log (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖) ≤
      Cs * s + KB + 1 := by
    have hle := log_one_add_exp_le (Cs * s + KB) (by positivity)
    have hZ : ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ ≤
        Real.exp (Cs * s + KB) := hZupper
    have hlog := Real.log_le_log (by positivity) (add_le_add_right hZ 1)
    exact hlog.trans hle
  have harg : ∀ t : Fin (m + 3),
      ¬ (layerPresentation X C word (layerChartData A) 0 0).Early j.val t →
      ‖((layerPresentation X C word (layerChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤
        Kfac' * Real.exp (Cexp * s) := by
    intro t ht
    have hpt : ((layerPresentation X C word (layerChartData A) 0 0).pointAt j.val x₀).1 t =
        flagShiftFrom (layerChartExtension A) 0 (layerExponent A t) x₀ *
          layerFactor (layerChartData A) t (complexOrdinaryPart x₀) := by
      simp only [FlagPresentation.pointAt, FlagPresentation.argument]
      rw [if_neg ht]
      rfl
    rw [hpt]
    have hzeroExp : ∀ l : Fin m, l.val < j.val → layerExponent A t l = 0 := by
      intro l hl
      have hidx : l.val < flagFirstIndex (layerExponent A t) := by
        have hnot : ¬ flagFirstIndex (layerExponent A t) < j.val := by
          simpa [FlagPresentation.Early, layerPresentation] using ht
        omega
      exact flagFirstIndex_zero_of_lt hidx
    have hshift := familyGrowth_shiftFrom_eq (layerChartExtension A) j.val
      (layerExponent A t) x₀ hzeroExp
    rw [hshift]
    have hshiftLe := norm_flagShiftFrom_le (layerChartExtension A) j.val (layerExponent A t) x₀
      hs (fun l hl => habsScale l (Fin.le_def.mpr hl))
    have hsumLe : (∑ l : Fin m, |layerExponent A t l|) * s ≤ Cexp * s := by
      have hslot : ∑ l : Fin m, |layerExponent A t l| ≤ Cexp := by
        let slot : Fin (m + 3) → ℝ := fun u => ∑ l : Fin m, |layerExponent A u l|
        have hnn : ∀ u : Fin (m + 3), 0 ≤ slot u :=
          fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hineq : slot t ≤ ∑ u : Fin (m + 3), slot u :=
          Finset.single_le_sum (s := Finset.univ) (f := slot) (fun u _ => hnn u)
            (Finset.mem_univ t)
        simpa [Cexp, slot] using hineq
      exact mul_le_mul_of_nonneg_right hslot hs
    have hfac := familyGrowth_factorNorm A hKB hKclk hclockW hbgW t
    have hKfacLe : Kfac ≤ Kfac' := le_max_right _ _
    calc
      ‖flagShiftFrom (layerChartExtension A) j.val (layerExponent A t) x₀ *
          layerFactor (layerChartData A) t (complexOrdinaryPart x₀)‖
        ≤ ‖flagShiftFrom (layerChartExtension A) j.val (layerExponent A t) x₀‖ *
            ‖layerFactor (layerChartData A) t (complexOrdinaryPart x₀)‖ := norm_mul_le _ _
      _ ≤ Real.exp ((∑ l : Fin m, |layerExponent A t l|) * s) * Kfac :=
        mul_le_mul hshiftLe hfac (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ Real.exp (Cexp * s) * Kfac' := by
        exact mul_le_mul (Real.exp_le_exp.mpr hsumLe) hKfacLe (by positivity) (Real.exp_nonneg _)
      _ = Kfac' * Real.exp (Cexp * s) := mul_comm _ _
  have hWarg : Kfac' * Real.exp (Cexp * s) ≤ W := le_max_right _ _
  have hpointW : ∀ t : Fin (m + 3),
      ¬ (layerPresentation X C word (layerChartData A) 0 0).Early j.val t →
      ‖((layerPresentation X C word (layerChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤ W :=
    fun t ht => (harg t ht).trans hWarg
  let Zlead : ℝ := ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖
  have hZpos : 0 ≤ Zlead := norm_nonneg _
  let rz : ℝ := ε' / ((Cball * W) ^ (m + 1) * (1 + Zlead))
  have hrz : 0 < rz := by dsimp [rz]; positivity
  have hWpos : 1 ≤ W := by
    dsimp [W]
    have hexp : 1 ≤ Real.exp (u + 1) := by
      calc
        (1 : ℝ) = Real.exp 0 := by simp
        _ ≤ Real.exp (u + 1) := Real.exp_le_exp.mpr (by linarith [hu])
    exact le_trans hexp (le_max_left _ _)
  have hbidiskInput := hbidisk W s hWpos hs x₀ hxdom hscaleW habsScale hηle hpointW
  have hradiusLe : rz ≤ εball / ((Cball * W) ^ (m + 1) * (1 + Zlead)) := by
    dsimp [rz]
    exact div_le_div_of_nonneg_right hε'ball (by positivity)
  have hsubBall : Metric.ball (x₀, star x₀) rz ⊆
      Metric.ball (x₀, star x₀) (εball / ((Cball * W) ^ (m + 1) * (1 + Zlead))) :=
    Metric.ball_subset_ball hradiusLe
  have hsubDiag : Metric.ball x₀ rz ⊆
      Metric.ball x₀ (εball / ((Cball * W) ^ (m + 1) * (1 + Zlead))) :=
    Metric.ball_subset_ball hradiusLe
  let f : ComplexSpace (n + k) → ℂ :=
    layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α
  let G : ComplexSpace (n + k) × ComplexSpace (n + k) → ℂ :=
    layerPolarizedPrefix X C word A j.val j.isLt.le α
  let Rr : ℝ := min 1 rz
  have hRr : 0 < Rr := lt_min zero_lt_one hrz
  have hRr1 : Rr ≤ 1 := min_le_left _ _
  have hRrz : Rr ≤ rz := min_le_right _ _
  have hG : AnalyticOnNhd ℂ G (Metric.ball (x₀, star x₀) Rr) :=
    fun p hp => hbidiskInput.1 p (hsubBall (Metric.ball_subset_ball hRrz hp))
  have hf : ∀ x ∈ Metric.ball x₀ Rr, f x = G (x, star x) := by
    intro x hx
    exact hbidiskInput.2.1 x (hsubDiag (Metric.ball_subset_ball hRrz hx))
  have hM : ∀ p ∈ Metric.ball (x₀, star x₀) Rr, ‖G p‖ ≤ M₁ * Real.exp (cball * s) := by
    intro p hp
    exact (hbidiskInput.2.2 p (hsubBall (Metric.ball_subset_ball hRrz hp))).trans
      (mul_le_mul_of_nonneg_right hMball' (Real.exp_nonneg _))
  let N : ℝ := (w'.length : ℝ)
  let δ : ℝ := Rr / (N + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hNle : N ≤ (nmax : ℝ) := by
    have hwordle : w'.length ≤ L.derivatives.sup List.length := Finset.le_sup hw
    change (w'.length : ℝ) ≤ (nmax : ℝ)
    exact_mod_cast hwordle
  have hNδ : (w'.length : ℝ) * δ < Rr := by
    dsimp [δ]
    have hfrac : N / (N + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have := mul_lt_mul_of_pos_left hfrac hRr
    convert this using 1 <;> ring
  have hcauchy := complexIndependentJet_bound_of_polarization (G := G) (x₀ := x₀) (R := Rr)
    hG hf hM w' hδ hNδ
  have hlogW : Real.log W ≤ (u + 1) + Real.log Kfac' + Cexp * s := by
    have ha : 1 ≤ Real.exp (u + 1) := by
      calc
        (1 : ℝ) = Real.exp 0 := by simp
        _ ≤ Real.exp (u + 1) := Real.exp_le_exp.mpr (by linarith [hu])
    have hb : 1 ≤ Kfac' := hKfac'
    have hc : 1 ≤ Real.exp (Cexp * s) := Real.one_le_exp (mul_nonneg hCexp hs)
    have hprod : W ≤ Real.exp (u + 1) * Kfac' * Real.exp (Cexp * s) := by
      dsimp [W]
      have hmaxle : max (Real.exp (u + 1)) (Kfac' * Real.exp (Cexp * s)) ≤
          Real.exp (u + 1) * (Kfac' * Real.exp (Cexp * s)) := by
        refine max_le ?_ ?_
        · exact le_mul_of_one_le_right (Real.exp_pos _).le
            (le_of_eq_of_le (one_mul (1 : ℝ)).symm
              (mul_le_mul hb hc (by positivity) (by positivity)))
        · exact le_mul_of_one_le_left (mul_nonneg (by positivity) (Real.exp_nonneg _)) ha
      simpa [mul_assoc] using hmaxle
    have hlog := Real.log_le_log (by positivity) hprod
    rw [Real.log_mul (mul_pos (Real.exp_pos _) (by positivity)).ne' (Real.exp_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' (by positivity : (0 : ℝ) < Kfac').ne',
      Real.log_exp, Real.log_exp] at hlog
    linarith
  have hnegLog : -Real.log Rr ≤ |Real.log ε'| +
      ((m : ℝ) + 1) * (Real.log Cball + Real.log W) +
      Real.log (1 + Zlead) := by
    have hlogrz : Real.log rz = Real.log ε' - ((m : ℝ) + 1) * (Real.log Cball + Real.log W) -
        Real.log (1 + Zlead) := by
      dsimp [rz]
      rw [Real.log_div hε'.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_mul (lt_of_lt_of_le zero_lt_one hCball).ne' (by positivity),
        Nat.cast_add, Nat.cast_one]
      ring_nf
    by_cases hsmall : rz ≤ 1
    · have hrEq : Rr = rz := min_eq_right hsmall
      rw [hrEq, hlogrz]
      have habs : -Real.log ε' ≤ |Real.log ε'| := neg_le_abs _
      linarith
    · have hrEq : Rr = 1 := min_eq_left (le_of_not_ge hsmall)
      rw [hrEq, Real.log_one, neg_zero]
      have hC : 0 ≤ Real.log Cball := Real.log_nonneg hCball
      have hWW : 0 ≤ Real.log W := Real.log_nonneg (by linarith [hWpos])
      have hZ : 0 ≤ Real.log (1 + Zlead) := Real.log_nonneg (by linarith)
      have habs : 0 ≤ |Real.log ε'| := abs_nonneg _
      positivity
  have hQ : Real.log (2 * (N + 1) / Rr) ≤ Real.log 2 + Real.log (N + 1) - Real.log Rr := by
    rw [Real.log_div (by positivity) hRr.ne', Real.log_mul (by norm_num) (by positivity)]
  have hjetLog : logPlusNorm (complexIndependentJet w' f x₀) ≤
      Real.log M₁ + cball * s + N * (Real.log 2 + Real.log (N + 1) - Real.log Rr) := by
    have hbound : ‖complexIndependentJet w' f x₀‖ ≤
        M₁ * Real.exp (cball * s) * (2 / δ) ^ w'.length := hcauchy
    have hQpos : 1 ≤ 2 / δ := by
      dsimp [δ]
      have : δ ≤ 1 := by
        dsimp [δ]
        exact div_le_one (by linarith) |>.mpr (by linarith [hRr1])
      exact (one_le_div hδ).mpr (by linarith)
    have hprod1 : 1 ≤ M₁ * Real.exp (cball * s) * (2 / δ) ^ w'.length := by
      have hpow : 1 ≤ (2 / δ) ^ w'.length := one_le_pow₀ hQpos
      have hexp : 1 ≤ Real.exp (cball * s) := Real.one_le_exp (mul_nonneg hcball hs)
      exact le_trans (by norm_num) (mul_le_mul (mul_le_mul hM₁ hexp (by norm_num) (by positivity))
        hpow (by norm_num) (by positivity))
    have hmax : max 1 ‖complexIndependentJet w' f x₀‖ ≤
        M₁ * Real.exp (cball * s) * (2 / δ) ^ w'.length := max_le hprod1 hbound
    unfold logPlusNorm
    have hlog := Real.log_le_log (by positivity) hmax
    rw [Real.log_mul (mul_pos (lt_of_lt_of_le zero_lt_one hM₁) (Real.exp_pos _)).ne'
        (pow_pos (by positivity) _).ne',
      Real.log_mul (lt_of_lt_of_le zero_lt_one hM₁).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_pow] at hlog
    have hδlog : Real.log (2 / δ) = Real.log 2 + Real.log (N + 1) - Real.log Rr := by
      dsimp [δ]
      rw [Real.log_div (by norm_num) hδ.ne', Real.log_div hRr.ne' (by positivity)]
      ring
    rw [hδlog] at hlog
    simpa [N] using hlog
  have hcollect : logPlusNorm (complexIndependentJet w' f x₀) ≤ A₀ + B₀ * s + C₀ * u := by
    have hNlog : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith)
    have hpiece : Real.log 2 + Real.log (N + 1) - Real.log Rr ≤
        Real.log 2 + Real.log (N + 1) + |Real.log ε'| +
          ((m : ℝ) + 1) * (Real.log Cball + Real.log W) + Real.log (1 + Zlead) := by
      linarith [hnegLog]
    have hWterm : ((m : ℝ) + 1) * Real.log W ≤
        ((m : ℝ) + 1) * ((u + 1) + Real.log Kfac' + Cexp * s) :=
      mul_le_mul_of_nonneg_left hlogW (by positivity)
    have hmain := hjetLog.trans (add_le_add_right (mul_le_mul_of_nonneg_left hpiece hN) _)
    have hsplit :
        N * (Real.log 2 + Real.log (N + 1) + |Real.log ε'| +
          ((m : ℝ) + 1) * (Real.log Cball + (u + 1) + Real.log Kfac' + Cexp * s) +
          (Cs * s + KB + 1)) =
        N * (Real.log 2 + Real.log (N + 1) + |Real.log ε'| +
          ((m : ℝ) + 1) * (Real.log Cball + Real.log Kfac' + 1) + KB + 1) +
        N * (((m : ℝ) + 1) * Cexp + Cs) * s +
        N * ((m : ℝ) + 1) * u := by ring
    have hlogZ' : Real.log (1 + Zlead) ≤ Cs * s + KB + 1 := by simpa [Zlead] using hlogZ
    have hstep : Real.log M₁ + cball * s +
        N * (Real.log 2 + Real.log (N + 1) + |Real.log ε'| +
          ((m : ℝ) + 1) * (Real.log Cball + Real.log W) + Real.log (1 + Zlead)) ≤
        Real.log M₁ + cball * s +
        N * (Real.log 2 + Real.log (N + 1) + |Real.log ε'| +
          ((m : ℝ) + 1) * (Real.log Cball + (u + 1) + Real.log Kfac' + Cexp * s) +
          (Cs * s + KB + 1)) := by
      refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hN) _
      have hcoef : ((m : ℝ) + 1) * Real.log W ≤
          ((m : ℝ) + 1) * ((u + 1) + Real.log Kfac' + Cexp * s) := hWterm
      linarith [hlogZ']
    have hbound := hmain.trans hstep
    rw [hsplit] at hbound
    have hN1 : N * Real.log (N + 1) ≤ (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) :=
      mul_le_mul hNle (Real.log_le_log (by positivity) (by linarith)) hNlog (by positivity)
    have hconst : 0 ≤ Real.log 2 + |Real.log ε'| +
        ((m : ℝ) + 1) * (Real.log Cball + Real.log Kfac' + 1) + KB + 1 := by
      have hC : 0 ≤ Real.log Cball := Real.log_nonneg hCball
      have hKf : 0 ≤ Real.log Kfac' := Real.log_nonneg hKfac'
      positivity
    have hNconst : N * (Real.log 2 + |Real.log ε'| +
        ((m : ℝ) + 1) * (Real.log Cball + Real.log Kfac' + 1) + KB + 1) ≤
        (nmax : ℝ) * (Real.log 2 + |Real.log ε'| +
          ((m : ℝ) + 1) * (Real.log Cball + Real.log Kfac' + 1) + KB + 1) :=
      mul_le_mul_of_nonneg_right hNle hconst
    have hNs : N * (((m : ℝ) + 1) * Cexp + Cs) * s ≤
        (nmax : ℝ) * (((m : ℝ) + 1) * Cexp + Cs) * s := by
      have hcoef : 0 ≤ ((m : ℝ) + 1) * Cexp + Cs := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNle hcoef) hs
    have hNu : N * ((m : ℝ) + 1) * u ≤ (nmax : ℝ) * ((m : ℝ) + 1) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNle (by positivity)) (by linarith)
    dsimp [A₀, B₀, C₀]
    nlinarith [hbound, hN1, hNconst, hNs, hNu]
  rw [hrawjet]
  simpa [f, s, u] using hcollect

open scoped Topology

private theorem familyGrowth_leadQuotient {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) :
    (∑ l : Fin m, |F.coefficient (layerLeadNode A) l|) /
        F.coefficient (layerLeadNode A) (familyGrowth_leadSigma A) =
      1 + familyGrowth_leadSlope A := by
  classical
  let σ : Fin m := familyGrowth_leadSigma A
  let ν : Fin m → ℝ := F.coefficient (layerLeadNode A)
  have hpos : 0 < ν σ := (familyGrowth_leadSigma_spec A).2.2.1
  have hzero : ∀ l : Fin m, l < σ → ν l = 0 := (familyGrowth_leadSigma_spec A).2.2.2
  have hne : ν σ ≠ 0 := ne_of_gt hpos
  have habs : |ν σ| = ν σ := abs_of_pos hpos
  have hsplit : |ν σ| + ∑ l ∈ Finset.univ.erase σ, |ν l| = ∑ l : Fin m, |ν l| :=
    Finset.add_sum_erase Finset.univ (fun l : Fin m => |ν l|) (Finset.mem_univ σ)
  have hfilter : ∑ l ∈ Finset.univ.filter (fun l : Fin m => σ < l), |ν l| =
      ∑ l ∈ Finset.univ.erase σ, |ν l| := by
    refine Finset.sum_subset ?_ ?_
    · intro l hl
      have hlt : σ < l := (Finset.mem_filter.mp hl).2
      exact Finset.mem_erase.mpr ⟨ne_of_gt hlt, Finset.mem_univ l⟩
    · intro l hl hnot
      have hne' : l ≠ σ := (Finset.mem_erase.mp hl).1
      have hnotlt : ¬ σ < l := by
        intro hlt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
      have hlt : l < σ := lt_of_le_of_ne (le_of_not_gt hnotlt) hne'
      simp [hzero l hlt]
  have hmul : ∑ l ∈ Finset.univ.filter (fun l : Fin m => σ < l), |ν l| =
      ν σ * familyGrowth_leadSlope A := by
    simpa [σ, ν] using familyGrowth_leadSlope_mul A
  have hsum : ∑ l : Fin m, |ν l| = ν σ * (1 + familyGrowth_leadSlope A) := by
    calc
      ∑ l : Fin m, |ν l| = |ν σ| + ∑ l ∈ Finset.univ.erase σ, |ν l| := hsplit.symm
      _ = ν σ + ∑ l ∈ Finset.univ.filter (fun l : Fin m => σ < l), |ν l| := by
        rw [habs, hfilter]
      _ = ν σ + ν σ * familyGrowth_leadSlope A := by rw [hmul]
      _ = ν σ * (1 + familyGrowth_leadSlope A) := by ring
  calc
    (∑ l : Fin m, |F.coefficient (layerLeadNode A) l|) /
        F.coefficient (layerLeadNode A) (familyGrowth_leadSigma A)
        = (ν σ * (1 + familyGrowth_leadSlope A)) / ν σ := by rw [hsum]
    _ = 1 + familyGrowth_leadSlope A := mul_div_cancel_left₀ _ hne

private theorem familyGrowth_lateConstants_exists (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (j : Fin m) (α : Space j.val)
    (hLead : (layerLeadNode A).val < j.val) (hLate : layerInverseIndex A < j.val) :
    ∃ p : ℝ × ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧
      ∀ (Rq : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b Rq ι)
        (Ev : ∀ i, PacketEvaluation (layerCore X C hC A word) (Tf.test i)),
        L.GrowthDemandRefines Rq →
        ∀ i sign, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
          layerLabelPrefix X C A word sign j α →
          ∀ w' ∈ L.derivatives, ∀ z,
            z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
              (Tf.test i).path.referenceLog j z.re) →
            logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
              p.1 + p.2.1 * (((Tf.test i).geometry.determination sign j).scale j z).re +
                p.2.2 * (Tf.test i).path.referenceLog j z.re := by
  obtain ⟨A₀, B₀, C₀, hA₀, hB₀, hC₀, hbound⟩ :=
    familyGrowth_lateGrowthEstimate X C hC A word L j α hLead hLate
  exact ⟨(A₀, B₀, C₀), hA₀, hB₀, hC₀, hbound⟩

private noncomputable def familyGrowth_lateConstants (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (j : Fin m) (α : Space j.val)
    (hLead : (layerLeadNode A).val < j.val) (hLate : layerInverseIndex A < j.val) :
    ℝ × ℝ × ℝ :=
  Classical.choose (familyGrowth_lateConstants_exists X C hC A word L j α hLead hLate)

private theorem familyGrowth_lateConstants_spec (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (j : Fin m) (α : Space j.val)
    (hLead : (layerLeadNode A).val < j.val) (hLate : layerInverseIndex A < j.val) :
    0 ≤ (familyGrowth_lateConstants X C hC A word L j α hLead hLate).1 ∧
      0 ≤ (familyGrowth_lateConstants X C hC A word L j α hLead hLate).2.1 ∧
      0 ≤ (familyGrowth_lateConstants X C hC A word L j α hLead hLate).2.2 ∧
      ∀ (Rq : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b Rq ι)
        (Ev : ∀ i, PacketEvaluation (layerCore X C hC A word) (Tf.test i)),
        L.GrowthDemandRefines Rq →
        ∀ i sign, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
          layerLabelPrefix X C A word sign j α →
          ∀ w' ∈ L.derivatives, ∀ z,
            z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
              (Tf.test i).path.referenceLog j z.re) →
            logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
              (familyGrowth_lateConstants X C hC A word L j α hLead hLate).1 +
                (familyGrowth_lateConstants X C hC A word L j α hLead hLate).2.1 *
                  (((Tf.test i).geometry.determination sign j).scale j z).re +
                (familyGrowth_lateConstants X C hC A word L j α hLead hLate).2.2 *
                  (Tf.test i).path.referenceLog j z.re :=
  Classical.choose_spec (familyGrowth_lateConstants_exists X C hC A word L j α hLead hLate)

private theorem familyGrowth_weightedConstants_exists (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (j : Fin m) (α : Space j.val)
    (hLead : (layerLeadNode A).val < j.val) (hσle : j.val ≤ layerInverseIndex A) :
    ∃ p : ℝ × ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧
      ∀ (Rq : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b Rq ι)
        (Ev : ∀ i, PacketEvaluation (layerCore X C hC A word) (Tf.test i)),
        L.GrowthDemandRefines Rq →
        ∀ i sign, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
          layerLabelPrefix X C A word sign j α →
          ∀ w' ∈ L.derivatives, ∀ z,
            z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
              (Tf.test i).path.referenceLog j z.re) →
            (∀ l, familyGrowth_leadSigma A < l →
              familyGrowth_leadSlope A *
                (flagScales (layerChartExtension A) ((Tf.test i).input z) l).re ≤
                (flagScales (layerChartExtension A) ((Tf.test i).input z)
                  (familyGrowth_leadSigma A)).re) →
            logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
              p.1 + p.2.1 * (((Tf.test i).geometry.determination sign j).scale j z).re +
                p.2.2 * (Tf.test i).path.referenceLog j z.re := by
  obtain ⟨A₀, B₀, C₀, hA₀, hB₀, hC₀, hbound⟩ :=
    familyGrowth_weightedGrowthEstimate X C hC A word L j α hLead hσle
  exact ⟨(A₀, B₀, C₀), hA₀, hB₀, hC₀, hbound⟩

private noncomputable def familyGrowth_weightedConstants (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (j : Fin m) (α : Space j.val)
    (hLead : (layerLeadNode A).val < j.val) (hσle : j.val ≤ layerInverseIndex A) :
    ℝ × ℝ × ℝ :=
  Classical.choose
    (familyGrowth_weightedConstants_exists X C hC A word L j α hLead hσle)

private theorem familyGrowth_weightedConstants_spec (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (j : Fin m) (α : Space j.val)
    (hLead : (layerLeadNode A).val < j.val) (hσle : j.val ≤ layerInverseIndex A) :
    0 ≤ (familyGrowth_weightedConstants X C hC A word L j α hLead hσle).1 ∧
      0 ≤ (familyGrowth_weightedConstants X C hC A word L j α hLead hσle).2.1 ∧
      0 ≤ (familyGrowth_weightedConstants X C hC A word L j α hLead hσle).2.2 ∧
      ∀ (Rq : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b Rq ι)
        (Ev : ∀ i, PacketEvaluation (layerCore X C hC A word) (Tf.test i)),
        L.GrowthDemandRefines Rq →
        ∀ i sign, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
          layerLabelPrefix X C A word sign j α →
          ∀ w' ∈ L.derivatives, ∀ z,
            z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
              (Tf.test i).path.referenceLog j z.re) →
            (∀ l, familyGrowth_leadSigma A < l →
              familyGrowth_leadSlope A *
                (flagScales (layerChartExtension A) ((Tf.test i).input z) l).re ≤
                (flagScales (layerChartExtension A) ((Tf.test i).input z)
                  (familyGrowth_leadSigma A)).re) →
            logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
              (familyGrowth_weightedConstants X C hC A word L j α hLead hσle).1 +
                (familyGrowth_weightedConstants X C hC A word L j α hLead hσle).2.1 *
                  (((Tf.test i).geometry.determination sign j).scale j z).re +
                (familyGrowth_weightedConstants X C hC A word L j α hLead hσle).2.2 *
                  (Tf.test i).path.referenceLog j z.re :=
  Classical.choose_spec
    (familyGrowth_weightedConstants_exists X C hC A word L j α hLead hσle)

private noncomputable def familyGrowth_prefixData (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (p : Bool × PacketLabel m) : ℝ × ℝ × ℝ :=
  if hidx : p.2.1.val < m then
    if hLead : (layerLeadNode A).val < p.2.1.val then
      if hLate : layerInverseIndex A < p.2.1.val then
        familyGrowth_lateConstants X C hC A word L ⟨p.2.1.val, hidx⟩ p.2.2 hLead hLate
      else
        familyGrowth_weightedConstants X C hC A word L ⟨p.2.1.val, hidx⟩ p.2.2 hLead
          (le_of_not_gt hLate)
    else
      (0, 0, 0)
  else
    (0, 0, 0)

private theorem familyGrowth_prefixData_nonneg (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (p : Bool × PacketLabel m) :
    0 ≤ (familyGrowth_prefixData X C hC A word L p).1 ∧
      0 ≤ (familyGrowth_prefixData X C hC A word L p).2.1 ∧
      0 ≤ (familyGrowth_prefixData X C hC A word L p).2.2 := by
  classical
  unfold familyGrowth_prefixData
  by_cases hidx : p.2.1.val < m
  · let j : Fin m := ⟨p.2.1.val, hidx⟩
    let α : Space j.val := p.2.2
    rw [dif_pos hidx]
    by_cases hLead : (layerLeadNode A).val < j.val
    · rw [dif_pos hLead]
      by_cases hLate : layerInverseIndex A < j.val
      · rw [dif_pos hLate]
        have h := familyGrowth_lateConstants_spec X C hC A word L j α hLead hLate
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      · rw [dif_neg hLate]
        have h := familyGrowth_weightedConstants_spec X C hC A word L j α hLead
          (le_of_not_gt hLate)
        exact ⟨h.1, h.2.1, h.2.2.1⟩
    · rw [dif_neg hLead]
      simp
  · rw [dif_neg hidx]
    simp

private theorem familyGrowth_prefixData_eq_late (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) {sign : Bool} {j : Fin m} {α : Space j.val}
    (hp : layerLabelPrefix X C A word sign j α) (hLate : layerInverseIndex A < j.val) :
    familyGrowth_prefixData X C hC A word L (sign, ⟨j.castSucc, α⟩) =
      familyGrowth_lateConstants X C hC A word L j α hp.2.2 hLate := by
  classical
  let lab : PacketLabel m := ⟨j.castSucc, α⟩
  let p : Bool × PacketLabel m := (sign, lab)
  have hpair : (sign, ⟨j.castSucc, α⟩) = p := rfl
  have hlead : (layerLeadNode A).val < j.val := hp.2.2
  rw [hpair]
  unfold familyGrowth_prefixData
  have hidx : p.2.1.val < m := j.isLt
  have hLeadP : (layerLeadNode A).val < p.2.1.val := hlead
  have hLateP : layerInverseIndex A < p.2.1.val := hLate
  rw [dif_pos hidx, dif_pos hLeadP, dif_pos hLateP]
  rfl

private theorem familyGrowth_prefixData_eq_weighted (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) {sign : Bool} {j : Fin m} {α : Space j.val}
    (hp : layerLabelPrefix X C A word sign j α) (hnot : ¬ layerInverseIndex A < j.val) :
    familyGrowth_prefixData X C hC A word L (sign, ⟨j.castSucc, α⟩) =
      familyGrowth_weightedConstants X C hC A word L j α hp.2.2 (le_of_not_gt hnot) := by
  classical
  let lab : PacketLabel m := ⟨j.castSucc, α⟩
  let p : Bool × PacketLabel m := (sign, lab)
  have hpair : (sign, ⟨j.castSucc, α⟩) = p := rfl
  have hlead : (layerLeadNode A).val < j.val := hp.2.2
  rw [hpair]
  unfold familyGrowth_prefixData
  have hidx : p.2.1.val < m := j.isLt
  have hLeadP : (layerLeadNode A).val < p.2.1.val := hlead
  have hnotP : ¬ layerInverseIndex A < p.2.1.val := hnot
  rw [dif_pos hidx, dif_pos hLeadP, dif_neg hnotP]
  rfl

/-- Label growth of the layer jet on every controlled family with chart background evaluations, at a constant
depending only on the smaller request. Source: `07-regular.tex:528–533,568–600`.
The finite growth constant counts both labels and designated uses, whose
representatives are given on the family's common interval.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,95–109,288–304`. -/
theorem layer_familyLabelGrowth (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
      (Ev : ∀ i, PacketEvaluation ((layerJet X C hC A word).toCore (layerMap_nodes_pos A)) (Tf.test i)),
      (∀ i, ChartBackgroundEvaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (Ev i)) →
      L.GrowthDemandRefines R → PacketMainGrowthCoverage Tf Ev L → PacketLabelGrowth Tf Ev L G := by
  classical
  obtain ⟨Acent, Ccent, hCcent, hcentralGrowth⟩ :=
    familyGrowth_centralGrowthEstimate X C hC A word L
  let prefixA : ℝ := ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (familyGrowth_prefixData X C hC A word L p).1
  let prefixB : ℝ := ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (familyGrowth_prefixData X C hC A word L p).2.1
  let prefixC : ℝ := ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (familyGrowth_prefixData X C hC A word L p).2.2
  have hprefixA : 0 ≤ prefixA := by
    dsimp [prefixA]
    exact Finset.sum_nonneg fun p hp => (familyGrowth_prefixData_nonneg X C hC A word L p).1
  have hprefixB : 0 ≤ prefixB := by
    dsimp [prefixB]
    exact Finset.sum_nonneg fun p hp => (familyGrowth_prefixData_nonneg X C hC A word L p).2.1
  have hprefixC : 0 ≤ prefixC := by
    dsimp [prefixC]
    exact Finset.sum_nonneg fun p hp => (familyGrowth_prefixData_nonneg X C hC A word L p).2.2
  have hprefixA_le (p : Bool × PacketLabel m) (hp : p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L)) :
      (familyGrowth_prefixData X C hC A word L p).1 ≤ prefixA := by
    dsimp [prefixA]
    exact Finset.single_le_sum (f := fun q => (familyGrowth_prefixData X C hC A word L q).1)
      (fun q hq => (familyGrowth_prefixData_nonneg X C hC A word L q).1) hp
  have hprefixB_le (p : Bool × PacketLabel m) (hp : p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L)) :
      (familyGrowth_prefixData X C hC A word L p).2.1 ≤ prefixB := by
    dsimp [prefixB]
    exact Finset.single_le_sum (f := fun q => (familyGrowth_prefixData X C hC A word L q).2.1)
      (fun q hq => (familyGrowth_prefixData_nonneg X C hC A word L q).2.1) hp
  have hprefixC_le (p : Bool × PacketLabel m) (hp : p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L)) :
      (familyGrowth_prefixData X C hC A word L p).2.2 ≤ prefixC := by
    dsimp [prefixC]
    exact Finset.single_le_sum (f := fun q => (familyGrowth_prefixData X C hC A word L q).2.2)
      (fun q hq => (familyGrowth_prefixData_nonneg X C hC A word L q).2.2) hp
  have hballBase : Metric.ball (fun j => (b j : ℂ)) (2 * layerChartRadius A) ⊆
      (layerBaseExtension D).domain := by
    intro z hz
    have hle : 2 * layerChartRadius A ≤ 4 * layerChartRadius A := by
      nlinarith [layerChartRadius_pos A]
    have hz2 : z ∈ Metric.ball (complexify b) (2 * layerChartRadius A) := by
      rwa [show (fun j => (b j : ℂ)) = complexify b from rfl] at hz
    exact (ball_layerChartRadius A (Metric.ball_subset_ball hle hz2)).1.1
  obtain ⟨Mbg, hMbg⟩ := exists_background_jets_bound (layerBaseExtension D)
    (layerChartRadius_pos A) hballBase L.derivatives
  let Mbg₁ : ℝ := max 1 Mbg
  have hMbg₁ : 1 ≤ Mbg₁ := le_max_left _ _
  let Abg : ℝ := Real.log Mbg₁
  have hAbg : 0 ≤ Abg := by
    dsimp [Abg]
    exact Real.log_nonneg hMbg₁
  let Aall : ℝ := |Acent| + prefixA + Abg
  let Call : ℝ := Ccent + prefixC
  let Ball : ℝ := prefixB
  have hAall : 0 ≤ Aall := by dsimp [Aall]; positivity
  have hCall : 0 ≤ Call := by dsimp [Call]; positivity
  have hBall : 0 ≤ Ball := by dsimp [Ball]; exact hprefixB
  let Kabs : ℝ := |Aall| + |Call|
  let g : ℝ := Ball + Kabs
  have hKabs : 0 ≤ Kabs := by dsimp [Kabs]; positivity
  have hg : 0 ≤ g := by dsimp [g]; positivity
  refine ⟨g, hg, ?_⟩
  intro Rq ι Tf Ev hEv hL covered
  obtain ⟨T₀, hT₀, hAbsorb⟩ :=
    familyGrowth_log_absorb Aall Call Tf.commonBound Tf.commonBound_positive
  let last : Fin m := ⟨m - 1, by have hm := layerMap_nodes_pos A; omega⟩
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1
    (Tf.geometry_error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨Hη, hHηcmp, hHηdom⟩ :=
    chart_ratio_dominance_belowSide (C := D) (familyGrowth_leadSigma A)
      (familyGrowth_leadSlope A) (familyGrowth_leadSlope_nonneg A) Tf.geometry_error
  have hKdWeight (i : ι) :
      familyGrowth_leadSlope A ≤ (Tf.test i).geometry.sideWeight := by
    have hpos := (familyGrowth_leadSigma_spec A).2.2.1
    have hzero := (familyGrowth_leadSigma_spec A).2.2.2
    have hdom := (Tf.test i).geometry.dependency_dominance (layerLeadNode A)
      (familyGrowth_leadSigma A) hpos hzero
    have hquot := familyGrowth_leadQuotient A
    have h3 : 3 + familyGrowth_leadSlope A ≤ (Tf.test i).geometry.sideWeight := by
      calc
        3 + familyGrowth_leadSlope A = 2 + (1 + familyGrowth_leadSlope A) := by ring
        _ = 2 + (∑ l : Fin m, |F.coefficient (layerLeadNode A) l|) /
              F.coefficient (layerLeadNode A) (familyGrowth_leadSigma A) := by
            rw [← hquot]
        _ ≤ (Tf.test i).geometry.sideWeight := hdom
    linarith
  let H : RateThreshold m := ⟨
    (((List.finRange m).map (fun j => (.logarithm j, T₀)) ++
        [(.logarithm last, Real.exp U)]) ++ allGapComparisons m 0) ++ Hη.comparisons⟩
  have hHexpressions : ∀ e ∈ H.comparisons,
      ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with hbase | hη
    · rcases List.mem_append.mp hbase with hleft | hgap
      · rcases List.mem_append.mp hleft with hlogs | hlast
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hlogs
          obtain ⟨t, ht, hte⟩ := Tf.logarithm_comparisons j
          exact ⟨t, ht, hte.symm⟩
        · simp only [List.mem_singleton] at hlast
          subst e
          obtain ⟨t, ht, hte⟩ := Tf.logarithm_comparisons last
          exact ⟨t, ht, hte.symm⟩
      · obtain ⟨j, l, hjl, heq⟩ := mem_allGapComparisons.mp hgap
        subst e
        obtain ⟨t, ht, hte⟩ := Tf.gap_comparisons j l hjl
        exact ⟨t, ht, hte.symm⟩
    · rcases hHηcmp e hη with ⟨j, hj⟩ | ⟨a, b', hab, heq⟩
      · obtain ⟨t, ht, hte⟩ := Tf.logarithm_comparisons j
        exact ⟨t, ht, hj.trans hte.symm⟩
      · obtain ⟨t, ht, hte⟩ := Tf.gap_comparisons a b' hab
        exact ⟨t, ht, heq.trans hte.symm⟩
  have hlogMem (j : Fin m) : (.logarithm j, T₀) ∈ H.comparisons := by
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hlastMem : (.logarithm last, Real.exp U) ∈ H.comparisons := by
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hgapMem {j l : Fin m} (hjl : j < l) :
      (gapExpression j l, 0) ∈ H.comparisons := by
    apply List.mem_append_left
    apply List.mem_append_right
    exact mem_allGapComparisons.mpr ⟨j, l, hjl, rfl⟩
  have hreadyFacts (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((Tf.test i).geometry.room sign j).belowSide)
      (hready : H.Ready (Tf.test i).path z.re) :
      T₀ ≤ (Tf.test i).path.referenceLog j z.re ∧
      (Tf.test i).geometry.error.value z.re ≤ 1 ∧
      ∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
        (Tf.test i).path.referenceLog j z.re := by
    let T' := Tf.test i
    have hLj : T₀ ≤ T'.path.referenceLog j z.re :=
      hready (.logarithm j, T₀) (hlogMem j)
    have hroom : z ∈ (T'.geometry.room sign j).domain :=
      BandRoom.belowSide_subset_domain _ hz
    have hroomData : (T'.geometry.room sign j).start < z.re ∧
        (T'.geometry.room sign j).lower z.re < signedHeight sign z ∧
        signedHeight sign z < (T'.geometry.room sign j).upper z.re := by
      simpa [BandRoom.domain] using hroom
    have hlastEq : T'.path.smallestNode = last := by
      apply Fin.ext
      have hs := T'.path.smallest_last
      simp [last]
      omega
    have hlast : Real.exp U ≤ T'.path.referenceLog last z.re :=
      hready (.logarithm last, Real.exp U) hlastMem
    have hpathStart : T'.path.start < z.re := by
      have hstart := hroomData.1
      rw [T'.geometry.common_start] at hstart
      exact lt_of_le_of_lt T'.geometry.path_start hstart
    have hzU : U ≤ z.re := by
      rw [← hlastEq, T'.path.smallest_log z.re hpathStart, Real.exp_le_exp] at hlast
      exact hlast
    have herr : T'.geometry.error.value z.re ≤ 1 :=
      (Tf.geometry_error_bound i z.re (T'.cut_le_re_of_mem_room hroom)).trans (hU z.re hzU).le
    have hgap : ∀ l, j ≤ l → T'.path.referenceLog l z.re ≤ T'.path.referenceLog j z.re := by
      intro l hjl
      by_cases heq : j = l
      · subst l
        rfl
      · have hjl' : j < l := lt_of_le_of_ne hjl heq
        have h := hready (gapExpression j l, 0) (hgapMem hjl')
        change 0 ≤ (gapExpression j l).eval T'.path z.re at h
        simp [gapExpression, RateExpression.eval] at h
        linarith
    exact ⟨hLj, herr, hgap⟩
  have hScaleAt (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((Tf.test i).geometry.room sign j).belowSide)
      (hready : H.Ready (Tf.test i).path z.re) :
      0 ≤ (((Tf.test i).geometry.determination sign j).scale j z).re := by
    obtain ⟨_, herr, hgap⟩ := hreadyFacts i sign j z hz hready
    have hsc := familyGrowth_scaleBounds X C hC A word Tf Ev i sign j z hz herr hgap j le_rfl
    exact le_trans hsc.2.2 (le_trans (le_abs_self _) hsc.2.1)
  have hAbsorbAt (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((Tf.test i).geometry.room sign j).belowSide)
      (hready : H.Ready (Tf.test i).path z.re) :
      Aall + Call * (Tf.test i).path.referenceLog j z.re ≤
        Kabs * (((Tf.test i).geometry.determination sign j).scale j z).re := by
    obtain ⟨hLj, _, _⟩ := hreadyFacts i sign j z hz hready
    have hbuffer := familyGrowth_inwardFloor Tf i sign j z hz
    have hAbs := hAbsorb ((Tf.test i).path.referenceLog j z.re)
      (Real.exp ((Tf.test i).path.referenceLog j z.re) /
        (Tf.commonBound * Real.rpow ((Tf.test i).path.referenceLog j z.re)
          ((Tf.test i).geometry.sidePower + 1)))
      (Tf.test i).geometry.sidePower hLj (Tf.test i).geometry.sidePower_upper le_rfl
    calc
      _ ≤ (|Aall| + |Call|) *
          (Real.exp ((Tf.test i).path.referenceLog j z.re) /
            (Tf.commonBound * Real.rpow ((Tf.test i).path.referenceLog j z.re)
              ((Tf.test i).geometry.sidePower + 1))) := hAbs
      _ = Kabs * (Real.exp ((Tf.test i).path.referenceLog j z.re) /
          (Tf.commonBound * Real.rpow ((Tf.test i).path.referenceLog j z.re)
            ((Tf.test i).geometry.sidePower + 1))) := rfl
      _ ≤ Kabs * (((Tf.test i).geometry.determination sign j).scale j z).re :=
        mul_le_mul_of_nonneg_left hbuffer hKabs
  have hTotalAffine (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((Tf.test i).geometry.room sign j).belowSide)
      (hready : H.Ready (Tf.test i).path z.re) :
      Aall + Call * (Tf.test i).path.referenceLog j z.re +
          Ball * (((Tf.test i).geometry.determination sign j).scale j z).re ≤
        g * (((Tf.test i).geometry.determination sign j).scale j z).re := by
    have hAbs := hAbsorbAt i sign j z hz hready
    calc
      _ ≤ Kabs * (((Tf.test i).geometry.determination sign j).scale j z).re +
            Ball * (((Tf.test i).geometry.determination sign j).scale j z).re :=
          add_le_add hAbs le_rfl
      _ = g * (((Tf.test i).geometry.determination sign j).scale j z).re := by
        dsimp [g, Ball]
        ring
  have hrawBelow : ∀ i sign (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
      ∀ w' ∈ L.derivatives, ∀ z, z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
      H.Ready (Tf.test i).path z.re →
      logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet w' z) ≤
        g * (((Tf.test i).geometry.determination sign j).scale j z).re := by
    intro i sign j α hlabel w' hw z hz sampleMem hready
    obtain ⟨hLj, herr, hgap⟩ := hreadyFacts i sign j z hz hready
    have hscaleNonneg := hScaleAt i sign j z hz hready
    have hbelowDom : z ∈ ((Tf.test i).geometry.room sign j).domain :=
      BandRoom.belowSide_subset_domain _ hz
    rcases layerLabel_cover X C A word sign j α with hcentral | hprefix | habsent
    · have hcentralLog := hcentralGrowth Rq ι Tf Ev hL i sign j α
        hlabel hcentral w' hw z hz sampleMem herr hgap
      have hcentralAffine : Acent + Ccent * (Tf.test i).path.referenceLog j z.re ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re := by
        have hCle : Ccent ≤ Call := by dsimp [Call]; linarith [hprefixC]
        have huNonneg : 0 ≤ (Tf.test i).path.referenceLog j z.re :=
          le_trans (le_trans zero_le_one hT₀) hLj
        have hCterm := mul_le_mul_of_nonneg_right hCle huNonneg
        dsimp [Aall]
        linarith [le_abs_self Acent, hCterm, hprefixA, hAbg]
      have hstrong : logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet w' z) ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re :=
        hcentralLog.trans hcentralAffine
      have hweak : logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet w' z) ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re +
            Ball * (((Tf.test i).geometry.determination sign j).scale j z).re :=
        hstrong.trans (le_add_of_nonneg_right (mul_nonneg hBall hscaleNonneg))
      exact hweak.trans (hTotalAffine i sign j z hz hready)
    · by_cases hLate : layerInverseIndex A < j.val
      · let p : Bool × PacketLabel m := (sign, ⟨j.castSucc, α⟩)
        have hdataEq : familyGrowth_prefixData X C hC A word L p =
            familyGrowth_lateConstants X C hC A word L j α hprefix.2.2 hLate := by
          simpa [p] using familyGrowth_prefixData_eq_late X C hC A word L hprefix hLate
        have hprefBound := (familyGrowth_lateConstants_spec X C hC A word L j α
          hprefix.2.2 hLate).2.2.2 Rq ι Tf Ev hL i sign hlabel hprefix w' hw z hz sampleMem herr hgap
        rw [← hdataEq] at hprefBound
        have hpreA := hprefixA_le p hlabel
        have hpreB := hprefixB_le p hlabel
        have hpreC := hprefixC_le p hlabel
        have huNonneg : 0 ≤ (Tf.test i).path.referenceLog j z.re := by linarith
        have hpreAffine : (familyGrowth_prefixData X C hC A word L p).1 +
            (familyGrowth_prefixData X C hC A word L p).2.1 *
              (((Tf.test i).geometry.determination sign j).scale j z).re +
            (familyGrowth_prefixData X C hC A word L p).2.2 *
              (Tf.test i).path.referenceLog j z.re ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re +
            Ball * (((Tf.test i).geometry.determination sign j).scale j z).re := by
          have hBterm := mul_le_mul_of_nonneg_right hpreB hscaleNonneg
          have hCterm := mul_le_mul_of_nonneg_right hpreC huNonneg
          dsimp [Aall, Call, Ball]
          nlinarith [abs_nonneg Acent, hpreA, hpreB, hpreC, hBterm, hCterm,
            hprefixA, hprefixB, hprefixC, hAbg, hCcent]
        exact hprefBound.trans (hpreAffine.trans (hTotalAffine i sign j z hz hready))
      · let p : Bool × PacketLabel m := (sign, ⟨j.castSucc, α⟩)
        have hσle : j.val ≤ layerInverseIndex A := le_of_not_gt hLate
        have hjpos : 0 < j.val := by
          have hne := hprefix.1
          omega
        have hjle : j ≤ familyGrowth_leadSigma A := by
          apply Fin.le_def.mpr
          simpa [(familyGrowth_leadSigma_spec A).1] using hσle
        have hreadyη : Hη.Ready (Tf.test i).path z.re :=
          fun e he => hready e (List.mem_append_right _ he)
        have hdomAt : ∀ l, familyGrowth_leadSigma A < l →
            familyGrowth_leadSlope A *
              (flagScales (layerChartExtension A) ((Tf.test i).input z) l).re ≤
              (flagScales (layerChartExtension A) ((Tf.test i).input z)
                (familyGrowth_leadSigma A)).re :=
          hHηdom (layerChartExtension A) (Tf.test i).errorFromStart
            (chartBackground_of_evaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
              (T := Tf.test i) (Ev i))
            (hKdWeight i) (Tf.errorFromStart_error_le i) sign j z hjle hjpos hz hreadyη
        have hdataEq : familyGrowth_prefixData X C hC A word L p =
            familyGrowth_weightedConstants X C hC A word L j α hprefix.2.2
              (le_of_not_gt hLate) := by
          simpa [p] using familyGrowth_prefixData_eq_weighted X C hC A word L hprefix hLate
        have hprefBound := (familyGrowth_weightedConstants_spec X C hC A word L j α
          hprefix.2.2 (le_of_not_gt hLate)).2.2.2 Rq ι Tf Ev hL i sign hlabel hprefix
          w' hw z hz sampleMem herr hgap hdomAt
        rw [← hdataEq] at hprefBound
        have hpreA := hprefixA_le p hlabel
        have hpreB := hprefixB_le p hlabel
        have hpreC := hprefixC_le p hlabel
        have huNonneg : 0 ≤ (Tf.test i).path.referenceLog j z.re := by linarith
        have hpreAffine : (familyGrowth_prefixData X C hC A word L p).1 +
            (familyGrowth_prefixData X C hC A word L p).2.1 *
              (((Tf.test i).geometry.determination sign j).scale j z).re +
            (familyGrowth_prefixData X C hC A word L p).2.2 *
              (Tf.test i).path.referenceLog j z.re ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re +
            Ball * (((Tf.test i).geometry.determination sign j).scale j z).re := by
          have hBterm := mul_le_mul_of_nonneg_right hpreB hscaleNonneg
          have hCterm := mul_le_mul_of_nonneg_right hpreC huNonneg
          dsimp [Aall, Call, Ball]
          nlinarith [abs_nonneg Acent, hpreA, hpreB, hpreC, hBterm, hCterm,
            hprefixA, hprefixB, hprefixC, hAbg, hCcent]
        exact hprefBound.trans (hpreAffine.trans (hTotalAffine i sign j z hz hready))
    · have hzero := familyGrowth_absentRawJet_zero X C hC A word (Ev i) sampleMem habsent
        hbelowDom w'
      rw [hzero]
      simp only [logPlusNorm, norm_zero, max_eq_left (zero_le_one), Real.log_one]
      exact mul_nonneg hg hscaleNonneg
  have hbackgroundBelow : ∀ i sign (j : Fin m) (α : Space j.val) l,
      RequestedBackgroundLabel L sign j α l →
      ∀ w' ∈ L.derivatives, ∀ z,
        z ∈ ((Tf.test i).geometry.room sign j).belowSide →
        H.Ready (Tf.test i).path z.re →
        logPlusNorm (((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w' z) ≤
          g * (((Tf.test i).geometry.determination sign j).scale j z).re := by
    intro i sign j α l hreq w' hw z hz hready
    obtain ⟨hLj, _, _⟩ := hreadyFacts i sign j z hz hready
    have hscaleNonneg := hScaleAt i sign j z hz hready
    have hbelowDom : z ∈ ((Tf.test i).geometry.room sign j).domain :=
      BandRoom.belowSide_subset_domain _ hz
    have hpre : z ∈ chartPreimage (Tf.test i) (layerChartExtension A).domain :=
      (hEv i).1 sign j hbelowDom
    have hbgNorm := familyGrowth_backgroundJetBound X C hC A word (Ev i) (hEv i) l sign
      ⟨j.castSucc, α⟩ w' z hpre Mbg (fun x hx => hMbg l w' hw x hx)
    have hbgLog : logPlusNorm (((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w' z) ≤ Abg := by
      have hmax : max 1 ‖((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w' z‖ ≤ Mbg₁ :=
        max_le hMbg₁ hbgNorm
      unfold logPlusNorm Abg
      exact Real.log_le_log (by positivity) hmax
    have huNonneg : 0 ≤ (Tf.test i).path.referenceLog j z.re := by linarith [hLj, hT₀]
    have hbgAffine : Abg ≤ Aall + Call * (Tf.test i).path.referenceLog j z.re := by
      dsimp [Aall, Call]
      have hCterm : 0 ≤ Call * (Tf.test i).path.referenceLog j z.re :=
        mul_nonneg hCall huNonneg
      linarith [hAbg, abs_nonneg Acent, hprefixA]
    have hbgWeak : logPlusNorm (((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w' z) ≤
        Aall + Call * (Tf.test i).path.referenceLog j z.re +
          Ball * (((Tf.test i).geometry.determination sign j).scale j z).re :=
      (hbgLog.trans hbgAffine).trans
        (le_add_of_nonneg_right (mul_nonneg hBall hscaleNonneg))
    exact hbgWeak.trans (hTotalAffine i sign j z hz hready)
  obtain ⟨U, hU, ready, sampleDomain⟩ := covered.growthWindow H hHexpressions
  refine ⟨U, hU, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i sign j α w' hw z hz
    have hlabel := Hilbert16.OwningSymbols.mem_tailGrowthLabels hz.2.requestedMainLabel
    have sampleMem := sampleDomain ⟨w', hw⟩ i sign j α z hz
    have hbelow := hrawBelow i sign j α hlabel w' hw z hz.1.1 sampleMem (ready i _ hz.1.2)
    exact hbelow.trans (le_add_of_nonneg_right
      (mul_nonneg hg (familyGrowth_enteringExceptional_nonneg (Tf.test i).path j)))
  · intro i sign j α w' hw z hz demand
    have hlabel := Hilbert16.OwningSymbols.mem_tailGrowthLabels demand.requestedMainLabel
    have sampleMem := sampleDomain ⟨w', hw⟩ i sign j α z
      ⟨⟨BandRoom.fringe_subset_belowSide _ hz.1, hz.2⟩, demand⟩
    have hbelow := hrawBelow i sign j α hlabel w' hw z
      (BandRoom.fringe_subset_belowSide _ hz.1) sampleMem (ready i _ hz.2)
    exact hbelow
  · intro i sign j α l hreq w' hw z hz hwindow _
    have hready := ready i _ hwindow
    have hbelow := hbackgroundBelow i sign j α l hreq w' hw z hz hready
    exact hbelow.trans (le_add_of_nonneg_right
      (mul_nonneg hg (familyGrowth_enteringExceptional_nonneg (Tf.test i).path j)))
  · intro i sign j α l hreq w' hw z hz hwindow _
    have hready := ready i _ hwindow
    exact hbackgroundBelow i sign j α l hreq w' hw z
      (BandRoom.fringe_subset_belowSide _ hz) hready

end Hilbert16.OneRateLayers
