import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.ClockMotion
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.EventuallyRealClockValues
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FamilyScaleBounds
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.LeadingMotionBall
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
/-! # Uniform real expansion data on leading-fringe balls -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Explicit polynomial balls about the original leading fringes retain the extraction and
ordinary domains, bounded full-clock motion, inner real detuning and all real expansion data. -/
theorem leading_real_clock_ball (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R).working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R).working.transitions)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = mixedLeadNode A) (hpre : t.prefixValues = 0) (L₀ : ℝ) :
    ∃ C₀ ε₀ : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        H.Ready (T.test i).path z.re →
        ∀ x ∈ Metric.ball ((T.test i).input z)
          (ε₀ / (C₀ * Real.exp ((T.test i).path.referenceLog t.band z.re + 1)) ^ (m + 1)),
          complexOrdinaryPart x ∈ X.boxRoom ∧
          (∀ c ∈ ((X.plan array R).truncation t ht).terms, ∀ hν : 0 ≤ c / mixedLeadCoeff A,
            ∀ j : ℕ, x ∈ (X.pres (c / mixedLeadCoeff A) hν).extractDomain j) ∧
          (∀ ν (hν : 0 ≤ ν), ν ∈ X.chargeSet → ν < (max 0 t.budget + 1) / mixedLeadCoeff A →
            ∀ j : ℕ, x ∈ (X.pres ν hν).extractDomain j) ∧
          ‖(X.data.point x).1.1 - (X.data.point ((T.test i).input z)).1.1‖ ≤ clockMotionMass A 0 ∧
          ‖((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1) -
            ((X.data.point ((T.test i).input z)).1.2 -
              (c₀ : ℂ) * (X.data.point ((T.test i).input z)).1.1)‖ ≤ detuningMotionMass A c₀ ∧
          |((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1).re| <
            X.passage.ratioRadius * ((X.data.point x).1.1).re ∧
          L₀ ≤ ((X.data.point x).1.1).re ∧
          mixedLeadCoeff A / 2 * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re ≤
            ((X.data.point x).1.1).re ∧
          |((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1).re| ≤
            X.detuningRadius t * ((X.data.point x).1.1).re ∧
          (t.budget + 1 / 2) * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re ≤
            ((max 0 t.budget + 1) / mixedLeadCoeff A - 1 / (8 * mixedLeadCoeff A)) *
              ((X.data.point x).1.1).re := by
  obtain ⟨C₀, ε₀, hC₀, hε₀, hε1, Hm, hHmc, hHm⟩ :=
    leading_motion_extraction_ball X array R T seed E' hE t ht hpres hj hpre
  obtain ⟨Hr, hHrc, hHr⟩ := eventually_real_clock_values X array R T E' t ht hj
    (clockMotionMass A 0) (detuningMotionMass A c₀) L₀
  obtain ⟨Hs, hHsc, hHs⟩ := eventually_family_scale_bounds T X.nodes_pos 0
  let H : RateThreshold m := ⟨Hm.comparisons ++ (Hr.comparisons ++ Hs.comparisons)⟩
  refine ⟨C₀, ε₀, hC₀, hε₀, hε1, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHmc e he
    · rcases List.mem_append.mp he with he | he
      · exact hHrc e he
      · exact hHsc e he
  intro i z hz hready x hx
  have hreadyM : Hm.Ready (T.test i).path z.re :=
    fun e he => hready e (List.mem_append_left _ he)
  have hreadyR : Hr.Ready (T.test i).path z.re :=
    fun e he => hready e (List.mem_append_right _ (List.mem_append_left _ he))
  have hreadyS : Hs.Ready (T.test i).path z.re :=
    fun e he => hready e (List.mem_append_right _ (List.mem_append_right _ he))
  have hscale := hHs i t.sign t.band z hz.1 hreadyS
  have hW : 1 ≤ Real.exp ((T.test i).path.referenceLog t.band z.re + 1) := by
    have hL := (T.test i).geometry.reference_positive t.sign t.band t.band z.re hz.1.1
    have h := Real.exp_le_exp.mpr
      (show 0 ≤ (T.test i).path.referenceLog t.band z.re + 1 by linarith)
    simpa only [Real.exp_zero] using h
  have hbg := chartBackground_of_evaluation (X.jet array) X.nodes_pos (E' i) t.sign t.band z hz.1
  have hZ : ∀ l, mixedLeadNode A ≤ l → ‖flagScales X.extension ((T.test i).input z) l‖ ≤
      Real.exp ((T.test i).path.referenceLog t.band z.re + 1) := by
    intro l hl
    rw [flagScales_input_eq_scale X.extension (T.test i) hz.1 hbg l]
    exact hscale.2.1 l (by simpa only [hj] using hl)
  obtain ⟨hbox, hchild, hroot, hL, hH, hinner⟩ := hHm i z hz hreadyM
    (Real.exp ((T.test i).path.referenceLog t.band z.re + 1)) hW hZ x hx
  exact ⟨hbox, hchild, hroot, hL, hH, hinner, hHr i z hz hreadyR x hL hH⟩

end Hilbert16.MixedLayers.ChargeLeadTransition
