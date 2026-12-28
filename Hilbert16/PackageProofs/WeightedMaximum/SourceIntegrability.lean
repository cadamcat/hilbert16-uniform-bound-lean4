import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.WeightedMaximum.DefectCalculus
import Hilbert16.PackageProofs.WeightedMaximum.DomainArea
import Hilbert16.PackageProofs.WeightedMaximum.SourceBounds
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
import Hilbert16.PackageProofs.WeightedMaximum.WeightedDefect
/-!
# Integrability of the actual weighted source

On a cut with nonnegative damping scale, the finite source height bounds
the actual defect. The common angular area supplies its integral bound
without further source readiness or a change of the original left column.
Source: 03-separation.tex:337–377,823–853.
-/

noncomputable section

namespace Hilbert16.PackageProofs.WeightedMaximum

open Set Filter MeasureTheory Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Nonnegative scale damping can be dropped from the exact whole-plane
source amplitude, with zero extension retained off the same cut. -/
theorem norm_weightedSource_le_height (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (ratios : CoupledSourceRatios G B)
    (i : ι) (left H D : ℝ) (hH : 0 < H) (hD : 0 ≤ D)
    (hbarrier : DifferentiableOn ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}))
    (hwin : (A.test i).workingAnchor - R.backstep ≤ left)
    (hscale : ∀ z ∈ B.domain i ∩ {w : ℂ | left < w.re}, 0 ≤ (B.scale i p z).re)
    (z : ℂ) :
    ‖weightedSource B i left H D z‖ ≤
      ((G.sourceCount : ℝ) * G.commonBound) *
        Real.exp (sSup (sourceHeightSet B i left H G.sourcePrecision)) := by
  classical
  let M := ((G.sourceCount : ℝ) * G.commonBound) *
    Real.exp (sSup (sourceHeightSet B i left H G.sourcePrecision))
  have hM : 0 ≤ M := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) G.commonBound_positive.le) (Real.exp_nonneg _)
  by_cases hz : z ∈ B.domain i ∩ {w : ℂ | left < w.re}
  · have hbound := norm_weightedSource_le_height_with_damping Q B ratios i left H D hH hbarrier hwin z
    have hexp : Real.exp (-D * (B.scale i p z).re) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hD (hscale z hz)])
    exact hbound.trans ((mul_le_mul_of_nonneg_left hexp hM).trans_eq (mul_one M))
  · rw [weightedSource, indicator_of_notMem hz, norm_zero]
    exact hM

/-- The common finite angular area gives actual source integrability and
one integral estimate before all members, weights, and damping coefficients. -/
theorem integrable_weightedSource_of_finite_area (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (ratios : CoupledSourceRatios G B)
    (i : ι) (left H D : ℝ) (hH : 0 < H) (hD : 0 ≤ D)
    (hbarrier : DifferentiableOn ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}))
    (hwin : (A.test i).workingAnchor - R.backstep ≤ left)
    (hscale : ∀ z ∈ B.domain i ∩ {w : ℂ | left < w.re}, 0 ≤ (B.scale i p z).re) :
    Integrable (weightedSource B i left H D) ∧
      (∫ z : ℂ, ‖weightedSource B i left H D z‖) ≤
        (4 * A.commonBound) * ((G.sourceCount : ℝ) * G.commonBound) *
          Real.exp (sSup (sourceHeightSet B i left H G.sourcePrecision)) := by
  classical
  let U := B.domain i ∩ {w : ℂ | left < w.re}
  let M := ((G.sourceCount : ℝ) * G.commonBound) *
    Real.exp (sSup (sourceHeightSet B i left H G.sourcePrecision))
  have hM : 0 ≤ M :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) G.commonBound_positive.le) (Real.exp_pos _).le
  have hU : MeasurableSet U :=
    ((B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)).measurableSet
  have hmajor : Integrable (U.indicator (fun _ : ℂ => M)) :=
    (integrableOn_const (C := M) (volume_proxy_cut_lt_top B i left).ne).integrable_indicator hU
  have hbound : ∀ z : ℂ, ‖weightedSource B i left H D z‖ ≤
      U.indicator (fun _ : ℂ => M) z := by
    intro z
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz]
      exact norm_weightedSource_le_height Q B ratios i left H D hH hD hbarrier hwin hscale z
    · have hnot : z ∉ B.domain i ∩ {w : ℂ | left < w.re} := hz
      rw [weightedSource, indicator_of_notMem hnot, indicator_of_notMem hz, norm_zero]
  have hint : Integrable (weightedSource B i left H D) :=
    hmajor.mono' (aestronglyMeasurable_weightedSource_on_cut B i left H D hbarrier hwin)
      (Eventually.of_forall hbound)
  have harea : (volume U).toReal ≤ 4 * A.commonBound := by
    have hvolume : volume U ≤ ENNReal.ofReal (4 * A.commonBound) :=
      (measure_mono inter_subset_left).trans (volume_proxy_domain_le B i)
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvolume
    rw [ENNReal.toReal_ofReal (show 0 ≤ 4 * A.commonBound from
      mul_nonneg (by norm_num) A.commonBound_positive.le)] at h
    exact h
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ z : ℂ, U.indicator (fun _ : ℂ => M) z :=
      integral_mono_ae hint.norm hmajor (Eventually.of_forall hbound)
    _ = M * (volume U).toReal := by
      rw [integral_indicator hU, setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
    _ ≤ M * (4 * A.commonBound) := mul_le_mul_of_nonneg_left harea hM
    _ = _ := by dsimp only [M]; ring

end Hilbert16.PackageProofs.WeightedMaximum
