import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.WeightedMaximum.CauchyContinuity
import Hilbert16.PackageProofs.WeightedMaximum.FiniteAreaCorrection
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
import Hilbert16.PackageProofs.WeightedMaximum.SourceIntegrability
import Hilbert16.PackageProofs.WeightedMaximum.WeightedDefect
import Hilbert16.Separation.Cauchy
/-!
# Continuity on the same fixed cut

The actual bounded integrable source has a continuous area correction.
The original barrier regularity then gives closure continuity of both
the weighted value and its holomorphic correction on the unchanged cut.
Source: 03-separation.tex:337–377,823–886.
-/

noncomputable section

namespace Hilbert16.PackageProofs.WeightedMaximum

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Original barrier regularity gives continuity of the actual weighted
value on the closure of the same cut. -/
theorem continuousOn_weightedValue_cut_closure (B : CoupledProxyFamily G)
    (i : ι) (left H D : ℝ)
    (hbarrier : DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}))
    (hwin : (A.test i).workingAnchor - R.backstep ≤ left)
    (hready : ∀ u, left ≤ u → B.far.threshold.Ready (A.test i).path u) :
    ContinuousOn (weightedValue B i H D) (closure (B.domain i ∩ {w : ℂ | left < w.re})) := by
  have hscale : ContinuousOn (B.scale i p) (closure (B.domain i ∩ {w : ℂ | left < w.re})) :=
    (B.scale_holomorphic i p le_rfl).continuousOn.mono (closure_mono inter_subset_left)
  exact ((B.value_continuous i).mono (B.cut_closure_window i hwin hready)).mul
    (Complex.continuous_exp.comp_continuousOn
      ((hbarrier.2.const_mul (H : ℂ)).sub (hscale.const_mul (D : ℂ))))

/-- The actual correction is continuous on the entire plane. Its source
is the same zero extension used in the weighted norm and integral bounds. -/
theorem continuous_weightedCorrection (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (ratios : CoupledSourceRatios G B)
    (i : ι) (left H D : ℝ) (hH : 0 < H) (hD : 0 ≤ D)
    (hbarrier : DifferentiableOn ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}))
    (hwin : (A.test i).workingAnchor - R.backstep ≤ left)
    (hscale : ∀ z ∈ B.domain i ∩ {w : ℂ | left < w.re}, 0 ≤ (B.scale i p z).re) :
    Continuous (fun z => (Complex.I / 2) * areaCauchyTransform (weightedSource B i left H D) z) := by
  let M := ((G.sourceCount : ℝ) * G.commonBound) *
    Real.exp (sSup (sourceHeightSet B i left H G.sourcePrecision))
  have hM : 0 ≤ M :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) G.commonBound_positive.le) (Real.exp_nonneg _)
  have hint := (integrable_weightedSource_of_finite_area Q B ratios i left H D hH hD
    hbarrier hwin hscale).1
  have hbound : ∀ᵐ z : ℂ, ‖weightedSource B i left H D z‖ ≤ M :=
    Eventually.of_forall (norm_weightedSource_le_height Q B ratios i left H D hH hD hbarrier hwin hscale)
  exact continuous_const.mul (continuous_areaCauchyTransform hint hM hbound)

/-- The corrected actual value has the full interior differentiability
and closure continuity required by the maximum principle on the original cut. -/
theorem diffContOnCl_corrected_weightedValue (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (ratios : CoupledSourceRatios G B)
    (i : ι) (left H D : ℝ) (hH : 0 < H) (hD : 0 ≤ D)
    (hbarrier : DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}))
    (hwin : (A.test i).workingAnchor - R.backstep ≤ left)
    (hready : ∀ u, left ≤ u → B.far.threshold.Ready (A.test i).path u)
    (hscale : ∀ z ∈ B.domain i ∩ {w : ℂ | left < w.re}, 0 ≤ (B.scale i p z).re) :
    DiffContOnCl ℂ (fun z => weightedValue B i H D z -
      (Complex.I / 2) * areaCauchyTransform (weightedSource B i left H D) z)
      (B.domain i ∩ {w : ℂ | left < w.re}) := by
  obtain ⟨_K, _hK, hcorrection⟩ := exists_finite_area_correction Q B ratios
  exact ⟨(hcorrection i left H D hH hD hbarrier.1 hwin hscale).2.1,
    (continuousOn_weightedValue_cut_closure B i left H D hbarrier hwin hready).sub
      (continuous_weightedCorrection Q B ratios i left H D hH hD hbarrier.1 hwin hscale).continuousOn⟩

end Hilbert16.PackageProofs.WeightedMaximum
