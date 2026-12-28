import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.WeightedMaximum.DefectCalculus
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
import Hilbert16.PackageProofs.WeightedMaximum.SourceIntegrability
import Hilbert16.PackageProofs.WeightedMaximum.WeightedDefect
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.ComplexCorrectionPackage
/-!
# Common correction on a fixed cut

The common source amplitude and angular area give one Cauchy correction
constant before the member, cut, weight, or damping coefficient. The
holomorphic correction acts on the actual weighted derivative defect.
Source: 03-separation.tex:337–377,823–853.
-/

noncomputable section

namespace Hilbert16.PackageProofs.WeightedMaximum

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One common correction bound for all actual weighted sources on
nonnegative-scale cuts, without any source-envelope return threshold. -/
theorem exists_finite_area_correction (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (ratios : CoupledSourceRatios G B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (i : ι) (left H D : ℝ), 0 < H → 0 ≤ D →
      DifferentiableOn ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}) →
      (A.test i).workingAnchor - R.backstep ≤ left →
      (∀ z ∈ B.domain i ∩ {w : ℂ | left < w.re}, 0 ≤ (B.scale i p z).re) →
      Integrable (weightedSource B i left H D) ∧
      DifferentiableOn ℂ (fun z => weightedValue B i H D z -
        (Complex.I / 2) * areaCauchyTransform (weightedSource B i left H D) z)
          (B.domain i ∩ {w : ℂ | left < w.re}) ∧
      ∀ z : ℂ, ‖(Complex.I / 2) * areaCauchyTransform (weightedSource B i left H D) z‖ ≤
        K * Real.exp (sSup (sourceHeightSet B i left H G.sourcePrecision)) := by
  obtain ⟨C₀, hC₀, hCauchy⟩ := exists_areaCauchyTransform_bound
  let N := (G.sourceCount : ℝ) * G.commonBound
  let K := C₀ * (1 + 4 * A.commonBound) * N + 1
  have hN : 0 ≤ N := mul_nonneg (Nat.cast_nonneg _) G.commonBound_positive.le
  have hK : 0 < K := by
    have hbase : 0 ≤ C₀ * (1 + 4 * A.commonBound) * N :=
      mul_nonneg (mul_nonneg hC₀.le (by linarith [A.commonBound_positive])) hN
    dsimp only [K]
    linarith
  refine ⟨K, hK, ?_⟩
  intro i left H D hH hD hbarrier hwin hscale
  let U := B.domain i ∩ {w : ℂ | left < w.re}
  let a := weightedSource B i left H D
  let s := sSup (sourceHeightSet B i left H G.sourcePrecision)
  let M := N * Real.exp s
  have hM : 0 ≤ M := mul_nonneg hN (Real.exp_pos _).le
  have hU : IsOpen U := (B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)
  obtain ⟨hint, hL1⟩ := integrable_weightedSource_of_finite_area Q B ratios i left H D hH hD
    hbarrier hwin hscale
  have hbound : ∀ᵐ z : ℂ, ‖a z‖ ≤ M := Eventually.of_forall
    (norm_weightedSource_le_height Q B ratios i left H D hH hD hbarrier hwin hscale)
  refine ⟨hint, ?_, ?_⟩
  · apply Hilbert16.Blueprint.Packages.holomorphic_cauchy_correction_proof U hU
      (weightedValue B i H D) a
      (contDiffOn_weightedValue_on_cut B i left H D hbarrier hwin) hint M hM hbound
    intro z hz
    exact (indicator_of_mem hz (valueDefect (weightedValue B i H D))).symm
  · intro z
    have hconstant : C₀ * (1 + 4 * A.commonBound) * N ≤ K := by dsimp only [K]; linarith
    calc
      _ ≤ ‖areaCauchyTransform a z‖ := by
        rw [norm_mul]
        apply mul_le_of_le_one_left (norm_nonneg _)
        norm_num [norm_div]
      _ ≤ C₀ * (M + ∫ w : ℂ, ‖a w‖) := (hCauchy a M hM hint hbound z).2
      _ ≤ C₀ * (M + (4 * A.commonBound) * N * Real.exp s) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hL1) hC₀.le
      _ = (C₀ * (1 + 4 * A.commonBound) * N) * Real.exp s := by dsimp only [M]; ring
      _ ≤ K * Real.exp s := mul_le_mul_of_nonneg_right hconstant (Real.exp_pos _).le

end Hilbert16.PackageProofs.WeightedMaximum
