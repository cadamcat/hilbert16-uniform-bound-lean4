import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.FiniteAreaCorrection
import Hilbert16.Separation.FixedCutEstimate
import Hilbert16.Separation.WeightedDefects
import Hilbert16.Separation.WeightedGrowth
import Hilbert16.Separation.WeightedHeights
import Hilbert16.Separation.WeightedMaximumPackage
/-! # The weighted estimate with its precision displayed

The exact weighted estimate on the fixed cuts has the source precision of the coupled family as its precision
(`exists_weightedCoupledEstimate_precision_of_diffContOnCl_barrier`), and so does the weighted maximum of the regular
barriers (`exists_weighted_maximum_precision`). Source: `03-separation.tex:807–817,866–899`. -/

set_option autoImplicit false

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The exact weighted estimate follows once the actual barrier is
holomorphic on the chosen cut and continuous on its closure. No source
threshold or shift of that cut is needed. -/
theorem exists_weightedCoupledEstimate_precision_of_diffContOnCl_barrier
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (ratios : CoupledSourceRatios G B)
    (L : CoupledLeftColumns G B growth) (preliminary : PreliminaryCoupledDecay G B)
    (hbarrier : ∀ i, DiffContOnCl ℂ (B.barrier i)
      (B.domain i ∩ {w : ℂ | L.column i < w.re})) :
    ∃ W : WeightedCoupledEstimate G B L, W.precision = G.sourcePrecision := by
  obtain ⟨K, hK, hcorrection⟩ := exists_safe_left_finite_area_correction Q B growth ratios L
  let additive := Real.log (1 + 2 * K)
  have hadditive : 0 ≤ additive := Real.log_nonneg (by linarith)
  have hbound (i : ι) (H : ℝ) (hH : 0 < H) (z : ℂ)
      (hz : z ∈ B.domain i) (hleft : L.column i < z.re) :
      ‖B.value i z‖ ≤ Real.exp (additive + growth.constant * (B.scale i p z).re +
        max (H * sSup (leftProxyHeights B i (L.column i)))
          (sSup (weightedSourceHeights B i (L.column i) H G.sourcePrecision)) - H * B.x i z) := by
    let U := B.domain i ∩ {w : ℂ | L.column i < w.re}
    let s := sSup (weightedSourceHeights B i (L.column i) H G.sourcePrecision)
    let correction := fun w => (Complex.I / 2) * areaCauchyTransform
      (coupledWeightedSource B i (L.column i) H growth.constant) w
    let g := fun w => coupledWeightedValue B i H growth.constant w - correction w
    obtain ⟨_, hhol, hcont, hnorm⟩ := hcorrection i H growth.constant hH
      growth.constant_positive.le (hbarrier i).1
    have hscale : ContinuousOn (B.scale i p) (closure U) :=
      (B.scale_holomorphic i p le_rfl).continuousOn.mono (closure_mono inter_subset_left)
    have hweighted : ContinuousOn (coupledWeightedValue B i H growth.constant) (closure U) :=
      ((B.value_continuous i).mono (B.cut_closure_window i (L.backstep i)
        fun u hu => growth.proxy_ready i u (L.ready_forward i u hu))).mul
        (Complex.continuous_exp.comp_continuousOn
          (((hbarrier i).2.const_mul (H : ℂ)).sub (hscale.const_mul (growth.constant : ℂ))))
    have hg : DiffContOnCl ℂ g U := ⟨hhol, hweighted.sub hcont.continuousOn⟩
    have herror (w : ℂ) (_hw : w ∈ closure U) :
        ‖coupledWeightedValue B i H growth.constant w - g w‖ ≤ K * Real.exp s := by
      simpa only [g, sub_sub_cancel] using hnorm w
    have hmax := norm_coupledWeightedValue_le_boundary_add_correction B growth L preliminary
      i H hH.le hg (mul_nonneg hK.le (Real.exp_pos _).le) herror ⟨hz, hleft⟩
    have habsorbed := hmax.trans (exp_add_twice_mul_exp_le K
      (H * sSup (leftProxyHeights B i (L.column i))) s hK.le)
    change ‖B.value i z * coupledGauge B i H growth.constant z‖ ≤ _ at habsorbed
    rw [norm_mul, norm_coupledGauge] at habsorbed
    apply (mul_le_mul_iff_left₀ (Real.exp_pos
      (H * B.x i z - growth.constant * (B.scale i p z).re))).mp
    rw [mul_comm (Real.exp _), mul_comm (Real.exp _), ← Real.exp_add]
    convert habsorbed using 1
    dsimp only [additive, s]
    congr 1
    ring
  refine ⟨{
    growthCoefficient := growth.constant
    growthCoefficient_positive := growth.constant_positive
    additiveConstant := additive
    additiveConstant_nonnegative := hadditive
    precision := G.sourcePrecision
    precision_positive := G.sourcePrecision_positive
    precision_le := le_rfl
    correctionConstant := K
    correctionConstant_positive := hK
    source_heights_bounded := fun i H hH =>
      bddAbove_weightedSourceHeights B ratios i (L.column i) H G.sourcePrecision hH
        G.sourcePrecision_positive
    source_integrable := fun i H hH => (hcorrection i H growth.constant hH
      growth.constant_positive.le (hbarrier i).1).1
    correction_bound := fun i H hH => (hcorrection i H growth.constant hH
      growth.constant_positive.le (hbarrier i).1).2.2.2
    corrected_holomorphic := fun i H hH => (hcorrection i H growth.constant hH
      growth.constant_positive.le (hbarrier i).1).2.1
    bound := hbound
    root_zero := ?_
  }, rfl⟩
  intro hp i z hz hleft hgap
  apply eq_zero_of_all_positive_weight_bounds hgap
  intro H hH
  have h := hbound i H hH z hz hleft
  rw [weightedSourceHeights_eq_singleton_of_root B hp, csSup_singleton,
    max_eq_left (mul_nonneg hH.le (L.height_nonnegative i))] at h
  exact h

/-- The weighted maximum of the regular barriers, with the source precision as its precision. -/
theorem exists_weighted_maximum_precision (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (L : CoupledLeftColumns G B growth)
    (preliminary : PreliminaryCoupledDecay G B) :
    ∃ W : WeightedCoupledEstimate G B L, W.precision = G.sourcePrecision :=
  exists_weightedCoupledEstimate_precision_of_diffContOnCl_barrier Q B growth ratios L preliminary
    (fun i => L.barrier_regular i)

#print axioms exists_weightedCoupledEstimate_precision_of_diffContOnCl_barrier
#print axioms exists_weighted_maximum_precision

end Hilbert16.CleanRoom
