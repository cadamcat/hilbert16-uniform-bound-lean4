import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.FiniteAreaCorrection
import Hilbert16.Separation.WeightedDefects
import Hilbert16.Separation.WeightedGrowth
import Hilbert16.Separation.WeightedHeights
/-!
The weighted estimate on a fixed left cut, with its analytic barrier
condition explicit. The finite-area correction and the unbounded maximum
principle give a common additive constant. At the root there are no source
mechanisms, so sending the weight to infinity gives exact vanishing.
Source: §3, lines 823–899 and 1396–1407.
-/

open Set Filter MeasureTheory Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Slit-plane admission gives actual barrier differentiability even at
points of the full coupled closure. -/
theorem differentiableAt_proxy_barrier_of_mem_slitPlane (B : CoupledProxyFamily G)
    {i : ι} {z : ℂ} (hz : z ∈ closure (B.domain i))
    (hslit : B.logarithm i p z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (B.barrier i) z := by
  have hscale (l : Fin m) (hl : p ≤ l) :=
    (B.scale_holomorphic i l hl z hz).differentiableAt
  have hlog := (B.logarithm_holomorphic i p (Or.inl le_rfl) z hz).differentiableAt
  have hden := ((hlog.clog hslit).const_mul
    ((B.narrowing i).geometry.sidePower : ℂ)).cexp
  have hsum : DifferentiableAt ℂ
      (fun w => ∑ l ∈ Finset.univ.filter (p < ·), B.scale i l w) z :=
    DifferentiableAt.fun_sum (fun l hl => hscale l (Finset.mem_filter.mp hl).2.le)
  exact ((hscale p le_rfl).sub
    (hsum.const_mul ((B.narrowing i).geometry.sideWeight : ℂ))).sub
      ((hscale p le_rfl).div hden (Complex.exp_ne_zero _))

/-- Admission on the closure supplies both analytic obligations on the
same left cut, including continuity on its actual frontier. -/
theorem diffContOnCl_proxy_barrier_cut_of_mem_slitPlane (B : CoupledProxyFamily G)
    (i : ι) (left : ℝ)
    (hslit : ∀ z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re}),
      B.logarithm i p z ∈ Complex.slitPlane) :
    DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}) := by
  have hdiff (z : ℂ) (hz : z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re})) :=
    differentiableAt_proxy_barrier_of_mem_slitPlane B
      (closure_mono inter_subset_left hz) (hslit z hz)
  exact ⟨fun z hz => (hdiff z (subset_closure hz)).differentiableWithinAt,
    fun z hz => (hdiff z hz).continuousAt.continuousWithinAt⟩

/-- Both permitted source mechanisms require an earlier node. Hence a
coupling at the root has an empty actual source list. -/
theorem coupled_sourceCount_eq_zero_of_root (G : CoupledFamily A E p ell)
    (hp : p.val = 0) (i : ι) (sign : Bool) : (G.packet i sign).sourceCount = 0 := by
  by_contra hn
  let q : Fin (G.packet i sign).sourceCount := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hj : ((G.packet i sign).sourceBand q).val ≤ p.val :=
    (G.packet i sign).sourceBand_le q
  cases ((G.packet i sign).source q).mechanism with
  | cutoff rule node earlier dependent child_later cosineNode later =>
    have hnode : node.val < ((G.packet i sign).sourceBand q).val := earlier
    omega
  | join node earlier =>
    have hnode : node.val < ((G.packet i sign).sourceBand q).val := earlier
    omega

/-- With no root source, only the inserted zero contributes to the
weighted source-height supremum. -/
theorem weightedSourceHeights_eq_singleton_of_root (B : CoupledProxyFamily G)
    (hp : p.val = 0) (i : ι) (left H c : ℝ) :
    weightedSourceHeights B i left H c = {0} := by
  ext v
  constructor
  · rintro (hv | ⟨sign, q, _⟩)
    · exact hv
    · have hq := q.isLt
      have hcount := coupled_sourceCount_eq_zero_of_root G hp i sign
      omega
  · exact Or.inl

/-- Arbitrarily large positive weights force vanishing strictly beyond
the left height. The additive and scale constants are fixed first. -/
theorem eq_zero_of_all_positive_weight_bounds {value : ℂ} {a x left : ℝ}
    (hgap : left < x)
    (hbound : ∀ H : ℝ, 0 < H → ‖value‖ ≤ Real.exp (a + H * left - H * x)) :
    value = 0 := by
  by_contra hne
  have hn : 0 < ‖value‖ := norm_pos_iff.mpr hne
  let c := a - Real.log ‖value‖
  let H := (|c| + 1) / (x - left)
  have hH : 0 < H := div_pos (by positivity) (sub_pos.mpr hgap)
  have hlog := Real.log_le_log hn (hbound H hH)
  rw [Real.log_exp] at hlog
  have hprod : H * (x - left) = |c| + 1 :=
    div_mul_cancel₀ _ (sub_pos.mpr hgap).ne'
  have habs := le_abs_self c
  dsimp only [c] at hprod habs
  nlinarith

/-- Absorb the boundary and twice the correction into one common
additive logarithmic constant. -/
theorem exp_add_twice_mul_exp_le (K a b : ℝ) (hK : 0 ≤ K) :
    Real.exp a + 2 * (K * Real.exp b) ≤
      Real.exp (Real.log (1 + 2 * K) + max a b) := by
  rw [Real.exp_add, Real.exp_log (by linarith : 0 < 1 + 2 * K)]
  calc
    _ ≤ Real.exp (max a b) + 2 * (K * Real.exp (max a b)) :=
      add_le_add (Real.exp_le_exp.mpr (le_max_left _ _))
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_max_right _ _)) hK)
          (by norm_num))
    _ = _ := by ring

/-- The exact weighted estimate follows once the actual barrier is
holomorphic on the chosen cut and continuous on its closure. No source
threshold or shift of that cut is needed. -/
theorem nonempty_weightedCoupledEstimate_of_diffContOnCl_barrier
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (ratios : CoupledSourceRatios G B)
    (L : CoupledLeftColumns G B growth) (preliminary : PreliminaryCoupledDecay G B)
    (hbarrier : ∀ i, DiffContOnCl ℂ (B.barrier i)
      (B.domain i ∩ {w : ℂ | L.column i < w.re})) :
    Nonempty (WeightedCoupledEstimate G B L) := by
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
  }⟩
  intro hp i z hz hleft hgap
  apply eq_zero_of_all_positive_weight_bounds hgap
  intro H hH
  have h := hbound i H hH z hz hleft
  rw [weightedSourceHeights_eq_singleton_of_root B hp, csSup_singleton,
    max_eq_left (mul_nonneg hH.le (L.height_nonnegative i))] at h
  exact h

/-- Slit-plane admission on each fixed-cut closure is a sufficient
remaining analytic condition for the complete weighted estimate. -/
theorem nonempty_weightedCoupledEstimate_of_mem_slitPlane
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (ratios : CoupledSourceRatios G B)
    (L : CoupledLeftColumns G B growth) (preliminary : PreliminaryCoupledDecay G B)
    (hslit : ∀ i, ∀ z ∈ closure (B.domain i ∩ {w : ℂ | L.column i < w.re}),
      B.logarithm i p z ∈ Complex.slitPlane) :
    Nonempty (WeightedCoupledEstimate G B L) :=
  nonempty_weightedCoupledEstimate_of_diffContOnCl_barrier Q B growth ratios L preliminary
    (fun i => diffContOnCl_proxy_barrier_cut_of_mem_slitPlane B i (L.column i) (hslit i))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.differentiableAt_proxy_barrier_of_mem_slitPlane
#print axioms Hilbert16.Separation.diffContOnCl_proxy_barrier_cut_of_mem_slitPlane
#print axioms Hilbert16.Separation.coupled_sourceCount_eq_zero_of_root
#print axioms Hilbert16.Separation.weightedSourceHeights_eq_singleton_of_root
#print axioms Hilbert16.Separation.eq_zero_of_all_positive_weight_bounds
#print axioms Hilbert16.Separation.exp_add_twice_mul_exp_le
#print axioms Hilbert16.Separation.nonempty_weightedCoupledEstimate_of_diffContOnCl_barrier
#print axioms Hilbert16.Separation.nonempty_weightedCoupledEstimate_of_mem_slitPlane
