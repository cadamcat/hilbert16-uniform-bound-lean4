import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalNegativity
/-!
The actual retained rates are positive real on the real path ray. Common
reference-gap thresholds then keep the corrected power barrier positive
there, for any scales and lifted logarithm satisfying the common absolute
approximation bounds. Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

private theorem norm_eq_re_of_real {z : ℂ} (him : z.im = 0) (hre : 0 ≤ z.re) :
    ‖z‖ = z.re := by
  have hz : z = (z.re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using him
  rw [hz, Complex.norm_of_nonneg hre]
  rfl

/-- A real current scale dominates the full corrected barrier when the
later raw scales and reciprocal logarithmic power are uniformly small. -/
theorem barrier_re_ge_half_of_small_later_scales {m : ℕ} (p : Fin m)
    (raw scale : Fin m → ℂ) (L : ℂ) {W K B : ℝ}
    (hW : 0 ≤ W) (hWB : 1 + W * m ≤ B) (hK : 1 ≤ K) (hL : 16 ≤ L.re)
    (hreal : (raw p).im = 0) (hcurrent : 8 * B ≤ (raw p).re)
    (hlater : ∀ r, p < r → ‖raw r‖ ≤ (raw p).re / (16 * B))
    (hscale : ∀ r, p ≤ r → ‖scale r - raw r‖ ≤ 1) :
    (raw p).re / 2 ≤
      (scale p - (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r -
        scale p / Complex.exp ((K : ℂ) * Complex.log L)).re := by
  let P := (raw p).re
  have hWm : 0 ≤ W * (m : ℝ) := mul_nonneg hW (Nat.cast_nonneg _)
  have hB : 0 < B := by linarith
  have hP : 1 ≤ P := by dsimp only [P]; linarith
  have hPnonneg : 0 ≤ P := by linarith
  have hrawnorm : ‖raw p‖ = P := norm_eq_re_of_real hreal hPnonneg
  have hscaleNorm : ‖scale p‖ ≤ 2 * P := by
    have h := (norm_add_le (scale p - raw p) (raw p))
    rw [sub_add_cancel, hrawnorm] at h
    linarith [hscale p le_rfl]
  have hcurrentReal := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hscale p le_rfl))).1
  simp only [Complex.sub_re] at hcurrentReal
  have hsum : ‖∑ r ∈ Finset.univ.filter (p < ·), scale r‖ ≤
      (m : ℝ) * (P / (16 * B) + 1) := by
    calc
      _ ≤ ∑ r ∈ Finset.univ.filter (p < ·), ‖scale r‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.univ.filter (p < ·), (P / (16 * B) + 1) := by
        apply Finset.sum_le_sum
        intro r hr
        have hpr := (Finset.mem_filter.mp hr).2
        have h := norm_add_le (scale r - raw r) (raw r)
        rw [sub_add_cancel] at h
        linarith [hscale r hpr.le, hlater r hpr]
      _ ≤ ∑ _r : Fin m, (P / (16 * B) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by simp; ring
  have hweighted : ‖(W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r‖ ≤ P / 16 + W * m := by
    rw [norm_mul, Complex.norm_of_nonneg hW]
    calc
      _ ≤ W * ((m : ℝ) * (P / (16 * B) + 1)) := mul_le_mul_of_nonneg_left hsum hW
      _ = (W * m) * (P / (16 * B)) + W * m := by ring
      _ ≤ B * (P / (16 * B)) + W * m := add_le_add
        (mul_le_mul_of_nonneg_right (by linarith : W * (m : ℝ) ≤ B) (by positivity)) le_rfl
      _ = P / 16 + W * m := by field_simp [ne_of_gt hB]
  have hinverse : (Complex.exp ((K : ℂ) * Complex.log L))⁻¹ = inverseLogPower K L := by
    simp only [inverseLogPower, neg_mul, Complex.exp_neg]
  have hquotient : ‖scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤ P / 8 := by
    rw [div_eq_mul_inv, hinverse, norm_mul]
    calc
      _ ≤ (2 * P) * (1 / 16) := mul_le_mul hscaleNorm (norm_inverseLogPower_le hK hL)
        (norm_nonneg _) (by positivity)
      _ = P / 8 := by ring
  have hweightedReal := (Complex.re_le_norm _).trans hweighted
  have hquotientReal := (Complex.re_le_norm _).trans hquotient
  simp only [Complex.sub_re]
  dsimp only [P] at hP hcurrentReal hweightedReal hquotientReal
  linarith

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every actual retained raw rate is positive real on the real ray,
with the original absolute angular error in its exponential bounds. -/
theorem fullCoupledRate_real_bounds (Q : CoupledQuantitativeControl G)
    {i : ι} {u : ℝ} (hu : (A.test i).geometry.commonStart < u)
    (r : Fin m) (hr : p ≤ r) :
    (fullCoupledRate G i r (u : ℂ)).im = 0 ∧
      Real.exp ((A.test i).path.referenceLog r u - (A.test i).geometry.error.value u) ≤
        (fullCoupledRate G i r (u : ℂ)).re ∧
      (fullCoupledRate G i r (u : ℂ)).re ≤
        Real.exp ((A.test i).path.referenceLog r u + (A.test i).geometry.error.value u) := by
  let root := C.firstBand
  have hroot : root.val = 0 := C.firstBand_zero
  have hrootp : root ≤ p := by change root.val ≤ p.val; rw [hroot]; omega
  have hstart : ((A.test i).geometry.room true root).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hclipped := real_mem_rootClipped_coupledDomain (A.test i).geometry true p hu
  have horiginal := (rootClippedNarrowing (A.test i).geometry p).coupled_subset true hclipped
  have hgood := (((A.test i).geometry.room true root).collar_small u hstart).1
  have hpiece : (u : ℂ) ∈ coupledInterior (A.test i).geometry true root p :=
    mem_root_interior_of_height_lt_quarter (A.test i).geometry hroot horiginal
      (by simp only [signedHeight, Complex.ofReal_im, mul_zero, Complex.ofReal_re]; linarith)
  let B := (A.test i).geometry.determination true root
  have hraw := (fullCoupledRate_eqOn Q i true r hr horiginal).trans
    ((G.packet i true).rate_piece root hrootp r (u : ℂ) hr hpiece horiginal)
  have himag := (A.test i).geometry.angular_imaginary true root r (u : ℂ) (hrootp.trans hr) hpiece.1
  have him : (B.logarithm r (u : ℂ)).im = 0 := abs_nonpos_iff.mp (by
    simpa only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_zero, mul_zero] using himag)
  have hang := (A.test i).geometry.angular_real true root r (u : ℂ) (hrootp.trans hr) hpiece.1
  simp only [Complex.ofReal_re] at hang
  rw [hraw]
  dsimp only [BandDetermination.scale]
  change (Complex.exp (B.logarithm r (u : ℂ))).im = 0 ∧ _
  dsimp only [B] at him ⊢
  simp only [Complex.exp_im, Complex.exp_re, him, Real.sin_zero, Real.cos_zero, mul_zero, mul_one,
    true_and]
  constructor <;> apply Real.exp_le_exp.mpr
  · have h := (abs_le.mp hang).1
    linarith
  · have h := (abs_le.mp hang).2
    linarith

/-- Any common absolute rate/log approximation retains a fixed positive
fraction of the reference scale on the real ray after one permitted
threshold. The bound is uniform in the member and later cut choices. -/
theorem exists_coupled_real_barrier_positive_threshold (base : CoupledFarThreshold G)
    (Q : CoupledQuantitativeControl G) (error : VanishingModulus) (weightBound : ℝ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i u, (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        ∀ (scale : Fin m → ℂ) (L : ℂ) (W K : ℝ), 0 ≤ W → W ≤ weightBound → 1 ≤ K →
          (∀ r, p ≤ r → ‖scale r - fullCoupledRate G i r (u : ℂ)‖ ≤ error.value u) →
          ‖L - fullRawLog G i p (u : ℂ)‖ ≤ error.value u →
          Real.exp ((A.test i).path.referenceLog p u - 1) / 2 ≤
            (scale p - (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r -
              scale p / Complex.exp ((K : ℂ) * Complex.log L)).re := by
  obtain ⟨geometryFar, hbase, hgeometry⟩ := exists_coupled_threshold_error_and_height base zero_lt_one
  obtain ⟨Uerror, herror⟩ := eventually_atTop.mp
    (error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨clock, hclockBase, hfloor⟩ := exists_coupled_threshold_real_floor geometryFar Uerror
  let B := 1 + |weightBound| * (m : ℝ)
  have hB : 0 < B := by dsimp only [B]; positivity
  let T := max 18 (max (1 + Real.log (8 * B)) (2 + Real.log (16 * B)))
  have hT18 : 18 ≤ T := le_max_left _ _
  have hTsize : 1 + Real.log (8 * B) ≤ T :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hTgap : 2 + Real.log (16 * B) ≤ T :=
    (le_max_right _ _).trans (le_max_right _ _)
  let far := enlargeCoupledFarThreshold clock T
  refine ⟨far, fun i u h => hbase i u (hclockBase i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i u hu hready scale L W K hW hWupper hK hscale hlog
  let raw (r : Fin m) := fullCoupledRate G i r (u : ℂ)
  let P := (raw p).re
  have hpath : (A.test i).path.start < u := (A.test i).geometry.path_start.trans_lt hu
  have hclockReady := raiseComparisonThreshold_ready_base hready
  have hgeom : (A.test i).geometry.error.value u ≤ 1 :=
    (hgeometry i u (hclockBase i u hclockReady) hu).1
  have herrorSmall : error.value u ≤ 1 := (herror u (hfloor i u hpath.le hclockReady).le).le
  have hWB : 1 + W * (m : ℝ) ≤ B := add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (hWupper.trans (le_abs_self _)) (Nat.cast_nonneg _))
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
  have href := raiseComparisonThreshold_level hready he
  rw [hexpr] at href
  change T ≤ (A.test i).path.referenceLog p u at href
  have hrawBounds (r : Fin m) (hr : p ≤ r) := fullCoupledRate_real_bounds Q hu r hr
  have hPcompare : Real.exp ((A.test i).path.referenceLog p u - 1) ≤ P := by
    calc
      _ ≤ Real.exp ((A.test i).path.referenceLog p u - (A.test i).geometry.error.value u) :=
        Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := (hrawBounds p le_rfl).2.1
  have hPnonneg : 0 ≤ P := (Real.exp_pos _).le.trans hPcompare
  have hcurrent : 8 * B ≤ P := by
    calc
      _ = Real.exp (Real.log (8 * B)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((A.test i).path.referenceLog p u - 1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := hPcompare
  have hlater : ∀ r, p < r → ‖raw r‖ ≤ P / (16 * B) := by
    intro r hr
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons p r hr
    have hgap := raiseComparisonThreshold_level hready he
    rw [hexpr] at hgap
    dsimp only [RateExpression.eval] at hgap
    have hgapT : T ≤ (A.test i).path.referenceLog p u - (A.test i).path.referenceLog r u := by linarith
    have hreciprocal : Real.exp (2 - ((A.test i).path.referenceLog p u -
        (A.test i).path.referenceLog r u)) ≤ 1 / (16 * B) := by
      calc
        _ ≤ Real.exp (-Real.log (16 * B)) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
    have hrBounds := hrawBounds r hr.le
    have hrNonneg : 0 ≤ (raw r).re := (Real.exp_pos _).le.trans hrBounds.2.1
    calc
      _ = (raw r).re := norm_eq_re_of_real hrBounds.1 hrNonneg
      _ ≤ Real.exp ((A.test i).path.referenceLog r u + (A.test i).geometry.error.value u) := hrBounds.2.2
      _ ≤ Real.exp ((A.test i).path.referenceLog r u + 1) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp ((A.test i).path.referenceLog p u - 1) *
          Real.exp (2 - ((A.test i).path.referenceLog p u - (A.test i).path.referenceLog r u)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp ((A.test i).path.referenceLog p u - 1) * (1 / (16 * B)) :=
        mul_le_mul_of_nonneg_left hreciprocal (Real.exp_pos _).le
      _ ≤ P * (1 / (16 * B)) := mul_le_mul_of_nonneg_right hPcompare (by positivity)
      _ = P / (16 * B) := by ring
  have hlogLower : 16 ≤ L.re := by
    have hclip : (u : ℂ) ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p :=
      ⟨true, real_mem_rootClipped_coupledDomain (A.test i).geometry true p hu⟩
    have hraw := fullRawLog_re_lower G le_rfl hclip
    have hdiff := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hlog.trans herrorSmall))).1
    simp only [Complex.sub_re, Complex.ofReal_re] at hraw hdiff
    linarith
  have hpositive := barrier_re_ge_half_of_small_later_scales p raw scale L hW hWB hK hlogLower
    (hrawBounds p le_rfl).1 hcurrent hlater (fun r hr => (hscale r hr).trans herrorSmall)
  exact (div_le_div_of_nonneg_right hPcompare (by norm_num)).trans hpositive

end Hilbert16.Separation

#print axioms Hilbert16.Separation.barrier_re_ge_half_of_small_later_scales
#print axioms Hilbert16.Separation.fullCoupledRate_real_bounds
#print axioms Hilbert16.Separation.exists_coupled_real_barrier_positive_threshold
