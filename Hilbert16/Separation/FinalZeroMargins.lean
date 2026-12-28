import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.BarrierDerivative
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.FinalDerivative
import Hilbert16.Separation.FinalMargins
import Hilbert16.Separation.FreeBias
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.OuterZeros
import Hilbert16.Separation.SmallestLog
import Hilbert16.Separation.TerminalBarrier
/-!
Mean-value estimates for the actual final corrected side. Every outer
zero stays a quantitative distance above the preserved good contour,
with a constant independent of the member and the correction cut.
Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A real reference floor supplies actual analyticity of the final
terminal barrier throughout its original angular room. -/
theorem analyticAt_terminalInwardBarrier_smallest_of_reference_floor
    (Q : CoupledQuantitativeControl G) {i : ι}
    (hp : p = (A.test i).path.smallestNode) {sign : Bool} {ub W K : ℝ}
    {bias : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign p).domain)
    (hbias : AnalyticAt ℂ bias z) (hsmall : ‖bias z‖ ≤ 1)
    (herror : (A.test i).geometry.error.value z.re ≤ 1)
    (hreference : 4 ≤ (A.test i).path.referenceLog p z.re) :
    AnalyticAt ℂ (terminalInwardBarrier G i sign ub W K bias) z := by
  let geometry := (A.test i).geometry
  obtain ⟨r, hr⟩ := (A.test i).path.smallest_free
  have hrp : F.freeNode r = p := hr.trans hp.symm
  have hlog := (geometry.determination sign p).free_identity z
    (geometry.domain_inside sign p hz) r
  rw [hrp] at hlog
  have hmodel := hlog.trans (smallest_freeLog_eq_exp_on_band geometry hr sign p hz)
  have hreal := (abs_le.mp (geometry.angular_real sign p p z le_rfl hz)).1
  rw [hmodel] at hreal
  exact analyticAt_terminalInwardBarrier_smallest (ub := ub) (W := W) (K := K)
    Q hp hz hbias (by linarith) hsmall

/-- Between the good contour and the original side, the final terminal
real barrier has a uniform vertical displacement bound. -/
theorem terminalInwardBarrier_smallest_vertical_sub_le (Q : CoupledQuantitativeControl G)
    {i : ι} (hp : p = (A.test i).path.smallestNode) {sign : Bool}
    {ub W K u a b cutFloor : ℝ} {bias : ℂ → ℂ}
    (hfloor : 0 ≤ cutFloor) (hbias : AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re})
    (hbounded : ∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1)
    (hu : ((A.test i).geometry.room sign p).start < u) (hlate : cutFloor + 1 ≤ u)
    (herror : (A.test i).geometry.error.value u ≤ 1)
    (hreference : 18 ≤ (A.test i).path.referenceLog p u)
    (hK : 1 ≤ K) (hKupper : K ≤ 4)
    (ha : ((A.test i).geometry.room sign p).good u ≤ a) (hab : a ≤ b)
    (hb : b ≤ ((A.test i).geometry.room sign p).side u) :
    |(terminalInwardBarrier G i sign ub W K bias (atHeight sign u b)).re -
        (terminalInwardBarrier G i sign ub W K bias (atHeight sign u a)).re| ≤
      (4 * Real.exp ((A.test i).path.referenceLog p u + 1) * (A.test i).path.rate p u) *
        (b - a) := by
  let f : ℝ → ℝ := fun v => (terminalInwardBarrier G i sign ub W K bias (atHeight sign u v)).re
  let M := 4 * Real.exp ((A.test i).path.referenceLog p u + 1) * (A.test i).path.rate p u
  have hpoint (v : ℝ) (hv : v ∈ Icc a b) : HasDerivAt f (deriv f v) v ∧ ‖deriv f v‖ ≤ M := by
    let z := atHeight sign u v
    have hgood := (atHeight_mem_band_iff _ _ _).mp
      (good_height_mem_band ((A.test i).geometry.room sign p) hu)
    have horder := ((A.test i).geometry.room sign p).ordered u hu
    have hwidth := ((A.test i).geometry.room sign p).side_positive u hu
    have hz : z ∈ ((A.test i).geometry.room sign p).domain :=
      (atHeight_mem_band_iff _ _ _).mpr ⟨hu, hgood.2.1.trans_le (ha.trans hv.1),
        by linarith [hv.2, horder.2.2]⟩
    have hlatez : cutFloor + 1 ≤ z.re := by simpa only [z, atHeight_re] using hlate
    have hzhalf : z ∈ {w : ℂ | -1 < w.re} := by
      change -1 < z.re
      linarith
    have hsmall := hbounded z (by linarith : cutFloor ≤ z.re)
    have herrorz : (A.test i).geometry.error.value z.re ≤ 1 := by
      simpa only [z, atHeight_re] using herror
    have hreferencez : 18 ≤ (A.test i).path.referenceLog p z.re := by
      simpa only [z, atHeight_re] using hreference
    have hterminal := analyticAt_terminalInwardBarrier_smallest_of_reference_floor
      (ub := ub) (W := W) (K := K) Q hp hz (hbias z hzhalf) hsmall herrorz (by linarith)
    have hd := hasDerivAt_re_atHeight sign u v hterminal.differentiableAt.hasDerivAt
    have hnorm := norm_deriv_terminalInwardBarrier_smallest_le (ub := ub) (W := W) (K := K)
      Q hp hz (hbias z hzhalf).differentiableAt hsmall
      (norm_deriv_bias_le_two hfloor hbias hbounded hlatez) herrorz hreferencez hK hKupper
    have hbound : ‖deriv f v‖ ≤ M := by
      rw [hd.deriv]
      have h := (Complex.abs_im_le_norm
        (deriv (terminalInwardBarrier G i sign ub W K bias) z)).trans hnorm
      cases sign <;> simpa only [Real.norm_eq_abs, lateralSign, Bool.false_eq_true,
        ↓reduceIte, neg_one_mul, one_mul, neg_neg, abs_neg, z, atHeight_re, M] using h
    exact ⟨hd.differentiableAt.hasDerivAt, hbound⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun v hv => (hpoint v hv).1.hasDerivWithinAt)
    (fun v hv => (hpoint v ⟨hv.1, hv.2.le⟩).2) b ⟨hab, le_rfl⟩
  simpa only [Real.norm_eq_abs, f, M] using h

/-- Every actual final corrected outer zero is separated from the
preserved good contour by epsilon divided by a universal constant times
the square of the actual rate. The good-value hypothesis is exactly the
lower bound supplied by the common positive correction family. -/
theorem inwardBiasedCoupledBarrier_smallest_zero_gap_lower
    (Q : CoupledQuantitativeControl G) {i : ι}
    (hp : p = (A.test i).path.smallestNode) {sign : Bool}
    {ub W K u v cutFloor : ℝ} {bias : ℂ → ℂ}
    (hfloor : 0 ≤ cutFloor) (hbias : AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re})
    (hbounded : ∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1)
    (hu : ((A.test i).geometry.room sign p).start < u) (hlate : cutFloor + 1 ≤ u)
    (herror : (A.test i).geometry.error.value u ≤ 1)
    (hreference : 18 ≤ (A.test i).path.referenceLog p u)
    (hK : 1 ≤ K) (hKupper : K ≤ 4)
    (hv : v ∈ Ioo (((A.test i).geometry.room sign p).good u)
      (((A.test i).geometry.room sign p).side u))
    (hgood : (((A.test i).geometry.determination sign p).scale p
        (atHeight sign u (((A.test i).geometry.room sign p).good u))).re / 2 ≤
      (inwardBiasedCoupledBarrier G i ub bias W K
        (atHeight sign u (((A.test i).geometry.room sign p).good u))).re)
    (hzero : (inwardBiasedCoupledBarrier G i ub bias W K (atHeight sign u v)).re = 0) :
    (A.test i).geometry.epsilon p /
        (8 * Real.exp 2 * ((A.test i).path.rate p u) ^ 2) ≤
      v - ((A.test i).geometry.room sign p).good u := by
  let geometry := (A.test i).geometry
  have hcommon : geometry.commonStart < u := by rwa [geometry.common_start] at hu
  have heq (w : ℝ) (hw : w ∈ Ico ((geometry.room sign p).good u) ((geometry.room sign p).side u)) :
      terminalInwardBarrier G i sign ub W K bias (atHeight sign u w) =
        inwardBiasedCoupledBarrier G i ub bias W K (atHeight sign u w) := by
    have horder := (geometry.room sign p).ordered u hu
    have hwidth := (geometry.room sign p).side_positive u hu
    apply terminalInwardBarrier_eq_on_outer_piece Q
      (height_mem_outer_interior_of_ge_good geometry sign p hcommon hw.1
        (by linarith [hw.2, horder.2.2]))
    apply mem_rootClipped_coupledDomain_of_nonneg_below_outer_side geometry sign p
      (by simpa only [atHeight_re] using hcommon)
    · rw [signedHeight_atHeight]
      exact ((geometry.room sign p).collar_small u hu).1.le.trans hw.1
    · simpa only [signedHeight_atHeight, atHeight_re] using hw.2
  have hgoodSide : (geometry.room sign p).good u < (geometry.room sign p).side u :=
    hv.1.trans hv.2
  have hdisplacement := terminalInwardBarrier_smallest_vertical_sub_le (ub := ub) (W := W)
    Q hp hfloor hbias hbounded hu hlate herror hreference hK hKupper le_rfl hv.1.le hv.2.le
  rw [heq v ⟨hv.1.le, hv.2⟩, heq _ ⟨le_rfl, hgoodSide⟩, hzero, zero_sub, abs_neg]
    at hdisplacement
  have hraw := good_scale_re_lower geometry hu herror
  have hvalue : Real.exp ((A.test i).path.referenceLog p u - 1) * geometry.epsilon p /
      (A.test i).path.rate p u / 2 ≤
      (4 * Real.exp ((A.test i).path.referenceLog p u + 1) * (A.test i).path.rate p u) *
        (v - (geometry.room sign p).good u) := by
    exact (show _ ≤ _ by linarith [hraw, hgood]).trans
      ((le_abs_self _).trans hdisplacement)
  have hrate := geometry.rates_positive sign p u hu
  have hmul : Real.exp ((A.test i).path.referenceLog p u - 1) * geometry.epsilon p ≤
      8 * Real.exp ((A.test i).path.referenceLog p u + 1) * ((A.test i).path.rate p u) ^ 2 *
        (v - (geometry.room sign p).good u) := by
    have h : Real.exp ((A.test i).path.referenceLog p u - 1) * geometry.epsilon p /
        (A.test i).path.rate p u ≤
        8 * Real.exp ((A.test i).path.referenceLog p u + 1) * (A.test i).path.rate p u *
          (v - (geometry.room sign p).good u) := by linarith
    have h' := (div_le_iff₀ hrate).mp h
    nlinarith
  have hexp : Real.exp ((A.test i).path.referenceLog p u + 1) =
      Real.exp ((A.test i).path.referenceLog p u - 1) * Real.exp 2 := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hratio : geometry.epsilon p ≤ 8 * Real.exp 2 * ((A.test i).path.rate p u) ^ 2 *
      (v - (geometry.room sign p).good u) := by
    apply (mul_le_mul_iff_right₀ (Real.exp_pos ((A.test i).path.referenceLog p u - 1))).mp
    calc
      _ ≤ _ := hmul
      _ = _ := by rw [hexp]; ring
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [hratio])

end Hilbert16.Separation

#print axioms Hilbert16.Separation.analyticAt_terminalInwardBarrier_smallest_of_reference_floor
#print axioms Hilbert16.Separation.terminalInwardBarrier_smallest_vertical_sub_le
#print axioms Hilbert16.Separation.inwardBiasedCoupledBarrier_smallest_zero_gap_lower
