import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffEnvelope
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffFringe
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffLeading
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.SourceEnvelope.Top.SecondaryCosine
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleEarlyCutoffCosts
import Hilbert16.PackageProofs.WideRectangleUpgrade.TubeGeometry
/-!
Every retained original phase is small on a wide preceding-rate tube.
For a dependent logarithm whose first positive child is retained at the
current level, its leading cosine and the finite signed tail therefore
preserve a common positive fraction of its real reference value.
Source: §3, lines 988–1005.
-/

open Set Hilbert16.Blueprint
open scoped Topology BigOperators

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.SourceEnvelope
open Hilbert16.PackageProofs.SourceRatios
  (combineCoupledFarThreshold combineCoupledFarThreshold_ready)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The original phases of all retained indices satisfy the same bound
on the preceding tube, including those in earlier owning bands. -/
theorem band_retained_phase_le_on_preceding_tube {i : ι} {sign : Bool}
    (hp : 0 < p.val) {j r : Fin m} {z : ℂ} {W : ℝ}
    (hjp : j ≤ p) (hpr : p ≤ r)
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (herror : (A.test i).geometry.error.value z.re ≤ 1)
    (hheight : |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re) :
    |(((A.test i).geometry.determination sign j).logarithm r z).im| ≤
      4 * W / (1 + precedingSlope (A.test i).path p hp z.re) := by
  let P := (A.test i).path
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hrate (l : Fin m) : 0 < P.rate l z.re :=
    (A.test i).geometry.rates_positive sign l z.re
      (by rwa [(A.test i).geometry.common_start])
  have horder : P.rate r z.re ≤ P.rate p z.re := by
    rcases eq_or_lt_of_le hpr with rfl | hlt
    · exact le_rfl
    · exact ((A.test i).geometry.real_rate_order sign j p r z.re hz.1 hlt).le
  have hlinear := (mul_le_mul_of_nonneg_left horder (abs_nonneg z.im)).trans
    (tube_current_angle_le (hrate (previousLevel p hp)) (hrate p) hheight)
  have happrox := (A.test i).geometry.angular_imaginary sign j r z (hjp.trans hpr) hz
  have htriangle := abs_add_le
    ((((A.test i).geometry.determination sign j).logarithm r z).im - z.im * P.rate r z.re)
    (z.im * P.rate r z.re)
  rw [sub_add_cancel, abs_mul, abs_of_pos (hrate r)] at htriangle
  have hpay := mul_le_mul_of_nonneg_right herror (mul_nonneg (abs_nonneg z.im) (hrate r).le)
  have hphase : |(((A.test i).geometry.determination sign j).logarithm r z).im| ≤
      2 * (|z.im| * P.rate r z.re) := by
    nlinarith only [happrox, htriangle, hpay]
  exact (hphase.trans (mul_le_mul_of_nonneg_left hlinear (by norm_num))).trans_eq
    (by dsimp only [P, precedingSlope, precedingGapSpeed]; ring)

/-- One numerical threshold and slope cutoff make every original retained
phase as small as prescribed throughout the whole preceding tube. -/
theorem exists_band_retained_tube_phase_threshold (base : CoupledFarThreshold G)
    {W θ : ℝ} (hW : 0 < W) (hθ : 0 < θ) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (j r : Fin m) (z : ℂ), j ≤ p → p ≤ r →
        z ∈ ((A.test i).geometry.room sign j).domain →
        far.threshold.Ready (A.test i).path z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        |(((A.test i).geometry.determination sign j).logarithm r z).im| ≤ θ := by
  obtain ⟨far, hbase, hgeometry⟩ := Hilbert16.PackageProofs.SourceEnvelope.exists_coupled_threshold_error_and_height base zero_lt_one
  let M : ℝ := max 1 (max (64 * W) (4 * W / θ))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM64 : 64 * W ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMpay : 4 * W / θ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨far, M, (mul_pos (by norm_num : (0 : ℝ) < 64) hW).trans_le hM64,
    hM64, hbase, ?_⟩
  intro i sign hp j r z hjp hpr hz hready hslope hheight
  have herror := (hgeometry i z.re hready
    ((A.test i).geometry.commonStart_lt_of_mem_room hz)).1
  have hphase := band_retained_phase_le_on_preceding_tube hp hjp hpr hz herror hheight
  have hden : 0 < 1 + precedingSlope (A.test i).path p hp z.re := by
    linarith only [hM1, hslope]
  apply hphase.trans
  apply (div_le_iff₀ hden).mpr
  have hpay := (div_le_iff₀ hθ).mp hMpay
  have hmono := mul_le_mul_of_nonneg_right hslope hθ.le
  nlinarith only [hpay, hmono, hθ]

/-- A unit retained phase gives a fixed real-scale lower bound without
a polynomial buffer loss. -/
theorem band_scale_re_ge_of_unit_phase {i : ι} {sign : Bool} {j r : Fin m} {z : ℂ}
    (hjr : j ≤ r) (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (herror : (A.test i).geometry.error.value z.re ≤ 1)
    (hphase : |(((A.test i).geometry.determination sign j).logarithm r z).im| ≤ 1) :
    Real.exp ((A.test i).path.referenceLog r z.re - 1) / 2 ≤
      (((A.test i).geometry.determination sign j).scale r z).re := by
  let L := ((A.test i).geometry.determination sign j).logarithm r z
  have hcos : (1 : ℝ) / 2 ≤ Real.cos L.im := by
    have h := abs_le.mp hphase
    dsimp only [L]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := L.im)]
  have hreal := (abs_le.mp ((A.test i).geometry.angular_real sign j r z hjr hz)).1
  have hexp : Real.exp ((A.test i).path.referenceLog r z.re - 1) ≤ Real.exp L.re := by
    apply Real.exp_le_exp.mpr
    dsimp only [L]
    linarith only [hreal, herror]
  change _ ≤ (Complex.exp L).re
  rw [Complex.exp_re]
  have hmul := mul_le_mul_of_nonneg_left hcos (Real.exp_pos L.re).le
  linarith only [hexp, hmul]

/-- Original dependent cutoff logarithms with a later first positive child
retain a common positive fraction of their real reference values. -/
theorem exists_later_child_log_reference_threshold (base : CoupledFarThreshold G)
    {W : ℝ} (hW : 0 < W) :
    ∃ c : ℝ, 0 < c ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (j r child : Fin m) (z : ℂ),
        j ≤ p → p ≤ child → r ∉ Set.range F.freeNode → 0 < F.coefficient r child →
        (∀ l, l < child → F.coefficient r l = 0) →
        z ∈ ((A.test i).geometry.room sign j).domain →
        far.threshold.Ready (A.test i).path z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        c * (A.test i).path.referenceLog r z.re ≤
          (((A.test i).geometry.determination sign j).logarithm r z).re := by
  classical
  obtain ⟨a, ha, hcoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨δ, hδ, htolerance⟩ := exists_coefficient_tail_tolerance F.coefficient
  let S : ℝ := ∑ r, ∑ l, |F.coefficient r l|
  have hS : 0 ≤ S := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  let c := a * Real.exp (-1) / (8 * (1 + S))
  have hc : 0 < c := div_pos (mul_pos ha (Real.exp_pos _)) (by positivity)
  let H : ℝ := (R.taylorOrder + 2 : ℝ) * A.commonBound
  let level := max 1 (max (2 - Real.log (δ / 2)) ((H + 2 * c * A.commonBound) / c))
  let reference := enlargeCoupledFarThreshold base level
  obtain ⟨geometry, hreferenceReady, hgeometryData⟩ :=
    Hilbert16.PackageProofs.SourceEnvelope.exists_coupled_threshold_error_and_height reference zero_lt_one
  obtain ⟨far, M, hM, hM64, hgeometryReady, hphase⟩ :=
    exists_band_retained_tube_phase_threshold geometry hW zero_lt_one
  refine ⟨c, hc, far, M, hM, hM64,
    fun i u h => raiseComparisonThreshold_ready_base
      (hreferenceReady i u (hgeometryReady i u h)), ?_⟩
  intro i sign hp j r child z hjp hpchild hr hpositive hbefore hz hready hslope hheight
  let P := (A.test i).path
  let D := (A.test i).geometry.determination sign j
  let x : Fin m → ℝ := fun l => (D.scale l z).re
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hgeometryCenter := hgeometryReady i z.re hready
  have hreferenceCenter := hreferenceReady i z.re hgeometryCenter
  have hlogfloor (l : Fin m) : level ≤ P.referenceLog l z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons l
    have h := raiseComparisonThreshold_level hreferenceCenter he
    rwa [hexpr] at h
  have horder := referenceLog_antitone_of_enlarged_ready base
    (zero_le_one.trans (le_max_left _ _)) hreferenceCenter
  have hgeometry : (A.test i).geometry.error.value z.re ≤ 1 ∧ |z.im| ≤ 1 := by
    have hdata := hgeometryData i z.re hgeometryCenter
      ((A.test i).geometry.commonStart_lt_of_mem_room hz)
    exact ⟨hdata.1, hdata.2 sign j z rfl hz⟩
  have hchildphase := hphase i sign hp j child z hjp hpchild hz hready hslope hheight
  have hleading := band_scale_re_ge_of_unit_phase (hjp.trans hpchild) hz hgeometry.1 hchildphase
  have hx (l : Fin m) (hcl : child ≤ l) : 0 ≤ x l := by
    have hbuf := (A.test i).geometry.retained_buffer sign j l z ((hjp.trans hpchild).trans hcl) hz
    have hf := (A.test i).geometry.reference_positive sign j l z.re hz.1
    exact (div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)).trans hbuf
  have htail (l : Fin m) (hcl : child < l) : x l ≤ δ * x child := by
    have hgap : 2 - Real.log (δ / 2) ≤ P.referenceLog child z.re - P.referenceLog l z.re := by
      obtain ⟨e, he, hexpr⟩ := A.gap_comparisons child l hcl
      have h := raiseComparisonThreshold_level hreferenceCenter he
      rw [hexpr] at h
      dsimp only [RateExpression.eval] at h
      have hlevel : 2 - Real.log (δ / 2) ≤ level :=
        (le_max_left _ _).trans (le_max_right _ _)
      linarith only [h, hlevel]
    have hre := (abs_le.mp ((A.test i).geometry.angular_real sign j l z
      ((hjp.trans hpchild).trans hcl.le) hz)).2
    have hupper : x l ≤ Real.exp (P.referenceLog l z.re + 1) := by
      calc
        _ ≤ ‖D.scale l z‖ := Complex.re_le_norm _
        _ = Real.exp (D.logarithm l z).re := by rw [BandDetermination.scale, Complex.norm_exp]
        _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [P, D]; linarith only [hre, hgeometry.1])
    have hexp : Real.exp (P.referenceLog l z.re + 1) ≤
        δ * (Real.exp (P.referenceLog child z.re - 1) / 2) := by
      calc
        _ ≤ Real.exp (Real.log (δ / 2) + (P.referenceLog child z.re - 1)) :=
          Real.exp_le_exp.mpr (by linarith only [hgap])
        _ = _ := by rw [Real.exp_add, Real.exp_log (half_pos hδ)]; ring
    exact (hupper.trans hexp).trans (mul_le_mul_of_nonneg_left hleading hδ.le)
  have hsum := affine_sum_ge_half_leading (F.coefficient r) x child hδ.le hbefore hx htail
    (htolerance r child hpositive)
  have hbackground := controlled_background_norm_le A (r := r) hz hgeometry.2
  have hbg : -H ≤ (D.background z r).re :=
    (neg_le_neg hbackground).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  have hloglower : a / 4 * Real.exp (P.referenceLog child z.re - 1) - H ≤
      (D.logarithm r z).re := by
    have hcoeffleading := mul_le_mul_of_nonneg_right (hcoeff r child hpositive)
      (Real.exp_pos (P.referenceLog child z.re - 1)).le
    have hpay := mul_le_mul_of_nonneg_left hleading (half_pos hpositive).le
    have heq := dependent_real_equation (A.test i).geometry hz hr
    change (D.logarithm r z).re = (∑ l, F.coefficient r l * x l) + (D.background z r).re at heq
    linarith only [hsum, hpay, hcoeffleading, hbg, heq]
  have href := dependent_referenceLog_le_exp_leading A (j := j) (sign := sign) hu hr hbefore horder
  have hrow : (∑ l, |F.coefficient r l|) ≤ S :=
    Finset.single_le_sum (f := fun r : Fin m => ∑ l : Fin m, |F.coefficient r l|)
      (fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ r)
  have hrefupper : P.referenceLog r z.re ≤ S * Real.exp (P.referenceLog child z.re) + A.commonBound :=
    href.trans (add_le_add (mul_le_mul_of_nonneg_right hrow (Real.exp_pos _).le) le_rfl)
  have hcS : 2 * c * S ≤ a * Real.exp (-1) / 4 := by
    have heq : c * (8 * (1 + S)) = a * Real.exp (-1) := div_mul_cancel₀ _ (by positivity)
    nlinarith only [heq, hc.le]
  have hrefpay := mul_le_mul_of_nonneg_left hrefupper (show 0 ≤ 2 * c by positivity)
  have hscalePay := mul_le_mul_of_nonneg_right hcS (Real.exp_pos (P.referenceLog child z.re)).le
  have hexp : Real.exp (P.referenceLog child z.re - 1) =
      Real.exp (-1) * Real.exp (P.referenceLog child z.re) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfloor : H + 2 * c * A.commonBound ≤ c * P.referenceLog r z.re := by
    have hlevel : (H + 2 * c * A.commonBound) / c ≤ level :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h := (div_le_iff₀ hc).mp (hlevel.trans (hlogfloor r))
    linarith only [h]
  rw [hexp] at hloglower
  nlinarith only [hloglower, hrefpay, hscalePay, hfloor]

end Hilbert16.PackageProofs.WideRectangleUpgrade
