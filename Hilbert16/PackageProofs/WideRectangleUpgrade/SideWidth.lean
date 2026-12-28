import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SubtractiveBarrier
import Hilbert16.PackageProofs.SourceRatios.SideStripCoverage
import Hilbert16.PackageProofs.WideRectangleUpgrade.ProxySides
/-!
# Uniform width of the actual proxy domain

The defining barrier vanishes at the actual sides. A central phase and
small later-scale tail therefore force a reciprocal-current-rate width.
One common numerical threshold admits every fixed preceding-rate tube.
Source: 03-separation.tex:321–433,959–1012.
-/

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.HolomorphicProxies
open Hilbert16.PackageProofs.SourceRatios
  (mem_coupledDomain_of_nonneg_height_lt_side outerSideStrip_subset_fullCoupledDomain)
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A central phase and a small later-scale tail make the power barrier
strictly positive, with a fixed margin independent of its power. -/
theorem re_barrier_pos_of_central_phase {d : ℕ} (q : Fin d)
    (scale : Fin d → ℂ) (L : ℂ) {W K : ℝ}
    (hidentity : Complex.exp L = scale q) (hL : 16 ≤ L.re)
    (hphase : |L.im| ≤ 1) (hW : 0 ≤ W) (hK : 1 ≤ K)
    (htail : W * (∑ r ∈ Finset.univ.filter (q < ·), ‖scale r‖) ≤ ‖scale q‖ / 4) :
    0 < (scale q - (W : ℂ) * ∑ r ∈ Finset.univ.filter (q < ·), scale r -
      scale q / Complex.exp ((K : ℂ) * Complex.log L)).re := by
  have hnorm : 0 < ‖scale q‖ := by rw [← hidentity, Complex.norm_exp]; positivity
  have hcos : (1 : ℝ) / 2 ≤ Real.cos L.im := by
    have h := abs_le.mp hphase
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := L.im)]
  have hreal : ‖scale q‖ / 2 ≤ (scale q).re := by
    rw [← hidentity, Complex.norm_exp, Complex.exp_re]
    nlinarith [Real.exp_pos L.re]
  have htailNorm : ‖(W : ℂ) * ∑ r ∈ Finset.univ.filter (q < ·), scale r‖ ≤ ‖scale q‖ / 4 := by
    rw [norm_mul, Complex.norm_of_nonneg hW]
    exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hW).trans htail
  have hquotient : ‖scale q / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤ ‖scale q‖ / 16 := by
    have heq : scale q / Complex.exp ((K : ℂ) * Complex.log L) = scale q * inverseLogPower K L := by
      rw [inverseLogPower, neg_mul, Complex.exp_neg]
      ring
    rw [heq, norm_mul]
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left (norm_inverseLogPower_le hK hL) (norm_nonneg (scale q))
  have htailReal := (Complex.re_le_norm _).trans htailNorm
  have hquotientReal := (Complex.re_le_norm _).trans hquotient
  simp only [Complex.sub_re]
  linarith

/-- Original small errors and large retained gaps give a uniform
reciprocal-current-rate lower bound for both actual outer sides. -/
theorem proxy_side_width_of_numerical_bounds (B : CoupledProxyFamily G)
    (i : ι) (sign : Bool) {u : ℝ}
    (hu : (B.narrowing i).geometry.commonStart < u)
    (hgeometry : (A.test i).geometry.error.value u ≤ 1)
    (hproxy : B.error.value u ≤ 1 / 4)
    (hreference : 18 ≤ (A.test i).path.referenceLog p u)
    (hgap : ∀ r : Fin m, p < r → 3 + Real.log (8 * (1 + |B.sideWeight| * (m : ℝ))) ≤
      (A.test i).path.referenceLog p u - (A.test i).path.referenceLog r u) :
    1 / (4 * (A.test i).path.rate p u) ≤
      (((B.narrowing i).geometry.room sign p).side u) := by
  let geometry := (B.narrowing i).geometry
  let z := atHeight sign u ((geometry.room sign p).side u)
  let D : ℝ := 1 + |B.sideWeight| * (m : ℝ)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hroom : (geometry.room sign p).start < u := by rwa [geometry.common_start]
  have hrate := geometry.rates_positive sign p u hroom
  have hside : 0 < (geometry.room sign p).side u := by
    have hgood := ((geometry.room sign p).collar_small u hroom).1
    have horder := (geometry.room sign p).ordered u hroom
    have hc := (geometry.room sign p).collar_positive u hroom
    have hs := (geometry.room sign p).side_positive u hroom
    linarith
  obtain ⟨hidentity, hreal, hphase, hnorm, hzero⟩ := proxy_side_estimates B i sign hu hgeometry
  have hL : 16 ≤ (B.logarithm i p z).re := by dsimp only [z, geometry]; linarith
  have hrealRay : (u : ℂ) ∈ coupledDomain geometry sign p :=
    mem_coupledDomain_of_nonneg_height_lt_side geometry
      (by simpa only [Complex.ofReal_re] using hu)
      (by simp only [signedHeight, Complex.ofReal_im, mul_zero, le_refl])
      (by simpa only [signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero] using hside)
  obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hrealRay
  have hstart : (A.test i).geometry.commonStart < u := by
    simpa only [(A.test i).geometry.common_start, Complex.ofReal_re] using hband.1
  have horiginal : ((A.test i).geometry.room true p).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hnormPositive : 0 < ‖B.scale i p z‖ := by
    rw [← hidentity p le_rfl, Complex.norm_exp]
    positivity
  let M := ‖B.scale i p z‖ / (4 * D)
  have hM : 0 ≤ M := (div_pos hnormPositive (by positivity)).le
  have htailTerm (r : Fin m) (hr : p < r) : ‖B.scale i r z‖ ≤ M := by
    have hfr := (A.test i).geometry.reference_positive true p r u horiginal
    have hE : 1 ≤ Real.exp ((A.test i).path.referenceLog r u + 1) := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show 0 ≤ _ by linarith)
    have hbound : ‖B.scale i r z‖ ≤ 2 * Real.exp ((A.test i).path.referenceLog r u + 1) := by
      have h := (hnorm r hr.le).trans (add_le_add
        (Real.exp_le_exp.mpr (by linarith : (A.test i).path.referenceLog r u +
          (A.test i).geometry.error.value u ≤ (A.test i).path.referenceLog r u + 1)) hproxy)
      change ‖B.scale i r z‖ ≤ _ at h
      linarith
    apply (le_div_iff₀ (show 0 < 4 * D by positivity)).mpr
    calc
      _ ≤ (2 * Real.exp ((A.test i).path.referenceLog r u + 1)) * (4 * D) :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = Real.exp ((A.test i).path.referenceLog r u + 1 + Real.log (8 * D)) := by
        rw [Real.exp_add ((A.test i).path.referenceLog r u + 1) (Real.log (8 * D)),
          Real.exp_log (by positivity)]
        ring
      _ ≤ Real.exp ((A.test i).path.referenceLog p u - 2) :=
        Real.exp_le_exp.mpr (by have h := hgap r hr; change 3 + Real.log (8 * D) ≤ _ at h; linarith)
      _ ≤ ‖B.scale i p z‖ := by
        rw [← hidentity p le_rfl, Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        change _ ≤ (B.logarithm i p z).re at hreal
        linarith
  have hsum : (∑ r ∈ Finset.univ.filter (p < ·), ‖B.scale i r z‖) ≤ (m : ℝ) * M := by
    calc
      _ ≤ ∑ _r ∈ Finset.univ.filter (p < ·), M :=
        Finset.sum_le_sum (fun r hr => htailTerm r (Finset.mem_filter.mp hr).2)
      _ ≤ ∑ _r : Fin m, M := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => hM)
      _ = _ := by simp
  have hW : 0 ≤ geometry.sideWeight := geometry.sideWeight_positive.le
  have hWm : geometry.sideWeight * (m : ℝ) ≤ D := by
    have h := mul_le_mul_of_nonneg_right
      ((B.side_weight_bound i).trans (le_abs_self B.sideWeight)) (Nat.cast_nonneg m)
    dsimp only [D]
    linarith
  have htail : geometry.sideWeight * (∑ r ∈ Finset.univ.filter (p < ·), ‖B.scale i r z‖) ≤
      ‖B.scale i p z‖ / 4 := by
    calc
      _ ≤ geometry.sideWeight * ((m : ℝ) * M) := mul_le_mul_of_nonneg_left hsum hW
      _ = (geometry.sideWeight * (m : ℝ)) * M := by ring
      _ ≤ D * M := mul_le_mul_of_nonneg_right hWm hM
      _ = ‖B.scale i p z‖ / 4 := by dsimp only [M]; field_simp
  by_contra hsmall
  have hheight : (geometry.room sign p).side u * (A.test i).path.rate p u < 1 / 4 := by
    have h := (lt_div_iff₀ (show 0 < 4 * (A.test i).path.rate p u by positivity)).mp (lt_of_not_ge hsmall)
    nlinarith
  have him : |z.im| = (geometry.room sign p).side u := by
    dsimp only [z]
    rw [atHeight_im]
    cases sign <;> simp [lateralSign, abs_of_pos hside]
  have hphaseSmall : |(B.logarithm i p z).im| ≤ 1 := by
    have htriangle := abs_sub_le (B.logarithm i p z).im
      (z.im * (A.test i).path.rate p u) 0
    simp only [sub_zero, abs_mul, abs_of_pos hrate, him] at htriangle
    change |(B.logarithm i p z).im - z.im * (A.test i).path.rate p u| ≤ _ at hphase
    rw [him] at hphase
    have hpay := mul_le_mul_of_nonneg_right hgeometry
      (mul_nonneg hside.le hrate.le)
    nlinarith
  have hpositive := re_barrier_pos_of_central_phase p (B.scale i · z) (B.logarithm i p z)
    (hidentity p le_rfl) hL hphaseSmall hW
    (show 1 ≤ geometry.sidePower by linarith [geometry.sidePower_lower]) htail
  change 0 < B.x i z at hpositive
  change B.x i z = 0 at hzero
  linarith

/-- One permitted numerical threshold gives the same side-width bound
for every member and both sides, without controlling the narrowed epsilon. -/
theorem exists_proxy_side_width_threshold (B : CoupledProxyFamily G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → B.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign u, (B.narrowing i).geometry.commonStart < u →
        far.threshold.Ready (A.test i).path u →
        1 / (4 * (A.test i).path.rate p u) ≤
          (((B.narrowing i).geometry.room sign p).side u) := by
  obtain ⟨base, hbase, hgeometry⟩ := exists_coupled_threshold_error_and_height B.far zero_lt_one
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (B.error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))
  let gap := 3 + Real.log (8 * (1 + |B.sideWeight| * (m : ℝ)))
  let level := max 18 (max (Real.exp U) gap)
  let far := enlargeCoupledFarThreshold base level
  refine ⟨far, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign u hu hready
  have hpath := ((B.narrowing i).geometry.path_start).trans_lt hu
  have hcommon : (A.test i).geometry.commonStart < u :=
    (A.test i).geometry.commonStart_lt_of_mem_coupledDomain ((B.narrowing i).coupled_subset sign
      (real_mem_coupled_domain (B.narrowing i).geometry sign p u hu))
  have hgeometryBound := (hgeometry i u (raiseComparisonThreshold_ready_base hready) hcommon).1
  have hclock : Real.exp U ≤ Real.exp u := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (A.test i).path.smallestNode
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    change level ≤ (A.test i).path.referenceLog (A.test i).path.smallestNode u at h
    rw [(A.test i).path.smallest_log u hpath] at h
    exact ((le_max_left _ _).trans (le_max_right 18 (max (Real.exp U) gap))).trans h
  have hproxyBound := (hU u (Real.exp_le_exp.mp hclock)).le
  have hreference : 18 ≤ (A.test i).path.referenceLog p u := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact (le_max_left _ _).trans h
  apply proxy_side_width_of_numerical_bounds B i sign hu hgeometryBound hproxyBound hreference
  intro r hr
  obtain ⟨e, he, hexpr⟩ := A.gap_comparisons p r hr
  have h := raiseComparisonThreshold_level hready he
  rw [hexpr] at h
  dsimp only [RateExpression.eval] at h
  have hgapLevel : gap ≤ level := (le_max_right _ _).trans (le_max_right _ _)
  change 3 + Real.log (8 * (1 + |B.sideWeight| * (m : ℝ))) ≤ _
  dsimp only [gap] at hgapLevel
  linarith

/-- A large preceding slope admits the whole physical tube of any fixed
preceding-rate width into the actual full proxy domain. -/
theorem mem_proxy_domain_of_preceding_rate_tube (B : CoupledProxyFamily G)
    {i : ι} (hp : 0 < p.val) {W : ℝ} (hW : 0 < W) {z : ℂ}
    (hstart : (B.narrowing i).geometry.commonStart < z.re)
    (hsides : ∀ sign, 1 / (4 * (A.test i).path.rate p z.re) ≤
      (((B.narrowing i).geometry.room sign p).side z.re))
    (hslope : 8 * W ≤ precedingSlope (A.test i).path p hp z.re)
    (hheight : |z.im| < 2 * W / (A.test i).path.rate (previousLevel p hp) z.re) :
    z ∈ B.domain i := by
  have hroom : (((B.narrowing i).geometry.room true p)).start < z.re := by
    rwa [(B.narrowing i).geometry.common_start]
  have hrate := (B.narrowing i).geometry.rates_positive true p z.re hroom
  have hprevroom : (((B.narrowing i).geometry.room true (previousLevel p hp))).start < z.re := by
    rwa [(B.narrowing i).geometry.common_start]
  have hprev := (B.narrowing i).geometry.rates_positive true (previousLevel p hp) z.re hprevroom
  have hslopeMul := (le_div_iff₀ hrate).mp hslope
  dsimp only [precedingSlope, precedingGapSpeed] at hslopeMul
  have hwidth : 2 * W / (A.test i).path.rate (previousLevel p hp) z.re ≤
      1 / (4 * (A.test i).path.rate p z.re) := by
    apply (div_le_div_iff₀ hprev (show 0 < 4 * (A.test i).path.rate p z.re by positivity)).mpr
    nlinarith
  have hbound : |z.im| < 1 / (4 * (A.test i).path.rate p z.re) := hheight.trans_le hwidth
  apply outerSideStrip_subset_fullCoupledDomain (B.narrowing i).geometry p
  refine ⟨hstart, ?_, ?_⟩
  · have h := (abs_lt.mp hbound).1
    linarith [hsides false]
  · exact (abs_lt.mp hbound).2.trans_le (hsides true)

/-- The actual wide tube is admitted above one common far threshold and
one common slope cutoff, with its preceding coordinate already holomorphic. -/
theorem exists_proxy_preceding_rate_tube_threshold (B : CoupledProxyFamily G)
    (W : ℝ) (hW : 0 < W) :
    ∃ far : CoupledFarThreshold G, ∀ i (hp : 0 < p.val) z,
      (B.narrowing i).geometry.commonStart < z.re →
      far.threshold.Ready (A.test i).path z.re →
      8 * W ≤ precedingSlope (A.test i).path p hp z.re →
      |z.im| < 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
      z ∈ B.domain i := by
  obtain ⟨far, _, hside⟩ := exists_proxy_side_width_threshold B
  exact ⟨far, fun i hp z hstart hready hslope hheight =>
    mem_proxy_domain_of_preceding_rate_tube B hp hW hstart
      (fun sign => hside i sign z.re hstart hready) hslope hheight⟩

end Hilbert16.PackageProofs.WideRectangleUpgrade
