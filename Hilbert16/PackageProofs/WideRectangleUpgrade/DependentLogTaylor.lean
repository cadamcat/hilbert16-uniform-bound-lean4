import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.SourceRatios.ProxyPhaseStrip
import Hilbert16.PackageProofs.SourceRatios.QuadraticBackground
import Hilbert16.PackageProofs.SourceRatios.RealRateIdentities
import Hilbert16.PackageProofs.WeightedMaximum.NamedPieces
import Hilbert16.PackageProofs.WideRectangleUpgrade.DerivativeBudgets
import Hilbert16.PackageProofs.WideRectangleUpgrade.RawRateComparison
import Hilbert16.PackageProofs.WideRectangleUpgrade.RetainedScaleTaylor
/-!
# Quadratic control of dependent proxy logarithms

Band dependency identities retain the owning rate in the second derivative
budget. Convex interpolation and vertical continuity transfer this estimate
to the actual corrected logarithm, adding one absolute proxy correction.
Source: 02-flags.tex:338–407; 03-separation.tex:959–1001.
-/

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.HolomorphicProxies
open Hilbert16.PackageProofs.SourceRatios
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The raw logarithmic interpolation preserves any common band error
on the named interiors and collars. -/
theorem norm_rawLog_sub_le_on_named (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} {r : Fin m} {z t : ℂ} {M : ℝ}
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (hnamed : (∃ j : Fin m, j ≤ p ∧ z ∈ coupledInterior (A.test i).geometry sign j p) ∨
      ∃ j : Fin m, j < p ∧ z ∈ ((A.test i).geometry.room sign j).collar)
    (hband : ∀ j : Fin m, j ≤ p → z ∈ ((A.test i).geometry.room sign j).domain →
      ‖((A.test i).geometry.determination sign j).logarithm r z - t‖ ≤ M) :
    ‖B.rawLog i r z - t‖ ≤ M := by
  rcases hnamed with ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · rw [B.raw_log_piece i sign j r z hjp hpiece hz]
    exact hband j hjp hpiece.1
  · have hnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    have hnextBand := (collar_inward_next (A.test i).geometry hnext hcollar).1
    have hnextp : (⟨j.val + 1, hnext⟩ : Fin m) ≤ p := Nat.succ_le_of_lt hj
    obtain ⟨θ, hθ, heq⟩ := ((G.packet i sign).joinRule j hj).real_range z hcollar
    rw [B.raw_log_join i sign j hj r z hcollar hz, ← heq]
    exact norm_affine_interpolation_sub_le hθ (hband j hj.le hcollar.1)
      (hband ⟨j.val + 1, hnext⟩ hnextp hnextBand)

/-- A continuous error bound on a local open subset transfers from all
original bands to the corrected logarithm, including collar endpoints. -/
theorem norm_proxy_logarithm_sub_le_of_band_bounds (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} (hindex : p ≤ r ∨ r.val + 1 = p.val)
    {U : Set ℂ} (hU : IsOpen U) (hsub : U ⊆ B.domain i)
    {target : ℂ → ℂ} {bound : ℂ → ℝ}
    (htarget : ContinuousOn target U) (hbound : ContinuousOn bound U)
    {z : ℂ} (hz : z ∈ U)
    (hband : ∀ w ∈ U, w.re = z.re → ∀ (sign : Bool) (j : Fin m), j ≤ p →
      w ∈ ((A.test i).geometry.room sign j).domain →
      ‖((A.test i).geometry.determination sign j).logarithm r w - target w‖ ≤ bound w) :
    ‖B.logarithm i r z - target z‖ ≤ bound z + B.error.value z.re := by
  let f : ℂ → ℝ := fun w => bound w + B.error.value z.re - ‖B.logarithm i r w - target w‖
  have hlog : ContinuousOn (B.logarithm i r) U :=
    ((B.logarithm_holomorphic i r hindex).continuousOn.mono subset_closure).mono hsub
  have hf : ContinuousOn f U := (hbound.add continuousOn_const).sub ((hlog.sub htarget).norm)
  have h : 0 ≤ f z := by
    apply Hilbert16.PackageProofs.WeightedMaximum.le_of_vertical_compl_finite hU hf hz
      (Hilbert16.PackageProofs.WeightedMaximum.collarEndpointHeights (A.test i).geometry z.re)
      (Set.finite_range _)
    intro w hw hreal hnot
    obtain ⟨sign, hsign⟩ := hsub hw
    have hne (j : Fin m) (_hjp : j < p) :
        signedHeight sign w ≠ ((A.test i).geometry.room sign j).good w.re -
          ((A.test i).geometry.room sign j).collarWidth w.re ∧
        signedHeight sign w ≠ ((A.test i).geometry.room sign j).good w.re +
          ((A.test i).geometry.room sign j).collarWidth w.re := by
      constructor
      · intro heq
        apply hnot
        refine ⟨(sign, j, false), ?_⟩
        rw [← hreal]
        cases sign <;> simp [signedHeight, lateralSign] at heq ⊢ <;> linarith
      · intro heq
        apply hnot
        refine ⟨(sign, j, true), ?_⟩
        rw [← hreal]
        cases sign <;> simp [signedHeight, lateralSign] at heq ⊢ <;> linarith
    have hnamed := Hilbert16.PackageProofs.WeightedMaximum.coupledDomain_cover_away_endpoints
      (A.test i).geometry ((B.narrowing i).coupled_subset sign hsign) hne
    have hraw := norm_rawLog_sub_le_on_named B hsign hnamed (hband w hw hreal sign)
    have h := (norm_sub_le_norm_sub_add_norm_sub (B.logarithm i r w) (B.rawLog i r w)
      (target w)).trans (add_le_add (B.logarithm_approximation i r w hindex ⟨sign, hsign⟩) hraw)
    rw [hreal] at h
    dsimp only [f]
    linarith
  exact sub_nonneg.mp h

/-- The fixed dependent-coordinate constant retains the quadratic
background contribution as well as all weighted child errors. -/
def dependentTaylorConstant (A : ControlledPacketTests F b R ι) : ℝ :=
  6 * retainedTaylorConstant A + (R.taylorOrder + 1) * A.commonBound

theorem dependentTaylorConstant_positive : 0 < dependentTaylorConstant A := by
  have hK := retainedTaylorConstant_positive (A := A)
  have hA := A.commonBound_positive
  unfold dependentTaylorConstant
  positivity

/-- Weighted child Taylor errors pass through the actual raw triangular
logarithm. Both derivative budgets keep each child's own scale and rate. -/
theorem norm_band_dependent_log_remainder_le_with_owner {i : ι} {sign : Bool} {j r owner : Fin m}
    (hr : r ∉ Set.range F.freeNode) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    {K ε δ : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hfirst : (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
      (A.test i).path.rate l z.re) ≤ 6 * (A.test i).path.rate r z.re)
    (hsecond : (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
      (A.test i).path.rate l z.re ^ 2) ≤ 6 * (A.test i).path.rate r z.re * (A.test i).path.rate owner z.re)
    (hbackground : ‖((A.test i).geometry.determination sign j).background z r -
      ((A.test i).path.referenceBackground z.re r : ℂ) - Complex.I * (z.im : ℂ) *
        ((deriv (fun u : ℝ => (A.test i).path.referenceBackground u r) z.re : ℝ) : ℂ)‖ ≤
      δ * |z.im| * (A.test i).path.rate r z.re)
    (hscale : ∀ l, r < l →
      ‖((A.test i).geometry.determination sign j).scale l z - ((A.test i).path.scale l z.re : ℂ) -
        Complex.I * (z.im : ℂ) *
          (((A.test i).path.scale l z.re * (A.test i).path.rate l z.re : ℝ) : ℂ)‖ ≤
        K * z.im ^ 2 * (A.test i).path.scale l z.re * (A.test i).path.rate l z.re ^ 2 +
          ε * |z.im| * (A.test i).path.scale l z.re * (A.test i).path.rate l z.re) :
    ‖((A.test i).geometry.determination sign j).logarithm r z -
      ((A.test i).path.referenceLog r z.re : ℂ) -
      Complex.I * (z.im : ℂ) * ((A.test i).path.rate r z.re : ℂ)‖ ≤
      6 * K * z.im ^ 2 * (A.test i).path.rate r z.re * (A.test i).path.rate owner z.re +
        (6 * ε + δ) * |z.im| * (A.test i).path.rate r z.re := by
  classical
  let P := (A.test i).path
  let D := (A.test i).geometry.determination sign j
  let e : Fin m → ℂ := fun l => D.scale l z - (P.scale l z.re : ℂ) -
    Complex.I * (z.im : ℂ) * ((P.scale l z.re * P.rate l z.re : ℝ) : ℂ)
  let bg : ℂ := D.background z r - (P.referenceBackground z.re r : ℂ) -
    Complex.I * (z.im : ℂ) * ((deriv (fun u : ℝ => P.referenceBackground u r) z.re : ℝ) : ℂ)
  have hterms (l : Fin m) : ‖(F.coefficient r l : ℂ) * e l‖ ≤
      K * z.im ^ 2 * (|F.coefficient r l| * P.scale l z.re * P.rate l z.re ^ 2) +
        ε * |z.im| * (|F.coefficient r l| * P.scale l z.re * P.rate l z.re) := by
    by_cases hl : l ≤ r
    · simp only [F.triangular r l hl, Complex.ofReal_zero, zero_mul, norm_zero, abs_zero,
        mul_zero, add_zero, le_refl]
    · have h := mul_le_mul_of_nonneg_left (hscale l (lt_of_not_ge hl)) (abs_nonneg (F.coefficient r l))
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_add] using
        h.trans_eq (by dsimp only [e, P, D]; ring)
  have hsum : ‖∑ l, (F.coefficient r l : ℂ) * e l‖ ≤
      6 * K * z.im ^ 2 * P.rate r z.re * P.rate owner z.re + 6 * ε * |z.im| * P.rate r z.re := by
    calc
      _ ≤ ∑ l, ‖(F.coefficient r l : ℂ) * e l‖ := norm_sum_le _ _
      _ ≤ ∑ l, (K * z.im ^ 2 * (|F.coefficient r l| * P.scale l z.re * P.rate l z.re ^ 2) +
          ε * |z.im| * (|F.coefficient r l| * P.scale l z.re * P.rate l z.re)) :=
        Finset.sum_le_sum fun l _ => hterms l
      _ = K * z.im ^ 2 * (∑ l, |F.coefficient r l| * P.scale l z.re * P.rate l z.re ^ 2) +
          ε * |z.im| * (∑ l, |F.coefficient r l| * P.scale l z.re * P.rate l z.re) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_left hsecond (mul_nonneg hK (sq_nonneg z.im))
        have h₂ := mul_le_mul_of_nonneg_left hfirst (mul_nonneg hε (abs_nonneg z.im))
        dsimp only [P]
        nlinarith only [h₁, h₂]
  have hpath := Hilbert16.PackageProofs.SourceEnvelope.path_start_lt_of_band_mem (A.test i).geometry hz
  have hvalue : (P.referenceLog r z.re : ℂ) =
      (∑ l, (F.coefficient r l : ℂ) * (P.scale l z.re : ℂ)) + (P.referenceBackground z.re r : ℂ) := by
    rw [P.dependent_agreement r z.re hpath hr]
    simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
      FreePath.scale, Complex.ofReal_exp]
  have hrate : (P.rate r z.re : ℂ) =
      (∑ l, (F.coefficient r l : ℂ) * ((P.scale l z.re * P.rate l z.re : ℝ) : ℂ)) +
        ((deriv (fun u : ℝ => P.referenceBackground u r) z.re : ℝ) : ℂ) := by
    rw [path_rate_dependent_identity P r hr hpath]
    simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, mul_assoc]
  have heq : D.logarithm r z - (P.referenceLog r z.re : ℂ) -
      Complex.I * (z.im : ℂ) * (P.rate r z.re : ℂ) =
      (∑ l, (F.coefficient r l : ℂ) * e l) + bg := by
    rw [D.dependency_identity z ((A.test i).geometry.domain_inside sign j hz) r hr,
      hvalue, hrate]
    simp only [e, bg, BandDetermination.scale, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.mul_sum]
    have hcomm : (∑ l, (F.coefficient r l : ℂ) * (Complex.I * (z.im : ℂ) *
        ((P.scale l z.re * P.rate l z.re : ℝ) : ℂ))) =
        ∑ l, Complex.I * (z.im : ℂ) * ((F.coefficient r l : ℂ) *
          ((P.scale l z.re * P.rate l z.re : ℝ) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [hcomm]
    ring
  rw [heq]
  have h := (norm_add_le _ _).trans (add_le_add hsum hbackground)
  exact h.trans_eq (by ring)

/-- One common threshold supplies the actual dependent logarithm's
quadratic estimate on every local retained-rate strip. The strict strip
leaves the open neighborhood needed to include all collar endpoints. -/
theorem exists_dependent_proxy_quadratic_taylor_threshold (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r : Fin m) (hp : 0 < p.val) (z : ℂ), p.val ≤ r.val + 1 →
        r ∉ Set.range F.freeNode → z ∈ B.domain i → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        |z.im| < 1 / (32 * (A.test i).path.rate p z.re) →
        ‖B.logarithm i r z - ((A.test i).path.referenceLog r z.re : ℂ) -
          Complex.I * (z.im : ℂ) * ((A.test i).path.rate r z.re : ℂ)‖ ≤
          dependentTaylorConstant A * z.im ^ 2 * (A.test i).path.rate r z.re *
            (A.test i).path.rate p z.re + B.error.value z.re := by
  obtain ⟨band, hbase, hrates, hband⟩ := exists_retained_band_quadratic_taylor_threshold Q base
  obtain ⟨far, hbandReady, hbudget⟩ := exists_dependent_rate_power_budget_threshold band
  refine ⟨far, fun i u h => hbase i u (hbandReady i u h), ?_⟩
  intro i r hp z hindex hr hz hready hmargin hheight
  let U := B.domain i ∩ {w : ℂ | |w.im| < 1 / (32 * (A.test i).path.rate p z.re)}
  have hU : IsOpen U := (B.domain_open i).inter (isOpen_lt Complex.continuous_im.abs continuous_const)
  let target : ℂ → ℂ := fun w => ((A.test i).path.referenceLog r z.re : ℂ) +
    Complex.I * (w.im : ℂ) * ((A.test i).path.rate r z.re : ℂ)
  let bound : ℂ → ℝ := fun w => dependentTaylorConstant A * w.im ^ 2 *
    (A.test i).path.rate r z.re * (A.test i).path.rate p z.re
  have hlogIndex : p ≤ r ∨ r.val + 1 = p.val := by
    by_cases h : p ≤ r
    · exact Or.inl h
    · right; change ¬ p.val ≤ r.val at h; omega
  have h := norm_proxy_logarithm_sub_le_of_band_bounds B hlogIndex hU (fun _ hw => hw.1)
    (target := target) (bound := bound)
    (by dsimp only [target]; fun_prop) (by dsimp only [bound]; fun_prop) (z := z) ⟨hz, hheight⟩ (by
      intro w hw hreal sign j hj hwj
      have hbr := hbandReady i z.re hready
      have hu : (A.test i).geometry.commonStart < w.re := by
        simpa only [(A.test i).geometry.common_start] using hwj.1
      have hreadyW : far.threshold.Ready (A.test i).path w.re := by rwa [hreal]
      have hfirst := hbudget i r p 0 w.re hu hreadyW hr hindex
      have hsecond := hbudget i r p 1 w.re hu hreadyW hr hindex
      simp only [Nat.zero_add, pow_one, pow_zero, mul_one] at hfirst
      simp only [Nat.reduceAdd, pow_one] at hsecond
      have hrateR := hrates i w.re (hbandReady i w.re hreadyW) r
      have hrateP := hrates i w.re (hbandReady i w.re hreadyW) p
      have hheightW : |w.im| ≤ 1 / (32 * (A.test i).path.rate p w.re) := by
        rw [hreal]; exact hw.2.le
      have hv1 : |w.im| ≤ 1 := hheightW.trans ((div_le_one (by linarith :
        0 < 32 * (A.test i).path.rate p w.re)).mpr (by linarith))
      let Cbg : ℝ := (R.taylorOrder + 1) * A.commonBound
      have hCbg : 0 ≤ Cbg := by have := A.commonBound_positive; dsimp only [Cbg]; positivity
      have hbg0 := Hilbert16.PackageProofs.SourceRatios.norm_band_background_quadratic_remainder_le
        ((by norm_num : 1 ≤ 2).trans (Q.taylor_order hp)) i sign j r hwj hv1
      have hbg : ‖((A.test i).geometry.determination sign j).background w r -
          ((A.test i).path.referenceBackground w.re r : ℂ) - Complex.I * (w.im : ℂ) *
            ((deriv (fun u => (A.test i).path.referenceBackground u r) w.re : ℝ) : ℂ)‖ ≤
          (Cbg * |w.im|) * |w.im| * (A.test i).path.rate r w.re := by
        have hpay := mul_le_mul_of_nonneg_left hrateR (mul_nonneg hCbg (sq_nonneg w.im))
        calc
          _ ≤ Cbg * w.im ^ 2 := hbg0
          _ ≤ (Cbg * w.im ^ 2) * (A.test i).path.rate r w.re := by
            simpa only [mul_one] using hpay
          _ = _ := by rw [← sq_abs]; ring
      have hlinear := norm_band_dependent_log_remainder_le_with_owner hr hwj
        (retainedTaylorConstant_positive (A := A)).le (by norm_num : (0 : ℝ) ≤ 0)
        hfirst hsecond hbg (fun l hl => by
          have hpl : p ≤ l := by change p.val ≤ l.val; change r.val < l.val at hl; omega
          have hraw := hband i sign j l hp w hj hpl hwj (hbandReady i w.re hreadyW)
            (by rwa [hreal]) hheightW
          simpa only [zero_mul, add_zero] using hraw)
      simp only [mul_zero, zero_mul, zero_add] at hlinear
      have habs : (Cbg * |w.im|) * |w.im| = Cbg * w.im ^ 2 := by
        rw [mul_assoc, ← pow_two, sq_abs]
      rw [habs] at hlinear
      have hpay := mul_le_mul_of_nonneg_left hrateP
        (mul_nonneg (mul_nonneg hCbg (sq_nonneg w.im)) (by linarith : 0 ≤ (A.test i).path.rate r w.re))
      have hfinal : ‖((A.test i).geometry.determination sign j).logarithm r w -
          ((A.test i).path.referenceLog r w.re : ℂ) - Complex.I * (w.im : ℂ) *
            ((A.test i).path.rate r w.re : ℂ)‖ ≤
          dependentTaylorConstant A * w.im ^ 2 * (A.test i).path.rate r w.re *
            (A.test i).path.rate p w.re := by
        dsimp only [dependentTaylorConstant]
        dsimp only [Cbg] at hlinear hpay
        nlinarith only [hlinear, hpay]
      simpa only [target, bound, sub_add_eq_sub_sub, hreal] using hfinal)
  simpa only [target, bound, sub_add_eq_sub_sub] using h

end Hilbert16.PackageProofs.WideRectangleUpgrade
