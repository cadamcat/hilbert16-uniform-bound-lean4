import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.ProxyIdentities
import Hilbert16.Separation.ProxyRemainder
import Hilbert16.Separation.RemainderOscillation
/-!
The actual triangular determinations agree exactly with their real
reference values. Raw coupled interpolations therefore have exact real
anchors, and their proxies incur only the absolute correction error.
The differentiated real dependency identifies the retained scale-rate sum.
Source: §2, lines 338–407; §3, lines 321–433 and 959–1001.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- The actual finite imaginary Taylor polynomial has its specified
constant value at height zero, including Taylor order zero. -/
theorem realTaylor_zero_height (N : ℕ) (reference : ℝ → ℂ) (u : ℝ) :
    realTaylor N reference u 0 = reference u := by
  unfold realTaylor
  rw [Finset.sum_eq_single 0]
  · simp [realJet]
  · intro h _ hne
    simp [zero_pow hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.succ_pos _)))

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- Each actual background equals its shared real reference wherever
the named band contains the real point. -/
theorem band_background_eq_reference_on_real (i : ι) (sign : Bool) (j r : Fin m)
    {u : ℝ} (hu : (u : ℂ) ∈ ((A.test i).geometry.room sign j).domain) :
    ((A.test i).geometry.determination sign j).background u r =
      ((A.test i).path.referenceBackground u r : ℂ) := by
  have h := norm_band_background_sub_realTaylor i sign j r hu
  simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero,
    zero_pow (Nat.succ_ne_zero _), mul_zero, realTaylor_zero_height] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- Exact free identities and the actual triangular equations determine
every raw band logarithm exactly on its admitted real ray. -/
theorem band_logarithm_eq_reference_on_real (i : ι) (sign : Bool) (j r : Fin m)
    {u : ℝ} (hu : (u : ℂ) ∈ ((A.test i).geometry.room sign j).domain) :
    ((A.test i).geometry.determination sign j).logarithm r u =
      ((A.test i).path.referenceLog r u : ℂ) := by
  let P := (A.test i).path
  let D := (A.test i).geometry.determination sign j
  have hpath : P.start < u := by
    simpa only [Complex.ofReal_re] using path_start_lt_of_band_mem (A.test i).geometry hu
  have hdomain := (A.test i).geometry.domain_inside sign j hu
  have h : ∀ a : ℕ, ∀ r : Fin m, m - r.val = a →
      D.logarithm r u = (P.referenceLog r u : ℂ) := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro r hra
      by_cases hfree : r ∈ Set.range F.freeNode
      · obtain ⟨t, rfl⟩ := hfree
        rw [D.free_identity u hdomain t]
        apply Complex.ext
        · exact (P.free_agreement t u hpath).symm
        · exact P.freeLog_real u hpath t
      · have hsum : (∑ l, (F.coefficient r l : ℂ) * Complex.exp (D.logarithm l u)) =
            ((∑ l, F.coefficient r l * Real.exp (P.referenceLog l u) : ℝ) : ℂ) := by
          push_cast
          apply Finset.sum_congr rfl
          intro l _
          by_cases hrl : r < l
          · have hmeasure : m - l.val < a := by
              have := l.isLt
              change r.val < l.val at hrl
              omega
            rw [ih (m - l.val) hmeasure l rfl]
          · simp only [F.triangular r l (le_of_not_gt hrl), Complex.ofReal_zero, zero_mul]
        rw [D.dependency_identity u hdomain r hfree, hsum,
          band_background_eq_reference_on_real i sign j r hu, ← Complex.ofReal_add,
          ← P.dependent_agreement r u hpath hfree]
  exact h (m - r.val) r rfl

/-- The corresponding actual raw scale has its exact positive real anchor. -/
theorem band_scale_eq_reference_on_real (i : ι) (sign : Bool) (j r : Fin m)
    {u : ℝ} (hu : (u : ℂ) ∈ ((A.test i).geometry.room sign j).domain) :
    ((A.test i).geometry.determination sign j).scale r u =
      ((A.test i).path.scale r u : ℂ) := by
  rw [BandDetermination.scale, band_logarithm_eq_reference_on_real i sign j r hu,
    ← Complex.ofReal_exp]
  rfl

variable {Tag : Type} {C : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

private theorem real_mem_original_root_interior (i : ι) (sign : Bool) {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u) :
    (u : ℂ) ∈ coupledInterior (A.test i).geometry sign C.firstBand p := by
  have hroom : ((A.test i).geometry.room sign C.firstBand).start < u := by
    rwa [(A.test i).geometry.common_start]
  refine ⟨(A.test i).geometry.root_ray C.firstBand C.firstBand_zero sign u hroom, ?_, ?_⟩
  · intro h
    rw [C.firstBand_zero] at h
    omega
  · intro _
    have hsmall := ((A.test i).geometry.room sign C.firstBand).collar_small u hroom
    simp only [signedHeight, Complex.ofReal_im, mul_zero, Complex.ofReal_re]
    linarith

/-- The actual raw full logarithm has its exact reference value on the
entire narrowed real ray, at every index. -/
theorem rawLog_eq_reference_on_real (B : CoupledProxyFamily G) (i : ι) (r : Fin m)
    {u : ℝ} (hu : (B.narrowing i).geometry.commonStart < u) :
    B.rawLog i r u = ((A.test i).path.referenceLog r u : ℂ) := by
  have hz := (real_mem_coupledDomain_iff (B.narrowing i).geometry true p u).mpr hu
  have hold := (B.narrowing i).coupled_subset true hz
  have hstart := (real_mem_coupledDomain_iff (A.test i).geometry true p u).mp hold
  have hpiece := real_mem_original_root_interior (C := C) (p := p) i true hstart
  have hrootp : C.firstBand ≤ p := by change C.firstBand.val ≤ p.val; rw [C.firstBand_zero]; omega
  rw [B.raw_log_piece i true C.firstBand r u hrootp hpiece hz]
  exact band_logarithm_eq_reference_on_real i true C.firstBand r hpiece.1

/-- Every retained actual raw full scale has its exact reference anchor. -/
theorem rawRate_eq_reference_on_real (B : CoupledProxyFamily G) (i : ι) (r : Fin m)
    (hpr : p ≤ r) {u : ℝ} (hu : (B.narrowing i).geometry.commonStart < u) :
    B.rawRate i r u = ((A.test i).path.scale r u : ℂ) := by
  have hz := (real_mem_coupledDomain_iff (B.narrowing i).geometry true p u).mpr hu
  have hold := (B.narrowing i).coupled_subset true hz
  have hstart := (real_mem_coupledDomain_iff (A.test i).geometry true p u).mp hold
  have hpiece := real_mem_original_root_interior (C := C) (p := p) i true hstart
  have hrootp : C.firstBand ≤ p := by change C.firstBand.val ≤ p.val; rw [C.firstBand_zero]; omega
  rw [B.rate_on i true r hpr hz, (G.packet i true).rate_piece C.firstBand hrootp r u hpr hpiece hold]
  exact band_scale_eq_reference_on_real i true C.firstBand r hpiece.1

/-- On the real ray, actual retained or preceding proxy logarithms have
only their absolute proxy error; no geometric error is needed. -/
theorem norm_proxy_logarithm_sub_reference_on_real (B : CoupledProxyFamily G)
    (i : ι) (r : Fin m) (hindex : p ≤ r ∨ r.val + 1 = p.val)
    {u : ℝ} (hu : (B.narrowing i).geometry.commonStart < u) :
    ‖B.logarithm i r u - ((A.test i).path.referenceLog r u : ℂ)‖ ≤ B.error.value u := by
  have hz := (real_mem_fullCoupledDomain_iff (B.narrowing i).geometry p u).mpr hu
  have h := B.logarithm_approximation i r u hindex hz
  rw [rawLog_eq_reference_on_real B i r hu, Complex.ofReal_re] at h
  exact h

/-- Actual retained proxy scales also have only absolute correction error
at their exact real reference anchors. -/
theorem norm_proxy_scale_sub_reference_on_real (B : CoupledProxyFamily G)
    (i : ι) (r : Fin m) (hpr : p ≤ r)
    {u : ℝ} (hu : (B.narrowing i).geometry.commonStart < u) :
    ‖B.scale i r u - ((A.test i).path.scale r u : ℂ)‖ ≤ B.error.value u := by
  have hz := (real_mem_fullCoupledDomain_iff (B.narrowing i).geometry p u).mpr hu
  have h := B.scale_approximation i r u hpr hz
  rw [rawRate_eq_reference_on_real B i r hpr hu, Complex.ofReal_re] at h
  exact h

/-- The real dependent identity differentiates to its actual signed
scale-rate sum and the independently specified background derivative. -/
theorem path_rate_dependent_identity (P : FreePath F) (r : Fin m)
    (hr : r ∉ Set.range F.freeNode) {u : ℝ} (hu : P.start < u) :
    P.rate r u = (∑ l, F.coefficient r l * P.scale l u * P.rate l u) +
      deriv (fun v => P.referenceBackground v r) u := by
  have hscale (l : Fin m) : HasDerivAt (P.scale l) (P.scale l u * P.rate l u) u :=
    ((P.referenceLog_smooth l).differentiable (by simp) u).hasDerivAt.exp
  have hsum : HasDerivAt (fun v => ∑ l, F.coefficient r l * P.scale l v)
      (∑ l, F.coefficient r l * (P.scale l u * P.rate l u)) u :=
    HasDerivAt.fun_sum fun l _ => (hscale l).const_mul (F.coefficient r l)
  have hbg : Differentiable ℝ (fun v => P.referenceBackground v r) :=
    (contDiff_pi.mp P.referenceBackground_smooth r).differentiable (by simp)
  have heq : P.referenceLog r =ᶠ[𝓝 u]
      (fun v => (∑ l, F.coefficient r l * P.scale l v) + P.referenceBackground v r) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact P.dependent_agreement r v hv hr
  simpa only [FreePath.rate, mul_assoc] using heq.deriv_eq.trans (hsum.add (hbg u).hasDerivAt).deriv

/-- The actual derivative of a shared real background has its original
common first-jet bound. -/
theorem abs_deriv_referenceBackground_le (i : ι) (r : Fin m) {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u) :
    |deriv (fun v => (A.test i).path.referenceBackground v r) u| ≤ A.commonBound := by
  have hbg : Differentiable ℝ (fun v => (A.test i).path.referenceBackground v r) :=
    (contDiff_pi.mp (A.test i).path.referenceBackground_smooth r).differentiable (by simp)
  have hd := (hbg u).hasDerivAt.ofReal_comp
  have href : (A.backgroundControl i true r r).reference =
      fun v => ((A.test i).path.referenceBackground v r : ℂ) := by
    funext v
    exact A.background_reference i true r r v
  have h := controlled_background_reference_jet_bound A i true r r (a := 1) (by omega) hu
  rw [href] at h
  simpa only [realJet, Function.iterate_one, hd.deriv, Complex.norm_real, Real.norm_eq_abs] using h

/-- The actual signed retained scale-rate sum differs from the dependent
real rate by at most the original common background constant. -/
theorem abs_path_rate_sub_dependent_scale_rate_sum_le (i : ι) (r : Fin m)
    (hr : r ∉ Set.range F.freeNode) {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u) :
    |(A.test i).path.rate r u -
      ∑ l, F.coefficient r l * (A.test i).path.scale l u * (A.test i).path.rate l u| ≤
        A.commonBound := by
  rw [path_rate_dependent_identity (A.test i).path r hr
    ((A.test i).geometry.path_start.trans_lt hu), add_sub_cancel_left]
  exact abs_deriv_referenceBackground_le i r hu

/-- The full actual dependent-coordinate displacement is precisely its
retained scale displacements from their real references, up to the common
vanishing background error. No disk or real start margin is required. -/
theorem norm_proxy_dependent_displacement_sub_scale_changes_le (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} (hindex : p.val ≤ r.val + 1) (hr : r ∉ Set.range F.freeNode)
    {z : ℂ} (hz : z ∈ B.domain i) :
    ‖(B.logarithm i r z - ((A.test i).path.referenceLog r z.re : ℂ)) -
      ∑ l ∈ Finset.univ.filter (r < ·), (F.coefficient r l : ℂ) *
        (B.scale i l z - ((A.test i).path.scale l z.re : ℂ))‖ ≤
      (remainderBackgroundError B).value z.re := by
  have hpath : (A.test i).path.start < z.re := by
    obtain ⟨sign, hsign⟩ := hz
    exact path_start_lt_of_coupledDomain_mem (B.narrowing i).geometry hsign
  have href : ((A.test i).path.referenceLog r z.re : ℂ) =
      (∑ l ∈ Finset.univ.filter (r < ·), (F.coefficient r l : ℂ) *
        ((A.test i).path.scale l z.re : ℂ)) + ((A.test i).path.referenceBackground z.re r : ℂ) := by
    rw [(A.test i).path.dependent_agreement r z.re hpath hr]
    push_cast
    rw [sum_flag_coefficients_eq_later F r]
    simp only [FreePath.scale, Complex.ofReal_exp]
  have heq : (B.logarithm i r z - ((A.test i).path.referenceLog r z.re : ℂ)) -
      (∑ l ∈ Finset.univ.filter (r < ·), (F.coefficient r l : ℂ) *
        (B.scale i l z - ((A.test i).path.scale l z.re : ℂ))) =
      proxyTriangularRemainder B i r z - ((A.test i).path.referenceBackground z.re r : ℂ) := by
    rw [href]
    simp only [mul_sub, Finset.sum_sub_distrib, proxyTriangularRemainder]
    ring
  rw [heq]
  exact norm_proxyTriangularRemainder_sub_background_le B hindex hr hz

end Hilbert16.Separation

#print axioms Hilbert16.Separation.realTaylor_zero_height
#print axioms Hilbert16.Separation.band_background_eq_reference_on_real
#print axioms Hilbert16.Separation.band_logarithm_eq_reference_on_real
#print axioms Hilbert16.Separation.band_scale_eq_reference_on_real
#print axioms Hilbert16.Separation.rawLog_eq_reference_on_real
#print axioms Hilbert16.Separation.rawRate_eq_reference_on_real
#print axioms Hilbert16.Separation.norm_proxy_logarithm_sub_reference_on_real
#print axioms Hilbert16.Separation.norm_proxy_scale_sub_reference_on_real
#print axioms Hilbert16.Separation.path_rate_dependent_identity
#print axioms Hilbert16.Separation.abs_deriv_referenceBackground_le
#print axioms Hilbert16.Separation.abs_path_rate_sub_dependent_scale_rate_sum_le
#print axioms Hilbert16.Separation.norm_proxy_dependent_displacement_sub_scale_changes_le
