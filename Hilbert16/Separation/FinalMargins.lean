import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.Separation.BarrierDerivative
import Hilbert16.Separation.FinalDerivative
import Hilbert16.Separation.FreeBias
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.SmallestLog
import Hilbert16.Separation.TerminalBarrier
/-!
Quantitative vertical margins for the final corrected side. The explicit
final exponential model gives a derivative bound on its original room.
The good-contour value then forces a gap of order epsilon divided by the
square of the actual rate. Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The normalized final reference logarithm has the same actual rate
as the exponential on its open real ray. -/
theorem smallest_rate_eq_exp (P : FreePath F) {u : ℝ} (hu : P.start < u) :
    P.rate P.smallestNode u = Real.exp u := by
  have heq : P.referenceLog P.smallestNode =ᶠ[𝓝 u] Real.exp := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact P.smallest_log v hv
  exact heq.deriv_eq.trans (Real.hasDerivAt_exp u).deriv

/-- The original good contour has a quantitative real scale value, with
only the common angular real-part error entering the estimate. -/
theorem good_scale_re_lower (geometry : AngularGeometry P) {sign : Bool} {j : Fin m}
    {u : ℝ} (hu : (geometry.room sign j).start < u)
    (herror : geometry.error.value u ≤ 1) :
    Real.exp (P.referenceLog j u - 1) * geometry.epsilon j / P.rate j u ≤
      ((geometry.determination sign j).scale j
        (atHeight sign u ((geometry.room sign j).good u))).re := by
  have hz := good_height_mem_band (geometry.room sign j) hu
  have hreal := (abs_le.mp (geometry.angular_real sign j j _ le_rfl hz)).1
  rw [atHeight_re] at hreal
  have hexp := Real.exp_le_exp.mpr (show P.referenceLog j u - 1 ≤
      ((geometry.determination sign j).logarithm j
        (atHeight sign u ((geometry.room sign j).good u))).re by linarith)
  rw [BandDetermination.scale, Complex.exp_re, geometry.good_equation sign j u hu]
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hexp
    (div_nonneg (geometry.epsilon_positive j).le (geometry.rates_positive sign j u hu).le)

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- The actual final terminal barrier has a uniform derivative bound on
its full original room, including the old side and extra room. -/
theorem norm_deriv_terminalInwardBarrier_smallest_le (Q : CoupledQuantitativeControl G)
    {i : ι} (hp : p = (A.test i).path.smallestNode) {sign : Bool}
    {ub W K : ℝ} {bias : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign p).domain)
    (hbias : DifferentiableAt ℂ bias z) (hsmall : ‖bias z‖ ≤ 1)
    (hderiv : ‖deriv bias z‖ ≤ 2)
    (herror : (A.test i).geometry.error.value z.re ≤ 1)
    (hreference : 18 ≤ (A.test i).path.referenceLog p z.re)
    (hK : 1 ≤ K) (hKupper : K ≤ 4) :
    ‖deriv (terminalInwardBarrier G i sign ub W K bias) z‖ ≤
      4 * Real.exp ((A.test i).path.referenceLog p z.re + 1) * (A.test i).path.rate p z.re := by
  let geometry := (A.test i).geometry
  let B := geometry.determination sign p
  have hcommon : geometry.commonStart < z.re := by
    have h := hz.1
    rwa [geometry.common_start] at h
  have hpath := geometry.path_start.trans_lt hcommon
  obtain ⟨r, hr⟩ := (A.test i).path.smallest_free
  have hrp : F.freeNode r = p := hr.trans hp.symm
  have hlog := B.free_identity z (geometry.domain_inside sign p hz) r
  rw [hrp] at hlog
  have hmodel : B.logarithm p z = Complex.exp z := hlog.trans
    (smallest_freeLog_eq_exp_on_band geometry hr sign p hz)
  have hreal := abs_le.mp (geometry.angular_real sign p p z le_rfl hz)
  rw [hmodel] at hreal
  have hL : 17 ≤ (Complex.exp z).re := by linarith [hreal.1]
  have hrelative : ‖bias z‖ / Real.exp (Complex.exp z).re ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (Complex.exp z).re]
  have hlift : ‖subtractiveLogLift (Complex.exp z) (bias z) - Complex.exp z‖ ≤ 1 := by
    apply (subtractiveLogLift_properties hrelative).2.trans
    rw [div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (Complex.exp z).re]
  have hM : 16 ≤ (subtractiveLogLift (Complex.exp z) (bias z)).re := by
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hlift)).1
    simp only [Complex.sub_re] at h
    linarith
  have hfactor := norm_powerBarrierDerivativeFactor_sub_one_le hK hKupper hM
  have hfactorNorm : ‖powerBarrierDerivativeFactor K
      (subtractiveLogLift (Complex.exp z) (bias z))‖ ≤ 2 := by
    have h := norm_add_le
      (powerBarrierDerivativeFactor K (subtractiveLogLift (Complex.exp z) (bias z)) - 1)
      (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h
    linarith
  have hrate : (A.test i).path.rate p z.re = Real.exp z.re := by
    rw [hp]
    exact smallest_rate_eq_exp _ hpath
  have hrateFloor : 18 ≤ (A.test i).path.rate p z.re := by
    rw [hrate, ← (A.test i).path.smallest_log z.re hpath, ← hp]
    exact hreference
  have hscale : ‖Complex.exp (Complex.exp z)‖ ≤
      Real.exp ((A.test i).path.referenceLog p z.re + 1) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by linarith [hreal.2])
  have hproduct : ‖Complex.exp (Complex.exp z) * Complex.exp z‖ ≤
      Real.exp ((A.test i).path.referenceLog p z.re + 1) * (A.test i).path.rate p z.re := by
    rw [norm_mul, Complex.norm_exp z, ← hrate]
    exact mul_le_mul_of_nonneg_right hscale (by linarith)
  have hmass : 2 ≤ Real.exp ((A.test i).path.referenceLog p z.re + 1) *
      (A.test i).path.rate p z.re := by
    nlinarith [Real.add_one_le_exp ((A.test i).path.referenceLog p z.re + 1)]
  have hd := hasDerivAt_terminalInwardBarrier_smallest (ub := ub) (W := W) (K := K)
    Q hp hz hbias.hasDerivAt (by linarith : 3 ≤ (Complex.exp z).re) hsmall
  rw [hd.deriv]
  change ‖(Complex.exp (Complex.exp z) * Complex.exp z - deriv bias z) *
    powerBarrierDerivativeFactor K (subtractiveLogLift (Complex.exp z) (bias z))‖ ≤ _
  calc
    _ ≤ (‖Complex.exp (Complex.exp z) * Complex.exp z‖ + ‖deriv bias z‖) *
        ‖powerBarrierDerivativeFactor K (subtractiveLogLift (Complex.exp z) (bias z))‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ (Real.exp ((A.test i).path.referenceLog p z.re + 1) *
        (A.test i).path.rate p z.re + 2) * 2 :=
      mul_le_mul (add_le_add hproduct hderiv) hfactorNorm (norm_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith

end Hilbert16.Separation

#print axioms Hilbert16.Separation.smallest_rate_eq_exp
#print axioms Hilbert16.Separation.good_scale_re_lower
#print axioms Hilbert16.Separation.norm_deriv_terminalInwardBarrier_smallest_le
