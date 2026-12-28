import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CoerciveShift
import Hilbert16.Separation.ProxyCoercivity
import Hilbert16.Separation.WeightedDefects
import Hilbert16.Separation.WeightedFrontier
/-!
The actual growth bounds force the proxy damping scale to have nonnegative
real part on the entire fixed cut. A preliminary lower bound follows from
the interior growth; the bounded maximum principle for exp(-scale) removes
the exceptional path constant. Source: §3, lines 823–853 and 877–898.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Interior growth gives a preliminary scale lower bound on the whole
cut closure. The exceptional constant may depend on the path. -/
theorem neg_exceptional_le_proxy_scale_re_on_cut_closure (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (L : CoupledLeftColumns G B growth)
    (i : ι) {z : ℂ}
    (hz : z ∈ closure (B.domain i ∩ {w : ℂ | L.column i < w.re})) :
    -(A.test i).path.enteringExceptional p ≤ (B.scale i p z).re := by
  let U := B.domain i ∩ {w : ℂ | L.column i < w.re}
  have hcontinuous : ContinuousOn (fun w => (B.scale i p w).re) (closure U) :=
    Complex.continuous_re.comp_continuousOn
      ((B.scale_holomorphic i p le_rfl).continuousOn.mono (closure_mono inter_subset_left))
  apply le_on_closure (s := U) ?_ continuousOn_const hcontinuous hz
  intro w hw
  have hlog : 0 ≤ logPlusNorm (B.value i w) := Real.log_nonneg (le_max_left _ _)
  have hbound := growth.growth i w hw.1 (L.ready_forward i w.re hw.2.le)
    ((L.commonStart_backstep i).trans hw.2.le)
  nlinarith [growth.constant_positive]

/-- The frontier growth and the actual proper logarithmic coordinate
remove the preliminary negative scale bound on the same fixed cut. -/
theorem proxy_scale_re_nonneg_on_cut_closure (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (L : CoupledLeftColumns G B growth)
    (i : ι) {z : ℂ}
    (hz : z ∈ closure (B.domain i ∩ {w : ℂ | L.column i < w.re})) :
    0 ≤ (B.scale i p z).re := by
  let U := B.domain i ∩ {w : ℂ | L.column i < w.re}
  have hscale : ContinuousOn (B.scale i p) (closure U) :=
    (B.scale_holomorphic i p le_rfl).continuousOn.mono (closure_mono inter_subset_left)
  have hf : DiffContOnCl ℂ (fun w => Complex.exp (-(B.scale i p w))) U := by
    refine ⟨?_, Complex.continuous_exp.comp_continuousOn hscale.neg⟩
    intro w hw
    exact (B.scale_holomorphic i p le_rfl w (subset_closure hw.1)).differentiableAt.neg.cexp.differentiableWithinAt
  apply le_on_closure (s := U) ?_ continuousOn_const
    (Complex.continuous_re.comp_continuousOn hscale) hz
  intro w hw
  have hnorm : ‖Complex.exp (-(B.scale i p w))‖ ≤ 1 :=
    norm_le_of_bounded_of_coercive_holomorphic_barrier
      (M := Real.exp ((A.test i).path.enteringExceptional p)) hf
      (diffContOnCl_proxy_logarithm_cut B i p le_rfl (L.column i))
      zero_le_one (Real.exp_pos _).le
      (fun v hv => by
        rw [Complex.norm_exp, Complex.neg_re]
        exact Real.exp_le_exp.mpr (by linarith
          [neg_exceptional_le_proxy_scale_re_on_cut_closure B growth L i hv]))
      (fun v hv => by
        rw [Complex.norm_exp, Complex.neg_re]
        exact Real.exp_le_one_iff.mpr (by linarith
          [proxy_scale_re_nonneg_on_cut_frontier B growth L hv]))
      (proxy_logarithm_coercive_on_cut_closure B i p le_rfl (L.column i)) hw
  rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff] at hnorm
  change 0 ≤ (B.scale i p w).re
  linarith

/-- Every nonnegative damping coefficient can now be dropped from the
actual gauge norm throughout the original fixed-cut closure. -/
theorem norm_coupledGauge_le_weight_on_cut_closure (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (L : CoupledLeftColumns G B growth)
    (i : ι) (H D : ℝ) (hD : 0 ≤ D) {z : ℂ}
    (hz : z ∈ closure (B.domain i ∩ {w : ℂ | L.column i < w.re})) :
    ‖coupledGauge B i H D z‖ ≤ Real.exp (H * B.x i z) := by
  rw [norm_coupledGauge]
  apply Real.exp_le_exp.mpr
  exact sub_le_self _ (mul_nonneg hD (proxy_scale_re_nonneg_on_cut_closure B growth L i hz))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.neg_exceptional_le_proxy_scale_re_on_cut_closure
#print axioms Hilbert16.Separation.proxy_scale_re_nonneg_on_cut_closure
#print axioms Hilbert16.Separation.norm_coupledGauge_le_weight_on_cut_closure
