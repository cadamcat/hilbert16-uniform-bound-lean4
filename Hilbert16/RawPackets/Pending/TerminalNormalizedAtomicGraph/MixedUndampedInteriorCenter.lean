import Mathlib.Topology.Instances.Real.Lemmas
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorBound
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ScalarTrimmedDiameter
/-! # An actual undamped interior state center before source selection -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

/-- The center is a limit of actual old states. Every sufficiently trimmed
interior enters any prescribed neighborhood of this same center. The
neighborhood is chosen before the fixed cut and its eventual start. -/
structure MixedUndampedInteriorCenter (sequence : ℕ → Space a) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  center : ℝ
  center_room : |center-S.stateCenter| < S.stateRadius
  midpoint_limit : Tendsto (fun n => K.solution (sequence (subsequence n)) (1/2)) atTop (𝓝 center)
  interior : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      A ≤ (C.layout (sequence (subsequence n))).1*t →
      A ≤ (C.layout (sequence (subsequence n))).1*(1-t) →
      |K.solution (sequence (subsequence n)) t-center| < ε

/-- The original working interval gives a compact midpoint subsequence.
Fast-layer integration identifies one common interior center before any
new numerical source, state radius or cut is chosen. The other layer rates
may tend to zero. Source: 08-mixed.tex:24–39,285–292;
10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_undamped_original_interior_center (hdamp : S.damped = false)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) :
    Nonempty (MixedUndampedInteriorCenter C sequence) := by
  obtain ⟨r,D,hr,hrS,hD,hstate,hvariation⟩ :=
    mixed_undamped_original_interior_displacement C hdamp working
  have hmem (n : ℕ) : K.solution (sequence n) (1/2) ∈
      Icc (S.stateCenter-r) (S.stateCenter+r) := by
    have h := abs_le.mp (hstate _ (admitted n) (1/2) (by norm_num))
    constructor <;> linarith
  obtain ⟨v,hv,σ,hσ,hlimit⟩ := isCompact_Icc.tendsto_subseq hmem
  have hvS : |v-S.stateCenter| < S.stateRadius := by
    have hvr : |v-S.stateCenter| ≤ r := abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩
    exact hvr.trans_lt hrS
  refine ⟨⟨σ,hσ,v,hvS,hlimit,?_⟩⟩
  intro ε hε
  have hdecay : Tendsto (fun A : ℝ => 2*D*Real.exp (-(S.fastLower/2)*A)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,neg_mul,id_eq] using
      (tendsto_const_nhds (x := 2*D)).mul
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (half_pos S.fastLower_positive)))
  obtain ⟨A,hA,hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hdecay.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hlarge := (large.comp hσ.tendsto_atTop).eventually_ge_atTop (2*A)
  have hclose : ∀ᶠ n in atTop, |K.solution (sequence (σ n)) (1/2)-v| < ε/2 := by
    have hz : Tendsto (fun n => |K.solution (sequence (σ n)) (1/2)-v|) atTop (𝓝 0) := by
      simpa only [Function.comp_def,sub_self,abs_zero] using (hlimit.sub_const v).abs
    exact hz.eventually (gt_mem_nhds (half_pos hε))
  refine ⟨A,hA,?_⟩
  filter_upwards [hlarge,hclose] with n hn hc
  intro t ht htl htr
  change 2*A ≤ (C.layout (sequence (σ n))).1 at hn
  have hmidl : A ≤ (C.layout (sequence (σ n))).1*(1/2) := by linarith only [hn]
  have hmidr : A ≤ (C.layout (sequence (σ n))).1*(1-(1/2)) := by linarith only [hn]
  have hflat := scalar_trimmed_diameter (K.solution (sequence (σ n)))
    (C.layout (sequence (σ n))).1 (S.fastLower/2) D A
    (half_pos S.fastLower_positive).le hD (hvariation _ (admitted (σ n)))
    (1/2) t (by norm_num) ht hmidl hmidr htl htr
  have htri := abs_sub_le (K.solution (sequence (σ n)) t)
    (K.solution (sequence (σ n)) (1/2)) v
  linarith only [htri,hflat,hsmall,hc]

end Hilbert16.RawPackets
