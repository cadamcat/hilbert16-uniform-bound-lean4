import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BranchAvoidance
import Hilbert16.Separation.Correction
import Hilbert16.Separation.Decay
import Hilbert16.Separation.TwoStageMaximum
import Hilbert16.Separation.WeightedCorrection
/-!
The actual retained proxy logarithms are coercive on the entire closed
coupled domain. The common bounded imaginary strip turns escape in norm
into escape to the right; reference divergence and absolute approximation
then force their real parts to infinity. Source: §3, lines 855–883.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every retained actual proxy logarithm has coercive real part on
the whole closed domain, before any left column is selected. -/
theorem proxy_logarithm_coercive_on_closure (B : CoupledProxyFamily G)
    (i : ι) (r : Fin m) (hpr : p ≤ r) :
    ∀ T : ℝ, ∃ R : ℝ, ∀ z ∈ closure (B.domain i), R ≤ ‖z‖ →
      T ≤ (B.logarithm i r z).re := by
  intro T
  have hevent : ∀ᶠ u : ℝ in atTop,
      (A.test i).geometry.error.value u ≤ 1 ∧ B.error.value u ≤ 1 ∧
        T + 2 ≤ (A.test i).path.referenceLog r u := by
    filter_upwards [(A.test i).geometry.error.tends_zero.eventually (gt_mem_nhds zero_lt_one),
      B.error.tends_zero.eventually (gt_mem_nhds zero_lt_one),
      (tendsto_atTop.1 ((A.test i).geometry.reference_diverges r) (T + 2))] with u hgeo herr href
    exact ⟨hgeo.le, herr.le, href⟩
  obtain ⟨start, hstart⟩ := eventually_atTop.mp hevent
  have hbound (w : ℂ) (hw : w ∈ B.domain i) (hu : start ≤ w.re) :
      T ≤ (B.logarithm i r w).re := by
    obtain ⟨hgeo, herr, href⟩ := hstart w.re hu
    have hlog := proxy_logarithm_re_lower B hpr hw
    linarith
  refine ⟨start + A.commonBound ^ 2 + 1, ?_⟩
  intro z hz hnorm
  obtain ⟨hre, him⟩ := proxy_closure_common_right_strip B hz
  have hnormUpper : ‖z‖ ≤ z.re + A.commonBound ^ 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hre] at h
    linarith
  have hlate : start < z.re := by linarith
  haveI : NeBot (𝓝[B.domain i] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hlimit : Tendsto (fun w => (B.logarithm i r w).re)
      (𝓝[B.domain i] z) (𝓝 (B.logarithm i r z).re) :=
    (Complex.continuous_re.continuousAt.comp
      (B.logarithm_holomorphic i r (Or.inl hpr) z hz).continuousAt).mono_left nhdsWithin_le_nhds
  have hlateEvent : ∀ᶠ w : ℂ in 𝓝 z, start < w.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hlate)
  apply ge_of_tendsto hlimit
  filter_upwards [self_mem_nhdsWithin, hlateEvent.filter_mono nhdsWithin_le_nhds] with w hw hlatew
  exact hbound w hw hlatew.le

/-- The logarithmic coordinate has the full differentiability and
closure continuity required by the two-stage maximum principle on
every fixed left cut. -/
theorem diffContOnCl_proxy_logarithm_cut (B : CoupledProxyFamily G)
    (i : ι) (r : Fin m) (hpr : p ≤ r) (left : ℝ) :
    DiffContOnCl ℂ (B.logarithm i r) (B.domain i ∩ {w : ℂ | left < w.re}) := by
  refine ⟨?_, (B.logarithm_holomorphic i r (Or.inl hpr)).continuousOn.mono
    (closure_mono inter_subset_left)⟩
  intro z hz
  exact (B.logarithm_holomorphic i r (Or.inl hpr) z
    (subset_closure hz.1)).differentiableAt.differentiableWithinAt

/-- Coercivity also holds on the closure of any chosen left cut,
with exactly the coordinate used by the maximum-principle barriers. -/
theorem proxy_logarithm_coercive_on_cut_closure (B : CoupledProxyFamily G)
    (i : ι) (r : Fin m) (hpr : p ≤ r) (left : ℝ) :
    ∀ T : ℝ, ∃ R : ℝ, ∀ z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re}),
      R ≤ ‖z‖ → T ≤ (B.logarithm i r z).re := by
  intro T
  obtain ⟨R, hR⟩ := proxy_logarithm_coercive_on_closure B i r hpr T
  exact ⟨R, fun z hz hnorm => hR z (closure_mono inter_subset_left hz) hnorm⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.proxy_logarithm_coercive_on_closure
#print axioms Hilbert16.Separation.diffContOnCl_proxy_logarithm_cut
#print axioms Hilbert16.Separation.proxy_logarithm_coercive_on_cut_closure
