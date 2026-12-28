import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalNonclockSelection
import Hilbert16.TerminalModels.StableRealField
/-! # The same mixed field centered at its actual ordinary parameter limit -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem mixed_recentered_parameter_room (S : MixedSpec)
    (η₀ : Space S.ordinaryDimension) (slack : ℝ) (hslack : slack < S.parameterRadius)
    (hcenter : ‖η₀-S.parameterCenter‖ ≤ slack) (η : ComplexSpace S.ordinaryDimension)
    (hη : ‖η-complexify η₀‖ < (S.parameterRadius-slack)/2) :
    ‖η-complexify S.parameterCenter‖ < S.parameterRadius := by
  have hb : ‖complexify η₀-complexify S.parameterCenter‖ ≤ slack := by
    rw [Hilbert16.TerminalModels.norm_complexify_sub]
    exact hcenter
  have ht : ‖η-complexify S.parameterCenter‖ ≤
      ‖η-complexify η₀‖+‖complexify η₀-complexify S.parameterCenter‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (η-complexify η₀)
      (complexify η₀-complexify S.parameterCenter)
  linarith

/-- The independent field and every rate and profile coordinate are
retained. Only its ordinary center and ordinary radius change, before any
endpoint cut or canonical source is chosen.
Source: 08-mixed.tex:3–39,54–65; 10-terminal.tex:973–1029. -/
def mixedRecenteredSpec (S : MixedSpec) (η₀ : Space S.ordinaryDimension)
    (slack : ℝ) (hslack : slack < S.parameterRadius)
    (hcenter : ‖η₀-S.parameterCenter‖ ≤ slack) : MixedSpec :=
  { S with
    parameterCenter := η₀
    parameterRadius := (S.parameterRadius-slack)/2
    parameterRadius_positive := by linarith
    larger_room := fun E H z η hE hH hz hη =>
      S.larger_room E H z η hE hH hz
        (mixed_recentered_parameter_room S η₀ slack hslack hcenter η hη)
    fast_vanishing := fun E H z η hE hH hz hη he hh =>
      S.fast_vanishing E H z η hE hH hz
        (mixed_recentered_parameter_room S η₀ slack hslack hcenter η hη) he hh }

/-- The original joint nonclock limit supplies the actual ordinary
center and its closed bound inside the larger analytic parameter box.
Source: 11-counting.tex:724–778; 10-terminal.tex:973–1029. -/
theorem mixed_original_parameter_limit {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 limit)) :
    Tendsto (fun n => (C.layout (sequence n)).2.2.2.2.2) atTop (𝓝 (C.layout limit).2.2.2.2.2) ∧
      ‖(C.layout limit).2.2.2.2.2-S.parameterCenter‖ ≤ C.parameterSlack := by
  have hc : Continuous (fun x : Space a => (C.layout x).2.2.2.2.2) :=
    C.layout.continuous.snd.snd.snd.snd.snd
  have hη : Tendsto (fun n => (C.layout (sequence n)).2.2.2.2.2) atTop
      (𝓝 (C.layout limit).2.2.2.2.2) := by
    simpa only [Function.comp_def,PrimitiveCertificate.withoutClocks,ContinuousLinearEquiv.apply_symm_apply]
      using (hc.tendsto limit).comp converges
  refine ⟨hη,le_of_tendsto (hη.sub_const _).norm ?_⟩
  exact Eventually.of_forall fun n => ((C.admitted _).mp (admitted n)).2.2.2.2.2.2.2.2.2.2.le

end Hilbert16.RawPackets
