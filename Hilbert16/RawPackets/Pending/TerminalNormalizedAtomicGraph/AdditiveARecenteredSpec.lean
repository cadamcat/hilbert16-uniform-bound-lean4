import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalNonclockSelection
import Hilbert16.TerminalAnnuli.MixedField
/-! # The original additive field on a centered ordinary parameter room -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

theorem additiveA_recentered_parameter_room (S : AdditiveASpec)
    (η₀ : Space S.ordinaryDimension) (slack : ℝ) (hslack : slack < S.parameterRadius)
    (hcenter : ‖η₀ - S.parameterCenter‖ ≤ slack)
    (η : ComplexSpace S.ordinaryDimension)
    (hη : ‖η - complexify η₀‖ < (S.parameterRadius - slack) / 2) :
    ‖η - complexify S.parameterCenter‖ < S.parameterRadius := by
  have hb : ‖complexify η₀ - complexify S.parameterCenter‖ ≤ slack := by
    have heq : complexify η₀ - complexify S.parameterCenter = complexify (η₀ - S.parameterCenter) := by
      ext j
      simp [complexify]
    rw [heq, norm_complexify]
    exact hcenter
  have htri : ‖η - complexify S.parameterCenter‖ ≤
      ‖η - complexify η₀‖ + ‖complexify η₀ - complexify S.parameterCenter‖ :=
    calc
      _ = ‖(η - complexify η₀) + (complexify η₀ - complexify S.parameterCenter)‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  linarith

/-- Recenter only the ordinary field parameters at their actual limit.
The field, slow powers, state radius, profile radius and orientation remain
the original ones. Its room precedes every multiplicative cut.
Source: 10-terminal.tex:316–330,973–1029. -/
def additiveARecenteredSpec (S : AdditiveASpec) (η₀ : Space S.ordinaryDimension)
    (slack : ℝ) (hslack : slack < S.parameterRadius)
    (hcenter : ‖η₀ - S.parameterCenter‖ ≤ slack) : AdditiveASpec where
  slow := S.slow
  ordinaryDimension := S.ordinaryDimension
  field := S.field
  stateRadius := S.stateRadius
  stateRadius_positive := S.stateRadius_positive
  parameterCenter := η₀
  parameterRadius := (S.parameterRadius - slack) / 2
  parameterRadius_positive := by linarith
  profileRadius := S.profileRadius
  profileRadius_positive := S.profileRadius_positive
  larger_room := fun X v η hX hv hη => S.larger_room X v η hX hv
    (additiveA_recentered_parameter_room S η₀ slack hslack hcenter η hη)
  zero_profiles := fun v η hv hη => S.zero_profiles v η hv
    (additiveA_recentered_parameter_room S η₀ slack hslack hcenter η hη)
  sign := S.sign
  sign_choice := S.sign_choice

/-- A joint original nonclock limit supplies the ordinary field center
and the closed old parameter bound without a new limit premise at the
terminal caller. Source: 11-counting.tex:724–778; 10-terminal.tex:973–1029. -/
theorem additiveA_original_parameter_limit {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).withoutClocks
      (sequence n)) atTop (𝓝 limit)) :
    Tendsto (fun n => (C.layout (sequence n)).2.2.2.2.2) atTop
      (𝓝 (C.layout limit).2.2.2.2.2) ∧
      ‖(C.layout limit).2.2.2.2.2 - S.parameterCenter‖ ≤ C.parameterSlack := by
  have hc : Continuous (fun x : Space a => (C.layout x).2.2.2.2.2) :=
    C.layout.continuous.snd.snd.snd.snd.snd
  have hη : Tendsto (fun n => (C.layout (sequence n)).2.2.2.2.2) atTop
      (𝓝 (C.layout limit).2.2.2.2.2) := by
    simpa only [Function.comp_def, PrimitiveCertificate.withoutClocks, ContinuousLinearEquiv.apply_symm_apply]
      using (hc.tendsto limit).comp converges
  refine ⟨hη, le_of_tendsto (hη.sub_const S.parameterCenter).norm ?_⟩
  exact Eventually.of_forall fun n => ((C.admitted _).mp (admitted n)).2.2.2.2.2.le

end Hilbert16.RawPackets
