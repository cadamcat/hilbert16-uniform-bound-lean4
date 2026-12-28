import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFieldIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
/-! # The actual old independent family and whole paths in normalized clock coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} (D : MixedBoundaryClockData C sequence)

namespace MixedBoundaryClockData

theorem arguments_analytic (x : Space a) : AnalyticAt ℝ D.arguments x :=
  (mixedBoundaryArguments_analytic S D.root D.sign (C.layout x)).comp (C.layout.toContinuousLinearMap.analyticAt x)

def coordinateMap (x : Space a) : Space a := C.layout.symm (D.arguments x)

def coordinateInverse (x : Space a) : Space a :=
  C.layout.symm (mixedBoundaryInverseArguments S D.root D.sign (C.layout x))

theorem coordinate_inverse (x : Space a) :
    D.coordinateInverse (D.coordinateMap x) = x ∧ D.coordinateMap (D.coordinateInverse x) = x := by
  have hp := mixedBoundaryArguments_inverse S D.root D.sign D.sign_unit (C.layout x)
  constructor
  · change C.layout.symm (mixedBoundaryInverseArguments S D.root D.sign
      (C.layout (C.layout.symm (mixedBoundaryArguments S D.root D.sign (C.layout x))))) = x
    rw [C.layout.apply_symm_apply]
    exact (congrArg C.layout.symm hp.1).trans (C.layout.symm_apply_apply x)
  · change C.layout.symm (mixedBoundaryArguments S D.root D.sign
      (C.layout (C.layout.symm (mixedBoundaryInverseArguments S D.root D.sign (C.layout x))))) = x
    rw [C.layout.apply_symm_apply]
    exact (congrArg C.layout.symm hp.2).trans (C.layout.symm_apply_apply x)

theorem coordinateMap_analytic (x : Space a) : AnalyticAt ℝ D.coordinateMap x :=
  (C.layout.symm.toContinuousLinearMap.analyticAt _).comp (D.arguments_analytic x)

theorem coordinateInverse_analytic (x : Space a) : AnalyticAt ℝ D.coordinateInverse x :=
  (C.layout.symm.toContinuousLinearMap.analyticAt _).comp
    ((mixedBoundaryInverseArguments_analytic S D.root D.sign (C.layout x)).comp
      (C.layout.toContinuousLinearMap.analyticAt x))

/-- Every independent incoming state has the same field value and the
same broad analytic domain after the invertible clock change.
Source: 08-mixed.tex:18–39; 10-terminal.tex:890–945,973–1029. -/
theorem independent_identity (x : Space a) (t z : ℝ) :
    mixedFiniteArgument D.spec (D.arguments x,t,z) = mixedFiniteArgument S (C.layout x,t,z) ∧
    mixedFiniteField D.spec (D.arguments x,t,z) = mixedFiniteField S (C.layout x,t,z) ∧
    ((D.arguments x,t,z) ∈ mixedFiniteDomain D.spec ↔ (C.layout x,t,z) ∈ mixedFiniteDomain S) :=
  ⟨mixedBoundaryFiniteArgument S D.root D.sign D.left D.right D.fast_left D.fast_right D.sign_unit _ t z,
    mixedBoundaryFiniteField S D.root D.sign D.left D.right D.fast_left D.fast_right D.undamped D.sign_unit _ t z,
    mixedBoundaryFiniteDomain S D.root D.sign D.left D.right D.fast_left D.fast_right D.sign_unit _ t z⟩

theorem original_path {x : Space a} (hx : x ∈ K.domain) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => K.solution x u-S.stateCenter)
      (mixedFiniteField D.spec (D.arguments x,t,K.solution x t-S.stateCenter)) t ∧
    (D.arguments x,t,K.solution x t-S.stateCenter) ∈ mixedFiniteDomain D.spec :=
  mixedBoundary_original_path S D.root D.sign D.left D.right D.fast_left D.fast_right
    D.undamped D.sign_unit C x hx t ht

/-- The original working-state margin survives on every original
trajectory, uniformly on the closed time interval in the same field.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778. -/
theorem working_paths (working : (PrimitiveCertificate.mixed S C).WorkingRoom) :
    ∃ r : ℝ, 0 < r ∧ r < D.spec.stateRadius ∧ ∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1,
      |K.solution x t-D.spec.stateCenter| ≤ r ∧
      HasDerivAt (fun u => K.solution x u-D.spec.stateCenter)
        (mixedFiniteField D.spec (D.arguments x,t,K.solution x t-D.spec.stateCenter)) t ∧
      (D.arguments x,t,K.solution x t-D.spec.stateCenter) ∈ mixedFiniteDomain D.spec := by
  obtain ⟨ρ,r,hρ,hρS,hr,hrS,hw⟩ := working
  exact ⟨r,hr,hrS,fun x hx t ht => ⟨(hw x hx t ht).2.2,D.original_path hx t ht⟩⟩

theorem selected_zero_ratio (admitted : ∀ n, sequence n ∈ K.domain) :
    Tendsto (fun n => (D.arguments (sequence (D.subsequence n))).2.1/
      (D.arguments (sequence (D.subsequence n))).1) atTop (𝓝 0) :=
  (D.arguments_zero_ratio admitted).comp D.strictMono.tendsto_atTop

end MixedBoundaryClockData
end Hilbert16.RawPackets
