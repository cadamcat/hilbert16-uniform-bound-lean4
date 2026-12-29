import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
/-! # The actual old independent family and whole paths in normalized clock coordinates -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} (D : MixedBoundaryClockData C sequence)

namespace MixedBoundaryClockData

theorem arguments_analytic (x : Space a) : AnalyticAt ℝ D.arguments x :=
  (mixedBoundaryArguments_analytic S D.root D.sign (C.layout x)).comp (C.layout.toContinuousLinearMap.analyticAt x)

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

end MixedBoundaryClockData
end Hilbert16.RawPackets
