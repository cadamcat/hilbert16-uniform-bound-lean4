import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexRootFieldBounds
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexRootFiniteJets
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.RootSources.ComplexImplicitDefectSources
import Hilbert16.Blueprint.FlagCalculus.RootSources.ComplexRootDefectEstimate
import Hilbert16.ImplicitRoots.ComplexJets
import Hilbert16.ImplicitRoots.DefectSources
/-! # Independent derivatives and supported defects of the contracted graph -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

/-- The order and uniform numerical bounds fix constants for the
independent graph derivatives and their defects before the trial
equation and its source list are chosen. The old source labels keep their
actual support, positive cost, and precision.
Source: `04-calculus.tex:943–969`. -/
theorem contractedGraph_jets_and_sources (p q r : ℕ) {M L : ℝ} (hM : 1 ≤ M) (hL : 1 ≤ L) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ (N : ℕ) (E : ComplexTubeEquation p q)
      (T : ComplexTubeTrial E N) (v : ComplexTubeRoot T),
      ComplexRootFieldBounds E (r + 1) M L →
      ∃ _fixed : ComplexRootFiniteJets v (r + 1) K,
        ∀ (count : ℕ) (A : ℝ) (old : ComplexImplicitDefectSources v r count A),
          Nonempty (ComplexRootDefectEstimate old C) := by
  obtain ⟨K, hK, jets⟩ := Packages.complex_implicit_finite_jets_proof p q (r + 1) M L hM hL
  obtain ⟨C, hC, estimates⟩ := Packages.complex_implicit_defect_sources_proof p q r M L K hM hL hK
  refine ⟨K, C, hK, hC, fun N E T v control => ?_⟩
  let fixed := jets N E T v control
  exact ⟨fixed, estimates N E T v control fixed⟩

#print axioms contractedGraph_jets_and_sources

end Hilbert16.CleanRoom
