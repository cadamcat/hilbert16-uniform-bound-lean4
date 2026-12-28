import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Domain
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedSolution
set_option autoImplicit false
noncomputable section
namespace Hilbert16.BoxKernels
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

/-- The original independent room has fixed strict profile and state bounds
inside the analytic field box, before any sequence is selected.
Source: 10-terminal.tex:973–1005; 08-mixed.tex:3–65. -/
theorem DampedRoom.workingRoom_bounds {S : MixedSpec} (M : DampedRoom S) :
    ∃ ρ r : ℝ, 0 < ρ ∧ ρ < S.profileRadius ∧ 0 < r ∧ r < S.stateRadius ∧
      ∀ x ∈ M.domain, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖mixedProfiles S.left (mixedLength _ _ _ x) (mixedSlope _ _ _ x) t
          (mixedLeft _ _ _ x)‖ ≤ ρ ∧
          ‖mixedProfiles S.right (mixedLength _ _ _ x) (mixedSlope _ _ _ x) (1 - t)
            (mixedRight _ _ _ x)‖ ≤ ρ ∧
          |M.solution x t - S.stateCenter| ≤ r := by
  refine ⟨M.amp, M.inRad + (S.stateRadius - M.inRad) / 4, M.amp_pos, M.amp_lt_profile,
    by linarith [M.inRad_pos, M.inRad_small], by linarith [M.inRad_small], ?_⟩
  intro x hx t ht
  obtain ⟨hL, hrL, hrR, _, _, hE, hD, _, _⟩ :=
    dampedMixedDomain_facts S M.amp M.inRad M.pSlack x hx
  exact ⟨(mixedProfiles_norm_le S.left _ _ _ t ht.1 hL hrL).trans hE.le,
    (mixedProfiles_norm_le S.right _ _ _ (1 - t) (sub_nonneg.mpr ht.2) hL hrR).trans hD.le,
    (M.solution_center x hx t ht).le⟩

end Hilbert16.BoxKernels
