import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
set_option autoImplicit false
noncomputable section
namespace Hilbert16.TerminalAnnuli
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

/-- The original independent room has fixed strict profile and state bounds
inside the analytic field box, before any sequence is selected.
Source: 10-terminal.tex:973–1005; 08-mixed.tex:209–343. -/
theorem MixedRoom.workingRoom_bounds {S : MixedSpec} (M : MixedRoom S)
    (hdamp : S.damped = false) : (PrimitiveCertificate.mixed S (M.certificate hdamp)).WorkingRoom := by
  change ∃ ρ r : ℝ, 0 < ρ ∧ ρ < S.profileRadius ∧ 0 < r ∧ r < S.stateRadius ∧
    ∀ x ∈ M.domain, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖mixedProfiles S.left (mixedLength _ _ _ x) (mixedSlope _ _ _ x) t
        (mixedLeft _ _ _ x)‖ ≤ ρ ∧
      ‖mixedProfiles S.right (mixedLength _ _ _ x) (mixedSlope _ _ _ x) (1 - t)
        (mixedRight _ _ _ x)‖ ≤ ρ ∧
      |M.solution x t - S.stateCenter| ≤ r
  refine ⟨M.amp, M.inRad + (S.stateRadius - M.inRad) / 4,
    M.amp_pos, M.amp_lt_profile, ?_, ?_, ?_⟩
  · linarith [M.inRad_pos, M.inRad_small]
  · linarith [M.inRad_small]
  · intro x hx t ht
    obtain ⟨hL, hrL, hrR, _, _, hE, hD, _, _⟩ :=
      undampedMixedDomain_facts S M.amp M.inRad M.pSlack M.maxSlope x hx
    refine ⟨?_, ?_, (M.solution_center x hx t ht).le⟩
    · exact (mixedProfiles_norm_le S.left _ _ _ t ht.1 hL hrL).trans hE.le
    · exact (mixedProfiles_norm_le S.right _ _ _ (1 - t) (by linarith [ht.2])
        hL hrR).trans hD.le

end Hilbert16.TerminalAnnuli
