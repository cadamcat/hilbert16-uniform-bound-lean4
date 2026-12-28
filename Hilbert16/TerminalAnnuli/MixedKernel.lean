import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedMargins
import Hilbert16.TerminalAnnuli.MixedProjections
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
/-!
# The undamped mixed kernel and its normal-form certificate

For every undamped mixed spec and every numerical room, the admitted domain,
its squared margins, the clamped-Picard passage and its analytic transfer
form an actual independent scalar kernel. Its layout is the block
equivalence, so the mixed normal-form certificate holds literally, and the
quarter-gap tube around each passage is a uniform state room.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

/-- Argument roles by block: clocks, amplitudes, input state, parameters. -/
def mixedRole (e h p : ℕ) (i : Fin (1 + (1 + (e + (h + (1 + p)))))) : ArgumentRole :=
  if i.val < 2 then .clock
  else if i.val < 2 + e + h then .amplitude
  else if i.val = 2 + e + h then .inputState
  else .fieldParameter

theorem mixedEquiv_apply (e h p : ℕ) (x : Space (1 + (1 + (e + (h + (1 + p)))))) :
    mixedEquiv e h p x = (mixedLength e h p x, mixedSlope e h p x, mixedLeft e h p x,
      mixedRight e h p x, mixedInput e h p x, mixedParam e h p x) := rfl

variable {S : MixedSpec} (M : MixedRoom S)

namespace MixedRoom

/-- The undamped mixed kernel of a room. -/
def kernel : ScalarKernel (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) where
  kind := .mixed
  role := mixedRole _ _ _
  domain := M.domain
  domain_open := undampedMixedDomain_open S M.amp M.inRad M.pSlack M.maxSlope
  marginCount := mixedMarginCount S
  margin := fun j x => mixedMarginVec S M.amp M.inRad M.pSlack M.maxSlope x j
  margin_analytic := mixedMargin_analytic S M.amp M.inRad M.pSlack M.maxSlope
  margin_positive := fun x hx =>
    (mixedMargin_mem_iff S M.amp M.inRad M.pSlack M.maxSlope M.amp_pos M.inRad_pos
      M.pSlack_pos x).mp hx
  positive_margin_complete := fun p b _ hlim hmargin =>
    mixedMargin_complete S M.amp M.inRad M.pSlack M.maxSlope M.amp_pos M.inRad_pos
      M.pSlack_pos p b hlim hmargin
  stateDomain := mixedStateDomain S M.amp M.inRad M.pSlack M.maxSlope
  stateDomain_open := mixedStateDomain_open S M.amp M.inRad M.pSlack M.maxSlope
  field := fun w => mixedField S w.1 w.2.1 w.2.2
  field_analytic := mixedField_analytic S M.amp M.inRad M.pSlack M.maxSlope
    M.amp_lt_profile M.pSlack_small
  input := mixedInput _ _ _
  input_analytic := (mixedInput_analytic _ _ _).mono (subset_univ _)
  solution := M.solution
  solution_initial := fun x hx => (M.solution_spec x hx).1
  solution_room := fun x hx t ht =>
    mixedStateDomain_mem S M.amp M.inRad M.pSlack M.maxSlope M.amp_lt_profile x hx t ht _
      (by have := M.solution_center x hx t ht; linarith [M.inRad_small])
  solution_derivative := fun x hx t ht => ((M.solution_spec x hx).2 t ht).1
  transfer := fun x => M.solution x 1
  transfer_identity := fun _ _ => rfl
  transfer_analytic := M.transfer_analytic

theorem kernel_domain : M.kernel.domain = M.domain := rfl

theorem kernel_transfer (x : MixedPoint S) : M.kernel.transfer x = M.solution x 1 := rfl

/-- The quarter-gap tube is a uniform state room. -/
theorem stateRoom : UniformKernelStateRoom M.kernel := by
  refine ⟨(S.stateRadius - M.inRad) / 4, by linarith [M.inRad_small], ?_⟩
  intro x hx t ht z hz
  refine mixedStateDomain_mem S M.amp M.inRad M.pSlack M.maxSlope M.amp_lt_profile x hx t ht z ?_
  have h := M.solution_center x hx t ht
  have h' : |z - M.solution x t| < (S.stateRadius - M.inRad) / 4 := hz
  calc |z - S.stateCenter| ≤ |z - M.solution x t| + |M.solution x t - S.stateCenter| :=
        abs_sub_le _ _ _
    _ < S.stateRadius := by linarith [M.inRad_small]

/-- Admission in rate form, for undamped specs. -/
theorem domain_iff (hdamp : S.damped = false) (x : MixedPoint S) :
    x ∈ M.domain ↔
      0 < mixedLength _ _ _ x ∧ 0 < mixedSlope _ _ _ x ∧
      (S.damped = false → mixedSlope _ _ _ x / mixedLength _ _ _ x < M.maxSlope) ∧
      (∀ j, 0 < S.left.rate (mixedSlope _ _ _ x / mixedLength _ _ _ x) j) ∧
      (∀ j, 0 < S.right.rate (mixedSlope _ _ _ x / mixedLength _ _ _ x) j) ∧
      (∀ j ∈ S.left.fast, S.fastLower / 2 <
        S.left.rate (mixedSlope _ _ _ x / mixedLength _ _ _ x) j) ∧
      (∀ j ∈ S.right.fast, S.fastLower / 2 <
        S.right.rate (mixedSlope _ _ _ x / mixedLength _ _ _ x) j) ∧
      ‖mixedLeft _ _ _ x‖ < M.amp ∧ ‖mixedRight _ _ _ x‖ < M.amp ∧
      |mixedInput _ _ _ x - S.stateCenter| < M.inRad ∧
      ‖mixedParam _ _ _ x - S.parameterCenter‖ < M.pSlack := by
  constructor
  · intro hx
    obtain ⟨hL, hrL, hrR, hfL, hfR, hE, hD, hz, hη⟩ :=
      undampedMixedDomain_facts S M.amp M.inRad M.pSlack M.maxSlope x hx
    obtain ⟨_, hW, hS, _⟩ := hx
    refine ⟨hL, hW, fun _ => ?_, hrL, hrR, hfL, hfR, hE, hD, hz, hη⟩
    rw [div_lt_iff₀ hL]
    exact hS
  · rintro ⟨hL, hW, hS, hrL, hrR, hfL, hfR, hE, hD, hz, hη⟩
    refine ⟨hL, hW, ?_, ?_, ?_, ?_, ?_, hE, hD, hz, hη⟩
    · have h := hS hdamp
      rw [div_lt_iff₀ hL] at h
      exact h
    · exact Set.mem_iInter.mpr fun j => (mixed_rate_pos_iff S.left _ _ hL j).mp (hrL j)
    · exact Set.mem_iInter.mpr fun j => (mixed_rate_pos_iff S.right _ _ hL j).mp (hrR j)
    · exact Set.mem_iInter₂.mpr fun j hj =>
        (mixed_rate_lower_iff S.left _ _ _ hL j).mp (hfL j hj)
    · exact Set.mem_iInter₂.mpr fun j hj =>
        (mixed_rate_lower_iff S.right _ _ _ hL j).mp (hfR j hj)

/-- The mixed normal-form certificate of the room's kernel. -/
def certificate (hdamp : S.damped = false) : MixedCertificate M.kernel S where
  kind_eq := rfl
  layout := mixedEquiv _ _ _
  amplitude := M.amp
  amplitude_positive := M.amp_pos
  amplitude_small := M.amp_lt_profile
  inputRadius := M.inRad
  inputRadius_positive := M.inRad_pos
  inputRadius_small := M.inRad_small
  parameterSlack := M.pSlack
  parameterSlack_positive := M.pSlack_pos
  parameterSlack_small := M.pSlack_small
  maxSlope := M.maxSlope
  maxSlope_large := M.maxSlope_large
  admitted := by
    intro x
    simp only [mixedEquiv_apply]
    exact M.domain_iff hdamp x
  input_identity := by
    intro x _
    simp only [mixedEquiv_apply]
    rfl
  trajectory_room := by
    intro x hx t ht
    have := M.solution_center x hx t ht
    show |M.solution x t - S.stateCenter| < S.stateRadius
    linarith [M.inRad_small]
  field_identity := by
    intro x t z _ _
    simp only [mixedEquiv_apply, hdamp, Bool.false_eq_true, ite_false, zero_add]
    rfl

end MixedRoom

#print axioms MixedRoom.kernel
#print axioms MixedRoom.stateRoom
#print axioms MixedRoom.certificate

end Hilbert16.TerminalAnnuli
