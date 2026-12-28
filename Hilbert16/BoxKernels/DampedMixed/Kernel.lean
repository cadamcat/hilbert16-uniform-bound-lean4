import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryFamily
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Domain
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.BoxKernels.DampedMixed.Pending.WorkingRoom
import Hilbert16.BoxKernels.DampedMixed.Room
import Hilbert16.TerminalAnnuli.MixedAdmitted
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedMargins
import Hilbert16.TerminalAnnuli.MixedProjections
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# The damped mixed kernel, its certificate and its library

For every damped mixed spec and every numerical room, the admitted domain,
its margins, the damped passage and its analytic transfer form an actual
independent scalar kernel whose mixed normal-form certificate holds
literally. Below the fixed library room of the spec it is an admitted
primitive.
Source: 08-mixed.tex:3-65.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli Set

variable {S : MixedSpec} (M : DampedRoom S)

namespace DampedRoom

/-- The damped mixed kernel of a room. -/
def kernel : ScalarKernel (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) where
  kind := .mixed
  role := mixedRole _ _ _
  domain := M.domain
  domain_open := dampedMixedDomain_open S M.amp M.inRad M.pSlack
  marginCount := mixedMarginCount S
  margin := fun j x => dampedMarginVec S M.amp M.inRad M.pSlack x j
  margin_analytic := fun j => (dampedMargin_analytic_univ S M.amp M.inRad M.pSlack j).mono
    (subset_univ _)
  margin_positive := fun x hx =>
    (dampedMargin_mem_iff S M.amp M.inRad M.pSlack M.amp_pos M.inRad_pos M.pSlack_pos x).mp hx
  positive_margin_complete := fun p b _ hlim hmargin =>
    dampedMargin_complete S M.amp M.inRad M.pSlack M.amp_pos M.inRad_pos M.pSlack_pos p b hlim
      hmargin
  stateDomain := dampedStateDomain S M.amp M.inRad M.pSlack
  stateDomain_open := dampedStateDomain_open S M.amp M.inRad M.pSlack
  field := fun w => dampedField S w.1 w.2.1 w.2.2
  field_analytic := dampedField_analytic S M.amp M.inRad M.pSlack M.amp_lt_profile M.pSlack_small
  input := mixedInput _ _ _
  input_analytic := (mixedInput_analytic _ _ _).mono (subset_univ _)
  solution := M.solution
  solution_initial := fun x hx => (M.solution_spec x hx).1
  solution_room := fun x hx t ht =>
    dampedStateDomain_mem S M.amp M.inRad M.pSlack M.amp_lt_profile x hx t ht _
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
  refine dampedStateDomain_mem S M.amp M.inRad M.pSlack M.amp_lt_profile x hx t ht z ?_
  have h := M.solution_center x hx t ht
  have h' : |z - M.solution x t| < (S.stateRadius - M.inRad) / 4 := hz
  calc |z - S.stateCenter| ≤ |z - M.solution x t| + |M.solution x t - S.stateCenter| :=
        abs_sub_le _ _ _
    _ < S.stateRadius := by linarith [M.inRad_small]

/-- Admission in rate form, for damped specs. -/
theorem domain_iff (hdamp : S.damped = true) (mS : ℝ) (x : MixedPoint S) :
    x ∈ M.domain ↔
      0 < mixedLength _ _ _ x ∧ 0 < mixedSlope _ _ _ x ∧
      (S.damped = false → mixedSlope _ _ _ x / mixedLength _ _ _ x < mS) ∧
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
      dampedMixedDomain_facts S M.amp M.inRad M.pSlack x hx
    exact ⟨hL, dampedMixedDomain_slope S M.amp M.inRad M.pSlack x hx,
      fun h => absurd (hdamp.symm.trans h) (by decide), hrL, hrR, hfL, hfR, hE, hD, hz, hη⟩
  · rintro ⟨hL, hW, -, hrL, hrR, hfL, hfR, hE, hD, hz, hη⟩
    refine mem_iUnion.mpr ⟨mixedSlope _ _ _ x / mixedLength _ _ _ x + 1,
      hL, hW, ?_, ?_, ?_, ?_, ?_, hE, hD, hz, hη⟩
    · show mixedSlope _ _ _ x < (mixedSlope _ _ _ x / mixedLength _ _ _ x + 1) *
        mixedLength _ _ _ x
      rw [add_mul, div_mul_cancel₀ _ hL.ne']
      linarith
    · exact Set.mem_iInter.mpr fun j => (mixed_rate_pos_iff S.left _ _ hL j).mp (hrL j)
    · exact Set.mem_iInter.mpr fun j => (mixed_rate_pos_iff S.right _ _ hL j).mp (hrR j)
    · exact Set.mem_iInter₂.mpr fun j hj =>
        (mixed_rate_lower_iff S.left _ _ _ hL j).mp (hfL j hj)
    · exact Set.mem_iInter₂.mpr fun j hj =>
        (mixed_rate_lower_iff S.right _ _ _ hL j).mp (hfR j hj)

/-- The mixed normal-form certificate of the room's damped kernel. -/
def certificate (hdamp : S.damped = true) : MixedCertificate M.kernel S where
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
  maxSlope := S.slopeLimit + 2
  maxSlope_large := by linarith
  admitted := by
    intro x
    simp only [mixedEquiv_apply]
    exact M.domain_iff hdamp _ x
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
    simp only [mixedEquiv_apply, hdamp, ite_true]
    rfl

/-- Rooms exist with any admissible input radius and parameter slack and
arbitrarily small amplitude. -/
theorem exists_le (hc : S.stateCenter = 0) (a i p : ℝ) (ha : 0 < a) (hi : 0 < i)
    (hiR : i < S.stateRadius) (hp : 0 < p) (hpR : p < S.parameterRadius) :
    ∃ M : DampedRoom S, M.amp ≤ a ∧ M.inRad = i ∧ M.pSlack = p := by
  obtain ⟨R, hRa, hRi, hRp, -⟩ := MixedRoom.exists_le S a i p (S.slopeLimit + 2) ha hi hiR hp hpR
    (by linarith)
  let M : DampedRoom S :=
    { amp := R.amp
      inRad := i
      pSlack := p
      amp_pos := R.amp_pos
      amp_small := R.amp_small
      inRad_pos := hi
      inRad_small := hiR
      pSlack_pos := hp
      pSlack_small := hpR
      variation := by rw [← hRi]; exact R.variation
      center := hc }
  exact ⟨M, hRa, rfl, rfl⟩

/-- An admitted primitive from a damped room with its library. -/
def admitted (hdamp : S.damped = true)
    (L : RetestablePrimitiveLibrary (.mixed S (M.certificate hdamp))) :
    AdmittedPrimitive (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) where
  kernel := M.kernel
  model := .mixed S (M.certificate hdamp)
  library := L
  state_room := M.stateRoom
  working_room := M.workingRoom_bounds

end DampedRoom

/-- The fixed library input room of a damped spec admits every smaller room's
kernel. Uses the frozen mixed library family as a named input. -/
theorem damped_room_library (S : MixedSpec) (hdamp : S.damped = true) :
    ∃ a i p : ℝ, 0 < a ∧ 0 < i ∧ 0 < p ∧ ∀ M : DampedRoom S, M.amp ≤ a → M.inRad ≤ i →
      M.pSlack ≤ p → Nonempty (RetestablePrimitiveLibrary (.mixed S (M.certificate hdamp))) := by
  obtain ⟨B, hB⟩ := mixed_library_family S
  exact ⟨B.amplitude, B.inputRadius, B.parameterRadius, B.amplitude_positive,
    B.input_positive, B.parameter_positive,
    fun M ha hi hp => hB _ M.kernel (M.certificate hdamp) ⟨ha, hi, hp⟩⟩

end Hilbert16.BoxKernels
