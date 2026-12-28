import Hilbert16.Blueprint.Elimination.AdditiveLibraries.ToAdmittedPrimitive
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.OneRateLayerLibraryFamily
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerDomain
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LayerSolution
import Hilbert16.TerminalAnnuli.Pending.LayerWorkingRoom
/-!
# The zero-base one-rate kernel and its admitted primitive

For every zero-base layer spec and every numerical room, the admitted box,
its squared margins, the clamped-Picard passage and its analytic transfer
form an actual independent scalar kernel with the layer normal-form
certificate literally, and a uniform state room. Rooms exist above any
threshold and below any amplitude; above the library threshold and below
the library rooms of the spec the kernel is an admitted primitive.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Set

/-- Argument roles: the rate clock, amplitudes, input state, parameters. -/
def layerRole (e h p : ℕ) (i : Fin (1 + (e + (h + (1 + p))))) : ArgumentRole :=
  if i.val < 1 then .clock
  else if i.val < 1 + e + h then .amplitude
  else if i.val = 1 + e + h then .inputState
  else .fieldParameter

variable {S : LayerSpec} (M : LayerRoom S)

namespace LayerRoom

/-- The zero-base one-rate kernel of a room. -/
def kernel : ScalarKernel (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))) where
  kind := .oneRate
  role := layerRole _ _ _
  domain := M.domain
  domain_open := M.domain_open
  marginCount := layerMarginCount S.left.count S.right.count S.ordinaryDimension
  margin := fun j x => layerMarginVec _ _ _ M.thr M.amp M.inRad M.pSlack S.base.stateCenter
    S.base.parameterCenter x j
  margin_analytic := fun j => (layerMargin_analytic_univ _ _ _ _ _ _ _ _ _ j).mono (subset_univ _)
  margin_positive := fun x hx =>
    (layerMargin_mem_iff _ _ _ _ _ _ _ _ _ M.amp_pos M.inRad_pos M.pSlack_pos x).mp hx
  positive_margin_complete := fun p b _ hlim hmargin =>
    layerMargin_complete _ _ _ _ _ _ _ _ _ M.amp_pos M.inRad_pos M.pSlack_pos p b hlim hmargin
  stateDomain := layerStateDomain S M.thr M.amp M.inRad M.pSlack
  stateDomain_open := layerStateDomain_open S M.thr M.amp M.inRad M.pSlack
  field := fun w => layerField S w.1 w.2.1 w.2.2
  field_analytic := layerField_analytic S M.thr M.amp M.inRad M.pSlack M.pSlack_small
  input := layerInput _ _ _
  input_analytic := (layerInput_analytic _ _ _).mono (subset_univ _)
  solution := M.solution
  solution_initial := fun x hx => (M.solution_spec x hx).1
  solution_room := fun x hx t ht =>
    layerStateDomain_mem S M.thr M.amp M.inRad M.pSlack M.thr_nonneg M.amp_lt_profile x hx t ht _
      (by have := M.solution_center x hx t ht; linarith [M.inRad_lt_bound])
  solution_derivative := fun x hx t ht => ((M.solution_spec x hx).2 t ht).1
  transfer := fun x => M.solution x 1
  transfer_identity := fun _ _ => rfl
  transfer_analytic := M.transfer_analytic

theorem kernel_domain : M.kernel.domain = M.domain := rfl

theorem kernel_transfer (x : LayerPoint S) : M.kernel.transfer x = M.solution x 1 := rfl

/-- The quarter-gap tube is a uniform state room. -/
theorem stateRoom : UniformKernelStateRoom M.kernel := by
  have hbnd := M.inRad_lt_bound
  refine ⟨(S.base.stateBound - M.inRad) / 4, by linarith, ?_⟩
  intro x hx t ht z hz
  refine layerStateDomain_mem S M.thr M.amp M.inRad M.pSlack M.thr_nonneg M.amp_lt_profile
    x hx t ht z ?_
  have h := M.solution_center x hx t ht
  have h' : |z - M.solution x t| < (S.base.stateBound - M.inRad) / 4 := hz
  calc |z - S.base.stateCenter| ≤ |z - M.solution x t| + |M.solution x t - S.base.stateCenter| :=
        abs_sub_le _ _ _
    _ < S.base.stateBound := by linarith

/-- The layer normal-form certificate of the room's kernel. -/
def certificate (hthr : 0 < M.thr) : LayerCertificate M.kernel S where
  kind_eq := rfl
  layout := layerEquiv _ _ _
  threshold := M.thr
  threshold_positive := hthr
  amplitude := M.amp
  amplitude_positive := M.amp_pos
  amplitude_small := M.amp_lt_profile
  inputRadius := M.inRad
  inputRadius_positive := M.inRad_pos
  inputRadius_small := M.inRad_small
  parameterSlack := M.pSlack
  parameterSlack_positive := M.pSlack_pos
  parameterSlack_small := M.pSlack_small
  admitted := by
    intro x
    simp only [layerEquiv_apply]
    exact Iff.rfl
  input_identity := by
    intro x _
    simp only [layerEquiv_apply]
    rfl
  trajectory_room := by
    intro x hx t ht
    have := M.solution_center x hx t ht
    show |M.solution x t - S.base.stateCenter| < S.base.stateBound
    linarith [M.inRad_lt_bound]
  field_identity := by
    intro x t z _ _
    simp only [layerEquiv_apply]
    rfl

/-- The admitted primitive of a room with its library. -/
def admitted (hthr : 0 < M.thr) (L : RetestablePrimitiveLibrary (.layer S (M.certificate hthr))) :
    AdmittedPrimitive (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))) :=
  L.toAdmittedPrimitive M.stateRoom M.workingRoom_bounds

end LayerRoom

/-- Rooms exist above any threshold, below any amplitude, with prescribed
input radius and parameter slack. -/
theorem LayerRoom.exists_le (S : LayerSpec) (hbase : ∀ w, S.base.field.realValue w = 0)
    (θ a i p : ℝ) (hθ : 0 < θ) (ha : 0 < a) (hi : 0 < i) (hiR : i < S.base.stateRadius)
    (hp : 0 < p) (hpR : p < S.base.parameterRadius) :
    ∃ M : LayerRoom S, M.thr = θ ∧ M.amp ≤ a ∧ M.inRad = i ∧ M.pSlack = p := by
  set k : ℝ := 2 * S.field.bound / S.profileRadius * ((S.left.count + S.right.count) * 2)
    with hk
  have hB := S.field.bound_positive
  have hρ := S.profileRadius_positive
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hbnd : i < S.base.stateBound := lt_of_lt_of_le hiR (base_stateRadius_le_bound S.base)
  set g : ℝ := (S.base.stateBound - i) / 4 with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  set amp : ℝ := min a (min (S.profileRadius / 4) (g / (k + 1))) with hamp
  have hamp0 : 0 < amp := lt_min ha (lt_min (by linarith) (div_pos hg0 (by linarith)))
  have hamp1 : amp ≤ a := min_le_left _ _
  have hamp2 : amp ≤ S.profileRadius / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hamp3 : amp ≤ g / (k + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hvar : 2 * S.field.bound / S.profileRadius *
      ((S.left.count + S.right.count) * (2 * amp / 1)) ≤ g := by
    have e : 2 * S.field.bound / S.profileRadius *
        ((S.left.count + S.right.count) * (2 * amp / 1)) = k * amp := by rw [hk]; ring
    rw [e]
    have h1 : k * amp ≤ k * (g / (k + 1)) := mul_le_mul_of_nonneg_left hamp3 hk0
    have h2 : k * (g / (k + 1)) ≤ g := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  let M : LayerRoom S :=
    { thr := θ
      amp := amp
      inRad := i
      pSlack := p
      thr_nonneg := hθ.le
      amp_pos := hamp0
      amp_small := by linarith
      inRad_pos := hi
      inRad_small := hiR
      pSlack_pos := hp
      pSlack_small := hpR
      base_zero := hbase
      variation := hvar }
  exact ⟨M, rfl, hamp1, rfl, rfl⟩

/-- Library rooms: above the library threshold and below its rooms, the
room's kernel carries the one-rate library. Uses the frozen one-rate layer
library family as a named input. -/
theorem layer_room_library (S : LayerSpec) :
    ∃ θ a i p : ℝ, 1 < θ ∧ 0 < a ∧ 0 < i ∧ 0 < p ∧ ∀ (M : LayerRoom S) (hpos : 0 < M.thr),
      θ ≤ M.thr → M.amp ≤ a → M.inRad ≤ i → M.pSlack ≤ p →
        Nonempty (RetestablePrimitiveLibrary (.layer S (M.certificate hpos))) := by
  obtain ⟨_, _, B, hB⟩ := one_rate_layer_library_family S
  exact ⟨B.threshold, B.amplitude, B.inputRadius, B.parameterRadius, B.threshold_large,
    B.amplitude_positive, B.input_positive, B.parameter_positive,
    fun M hpos hθ ha hi hp =>
      ⟨(Classical.choice (hB _ M.kernel (M.certificate hpos) ⟨hθ, ha, hi, hp⟩)).library⟩⟩

#print axioms LayerRoom.kernel
#print axioms LayerRoom.stateRoom
#print axioms LayerRoom.certificate
#print axioms LayerRoom.exists_le
#print axioms layer_room_library

end Hilbert16.TerminalAnnuli
