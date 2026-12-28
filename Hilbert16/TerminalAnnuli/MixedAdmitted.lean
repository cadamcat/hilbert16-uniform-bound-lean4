import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryFamily
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.Pending.MixedWorkingRoom
/-!
# Admitted undamped mixed primitives

Numerical rooms exist below any prescribed amplitude, with prescribed input
radius, parameter slack and maximal slope. Below the fixed library input
room of the spec, the room's kernel with its literal certificate is an
admitted primitive: it carries the retestable library of the mixed family.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Set

/-- Rooms exist with any admissible input radius, parameter slack and maximal
slope, and arbitrarily small amplitude. -/
theorem MixedRoom.exists_le (S : MixedSpec) (a i p m : ℝ) (ha : 0 < a) (hi : 0 < i)
    (hiR : i < S.stateRadius) (hp : 0 < p) (hpR : p < S.parameterRadius)
    (hm : S.slopeLimit + 1 < m) :
    ∃ M : MixedRoom S, M.amp ≤ a ∧ M.inRad = i ∧ M.pSlack = p ∧ M.maxSlope = m := by
  set k : ℝ := 2 * S.field.bound / S.profileRadius *
    ((S.left.fast.card + S.right.fast.card) * (2 / S.fastLower)) with hk
  have hB := S.field.bound_positive
  have hρ := S.profileRadius_positive
  have hlow := S.fastLower_positive
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  set g : ℝ := (S.stateRadius - i) / 4 with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  set amp : ℝ := min a (min (S.profileRadius / 4) (g / (k + 1))) with hamp
  have hamp0 : 0 < amp := lt_min ha (lt_min (by linarith) (div_pos hg0 (by linarith)))
  have hamp1 : amp ≤ a := min_le_left _ _
  have hamp2 : amp ≤ S.profileRadius / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hamp3 : amp ≤ g / (k + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hvar : 2 * S.field.bound / S.profileRadius *
      ((S.left.fast.card + S.right.fast.card) * (2 * amp / S.fastLower)) ≤ g := by
    have e : 2 * S.field.bound / S.profileRadius *
        ((S.left.fast.card + S.right.fast.card) * (2 * amp / S.fastLower)) = k * amp := by
      rw [hk]; ring
    rw [e]
    have h1 : k * amp ≤ k * (g / (k + 1)) := mul_le_mul_of_nonneg_left hamp3 hk0
    have h2 : k * (g / (k + 1)) ≤ g := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  let M : MixedRoom S :=
    { amp := amp
      inRad := i
      pSlack := p
      maxSlope := m
      amp_pos := hamp0
      amp_small := by linarith
      inRad_pos := hi
      inRad_small := hiR
      pSlack_pos := hp
      pSlack_small := hpR
      maxSlope_large := hm
      variation := hvar }
  exact ⟨M, hamp1, rfl, rfl, rfl⟩

/-- Rooms exist with amplitude squeezed between a prescribed lower and upper
bound, when the spec radii allow it. The construction is the same `min` as
in `exists_le`; the lower bound is what the trim rooms need. -/
theorem MixedRoom.exists_amp_between (S : MixedSpec) (a b i p m : ℝ) (ha : 0 < a)
    (hb : 0 < b) (hb1 : b ≤ a) (hb2 : b ≤ S.profileRadius / 4)
    (hb3 : b ≤ ((S.stateRadius - i) / 4) /
      ((2 * S.field.bound / S.profileRadius *
        ((S.left.fast.card + S.right.fast.card) * (2 / S.fastLower))) + 1))
    (hi : 0 < i) (hiR : i < S.stateRadius) (hp : 0 < p)
    (hpR : p < S.parameterRadius) (hm : S.slopeLimit + 1 < m) :
    ∃ M : MixedRoom S, b ≤ M.amp ∧ M.amp ≤ a ∧ M.inRad = i ∧ M.pSlack = p ∧
      M.maxSlope = m := by
  set k : ℝ := 2 * S.field.bound / S.profileRadius *
    ((S.left.fast.card + S.right.fast.card) * (2 / S.fastLower)) with hk
  have hB := S.field.bound_positive
  have hρ := S.profileRadius_positive
  have hlow := S.fastLower_positive
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  set g : ℝ := (S.stateRadius - i) / 4 with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  set amp : ℝ := min a (min (S.profileRadius / 4) (g / (k + 1))) with hamp
  have hamp0 : 0 < amp := lt_min ha (lt_min (by linarith) (div_pos hg0 (by linarith)))
  have hamp1 : amp ≤ a := min_le_left _ _
  have hamp2 : amp ≤ S.profileRadius / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hamp3 : amp ≤ g / (k + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hbamp : b ≤ amp := le_min hb1 (le_min hb2 hb3)
  have hvar : 2 * S.field.bound / S.profileRadius *
      ((S.left.fast.card + S.right.fast.card) * (2 * amp / S.fastLower)) ≤ g := by
    have e : 2 * S.field.bound / S.profileRadius *
        ((S.left.fast.card + S.right.fast.card) * (2 * amp / S.fastLower)) = k * amp := by
      rw [hk]; ring
    rw [e]
    have h1 : k * amp ≤ k * (g / (k + 1)) := mul_le_mul_of_nonneg_left hamp3 hk0
    have h2 : k * (g / (k + 1)) ≤ g := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  let M : MixedRoom S :=
    { amp := amp
      inRad := i
      pSlack := p
      maxSlope := m
      amp_pos := hamp0
      amp_small := by linarith
      inRad_pos := hi
      inRad_small := hiR
      pSlack_pos := hp
      pSlack_small := hpR
      maxSlope_large := hm
      variation := hvar }
  exact ⟨M, hbamp, hamp1, rfl, rfl, rfl⟩

/-- The fixed library input room of an undamped spec admits every smaller
room's kernel. Uses the frozen mixed library family as a named input. -/
theorem mixed_room_library (S : MixedSpec) (hdamp : S.damped = false) :
    ∃ a i p : ℝ, 0 < a ∧ 0 < i ∧ 0 < p ∧ ∀ M : MixedRoom S, M.amp ≤ a → M.inRad ≤ i →
      M.pSlack ≤ p → Nonempty (RetestablePrimitiveLibrary (.mixed S (M.certificate hdamp))) := by
  obtain ⟨B, hB⟩ := mixed_library_family S
  exact ⟨B.amplitude, B.inputRadius, B.parameterRadius, B.amplitude_positive,
    B.input_positive, B.parameter_positive,
    fun M ha hi hp => hB _ M.kernel (M.certificate hdamp) ⟨ha, hi, hp⟩⟩

/-- An admitted primitive from a room with its library. -/
def MixedRoom.admitted {S : MixedSpec} (M : MixedRoom S) (hdamp : S.damped = false)
    (L : RetestablePrimitiveLibrary (.mixed S (M.certificate hdamp))) :
    AdmittedPrimitive (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) where
  kernel := M.kernel
  model := .mixed S (M.certificate hdamp)
  library := L
  state_room := M.stateRoom
  working_room := M.workingRoom_bounds hdamp

#print axioms MixedRoom.exists_le
#print axioms MixedRoom.exists_amp_between
#print axioms mixed_room_library
#print axioms MixedRoom.admitted

end Hilbert16.TerminalAnnuli
