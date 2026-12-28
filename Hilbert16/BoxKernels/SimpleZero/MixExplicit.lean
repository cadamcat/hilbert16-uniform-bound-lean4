import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedLibraryFamilyExplicit
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.BoxKernels.DampedMixed.Room
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixFamily
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
/-!
# Damped mixed rooms with explicit lower bounds

The damped mixed libraries have rooms bounded below by one positive function
of the room data of the spec. A damped room is chosen explicitly from that
bound and the variation budget, so its amplitude and input radius are bounded
below by a function of the room data alone. For the damped specs of a
zero-exponent simple-root branch the room data depend only on the ordinary
dimension, the profile rates, the field bound and the radius of the form.
Source: 08-mixed.tex:41–64; 10-terminal.tex:76–80,220–252.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli Set Metric
open scoped Topology

/-- The explicit amplitude budget of the variation bound. -/
def ampBudget (D : MixedRoomData) : ℝ :=
  D.stateRadius * D.profileRadius * D.fastLower /
    (64 * D.fieldBound * ((D.left.fast.card : ℝ) + D.right.fast.card + 1))

/-- The explicit lower room of a damped spec, below a library room bound `κ`. -/
def dampedLow (κ : MixedRoomData → ℝ) (D : MixedRoomData) : ℝ :=
  min (κ D) (min (D.profileRadius / 4) (min (D.stateRadius / 2) (ampBudget D)))

theorem dampedLow_pos (κ : MixedRoomData → ℝ) (D : MixedRoomData) (hκ : 0 < κ D)
    (hp : 0 < D.profileRadius) (hs : 0 < D.stateRadius) (hf : 0 < D.fastLower)
    (hb : 0 < D.fieldBound) : 0 < dampedLow κ D := by
  unfold dampedLow ampBudget
  refine lt_min hκ (lt_min (by positivity) (lt_min (by positivity) ?_))
  positivity

theorem dampedLow_spec_pos (κ : MixedRoomData → ℝ) (hκ : ∀ D, 0 < κ D) (S : MixedSpec) :
    0 < dampedLow κ (mixedRoomData S) :=
  dampedLow_pos κ _ (hκ _) S.profileRadius_positive S.stateRadius_positive
    S.fastLower_positive S.field.bound_positive

/-- The variation bound at the explicit amplitude budget. -/
theorem variation_le_budget (S : MixedSpec) {amp : ℝ}
    (hamp : amp ≤ ampBudget (mixedRoomData S)) :
    mixedVariation S amp ≤ S.stateRadius / 16 := by
  have hb := S.field.bound_positive
  have hp := S.profileRadius_positive
  have hf := S.fastLower_positive
  have hs := S.stateRadius_positive
  set c : ℝ := (S.left.fast.card : ℝ) + S.right.fast.card with hc
  have hc0 : 0 ≤ c := by positivity
  have hv : mixedVariation S amp = amp * (4 * S.field.bound * c / (S.profileRadius * S.fastLower)) := by
    unfold mixedVariation
    rw [hc]
    field_simp
    ring
  have hK : 0 ≤ 4 * S.field.bound * c / (S.profileRadius * S.fastLower) := by positivity
  have hB : ampBudget (mixedRoomData S) =
      S.stateRadius * S.profileRadius * S.fastLower / (64 * S.field.bound * (c + 1)) := rfl
  rw [hv]
  calc amp * (4 * S.field.bound * c / (S.profileRadius * S.fastLower))
      ≤ S.stateRadius * S.profileRadius * S.fastLower / (64 * S.field.bound * (c + 1)) *
          (4 * S.field.bound * c / (S.profileRadius * S.fastLower)) :=
        mul_le_mul_of_nonneg_right (hB ▸ hamp) hK
    _ = S.stateRadius / 16 * (c / (c + 1)) := by
        field_simp
        ring
    _ ≤ S.stateRadius / 16 := by
        have : c / (c + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        nlinarith

namespace DampedRoom

/-- The explicit damped room below a library room bound `κ`. -/
def ofLow (S : MixedSpec) (hc : S.stateCenter = 0) (κ : MixedRoomData → ℝ)
    (hκ : ∀ D, 0 < κ D) : DampedRoom S where
  amp := dampedLow κ (mixedRoomData S)
  inRad := dampedLow κ (mixedRoomData S)
  pSlack := min (κ (mixedRoomData S)) (S.parameterRadius / 2)
  amp_pos := dampedLow_spec_pos κ hκ S
  amp_small := by
    have h1 : dampedLow κ (mixedRoomData S) ≤ S.profileRadius / 4 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith [S.profileRadius_positive]
  inRad_pos := dampedLow_spec_pos κ hκ S
  inRad_small := by
    have h1 : dampedLow κ (mixedRoomData S) ≤ S.stateRadius / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [S.stateRadius_positive]
  pSlack_pos := lt_min (hκ _) (by linarith [S.parameterRadius_positive])
  pSlack_small := (min_le_right _ _).trans_lt (by linarith [S.parameterRadius_positive])
  variation := by
    have h1 : dampedLow κ (mixedRoomData S) ≤ ampBudget (mixedRoomData S) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : dampedLow κ (mixedRoomData S) ≤ S.stateRadius / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hv := variation_le_budget S h1
    linarith [S.stateRadius_positive]
  center := hc

end DampedRoom

/-- The explicit damped rooms carry their libraries. Uses the explicit
damped mixed library family as a named input. -/
theorem damped_low_library :
    ∃ κ : MixedRoomData → ℝ, ∃ hκ : ∀ D, 0 < κ D, ∀ (S : MixedSpec) (hdamp : S.damped = true),
      Nonempty (RetestablePrimitiveLibrary
        (.mixed S ((DampedRoom.ofLow S (S.damped_center hdamp) κ hκ).certificate hdamp))) := by
  obtain ⟨κ, hκ, hL⟩ := mixed_damped_library_family_explicit
  refine ⟨κ, hκ, fun S hdamp => ?_⟩
  obtain ⟨B, hBa, hBi, hBp, hB⟩ := hL S hdamp
  refine hB _ _ _ ⟨?_, ?_, ?_⟩
  · exact (min_le_left _ _).trans hBa
  · exact (min_le_left _ _).trans hBi
  · exact (min_le_left _ _).trans hBp

section Zero

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- The rate list `|r_j|` of slope zero, all fast. -/
def absRates {n : ℕ} (r : Fin n → ℚ) : MixedRateList where
  count := n
  intercept := fun j => |r j|
  slope := fun _ => 0
  fast := Finset.univ

/-- The room data of the damped specs of a zero-exponent simple-root branch:
ordinary dimension `k`, profile rates `r`, field bound `fb` and radius `R`. -/
def zeroRoomData (k n : ℕ) (r : Fin n → ℚ) (fb R : ℝ) : MixedRoomData where
  damped := true
  left := absRates r
  right := absRates r
  ordinaryDimension := k
  fieldBound := fb
  slopeLimit := 0
  fastLower := 1 / (1 + ∑ j, 1 / |(r j : ℝ)|)
  stateRadius := R / 2
  parameterRadius := R / 2
  profileRadius := R / 4

theorem mixedRoomData_simpleZeroSpec (Fm : SimpleZeroForm N) (κ : ℝ)
    (ω0 : Space N.factor.ordinaryCount)
    (hω0 : ∃ x ∈ Fm.supp,
      ‖ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 4) :
    mixedRoomData (simpleZeroSpec Fm κ ω0 hω0) =
      zeroRoomData N.factor.ordinaryCount N.profiles.count N.profiles.clockPower
        ((|κ| + 1) * Fm.rem.bound) Fm.radius := rfl

/-- A finite family of explicit damped rooms with libraries covering the
realized ordinary blocks; every room is bounded below by the explicit lower
room of the branch's room data. -/
theorem exists_mixFamily_low (κl : MixedRoomData → ℝ) (hκl : ∀ D, 0 < κl D)
    (hlib : ∀ (S : MixedSpec) (hdamp : S.damped = true),
      Nonempty (RetestablePrimitiveLibrary
        (.mixed S ((DampedRoom.ofLow S (S.damped_center hdamp) κl hκl).certificate hdamp))))
    (Fm : SimpleZeroForm N) (κ : ℝ) :
    ∃ Fa : MixFamily Fm κ, ∀ q,
      dampedLow κl (zeroRoomData N.factor.ordinaryCount N.profiles.count N.profiles.clockPower
        ((|κ| + 1) * Fm.rem.bound) Fm.radius) ≤ (Fa.M q).amp ∧
      dampedLow κl (zeroRoomData N.factor.ordinaryCount N.profiles.count N.profiles.clockPower
        ((|κ| + 1) * Fm.rem.bound) Fm.radius) ≤ (Fa.M q).inRad := by
  classical
  have hnear : ∀ ω0 ∈ closure (physOrd Fm), ∃ x ∈ Fm.supp,
      ‖ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 4 := by
    intro ω0 hω0
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hω0 (Fm.radius / 4)
      (by linarith [Fm.radius_positive])
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, by rw [← dist_eq_norm]; exact hdist⟩
  set M : ∀ ω0 (h : ω0 ∈ closure (physOrd Fm)), DampedRoom (simpleZeroSpec Fm κ ω0 (hnear ω0 h)) :=
    fun ω0 h => DampedRoom.ofLow _ rfl κl hκl with hMdef
  set U : ∀ ω0 ∈ closure (physOrd Fm), Set (Space N.factor.ordinaryCount) :=
    fun ω0 h => ball ω0 (M ω0 h).pSlack with hU
  have hUn : ∀ ω0 (h : ω0 ∈ closure (physOrd Fm)), U ω0 h ∈ 𝓝 ω0 :=
    fun ω0 h => ball_mem_nhds _ (M ω0 h).pSlack_pos
  obtain ⟨t, ht⟩ := (physOrd_closure_compact Fm).elim_nhds_subcover' U hUn
  set e := t.equivFin
  refine ⟨{
    count := t.card
    ω0 := fun q => (e.symm q).1.1
    hω0 := fun q => hnear _ (e.symm q).1.2
    M := fun q => M _ (e.symm q).1.2
    lib := fun q => Classical.choice (hlib _ rfl)
    cover := fun x hx => ?_ }, fun q => ⟨le_rfl, le_rfl⟩⟩
  have hxω : N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) ∈ closure (physOrd Fm) :=
    subset_closure ⟨x, hx, rfl⟩
  obtain ⟨y, hyt, hcy⟩ := mem_iUnion₂.mp (ht hxω)
  refine ⟨e ⟨y, hyt⟩, ?_⟩
  generalize hy : e.symm (e ⟨y, hyt⟩) = z
  rw [Equiv.symm_apply_apply] at hy
  subst hy
  simpa [hU, mem_ball, dist_eq_norm] using hcy

end Zero

end Hilbert16.BoxKernels
