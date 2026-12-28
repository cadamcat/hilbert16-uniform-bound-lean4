import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.RoomFit
import Hilbert16.TerminalAnnuli.ShortAdm
import Hilbert16.TerminalAnnuli.ShortLetter
import Hilbert16.TerminalAnnuli.ShortLetterSys
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepOp
/-!
# Step fits for rooms with state room to spare

A room whose state radius is below a third of the spec's state radius, and
whose parameter slack is at most half the parameter radius, admits a step
box, a step count and an exponential radius fitting every short letter of
bounded length. Hence every such short letter has a terminal letter system.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k) (M1 : MixedRoom D.spec) (Lmax : ℝ)

/-- Every fitted room has a step fit for every positive length bound. -/
theorem exists_shortStepFit (hL : 0 < Lmax) (hfit : RoomFit M1) :
    ∃ (B : StepBox D.spec) (R : ℝ) (_ : 0 < R) (N : ℕ), ShortStepFit D M1 Lmax B R N := by
  have hSR := D.spec.stateRadius_positive
  have hin0 := M1.inRad_pos
  set ζ := (M1.inRad + (D.spec.stateRadius - M1.inRad) / 4 + D.spec.stateRadius / 2) / 2
  have hζlo : M1.inRad + (D.spec.stateRadius - M1.inRad) / 4 ≤ ζ := by
    have := hfit.inRad
    simp only [ζ]
    linarith
  have hζ0 : 0 < ζ := by
    have := hfit.inRad
    simp only [ζ]
    linarith
  have hζS : 2 * ζ < D.spec.stateRadius := by
    have := hfit.inRad
    simp only [ζ]
    linarith
  obtain ⟨N, hN, B, hwL, hwW, hwE, hwZ, hwP⟩ :=
    exists_step_box M1 Lmax ζ hL hζ0 hζS hfit.pSlack
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hms : 0 < M1.maxSlope := by
    linarith [M1.maxSlope_large, D.spec.slopeLimit_nonnegative]
  set tL : Fin D.spec.left.count → ℝ := fun l => (|(D.spec.left.intercept l : ℝ)| +
    |(D.spec.left.slope l : ℝ)| * M1.maxSlope) * Lmax
  set tR : Fin D.spec.right.count → ℝ := fun l => (|(D.spec.right.intercept l : ℝ)| +
    |(D.spec.right.slope l : ℝ)| * M1.maxSlope) * Lmax
  set tD : Fin D.spec.right.count → ℝ := fun l =>
    |(D.β (D.σ (.inr l)) : ℝ)| * (M1.maxSlope * Lmax) / |(D.κ : ℝ)|
  have htL : ∀ l, 0 ≤ tL l := fun l => by simp only [tL]; positivity
  have htR : ∀ l, 0 ≤ tR l := fun l => by simp only [tR]; positivity
  have htD : ∀ l, 0 ≤ tD l := fun l => by simp only [tD]; positivity
  set R := 1 + ∑ l, tL l + ∑ l, tR l + ∑ l, tD l
  have hsL := Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => htL l)
  have hsR := Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => htR l)
  have hsD := Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => htD l)
  have hR : 0 < R := by simp only [R]; linarith
  refine ⟨B, R, hR, N, ⟨hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hwL]; field_simp; rfl
  · rw [hwW]; field_simp; rfl
  · rw [hwE]
  · rw [hwP]
  · rw [hwZ]; exact hζlo
  · intro l
    have := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => htL l) (Finset.mem_univ l)
    show tL l < R
    simp only [R]
    linarith
  · intro l
    have := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => htR l) (Finset.mem_univ l)
    show tR l < R
    simp only [R]
    linarith
  · intro l hκ
    have hκpos : 0 < |(D.κ : ℝ)| := abs_pos.mpr hκ
    have := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => htD l) (Finset.mem_univ l)
    have hle : tD l ≤ R := by simp only [R]; linarith
    have e : |(D.β (D.σ (.inr l)) : ℝ)| * (M1.maxSlope * Lmax) = tD l * |(D.κ : ℝ)| := by
      simp only [tD]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hle hκpos.le

variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count)

/-- Every short logarithmic letter over a literal chart presentation, with a
fitted large room and a positive length bound, has a terminal letter system. -/
theorem short_system_exists (hL : 0 < Lmax) (hfit : RoomFit M1) :
    Nonempty (TerminalLetterSystem (shortPresentation (shortAtlas L0 hu) i j D M1 Lmax)) := by
  obtain ⟨B, R, hR, N, hf⟩ := exists_shortStepFit D M1 Lmax hL hfit
  exact ⟨shortSystem L0 hu i j D M1 Lmax B R hR N hf⟩

#print axioms short_system_exists

end Hilbert16.TerminalAnnuli
