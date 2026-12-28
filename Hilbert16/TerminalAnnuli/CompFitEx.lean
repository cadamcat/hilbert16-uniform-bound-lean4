import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.TerminalAnnuli.CompIn6
import Hilbert16.TerminalAnnuli.CompIn8
import Hilbert16.TerminalAnnuli.CompLetter
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.RoomFit
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Existence of trimmed-letter systems

Fitted large rooms admit step boxes and exponential radii fitting every
trimmed letter, so every trimmed letter over a literal atlas has a terminal
letter system.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k)
variable (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec) (Δ : ℝ)

theorem exists_compFit (hΔ : 0 < Δ) (h1 : RoomFit M1) (h2 : RoomFit M2) :
    ∃ (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (_ : 0 < Rf) (Bb : StepBox D.reverse.spec) (Nb : ℕ)
      (Rb : ℝ) (_ : 0 < Rb) (R' : ℝ) (_ : 0 < R'), CompFit D M1 M2 Δ Bf Nf Rf Bb Nb Rb R' := by
  have h2Δ : 0 < 2 * Δ := by linarith
  set tF : Fin nR → ℝ := fun l =>
    |(D.β (D.σ (.inr l)) : ℝ)| * (M1.maxSlope * (2 * Δ)) / |(D.κ : ℝ)|
  set tB : Fin nL → ℝ := fun l =>
    |(D.reverse.β (D.reverse.σ (.inr l)) : ℝ)| * (M2.maxSlope * (2 * Δ)) / |(D.reverse.κ : ℝ)|
  have hms1 : 0 < M1.maxSlope := by linarith [M1.maxSlope_large, D.spec.slopeLimit_nonnegative]
  have hms2 : 0 < M2.maxSlope := by
    linarith [M2.maxSlope_large, D.reverse.spec.slopeLimit_nonnegative]
  have htF : ∀ l, 0 ≤ tF l := fun l => by simp only [tF]; positivity
  have htB : ∀ l, 0 ≤ tB l := fun l => by simp only [tB]; positivity
  obtain ⟨Bf, Nf, Rf, hRf0, hF⟩ := exists_gFit M1 (2 * Δ) (∑ l, tF l) h2Δ
    (Finset.sum_nonneg fun l _ => htF l) h1
  obtain ⟨Bb, Nb, Rb, hRb0, hB⟩ := exists_gFit M2 (2 * Δ) (∑ l, tB l) h2Δ
    (Finset.sum_nonneg fun l _ => htB l) h2
  have hRf : 0 < Rf := lt_of_le_of_lt (Finset.sum_nonneg fun l _ => htF l) hRf0
  have hRb : 0 < Rb := lt_of_le_of_lt (Finset.sum_nonneg fun l _ => htB l) hRb0
  set tR : Fin nL ⊕ Fin nR → ℝ := fun l =>
    |(D.β (D.σ l) : ℝ)| * (D.spec.stateRadius + |D.spec.stateCenter|)
  have htR : ∀ l, 0 ≤ tR l := fun l => by
    have := D.spec.stateRadius_positive
    simp only [tR]; positivity
  have hsR := Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => htR l)
  refine ⟨Bf, Nf, Rf, hRf, Bb, Nb, Rb, hRb, 1 + ∑ l, tR l, by linarith, ⟨hF, hB, ?_, ?_, ?_⟩⟩
  · intro l hκ
    have hκp : 0 < |(D.κ : ℝ)| := abs_pos.mpr hκ
    have hle : tF l ≤ Rf := le_trans (Finset.single_le_sum (fun l _ => htF l) (Finset.mem_univ l))
      hRf0.le
    have e : |(D.β (D.σ (.inr l)) : ℝ)| * (M1.maxSlope * (2 * Δ)) = tF l * |(D.κ : ℝ)| := by
      simp only [tF]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hle hκp.le
  · intro l hκ
    have hκp : 0 < |(D.reverse.κ : ℝ)| := abs_pos.mpr hκ
    have hle : tB l ≤ Rb := le_trans (Finset.single_le_sum (fun l _ => htB l) (Finset.mem_univ l))
      hRb0.le
    have e : |(D.reverse.β (D.reverse.σ (.inr l)) : ℝ)| * (M2.maxSlope * (2 * Δ)) =
        tB l * |(D.reverse.κ : ℝ)| := by
      simp only [tB]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hle hκp.le
  · intro l
    have := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => htR l) (Finset.mem_univ l)
    show tR l < _
    linarith

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count)

/-- Every trimmed letter over a literal atlas, with fitted large rooms, has a
terminal letter system. -/
theorem comp_system_exists (M : MixedRoom D.spec)
    (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
    (hΔ : 0 < Δ) (h1 : RoomFit M1) (h2 : RoomFit M2) :
    Nonempty (TerminalLetterSystem (compPresentation (shortAtlas L0 hu) i j D M1 M2 Δ M)) := by
  obtain ⟨Bf, Nf, Rf, hRf, Bb, Nb, Rb, hRb, R', hR', hfit⟩ := exists_compFit D M1 M2 Δ hΔ h1 h2
  exact ⟨compSystem L0 hu i j D M1 M2 M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hR' hfit hΔ⟩

#print axioms comp_system_exists

end Hilbert16.TerminalAnnuli
