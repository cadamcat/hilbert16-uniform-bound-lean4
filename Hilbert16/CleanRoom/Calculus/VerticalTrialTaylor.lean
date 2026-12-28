import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.HistoryComparison
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.FlagPaths.TaylorPoly
/-! # The prescribed Taylor candidate on the vertical residual intervals -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.FlagContours
open scoped ContDiff

variable {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b}

/-- At a fixed real column the unknown block of the Taylor trial is a
polynomial of signed height. Source: `04-calculus.tex:825–839,856–867`. -/
theorem branchTaylor_contDiff_vertical (branch : Space (n + k) → Space q)
    (T : PacketTest F n b R) (N : ℕ) (sign : Bool) (u : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v => branchTaylor branch T N (atHeight sign u v)) := by
  apply contDiff_pi.mpr
  intro i
  let ref : ℝ → ℂ := fun t => (branch (packetRealSourcePath T t) i : ℂ)
  have form : (fun v => branchTaylor branch T N (atHeight sign u v) i) =
      realTaylor N ref u ∘ (fun v => lateralSign sign * v) := by
    funext v
    simp only [Function.comp_apply, branchTaylor, atHeight_re, atHeight_im, ref, packetRealSourcePath]
  rw [form, Hilbert16.FlagPaths.realTaylor_eq]
  exact (ContDiff.sum fun a _ => contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_id.pow a))).comp (contDiff_const.mul contDiff_id)

/-- A bound for the real jets furnishing the Taylor center gives a bound
for all vertical jets of that center on the unit height interval. The
orientation of the lateral segment does not affect the norms.
Source: `04-calculus.tex:835–839,847–864`. -/
theorem branchTaylor_verticalJet_norm_le (branch : Space (n + k) → Space q)
    (T : PacketTest F n b R) (N r : ℕ) (sign : Bool) (u : ℝ) (i : Fin q)
    {v C : ℝ} (height : |v| ≤ 1)
    (coeff : ∀ a ≤ N, ‖realJet a (fun t => (branch (packetRealSourcePath T t) i : ℂ)) u‖ ≤ C) :
    ‖realJet r (fun w => branchTaylor branch T N (atHeight sign u w) i) v‖ ≤ (N + 1) * C := by
  let ref : ℝ → ℂ := fun t => (branch (packetRealSourcePath T t) i : ℂ)
  have form : (fun w => branchTaylor branch T N (atHeight sign u w) i) =
      fun w => realTaylor N ref u (lateralSign sign * w) := by
    funext w
    simp only [branchTaylor, atHeight_re, atHeight_im, ref, packetRealSourcePath]
  rw [form]
  cases sign
  · have bound := Hilbert16.FlagPaths.norm_realJet_realTaylor_le N ref u r
      (v := -v) (by simpa using height) coeff
    simpa [lateralSign, realJet, ← iteratedDeriv_eq_iterate, iteratedDeriv_comp_neg, norm_smul] using bound
  · simpa [lateralSign] using Hilbert16.FlagPaths.norm_realJet_realTaylor_le N ref u r height coeff

#print axioms branchTaylor_contDiff_vertical
#print axioms branchTaylor_verticalJet_norm_le

end Hilbert16.CleanRoom
