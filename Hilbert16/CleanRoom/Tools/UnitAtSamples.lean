import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Tools.UnitWitness
import Hilbert16.Retest.PrefixSupport
/-! # A width evaluating to a smaller flag scale

The product of the analytic identity at h^δ with h^(−δ)
equals one. The independent computation of the second factor
would require the larger scale exp S to be bounded by a fixed
multiple of S.
Source: `05-elimination.tex:264–269,283–306,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.OpeningCharge

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def trial : Width 1 1 2 1 := ⟨γ, orders.2.1, cancel δ⟩

def sample (i : ℕ) : Space (1 + 1) := ![0, (i : ℝ) + 1]

def atScale (x : Space (1 + 1)) : Space 2 := ![Real.exp (x 1), x 1]

theorem trial_width (x : Space (1 + 1)) :
    trial.formula.eval 0 atScale x = Real.exp (-(x 1)) := by
  change (cancel δ : PacketFormula 1 1 2 1).eval 0 atScale x *
    Real.exp (-(∑ i, γ i * atScale x i)) = _
  rw [cancel_value]
  simp [γ, atScale, Fin.sum_univ_two]

theorem trial_not_moderate :
    ¬ Factors.moderate δ (atScale ∘ sample) (trial.formula.eval 0 atScale ∘ sample) := by
  have large : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  rw [show trial.formula.eval 0 atScale = fun x => Real.exp (-(x 1)) from funext trial_width]
  exact unit_fails _ large

#print axioms trial_width
#print axioms trial_not_moderate

end Hilbert16.CleanRoom.OpeningCharge
