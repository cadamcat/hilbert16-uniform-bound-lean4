import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.PacketCalculus.AmbientJetBounds
namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {d : ℕ}

/-- Products of jet-bounded smooth functions.
Sketch: for `w` with `w.length ≤ N` apply `norm_independentJet_mul_le` with the
bounds `A`, `B` (sublists of `w` have length `≤ N` by `List.Sublist.length_le`),
then `2 ^ w.length ≤ 2 ^ N` (`pow_le_pow_right₀`) and multiply out. -/
theorem jetBound_mul {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {x : ComplexSpace d} (hx : x ∈ U)
    {N : ℕ} {A B : ℝ} (hfA : JetBound f x N A) (hgB : JetBound g x N B) :
    JetBound (fun y => f y * g y) x N ((2 : ℝ) ^ N * A * B) := by
  intro w hw
  have hA : 0 ≤ A := hfA.nonneg
  have hB : 0 ≤ B := hgB.nonneg
  have hfj : ∀ v, v.Sublist w → ‖complexIndependentJet v f x‖ ≤ A := by
    intro v hv
    exact hfA v ((List.Sublist.length_le hv).trans hw)
  have hgj : ∀ v, v.Sublist w → ‖complexIndependentJet v g x‖ ≤ B := by
    intro v hv
    exact hgB v ((List.Sublist.length_le hv).trans hw)
  calc
    ‖complexIndependentJet w (fun y => f y * g y) x‖ ≤
        (2 : ℝ) ^ w.length * A * B :=
      norm_independentJet_mul_le hU hf hg w hx hA hB hfj hgj
    _ = ((2 : ℝ) ^ w.length) * (A * B) := by ring
    _ ≤ ((2 : ℝ) ^ N) * (A * B) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw)
        (mul_nonneg hA hB)
    _ = (2 : ℝ) ^ N * A * B := by ring

end Hilbert16.ExponentialMonomial
