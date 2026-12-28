import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.PacketCalculus.AmbientJetProducts
namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {d : ℕ}

/-- Sums of jet-bounded smooth functions.
Sketch: `independentJet_add` and `norm_add_le`. -/
theorem jetBound_add {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {x : ComplexSpace d} (hx : x ∈ U)
    {N : ℕ} {A B : ℝ} (hfA : JetBound f x N A) (hgB : JetBound g x N B) :
    JetBound (fun y => f y + g y) x N (A + B) := by
  intro w hw
  rw [independentJet_add hU hf hg w hx]
  exact (norm_add_le _ _).trans (add_le_add (hfA w hw) (hgB w hw))

end Hilbert16.ExponentialMonomial
