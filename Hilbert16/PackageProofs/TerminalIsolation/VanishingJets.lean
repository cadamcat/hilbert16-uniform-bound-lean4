import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PackageProofs.TerminalIsolation.IndependentJets
/-!
# Vanishing independent jets on the ordinary zero room

Source: 03-separation.tex:1065–1094,1226–1238; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem terminalIndependentJet_zero {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) :
    complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) x = 0 := by
  induction word generalizing x with
  | nil => rfl
  | cons slot rest ih =>
      simp only [complexIndependentJet]
      rw [show complexIndependentJet rest (fun _ : ComplexSpace d => (0 : ℂ)) =
        fun _ => (0 : ℂ) from funext ih]
      rw [fderiv_const_apply (0 : ℂ)]
      simp

theorem terminalIndependentJet_eq_zero_of_eqOn {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ∀ x ∈ U, f x = 0)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word f x = 0 :=
  (terminalIndependentJet_eqOn_open (g := fun _ => (0 : ℂ)) hU hf word hx).trans
    (terminalIndependentJet_zero word x)

end Hilbert16.PackageProofs.TerminalIsolation
