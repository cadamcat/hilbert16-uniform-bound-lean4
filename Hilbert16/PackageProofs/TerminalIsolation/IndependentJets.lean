import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Root
import Hilbert16.Blueprint.PacketTests
/-!
# Independent jets respect equality on an open neighbourhood

Source: 03-separation.tex:1065–1116,1226–1238; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem terminalIndependentJet_eqOn_open {d : ℕ}
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hfg : ∀ x ∈ U, f x = g x)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word f x = complexIndependentJet word g x := by
  induction word generalizing x with
  | nil =>
      simpa only [complexIndependentJet] using hfg x hx
  | cons slot rest ih =>
      simp only [complexIndependentJet]
      have hrest : Set.EqOn (complexIndependentJet rest f)
          (complexIndependentJet rest g) U := by
        intro y hy
        exact ih hy
      have hev := hrest.eventuallyEq_of_mem (hU.mem_nhds hx)
      rw [Filter.EventuallyEq.fderiv_eq hev]

end Hilbert16.PackageProofs.TerminalIsolation
