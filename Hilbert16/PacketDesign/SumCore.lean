import Mathlib.Analysis.Calculus.FDeriv.Add
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OrdinaryArithmetic
/-!
# Packet core of a sum

The operated atlas is the sum of the two atlases. Backgrounds, logarithms,
primitive lifts, cutoffs, and the real scale stay with the first summand.
The real domain is the intersection, and the real value is the sum.
Source: `04-calculus.tex:184–205,245–277`.
-/

noncomputable section

namespace Hilbert16.PacketDesign

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Set Filter
open Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Independent jets add on an open room where both functions are smooth.
Source: `04-calculus.tex:184–196,351–403`. -/
theorem complexIndependentJet_add {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f g : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ∀ word : List (ComplexDerivativeSlot d), ∀ x ∈ U,
      complexIndependentJet word (f + g) x =
        complexIndependentJet word f x + complexIndependentJet word g x
  | [], _, _ => rfl
  | slot :: word, x, hx => by
    obtain ⟨j, imaginary⟩ := slot
    have hsmoothF := independentJet_smooth hU hf word
    have hsmoothG := independentJet_smooth hU hg word
    rw [complexIndependentJet, complexIndependentJet, complexIndependentJet]
    have heq : complexIndependentJet word (f + g) =ᶠ[𝓝 x]
        complexIndependentJet word f + complexIndependentJet word g := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact complexIndependentJet_add hU hf hg word y hy
    let dir : ℂ := if imaginary = true then Complex.I else 1
    change (fderiv ℝ (complexIndependentJet word (f + g)) x) (Pi.single j dir) =
      (fderiv ℝ (complexIndependentJet word f) x) (Pi.single j dir) +
        (fderiv ℝ (complexIndependentJet word g) x) (Pi.single j dir)
    rw [heq.fderiv_eq, fderiv_add
      ((hsmoothF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      ((hsmoothG.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
    rfl

end Hilbert16.PacketDesign
