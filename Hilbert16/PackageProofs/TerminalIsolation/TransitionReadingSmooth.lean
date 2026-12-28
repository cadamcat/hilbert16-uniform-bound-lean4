import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.TerminalIsolation.JetSums
import Hilbert16.PackageProofs.TerminalIsolation.TransitionFormula
/-!
# Smooth readings of the actual finite transition

Source: 03-separation.tex:132–147; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Smooth readings of its finite atom list give a smooth transition on the
same independent neighbourhood. -/
theorem terminalTransition_reading_smooth {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (p : Fin m) (ell : Space m) (terms : List ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (W : Set (ComplexSpace (n + k)))
    (hatoms : ∀ atom ∈ (PacketFormula.transition sign p (prefixCoefficients ell p) terms).atoms,
      ContDiffOn ℝ (⊤ : ℕ∞) (v atom) W) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      ((PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval v) W := by
  have hprefix : PacketAtom.raw (C := C) sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
      (PacketFormula.transition sign p (prefixCoefficients ell p) terms).atoms := by
    simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms, PacketFormula.sum]
  have hterms : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => Complex.exp ((-(c : ℂ)) * Complex.exp (v (.logarithm sign p p) x)) *
        v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)) x) W := by
    intro c hc
    exact ((contDiffOn_const.mul
      (hatoms _ (terminalTransition_log_atom_mem sign p (prefixCoefficients ell p) terms hc)).cexp).cexp).mul
      (hatoms _ (terminalTransition_child_atom_mem sign p (prefixCoefficients ell p) terms hc))
  have hs := (hatoms _ hprefix).sub (terminalSmooth_listSum terms _ W hterms)
  exact hs.congr fun x _ => terminalTransition_eval v sign p (prefixCoefficients ell p) terms x

end Hilbert16.PackageProofs.TerminalIsolation
