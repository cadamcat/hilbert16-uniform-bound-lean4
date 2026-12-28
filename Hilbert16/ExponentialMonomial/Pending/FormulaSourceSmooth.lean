import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.RemainderJets
/-! # Smoothness of finite admissible packet expressions -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Structural induction: constants and coordinates are smooth, the atomic
functions have their supplied smoothness, and sums/products/exponentials
preserve it. The admissibility guard excludes the two unsupported cases.
Source: 04-calculus.tex:95–109,356–367,407–452. -/
theorem formulaSourceSmooth {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (f : PacketFormula C)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    {U : Set (ComplexSpace (n + k))} (hf : formulaSourceAdmissible f)
    (hvalues : ∀ a ∈ f.atoms, ContDiffOn ℝ (⊤ : ℕ∞) (v a) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (f.eval v) U := by
  revert hf hvalues
  induction f with
  | constant c =>
    intro _ _
    simpa [PacketFormula.eval] using
      (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ComplexSpace (n + k) => c) U)
  | coordinate j =>
    intro _ _
    simpa [PacketFormula.eval] using contDiffOn_apply ℝ ℂ j U
  | atom a =>
    intro _ hvalues
    simpa [PacketFormula.eval] using hvalues a (List.mem_singleton.mpr rfl)
  | add f g ihf ihg =>
    intro hf hvalues
    have hf' : formulaSourceAdmissible f ∧ formulaSourceAdmissible g := by
      simpa [formulaSourceAdmissible] using hf
    have hvalues' : ∀ a ∈ f.atoms ++ g.atoms, ContDiffOn ℝ (⊤ : ℕ∞) (v a) U := by
      simpa [PacketFormula.atoms] using hvalues
    simpa [PacketFormula.eval] using
      (ihf hf'.1 (fun a ha => hvalues' a (List.mem_append_left g.atoms ha))).add
        (ihg hf'.2 (fun a ha => hvalues' a (List.mem_append_right f.atoms ha)))
  | mul f g ihf ihg =>
    intro hf hvalues
    have hf' : formulaSourceAdmissible f ∧ formulaSourceAdmissible g := by
      simpa [formulaSourceAdmissible] using hf
    have hvalues' : ∀ a ∈ f.atoms ++ g.atoms, ContDiffOn ℝ (⊤ : ℕ∞) (v a) U := by
      simpa [PacketFormula.atoms] using hvalues
    simpa [PacketFormula.eval] using
      (ihf hf'.1 (fun a ha => hvalues' a (List.mem_append_left g.atoms ha))).mul
        (ihg hf'.2 (fun a ha => hvalues' a (List.mem_append_right f.atoms ha)))
  | exp g ih =>
    intro hf hvalues
    have hf' : formulaSourceAdmissible g := by
      simpa [formulaSourceAdmissible] using hf
    have hvalues' : ∀ a ∈ g.atoms, ContDiffOn ℝ (⊤ : ℕ∞) (v a) U := by
      simpa [PacketFormula.atoms] using hvalues
    simpa [PacketFormula.eval] using (ih hf' hvalues').cexp
  | inv _ _ =>
    intro hf _
    simp [formulaSourceAdmissible] at hf
  | differentiate _ _ _ =>
    intro hf _
    simp [formulaSourceAdmissible] at hf

end Hilbert16.ExponentialMonomial
