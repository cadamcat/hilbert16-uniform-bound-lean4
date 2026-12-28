import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.SourceJetForms
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
/-! # The symbolic source factors keep the actual independent jets -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- The symbolic derivative word evaluates to the same nested independent jet. -/
private theorem formulaJetWord_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (f : PacketFormula C)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (formulaJetWord f word).eval v = complexIndependentJet word (f.eval v) := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
    cases slot with
    | mk j imaginary =>
      simp only [formulaJetWord, List.foldr_cons, PacketFormula.eval]
      rw [show List.foldr (fun slot g => PacketFormula.differentiate slot g) f rest =
          formulaJetWord f rest by rfl, ih]
      rfl

/-- The folded product of symbolic jets evaluates to the product of the jets. -/
private theorem eval_factorWords {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (f : PacketFormula C)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (ws : List (List (ComplexDerivativeSlot (n + k)))) (x : ComplexSpace (n + k)) :
    ((ws.map fun u => formulaJetWord f u).foldr PacketFormula.mul (.constant 1)).eval v x =
      (ws.map fun u => complexIndependentJet u (f.eval v) x).prod := by
  induction ws with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, List.prod_cons, PacketFormula.eval]
    rw [formulaJetWord_eval, ih]

/-- Induct on the derivative word for formulaJetWord. Then evaluate the
finite product of these exact jets in exponentialSourceFactorFormula.
Neither identity requires regularity or changes the original valuation.
Source: 04-calculus.tex:356–367,407–452. -/
theorem formulaSourceValues {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (f : PacketFormula C)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) :
    (∀ word : List (ComplexDerivativeSlot (n + k)),
      (formulaJetWord f word).eval v = complexIndependentJet word (f.eval v)) ∧
    ∀ (p : ExponentialSourceTerm (n + k)) (x : ComplexSpace (n + k)),
      (exponentialSourceFactorFormula p f).eval v x = p.factor (f.eval v) x := by
  refine ⟨fun word => formulaJetWord_eval f v word, fun p x => ?_⟩
  simp only [exponentialSourceFactorFormula, ExponentialSourceTerm.factor, PacketFormula.eval]
  rw [eval_factorWords]

end Hilbert16.ExponentialMonomial
