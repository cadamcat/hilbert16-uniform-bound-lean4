import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.SourceJetForms
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Finite symbolic source expansions of packet expressions -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Apply the independent derivative word in its original order.
Source: 04-calculus.tex:356–367,407–452. -/
def formulaJetWord (f : PacketFormula C) (word : List (ComplexDerivativeSlot (n + k))) :
    PacketFormula C :=
  word.foldr (fun slot g => PacketFormula.differentiate slot g) f

/-- The source expansion treats sums, products and exponentials of atoms and
coordinates. Inverse and explicit derivative nodes require their own rules;
they are excluded from this input class, while coefficient formulas retain jets.
Source: 04-calculus.tex:315–354,407–452. -/
def formulaSourceAdmissible : PacketFormula C → Prop
  | .constant _ => True
  | .coordinate _ => True
  | .atom _ => True
  | .add f g => formulaSourceAdmissible f ∧ formulaSourceAdmissible g
  | .mul f g => formulaSourceAdmissible f ∧ formulaSourceAdmissible g
  | .exp f => formulaSourceAdmissible f
  | .inv _ => False
  | .differentiate _ _ => False

/-- One term retains its original base atom, source word and actual symbolic
coefficient. The list order and repeated terms are part of the data.
Source: 04-calculus.tex:407–452. -/
structure FormulaSourceTerm (C : PacketCore Tag F n b) where
  atom : PacketAtom C
  sourceWord : List (ComplexDerivativeSlot (n + k))
  factor : PacketFormula C

/-- Reuse the indexed exponential coefficient form in the original packet
formula language, retaining all independent derivative factors.
Source: 04-calculus.tex:356–367,407–452. -/
def exponentialSourceFactorFormula (p : ExponentialSourceTerm (n + k))
    (f : PacketFormula C) : PacketFormula C :=
  .mul (.mul (.constant p.coefficient)
    ((p.factorWords.map fun u => formulaJetWord f u).foldr PacketFormula.mul (.constant 1)))
    (.exp f)

/-- The finite exact source list is computed before any point or source
estimate is chosen. Unsupported input constructors have an empty list and are
explicitly excluded by formulaSourceAdmissible in the exactness theorem.
Source: 04-calculus.tex:407–452. -/
def formulaSourceExpansion : PacketFormula C → List (ComplexDerivativeSlot (n + k)) →
    List (FormulaSourceTerm C)
  | .constant _, _ => []
  | .coordinate _, _ => []
  | .atom a, word => [{ atom := a, sourceWord := word, factor := .constant 1 }]
  | .add f g, word => formulaSourceExpansion f word ++ formulaSourceExpansion g word
  | .mul f g, word => (wordSplits word).flatMap fun uv =>
      ((formulaSourceExpansion f uv.1).map fun q =>
        { q with factor := .mul q.factor (formulaJetWord g uv.2) }) ++
      ((formulaSourceExpansion g uv.2).map fun q =>
        { q with factor := .mul (formulaJetWord f uv.1) q.factor })
  | .exp f, word => (exponentialSourceForm word).flatMap fun p =>
      (formulaSourceExpansion f p.sourceWord).map fun q =>
        { q with factor := .mul (exponentialSourceFactorFormula p f) q.factor }
  | .inv _, _ => []
  | .differentiate _ _, _ => []

end Hilbert16.ExponentialMonomial
