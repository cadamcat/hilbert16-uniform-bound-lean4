import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.PacketCalculus.ExponentialTranslation
/-! # Finite independent-jet formulas for the exponential Taylor defect -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest Set Filter
open scoped BigOperators Topology

/-- One Faà term retains the Taylor defect at the number of outer derivatives.
Source: 04-calculus.tex:299–313,325–346. -/
def exponentialRemainderJetTerm {d : ℕ} (N : ℕ) (f : ComplexSpace d → ℂ)
    (p : ℂ × List (List (ComplexDerivativeSlot d))) (x : ComplexSpace d) : ℂ :=
  p.1 * ((p.2.map fun u => complexIndependentJet u f x).prod) *
    (Complex.exp (f x) - exponentialTaylor (N - p.2.length) (f x))

/-- Evaluate a finite Faà list with the outer Taylor defects left in place.
Source: 04-calculus.tex:299–313,325–346. -/
def exponentialRemainderJetEval {d : ℕ}
    (terms : List (ℂ × List (List (ComplexDerivativeSlot d))))
    (N : ℕ) (f : ComplexSpace d → ℂ) (x : ComplexSpace d) : ℂ :=
  (terms.map fun p => exponentialRemainderJetTerm N f p x).sum

end Hilbert16.ExponentialMonomial
