import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Finite coefficient forms for differentiated source defects -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- A source defect of an ambient jet, evaluated along an explicit input map.
Choosing the identity input gives an independent defect; a holomorphic test
input and its real and imaginary directions give the path defect.
Source: 04-calculus.tex:356–367,407–452. -/
def ambientSourceDefect {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (vIm vRe : V) (input : V → ComplexSpace d) (x : V)
    (f : ComplexSpace d → ℂ) (word : List (ComplexDerivativeSlot d)) : ℂ :=
  fderiv ℝ (fun y => complexIndependentJet word f (input y)) x vIm -
    Complex.I * fderiv ℝ (fun y => complexIndependentJet word f (input y)) x vRe

/-- One linear source term keeps its original source word and every
remaining factor word, including repeated factors.
Source: 04-calculus.tex:407–452. -/
structure ExponentialSourceTerm (d : ℕ) where
  sourceWord : List (ComplexDerivativeSlot d)
  coefficient : ℂ
  factorWords : List (List (ComplexDerivativeSlot d))

/-- Differentiate the exponential factor once, or one indexed Faà factor.
Indices retain multiplicities even when factor words are equal.
Source: 04-calculus.tex:356–367,407–452. -/
def exponentialSourceForm {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    List (ExponentialSourceTerm d) :=
  (expJetForm word).flatMap fun p =>
    { sourceWord := [], coefficient := p.1, factorWords := p.2 } ::
      (List.finRange p.2.length).map fun i =>
        { sourceWord := p.2.get i, coefficient := p.1, factorWords := p.2.eraseIdx i.val }

/-- The coefficient multiplies the same exponential and all unselected jets.
Source: 04-calculus.tex:407–452. -/
def ExponentialSourceTerm.factor {d : ℕ} (p : ExponentialSourceTerm d)
    (f : ComplexSpace d → ℂ) (x : ComplexSpace d) : ℂ :=
  p.coefficient * ((p.factorWords.map fun u => complexIndependentJet u f x).prod) *
    Complex.exp (f x)

end Hilbert16.ExponentialMonomial
