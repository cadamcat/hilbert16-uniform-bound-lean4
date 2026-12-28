import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.ExpJetFormShape
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.ImplicitCorrection
/-! # Explicit finite scale coefficients on the original ambient room -/

noncomputable section

open Classical
open scoped BigOperators

namespace Hilbert16.PacketCalculus.CurrentRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}

/-- The actual highest scale derivatives, with the original room and word.
Source: 04-calculus.tex:356–378. -/
def scaleHighestVector (R : CurrentRoom C sign band)
    (w : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) : Fin m → ℂ :=
  fun i => complexIndependentJet w (R.scaleValue i) x

/-- The actual same-order current background derivatives.
Source: 04-calculus.tex:356–378. -/
def backgroundHighestVector (R : CurrentRoom C sign band)
    (w : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) : Fin m → ℂ :=
  fun i => complexIndependentJet w
    ((C.background sign band i).value (R.background i)) x

/-- Same-order scale coefficients from the original triangular flag identity.
Free rows vanish; no derivative unknown occurs in these entries.
Source: 04-calculus.tex:315–336,356–378. -/
def scaleLinearMatrix (R : CurrentRoom C sign band) (x : ComplexSpace (n + k)) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun i l => if i ∈ Set.range F.freeNode then 0
    else R.scaleValue i x * (F.coefficient i l : ℂ)

/-- The original dependent scale multiplying its own background derivative.
Source: 04-calculus.tex:315–336,356–378. -/
def scaleBackgroundMatrix (R : CurrentRoom C sign band) (x : ComplexSpace (n + k)) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun i => if i ∈ Set.range F.freeNode then 0 else R.scaleValue i x

/-- Explicit known terms: independent coordinate jets at free nodes, and the
literal lower-order exponential jet tail at dependent nodes. The chosen free
coordinate is a witness of the original free-node map, not an unknown jet.
Source: 04-calculus.tex:356–378. -/
def scaleLowerVector (R : CurrentRoom C sign band)
    (w : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) : Fin m → ℂ :=
  fun i => if hi : i ∈ Set.range F.freeNode then
    complexIndependentJet w (fun y : ComplexSpace (n + k) =>
      y (Fin.natAdd n (Classical.choose hi))) x
  else R.scaleValue i x * expJetEval (expJetForm w).tail
    ((C.logarithm sign band i).value (R.logarithm i)) x

/-- A finite polynomial in the exact triangular scale matrix.
Source: 04-calculus.tex:356–378. -/
def scaleFiniteResolvent (R : CurrentRoom C sign band) (x : ComplexSpace (n + k)) :
    Matrix (Fin m) (Fin m) ℂ :=
  ∑ q ∈ Finset.range m, (R.scaleLinearMatrix x) ^ q

/-- Explicit coefficients of the highest current background jets after the
finite scale elimination. They use only original scales and flag constants.
Source: 04-calculus.tex:356–378. -/
def scaleBackgroundCoefficients (R : CurrentRoom C sign band)
    (x : ComplexSpace (n + k)) : Matrix (Fin m) (Fin m) ℂ :=
  R.scaleFiniteResolvent x * R.scaleBackgroundMatrix x

/-- The corresponding finite forcing from known coordinate and lower jets.
Source: 04-calculus.tex:356–378. -/
def scaleLowerForcing (R : CurrentRoom C sign band)
    (w : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) : Fin m → ℂ :=
  Matrix.mulVec (R.scaleFiniteResolvent x) (R.scaleLowerVector w x)

end Hilbert16.PacketCalculus.CurrentRoom
