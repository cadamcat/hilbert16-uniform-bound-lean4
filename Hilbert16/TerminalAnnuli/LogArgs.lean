import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Endpoint arguments of a logarithmic mixed letter

The letter parameter block holds the atlas parameter, the ordinary factor
parameters with the amplitude `A₀` appended, and the profile coefficients.
From a left chart and a right chart, the mixed arguments are the clock
length, the clock `κ A₀ L`, the left amplitudes at the left endpoint, the
right amplitudes after right-amplitude cancellation, zero input, and the
ordinary block. The output is the normalized state displacement.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (C : LogChartAtlas P) (i j : Fin C.count)
variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k)

/-- The letter parameter dimension. -/
abbrev logParamCount : ℕ := C.paramCount + ((k + 1) + r)

section Coordinates

variable {C}

def latl (y : Space (logParamCount C (k := k) (r := r) + 4)) : Space C.paramCount :=
  blk1 C.paramCount ((k + 1) + r) (blk1 _ 4 y)

def leta (y : Space (logParamCount C (k := k) (r := r) + 4)) : Space (k + 1) :=
  blk1 (k + 1) r (blk2 C.paramCount ((k + 1) + r) (blk1 _ 4 y))

def lchi (y : Space (logParamCount C (k := k) (r := r) + 4)) : Space r :=
  blk2 (k + 1) r (blk2 C.paramCount ((k + 1) + r) (blk1 _ 4 y))

def lend (y : Space (logParamCount C (k := k) (r := r) + 4)) : Space 4 :=
  blk2 _ 4 y

def leftPt (y : Space (logParamCount C (k := k) (r := r) + 4)) : Space (C.paramCount + 2) :=
  Fin.append (latl y) (leftPlaneL (lend y))

def rightPt (y : Space (logParamCount C (k := k) (r := r) + 4)) : Space (C.paramCount + 2) :=
  Fin.append (latl y) (rightPlaneL (lend y))

end Coordinates

/-- The letter parameter of a field. -/
def logLetterParam (C : LogChartAtlas P) (ord : Space a → Space k) (A₀ : Space a → ℝ)
    (χ : Space a → Space r) (V : PolynomialVectorField) : Space (logParamCount C (k := k) (r := r)) :=
  Fin.append (C.param V) (Fin.append (Fin.snoc (α := fun _ => ℝ) (ord (A.parameter V))
    (A₀ (A.parameter V))) (χ (A.parameter V)))

section Values

variable {C D}

def lΘL (y : Space (logParamCount C (k := k) (r := r) + 4)) : ℝ := C.clock i (leftPt y)
def lΥL (y : Space (logParamCount C (k := k) (r := r) + 4)) : ℝ := C.state i (leftPt y)
def lΘR (y : Space (logParamCount C (k := k) (r := r) + 4)) : ℝ := C.clock j (rightPt y)
def lΥR (y : Space (logParamCount C (k := k) (r := r) + 4)) : ℝ := C.state j (rightPt y)
def lA0 (y : Space (logParamCount C (k := k) (r := r) + 4)) : ℝ := leta y (Fin.last k)
def lLen (y : Space (logParamCount C (k := k) (r := r) + 4)) : ℝ := lΘR j y - lΘL i y

end Values

/-- Left amplitudes at the left endpoint. -/
def lE (y : Space (logParamCount C (k := k) (r := r) + 4)) : Space nL := fun l =>
  lchi y (D.σ (.inl l)) * Real.exp ((D.a (D.σ (.inl l)) : ℝ) * lΘL i y +
    (D.β (D.σ (.inl l)) : ℝ) * lΥL i y)

/-- Right amplitudes after right-amplitude cancellation. -/
def lH (y : Space (logParamCount C (k := k) (r := r) + 4)) : Space nR := fun l =>
  lchi y (D.σ (.inr l)) * Real.exp ((D.a (D.σ (.inr l)) : ℝ) * lΘR j y +
    (D.β (D.σ (.inr l)) : ℝ) * lΥL i y +
    (D.β (D.σ (.inr l)) : ℝ) * (lA0 y * lLen i j y))

/-- The mixed arguments of a logarithmic letter. -/
def logArgsOf (y : Space (logParamCount C (k := k) (r := r) + 4)) : MixedPoint D.spec :=
  (mixedEquiv _ _ _).symm (lLen i j y, (D.κ : ℝ) * lA0 y * lLen i j y, lE C i D y,
    lH C i j D y, 0, leta y)

/-- The normalized output displacement. -/
def logOutput (y : Space (logParamCount C (k := k) (r := r) + 4)) : ℝ :=
  lΥR j y - lΥL i y - lA0 y * lLen i j y

/-- Points where both endpoints lie in their charts. -/
def logChartSet : Set (Space (logParamCount C (k := k) (r := r) + 4)) :=
  {y | leftPt y ∈ C.domain i ∧ rightPt y ∈ C.domain j}

section Projections

variable {C i j D}

@[simp] theorem mixedLength_logArgs (y : Space (logParamCount C (k := k) (r := r) + 4)) :
    mixedLength _ _ _ (logArgsOf C i j D y) = lLen i j y := by
  simp [logArgsOf, ← mixedEquiv_fst]

@[simp] theorem mixedSlope_logArgs (y : Space (logParamCount C (k := k) (r := r) + 4)) :
    mixedSlope _ _ _ (logArgsOf C i j D y) = (D.κ : ℝ) * lA0 y * lLen i j y := by
  simp [logArgsOf, ← mixedEquiv_slope]

@[simp] theorem mixedLeft_logArgs (y : Space (logParamCount C (k := k) (r := r) + 4)) :
    mixedLeft _ _ _ (logArgsOf C i j D y) = lE C i D y := by
  simp [logArgsOf, ← mixedEquiv_left]
  rfl

@[simp] theorem mixedRight_logArgs (y : Space (logParamCount C (k := k) (r := r) + 4)) :
    mixedRight _ _ _ (logArgsOf C i j D y) = lH C i j D y := by
  simp [logArgsOf, ← mixedEquiv_right]
  rfl

@[simp] theorem mixedInput_logArgs (y : Space (logParamCount C (k := k) (r := r) + 4)) :
    mixedInput _ _ _ (logArgsOf C i j D y) = 0 := by
  simp [logArgsOf, ← mixedEquiv_input]

@[simp] theorem mixedParam_logArgs (y : Space (logParamCount C (k := k) (r := r) + 4)) :
    mixedParam _ _ _ (logArgsOf C i j D y) = leta y := by
  simp [logArgsOf, ← mixedEquiv_param]
  rfl

end Projections

#print axioms mixedLength_logArgs
#print axioms mixedParam_logArgs

end Hilbert16.TerminalAnnuli
