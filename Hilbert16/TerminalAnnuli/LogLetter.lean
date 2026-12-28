import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogArgsAnalytic
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
/-!
# Logarithmic mixed letters

The argument graph of a letter is the explicit graph of its analytic
argument map over the open admitted base. The presentation pairs the
undamped mixed kernel of a room with the normalized output displacement;
the certificate is the mixed normal form with its retestable library and
uniform state room. The finite expression system of the letter is an
explicit input.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

/-- The explicit regular graph of an analytic map over an open base. -/
def explicitGraph {n m : ℕ} (B : Set (Space n)) (hB : IsOpen B) (β : Space n → Space m)
    (hβ : AnalyticOnNhd ℝ β B) : RegularGraph n m where
  base := B
  base_open := hB
  branch := β
  branch_analytic := hβ
  equation := fun z => blk2 n m z - β (blk1 n m z)
  ambient := {z | blk1 n m z ∈ B}
  ambient_open := hB.preimage (blk1 n m).continuous
  equation_analytic := fun z hz =>
    ((blk2 n m).analyticAt z).sub ((hβ _ hz).comp ((blk1 n m).analyticAt z))
  tied := by
    intro x hx
    refine ⟨?_, ?_⟩
    · show blk1 n m (Fin.append x (β x)) ∈ B
      rw [blk1_append]; exact hx
    · simp
  regular := by
    intro x _
    have heq : (fun y : Space m => blk2 n m (Fin.append x y) - β (blk1 n m (Fin.append x y))) =
        fun y => y - β x := by
      funext y; simp
    show Function.Bijective (fderiv ℝ (fun y : Space m =>
      blk2 n m (Fin.append x y) - β (blk1 n m (Fin.append x y))) (β x))
    rw [heq, fderiv_sub_const, fderiv_id']
    exact Function.bijective_id
  unique := by
    intro x _ y _ hy
    have h : blk2 n m (Fin.append x y) - β (blk1 n m (Fin.append x y)) = 0 := hy
    simp only [blk1_append, blk2_append] at h
    exact sub_eq_zero.mp h

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (C : LogChartAtlas P) (i j : Fin C.count)
variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k) (M : MixedRoom D.spec)

/-- The physical mismatch of a logarithmic letter. -/
def logMismatch (y : Space (logParamCount C (k := k) (r := r) + 4)) : ℝ :=
  logOutput C i j y - M.kernel.transfer (logArgsOf C i j D y)

/-- The presentation of a logarithmic mixed letter. -/
def logPresentation :
    TerminalPresentation (logParamCount C (k := k) (r := r) + 4)
      (1 + (1 + (nL + (nR + (1 + (k + 1)))))) where
  kernel := M.kernel
  arguments := explicitGraph (logBase i j D M) (logBase_open i j D M) (logArgsOf C i j D)
    (fun y hy => logArgsOf_analytic i j D hy.1)
  argument_admissible := fun y hy => hy.2
  outputCoordinate := logOutput C i j
  output_analytic := fun y hy => logOutput_analytic i j hy.1
  physicalMismatch := logMismatch C i j D M
  mismatch_analytic := fun y hy =>
    (logOutput_analytic i j hy.1).sub
      ((M.transfer_analytic _ hy.2).comp (logArgsOf_analytic i j D hy.1))
  tied_identity := fun _ _ => rfl

theorem logPresentation_base :
    (logPresentation C i j D M).arguments.base = logBase i j D M := rfl

/-- A logarithmic mixed letter, given its library and finite expression system. -/
def logLetter (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
    (sys : TerminalLetterSystem (logPresentation C i j D M))
    (ord : Space a → Space k) (A₀ : Space a → ℝ) (χ : Space a → Space r) : TerminalLetter where
  parameterCount := logParamCount C (k := k) (r := r)
  argumentCount := 1 + (1 + (nL + (nR + (1 + (k + 1)))))
  parameter := logLetterParam C ord A₀ χ
  presentation := logPresentation C i j D M
  certificate := .primitive (.mixed D.spec (M.certificate rfl)) lib M.stateRoom
  expressionSystem := sys

#print axioms explicitGraph
#print axioms logPresentation
#print axioms logLetter

end Hilbert16.TerminalAnnuli
