import Hilbert16.Blueprint.Controls
import Hilbert16.ScalarSubdivision.RationalCorrectionFormula
/-! # Independent coordinate blocks for rational scalar corrections -/

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

def correctionArguments {K : Type*} {n N q : ℕ} (Y : Fin n → K)
    (Dre Dim : Fin q → K) (X : Fin N → K) (P : Fin q → K) :
    Fin (n + (q + q) + (N + q)) → K :=
  Fin.append (Fin.append Y (Fin.append Dre Dim)) (Fin.append X P)

def correctionUnitArguments {K : Type*} {n N q : ℕ}
    (z : Fin (n + (q + q) + (N + q)) → K) : Fin n → K :=
  fun k => z (Fin.castAdd (N + q) (Fin.castAdd (q + q) k))

def correctionDirectionReal {K : Type*} {n N q : ℕ}
    (z : Fin (n + (q + q) + (N + q)) → K) : Fin q → K :=
  fun k => z (Fin.castAdd (N + q) (Fin.natAdd n (Fin.castAdd q k)))

def correctionDirectionImag {K : Type*} {n N q : ℕ}
    (z : Fin (n + (q + q) + (N + q)) → K) : Fin q → K :=
  fun k => z (Fin.castAdd (N + q) (Fin.natAdd n (Fin.natAdd q k)))

def correctionNumeratorArguments {K : Type*} {n N q : ℕ}
    (z : Fin (n + (q + q) + (N + q)) → K) : Fin N → K :=
  fun k => z (Fin.natAdd (n + (q + q)) (Fin.castAdd q k))

def correctionPoleArguments {K : Type*} {n N q : ℕ}
    (z : Fin (n + (q + q) + (N + q)) → K) : Fin q → K :=
  fun k => z (Fin.natAdd (n + (q + q)) (Fin.natAdd N k))

theorem correctionArguments_blocks {K : Type*} {n N q : ℕ} (Y : Fin n → K)
    (Dre Dim : Fin q → K) (X : Fin N → K) (P : Fin q → K) :
    correctionUnitArguments (correctionArguments Y Dre Dim X P) = Y ∧
      correctionDirectionReal (correctionArguments Y Dre Dim X P) = Dre ∧
      correctionDirectionImag (correctionArguments Y Dre Dim X P) = Dim ∧
      correctionNumeratorArguments (correctionArguments Y Dre Dim X P) = X ∧
      correctionPoleArguments (correctionArguments Y Dre Dim X P) = P := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext k <;>
    simp only [correctionUnitArguments, correctionDirectionReal, correctionDirectionImag,
    correctionNumeratorArguments, correctionPoleArguments, correctionArguments,
    Fin.append_left, Fin.append_right, and_self]

theorem correctionUnitArguments_analytic {n N q : ℕ}
    (z : ComplexSpace (n + (q + q) + (N + q))) :
    AnalyticAt ℂ (@correctionUnitArguments ℂ n N q) z := by
  apply AnalyticAt.pi
  intro k
  exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt z

#print axioms correctionArguments_blocks
#print axioms correctionUnitArguments_analytic

end Hilbert16.ScalarSubdivision
