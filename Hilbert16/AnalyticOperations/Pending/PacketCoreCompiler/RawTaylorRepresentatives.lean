import Hilbert16.AnalyticOperations.LiftedComposition
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawPrefixSupport
/-! # Actual representatives of finite raw Taylor coefficients -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set
open scoped Topology BigOperators

private theorem jet_analyticAt {s : ℕ} (word : List (Fin s))
    {f : ComplexSpace s → ℂ} {z : ComplexSpace s} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (analyticCoordinateJet word f) z := by
  induction word with
  | nil => exact hf
  | cons i rest ih =>
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).analyticAt _).comp ih.fderiv

/-- Every finite coordinate derivative of the operation is holomorphic
on the same argument domain. -/
theorem analyticCoordinateJet_on {s : ℕ} (word : List (Fin s))
    {f : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (analyticCoordinateJet word f) U :=
  fun z hz => jet_analyticAt word (hf z hz)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- All base and increment representatives retain one determination.
Only finitely many reachable colored words occur at a fixed prefix. -/
structure RawTaylorRepresentative (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) where
  base : AnalyticLiftedRepresentative (fun i => (A.core i).raw sign ⟨d, 0⟩)
  factor : ∀ (p : RawPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length),
    ((A.core (p.2.val q)).raw sign
      ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).Representative
  factor_lift : ∀ p q, ((A.core (p.2.val q)).raw sign
    ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).tag (factor p q) = base.lift

namespace RawTaylorRepresentative

variable {A : PacketTuple C s} {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
  (R : RawTaylorRepresentative A sign d μ)

end RawTaylorRepresentative

end Hilbert16.AnalyticOperations
