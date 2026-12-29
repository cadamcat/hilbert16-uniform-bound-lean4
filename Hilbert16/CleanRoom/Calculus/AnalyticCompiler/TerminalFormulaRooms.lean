import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.OrdinaryCoefficientComplex
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.TerminalSources
/-! # Complex rooms for the normalized terminal coefficient formula -/

noncomputable section

namespace Hilbert16.AnalyticOperations.OrdinaryData

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Set Filter Metric
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, ZeroCoefficientData (A.core i)}

/-- The fixed normalized terminal representative and its exact finite
colored formula agree on a COMPLEX neighborhood, including zero coefficients. -/
theorem analyticTerminalCoefficient_complex_formula (H : RegularOperation A B)
    (sign : Bool) (ν : Space m) :
    (analyticTerminalCoefficient H sign ν).value =ᶠ[𝓝 (fun i => (b i : ℂ))]
      analyticCoefficientValue H sign (exponentOfCoordinates m ν) := by
  simpa only [analyticOrdinaryCoefficient_value] using
    ordinaryCoefficient_complex_eventuallyEq (analyticTerminalCoefficient H sign ν)
      (analyticOrdinaryCoefficient H sign (exponentOfCoordinates m ν))

end Hilbert16.AnalyticOperations.OrdinaryData
