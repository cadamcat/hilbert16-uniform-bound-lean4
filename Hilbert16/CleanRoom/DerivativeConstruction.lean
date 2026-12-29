import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.CleanRoom.DerivativeSample
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RetainedLiftEvaluation
/-! # The construction underlying the selected derivative packet -/

noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.IndependentDerivatives
open Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))

/-- Keep the same construction at the point where packet formation
selects the result and all its retained tail data together.
Source: `04-calculus.tex:95–109,356–402`. -/
def derivativeConstruction : DerivativeConstruction C (symbols C law) i :=
  (Hilbert16.Blueprint.Packages.packet_independent_differentiation_retained C law.choose i).choose_spec.choose

theorem derivative_captured :
    DerivativeSourceCaptured law.choose (derivativeConstruction C law i) ∧
    complexDerivative C law i = (derivativeConstruction C law i).core :=
  let recipe := Hilbert16.Blueprint.Packages.packet_independent_differentiation_retained C law.choose i
  ⟨recipe.choose_spec.choose_spec.1, recipe.choose_spec.choose_spec.2.1⟩

theorem derivative_prepared_words :
    PreparationReadsWords (derivativeConstruction C law i).evaluationMap.prepare :=
  (derivative_captured C law i).1.prepare_words_mono
    (fun q => Hilbert16.RetestCompatibility.DerivativePassive.retainedSymbols_words_mono C law.choose q i)

theorem derivative_background : DerivativeBackgroundDomains (derivativeConstruction C law i) :=
  (derivative_captured C law i).1.evaluation.backgroundRawDomain

/-- The derivative retains pointwise coverage from its selected packet
on the prepared request. Source: 03-separation.tex:91–147 and
04-calculus.tex:95–109,356–402. -/
theorem derivative_prepared_coverage :
    let M := (derivativeConstruction C law i).evaluationMap
    PreparedCoverageTransport M.prepare M.refines M.evaluateOn :=
  (derivative_captured C law i).1.evaluation.coverage

theorem derivative_cutoff : DerivativeCutoffSources (derivativeConstruction C law i) :=
  (derivative_captured C law i).1.evaluation.cutoff

theorem derivative_root : DerivativeRootSources (derivativeConstruction C law i) := by
  obtain ⟨hm,A,_,hcore⟩ := (derivative_captured C law i).1.coreCaptured
  intro sign
  have eq : rootLabel hm = PacketLabel.root m := by
    refine Sigma.ext (Fin.ext rfl) ?_
    exact heq_of_eq (funext fun j => Fin.elim0 j)
  rw [← eq,hcore]
  exact A.root_eq sign

end Hilbert16.CleanRoom.Calculation
