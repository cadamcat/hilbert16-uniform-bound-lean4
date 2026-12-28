import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartDomain
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/- Proof sketch. `chartDomain E P f U = P.domain ∩ (U ∩ f ⁻¹' E.domain)`. `P.domain_open`;
`hf.continuousOn.isOpen_inter_preimage hU E.domain_open` (`ContinuousOn.isOpen_inter_preimage`)
gives `IsOpen (U ∩ f ⁻¹' E.domain)`; conclude with `IsOpen.inter`. -/
/-- The domain of a chart determination is open. -/
theorem isOpen_chartDomain (E : FlagChartExtension C) (P : FreePath F) {f : ℂ → ComplexSpace n}
    {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) : IsOpen (chartDomain E P f U) := by
  have hpre : IsOpen (U ∩ f ⁻¹' E.domain) :=
    hf.continuousOn.isOpen_inter_preimage hU E.domain_open
  have hset : chartDomain E P f U = P.domain ∩ (U ∩ f ⁻¹' E.domain) := rfl
  rw [hset]
  exact P.domain_open.inter hpre

end Hilbert16.OneRateLayers.PathSupply
