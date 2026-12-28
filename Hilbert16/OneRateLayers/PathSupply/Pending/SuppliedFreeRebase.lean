import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeExactGrowth
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeGrowthAt
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeSuccessors
/-! # Same-path rebase of the selected chart states -/

noncomputable section

namespace Hilbert16.OneRateLayers.ChartDispersal

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The same-path rebase clause of every availability whose states are exactly the selected
chart states at planned requests with explicit free-node paths, at the rate constant `2`, along
the families whose labels grow at `X.growthBound` and whose members have the later-order chart
controls from common starts.
Source: 02-flags.tex:288–336,352–364; 03-separation.tex:91–98,106–112,1211–1299. -/
theorem suppliedFreeState_rebase (X : ChartDispersal A word array E)
    (V : PacketAvailability X.core X.plan) (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    (hall : ∀ s, PlannedFreeStateWithRooms X s → ∃ h, V.state h = s) :
    CertifiedRebaseClause V 2 X.growthBound (SuppliedFreeCertified X) := by
  apply CertifiedRebaseClause.of_unguarded
  intro R S hS R' hext hval hfit
  obtain ⟨⟨_, R₀, hR₀⟩, _⟩ := hV (S.history 0)
  have hR : R = (X.plan R₀).working := (S.request 0).symm.trans hR₀
  subst hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsub, -⟩ := hext.1
  obtain ⟨σ, hσ0, hσb, hfam⟩ :=
    suppliedFree_continueFamily X V hV hall S R' hext hval (X.plan_keeps R₀ R' hext hsub hfit)
      hS.2
  refine ⟨(X.plan R').working, (X.plan R').refines, X.plan_later _ R' hext,
    X.plan_fits R₀ R' hext hsub hfit, X.plan_joins R', (X.plan R').collar_window, σ, hσ0, hσb,
    fun shift hs => ?_⟩
  obtain ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hstarts⟩ := hfam shift hs
  exact ⟨S', hex, hfl, hsucc, hkept, hclock, hphase,
    ⟨suppliedFreeState_exactGrowth X V hV S' hex, hstarts⟩,
    suppliedFreeState_exactGrowthAt X V hV S' hex R' (X.plan R').refines⟩

#print axioms suppliedFreeState_rebase

end Hilbert16.OneRateLayers.ChartDispersal
