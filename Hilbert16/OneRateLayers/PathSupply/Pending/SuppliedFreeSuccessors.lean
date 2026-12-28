import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GlobalFreeRuleTransport
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedSupplyFreeRules
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily
/-! # Successor families of the selected chart states -/

noncomputable section

namespace Hilbert16.OneRateLayers.ChartDispersal

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- Successor families of every availability whose states are exactly the selected chart
states at planned requests with explicit free-node paths, at the rate constant `2`, along the
families whose members have the later-order chart controls from common starts (they keep them).
Source: 02-flags.tex:288–336,352–364; 03-separation.tex:91–105,1131–1166,1211–1299. -/
theorem suppliedFreeState_successors (X : ChartDispersal A word array E) :
    ∀ V : PacketAvailability X.core X.plan, (∀ h, PlannedFreeStateWithRooms X (V.state h)) →
      (∀ s, PlannedFreeStateWithRooms X s → ∃ h, V.state h = s) →
        CertifiedSuccessorFamilyClause V 2 (fun _ S => ChartFamilyStarts E S.family.test) := by
  intro V hV hall
  apply CertifiedSuccessorFamilyClause.of_unguarded
  intro R S hS R' hext hord hfits
  obtain ⟨⟨_, R₀, hR₀⟩, _⟩ := hV (S.history 0)
  have hR : R = (X.plan R₀).working := (S.request 0).symm.trans hR₀
  subst hR
  have hsub : R'.ordinary.larger ⊆ (X.plan R₀).working.ordinary.larger := fun x hx => by
    rw [← hord]
    exact hx
  have hfit : OrdinaryRoomFits X.core ((X.plan R₀).working.withRoom R'.ordinary) R' := by
    rw [hord]
    exact hfits
  refine ⟨(X.plan R').working, (X.plan R').refines, X.plan_later _ R' hext, ?_, X.plan_joins R',
    (X.plan R').collar_window, ?_⟩
  · have hfitP := X.plan_fits R₀ R' hext hsub hfit
    rw [hord] at hfitP
    exact hfitP
  · refine suppliedFree_continueFamily X V hV hall S R' hext (fun q sign j z hz => ?_)
      (X.plan_keeps R₀ R' hext hsub hfit) ?_
    · rw [hord]
      exact ((S.family.test q).room_ordinary_range hz).2
    · exact hS

#print axioms suppliedFreeState_successors

end Hilbert16.OneRateLayers.ChartDispersal
