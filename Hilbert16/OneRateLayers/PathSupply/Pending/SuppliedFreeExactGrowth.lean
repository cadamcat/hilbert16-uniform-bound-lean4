import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GlobalFreeRuleTransport
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedSupplyFreeRules
/-! # Label growth on exact families of the selected chart states -/

noncomputable section

namespace Hilbert16.OneRateLayers.ChartDispersal

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/- Proof sketch. Fix `L` with `hL : L.GrowthExtension R`. Apply the chart growth
`X.growth R ℕ S.family S.evaluation L _ hL.refines` (`FamilyLabelGrowth`,
ChartDispersal.lean:106). Its premise asks every evaluation `S.evaluation q` to be a chart
background evaluation: by `hS q` the state `V.state (S.history q)` is the member state of `q`,
whose evaluation at `()` is `S.evaluation q`; that state is a `PlannedFreeStateWithRooms`
(`hV (S.history q)`), and its first component gives `ChartBackgroundEvaluation` of its
evaluation (as in `exists_pathSupply_freeRules`, PathSupplyFreeRules.lean: `hs.1.1.1.1`).
Source: 03-separation.tex:93–103,1211–1287; 04-calculus.tex:288–304. -/
/-- On an availability whose states are selected chart states, every exact family of selected
histories (each state is its member) has its labels growing at the chart's request-level
constant `X.growthBound`.
Source: 03-separation.tex:93–103,1211–1287; 04-calculus.tex:288–304. -/
theorem suppliedFreeState_exactGrowth (X : ChartDispersal A word array E)
    (V : PacketAvailability X.core X.plan) (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    {rateConstant : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R)
    (hS : S.Exact) : S.LabelGrowth X.growthBound := by
  intro L hL
  have hjet : X.growthJetOrder ≤ R.jetOrder := by
    obtain ⟨R₀, hR₀⟩ := (hV (S.history 0)).1.2
    obtain ⟨B₀, hB₀⟩ := hS 0
    have hreq : (V.state (S.history 0)).request = R := congrArg PacketPathState.request hB₀
    rw [← hreq, hR₀]
    exact X.plan_growthJetOrder R₀
  have hside : X.growthSideWeight ≤ R.minimumSideWeight := by
    obtain ⟨R₀, hR₀⟩ := (hV (S.history 0)).1.2
    obtain ⟨B₀, hB₀⟩ := hS 0
    have hreq : (V.state (S.history 0)).request = R := congrArg PacketPathState.request hB₀
    rw [← hreq, hR₀]
    exact X.plan_growthSideWeight R₀
  apply X.growth R ℕ S.family S.evaluation L hjet hside
  · intro q
    have hrooms := (hV (S.history q)).2
    obtain ⟨B, hB⟩ := hS q
    generalize hs : V.state (S.history q) = s at hrooms
    have hstate : s =
        { request := R
          family := S.family.reindex (fun _ : Unit => q)
          evaluation := fun _ => S.evaluation q
          bounds := B } :=
      hs.symm.trans hB
    cases hstate
    exact hrooms
  · intro q
    have hbg := (hV (S.history q)).1.1.1.1
    obtain ⟨B, hB⟩ := hS q
    generalize hs : V.state (S.history q) = s at hbg
    have hstate : s =
        { request := R
          family := S.family.reindex (fun _ : Unit => q)
          evaluation := fun _ => S.evaluation q
          bounds := B } :=
      hs.symm.trans hB
    cases hstate
    exact hbg
  · exact hL.refines.growthDemand
  · exact .of_full hL.refines.growthDemand (.of_bounds S.bounds.toUniformPacketBounds)

end Hilbert16.OneRateLayers.ChartDispersal
