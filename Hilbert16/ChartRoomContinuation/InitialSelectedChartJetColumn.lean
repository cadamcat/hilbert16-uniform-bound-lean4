import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialChartVerticalColumn
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialVerticalJetColumns
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
/-! # The vertical jet induction data of the actual selected chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.FlagPaths Hilbert16.InversePackets.DatumEstimates

/-- The selected chart supplies the complex data for the vertical jet
induction on its actual determination. The common real and vertical
background bounds apply on the same prescribed forward range.
Source: `02-flags.tex:338–424` and `04-calculus.tex:46–57,751–786`. -/
theorem initialSelectedChart_jet_column
    {m n k N : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (P : FreePath F) (ordinary : OrdinaryTest n b N)
    (entire : P.domain = Set.univ) (strip : ordinary.domain = interpolationStrip 1)
    (range : MapsTo ordinary.value ordinary.domain E.domain) {start u J M : ℝ} (p : ℕ)
    (fraction : Fin m → ℝ) (pastStart : start < u) (pastPath : P.start < u)
    (rateFloor : ∀ j v, start < v → 8 ≤ P.rate j v)
    (reference : ∀ v, P.start < v → ∀ j,
      (P.referenceBackground v j : ℂ) = E.background (ordinary.value v) j)
    (rules : FollowsFreeRules P)
    (rates : ∀ j, P.referenceLog j u / 2 ≤ P.rate j u)
    (ordered : ∀ j l, j ≤ l → P.rate l u ≤ P.rate j u)
    (second : ∀ j, |deriv (P.rate j) u| ≤ P.rate j u ^ 2 / 16)
    (realGap : ∀ j l, j < l → JetsAt 2 J p (fun v => P.referenceLog j v - P.referenceLog l v) u)
    (mixedGap : ∀ (j : Fin m) (h : j.val + 1 < m), let l : Fin m := ⟨j.val + 1, h⟩
      ((j ∈ Set.range F.freeNode ∧ l ∉ Set.range F.freeNode) ∨
        (j ∉ Set.range F.freeNode ∧ l ∈ Set.range F.freeNode)) →
      fraction j * P.referenceLog j u ≤ P.referenceLog j u - P.referenceLog l u)
    (backgroundValue : ∀ j, |P.referenceBackground u j| ≤ M)
    (backgroundRate : ∀ j, |deriv (fun v => P.referenceBackground v j) u| ≤ M)
    (backgroundJets : ∀ j, VJ 2 M
      (fun w => E.background (ordinary.value ((u : ℂ) + Complex.I * w)) j) (Ioo (-(1 / 2)) (1 / 2))) :
    InitialVerticalJetColumn P
      (chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
      u J M p fraction := by
  let slice := fun i =>
    initialSelectedChart_vertical_column E P ordinary entire strip range pastStart pastPath rateFloor reference i
  exact {
    past := pastPath
    rules := rules
    rates := rates
    ordered := ordered
    second := second
    realGap := realGap
    mixedGap := mixedGap
    inside := fun i w hw => ((slice i).2.1 w hw).1
    atZero := fun i => (slice i).2.2.1 i
    smooth := fun i j => (slice i).2.2.2.1 j
    backgroundValue := backgroundValue
    backgroundRate := backgroundRate
    backgroundSmooth := fun i j => (slice i).2.2.2.2.1 j
    backgroundJets := fun i j w hw => backgroundJets j w ((slice i).2.1 w hw).2 }

#print axioms initialSelectedChart_jet_column

end Hilbert16.FramePolynomial.ChartRoomAssembly
