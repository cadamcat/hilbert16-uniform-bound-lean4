import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.ChargeExpansionRooms
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion
import Hilbert16.MixedLayers.Pending.MixedChargeRoomsBound
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Charge rooms and the charge expansion of a comparable mixed passage

The cluster contributions of the tree expansion, regrouped by main charge, are the charge
values of the cluster recipe: at charge `ν` the trees of main cost `ν` give
`e^{-νL} L^{|J|-1} K_ν(1/L, H)` with `K_ν` holomorphic on a fixed bidisk in `(1/L, H)`
(the outside main costs differ from `ν`), bounded by `K^{(ν)} K_*^{r+1}/r!` and summed
against the tree majorants; the charges at least `N` are bounded by the high-residue
estimate `K_N e^{-N Re L}`.

Source: `08-mixed.tex:209–517`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- Room data exist for chart data of a comparable proportional substitution: for every charge
`ν ≥ 0` the cluster size bound `P(ν)` (`|J| - 1 ≤ 2ν/a`), an inverse-clock radius below the
analyticity radius of the reduced cluster functions of charge `ν` (the outside products have no
pole on a fixed bidisk, bound `K^{(ν)} K_*^{r+1}/r!`), and a detuning bound above twice the
base detuning; the charge values of the jet recipe (tree sums of derivatives of weights times
Taylor coefficients in `1/L`, normally convergent on fixed smaller argument boxes) are
holomorphic on the rooms and bounded on the wide rooms for clock slots of modulus at most one.
Source: `08-mixed.tex:438–517`. -/
theorem exists_mixedChargeRooms {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D)
    (hprop : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0))
    {E : FlagChartExtension D} (Y : MixedChartData A E) :
    ∃ M : MixedChargeRooms G Y (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀,
      ‖mixedDetuning Y c₀ (fun j => (b j : ℂ))‖ < M.detuningBound / 2 := by
  obtain ⟨M, hM⟩ := exists_mixedChargeRooms_of_bound G Q C hC word hc₀ hrates hfast A hprop Y
    (2 * ‖mixedDetuning Y c₀ (fun j => (b j : ℂ))‖ + 2) (by positivity)
  refine ⟨M, ?_⟩
  rw [hM]
  linarith

/-- The charge expansion of the passage jet: below any charge `N` the jet is the sum of the
charge parts up to `e^{-(N - ε) Re L}`, on the central domain where the charge parts below `N`
are defined. The tree expansion (`P.tree_expansion`) regrouped by clusters (`Q.clustered`,
each cluster contribution `e^{-νL} L^{|J|-1} K_ν(1/L, H)` with the Taylor series of the reduced
cluster function in `1/L`) and summed over trees by charge gives the charge values at the actual
arguments (absolutely convergent, so rearrangeable); word jets of both sides agree (the jet
recipe differentiates each term as the passage jet does, `MixedComplexRecipe.derivative`). The
charges at least `N` are bounded by the high-residue estimate `K_N K_*^{r+1}/r! e^{-b N' Re L}`
(`lem:mixed-tree`, threshold `N' ∈ [2N', 3N']` chosen with `b N' ≥ N`) plus the finitely many
charges in `[N, N']`, each `O(|L|^{P(ν)} e^{-ν Re L}) = O(e^{-(N - ε) Re L})` where `‖L‖ ≤ (Re L)^σ` (on the logarithmic
sector alone `|L|^{P(ν)}` is not absorbed by `e^{ε Re L}` for a charge `ν` just above `N`).
Source: `08-mixed.tex:345–517`. -/
theorem mixed_charge_expansion {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D)
    (hprop : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0))
    {E : FlagChartExtension D} (Y : MixedChartData A E) (P : MixedComparablePassage G c₀)
    (M : MixedChargeRooms G Y (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀) :
    ∀ (N ε : ℝ) (σ : ℕ), 0 < ε → ∃ K₁ L₀ δ₁ : ℝ, 0 < δ₁ ∧ ∀ x ∈ mixedCentralDomain P Y,
      (∀ ν (hν : 0 ≤ ν), ν ∈ mixedMainChargeSet S c₀ → ν < N →
        x ∈ (M.presentation ν hν).extractDomain 0) →
      L₀ ≤ ((Y.point x).1.1).re → ‖(Y.point x).1.1‖ ≤ ((Y.point x).1.1).re ^ σ →
      ‖(Y.point x).1.2 - (c₀ : ℂ) * (Y.point x).1.1‖ ≤ δ₁ * ‖(Y.point x).1.1‖ →
      |((Y.point x).1.2 - (c₀ : ℂ) * (Y.point x).1.1).re| ≤ δ₁ * ((Y.point x).1.1).re →
      ‖mixedComplexJet P C word (Y.point x) -
          ∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N}, M.chargePart ν x‖ ≤
        K₁ * Real.exp (-((N - ε) * ((Y.point x).1.1).re)) :=
  mixed_charge_expansion_rooms G Q C hC word hc₀ hrates hfast A hprop Y P M

end Hilbert16.MixedLayers
