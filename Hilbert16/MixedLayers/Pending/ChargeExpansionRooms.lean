import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparableFlag
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion
import Hilbert16.MixedLayers.Pending.MixedChargeRoomsBound
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundAnalyticAtMixedCentralOuter
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundExistsJetBound
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# The charge expansion of a proportional comparable passage on its charge rooms
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- A norm bounded by `5/4` of a radius is bounded by `3/2` of it. -/
private theorem chargeRooms_scale {t r : ℝ} (ht : 0 ≤ t) (h : t < 5 / 4 * r) : t < 3 / 2 * r := by
  linarith

/-- The coefficient box with radii `5/4` times the tree radii lies in the box with radii `3/2`
times them. -/
private theorem chargeRooms_box_mono {S : MixedSpec} {A I P : ℝ} {x : MixedCoefficientPoint S}
    (hx : x ∈ mixedCoefficientBox S (5 / 4 * A) (5 / 4 * I) (5 / 4 * P)) :
    x ∈ mixedCoefficientBox S (3 / 2 * A) (3 / 2 * I) (3 / 2 * P) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  exact ⟨chargeRooms_scale (norm_nonneg _) h1, chargeRooms_scale (norm_nonneg _) h2,
    chargeRooms_scale (norm_nonneg _) h3, chargeRooms_scale (norm_nonneg _) h4⟩

/-- Every main charge is nonnegative: a tree charge, zero, or the limiting ratio `c₀`. -/
private theorem chargeRooms_main_nonneg {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (hc₀ : 0 < c₀)
    {ν : ℝ} (hν : ν ∈ mixedMainChargeSet S c₀) : 0 ≤ ν := by
  rcases hν with ⟨T, hT⟩ | h | h
  · exact mixedMainCharge_nonneg hrates hc₀.le T hT
  · exact h.ge
  · rw [h]
    exact hc₀.le

/-- With proportional clock coefficients, the detuning `W - c₀ L` at a complex passage point equals
the detuning of the ordinary parts of the two clocks at the ordinary part of the point. -/
private theorem chargeRooms_detuning_point {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D} {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) {c₀ : ℝ}
    (hprop : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0))
    (x : ComplexSpace (n + k)) :
    (Y.point x).1.2 - (c₀ : ℂ) * (Y.point x).1.1 = mixedDetuning Y c₀ (complexOrdinaryPart x) := by
  have hcoef : ∀ l, clockCoefficients (A.clockExpression 1) l =
      c₀ * clockCoefficients (A.clockExpression 0) l := by
    intro l
    have h := congrFun hprop l
    simpa [Pi.smul_apply, smul_eq_mul] using h
  have hsum : ∑ l, ((clockCoefficients (A.clockExpression 1) l : ℝ) : ℂ) * flagScales E x l =
      (c₀ : ℂ) * ∑ l, ((clockCoefficients (A.clockExpression 0) l : ℝ) : ℂ) * flagScales E x l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hcoef l]
    push_cast
    ring
  show flagComplexClock E (A.clockExpression 1) (Y.clock 1) x -
      (c₀ : ℂ) * flagComplexClock E (A.clockExpression 0) (Y.clock 0) x = _
  unfold flagComplexClock mixedDetuning
  rw [hsum]
  ring

/-- The charge expansion of the passage jet: below any charge `N` the jet is the sum of the
charge parts up to `e^{-(N - ε) Re L}`, on the central domain where the charge parts below `N`
are defined. The tree expansion (`P.tree_expansion`) regrouped by clusters (`Q.clustered`,
each cluster contribution `e^{-νL} L^{|J|-1} K_ν(1/L, H)` with the Taylor series of the reduced
cluster function in `1/L`) and summed over trees by charge gives the charge values at the actual
arguments (absolutely convergent, so rearrangeable); word jets of both sides agree (the jet
recipe differentiates each term as the passage jet does, `MixedComplexRecipe.derivative`). For `N > 0`, choose a
sufficiently large auxiliary budget `M` with `b M ≥ N`. By `lem:mixed-tree`, the high-residue tail above a gap threshold
`M' ∈ [2M, 3M]` is bounded by `K_M K_*^{r+1}/r! e^{-bM Re L}`. The finitely many charges in `[N, M']` each contribute
`O(|L|^{P(ν)} e^{-ν Re L}) = O(e^{-(N - ε) Re L})` when `‖L‖ ≤ (Re L)^σ`.
Source: `08-mixed.tex:345–517`. -/
theorem mixed_charge_expansion_rooms {S : MixedSpec} (G : MixedTreeCoefficients S)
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
        K₁ * Real.exp (-((N - ε) * ((Y.point x).1.1).re)) := by
  intro N ε σ hε
  by_cases hN : 0 < N
  · obtain ⟨K₁, L₀, δ₁, hδ₁, h⟩ := mixed_passage_charge_expansion G Q C word hc₀ hrates hfast P N ε σ hε
    refine ⟨K₁, max L₀ (M.detuningBound / δ₁), δ₁, hδ₁, fun x hx hdom hL hσ _ _ => ?_⟩
    have hq : Y.point x ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
        mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude) (5 / 4 * (mixedTreeSize G).inputRadius)
          (5 / 4 * (mixedTreeSize G).parameterRadius) := ⟨hx.2.1, hx.2.2⟩
    -- the room of charge zero bounds the detuning of the ordinary point
    have h0mem : (0 : ℝ) ∈ mixedMainChargeSet S c₀ := Or.inr (Or.inl rfl)
    obtain ⟨-, hr⟩ := hdom 0 le_rfl h0mem hN
    obtain ⟨-, -, -, -, hdet⟩ := hr
    have hdet' : ‖mixedDetuning Y c₀ (complexOrdinaryPart x)‖ < M.detuningBound := hdet
    have hH : (Y.point x).1.2 - (c₀ : ℂ) * (Y.point x).1.1 =
        mixedDetuning Y c₀ (complexOrdinaryPart x) :=
      chargeRooms_detuning_point Y hprop x
    have hδne : δ₁ ≠ 0 := hδ₁.ne'
    have hLre : M.detuningBound / δ₁ ≤ ((Y.point x).1.1).re := le_trans (le_max_right _ _) hL
    have hcancel : δ₁ * (M.detuningBound / δ₁) = M.detuningBound := by field_simp
    have hδ1L : M.detuningBound ≤ δ₁ * ((Y.point x).1.1).re := by
      calc M.detuningBound = δ₁ * (M.detuningBound / δ₁) := hcancel.symm
        _ ≤ δ₁ * ((Y.point x).1.1).re := mul_le_mul_of_nonneg_left hLre hδ₁.le
    have hHb : ‖(Y.point x).1.2 - (c₀ : ℂ) * (Y.point x).1.1‖ ≤ δ₁ * ((Y.point x).1.1).re := by
      rw [hH]
      exact hdet'.le.trans hδ1L
    have hsum : ∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N}, M.chargePart ν x =
        ∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N},
          mixedChargeFunction (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν
            (Y.point x) := by
      refine finsum_mem_congr rfl fun ν hν => ?_
      by_cases h0 : 0 ≤ ν
      · exact mixed_chargePart_eq_function hprop Y M ν h0 (hdom ν h0 hν.1 hν.2)
      · exact absurd (chargeRooms_main_nonneg hrates hc₀ hν.1) h0
    rw [hsum]
    exact h (Y.point x) hq (le_trans (le_max_left _ _) hL) hσ hHb
  · have hN' : N ≤ 0 := not_lt.1 hN
    obtain ⟨M₁, hM₁⟩ := P.exists_jet_bound C word
    refine ⟨max M₁ 0, 0, 1, one_pos, fun x hx _ hL _ _ _ => ?_⟩
    -- no main charge is below `N ≤ 0`, so the charge sum is empty
    have hempty : ∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N}, M.chargePart ν x = 0 := by
      refine finsum_mem_eq_zero_of_forall_eq_zero fun ν hν => ?_
      exfalso
      have h1 : 0 ≤ ν := chargeRooms_main_nonneg hrates hc₀ hν.1
      have h2 : ν < N := hν.2
      linarith
    rw [hempty, sub_zero]
    have hbox := chargeRooms_box_mono hx.2.2
    have hjet : ‖mixedComplexJet P C word (Y.point x)‖ ≤ M₁ :=
      hM₁ (Y.point x).1 hx.2.1 (Y.point x) (by norm_num) hbox
    have hexp : 1 ≤ Real.exp (-((N - ε) * ((Y.point x).1.1).re)) := by
      apply Real.one_le_exp
      have hprod : 0 ≤ (ε - N) * ((Y.point x).1.1).re := mul_nonneg (by linarith) hL
      have heq : -((N - ε) * ((Y.point x).1.1).re) = (ε - N) * ((Y.point x).1.1).re := by ring
      rw [heq]
      exact hprod
    calc ‖mixedComplexJet P C word (Y.point x)‖ ≤ M₁ := hjet
      _ ≤ max M₁ 0 := le_max_left _ _
      _ = max M₁ 0 * 1 := (mul_one _).symm
      _ ≤ max M₁ 0 * Real.exp (-((N - ε) * ((Y.point x).1.1).re)) :=
          mul_le_mul_of_nonneg_left hexp (le_max_right _ _)

end Hilbert16.MixedLayers
