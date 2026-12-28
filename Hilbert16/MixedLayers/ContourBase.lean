import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.ClusterEstimate
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourEstimates
import Hilbert16.MixedLayers.HighEstimate
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.SeparatedRecipe
/-!
# The sorted-cost contour estimate of ordered convolutions

On one ordered simplex the gap costs of a tree are `C_j = A_j + (W/L) B_j`; at comparable
clocks `ν_j = A_j + c₀ B_j ≥ 0` with `|B_j| ≤ K₀ ν_j`, `ν_j + ν_{j'} ≥ a |j - j'|` (every event
between two gaps carries a fast factor of rate at least `a`, the fast lower rate), so the `l`-th
main cost in increasing order is at least `a (l - 1)/2`. The convolution is the total residue of
`e^{sL} ∏_j (s + C_j)^{-1}`; on rays of angles `π ± κρ` (`ρ = Re L / |L|`, poles within angle
`κρ/2` of the negative real ray by the detuning condition) and a cap, `r! ∏_j |s + C_j|^{-1}
≤ K_*^{r+1} (K_*/ρ)^{K_*(x+1)}`, and the factors in `ρ` are absorbed by the decay since
`Re L ≫ log (1/ρ)` in the polylogarithmic sector. The base `K_*` depends only on the fast lower
rate and the cone parameter, hence only on the room data.

Source: `08-mixed.tex:345–437,489–517`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof plan. Circle representation (`exponentialConvolution_eq_circle`), pairwise and slope bounds of the costs
(`mixedMainCost_pair_lower`, `exists_mixedSlopeCost_bound`), so the `l`-th smallest main cost is at least `a (l-1)/2`
(`a := S.fastLower`). On the domain: `|δ| = |W/L - c₀| < δ₀` and `|Re (W - c₀ L)| < δ₀ Re L` give `|Im δ| ≤ 2 δ₀ ρ`,
`ρ := Re L / |L|`, and `|Re δ| ≤ δ₀` (`detuning_ratio_split_bounds`, `08-mixed.tex:217–246`);
with `2 K₀ δ₀ ≤ κ/2` every cost `C_j = ν_j + B_j δ` lies within angle `κρ/2` of the positive real ray and `|C_j - ν_j| ≤ K₀ δ₀ ν_j`.
The zero-cost gap (at most one, with `B = 0`, a simple pole at `0`) contributes its residue `∏_{j ≠ j₀} (-C_j)^{-1}`, bounded by
the factorial estimate; deform the remaining contour to the two rays `arg z = ±κρ` from `0` (indented around `0`), substitute `z = x e^{±iκρ}`:
`|e^{-zL}| ≤ e^{-x b Re L}` on the rays (`b > 0` from `κ ≤ 1/4`), and `r! ∏_j |z - C_j|^{-1} ≤ K_*^{r+1} (K_*/ρ)^{K_*(x+1)}`
(at most `K (x+1)` sorted indices need the angular distance bound `b ρ x`, the others are at distance `≥` a fixed multiple of
their sorted index, whose factorials give `r!`). Integrate: `∫_0^∞ e^{-x b Re L} (K_*/ρ)^{K_*(x+1)} dx ≤ 2 (K_*/ρ)^{K_*}/(b Re L)`
once `b Re L ≥ 2 K_* log (K_*/ρ)`, which holds on the sector `Re L > κ₀ log |L|` with `κ₀` large and `Re L > T₀` (`log (1/ρ) =
log |L| - log Re L`), and `(K_*/ρ)^{K_*} e^{-...}` is bounded likewise. -/
/-- The sorted-cost contour estimates: a base depending only on the room data bounds every
ordered convolution of a comparable substitution by `K^{r+1}/r!` on a comparable domain of large
slope and small ratio radius together with its high-residue part (the convolution minus the cluster contributions
of main charge below `N` is `O(e^{-(N - ε) Re L})` where `‖L‖ ≤ (Re L)^σ` and the detuning `H = W - c₀ L` satisfies
`‖H‖ ≤ δN ‖L‖`, `|Re H| ≤ δN Re L`, `08-mixed.tex:217–246,345–437`), and, for each charge and detuning bound, the Taylor coefficients in
`1/L` of the reduced cluster functions by `K₁ K^{r+1}/r! ρ^{-q}` (the outside product
`K_ν(t, δ) = ∏_{j ∉ J} (t + ν_j - ν + B_j δ)^{-1}` is analytic on a fixed bidisk with bound
`K^{(ν)} K_*^{r+1}/r!`: the finitely many low distinct values are separated, every high value pays a
fixed multiple of its sorted index, `08-mixed.tex:440–452`; Cauchy estimates in `s` on the circle
of the reduced cluster function). Source: `08-mixed.tex:345–437,489–517`. -/
theorem exists_mixedContourBase (D : MixedRoomData) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ S : MixedSpec, mixedRoomData S = D → ∀ c₀ : ℝ, 0 < c₀ →
      ((∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) →
      ((∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) →
      (∃ T₀ κ₀ δ₀ : ℝ, 0 ≤ T₀ ∧ 0 < κ₀ ∧ 0 < δ₀ ∧ 2 * δ₀ ≤ c₀ ∧
        (∀ T : OrderedMixedTree S, ∀ p ∈ mixedComparableDomain c₀ T₀ κ₀ δ₀,
          ‖exponentialConvolution (List.ofFn (mixedExactCosts T.cost p.1 p.2)) p.1‖ ≤
            K ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) ∧
        ∀ (N ε : ℝ) (σ : ℕ), 0 < ε → ∃ L₁ KN δN : ℝ, 0 < δN ∧
          ∀ T : OrderedMixedTree S, ∀ p ∈ mixedComparableDomain c₀ T₀ κ₀ δ₀,
          L₁ ≤ p.1.re → ‖p.1‖ ≤ p.1.re ^ σ → ‖p.2 - (c₀ : ℂ) * p.1‖ ≤ δN * ‖p.1‖ →
          |(p.2 - (c₀ : ℂ) * p.1).re| ≤ δN * p.1.re →
          ‖exponentialConvolution (List.ofFn (mixedExactCosts T.cost p.1 p.2)) p.1 -
              ∑ ν ∈ (mixedMainCharges T.cost c₀).filter (· < N),
                mixedClusterContribution T.cost c₀ ν
                  (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν, ‖((T.cost j).2 : ℂ)‖ * ‖p.2 - (c₀ : ℂ) * p.1‖)
                  (p.1, p.2 - (c₀ : ℂ) * p.1)‖ ≤
            KN * (K ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) * Real.exp (-((N - ε) * p.1.re))) ∧
      (∀ ν : ℝ, 0 ≤ ν → ∀ Hb : ℝ, 0 < Hb → ∃ ρ K₁ : ℝ, 0 < ρ ∧ 0 ≤ K₁ ∧
        ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ q : ℕ,
          AnalyticOnNhd ℂ (mixedClusterCoefficient T.cost c₀ ν q) (Metric.ball 0 Hb) ∧
          ∀ H ∈ Metric.ball (0 : ℂ) Hb, ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
            K₁ * (K ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) / ρ ^ q) ∧
      (∀ ν : ℝ, 0 ≤ ν → ∃ ρ K₁ : ℝ, 0 < ρ ∧ 0 ≤ K₁ ∧
        ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ (B : ℚ) (l : ℕ) (e : ℤ),
          ‖mixedSeparatedCoefficient T.cost c₀ ν B l e‖ ≤
            K₁ * (K ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) / ρ ^ e.toNat) := by
  obtain ⟨K1, hK1, h1⟩ := mixed_contour_conv D
  obtain ⟨K2, hK2, h2⟩ := mixed_contour_high D
  obtain ⟨K3, hK3, h3⟩ := mixed_contour_cluster D
  obtain ⟨K4, hK4, h4⟩ := mixed_contour_separated D
  set K := max (max K1 K4) (max K2 K3) with hKdef
  have hK1K : K1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK4K : K4 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK2K : K2 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK3K : K3 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hpow : ∀ {K' : ℝ}, 1 ≤ K' → K' ≤ K → ∀ r : ℕ,
      K' ^ (r + 1) / (r.factorial : ℝ) ≤ K ^ (r + 1) / (r.factorial : ℝ) := fun h1' hle r =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hle _) (by positivity)
  refine ⟨K, hK1.trans hK1K, fun S hS c₀ hc₀ hrates hfast => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨T₁, κ₁, δ₁, hT₁, hκ₁, hδ₁, hδc, hc⟩ := h1 S hS c₀ hc₀ hrates hfast
    obtain ⟨T₂, κ₂, δ₂, hT₂, hκ₂, hδ₂, hh⟩ := h2 S hS c₀ hc₀ hrates hfast
    have hmax1 : 1 ≤ max T₁ T₂ := hT₁.trans (le_max_left _ _)
    refine ⟨max T₁ T₂, max κ₁ κ₂, min δ₁ δ₂, by linarith, lt_max_of_lt_left hκ₁, lt_min hδ₁ hδ₂,
      by linarith [min_le_left δ₁ δ₂], ?_, ?_⟩
    · intro T p hp
      have hp1 := mixedComparableDomain_mono (le_max_left T₁ T₂) hmax1 (le_max_left κ₁ κ₂) (min_le_left δ₁ δ₂) hp
      exact (hc T p hp1).trans (hpow hK1 hK1K _)
    · intro N ε σ hε
      obtain ⟨L₁, KN, δN, hKN, hδN, hb⟩ := hh N ε σ hε
      refine ⟨L₁, KN, δN, hδN, fun T p hp hL hσ hH hHre => ?_⟩
      have hp2 := mixedComparableDomain_mono (le_max_right T₁ T₂) hmax1 (le_max_right κ₁ κ₂) (min_le_right δ₁ δ₂) hp
      exact (hb T p hp2 hL hσ hH hHre).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow hK2 hK2K _) hKN)
        (Real.exp_pos _).le)
  · intro ν hν Hb hHb
    obtain ⟨ρ, K₁, hρ, hK₁, hcl⟩ := h3 S hS c₀ hc₀ hrates hfast ν hν Hb hHb
    refine ⟨ρ, K₁, hρ, hK₁, fun T hT q => ⟨(hcl T hT q).1, fun H hH => ((hcl T hT q).2 H hH).trans ?_⟩⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow hK3 hK3K _) hK₁) (pow_pos hρ _).le
  · intro ν hν
    obtain ⟨ρ, K₁, hρ, hK₁, hsep⟩ := h4 S hS c₀ hc₀ hrates hfast ν hν
    exact ⟨ρ, K₁, hρ, hK₁, fun T hT B l e => (hsep T hT B l e).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow hK4 hK4K _) hK₁) (pow_pos hρ _).le)⟩

/-- The contour base of the room data. -/
def mixedContourBase (D : MixedRoomData) : ℝ := (exists_mixedContourBase D).choose

theorem one_le_mixedContourBase (D : MixedRoomData) : 1 ≤ mixedContourBase D :=
  (exists_mixedContourBase D).choose_spec.1

theorem mixedContourBase_spec (D : MixedRoomData) :
    ∀ S : MixedSpec, mixedRoomData S = D → ∀ c₀ : ℝ, 0 < c₀ →
      ((∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) →
      ((∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) →
      (∃ T₀ κ₀ δ₀ : ℝ, 0 ≤ T₀ ∧ 0 < κ₀ ∧ 0 < δ₀ ∧ 2 * δ₀ ≤ c₀ ∧
        (∀ T : OrderedMixedTree S, ∀ p ∈ mixedComparableDomain c₀ T₀ κ₀ δ₀,
          ‖exponentialConvolution (List.ofFn (mixedExactCosts T.cost p.1 p.2)) p.1‖ ≤
            mixedContourBase D ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) ∧
        ∀ (N ε : ℝ) (σ : ℕ), 0 < ε → ∃ L₁ KN δN : ℝ, 0 < δN ∧
          ∀ T : OrderedMixedTree S, ∀ p ∈ mixedComparableDomain c₀ T₀ κ₀ δ₀,
          L₁ ≤ p.1.re → ‖p.1‖ ≤ p.1.re ^ σ → ‖p.2 - (c₀ : ℂ) * p.1‖ ≤ δN * ‖p.1‖ →
          |(p.2 - (c₀ : ℂ) * p.1).re| ≤ δN * p.1.re →
          ‖exponentialConvolution (List.ofFn (mixedExactCosts T.cost p.1 p.2)) p.1 -
              ∑ ν ∈ (mixedMainCharges T.cost c₀).filter (· < N),
                mixedClusterContribution T.cost c₀ ν
                  (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν, ‖((T.cost j).2 : ℂ)‖ * ‖p.2 - (c₀ : ℂ) * p.1‖)
                  (p.1, p.2 - (c₀ : ℂ) * p.1)‖ ≤
            KN * (mixedContourBase D ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) * Real.exp (-((N - ε) * p.1.re))) ∧
      (∀ ν : ℝ, 0 ≤ ν → ∀ Hb : ℝ, 0 < Hb → ∃ ρ K₁ : ℝ, 0 < ρ ∧ 0 ≤ K₁ ∧
        ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ q : ℕ,
          AnalyticOnNhd ℂ (mixedClusterCoefficient T.cost c₀ ν q) (Metric.ball 0 Hb) ∧
          ∀ H ∈ Metric.ball (0 : ℂ) Hb, ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
            K₁ * (mixedContourBase D ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) / ρ ^ q) ∧
      (∀ ν : ℝ, 0 ≤ ν → ∃ ρ K₁ : ℝ, 0 < ρ ∧ 0 ≤ K₁ ∧
        ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ (B : ℚ) (l : ℕ) (e : ℤ),
          ‖mixedSeparatedCoefficient T.cost c₀ ν B l e‖ ≤
            K₁ * (mixedContourBase D ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) / ρ ^ e.toNat) :=
  (exists_mixedContourBase D).choose_spec.2

end Hilbert16.MixedLayers
