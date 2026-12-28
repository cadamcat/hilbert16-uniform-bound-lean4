import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.TreeWeightScaleMixedTreeEventCountLeFastDegree
import Hilbert16.MixedLayers.Pending.TreeWeightScaleMixedTreeWeightScale
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
/-!
# The sorted-cost contour estimate of the tree terms at comparable complex clocks

At comparable clocks the gap costs of a tree are `ν_j + δ B_j` with `δ = W/L - c₀` small
and main costs `ν_j = A_j + c₀ B_j ≥ 0`, positive except at most at one gap (between two
gaps of equal main cost every event carries a fast factor of rate at least the smallest
limiting rate). The entire convolution is a contour integral of
`e^{zL} / ∏_j (z + (ν_j + δ B_j) L)`; on clocks in the polylogarithmic sector the clock
powers `|L|^{|J|-1}` of each collision cluster of main cost `ν` are dominated by
`e^{ν Re L / 2}` (`|J| - 1 ≤ 2ν/δ_min`, slope large), and the sorted costs give the factor
a factorial gain over the orderings (`lem:mixed-tree`: `r! ∏ |s + C_j|^{-1} ≤ K_*^{r+1}
(K_*/ρ)^{K_*(x+1)}` on the rays, `ρ = Re L / |L|`, absorbed since `Re L ≫ log (1/ρ)` in the
sector; the detuning condition of the domain gives `|δ| ≤ δ₀ ρ`, which puts every pole within
angle `κρ/2` of the negative real ray). With the majorants of the tree weights on the
quadrupled box (`G.majorizes`, `G.summable`, `G.geometric`, after reducing the amplitudes so
that `K_*` is absorbed by the geometric ratio) the tree terms have a summable bound. RISK:
the exponential base `K_*` of the contour estimate is not tied to the `(1 + 4/λ)` of
`G.majorizes`; if it exceeds it, the amplitude reduction must come from the tree size
(`mixedTreeSize`, `mixedRoomFraction`) and `G.geometric` with the mass bound `r ≤ M_0`.

Source: `08-mixed.tex:209–343,345–437`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- At comparable complex clocks in a sector of large slope and small ratio radius the tree terms
have a summable bound on the doubled tree box: the contour base pays the ordered convolution up to
`K^{r+1}/r!`, and on the tree box (a fraction `1/(64K)` of the coefficient room) the weights, homogeneous
in the fast coordinates of degree at least `r`, are at most `(64K)^{-r}` times their majorants.
Source: `08-mixed.tex:209–343,345–437`. -/
theorem exists_mixedTreeTerm_bound {S : MixedSpec} (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) :
    ∃ (T₀ κ₀ δ₀ : ℝ) (u : OrderedMixedTree S → ℝ), 0 ≤ T₀ ∧ 0 < κ₀ ∧ 0 < δ₀ ∧ 2 * δ₀ ≤ c₀ ∧ Summable u ∧
      ∀ T : OrderedMixedTree S, ∀ p ∈ mixedComparableDomain c₀ T₀ κ₀ δ₀,
        ∀ x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
          (2 * (mixedTreeSize G).parameterRadius),
          ‖T.term p.1 p.2 x‖ ≤ u T := by
  set Kc := mixedContourBase (mixedRoomData S) with hKc
  have hK1 : 1 ≤ Kc := one_le_mixedContourBase _
  obtain ⟨⟨T₀, κ₀, δ₀, hT₀, hκ₀, hδ₀, hδc, hconv, -⟩, -, -⟩ :=
    mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast
  refine ⟨T₀, κ₀, δ₀, fun T => Kc * (G.majorant T / (T.eventCount.factorial : ℝ)), hT₀, hκ₀, hδ₀, hδc,
    G.summable.mul_left Kc, ?_⟩
  intro T p hp x hx
  set lam : ℝ := 64 * Kc with hlam
  have hlam64 : 64 ≤ lam := by rw [hlam]; linarith
  have hlampos : 0 < lam := by linarith
  have hfr : mixedRoomFraction (mixedRoomData S) * lam = 1 := by
    rw [hlam]; unfold mixedRoomFraction; rw [← hKc]; field_simp
  have hfle := mixedRoomFraction_le (mixedRoomData S)
  have hfpos := mixedRoomFraction_pos (mixedRoomData S)
  set y : MixedCoefficientPoint S := ((lam : ℂ) • x.1, (lam : ℂ) • x.2.1, x.2.2.1, x.2.2.2) with hy
  have hnorm : ∀ {N : ℕ} (v : ComplexSpace N), ‖(lam : ℂ) • v‖ = lam * ‖v‖ := fun v => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlampos]
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hybox : y ∈ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖(lam : ℂ) • x.1‖ < 4 * G.amplitude
      rw [hnorm]
      have hA : lam * (2 * (mixedTreeSize G).amplitude) = 2 * G.amplitude := by
        show lam * (2 * (mixedRoomFraction (mixedRoomData S) * G.amplitude)) = 2 * G.amplitude
        linear_combination (2 * G.amplitude) * hfr
      have := mul_lt_mul_of_pos_left h1 hlampos
      linarith [G.amplitude_positive]
    · show ‖(lam : ℂ) • x.2.1‖ < 4 * G.amplitude
      rw [hnorm]
      have hA : lam * (2 * (mixedTreeSize G).amplitude) = 2 * G.amplitude := by
        show lam * (2 * (mixedRoomFraction (mixedRoomData S) * G.amplitude)) = 2 * G.amplitude
        linear_combination (2 * G.amplitude) * hfr
      have := mul_lt_mul_of_pos_left h2 hlampos
      linarith [G.amplitude_positive]
    · show ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < 4 * G.inputRadius
      have : (mixedTreeSize G).inputRadius = mixedRoomFraction (mixedRoomData S) * G.inputRadius := rfl
      have := G.input_positive
      nlinarith
    · show ‖x.2.2.2 - complexify S.parameterCenter‖ < 4 * G.parameterRadius
      have : (mixedTreeSize G).parameterRadius = mixedRoomFraction (mixedRoomData S) * G.parameterRadius := rfl
      have := G.parameter_positive
      nlinarith
  set d := ∑ q, additiveFastDegree (T.index q) with hd
  set r := T.eventCount with hr
  have hrd : r ≤ d := mixedTree_eventCount_le_fastDegree T
  have hws : T.weight y = (lam : ℂ) ^ d * T.weight x := mixedTree_weight_scale T (lam : ℂ) x
  have hmaj := G.majorizes T y hybox
  have hf1 : 1 ≤ (1 + 4 / S.fastLower) ^ r := one_le_pow₀ (by
    have := S.fastLower_positive
    have : 0 ≤ 4 / S.fastLower := by positivity
    linarith)
  have hwy : ‖T.weight y‖ ≤ G.majorant T := by
    have := norm_nonneg (T.weight y)
    nlinarith
  have hwx : ‖T.weight x‖ ≤ G.majorant T / lam ^ r := by
    have hpow : lam ^ r ≤ lam ^ d := pow_le_pow_right₀ (by linarith) hrd
    have hxy : ‖T.weight y‖ = lam ^ d * ‖T.weight x‖ := by
      rw [hws, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlampos]
    rw [le_div_iff₀ (by positivity)]
    have := norm_nonneg (T.weight x)
    calc ‖T.weight x‖ * lam ^ r ≤ ‖T.weight x‖ * lam ^ d := mul_le_mul_of_nonneg_left hpow this
      _ = ‖T.weight y‖ := by rw [hxy]; ring
      _ ≤ G.majorant T := hwy
  have hc : ‖exponentialConvolution (List.ofFn fun j => ((T.cost j).1 : ℂ) + (p.2 / p.1) * ((T.cost j).2 : ℂ)) p.1‖ ≤
      Kc ^ (r + 1) / (r.factorial : ℝ) := hconv T p hp
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  show ‖T.weight x * exponentialConvolution _ p.1‖ ≤ _
  rw [norm_mul]
  have hM0 := G.majorant_nonnegative T
  calc ‖T.weight x‖ * ‖exponentialConvolution _ p.1‖
      ≤ G.majorant T / lam ^ r * (Kc ^ (r + 1) / (r.factorial : ℝ)) :=
        mul_le_mul hwx hc (norm_nonneg _) (by positivity)
    _ = Kc * (G.majorant T / (r.factorial : ℝ)) * (Kc / lam) ^ r := by
        rw [div_pow, pow_succ]; field_simp
    _ ≤ Kc * (G.majorant T / (r.factorial : ℝ)) * 1 := by
        refine mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) ?_) (by positivity)
        rw [div_le_one hlampos]; linarith
    _ = Kc * (G.majorant T / (r.factorial : ℝ)) := mul_one _

end Hilbert16.MixedLayers
