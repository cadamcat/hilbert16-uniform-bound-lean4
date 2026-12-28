import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.MixedChartPieces
import Hilbert16.MixedLayers.Pending.RecipeJetCoefficientAnalytic
import Hilbert16.MixedLayers.Pending.RecipeOrdinaryComposition
import Hilbert16.MixedLayers.Pending.RegimeFacts
import Hilbert16.MixedLayers.Pending.SeparatedEstimatePieces
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Pending.TreeWeightScaleMixedTreeEventCountLeFastDegree
import Hilbert16.MixedLayers.Pending.TreeWeightScaleMixedTreeWeightScale
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.Pending.TsumAnalytic
/-! # Analyticity of the separated recipe jets -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/- Proof sketch (larger; split freely; step (1) of `mixedSeparatedRecipe_admissible`, Pending/SeparatedAdmissible.lean).
`c₀ := reg.ratio > 0` with all rates positive at `c₀` (`mixedRegime_ratio_pos`, `mixedRegime_rates_pos`,
`mixedRegime_fast_rates`). `mixedRecipeJet_coefficient_analytic` (Pending/RecipeJetCoefficientAnalytic.lean) reduces the jet
coefficients to the base coefficients, which are complex derivatives of holomorphic functions of the kernel point and of
`(oL, oW)`; `recipeCoefficient_analytic_comp` (Pending/RecipeOrdinaryComposition.lean) composes them with the real-analytic
bounded arguments and clock ordinary parts at `b`. The base coefficient of a term `(ν, B, l, e)` is the tree sum
`∑' T, [ν ∈ mainCharges] T.weight x · mixedSeparatedCoefficient T.cost c₀ ν B l e` (`mixedTreeSeparatedSum`): every tree weight is
holomorphic on the coefficient box that `hC` selects (`G.analytic`), and the sum converges normally there by
`mixed_contour_separated` (SeparatedEstimate.lean: `‖coefficient‖ ≤ K₁ K^{r+1}/r! ρ^{-e}` for fixed `ν`) against the tree
majorant (as the slope-`0` versions `mixedSmall_separatedTerm_analytic`, `mixedSmall_separated_normal_bound`); a normally
convergent series of holomorphic functions is holomorphic (`differentiableOn_tsum_of_summable_norm`, then analytic).
Source: `08-mixed.tex:453–517`. -/
private lemma pairLower_card_le {r : ℕ} (J : Finset (Fin (r + 1))) (a : Fin (r + 1)) (D : ℝ)
    (hJ : ∀ j ∈ J, |((j : ℕ) : ℝ) - ((a : ℕ) : ℝ)| ≤ D) : J.card ≤ 2 * ⌊D⌋₊ + 1 := by
  have hk : D < ((⌊D⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one D
  have hmem : ∀ j ∈ J, (a : ℕ) ≤ (j : ℕ) + ⌊D⌋₊ ∧ (j : ℕ) ≤ (a : ℕ) + ⌊D⌋₊ := by
    intro j hj
    obtain ⟨h1, h2⟩ := abs_le.1 (hJ j hj)
    constructor
    · by_contra hc
      have hc' : (((j : ℕ) + ⌊D⌋₊ + 1 : ℕ) : ℝ) ≤ ((a : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (j : ℕ) + ⌊D⌋₊ + 1 ≤ (a : ℕ))
      push_cast at hc'
      linarith
    · by_contra hc
      have hc' : (((a : ℕ) + ⌊D⌋₊ + 1 : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (a : ℕ) + ⌊D⌋₊ + 1 ≤ (j : ℕ))
      push_cast at hc'
      linarith
  calc J.card ≤ (Finset.range (2 * ⌊D⌋₊ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun j : Fin (r + 1) => (j : ℕ) + ⌊D⌋₊ - (a : ℕ)) ?_ ?_
        · intro j hj
          have := hmem j hj
          rw [Finset.mem_coe, Finset.mem_range]
          dsimp only
          omega
        · intro j hj j' hj' hjj
          have h1 := hmem j hj
          have h2 := hmem j' hj'
          simp only at hjj
          exact Fin.ext (by omega)
    _ = 2 * ⌊D⌋₊ + 1 := by simp


/-- Products of factors that decay like the inverse of values of sorted growth are bounded by
`K^{r+1}/r!`, with the contour factor `max 1 (8A/λ)` kept explicit. -/
private theorem sep_pair_prod (lam : ℝ) (hlam : 0 < lam) (A : ℝ) (hA : 0 ≤ A) (N B : ℝ)
    (hN : 0 < N) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ (r : ℕ) (ν f : Fin (r + 1) → ℝ),
      (∀ j, 0 ≤ ν j) →
      (∀ j j' : Fin (r + 1), lam * |(j : ℝ) - (j' : ℝ)| ≤ ν j + ν j') →
      (∀ j, 0 ≤ f j) →
      (∀ j, N < ν j → f j ≤ A / ν j) →
      (∀ j, ν j ≤ N → f j ≤ B) →
      ∏ j, f j ≤ K₂ * ((max 1 (8 * A / lam)) ^ (r + 1) / (r.factorial : ℝ)) := by
  set K : ℝ := max 1 (8 * A / lam)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKA : 8 * A / lam ≤ K := le_max_right _ _
  have hK0 : 0 ≤ K := by linarith

  obtain ⟨n, hndef⟩ : ∃ n : ℕ, n = 2 * ⌊2 * N / lam⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = max 1 B := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by rw [hbdef]; exact le_max_left _ _
  have hBb : B ≤ b := by rw [hbdef]; exact le_max_right _ _
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = max (max 1 (A / N)) (b ^ n * (n.factorial : ℝ)) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hXdef]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hX0 : 0 ≤ X := by linarith
  have hXA : A / N ≤ X := by rw [hXdef]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hXb : b ^ n * (n.factorial : ℝ) ≤ X := by rw [hXdef]; exact le_max_right _ _
  refine ⟨X, hX0, fun r ν f hν hpair hf hbig hsmall => ?_⟩
  have key : ∀ J : Finset (Fin (r + 1)),
      ∏ j ∈ J, f j ≤ X * K ^ J.card / (J.card.factorial : ℝ) := by
    intro J
    refine Finset.induction_on_max_value ν
      (motive := fun J => ∏ j ∈ J, f j ≤ X * K ^ J.card / (J.card.factorial : ℝ)) J ?_ ?_
    · simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Nat.factorial_zero, Nat.cast_one,
        mul_one, div_one]
      exact hX1
    · intro a s has_na hmax ih
      have hPs : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg (fun j _ => hf j)
      have hc1 : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem has_na
      rcases le_or_gt (ν a) N with hsm | hbg
      · -- small case: every index of `insert a s` has value at most `N`
        have hall : ∀ j ∈ insert a s, ν j ≤ N := by
          intro j hj
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact hsm
          · exact le_trans (hmax j hj) hsm
        have hcard : (insert a s).card ≤ n := by
          rw [hndef]
          refine pairLower_card_le (insert a s) a (2 * N / lam) (fun j hj => ?_)
          have h1 := hpair j a
          have h2 := hall j hj
          have h3 : |((j : ℕ) : ℝ) - ((a : ℕ) : ℝ)| * lam ≤ 2 * N := by
            linarith [mul_comm lam |((j : ℕ) : ℝ) - ((a : ℕ) : ℝ)|, hall a (Finset.mem_insert_self a s)]
          exact (le_div_iff₀ hlam).2 h3
        have hprod : ∏ j ∈ insert a s, f j ≤ b ^ (insert a s).card := by
          calc ∏ j ∈ insert a s, f j ≤ ∏ j ∈ insert a s, b :=
                Finset.prod_le_prod₀ (fun j _ => hf j)
                  (fun j hj => le_trans (hsmall j (hall j hj)) hBb)
            _ = b ^ (insert a s).card := Finset.prod_const b
        have hpow : b ^ (insert a s).card ≤ b ^ n := pow_le_pow_right₀ hb1 hcard
        have hfac : ((insert a s).card.factorial : ℝ) ≤ (n.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le hcard
        have hcpos : (0 : ℝ) < ((insert a s).card.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos _
        have hKc : 1 ≤ K ^ (insert a s).card := one_le_pow₀ hK1
        have hbn : 0 ≤ b ^ n := pow_nonneg (by linarith) _
        rw [le_div_iff₀ hcpos]
        calc (∏ j ∈ insert a s, f j) * ((insert a s).card.factorial : ℝ)
            ≤ b ^ (insert a s).card * ((insert a s).card.factorial : ℝ) :=
              mul_le_mul_of_nonneg_right hprod hcpos.le
          _ ≤ b ^ n * (n.factorial : ℝ) := mul_le_mul hpow hfac hcpos.le hbn
          _ ≤ X := hXb
          _ ≤ X * K ^ (insert a s).card := le_mul_of_one_le_right hX0 hKc
      · -- big case: `ν a > N`, so `f a ≤ A / ν a`
        have hνpos : 0 < ν a := lt_trans hN hbg
        rcases s.eq_empty_or_nonempty with rfl | hsne
        · rw [Finset.prod_insert has_na, Finset.prod_empty, mul_one, hc1, Finset.card_empty]
          have h1 : A / ν a ≤ A / N := div_le_div_of_nonneg_left hA hN hbg.le
          have h2 : f a ≤ X := le_trans (hbig a hbg) (le_trans h1 hXA)
          have h3 : X ≤ X * K := le_mul_of_one_le_right hX0 hK1
          simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
          linarith
        · have hm : 1 ≤ s.card := Finset.card_pos.2 hsne
          have hm' : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hm
          have hsub : ∀ j ∈ insert a s, |((j : ℕ) : ℝ) - ((a : ℕ) : ℝ)| ≤ 2 * ν a / lam := by
            intro j hj
            have hνj : ν j ≤ ν a := by
              rcases Finset.mem_insert.1 hj with rfl | hj'
              · exact le_refl _
              · exact hmax j hj'
            have h1 := hpair j a
            have h3 : |((j : ℕ) : ℝ) - ((a : ℕ) : ℝ)| * lam ≤ 2 * ν a := by
              linarith [mul_comm lam |((j : ℕ) : ℝ) - ((a : ℕ) : ℝ)|]
            exact (le_div_iff₀ hlam).2 h3
          have hcard := pairLower_card_le (insert a s) a (2 * ν a / lam) hsub
          have hfl : ((⌊2 * ν a / lam⌋₊ : ℕ) : ℝ) ≤ 2 * ν a / lam :=
            Nat.floor_le (div_nonneg (by linarith) hlam.le)
          have hcardR : ((insert a s).card : ℝ) ≤ 2 * (2 * ν a / lam) + 1 := by
            have h := (Nat.cast_le (α := ℝ)).2 hcard
            push_cast at h
            linarith
          rw [hc1] at hcardR
          have hlm : lam * (s.card : ℝ) ≤ 4 * ν a := by
            have h1 : (s.card : ℝ) ≤ 4 * ν a / lam := by
              have e : 2 * (2 * ν a / lam) = 4 * ν a / lam := by ring
              push_cast at hcardR
              linarith
            rw [le_div_iff₀ hlam] at h1
            linarith [mul_comm lam (s.card : ℝ)]
          have h8 : 8 * A ≤ K * lam := (div_le_iff₀ hlam).1 hKA
          have hm1 : lam * ((s.card : ℝ) + 1) ≤ 8 * ν a := by
            have e : lam * ((s.card : ℝ) + 1) = lam * (s.card : ℝ) + lam := by ring
            have h' := mul_le_mul_of_nonneg_left hm' hlam.le
            linarith
          have hAK : A * ((s.card : ℝ) + 1) ≤ K * ν a := by
            have hmul : lam * (A * ((s.card : ℝ) + 1)) ≤ lam * (K * ν a) := by
              calc lam * (A * ((s.card : ℝ) + 1)) = A * (lam * ((s.card : ℝ) + 1)) := by ring
                _ ≤ A * (8 * ν a) := mul_le_mul_of_nonneg_left hm1 hA
                _ = (8 * A) * ν a := by ring
                _ ≤ (K * lam) * ν a := mul_le_mul_of_nonneg_right h8 hνpos.le
                _ = lam * (K * ν a) := by ring
            exact le_of_mul_le_mul_left hmul hlam
          have hfa2 : f a ≤ K / ((s.card : ℝ) + 1) := by
            calc f a ≤ A / ν a := hbig a hbg
              _ ≤ K / ((s.card : ℝ) + 1) := by
                rw [div_le_div_iff₀ hνpos (by positivity)]
                exact hAK
          rw [Finset.prod_insert has_na, hc1]
          calc f a * ∏ j ∈ s, f j ≤ (K / ((s.card : ℝ) + 1)) * (X * K ^ s.card / (s.card.factorial : ℝ)) :=
                mul_le_mul hfa2 ih hPs (div_nonneg hK0 (by positivity))
            _ = X * K ^ (s.card + 1) / (((s.card + 1).factorial : ℕ) : ℝ) := by
                rw [Nat.factorial_succ]
                push_cast
                have h1 : (s.card.factorial : ℝ) ≠ 0 := by positivity
                have h2 : (s.card : ℝ) + 1 ≠ 0 := by positivity
                field_simp
                ring
  have hfin := key Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hfin
  have hfac : (r.factorial : ℝ) ≤ ((r + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ r)
  have hrpos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  calc ∏ j, f j ≤ X * K ^ (r + 1) / ((r + 1).factorial : ℝ) := hfin
    _ ≤ X * K ^ (r + 1) / (r.factorial : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg hX0 (pow_nonneg hK0 _)) hrpos hfac
    _ = X * (K ^ (r + 1) / (r.factorial : ℝ)) := by ring


/-- For a fixed main charge, the separated residue coefficient is at most
`K₁ K^{r+1}/r! ρ^{-e}` with `K = max 1 (8 · 4 / fastLower)`. -/
private theorem sep_coeff_bound {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ ρ K₁ : ℝ, 0 < ρ ∧ 0 ≤ K₁ ∧
      ∀ (T : OrderedMixedTree S), ν ∈ mixedMainCharges T.cost c₀ → ∀ (B : ℚ) (l : ℕ) (e : ℤ),
        ‖mixedSeparatedCoefficient T.cost c₀ ν B l e‖ ≤
          K₁ * ((max 1 (8 * 4 / S.fastLower)) ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ)) / ρ ^ e.toNat := by
  have ha : 0 < S.fastLower := S.fastLower_positive
  set K : ℝ := max 1 (8 * 4 / S.fastLower)

  obtain ⟨K₀, hK₀, hslope⟩ := exists_mixedSlopeCost_bound hc₀ hrates
  have hPfin := mixedCost_finite hc₀ hrates (2 * ν + 1)
  set P := {p : ℚ × ℚ | ∃ (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)),
      T.cost g = p ∧ mixedMainCost T.cost c₀ g ≤ 2 * ν + 1} with hP
  obtain ⟨g₁, hg₁, hgap₁⟩ := exists_pos_le_of_finite
    ((hPfin.image fun p : ℚ × ℚ => |((p.1 : ℝ) + c₀ * (p.2 : ℝ)) - ν|).inter_of_left (Ioi 0)) (fun x hx => hx.2)
  obtain ⟨g₂, hg₂, hgap₂⟩ := exists_pos_le_of_finite
    (((hPfin.prod hPfin).image fun pp : (ℚ × ℚ) × (ℚ × ℚ) => |(pp.1.2 : ℝ) - (pp.2.2 : ℝ)|).inter_of_left (Ioi 0))
    (fun x hx => hx.2)
  have hmemP : ∀ (T : OrderedMixedTree S) (j : Fin (T.eventCount + 1)), mixedMainCost T.cost c₀ j ≤ 2 * ν + 1 →
      T.cost j ∈ P := fun T j h => ⟨T, j, rfl, h⟩
  have gap1 : ∀ (T : OrderedMixedTree S) (j : Fin (T.eventCount + 1)), mixedMainCost T.cost c₀ j ≤ 2 * ν + 1 →
      mixedMainCost T.cost c₀ j ≠ ν → g₁ ≤ |mixedMainCost T.cost c₀ j - ν| := by
    intro T j h hne
    refine hgap₁ _ ⟨⟨T.cost j, hmemP T j h, rfl⟩, ?_⟩
    show 0 < |mixedMainCost T.cost c₀ j - ν|
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  have gap2 : ∀ (T : OrderedMixedTree S) (j j' : Fin (T.eventCount + 1)), mixedMainCost T.cost c₀ j ≤ 2 * ν + 1 →
      mixedMainCost T.cost c₀ j' ≤ 2 * ν + 1 → (T.cost j).2 ≠ (T.cost j').2 →
      g₂ ≤ |((T.cost j).2 : ℝ) - ((T.cost j').2 : ℝ)| := by
    intro T j j' h h' hne
    refine hgap₂ _ ⟨⟨(T.cost j, T.cost j'), ⟨hmemP T j h, hmemP T j' h'⟩, rfl⟩, ?_⟩
    show 0 < |((T.cost j).2 : ℝ) - ((T.cost j').2 : ℝ)|
    exact abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  set cJ : ℕ := ⌊2 * ν / S.fastLower⌋₊ + 1 with hcJ
  set Kin : ℝ := (max 1 (2 / g₂)) ^ (2 * cJ) with hKin
  set ρ : ℝ := min (min 1 (1 / (8 * (1 + K₀ * (ν + 1))))) (g₁ / (4 * (1 + K₀ * (3 * ν + 1)))) with hρ
  have hρpos : 0 < ρ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 / (8 * (1 + K₀ * (ν + 1))) := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ g₁ / (4 * (1 + K₀ * (3 * ν + 1))) := min_le_right _ _
  obtain ⟨K₂, hK₂, hK₂b⟩ :=
    sep_pair_prod S.fastLower ha 4 (by norm_num) (2 * ν + 1) (max 1 (2 / g₁)) (by linarith)
  have hKin1 : 1 ≤ Kin := one_le_pow₀ (le_max_left _ _)
  refine ⟨ρ, cJ * Kin * K₂ / ρ ^ (2 * cJ), hρpos, by positivity, ?_⟩
  intro T hνT B l e
  set r := T.eventCount with hr
  set J := mixedCollisionCluster T.cost c₀ ν with hJ
  set G := mixedSlopeGroup T.cost c₀ ν B with hG
  have hmemJ : ∀ j, j ∈ J ↔ mixedMainCost T.cost c₀ j = ν := by
    intro j; simp [hJ, mixedCollisionCluster]
  have hGJ : G ⊆ J := Finset.filter_subset _ _
  have hν0 : ∀ j, 0 ≤ mixedMainCost T.cost c₀ j := fun j =>
    mixedMainCharge_nonneg hrates hc₀.le T (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hpair : ∀ j j' : Fin (r + 1), S.fastLower * |(j : ℝ) - (j' : ℝ)| ≤
      mixedMainCost T.cost c₀ j + mixedMainCost T.cost c₀ j' :=
    fun j j' => mixedMainCost_pair_lower hrates hfast hc₀.le T j j'
  have hJcard : J.card ≤ cJ := mixedCollisionCluster_card_le ha T hpair
  set m := G.card with hm
  set n := (J \ G).card with hn
  have hnm : n + m = J.card := Finset.card_sdiff_add_card_eq_card hGJ
  set M : ℝ := K₂ * (K ^ (r + 1) / (r.factorial : ℝ)) with hM
  have hMnn : 0 ≤ M := by positivity
  have hRHS : cJ * Kin * K₂ / ρ ^ (2 * cJ) * (K ^ (r + 1) / (r.factorial : ℝ)) / ρ ^ e.toNat =
      cJ * (Kin * (M / ρ ^ (e.toNat + 2 * cJ))) := by
    rw [hM, pow_add]; field_simp; ring
  rw [hRHS]
  rcases G.eq_empty_or_nonempty with hG0 | ⟨j₀, hj₀⟩
  · have : m = 0 := by rw [hm, hG0, Finset.card_empty]
    simp only [mixedSeparatedCoefficient, ← hG, ← hJ, ← hm, this, Nat.zero_sub, Finset.range_zero,
      Finset.sum_empty, norm_zero]
    positivity
  have hj₀G := (Finset.mem_filter.mp hj₀)
  have hBj₀ : (T.cost j₀).2 = B := hj₀G.2
  have hνj₀ : mixedMainCost T.cost c₀ j₀ = ν := (hmemJ j₀).mp hj₀G.1
  have hBbound : |(B : ℝ)| ≤ K₀ * ν := by
    have := hslope T j₀; rwa [hνj₀, hBj₀] at this
  -- the inner factor
  have hinner : ∀ k : ℕ, ‖iteratedDeriv k (mixedInnerFactor T.cost c₀ ν B) 0 / (k.factorial : ℂ)‖ ≤
      (2 / g₂) ^ (n + k) := by
    intro k
    have hfac : ∀ j ∈ J \ G, ∀ w : ℂ, ‖w‖ ≤ g₂ / 2 → g₂ / 2 ≤ ‖w + (((T.cost j).2 - B : ℚ) : ℂ)‖ := by
      intro j hj w hw
      obtain ⟨hjJ, hjG⟩ := Finset.mem_sdiff.mp hj
      have hne : (T.cost j).2 ≠ (T.cost j₀).2 := by
        intro h; exact hjG (Finset.mem_filter.mpr ⟨hjJ, h.trans hBj₀⟩)
      have hle : mixedMainCost T.cost c₀ j ≤ 2 * ν + 1 := by rw [(hmemJ j).mp hjJ]; linarith
      have h2 := gap2 T j j₀ hle (by rw [hνj₀]; linarith) hne
      rw [hBj₀] at h2
      have h3 : ‖(((T.cost j).2 - B : ℚ) : ℂ)‖ = |((T.cost j).2 : ℝ) - (B : ℝ)| := by
        rw [Complex.norm_ratCast]; push_cast; rfl
      have h4 := norm_sub_norm_le (((T.cost j).2 - B : ℚ) : ℂ) (-w)
      rw [norm_neg, sub_neg_eq_add, add_comm] at h4
      linarith
    have hdiff : DifferentiableOn ℂ (mixedInnerFactor T.cost c₀ ν B) (closure (Metric.ball 0 (g₂ / 2))) := by
      rw [closure_ball _ (by positivity)]
      intro w hw
      refine (DifferentiableAt.differentiableWithinAt ?_)
      have hw' : ‖w‖ ≤ g₂ / 2 := by simpa using hw
      unfold mixedInnerFactor
      refine (Finset.analyticAt_fun_prod _ fun j hj => ?_).differentiableAt
      refine (analyticAt_id.add analyticAt_const).inv ?_
      intro h0
      have := hfac j hj w hw'
      have h0' : w + (((T.cost j).2 - B : ℚ) : ℂ) = 0 := h0
      rw [h0', norm_zero] at this
      linarith
    have hbound : ∀ w ∈ Metric.sphere (0 : ℂ) (g₂ / 2), ‖mixedInnerFactor T.cost c₀ ν B w‖ ≤ (2 / g₂) ^ n := by
      intro w hw
      have hw' : ‖w‖ ≤ g₂ / 2 := by rw [mem_sphere_zero_iff_norm] at hw; exact hw.le
      unfold mixedInnerFactor
      rw [norm_prod, hn, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
      have := norm_inv_le_of_le (by positivity) (hfac j hj w hw')
      rwa [one_div_div] at this
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by positivity) hdiff.diffContOnCl hbound
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast k.factorial_pos)]
    calc ‖iteratedDeriv k (mixedInnerFactor T.cost c₀ ν B) 0‖ ≤ k.factorial * (2 / g₂) ^ n / (g₂ / 2) ^ k := h
      _ = (2 / g₂) ^ (n + k) * k.factorial := by
        rw [pow_add, div_eq_mul_inv, ← inv_pow, inv_div]; ring
  -- the outer factor
  have hout : ∀ x : ℂ × ℂ, ‖x‖ ≤ 2 * ρ →
      (∀ j ∉ J, x.1 + ((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ) + (((T.cost j).2 - B : ℚ) : ℂ) * x.2 ≠ 0) ∧
      ‖mixedOuterFactor T.cost c₀ ν B x‖ ≤ M := by
    intro x hx
    have hx1 : ‖x.1‖ ≤ 2 * ρ := (norm_fst_le x).trans hx
    have hx2 : ‖x.2‖ ≤ 2 * ρ := (norm_snd_le x).trans hx
    have hy : ∀ j ∉ J, ‖x.1 + (((T.cost j).2 - B : ℚ) : ℂ) * x.2‖ ≤
        2 * ρ * (1 + K₀ * ν) + 2 * ρ * K₀ * mixedMainCost T.cost c₀ j := by
      intro j _
      have hb : ‖(((T.cost j).2 - B : ℚ) : ℂ)‖ ≤ K₀ * mixedMainCost T.cost c₀ j + K₀ * ν := by
        rw [Complex.norm_ratCast]; push_cast
        have := hslope T j
        calc |((T.cost j).2 : ℝ) - (B : ℝ)| ≤ |((T.cost j).2 : ℝ)| + |(B : ℝ)| := abs_sub _ _
          _ ≤ _ := add_le_add this hBbound
      calc ‖x.1 + (((T.cost j).2 - B : ℚ) : ℂ) * x.2‖ ≤ ‖x.1‖ + ‖(((T.cost j).2 - B : ℚ) : ℂ)‖ * ‖x.2‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ 2 * ρ + (K₀ * mixedMainCost T.cost c₀ j + K₀ * ν) * (2 * ρ) := by
            have hX : 0 ≤ K₀ * mixedMainCost T.cost c₀ j + K₀ * ν :=
              add_nonneg (mul_nonneg hK₀ (hν0 j)) (mul_nonneg hK₀ hν)
            gcongr
        _ = _ := by ring
    have hab1 : 2 * ρ * (1 + K₀ * ν) + 2 * ρ * K₀ * (2 * ν + 1) ≤ g₁ / 2 := by
      rw [le_div_iff₀ (by positivity)] at hρ3
      have e : 2 * ρ * (1 + K₀ * ν) + 2 * ρ * K₀ * (2 * ν + 1) = ρ * (4 * (1 + K₀ * (3 * ν + 1))) / 2 := by ring
      rw [e]; linarith
    have hab2 : 2 * ρ * (1 + K₀ * ν) + 2 * ρ * K₀ ≤ 1 / 4 := by
      rw [le_div_iff₀ (by positivity)] at hρ2
      have e : 2 * ρ * (1 + K₀ * ν) + 2 * ρ * K₀ = ρ * (8 * (1 + K₀ * (ν + 1))) / 4 := by ring
      rw [e]; linarith
    obtain ⟨hne, hle⟩ := mixed_outer_prod_le T hν hg₁ (by positivity) (by positivity) hab1 hab2 (gap1 T)
      (fun f h0 h1 h2 => hK₂b r (fun j => mixedMainCost T.cost c₀ j) f hν0 hpair h0 h1 h2)
      (fun j => x.1 + (((T.cost j).2 - B : ℚ) : ℂ) * x.2) hy
    have hfac : ∀ j, x.1 + ((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ) + (((T.cost j).2 - B : ℚ) : ℂ) * x.2 =
        ((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ) + (x.1 + (((T.cost j).2 - B : ℚ) : ℂ) * x.2) := fun j => by ring
    refine ⟨fun j hj => by rw [hfac]; exact hne j hj, ?_⟩
    unfold mixedOuterFactor
    rw [norm_prod]
    simp only [hfac]
    exact hle
  have houter_an : AnalyticOnNhd ℂ (mixedOuterFactor T.cost c₀ ν B) (Metric.ball 0 (2 * ρ)) := by
    intro x hx
    have hx' : ‖x‖ ≤ 2 * ρ := (mem_ball_zero_iff.mp hx).le
    unfold mixedOuterFactor
    exact Finset.analyticAt_fun_prod _ fun j hj =>
      ((analyticAt_fst.add analyticAt_const).add (analyticAt_const.mul analyticAt_snd)).inv
        ((hout x hx').1 j (Finset.mem_sdiff.mp hj).2)
  have houter_b : ∀ x ∈ Metric.closedBall (0 : ℂ × ℂ) ρ, ‖mixedOuterFactor T.cost c₀ ν B x‖ ≤ M := by
    intro x hx
    exact (hout x (by rw [mem_closedBall_zero_iff] at hx; linarith)).2
  -- the coefficient
  unfold mixedSeparatedCoefficient
  rw [← hG, ← hJ, ← hm, ← hn]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (m - l), ‖if 0 ≤ e + (n : ℤ) + k then
      iteratedDeriv k (mixedInnerFactor T.cost c₀ ν B) 0 / (k.factorial : ℂ) *
        taylorCoeffTwo (mixedOuterFactor T.cost c₀ ν B) (m - 1 - l - k) (e + (n : ℤ) + k).toNat /
        (l.factorial : ℂ) else 0‖ ≤ Kin * (M / ρ ^ (e.toNat + 2 * cJ)) := by
    intro k hk
    have hk' : k < m - l := Finset.mem_range.mp hk
    split_ifs with hc
    · rw [norm_div, norm_mul, Complex.norm_natCast]
      have hl1 : (1 : ℝ) ≤ l.factorial := by exact_mod_cast l.factorial_pos
      have hA := hinner k
      have hAK : (2 / g₂) ^ (n + k) ≤ Kin := by
        calc (2 / g₂) ^ (n + k) ≤ (max 1 (2 / g₂)) ^ (n + k) :=
              pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
          _ ≤ Kin := pow_le_pow_right₀ (le_max_left _ _) (by omega)
      have hT := norm_taylorCoeffTwo_le hρpos houter_an houter_b (m - 1 - l - k) (e + (n : ℤ) + k).toNat
      have hexp : m - 1 - l - k + (e + (n : ℤ) + k).toNat ≤ e.toNat + 2 * cJ := by omega
      have hpow : ρ ^ (e.toNat + 2 * cJ) ≤ ρ ^ (m - 1 - l - k + (e + (n : ℤ) + k).toNat) :=
        pow_le_pow_of_le_one hρpos.le hρ1 hexp
      have hT' : ‖taylorCoeffTwo (mixedOuterFactor T.cost c₀ ν B) (m - 1 - l - k) (e + (n : ℤ) + k).toNat‖ ≤
          M / ρ ^ (e.toNat + 2 * cJ) :=
        hT.trans (div_le_div_of_nonneg_left hMnn (by positivity) hpow)
      rw [div_le_iff₀ (by linarith)]
      calc ‖iteratedDeriv k (mixedInnerFactor T.cost c₀ ν B) 0 / (k.factorial : ℂ)‖ *
            ‖taylorCoeffTwo (mixedOuterFactor T.cost c₀ ν B) (m - 1 - l - k) (e + (n : ℤ) + k).toNat‖ ≤
            Kin * (M / ρ ^ (e.toNat + 2 * cJ)) := mul_le_mul (hA.trans hAK) hT' (norm_nonneg _) (by positivity)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hl1
    · rw [norm_zero]; positivity
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (Nat.sub_le m l).trans ((Finset.card_le_card hGJ).trans hJcard)
/-- The coefficient box is open: it is a finite intersection of strict norm balls. -/
private lemma sepBox_open (S : MixedSpec) (rE rv rp : ℝ) :
    IsOpen (mixedCoefficientBox S rE rv rp) := by
  unfold mixedCoefficientBox
  have h1 : IsOpen {x : MixedCoefficientPoint S | ‖x.1‖ < rE} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h2 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.1‖ < rE} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have h3 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < rv} :=
    isOpen_lt (continuous_norm.comp
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_const : Continuous fun _ : MixedCoefficientPoint S => (S.stateCenter : ℂ))))
      continuous_const
  have h4 : IsOpen {x : MixedCoefficientPoint S |
      ‖x.2.2.2 - complexify S.parameterCenter‖ < rp} :=
    isOpen_lt (continuous_norm.comp
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_const : Continuous fun _ : MixedCoefficientPoint S =>
          complexify S.parameterCenter)))
      continuous_const
  convert ((h1.inter h2).inter h3).inter h4 using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  tauto

/-- Coefficient boxes grow as their radii grow. -/
private lemma sepBox_mono {S : MixedSpec} {A I P A' I' P' : ℝ}
    (hA : A ≤ A') (hI : I ≤ I') (hP : P ≤ P') :
    mixedCoefficientBox S A I P ⊆ mixedCoefficientBox S A' I' P' := by
  intro x hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  exact ⟨lt_of_lt_of_le h1 hA, lt_of_lt_of_le h2 hA, lt_of_lt_of_le h3 hI, lt_of_lt_of_le h4 hP⟩

/-- The explicit separated contour factor is absorbed by scaling fast coordinates by `64`. -/
private lemma sep_scale_le (S : MixedSpec) :
    max 1 (8 * 4 / S.fastLower) ≤ (64 : ℝ) * (1 + 4 / S.fastLower) := by
  have hf : 0 < S.fastLower := S.fastLower_positive
  refine max_le ?_ ?_
  · have h64 : (1 : ℝ) ≤ 64 := by norm_num
    have hgrow : (1 : ℝ) ≤ 1 + 4 / S.fastLower := by
      have : 0 ≤ 4 / S.fastLower := by positivity
      linarith
    exact le_trans h64 (le_mul_of_one_le_right (by norm_num) hgrow)
  · calc
        8 * 4 / S.fastLower = (32 : ℝ) / S.fastLower := by norm_num
        _ ≤ (256 : ℝ) / S.fastLower := by
          refine div_le_div_of_nonneg_right ?_ hf.le
          norm_num
        _ = (64 : ℝ) * (4 / S.fastLower) := by field_simp; ring
        _ ≤ (64 : ℝ) * (1 + 4 / S.fastLower) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          linarith [show (0 : ℝ) ≤ 1 by norm_num]

/-- On the open box of radii `G/32`, scaling the fast coordinates by `64` lands in the
majorant box, and the fast degree is at least the event count, so the weight is at most the
majorant divided by `(64 (1 + 4/fastLower))` to the event count. -/
private theorem sep_weight_le {S : MixedSpec} (G : MixedTreeCoefficients S)
    (T : OrderedMixedTree S) (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (G.amplitude / 32) (G.inputRadius / 32)
      (G.parameterRadius / 32)) :
    ‖T.weight x‖ ≤ G.majorant T /
      ((64 : ℝ) * (1 + 4 / S.fastLower)) ^ T.eventCount := by
  have hamp := G.amplitude_positive
  have hin := G.input_positive
  have hpa := G.parameter_positive
  have hfpos : 0 < S.fastLower := S.fastLower_positive
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  set y : MixedCoefficientPoint S :=
    ((64 : ℂ) • x.1, (64 : ℂ) • x.2.1, x.2.2.1, x.2.2.2) with hy
  have hybox : y ∈ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius)
      (4 * G.parameterRadius) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hy]
      show ‖(64 : ℂ) • x.1‖ < 4 * G.amplitude
      rw [norm_smul]
      first
        | rw [Complex.norm_natCast]
        | rw [Complex.norm_ofNat]
      have hlt : (64 : ℝ) * ‖x.1‖ < 64 * (G.amplitude / 32) :=
        mul_lt_mul_of_pos_left hx1 (by norm_num)
      have heq : (64 : ℝ) * (G.amplitude / 32) = 2 * G.amplitude := by ring
      have h2 : 2 * G.amplitude < 4 * G.amplitude := by linarith
      linarith
    · rw [hy]
      show ‖(64 : ℂ) • x.2.1‖ < 4 * G.amplitude
      rw [norm_smul]
      first
        | rw [Complex.norm_natCast]
        | rw [Complex.norm_ofNat]
      have hlt : (64 : ℝ) * ‖x.2.1‖ < 64 * (G.amplitude / 32) :=
        mul_lt_mul_of_pos_left hx2 (by norm_num)
      have heq : (64 : ℝ) * (G.amplitude / 32) = 2 * G.amplitude := by ring
      have h2 : 2 * G.amplitude < 4 * G.amplitude := by linarith
      linarith
    · have hle : G.inputRadius / 32 ≤ 4 * G.inputRadius := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 32)]
        nlinarith
      exact lt_of_lt_of_le hx3 hle
    · have hle : G.parameterRadius / 32 ≤ 4 * G.parameterRadius := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 32)]
        nlinarith
      exact lt_of_lt_of_le hx4 hle
  have hws := mixedTree_weight_scale T (64 : ℂ) x
  have hyw : T.weight y =
      (64 : ℂ) ^ (∑ p, additiveFastDegree (T.index p)) * T.weight x := by
    simpa [hy] using hws
  have hdeg := mixedTree_eventCount_le_fastDegree T
  have hmaj := G.majorizes T y hybox
  have hsplit : ((64 : ℝ) * (1 + 4 / S.fastLower)) ^ T.eventCount =
      (64 : ℝ) ^ T.eventCount * (1 + 4 / S.fastLower) ^ T.eventCount := mul_pow _ _ _
  have hnorm : ‖T.weight y‖ =
      (64 : ℝ) ^ (∑ p, additiveFastDegree (T.index p)) * ‖T.weight x‖ := by
    rw [hyw, norm_mul, norm_pow]
    first
      | rw [Complex.norm_natCast]
      | rw [Complex.norm_ofNat]
  have hpow : (64 : ℝ) ^ T.eventCount ≤
      (64 : ℝ) ^ (∑ p, additiveFastDegree (T.index p)) :=
    pow_le_pow_right₀ (by norm_num) hdeg
  have hstep : ‖T.weight x‖ * (64 : ℝ) ^ T.eventCount ≤
      ‖T.weight x‖ * (64 : ℝ) ^ (∑ p, additiveFastDegree (T.index p)) :=
    mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
  have hden : 0 < ((64 : ℝ) * (1 + 4 / S.fastLower)) ^ T.eventCount := by
    apply pow_pos
    apply mul_pos (by norm_num)
    linarith [div_pos (by norm_num : (0 : ℝ) < 4) hfpos]
  rw [le_div_iff₀ hden, hsplit]
  calc ‖T.weight x‖ * ((64 : ℝ) ^ T.eventCount * (1 + 4 / S.fastLower) ^ T.eventCount)
      = ‖T.weight x‖ * (64 : ℝ) ^ T.eventCount * (1 + 4 / S.fastLower) ^ T.eventCount := by ring
    _ ≤ ‖T.weight x‖ * (64 : ℝ) ^ (∑ p, additiveFastDegree (T.index p)) *
          (1 + 4 / S.fastLower) ^ T.eventCount :=
        mul_le_mul_of_nonneg_right hstep
          (pow_nonneg (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hfpos.le]) _)
    _ = ‖T.weight y‖ * (1 + 4 / S.fastLower) ^ T.eventCount := by
        rw [hnorm]; ring
    _ ≤ G.majorant T := hmaj

/-- A series of holomorphic functions over a countable index, with a summable bound on an open set
of a finite-dimensional complex space, has a holomorphic sum. -/
private theorem sep_tsum_analytic {ι E : Type*} [Countable ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {f : ι → E → ℂ} (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) {b : ι → ℝ} (hbs : Summable b)
    (hb : ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ b i) : AnalyticOnNhd ℂ (fun z => ∑' i, f i z) U := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let F : ℕ → E → ℂ := fun n z => if h : ∃ i, e i = n then f h.choose z else 0
  let u : ℕ → ℝ := fun n => if h : ∃ i, e i = n then b h.choose else 0
  have hF : ∀ i, F (e i) = f i := by
    intro i
    funext z
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [F, dif_pos h]
    rw [he h.choose_spec]
  have hu : ∀ i, u (e i) = b i := by
    intro i
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [u, dif_pos h]
    rw [he h.choose_spec]
  have hz : ∀ n, n ∉ Set.range e → u n = 0 := by
    intro n hn
    have h : ¬ ∃ i, e i = n := fun ⟨i, hi⟩ => hn ⟨i, hi⟩
    simp only [u, dif_neg h]
  have hsum : Summable u := by
    refine (he.summable_iff fun n hn => hz n hn).1 ?_
    simpa [Function.comp_def, hu] using hbs
  have hFan : ∀ n, AnalyticOnNhd ℂ (F n) U := by
    intro n
    by_cases h : ∃ i, e i = n
    · simp only [F, dif_pos h]
      exact hf _
    · simp only [F, dif_neg h]
      exact analyticOnNhd_const
  have hbnd : ∀ n, ∀ z ∈ U, ‖F n z‖ ≤ u n := by
    intro n z hzU
    by_cases h : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := h
      rw [hF i, hu i]
      exact hb i z hzU
    · simp [F, u, h]
  have han := analyticOnNhd_tsum_of_bound hU hFan hsum hbnd
  have heq : (fun z => ∑' n, F n z) = fun z => ∑' i, f i z := by
    funext z
    have hsupp : Function.support (fun n => F n z) ⊆ Set.range e := by
      intro n hn
      by_contra hcon
      apply hn
      have hnot : ¬ ∃ i, e i = n := fun ⟨i, hi⟩ => hcon ⟨i, hi⟩
      simp only [F, dif_neg hnot]
    have key := he.tsum_eq hsupp
    simp only [hF] at key
    exact key.symm
  rw [← heq]
  exact han

/-- The tree sum of one separated residue coefficient is holomorphic on the `G/32` box. -/
private theorem sep_sum_analytic {S : MixedSpec} (G : MixedTreeCoefficients S)
    (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) (hν : 0 ≤ ν) (B : ℚ) (l : ℕ) (e : ℤ) :
    AnalyticOnNhd ℂ (mixedTreeSeparatedSum c₀ ν B l e)
      (mixedCoefficientBox S (G.amplitude / 32) (G.inputRadius / 32)
        (G.parameterRadius / 32)) := by
  set box := mixedCoefficientBox S (G.amplitude / 32) (G.inputRadius / 32)
    (G.parameterRadius / 32) with hbox
  have hopen : IsOpen box := sepBox_open S (G.amplitude / 32) (G.inputRadius / 32)
    (G.parameterRadius / 32)
  have hsub : box ⊆ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius)
      (4 * G.parameterRadius) := by
    refine sepBox_mono ?_ ?_ ?_
    · have := G.amplitude_positive
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 32)]
      nlinarith
    · have := G.input_positive
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 32)]
      nlinarith
    · have := G.parameter_positive
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 32)]
      nlinarith
  obtain ⟨ρ, K₁, hρ, hK₁, hcoef⟩ := sep_coeff_bound c₀ hc₀ hrates hfast ν hν
  set K : ℝ := max 1 (8 * 4 / S.fastLower) with hKdef
  have hscale : K ≤ (64 : ℝ) * (1 + 4 / S.fastLower) := by
    simpa [hKdef] using sep_scale_le S
  set α : ℝ := (64 : ℝ) * (1 + 4 / S.fastLower) with hα
  have hαpos : 0 < α := by
    have := S.fastLower_positive
    rw [hα]
    positivity
  have hβ : K / α ≤ 1 := by
    rw [div_le_iff₀ hαpos]
    simpa using hscale
  let f : OrderedMixedTree S → MixedCoefficientPoint S → ℂ := fun T x =>
    if ν ∈ mixedMainCharges T.cost c₀ then
      T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e else 0
  let u : OrderedMixedTree S → ℝ := fun T =>
    (K₁ * K / ρ ^ e.toNat) * (G.majorant T / (T.eventCount.factorial : ℝ))
  have hu : Summable u := by
    simpa only [u] using G.summable.mul_left (K₁ * K / ρ ^ e.toNat)
  have hb : ∀ T, ∀ x ∈ box, ‖f T x‖ ≤ u T := by
    intro T x hx
    by_cases hmem : ν ∈ mixedMainCharges T.cost c₀
    · have hw := sep_weight_le G T x hx
      have hc := hcoef T hmem B l e
      simp only [f, if_pos hmem, u, hKdef]
      rw [norm_mul]
      have hpow : (K / α) ^ T.eventCount ≤ 1 := pow_le_one₀ (by positivity) hβ
      have hrearr :
          G.majorant T / α ^ T.eventCount *
            (K₁ * (K ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) / ρ ^ e.toNat) =
          (K₁ * K / ρ ^ e.toNat) * (G.majorant T / (T.eventCount.factorial : ℝ)) *
            (K / α) ^ T.eventCount := by
        have hα0 : α ≠ 0 := hαpos.ne'
        have hfac0 : (T.eventCount.factorial : ℝ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero T.eventCount
        have hρ0 : ρ ^ e.toNat ≠ 0 := pow_ne_zero _ hρ.ne'
        have hpowdiv : (K / α) ^ T.eventCount =
            K ^ T.eventCount / α ^ T.eventCount := div_pow _ _ _
        rw [hpowdiv]
        field_simp [hα0, hfac0, hρ0]
        ring
      calc ‖T.weight x‖ * ‖mixedSeparatedCoefficient T.cost c₀ ν B l e‖
          ≤ (G.majorant T / α ^ T.eventCount) *
              (K₁ * (K ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) / ρ ^ e.toNat) := by
            refine mul_le_mul hw ?_ (norm_nonneg _) ?_
            · simpa [hKdef] using hc
            · exact div_nonneg (G.majorant_nonnegative T) (pow_nonneg hαpos.le _)
        _ = (K₁ * K / ρ ^ e.toNat) * (G.majorant T / (T.eventCount.factorial : ℝ)) *
              (K / α) ^ T.eventCount := hrearr
        _ ≤ (K₁ * K / ρ ^ e.toNat) * (G.majorant T / (T.eventCount.factorial : ℝ)) * 1 := by
            refine mul_le_mul_of_nonneg_left hpow ?_
            exact mul_nonneg
              (div_nonneg (mul_nonneg hK₁ (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)))
                (pow_nonneg hρ.le _))
              (div_nonneg (G.majorant_nonnegative T)
                (by exact_mod_cast (Nat.factorial_pos T.eventCount).le))
        _ = (K₁ * K / ρ ^ e.toNat) * (G.majorant T / (T.eventCount.factorial : ℝ)) := by ring
    · simp only [f, if_neg hmem, norm_zero, u]
      exact mul_nonneg
        (div_nonneg (mul_nonneg hK₁ (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)))
          (pow_nonneg hρ.le _))
        (div_nonneg (G.majorant_nonnegative T)
          (by exact_mod_cast (Nat.factorial_pos T.eventCount).le))
  have hf : ∀ T, AnalyticOnNhd ℂ (f T) box := by
    intro T
    by_cases hmem : ν ∈ mixedMainCharges T.cost c₀
    · have hw := (G.analytic T).mono hsub
      simpa [f, if_pos hmem] using hw.mul analyticOnNhd_const
    · simpa [f, if_neg hmem] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : MixedCoefficientPoint S => (0 : ℂ)) box)
  have han := sep_tsum_analytic hopen hf hu hb
  have hfun : mixedTreeSeparatedSum c₀ ν B l e = fun x => ∑' T, f T x := by
    funext x
    simp [mixedTreeSeparatedSum, f]
  rw [hfun]
  exact han

/-- Complexification of a real coordinate space. -/
private def sepComplexify (d : ℕ) : Space d →L[ℝ] ComplexSpace d :=
  ContinuousLinearMap.pi fun i =>
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj i)

/-- The coefficient point of a mixed layout argument, as a real-linear map. -/
private def sepKernelPointMap (S : MixedSpec) :
    MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ]
      MixedCoefficientPoint S := by
  let E := Space S.left.count
  let H := Space S.right.count
  let P := Space S.ordinaryDimension
  let Tail := E × H × ℝ × P
  let TailH := H × ℝ × P
  let TailP := ℝ × P
  let tailClock : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ]
      (ℝ × Tail) := ContinuousLinearMap.snd ℝ ℝ (ℝ × Tail)
  let tail : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] Tail :=
    (ContinuousLinearMap.snd ℝ ℝ Tail).comp tailClock
  let left : _ →L[ℝ] E := (ContinuousLinearMap.fst ℝ E (H × ℝ × P)).comp tail
  let tailH : _ →L[ℝ] TailH := (ContinuousLinearMap.snd ℝ E TailH).comp tail
  let right : _ →L[ℝ] H := (ContinuousLinearMap.fst ℝ H TailP).comp tailH
  let tailP : _ →L[ℝ] TailP := (ContinuousLinearMap.snd ℝ H TailP).comp tailH
  let state : _ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ P).comp tailP
  let parameters : _ →L[ℝ] P := (ContinuousLinearMap.snd ℝ ℝ P).comp tailP
  exact ContinuousLinearMap.prod (sepComplexify S.left.count |>.comp left)
    (ContinuousLinearMap.prod (sepComplexify S.right.count |>.comp right)
      (ContinuousLinearMap.prod (Complex.ofRealCLM.comp state)
        (sepComplexify S.ordinaryDimension |>.comp parameters)))

private theorem sepKernelPointMap_apply {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) :
    sepKernelPointMap S (C.layout x) = mixedKernelPoint C x := by
  rcases h : C.layout x with ⟨L, W, e, d, z, η⟩
  simp [sepKernelPointMap, sepComplexify, mixedKernelPoint,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, h]
  exact ⟨rfl, ⟨rfl, rfl⟩⟩

private def sepKernelPointCLM {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) : Space a →L[ℝ] MixedCoefficientPoint S :=
  (sepKernelPointMap S).comp C.layout.toContinuousLinearMap

private theorem sepKernelPointCLM_apply {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) :
    sepKernelPointCLM C x = mixedKernelPoint C x := by
  simp [sepKernelPointCLM, sepKernelPointMap_apply]

/-- The state coordinate of a coefficient point. -/
private def sepStateCoord (S : MixedSpec) : MixedCoefficientPoint S →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
    ((ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count)
        (ℂ × ComplexSpace S.ordinaryDimension)).comp
      (ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count)
        (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension))))

private lemma sepStateCoord_apply (S : MixedSpec) (x : MixedCoefficientPoint S) :
    sepStateCoord S x = x.2.2.1 := by
  rcases x with ⟨_e, _d, _z, _η⟩
  simp [sepStateCoord, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']

private theorem sep_norm_complexify {q : ℕ} (v : Space q) : ‖complexify v‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm v j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify v))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify v) j

/-- Admission places the limiting bounded arguments in the `G/32` coefficient box. -/
private theorem sep_bounded_mem {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S)
    (hC : C.amplitude ≤ G.amplitude / 32 ∧ C.inputRadius ≤ G.inputRadius / 32 ∧
      C.parameterSlack ≤ G.parameterRadius / 32)
    (A : PrimitiveFlagMap (.mixed S C) D) :
    mixedKernelPoint C (A.boundedArguments b) ∈
      mixedCoefficientBox S (G.amplitude / 32) (G.inputRadius / 32) (G.parameterRadius / 32) := by
  let x : Space (n + k) := Fin.append b (fun j => D.reference 0 (Fin.natAdd n j))
  have hOrd : (fun j : Fin n => x (Fin.castAdd k j)) = b := by
    funext j
    simp [x]
  have hx : x ∈ D.domain := by
    refine ⟨?_, ?_⟩
    · rw [hOrd]
      exact D.ordinary_contains
    · change (fun j => Fin.append b (fun l => D.reference 0 (Fin.natAdd n l))
        (Fin.natAdd n j)) ∈ D.freeDomain
      simpa only [Fin.append_right] using D.reference_free 0
  have harg : A.arguments x ∈ K.domain := A.admitted x hx
  have hadm := (C.admitted (A.arguments x)).mp harg
  have hadm' : 0 < (C.layout (A.arguments x)).1 ∧ 0 < (C.layout (A.arguments x)).2.1 ∧
      (S.damped = false → (C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1 < C.maxSlope) ∧
      (∀ j, 0 < S.left.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      (∀ j, 0 < S.right.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      (∀ j ∈ S.left.fast, S.fastLower / 2 <
        S.left.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      (∀ j ∈ S.right.fast, S.fastLower / 2 <
        S.right.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      ‖(C.layout (A.arguments x)).2.2.1‖ < C.amplitude ∧
      ‖(C.layout (A.arguments x)).2.2.2.1‖ < C.amplitude ∧
      |(C.layout (A.arguments x)).2.2.2.2.1 - S.stateCenter| < C.inputRadius ∧
      ‖(C.layout (A.arguments x)).2.2.2.2.2 - S.parameterCenter‖ < C.parameterSlack := hadm
  rcases hlay : C.layout (A.arguments x) with ⟨L, W, e, d, z, η⟩
  rw [hlay] at hadm'
  simp only at hadm'
  obtain ⟨_, _, _, _, _, _, _, he, hd, hz, hη⟩ := hadm'
  have hid : PrimitiveCertificate.withoutClocks (.mixed S C) (A.arguments x) =
      A.boundedArguments b := by
    simpa only [hOrd] using A.bounded_identity x hx
  have hwithout (y : Space a) :
      C.layout (PrimitiveCertificate.withoutClocks (.mixed S C) y) =
        (0, 0, (C.layout y).2.2.1, (C.layout y).2.2.2.1,
          (C.layout y).2.2.2.2.1, (C.layout y).2.2.2.2.2) := by
    dsimp [PrimitiveCertificate.withoutClocks]
    exact C.layout.apply_symm_apply _
  have hbl : C.layout (A.boundedArguments b) = (0, 0, e, d, z, η) := by
    rw [← hid]
    simpa only [hlay] using hwithout (A.arguments x)
  have hpt : mixedKernelPoint C (A.boundedArguments b) =
      (complexify e, complexify d, (z : ℂ), complexify η) := by
    simp [mixedKernelPoint, hbl]
  change mixedKernelPoint C (A.boundedArguments b) ∈
    mixedCoefficientBox S (G.amplitude / 32) (G.inputRadius / 32) (G.parameterRadius / 32)
  rw [hpt]
  simp only [mixedCoefficientBox, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      ‖complexify e‖ = ‖e‖ := sep_norm_complexify e
      _ < C.amplitude := he
      _ ≤ G.amplitude / 32 := hC.1
  · calc
      ‖complexify d‖ = ‖d‖ := sep_norm_complexify d
      _ < C.amplitude := hd
      _ ≤ G.amplitude / 32 := hC.1
  · calc
      ‖(z : ℂ) - (S.stateCenter : ℂ)‖ = |z - S.stateCenter| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ < C.inputRadius := hz
      _ ≤ G.inputRadius / 32 := hC.2.1
  · have hηsub : complexify η - complexify S.parameterCenter =
        complexify (η - S.parameterCenter) := by
      funext j
      simp [complexify]
    calc
      ‖complexify η - complexify S.parameterCenter‖ =
          ‖complexify (η - S.parameterCenter)‖ := by rw [hηsub]
      _ = ‖η - S.parameterCenter‖ := sep_norm_complexify _
      _ < C.parameterSlack := hη
      _ ≤ G.parameterRadius / 32 := hC.2.2

/-- One ambient derivative of a complex recipe, written out on coefficients. -/
private lemma sep_jet_coeff_cons {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (j : Fin a) (rest : List (Fin a)) (R : MixedComplexRecipe S)
    (p : ℕ) (x : MixedCoefficientPoint S) (oL oW : ℂ) :
    (MixedComplexRecipe.jet C (j :: rest) R).coefficient p x oL oW =
      if p % 11 = 0 then
        fderiv ℂ (fun y => (MixedComplexRecipe.jet C rest R).coefficient (p / 11) y oL oW) x
            (mixedDirection (C.layout (Pi.single j 1))).2 +
          (mixedDirection (C.layout (Pi.single j 1))).1.1 *
            deriv (fun s => (MixedComplexRecipe.jet C rest R).coefficient (p / 11) x s oW) oL +
          (mixedDirection (C.layout (Pi.single j 1))).1.2 *
            deriv (fun s => (MixedComplexRecipe.jet C rest R).coefficient (p / 11) x oL s) oW
      else
        mixedMonomialFactor ((MixedComplexRecipe.jet C rest R).monomial (p / 11))
          (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1 (p % 11) *
          (MixedComplexRecipe.jet C rest R).coefficient (p / 11) x oL oW := by
  rfl

/-- Coefficients of the separated complex jet are independent of the clock remainders and
holomorphic in the coefficient point on the `G/32` box. -/
theorem sep_jet_analytic {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (word : List (Fin a)) :
    ∀ p,
      (∀ (x : MixedCoefficientPoint S) (oL oW : ℂ),
        (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).coefficient p x oL oW =
        (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).coefficient p x 0 0) ∧
      AnalyticOnNhd ℂ (fun x =>
        (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).coefficient p x 0 0)
        (mixedCoefficientBox S (G.amplitude / 32) (G.inputRadius / 32)
          (G.parameterRadius / 32)) := by
  set box := mixedCoefficientBox S (G.amplitude / 32) (G.inputRadius / 32)
    (G.parameterRadius / 32) with _hbox
  have hopen : IsOpen box :=
    sepBox_open S (G.amplitude / 32) (G.inputRadius / 32) (G.parameterRadius / 32)
  induction word with
  | nil =>
      intro p
      classical
      by_cases h : ∃ i, mixedSeparatedNumbering S c₀ i = p
      · match hidx : h.choose with
        | none =>
          constructor
          · intro x oL oW
            simp [MixedComplexRecipe.jet, mixedSeparatedComplexRecipe, dif_pos h, hidx]
          · have hfun : ∀ x, (MixedComplexRecipe.jet C ([] : List (Fin a))
                (mixedSeparatedComplexRecipe S c₀)).coefficient p x 0 0 = x.2.2.1 := by
              intro x
              simp [MixedComplexRecipe.jet, mixedSeparatedComplexRecipe, dif_pos h, hidx]
            refine ((sepStateCoord S).analyticOnNhd box).congr hopen ?_
            intro x _hx
            rw [sepStateCoord_apply]
            exact (hfun x).symm
        | some ⟨ν, B, l, e⟩ =>
          constructor
          · intro x oL oW
            simp [MixedComplexRecipe.jet, mixedSeparatedComplexRecipe, dif_pos h, hidx]
          · have hν0 : 0 ≤ (ν : ℝ) := by
              obtain ⟨T, hT⟩ := ν.property
              exact mixedMainCharge_nonneg hrates hc₀.le T hT
            have han := sep_sum_analytic G c₀ hc₀ hrates hfast (ν : ℝ) hν0 B l e
            refine han.congr hopen ?_
            intro x _hx
            simp [MixedComplexRecipe.jet, mixedSeparatedComplexRecipe, dif_pos h, hidx]
      · constructor
        · intro x oL oW
          simp [MixedComplexRecipe.jet, mixedSeparatedComplexRecipe, h]
        · refine (analyticOnNhd_const :
            AnalyticOnNhd ℂ (fun _ : MixedCoefficientPoint S => (0 : ℂ)) box).congr hopen ?_
          intro x _hx
          simp [MixedComplexRecipe.jet, mixedSeparatedComplexRecipe, h]
  | cons j rest ih =>
      intro p
      let R0 : MixedComplexRecipe S := mixedSeparatedComplexRecipe S c₀
      let g : MixedCoefficientPoint S → ℂ :=
        fun y => (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) y 0 0
      let dir : MixedCoefficientPoint S := (mixedDirection (C.layout (Pi.single j 1))).2
      have hparent := ih (p / 11)
      have hg : AnalyticOnNhd ℂ g box := by
        simpa [g, R0] using hparent.2
      by_cases hp : p % 11 = 0
      · constructor
        · intro x oL oW
          rw [sep_jet_coeff_cons, sep_jet_coeff_cons, if_pos hp, if_pos hp]
          have hslice : (fun y =>
              (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) y oL oW) = g := by
            funext y
            simpa [g] using hparent.1 y oL oW
          have hL : deriv (fun s =>
              (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x s oW) oL = 0 := by
            have hfun : (fun s =>
                (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x s oW) =
                fun _ => (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x 0 0 := by
              funext s
              exact hparent.1 x s oW
            rw [hfun]
            exact deriv_const oL _
          have hW : deriv (fun s =>
              (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x oL s) oW = 0 := by
            have hfun : (fun s =>
                (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x oL s) =
                fun _ => (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x 0 0 := by
              funext s
              exact hparent.1 x oL s
            rw [hfun]
            exact deriv_const oW _
          have hL0 : deriv (fun s =>
              (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x s 0) 0 = 0 := by
            have hfun : (fun s =>
                (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x s 0) = fun _ => g x := by
              funext s
              simpa [g] using hparent.1 x s 0
            rw [hfun]
            exact deriv_const (0 : ℂ) _
          have hW0 : deriv (fun s =>
              (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x 0 s) 0 = 0 := by
            have hfun : (fun s =>
                (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x 0 s) = fun _ => g x := by
              funext s
              simpa [g] using hparent.1 x 0 s
            rw [hfun]
            exact deriv_const (0 : ℂ) _
          rw [hslice, show (fun y =>
              (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) y 0 0) = g from rfl,
            hL, hW, hL0, hW0]
        · have hder : AnalyticOnNhd ℂ (fun x => fderiv ℂ g x dir) box := by
            simpa [Function.comp_def, ContinuousLinearMap.apply_apply, dir] using
              ((ContinuousLinearMap.apply ℂ ℂ dir).comp_analyticOnNhd (hg.fderiv_of_isOpen hopen))
          have heq : (fun x => (MixedComplexRecipe.jet C (j :: rest) R0).coefficient p x 0 0) =
              fun x => fderiv ℂ g x dir := by
            funext x
            rw [sep_jet_coeff_cons, if_pos hp]
            have hL0 : deriv (fun s =>
                (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x s 0) 0 = 0 := by
              have hfun : (fun s =>
                  (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x s 0) = fun _ => g x := by
                funext s
                simpa [g] using hparent.1 x s 0
              rw [hfun]
              exact deriv_const (0 : ℂ) _
            have hW0 : deriv (fun s =>
                (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x 0 s) 0 = 0 := by
              have hfun : (fun s =>
                  (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x 0 s) = fun _ => g x := by
                funext s
                simpa [g] using hparent.1 x 0 s
              rw [hfun]
              exact deriv_const (0 : ℂ) _
            rw [show (fun y => (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) y 0 0) = g
              from rfl, hL0, hW0]
            simp only [mul_zero, add_zero, dir]
          rw [heq]
          exact hder
      · constructor
        · intro x oL oW
          rw [sep_jet_coeff_cons, sep_jet_coeff_cons, if_neg hp, if_neg hp]
          congr 1
          exact hparent.1 x oL oW
        · have heq : (fun x => (MixedComplexRecipe.jet C (j :: rest) R0).coefficient p x 0 0) =
              fun x => mixedMonomialFactor
                ((MixedComplexRecipe.jet C rest R0).monomial (p / 11))
                (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1 (p % 11) * g x := by
            funext x
            rw [sep_jet_coeff_cons, if_neg hp]
          rw [heq]
          exact (analyticOnNhd_const : AnalyticOnNhd ℂ
            (fun _ : MixedCoefficientPoint S => mixedMonomialFactor
              ((MixedComplexRecipe.jet C rest R0).monomial (p / 11))
              (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1 (p % 11)) box).mul hg

/-- Proof of analyticity at the limiting ordinary point. The separated complex jet is independent of
the clock remainders. Its coefficient in the kernel point is a normally convergent sum of
holomorphic tree weights on the box selected by `hC`, and the bounded arguments at `b` land in
that box. -/
private theorem sep_recipe_analytic_body {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S)
    (hC : C.amplitude ≤ G.amplitude / 32 ∧ C.inputRadius ≤ G.inputRadius / 32 ∧
      C.parameterSlack ≤ G.parameterRadius / 32) (word : List (Fin a)) (reg : MixedRegime)
    (hreg : reg.order = .eq) (_hprop : reg.proportional = false)
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ∀ sign p, AnalyticAt ℝ (mixedTermFunction
      ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S reg.ratio)).restrict C) A sign p) b := by
  intro sign p
  have hc₀ : 0 < reg.ratio := mixedRegime_ratio_pos hreg hA
  have hrates := mixedRegime_rates_pos hreg hA
  have hfast := mixedRegime_fast_rates hreg hA
  have hjet := sep_jet_analytic G C reg.ratio hc₀ hrates hfast word
  let box := mixedCoefficientBox S (G.amplitude / 32) (G.inputRadius / 32)
    (G.parameterRadius / 32)
  let U : Set (Space a) := {xb | mixedKernelPoint C xb ∈ box}
  have hmem : A.boundedArguments b ∈ U := by
    simpa [U, box] using sep_bounded_mem G C hC A
  have hR : ∀ sign q, AnalyticOnNhd ℝ
      (recipeCoefficientMap
        ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S reg.ratio)).restrict C) sign q)
      {x : Space a × ℝ × ℝ | x.1 ∈ U} := by
    intro sign q
    have hdata := hjet q
    suffices AnalyticOnNhd ℝ (fun x : Space a × ℝ × ℝ =>
        (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S reg.ratio)).coefficient q
          (mixedKernelPoint C x.1) (x.2.1 : ℂ) (x.2.2 : ℂ))
        {x : Space a × ℝ × ℝ | x.1 ∈ U} by
      unfold recipeCoefficientMap MixedComplexRecipe.restrict
      exact this
    have hslice : AnalyticOnNhd ℝ (fun y =>
        (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S reg.ratio)).coefficient q y 0 0)
        box := hdata.2.restrictScalars (𝕜 := ℝ)
    have hpoint : AnalyticOnNhd ℝ (fun x : Space a × ℝ × ℝ => mixedKernelPoint C x.1)
        {x : Space a × ℝ × ℝ | x.1 ∈ U} := by
      let pointMap : Space a × ℝ × ℝ →L[ℝ] MixedCoefficientPoint S :=
        (sepKernelPointCLM C).comp (ContinuousLinearMap.fst ℝ (Space a) (ℝ × ℝ))
      have h := pointMap.analyticOnNhd {x : Space a × ℝ × ℝ | x.1 ∈ U}
      have heq : (fun x : Space a × ℝ × ℝ => pointMap x) =
          fun x => mixedKernelPoint C x.1 := by
        funext x
        simp [pointMap, sepKernelPointCLM_apply, ContinuousLinearMap.comp_apply]
      change AnalyticOnNhd ℝ (fun x : Space a × ℝ × ℝ => pointMap x)
        {x : Space a × ℝ × ℝ | x.1 ∈ U} at h
      rw [heq] at h
      exact h
    have hcomp := hslice.comp hpoint (fun x hx => by
      simpa [U, box] using hx)
    have heqfun : (fun x : Space a × ℝ × ℝ =>
        (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S reg.ratio)).coefficient q
          (mixedKernelPoint C x.1) (x.2.1 : ℂ) (x.2.2 : ℂ)) =
        (fun y => (MixedComplexRecipe.jet C word
          (mixedSeparatedComplexRecipe S reg.ratio)).coefficient q y 0 0) ∘
          fun x => mixedKernelPoint C x.1 := by
      funext x
      exact hdata.1 (mixedKernelPoint C x.1) (x.2.1 : ℂ) (x.2.2 : ℂ)
    rw [heqfun]
    exact hcomp
  exact recipeCoefficient_analytic_comp
    ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S reg.ratio)).restrict C)
    A U hR hmem sign p

/-- Analyticity of the ambient jets of the separated recipe at the limiting ordinary point, along a comparable
substitution without proportional clocks. -/
theorem mixedSeparated_recipe_analytic {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b} (G : MixedTreeCoefficients S)
    (C : MixedCertificate K S) (hC : C.amplitude ≤ G.amplitude / 32 ∧ C.inputRadius ≤ G.inputRadius / 32 ∧
      C.parameterSlack ≤ G.parameterRadius / 32) (word : List (Fin a)) (reg : MixedRegime)
    (hreg : reg.order = .eq) (hprop : reg.proportional = false)
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ∀ sign p, AnalyticAt ℝ (mixedTermFunction
      ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S reg.ratio)).restrict C) A sign p) b := by
  exact sep_recipe_analytic_body G C hC word reg hreg hprop A hA

end Hilbert16.MixedLayers
