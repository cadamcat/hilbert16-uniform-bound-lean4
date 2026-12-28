import Mathlib.Analysis.Complex.Liouville
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.SeparatedEstimatePieces
import Hilbert16.MixedLayers.SeparatedRecipe
/-!
# The separated residue-coefficient estimate

For a fixed charge `ν` the residue coefficients of the cluster values `(ν, B)` are products of
Taylor coefficients of the inner factor (pole factors of the cluster with other slopes, at
unit detuning ratio) and of the outer factor (pole factors outside the cluster). Only finitely
many costs have main cost at most `2ν + 1`, so the inner poles and the low outer poles keep a
fixed distance from the origin; the high outer factors are bounded by `4/ν_j`, whose product
over values of sorted growth is `O(K^{r+1}/r!)`. Cauchy estimates conclude.

Source: `08-mixed.tex:440–479`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A finite set of positive reals has a positive lower bound. -/
theorem exists_pos_le_of_finite {s : Set ℝ} (hs : s.Finite) (hpos : ∀ x ∈ s, 0 < x) :
    ∃ g : ℝ, 0 < g ∧ ∀ x ∈ s, g ≤ x := by
  rcases s.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hs.toFinset.exists_min_image id (hs.toFinset_nonempty.mpr h)
    rw [Set.Finite.mem_toFinset] at hx₀
    exact ⟨x₀, hpos x₀ hx₀, fun x hx => hmin x ((Set.Finite.mem_toFinset hs).mpr hx)⟩

/-- A set of indices of bounded spread has at most `⌊t⌋₊ + 1` elements. -/
theorem card_le_of_spread {r : ℕ} (s : Finset (Fin (r + 1))) {t : ℝ}
    (h : ∀ j ∈ s, ∀ j' ∈ s, (j : ℝ) - (j' : ℝ) ≤ t) : s.card ≤ ⌊t⌋₊ + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  set a := s.min' hne
  have hsub : s.map Fin.valEmbedding ⊆ Finset.Icc (a : ℕ) (a + ⌊t⌋₊) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
    have h1 : (a : ℕ) ≤ j := s.min'_le j hj
    have h2 : ((j : ℕ) : ℝ) - ((a : ℕ) : ℝ) ≤ t := h j hj a (s.min'_mem hne)
    have h3 : (j : ℕ) - (a : ℕ) ≤ ⌊t⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub h1]; exact h2
    simp only [Finset.mem_Icc, Fin.valEmbedding_apply]
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_map, Nat.card_Icc] at this
  omega

/-- A complex number of norm at least `c > 0` has inverse of norm at most `1/c`. -/
theorem norm_inv_le_of_le {z : ℂ} {c : ℝ} (hc : 0 < c) (h : c ≤ ‖z‖) : ‖z⁻¹‖ ≤ 1 / c := by
  rw [norm_inv, one_div]; exact inv_anti₀ hc h

/-- A collision cluster of a tree whose gap costs satisfy the pair bound has at most `⌊2ν/λ⌋₊ + 1` gaps. -/
theorem mixedCollisionCluster_card_le {S : MixedSpec} {c₀ ν lam : ℝ} (hlam : 0 < lam) (T : OrderedMixedTree S)
    (hpair : ∀ j j' : Fin (T.eventCount + 1), lam * |(j : ℝ) - (j' : ℝ)| ≤
      mixedMainCost T.cost c₀ j + mixedMainCost T.cost c₀ j') :
    (mixedCollisionCluster T.cost c₀ ν).card ≤ ⌊2 * ν / lam⌋₊ + 1 := by
  apply card_le_of_spread
  intro j hj j' hj'
  have hjν : mixedMainCost T.cost c₀ j = ν := by simpa [mixedCollisionCluster] using hj
  have hj'ν : mixedMainCost T.cost c₀ j' = ν := by simpa [mixedCollisionCluster] using hj'
  have h := hpair j j'
  rw [hjν, hj'ν] at h
  rw [le_div_iff₀ hlam]
  nlinarith [le_abs_self ((j : ℝ) - (j' : ℝ))]

/-- The pole factors outside a collision cluster, perturbed by at most `a + b ν_j`, do not vanish, and the product of
their inverses is bounded by any bound of the sorted products of the comparison factors `4/ν_j` (high gaps) and
`max 1 (2/g₁)` (low gaps), when `g₁` separates the low main costs from `ν`. -/
theorem mixed_outer_prod_le {S : MixedSpec} {c₀ ν g₁ M a b : ℝ} (T : OrderedMixedTree S) (hν : 0 ≤ ν)
    (hg₁ : 0 < g₁) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a + b * (2 * ν + 1) ≤ g₁ / 2) (h2 : a + b ≤ 1 / 4)
    (gap1 : ∀ j, mixedMainCost T.cost c₀ j ≤ 2 * ν + 1 → mixedMainCost T.cost c₀ j ≠ ν →
      g₁ ≤ |mixedMainCost T.cost c₀ j - ν|)
    (hprod : ∀ f : Fin (T.eventCount + 1) → ℝ, (∀ j, 0 ≤ f j) →
      (∀ j, 2 * ν + 1 < mixedMainCost T.cost c₀ j → f j ≤ 4 / mixedMainCost T.cost c₀ j) →
      (∀ j, mixedMainCost T.cost c₀ j ≤ 2 * ν + 1 → f j ≤ max 1 (2 / g₁)) → ∏ j, f j ≤ M)
    (y : Fin (T.eventCount + 1) → ℂ)
    (hy : ∀ j ∉ mixedCollisionCluster T.cost c₀ ν, ‖y j‖ ≤ a + b * mixedMainCost T.cost c₀ j) :
    (∀ j ∉ mixedCollisionCluster T.cost c₀ ν, ((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ) + y j ≠ 0) ∧
    ∏ j ∈ Finset.univ \ mixedCollisionCluster T.cost c₀ ν,
      ‖(((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ) + y j)⁻¹‖ ≤ M := by
  set J := mixedCollisionCluster T.cost c₀ ν with hJ
  have hmemJ : ∀ j, j ∈ J ↔ mixedMainCost T.cost c₀ j = ν := by
    intro j; simp [hJ, mixedCollisionCluster]
  set f : Fin (T.eventCount + 1) → ℝ := fun j => if j ∈ J then 1 else
    if mixedMainCost T.cost c₀ j ≤ 2 * ν + 1 then 2 / g₁ else 4 / mixedMainCost T.cost c₀ j with hf
  have hfac : ∀ j ∉ J, 0 < 1 / f j ∧ 1 / f j ≤ ‖((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ) + y j‖ := by
    intro j hj
    have hlow : |mixedMainCost T.cost c₀ j - ν| - (a + b * mixedMainCost T.cost c₀ j) ≤
        ‖((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ) + y j‖ := by
      have e1 := norm_sub_norm_le ((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ) (-y j)
      rw [norm_neg, sub_neg_eq_add, Complex.norm_real, Real.norm_eq_abs] at e1
      linarith [hy j hj]
    have hjne : mixedMainCost T.cost c₀ j ≠ ν := fun h => hj ((hmemJ j).mpr h)
    simp only [hf, if_neg hj]
    split_ifs with hle
    · have hg := gap1 j hle hjne
      have : b * mixedMainCost T.cost c₀ j ≤ b * (2 * ν + 1) := mul_le_mul_of_nonneg_left hle hb
      rw [one_div_div]; exact ⟨by positivity, by linarith⟩
    · push Not at hle
      have hpos : 0 < mixedMainCost T.cost c₀ j := by linarith
      have hd : mixedMainCost T.cost c₀ j / 2 ≤ |mixedMainCost T.cost c₀ j - ν| := by
        rw [abs_of_pos (by linarith)]; linarith
      have hab : a + b * mixedMainCost T.cost c₀ j ≤ mixedMainCost T.cost c₀ j / 4 := by
        have e1 : a ≤ a * mixedMainCost T.cost c₀ j := le_mul_of_one_le_right ha (by linarith)
        have e2 := mul_le_mul_of_nonneg_right h2 hpos.le
        have e3 : (a + b) * mixedMainCost T.cost c₀ j = a * mixedMainCost T.cost c₀ j + b * mixedMainCost T.cost c₀ j := by
          ring
        linarith
      rw [one_div_div]; exact ⟨by positivity, by linarith⟩
  have hfnn : ∀ j, 0 ≤ f j := by
    intro j; simp only [hf]; split_ifs with h1 h2
    · norm_num
    · positivity
    · push Not at h2; exact div_nonneg (by norm_num) (by linarith)
  refine ⟨fun j hj h0 => ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := hfac j hj
    rw [h0, norm_zero] at e2; linarith
  refine le_trans ?_ (hprod f hfnn (fun j hj => ?_) (fun j hj => ?_))
  · rw [← Finset.prod_sdiff (Finset.subset_univ J) (f := f),
      Finset.prod_eq_one (s := J) (fun j hj => by simp [hf, hj]), mul_one]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
    have hjJ : j ∉ J := (Finset.mem_sdiff.mp hj).2
    obtain ⟨e1, e2⟩ := hfac j hjJ
    have := norm_inv_le_of_le e1 e2
    rwa [one_div_one_div] at this
  · have hjJ : j ∉ J := fun h => by rw [(hmemJ j).mp h] at hj; linarith
    simp only [hf, if_neg hjJ, if_neg (not_le.mpr hj)]; exact le_rfl
  · simp only [hf]; split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- The separated estimate: for each charge the residue coefficients of the cluster values `(ν, B)` are bounded by
`K₁ K^{r+1}/r! ρ^{-e}` (`mixedSeparatedCoefficient`: the inner pole-group coefficients are bounded in terms of the cluster size,
bounded by the charge; the Taylor coefficients of the outside product `∏_{j ∉ J} (w + ν_j - ν + (B_j - B) δ)⁻¹` on a fixed bidisk
are bounded as in the cluster estimate, `|B_j| ≤ K₀ ν_j`). Source: `08-mixed.tex:440–479`. -/
theorem mixed_contour_separated (D : MixedRoomData) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ S : MixedSpec, mixedRoomData S = D → ∀ c₀ : ℝ, 0 < c₀ →
      ((∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) →
      ((∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) →
      ∀ ν : ℝ, 0 ≤ ν → ∃ ρ K₁ : ℝ, 0 < ρ ∧ 0 ≤ K₁ ∧
        ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ (B : ℚ) (l : ℕ) (e : ℤ),
          ‖mixedSeparatedCoefficient T.cost c₀ ν B l e‖ ≤
            K₁ * (K ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) / ρ ^ e.toNat := by
  by_cases ha : 0 < D.fastLower
  swap
  · refine ⟨1, le_rfl, fun S hS => ?_⟩
    exact absurd (hS ▸ S.fastLower_positive : 0 < D.fastLower) ha
  obtain ⟨K, hK, hprod⟩ := exists_pairLower_prod_bound D.fastLower ha 4 (by norm_num)
  refine ⟨K, hK, fun S hS c₀ hc₀ hrates hfast ν hν => ?_⟩
  have haS : S.fastLower = D.fastLower := by rw [← hS]; rfl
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
  set cJ : ℕ := ⌊2 * ν / D.fastLower⌋₊ + 1 with hcJ
  set Kin : ℝ := (max 1 (2 / g₂)) ^ (2 * cJ) with hKin
  set ρ : ℝ := min (min 1 (1 / (8 * (1 + K₀ * (ν + 1))))) (g₁ / (4 * (1 + K₀ * (3 * ν + 1)))) with hρ
  have hρpos : 0 < ρ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 / (8 * (1 + K₀ * (ν + 1))) := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ g₁ / (4 * (1 + K₀ * (3 * ν + 1))) := min_le_right _ _
  obtain ⟨K₂, hK₂, hK₂b⟩ := hprod (2 * ν + 1) (max 1 (2 / g₁)) (by linarith)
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
  have hpair : ∀ j j' : Fin (r + 1), D.fastLower * |(j : ℝ) - (j' : ℝ)| ≤
      mixedMainCost T.cost c₀ j + mixedMainCost T.cost c₀ j' := by
    intro j j'
    have := mixedMainCost_pair_lower hrates hfast hc₀.le T j j'
    rwa [haS] at this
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

end Hilbert16.MixedLayers
