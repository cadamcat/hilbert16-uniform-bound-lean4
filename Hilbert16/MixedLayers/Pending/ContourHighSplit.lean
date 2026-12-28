import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.DetuningSplit
import Hilbert16.MixedLayers.Pending.HighEstimatePieces
import Hilbert16.MixedLayers.Pending.SeparatedEstimatePieces
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.OneRateLayers.PassageSetup
/-!
# The high-residue estimate under the split detuning bound
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- The high-residue estimate where the detuning is small against `‖L‖` and its real part against `Re L`
(`08-mixed.tex:217–246`). Source: `08-mixed.tex:345–437`. -/
theorem mixed_contour_high_split (D : MixedRoomData) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ S : MixedSpec, mixedRoomData S = D → ∀ c₀ : ℝ, 0 < c₀ →
      ((∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) →
      ((∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) →
      ∃ T₀ κ₀ δ₀ : ℝ, 1 ≤ T₀ ∧ 0 < κ₀ ∧ 0 < δ₀ ∧
        ∀ (N ε : ℝ) (σ : ℕ), 0 < ε → ∃ L₁ KN δN : ℝ, 0 ≤ KN ∧ 0 < δN ∧
          ∀ T : OrderedMixedTree S, ∀ p ∈ mixedComparableDomain c₀ T₀ κ₀ δ₀,
          L₁ ≤ p.1.re → ‖p.1‖ ≤ p.1.re ^ σ → ‖p.2 - (c₀ : ℂ) * p.1‖ ≤ δN * ‖p.1‖ →
          |(p.2 - (c₀ : ℂ) * p.1).re| ≤ δN * p.1.re →
          ‖exponentialConvolution (List.ofFn (mixedExactCosts T.cost p.1 p.2)) p.1 -
              ∑ ν ∈ (mixedMainCharges T.cost c₀).filter (· < N),
                mixedClusterContribution T.cost c₀ ν
                  (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν, ‖((T.cost j).2 : ℂ)‖ * ‖p.2 - (c₀ : ℂ) * p.1‖)
                  (p.1, p.2 - (c₀ : ℂ) * p.1)‖ ≤
            KN * (K ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) * Real.exp (-((N - ε) * p.1.re)) := by
  by_cases ha : 0 < D.fastLower
  swap
  · refine ⟨1, le_rfl, fun S hS => ?_⟩
    exact absurd (hS ▸ S.fastLower_positive : 0 < D.fastLower) ha
  obtain ⟨K, s, hK, hs, hhigh⟩ := exists_convolution_cone_high_bound D.fastLower ha
  refine ⟨K, hK, fun S hS c₀ hc₀ hrates hfast => ?_⟩
  have haS : S.fastLower = D.fastLower := by rw [← hS]; rfl
  obtain ⟨K₀, hK₀, hslope⟩ := exists_mixedSlopeCost_bound hc₀ hrates
  refine ⟨1, s, 1, le_rfl, hs, one_pos, fun N ε σ hε => ?_⟩
  set Np := max N 0 with hNp
  have hNp0 : 0 ≤ Np := le_max_right _ _
  -- the gap of the main costs below `2 Np + 1`
  have hPfin := mixedCost_finite hc₀ hrates (2 * Np + 1)
  set P := {p : ℚ × ℚ | ∃ (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)),
      T.cost g = p ∧ mixedMainCost T.cost c₀ g ≤ 2 * Np + 1} with hP
  obtain ⟨g, hg, hgap⟩ := exists_pos_le_of_finite
    (((hPfin.prod hPfin).image fun pp : (ℚ × ℚ) × (ℚ × ℚ) =>
      |((pp.1.1 : ℝ) + c₀ * (pp.1.2 : ℝ)) - ((pp.2.1 : ℝ) + c₀ * (pp.2.2 : ℝ))|).inter_of_left (Ioi 0))
    (fun x hx => hx.2)
  have gap : ∀ (T : OrderedMixedTree S) (j j' : Fin (T.eventCount + 1)),
      mixedMainCost T.cost c₀ j ≤ 2 * Np + 1 → mixedMainCost T.cost c₀ j' ≤ 2 * Np + 1 →
      mixedMainCost T.cost c₀ j ≠ mixedMainCost T.cost c₀ j' →
      g ≤ |mixedMainCost T.cost c₀ j - mixedMainCost T.cost c₀ j'| := by
    intro T j j' h h' hne
    refine hgap _ ⟨⟨(T.cost j, T.cost j'), ⟨⟨T, j, rfl, h⟩, ⟨T, j', rfl, h'⟩⟩, rfl⟩, ?_⟩
    show 0 < |mixedMainCost T.cost c₀ j - mixedMainCost T.cost c₀ j'|
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨θ, L₁', KN, hθ, hKN, hb⟩ := hhigh N ε g σ hε hg
  set cJ : ℕ := ⌊2 * Np / D.fastLower⌋₊ + 1 with hcJ
  set D₀ : ℝ := 2 * Np + 2 + cJ * Np with hD₀
  have hD₀1 : 1 ≤ D₀ := by
    have : (0 : ℝ) ≤ cJ * Np := by positivity
    linarith
  set δN : ℝ := min (θ / (4 * (K₀ + 1))) (min 1 g / (8 * (K₀ + 1) * D₀)) with hδN
  have hδNpos : 0 < δN :=
    lt_min (div_pos hθ (by linarith)) (div_pos (lt_min one_pos hg) (by positivity))
  have hKδ : K₀ * δN ≤ (K₀ + 1) * δN := mul_le_mul_of_nonneg_right (by linarith) hδNpos.le
  have hδθ : 4 * K₀ * δN ≤ θ := by
    have h := min_le_left (θ / (4 * (K₀ + 1))) (min 1 g / (8 * (K₀ + 1) * D₀))
    rw [← hδN, le_div_iff₀ (by linarith)] at h
    linarith
  have hδD : (K₀ + 1) * δN * D₀ ≤ min 1 g / 8 := by
    have h := min_le_right (θ / (4 * (K₀ + 1))) (min 1 g / (8 * (K₀ + 1) * D₀))
    rw [← hδN, le_div_iff₀ (by positivity)] at h
    have e : (K₀ + 1) * δN * D₀ = δN * (8 * (K₀ + 1) * D₀) / 8 := by ring
    rw [e]; linarith
  have hmin1 : min 1 g ≤ 1 := min_le_left _ _
  have hming : min 1 g ≤ g := min_le_right _ _
  have hcN : (0 : ℝ) ≤ cJ * Np := by positivity
  have hKδD : ∀ Y : ℝ, 0 ≤ Y → Y ≤ D₀ → K₀ * δN * Y ≤ min 1 g / 8 := by
    intro Y hY0 hY
    have h3 : K₀ * δN * Y ≤ (K₀ + 1) * δN * Y := mul_le_mul_of_nonneg_right hKδ hY0
    have h4 : (K₀ + 1) * δN * Y ≤ (K₀ + 1) * δN * D₀ := mul_le_mul_of_nonneg_left hY (by positivity)
    linarith
  -- consequences used below
  have hδ8 : K₀ * δN ≤ 1 / 8 := by
    have := hKδD 1 zero_le_one hD₀1
    linarith
  have hδc : cJ * (K₀ * Np * δN) ≤ 1 / 8 := by
    have := hKδD (cJ * Np) hcN (by rw [hD₀]; linarith)
    have e : cJ * (K₀ * Np * δN) = K₀ * δN * (cJ * Np) := by ring
    linarith
  have hδg : K₀ * δN * (2 * Np + 1) + cJ * (K₀ * Np * δN) ≤ g / 8 := by
    have := hKδD (2 * Np + 1 + cJ * Np) (by positivity) (by rw [hD₀]; linarith)
    have e : K₀ * δN * (2 * Np + 1) + cJ * (K₀ * Np * δN) = K₀ * δN * (2 * Np + 1 + cJ * Np) := by
      ring
    linarith
  refine ⟨max L₁' (max 8 (8 / g)), KN, δN, hKN, hδNpos, ?_⟩
  intro T p hp hL hσ hH hHre
  obtain ⟨⟨hT, hsec⟩, -, -⟩ := hp
  set r := T.eventCount with hr
  set L := p.1 with hLdef
  set H := p.2 - (c₀ : ℂ) * L with hHdef
  have hL8 : 8 ≤ L.re := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLg : 8 / g ≤ L.re := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hre : 0 < L.re := by linarith
  have hL0 : L ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hnL : 0 < ‖L‖ := norm_pos_iff.mpr hL0
  have hreL : L.re ≤ ‖L‖ := Complex.re_le_norm L
  have hinvL : 1 / ‖L‖ ≤ min 1 g / 8 := by
    rw [div_le_iff₀ hnL]
    rcases le_total 1 g with h1 | h1
    · rw [min_eq_left h1]; linarith
    · rw [min_eq_right h1]
      have : 8 ≤ g * L.re := by rw [div_le_iff₀ hg] at hLg; linarith
      nlinarith
  set ν : Fin (r + 1) → ℝ := fun j => mixedMainCost T.cost c₀ j with hν
  set β : Fin (r + 1) → ℂ := fun j => ((T.cost j).2 : ℂ) * H / L with hβ
  have hν0 : ∀ j, 0 ≤ ν j := fun j => mixedMainCharge_nonneg hrates hc₀.le T
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hpair : ∀ j j' : Fin (r + 1), D.fastLower * |(j : ℝ) - (j' : ℝ)| ≤ ν j + ν j' := by
    intro j j'
    have := mixedMainCost_pair_lower hrates hfast hc₀.le T j j'
    rwa [haS] at this
  have hB : ∀ j, ‖((T.cost j).2 : ℂ)‖ ≤ K₀ * ν j := by
    intro j; rw [Complex.norm_ratCast]; exact hslope T j
  have hBr : ∀ j, |((T.cost j).2 : ℝ)| ≤ K₀ * ν j := fun j => hslope T j
  -- the relative detuning `p.2 / L - c₀` is `H / L`, and each shift is a real multiple of it
  have hδH : p.2 / L - (c₀ : ℂ) = H / L := by
    rw [hHdef, sub_div, mul_div_assoc, div_self hL0, mul_one]
  have hβδ : ∀ j, β j = ((T.cost j).2 : ℂ) * (p.2 / L - (c₀ : ℂ)) := by
    intro j; rw [hδH]; simp only [hβ]; ring
  -- the split of the relative detuning (`detuning_ratio_split_bounds` with `δ₀ = 2 δN`)
  have hratio : ‖p.2 / L - (c₀ : ℂ)‖ < 2 * δN := by
    rw [hδH, norm_div, div_lt_iff₀ hnL]
    linarith [mul_pos hδNpos hnL]
  have hdet : |(p.2 - (c₀ : ℂ) * L).re| < 2 * δN * L.re := by
    rw [← hHdef]
    linarith [mul_pos hδNpos hre]
  obtain ⟨hdim, hdre⟩ := detuning_ratio_split_bounds hre hratio hdet
  have hβθ : ∀ j, |(β j).im| ≤ θ * ν j * (L.re / ‖L‖) ∧ |(β j).re| ≤ θ * ν j := by
    intro j
    have hq : ((T.cost j).2 : ℂ) = (((T.cost j).2 : ℝ) : ℂ) := (Complex.ofReal_ratCast _).symm
    refine ⟨?_, ?_⟩
    · rw [hβδ j, hq, Complex.im_ofReal_mul, abs_mul]
      calc |((T.cost j).2 : ℝ)| * |(p.2 / L - (c₀ : ℂ)).im|
          ≤ (K₀ * ν j) * (2 * (2 * δN) * (L.re / ‖L‖)) :=
            mul_le_mul (hBr j) hdim (abs_nonneg _) (mul_nonneg hK₀ (hν0 j))
        _ = (4 * K₀ * δN) * (ν j * (L.re / ‖L‖)) := by ring
        _ ≤ θ * (ν j * (L.re / ‖L‖)) :=
            mul_le_mul_of_nonneg_right hδθ (mul_nonneg (hν0 j) (div_nonneg hre.le hnL.le))
        _ = θ * ν j * (L.re / ‖L‖) := by ring
    · rw [hβδ j, hq, Complex.re_ofReal_mul, abs_mul]
      calc |((T.cost j).2 : ℝ)| * |(p.2 / L - (c₀ : ℂ)).re| ≤ (K₀ * ν j) * (2 * δN) :=
            mul_le_mul (hBr j) hdre (abs_nonneg _) (mul_nonneg hK₀ (hν0 j))
        _ = (2 * K₀ * δN) * ν j := by ring
        _ ≤ θ * ν j := mul_le_mul_of_nonneg_right
            (by linarith [mul_nonneg hK₀ hδNpos.le]) (hν0 j)
  have hβnorm : ∀ j, ‖β j‖ = ‖((T.cost j).2 : ℂ)‖ * ‖H‖ / ‖L‖ := by
    intro j; simp only [hβ, norm_div, norm_mul]
  have hβsmall : ∀ j, ‖β j‖ ≤ K₀ * δN * ν j := by
    intro j
    rw [hβnorm, div_le_iff₀ hnL]
    calc ‖((T.cost j).2 : ℂ)‖ * ‖H‖ ≤ (K₀ * ν j) * (δN * ‖L‖) :=
          mul_le_mul (hB j) hH (norm_nonneg _) (mul_nonneg hK₀ (hν0 j))
      _ = K₀ * δN * ν j * ‖L‖ := by ring
  have hcost : mixedExactCosts T.cost L p.2 = fun j => (ν j : ℂ) + β j := by
    funext j
    have hp2 : p.2 = (c₀ : ℂ) * L + H := by rw [hHdef]; ring
    simp only [mixedExactCosts, hν, hβ, mixedMainCost, hp2]
    push_cast
    field_simp
    ring
  -- the radii of the low clusters
  set ρ : ℝ → ℝ := fun v =>
    (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ v, ‖((T.cost j).2 : ℂ)‖ * ‖H‖) / ‖L‖ with hρ
  have henc : ∀ v ∈ Finset.univ.image ν, v < N → 0 < ρ v ∧ ∀ j, (ν j = v → ‖β j‖ < ρ v) ∧
      (ν j ≠ v → ρ v < ‖((ν j - v : ℝ) : ℂ) + β j‖) := by
    intro v hv hvN
    obtain ⟨j₀, -, hj₀⟩ := Finset.mem_image.mp hv
    have hv0 : 0 ≤ v := hj₀ ▸ hν0 j₀
    have hvNp : v ≤ Np := hvN.le.trans (le_max_left _ _)
    have hsum0 : 0 ≤ ∑ j ∈ mixedCollisionCluster T.cost c₀ v, ‖((T.cost j).2 : ℂ)‖ * ‖H‖ :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hρpos : 0 < ρ v := by simp only [hρ]; positivity
    -- an upper bound of the radius
    have hJcard : (mixedCollisionCluster T.cost c₀ v).card ≤ cJ := by
      refine (mixedCollisionCluster_card_le ha T hpair).trans ?_
      have : ⌊2 * v / D.fastLower⌋₊ ≤ ⌊2 * Np / D.fastLower⌋₊ :=
        Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) ha.le)
      omega
    have hρup : ρ v ≤ min 1 g / 8 + cJ * (K₀ * Np * δN) := by
      have h1 : ∑ j ∈ mixedCollisionCluster T.cost c₀ v, ‖((T.cost j).2 : ℂ)‖ * ‖H‖ ≤
          ∑ j ∈ mixedCollisionCluster T.cost c₀ v, (K₀ * Np) * (δN * ‖L‖) := by
        refine Finset.sum_le_sum fun j hj => mul_le_mul ?_ hH (norm_nonneg _) (by positivity)
        · have hjv : mixedMainCost T.cost c₀ j = v := by simpa [mixedCollisionCluster] using hj
          calc ‖((T.cost j).2 : ℂ)‖ ≤ K₀ * ν j := hB j
            _ = K₀ * v := by rw [hν]; simp only; rw [hjv]
            _ ≤ K₀ * Np := mul_le_mul_of_nonneg_left hvNp hK₀
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : ((mixedCollisionCluster T.cost c₀ v).card : ℝ) * ((K₀ * Np) * (δN * ‖L‖)) ≤
          cJ * ((K₀ * Np) * (δN * ‖L‖)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hJcard) (by positivity)
      simp only [hρ]
      rw [add_div]
      have h3 : (∑ j ∈ mixedCollisionCluster T.cost c₀ v, ‖((T.cost j).2 : ℂ)‖ * ‖H‖) / ‖L‖ ≤
          cJ * (K₀ * Np * δN) := by
        rw [div_le_iff₀ hnL]
        calc _ ≤ cJ * ((K₀ * Np) * (δN * ‖L‖)) := h1.trans h2
          _ = _ := by ring
      linarith
    refine ⟨hρpos, fun j => ⟨fun hjv => ?_, fun hjv => ?_⟩⟩
    · have hj : j ∈ mixedCollisionCluster T.cost c₀ v := by simpa [mixedCollisionCluster] using hjv
      have h1 : ‖((T.cost j).2 : ℂ)‖ * ‖H‖ ≤ ∑ j ∈ mixedCollisionCluster T.cost c₀ v, ‖((T.cost j).2 : ℂ)‖ * ‖H‖ :=
        Finset.single_le_sum (f := fun j => ‖((T.cost j).2 : ℂ)‖ * ‖H‖) (fun j _ => by positivity) hj
      rw [hβnorm]
      simp only [hρ]
      exact div_lt_div_of_pos_right (by linarith) hnL
    · have hlow := norm_sub_norm_le ((ν j - v : ℝ) : ℂ) (-β j)
      rw [norm_neg, sub_neg_eq_add, Complex.norm_real, Real.norm_eq_abs] at hlow
      have hβj := hβsmall j
      rcases le_or_gt (ν j) (2 * Np + 1) with hjle | hjgt
      · have hg' := gap T j j₀ hjle (by rw [← hj₀] at hvNp; simp only [hν] at hvNp ⊢; linarith)
          (by rw [← hj₀] at hjv; exact hjv)
        rw [← hj₀] at hlow ⊢
        have hβj' : ‖β j‖ ≤ K₀ * δN * (2 * Np + 1) := hβj.trans (mul_le_mul_of_nonneg_left hjle (by positivity))
        have hρup' := hj₀ ▸ hρup
        simp only [hν] at hg' hlow ⊢
        linarith
      · have hd : ν j / 2 + 1 / 2 ≤ |ν j - v| := by
          rw [abs_of_pos (by linarith)]; linarith
        have hβj' : ‖β j‖ ≤ ν j / 8 := by
          calc ‖β j‖ ≤ K₀ * δN * ν j := hβj
            _ ≤ 1 / 8 * ν j := mul_le_mul_of_nonneg_right hδ8 (hν0 j)
            _ = ν j / 8 := by ring
        have : min 1 g / 8 ≤ 1 / 8 := by linarith
        linarith
  have hN1 : N + 1 ≤ 2 * Np + 1 := by
    have hNN : N ≤ Np := le_max_left _ _
    linarith
  have hgapN : ∀ j j' : Fin (r + 1), ν j ≤ N + 1 → ν j' ≤ N + 1 → ν j ≠ ν j' → g ≤ |ν j - ν j'| :=
    fun j j' h h' hne => gap T j j' (h.trans hN1) (h'.trans hN1) hne
  have h := hb r ν β L ρ hν0 hpair hgapN hβθ ((le_max_left _ _).trans hL) hsec hσ henc
  have hterm : ∀ v ∈ (mixedMainCharges T.cost c₀).filter (· < N),
      mixedClusterContribution T.cost c₀ v
        (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ v, ‖((T.cost j).2 : ℂ)‖ * ‖H‖) (L, H) =
      convolutionCircleAt (fun j => (ν j : ℂ) + β j) L (-(v : ℂ)) (ρ v) := by
    intro v hv
    rw [mixedClusterContribution_eq_circleAt _ _ _ _ (by positivity) (Finset.mem_filter.mp hv).1 _ _ hL0]
    have hp2 : (c₀ : ℂ) * L + H = p.2 := by rw [hHdef]; ring
    rw [hp2, hcost]
  rw [Finset.sum_congr rfl hterm, hcost]
  convert h using 4
  ext x
  simp [mixedMainCharges, hν]
  intro _; exact Iff.rfl

end Hilbert16.MixedLayers
