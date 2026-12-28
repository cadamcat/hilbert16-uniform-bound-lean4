import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionCostValues
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionResiduePolynomial
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.ConvolutionClustered
import Hilbert16.MixedLayers.Pending.PartialFractions
import Hilbert16.MixedLayers.Pending.SmallResidueOrders
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.SmallResidueDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ColumnCut
/-!
# The retained residues of one tree, regrouped by main charge and slope index
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : MixedSpec}

/- Proof sketch. Write `a j := (A_j : ℂ) + h (B_j : ℂ)` with `A_j = (T.cost j).1`, `B_j = (T.cost j).2` (as reals),
`q := mixedRateDenominator S` (`hcost.denominator_positive`), `σ ν := mixedSmallSlopeShift S ν = ⌈q K₀ ν⌉₊`,
`B ν m := mixedSmallSlopeIndex S ν m = (m - σ ν)/q`.
(1) Injectivity: `(A : ℂ) + h B = (A' : ℂ) + h B'` with real `A, B, A', B'` forces `A = A'`, `B = B'` (imaginary part:
`(B - B') h.im = 0`, `hh`; then real parts).
(2) Pole room: `h ∈ mixedSmallPoleRoom T.cost 0 ν B` for every `ν, B` (for `j` off the cluster, `A_j ≠ ν`; if
`B_j = B` the value is the nonzero real `A_j - ν`, else its imaginary part `(B_j - B) h.im ≠ 0`); `h ≠ 0` from `hh`.
`mixedMainCost T.cost 0 j = A_j` (`zero_mul`, `add_zero`).
(3) For a cost `j` with `A_j < A₀` and `B_j < (M - σ A_j + 1/2)/q`: by `hcost.lattice` `B_j = z/q`; `columnCut_spec`
gives `z + σ A_j ≤ M`; `hcost.negative_slope` and `σ ≥ q K₀ A_j` (`Nat.le_ceil`) give `0 ≤ z + σ A_j`; so
`m j := (z + σ A_j).toNat ≤ M` and `B_j = B A_j (m j)`. Then `R.residue_eq T.cost 0 A_j (B A_j (m j)) h L` (after
rewriting the cost function by `funext`: `mixedMainCost` and the casts `((x : ℚ) : ℂ) = ((x : ℝ) : ℂ)`,
`mul_comm`), with the slope group nonempty (it contains `j`), gives the residue polynomial as
`∑_{l < card slopeGroup} L^l · retainedCoefficient`; extend the range to `mixedSmallClusterBound S A_j`
(`hO.cluster_card`, `mixedSlopeGroup ⊆ mixedCollisionCluster` by `Finset.filter_subset`; for
`l ≥ card slopeGroup` the coefficient is an empty sum: `Finset.range (card - l) = ∅`).
(4) Conversely a pair `(ν, m)` with `ν ∈ mixedMainCharges T.cost 0`, `ν < A₀`, `m ≤ M` whose slope group is empty has
all coefficients zero (empty `Finset.range`), so it contributes `0`; if nonempty, a member `j` has `A_j = ν`,
`B_j = B ν m`, `a j = ν + B ν m h`, and `B_j < (M - σ ν + 1/2)/q` by `columnCut_spec`.
(5) Hence both sides are the sum over the finite set of cost values `v = a j` with `A_j < A₀` and the column
condition: rewrite the right side as a sum over the image of `(ν, m) ↦ ν + B ν m h` restricted to nonempty slope groups
(`Finset.sum_sigma'`/`Finset.sum_product'`, `Finset.sum_filter`, then `Finset.sum_image` with (1)) or use
`Finset.sum_bij_ne_zero` directly between the nonzero terms of both sides. -/
private lemma cost_injective {A B A' B' : ℝ} {h : ℂ} (hh : h.im ≠ 0)
    (hv : (A : ℂ) + h * (B : ℂ) = (A' : ℂ) + h * (B' : ℂ)) : A = A' ∧ B = B' := by
  have him := congrArg Complex.im hv
  have hre := congrArg Complex.re hv
  simp only [Complex.add_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.mul_re, mul_zero, sub_zero, zero_add] at him hre
  have hB : B = B' := mul_left_cancel₀ hh (by linarith)
  subst hB
  exact ⟨by linarith, rfl⟩

private lemma im_ne_zero_ne {h : ℂ} (hh : h.im ≠ 0) : h ≠ 0 := by
  intro hz
  exact hh (by rw [hz]; simp)

private lemma mainCost_eq {S : MixedSpec} (T : OrderedMixedTree S) (j : Fin (T.eventCount + 1)) :
    mixedMainCost T.cost 0 j = ((T.cost j).1 : ℝ) := by
  simp [mixedMainCost]

private lemma retained_zero {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ) (B : ℚ)
    {l : ℕ} (hl : (mixedSlopeGroup cost c₀ ν B).card ≤ l) (h : ℂ) :
    mixedSmallRetainedCoefficient cost c₀ ν B l h = 0 := by
  rw [mixedSmallRetainedCoefficient, Nat.sub_eq_zero_of_le hl, Finset.range_zero,
    Finset.sum_empty]

private lemma residue_extend {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ) (B : ℚ)
    (L h : ℂ) (N : ℕ) (hcard : (mixedCollisionCluster cost c₀ ν).card ≤ N) :
    (∑ l ∈ Finset.range (mixedSlopeGroup cost c₀ ν B).card,
        L ^ l * mixedSmallRetainedCoefficient cost c₀ ν B l h) =
      ∑ l ∈ Finset.range N, L ^ l * mixedSmallRetainedCoefficient cost c₀ ν B l h := by
  refine Finset.sum_subset (Finset.range_mono ?_) ?_
  · exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hcard
  · intro l _ hl
    rw [Finset.mem_range] at hl
    rw [retained_zero cost c₀ ν B (by omega) h, mul_zero]

private lemma mem_poleRoom {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ) (B : ℚ)
    {h : ℂ} (hh : h.im ≠ 0) : h ∈ mixedSmallPoleRoom cost c₀ ν B := by
  intro j hj
  show ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + (((cost j).2 - B : ℚ) : ℂ) * h ≠ 0
  by_cases hB : (cost j).2 = B
  · have hzero : ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + (((cost j).2 - B : ℚ) : ℂ) * h =
        ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) := by
      rw [hB, sub_self]
      push_cast
      ring
    rw [hzero]
    have hmem : mixedMainCost cost c₀ j ≠ ν := by
      intro hc
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩)
    intro hz
    exact hmem (sub_eq_zero.mp (Complex.ofReal_inj.mp hz))
  · have hreal : (((cost j).2 - B : ℚ) : ℝ) ≠ 0 := by
      intro hz
      apply hB
      have h0 : (cost j).2 - B = 0 := by exact_mod_cast hz
      exact sub_eq_zero.mp h0
    intro hzero
    have him : (((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + (((cost j).2 - B : ℚ) : ℂ) * h).im = 0 := by
      rw [hzero]; simp
    have him' : (((cost j).2 - B : ℚ) : ℝ) * h.im = 0 := by
      simpa using him
    exact mul_ne_zero hreal hh him'

private lemma slope_cut_iff (q : ℕ) (hq : 0 < q) (z : ℤ) (σ M : ℕ) :
    ((z : ℝ) / q < ((M : ℝ) - σ + 1 / 2) / q ↔ z + σ ≤ M) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [div_lt_div_iff_of_pos_right hqR]
  constructor
  · intro h
    by_contra hle
    have hlt : ((z + σ : ℤ) : ℝ) < (M : ℝ) + 1 / 2 := by push_cast; linarith
    have hge : (M : ℝ) + 1 ≤ ((z + σ : ℤ) : ℝ) := by
      have : (M : ℤ) + 1 ≤ z + σ := by omega
      exact_mod_cast this
    linarith
  · intro h
    have hcast : ((z + σ : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h
    push_cast at hcast
    linarith

private lemma slopeIndex_injective (hq : 0 < mixedRateDenominator S) (ν : ℝ) :
    Function.Injective (mixedSmallSlopeIndex S ν) := by
  intro m₁ m₂ hm
  have hqQ : (mixedRateDenominator S : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (mixedRateDenominator S : ℚ) := by exact_mod_cast hq
    exact ne_of_gt this
  have hnum := (div_left_inj' hqQ).mp hm
  have hz : ((m₁ : ℤ) - (mixedSmallSlopeShift S ν : ℤ)) =
      ((m₂ : ℤ) - (mixedSmallSlopeShift S ν : ℤ)) := by exact_mod_cast hnum
  omega

private lemma slopeIndex_lt_cut (hq : 0 < mixedRateDenominator S) (M : ℕ) (ν : ℝ) (m : ℕ)
    (hm : m ≤ M) :
    ((mixedSmallSlopeIndex S ν m : ℚ) : ℝ) <
      ((M : ℝ) - (mixedSmallSlopeShift S ν : ℝ) + 1 / 2) / (mixedRateDenominator S : ℝ) := by
  have hcut := (slope_cut_iff (mixedRateDenominator S) hq
    ((m : ℤ) - (mixedSmallSlopeShift S ν : ℤ)) (mixedSmallSlopeShift S ν) M).mpr (by omega)
  rw [mixedSmallSlopeIndex]
  push_cast at hcut ⊢
  exact hcut

private lemma mem_mainCharges {S : MixedSpec} (T : OrderedMixedTree S) (j : Fin (T.eventCount + 1)) :
    mixedMainCost T.cost 0 j ∈ mixedMainCharges T.cost 0 := by
  rw [mixedMainCharges]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

private lemma mem_convolutionCostValues {r : ℕ} (a : Fin (r + 1) → ℂ) (j : Fin (r + 1)) :
    a j ∈ convolutionCostValues a := by
  rw [convolutionCostValues]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

private lemma exists_slopeIndex (hc : MixedSmallCostControl S) (T : OrderedMixedTree S) (M : ℕ)
    (j : Fin (T.eventCount + 1))
    (hcut : ((T.cost j).2 : ℝ) <
      ((M : ℝ) - (mixedSmallSlopeShift S ((T.cost j).1 : ℝ) : ℝ) + 1 / 2) /
        (mixedRateDenominator S : ℝ)) :
    ∃ m ∈ Finset.range (M + 1),
      mixedSmallSlopeIndex S ((T.cost j).1 : ℝ) m = (T.cost j).2 := by
  classical
  obtain ⟨z, hz⟩ := (hc.lattice T j).2
  have hqpos : 0 < mixedRateDenominator S := hc.denominator_positive
  have hqR : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by exact_mod_cast hqpos
  have hBz : ((T.cost j).2 : ℝ) = (z : ℝ) / (mixedRateDenominator S : ℝ) := by
    rw [hz]; push_cast; ring
  have hcut' : (z : ℝ) / (mixedRateDenominator S : ℝ) <
      ((M : ℝ) - (mixedSmallSlopeShift S ((T.cost j).1 : ℝ) : ℝ) + 1 / 2) /
        (mixedRateDenominator S : ℝ) := by
    rw [← hBz]; exact hcut
  have hzle : z + (mixedSmallSlopeShift S ((T.cost j).1 : ℝ) : ℤ) ≤ (M : ℤ) := by
    have := (slope_cut_iff (mixedRateDenominator S) hqpos z _ M).mp hcut'
    exact_mod_cast this
  have hneg := hc.negative_slope T j
  have hzB : (z : ℝ) = (mixedRateDenominator S : ℝ) * ((T.cost j).2 : ℝ) := by
    rw [hBz]; field_simp
  have hzσ : 0 ≤ z + (mixedSmallSlopeShift S ((T.cost j).1 : ℝ) : ℤ) := by
    have hσge : (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * ((T.cost j).1 : ℝ)
        ≤ ((mixedSmallSlopeShift S ((T.cost j).1 : ℝ) : ℝ)) := Nat.le_ceil _
    have h2 : (mixedRateDenominator S : ℝ) *
        (-(mixedNegativeSlopeConstant S * ((T.cost j).1 : ℝ))) ≤
        (mixedRateDenominator S : ℝ) * ((T.cost j).2 : ℝ) :=
      mul_le_mul_of_nonneg_left hneg hqR.le
    have : (0 : ℝ) ≤ (z : ℝ) + ((mixedSmallSlopeShift S ((T.cost j).1 : ℝ) : ℝ)) := by
      rw [hzB]; nlinarith
    exact_mod_cast this
  refine ⟨(z + (mixedSmallSlopeShift S ((T.cost j).1 : ℝ) : ℤ)).toNat, ?_, ?_⟩
  · rw [Finset.mem_range]
    have hmle : (z + (mixedSmallSlopeShift S ((T.cost j).1 : ℝ) : ℤ)).toNat ≤ M := by
      rw [Int.toNat_le]; exact hzle
    omega
  · rw [mixedSmallSlopeIndex]
    have hm : (((z + (mixedSmallSlopeShift S ((T.cost j).1 : ℝ) : ℤ)).toNat : ℤ)) =
        z + (mixedSmallSlopeShift S ((T.cost j).1 : ℝ) : ℤ) := Int.toNat_of_nonneg hzσ
    rw [hm]
    have hsimp : z + (mixedSmallSlopeShift S ((T.cost j).1 : ℝ) : ℤ) -
        (mixedSmallSlopeShift S ((T.cost j).1 : ℝ) : ℤ) = z := by ring
    rw [hsimp]
    exact hz.symm

/-- The complex cost value of one gap of a tree. -/
private abbrev regroupCost {S : MixedSpec} (T : OrderedMixedTree S) (h : ℂ) :
    Fin (T.eventCount + 1) → ℂ :=
  fun j => (((T.cost j).1 : ℝ) : ℂ) + h * (((T.cost j).2 : ℝ) : ℂ)

/-- The regrouped complex cost value of a main charge and a lattice slope index. -/
private abbrev regroupPoint (S : MixedSpec) (h : ℂ) (x : ℝ × ℕ) : ℂ :=
  (x.1 : ℂ) + ((mixedSmallSlopeIndex S x.1 x.2 : ℚ) : ℂ) * h

/-- The separated term attached to one cost value. -/
private abbrev regroupLeftTerm {S : MixedSpec} (T : OrderedMixedTree S) (h L : ℂ) (v : ℂ) : ℂ :=
  Complex.exp (-v * L) * convolutionResiduePolynomial (regroupCost T h) v L

/-- The retained term attached to one main charge and lattice slope index. -/
private abbrev regroupRightTerm {S : MixedSpec} (T : OrderedMixedTree S) (h L : ℂ) (x : ℝ × ℕ) : ℂ :=
  Complex.exp (-(regroupPoint S h x) * L) *
    ∑ l ∈ Finset.range (mixedSmallClusterBound S x.1),
      L ^ l * mixedSmallRetainedCoefficient T.cost 0 x.1 (mixedSmallSlopeIndex S x.1 x.2) l h

/-- The retained column predicate at a cost value. -/
private abbrev regroupPred {S : MixedSpec} (T : OrderedMixedTree S) (h : ℂ) (A₀ : ℝ) (M : ℕ)
    (v : ℂ) : Prop :=
  ∃ j, regroupCost T h j = v ∧ ((T.cost j).1 : ℝ) < A₀ ∧
    ((T.cost j).2 : ℝ) < ((M : ℝ) - (mixedSmallSlopeShift S ((T.cost j).1 : ℝ) : ℝ) + 1 / 2) /
      (mixedRateDenominator S : ℝ)

/-- The index of the retained column at a cost value, read off from a witness gap. -/
private noncomputable def regroupIndex (hcost : MixedSmallCostControl S)
    (T : OrderedMixedTree S) (h : ℂ) (A₀ : ℝ) (M : ℕ) (v : ℂ)
    (hv : regroupPred T h A₀ M v) : ℝ × ℕ :=
  (((T.cost hv.choose).1 : ℝ),
    (exists_slopeIndex hcost T M hv.choose hv.choose_spec.2.2).choose)

private lemma regroupIndex_mem_fst (hcost : MixedSmallCostControl S) (T : OrderedMixedTree S)
    (h : ℂ) (A₀ : ℝ) (M : ℕ) (v : ℂ) (hv : regroupPred T h A₀ M v) :
    (regroupIndex hcost T h A₀ M v hv).1 ∈
      (mixedMainCharges T.cost 0).filter (fun ν => ν < A₀) := by
  have hj := hv.choose_spec
  refine Finset.mem_filter.mpr ⟨?_, hj.2.1⟩
  show ((T.cost hv.choose).1 : ℝ) ∈ mixedMainCharges T.cost 0
  rw [← mainCost_eq T hv.choose]
  exact mem_mainCharges T hv.choose

private lemma regroupIndex_mem_snd (hcost : MixedSmallCostControl S) (T : OrderedMixedTree S)
    (h : ℂ) (A₀ : ℝ) (M : ℕ) (v : ℂ) (hv : regroupPred T h A₀ M v) :
    (regroupIndex hcost T h A₀ M v hv).2 ∈ Finset.range (M + 1) :=
  (exists_slopeIndex hcost T M hv.choose hv.choose_spec.2.2).choose_spec.1

private lemma rightTerm_eq_zero_of_not_nonempty {S : MixedSpec} (T : OrderedMixedTree S) (h L : ℂ)
    (x : ℝ × ℕ)
    (hempty : ¬ (mixedSlopeGroup T.cost 0 x.1 (mixedSmallSlopeIndex S x.1 x.2)).Nonempty) :
    regroupRightTerm T h L x = 0 := by
  have hz : ∀ l, mixedSmallRetainedCoefficient T.cost 0 x.1
      (mixedSmallSlopeIndex S x.1 x.2) l h = 0 := by
    intro l
    refine retained_zero _ _ _ _ ?_ h
    have : (mixedSlopeGroup T.cost 0 x.1 (mixedSmallSlopeIndex S x.1 x.2)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hempty)
    omega
  simp only [regroupRightTerm, hz, mul_zero, Finset.sum_const_zero]

private lemma term_eq (R : MixedSmallResidueCalculus) (hO : MixedSmallResidueOrders S)
    (hcost : MixedSmallCostControl S) (T : OrderedMixedTree S) (h L : ℂ) (hh : h.im ≠ 0)
    (j : Fin (T.eventCount + 1)) (m : ℕ)
    (hm : mixedSmallSlopeIndex S ((T.cost j).1 : ℝ) m = (T.cost j).2) :
    regroupLeftTerm T h L (regroupCost T h j) =
      regroupRightTerm T h L ⟨((T.cost j).1 : ℝ), m⟩ := by
  have hν0 : 0 ≤ mixedMainCost T.cost 0 j := hcost.main_nonnegative T j
  have hfam : regroupCost T h =
      fun i => ((mixedMainCost T.cost 0 i : ℝ) : ℂ) + (((T.cost i).2 : ℚ) : ℂ) * h := by
    funext i
    simp only [regroupCost, mixedMainCost]
    push_cast
    ring
  have hv : regroupCost T h j = (mixedMainCost T.cost 0 j : ℂ) +
      (((T.cost j).2 : ℚ) : ℂ) * h := by
    rw [hfam]
  have hv' : regroupCost T h j = regroupPoint S h ⟨((T.cost j).1 : ℝ), m⟩ := by
    rw [hv]
    simp only [regroupPoint, ← hm, mainCost_eq]
  have hnonempty : (mixedSlopeGroup T.cost 0 (mixedMainCost T.cost 0 j) (T.cost j).2).Nonempty := by
    refine ⟨j, ?_⟩
    simp [mixedSlopeGroup, mixedCollisionCluster]
  have hres := R.residue_eq T.cost 0 (mixedMainCost T.cost 0 j) ((T.cost j).2) h L
    (im_ne_zero_ne hh) (mem_poleRoom T.cost 0 _ _ hh) hnonempty
  have hcard : (mixedCollisionCluster T.cost 0 (mixedMainCost T.cost 0 j)).card ≤
      mixedSmallClusterBound S (mixedMainCost T.cost 0 j) :=
    hO.cluster_card _ hν0 T
  have hext := residue_extend T.cost 0 (mixedMainCost T.cost 0 j) ((T.cost j).2) L h
    (mixedSmallClusterBound S (mixedMainCost T.cost 0 j)) hcard
  have hmain : mixedMainCost T.cost 0 j = (((T.cost j).1 : ℝ)) := mainCost_eq T j
  have hkey := hres.trans hext
  rw [hmain] at hkey
  have hgoal : convolutionResiduePolynomial
      (fun i => ((mixedMainCost T.cost 0 i : ℝ) : ℂ) + (((T.cost i).2 : ℚ) : ℂ) * h)
      (regroupPoint S h ⟨((T.cost j).1 : ℝ), m⟩) L =
      ∑ l ∈ Finset.range (mixedSmallClusterBound S ((T.cost j).1 : ℝ)),
        L ^ l * mixedSmallRetainedCoefficient T.cost 0 ((T.cost j).1 : ℝ)
          (mixedSmallSlopeIndex S ((T.cost j).1 : ℝ) m) l h := by
    simpa [regroupPoint, hm] using hkey
  simp only [regroupLeftTerm, regroupRightTerm, hv']
  congr 1
  rw [hfam]
  exact hgoal

private lemma regroupIndex_eq (hcost : MixedSmallCostControl S) (T : OrderedMixedTree S)
    (h : ℂ) (A₀ : ℝ) (M : ℕ) (v : ℂ) (hv : regroupPred T h A₀ M v)
    (j : Fin (T.eventCount + 1)) (m : ℕ)
    (hjv : regroupCost T h j = v)
    (hjm : mixedSmallSlopeIndex S ((T.cost j).1 : ℝ) m = (T.cost j).2)
    (hq : 0 < mixedRateDenominator S) (hh : h.im ≠ 0) :
    regroupIndex hcost T h A₀ M v hv = (((T.cost j).1 : ℝ), m) := by
  classical
  have hj₀ := hv.choose_spec
  have hv_eq : regroupCost T h hv.choose = regroupCost T h j := by rw [hj₀.1, hjv]
  obtain ⟨hA, hB⟩ := cost_injective hh hv_eq
  have hBq : (T.cost hv.choose).2 = (T.cost j).2 := by exact_mod_cast hB
  let m₀ := (exists_slopeIndex hcost T M hv.choose hj₀.2.2).choose
  have hm₀ : mixedSmallSlopeIndex S ((T.cost hv.choose).1 : ℝ) m₀ = (T.cost hv.choose).2 :=
    (exists_slopeIndex hcost T M hv.choose hj₀.2.2).choose_spec.2
  have hm_eq : m₀ = m := by
    have h2 : mixedSmallSlopeIndex S ((T.cost hv.choose).1 : ℝ) m =
        mixedSmallSlopeIndex S ((T.cost j).1 : ℝ) m := by rw [hA]
    have hsame : mixedSmallSlopeIndex S ((T.cost hv.choose).1 : ℝ) m₀ =
        mixedSmallSlopeIndex S ((T.cost hv.choose).1 : ℝ) m := by
      rw [hm₀, hBq, ← hjm, ← h2]
    exact slopeIndex_injective hq ((T.cost hv.choose).1 : ℝ) hsame
  show (((T.cost hv.choose).1 : ℝ), m₀) = (((T.cost j).1 : ℝ), m)
  rw [hm_eq]
  exact Prod.ext hA rfl

private lemma pred_eq_point (hcost : MixedSmallCostControl S) (T : OrderedMixedTree S) (h : ℂ)
    (A₀ : ℝ) (M : ℕ) (v : ℂ) (hv : regroupPred T h A₀ M v) :
    v = regroupPoint S h (regroupIndex hcost T h A₀ M v hv) := by
  classical
  have hj := hv.choose_spec
  set m₀ := (exists_slopeIndex hcost T M hv.choose hj.2.2).choose with hm₀def
  have hs : mixedSmallSlopeIndex S ((T.cost hv.choose).1 : ℝ) m₀ = (T.cost hv.choose).2 :=
    (exists_slopeIndex hcost T M hv.choose hj.2.2).choose_spec.2
  show v = regroupPoint S h (((T.cost hv.choose).1 : ℝ), m₀)
  calc v = regroupCost T h hv.choose := hj.1.symm
    _ = regroupPoint S h (((T.cost hv.choose).1 : ℝ), m₀) := by
      simp only [regroupPoint, regroupCost, ← hs]
      push_cast
      ring

private lemma leftTerm_eq_rightTerm_index (R : MixedSmallResidueCalculus)
    (hO : MixedSmallResidueOrders S) (hcost : MixedSmallCostControl S)
    (T : OrderedMixedTree S) (h L : ℂ) (hh : h.im ≠ 0) (A₀ : ℝ) (M : ℕ) (v : ℂ)
    (hv : regroupPred T h A₀ M v) :
    regroupLeftTerm T h L v = regroupRightTerm T h L (regroupIndex hcost T h A₀ M v hv) := by
  classical
  have hj := hv.choose_spec
  set m₀ := (exists_slopeIndex hcost T M hv.choose hj.2.2).choose with hm₀def
  have hm : mixedSmallSlopeIndex S ((T.cost hv.choose).1 : ℝ) m₀ = (T.cost hv.choose).2 :=
    (exists_slopeIndex hcost T M hv.choose hj.2.2).choose_spec.2
  have hterm := term_eq R hO hcost T h L hh hv.choose m₀ hm
  have hidx : regroupIndex hcost T h A₀ M v hv =
      (((T.cost hv.choose).1 : ℝ), m₀) :=
    regroupIndex_eq hcost T h A₀ M v hv hv.choose m₀ hj.1 hm
      hcost.denominator_positive hh
  calc regroupLeftTerm T h L v
      = regroupLeftTerm T h L (regroupCost T h hv.choose) := by rw [hj.1]
    _ = regroupRightTerm T h L (((T.cost hv.choose).1 : ℝ), m₀) := hterm
    _ = regroupRightTerm T h L (regroupIndex hcost T h A₀ M v hv) := by rw [hidx]

private lemma tree_retained_regroup_aux (R : MixedSmallResidueCalculus)
    (hO : MixedSmallResidueOrders S) (hcost : MixedSmallCostControl S)
    (T : OrderedMixedTree S) (h L : ℂ) (hh : h.im ≠ 0) (A₀ : ℝ) (M : ℕ) :
    (∑ v ∈ convolutionCostValues (regroupCost T h),
        if regroupPred T h A₀ M v then regroupLeftTerm T h L v else 0) =
      ∑ ν ∈ (mixedMainCharges T.cost 0).filter (fun ν => ν < A₀), ∑ m ∈ Finset.range (M + 1),
        regroupRightTerm T h L (ν, m) := by
  classical
  rw [← Finset.sum_filter]
  rw [← Finset.sum_product]
  refine Finset.sum_bij_ne_zero
    (fun v hv _ => regroupIndex hcost T h A₀ M v (Finset.mem_filter.mp hv).2) ?_ ?_ ?_ ?_
  · -- membership of the index
    intro v hvmem _
    exact Finset.mem_product.mpr
      ⟨regroupIndex_mem_fst hcost T h A₀ M v (Finset.mem_filter.mp hvmem).2,
       regroupIndex_mem_snd hcost T h A₀ M v (Finset.mem_filter.mp hvmem).2⟩
  · -- injectivity of the index
    intro v₁ hv₁ _ v₂ hv₂ _ heq
    have hp₁ := (Finset.mem_filter.mp hv₁).2
    have hp₂ := (Finset.mem_filter.mp hv₂).2
    have hv₁' : v₁ = regroupPoint S h (regroupIndex hcost T h A₀ M v₁ hp₁) :=
      pred_eq_point hcost T h A₀ M v₁ hp₁
    have hv₂' : v₂ = regroupPoint S h (regroupIndex hcost T h A₀ M v₂ hp₂) :=
      pred_eq_point hcost T h A₀ M v₂ hp₂
    rw [hv₁', hv₂', heq]
  · -- surjectivity of the index
    intro x hx hgx
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    have hνmem := Finset.mem_filter.mp hx1
    have hmM : x.2 ≤ M := by
      have := Finset.mem_range.mp hx2
      omega
    have hne : (mixedSlopeGroup T.cost 0 x.1 (mixedSmallSlopeIndex S x.1 x.2)).Nonempty := by
      by_contra hempty
      exact hgx (rightTerm_eq_zero_of_not_nonempty T h L x hempty)
    obtain ⟨j, hjmem⟩ := hne
    have hj' := Finset.mem_filter.mp hjmem
    have hAj : mixedMainCost T.cost 0 j = x.1 := (Finset.mem_filter.mp hj'.1).2
    have hBj : (T.cost j).2 = mixedSmallSlopeIndex S x.1 x.2 := hj'.2
    have hA1 : ((T.cost j).1 : ℝ) = x.1 := by
      rw [← mainCost_eq T j]
      exact hAj
    have hBjR : ((T.cost j).2 : ℝ) = ((mixedSmallSlopeIndex S x.1 x.2 : ℚ) : ℝ) := by
      rw [hBj]
    have hcutj : ((T.cost j).2 : ℝ) <
        ((M : ℝ) - (mixedSmallSlopeShift S ((T.cost j).1 : ℝ) : ℝ) + 1 / 2) /
          (mixedRateDenominator S : ℝ) := by
      rw [hA1, hBjR]
      exact slopeIndex_lt_cut hcost.denominator_positive M x.1 x.2 hmM
    have hvpred : regroupPred T h A₀ M (regroupCost T h j) :=
      ⟨j, rfl, by rw [hA1]; exact hνmem.2, hcutj⟩
    have hvmem : regroupCost T h j ∈
        (convolutionCostValues (regroupCost T h)).filter (regroupPred T h A₀ M) :=
      Finset.mem_filter.mpr ⟨mem_convolutionCostValues _ j, hvpred⟩
    have hjm : mixedSmallSlopeIndex S ((T.cost j).1 : ℝ) x.2 = (T.cost j).2 := by
      rw [hA1, ← hBj]
    have hix : regroupIndex hcost T h A₀ M (regroupCost T h j) hvpred =
        (((T.cost j).1 : ℝ), x.2) :=
      regroupIndex_eq hcost T h A₀ M (regroupCost T h j) hvpred j x.2 rfl hjm
        hcost.denominator_positive hh
    have hi : regroupIndex hcost T h A₀ M (regroupCost T h j) hvpred = x := by
      rw [hix]
      exact Prod.ext hA1 rfl
    refine ⟨regroupCost T h j, hvmem, ?_, hi⟩
    rw [leftTerm_eq_rightTerm_index R hO hcost T h L hh A₀ M _ hvpred, hi]
    exact hgx
  · -- the two terms agree
    intro v hvmem _
    exact leftTerm_eq_rightTerm_index R hO hcost T h L hh A₀ M v
      (Finset.mem_filter.mp hvmem).2

/-- The retained residues of one tree (main cost below `A₀`, slope below the column cut `(M - σ + 1/2)/q`) regrouped by
main charge `ν < A₀` and slope index `m ≤ M`, each residue polynomial written by the retained coefficients. -/
theorem tree_retained_regroup (R : MixedSmallResidueCalculus) (hO : MixedSmallResidueOrders S)
    (hcost : MixedSmallCostControl S) (T : OrderedMixedTree S) (h L : ℂ) (hh : h.im ≠ 0) (A₀ : ℝ) (M : ℕ) :
    (∑ v ∈ convolutionCostValues (fun j => (((T.cost j).1 : ℝ) : ℂ) + h * (((T.cost j).2 : ℝ) : ℂ)),
      if (∃ j, (((T.cost j).1 : ℝ) : ℂ) + h * (((T.cost j).2 : ℝ) : ℂ) = v ∧ ((T.cost j).1 : ℝ) < A₀ ∧
          ((T.cost j).2 : ℝ) < ((M : ℝ) - (mixedSmallSlopeShift S ((T.cost j).1 : ℝ) : ℝ) + 1 / 2) /
            (mixedRateDenominator S : ℝ)) then
        Complex.exp (-v * L) *
          convolutionResiduePolynomial (fun j => (((T.cost j).1 : ℝ) : ℂ) + h * (((T.cost j).2 : ℝ) : ℂ)) v L
      else 0) =
    ∑ ν ∈ (mixedMainCharges T.cost 0).filter (fun ν => ν < A₀), ∑ m ∈ Finset.range (M + 1),
      Complex.exp (-((ν : ℂ) + ((mixedSmallSlopeIndex S ν m : ℚ) : ℂ) * h) * L) *
        ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
          L ^ l * mixedSmallRetainedCoefficient T.cost 0 ν (mixedSmallSlopeIndex S ν m) l h := by
  classical
  exact tree_retained_regroup_aux R hO hcost T h L hh A₀ M

end Hilbert16.MixedLayers
