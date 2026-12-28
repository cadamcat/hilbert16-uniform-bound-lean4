import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.MixedSepChargePart
import Hilbert16.MixedLayers.Pending.MixedSepExpansion
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ExactCosts
import Hilbert16.MixedLayers.Pending.SeparatedEstimatePieces
import Hilbert16.MixedLayers.Pending.SeparatedRecipeAnalytic
import Hilbert16.MixedLayers.Pending.SeparatedRecipeSummable
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.TsumAnalytic
/-!
# Room data and charge expansion of separated comparable passages
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

open scoped Topology BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {E : FlagChartExtension D}

private def sepNetL (μ : MixedMonomial) : ℤ :=
  (μ.clockPower 0 : ℤ) - (μ.inversePower 0 : ℤ)

private def sepNetH (μ : MixedMonomial) : ℤ :=
  (μ.detuningPower : ℤ) - (μ.inverseDetuningPower : ℤ)

private def sepLp (μ : MixedMonomial) : ℤ :=
  sepNetL μ + sepNetH μ

private def sepEz (μ : MixedMonomial) : ℤ :=
  sepNetH μ

private theorem sep_cast_pred (a : ℕ) :
    (a : ℤ) - 1 ≤ ((a - 1 : ℕ) : ℤ) ∧ ((a - 1 : ℕ) : ℤ) ≤ (a : ℤ) := by
  cases a <;> simp <;> omega

private theorem sep_shift_rate (μ : MixedMonomial) (t : ℕ) :
    (mixedMonomialShift μ t).rate = μ.rate ∧ (mixedMonomialShift μ t).slope = μ.slope := by
  unfold mixedMonomialShift
  split <;> exact ⟨rfl, rfl⟩

private theorem sep_shift_keeps_netL {μ : MixedMonomial} {t : ℕ} (h2 : t ≠ 2) (h3 : t ≠ 3) :
    (mixedMonomialShift μ t).clockPower 0 = μ.clockPower 0 ∧
      (mixedMonomialShift μ t).inversePower 0 = μ.inversePower 0 := by
  match t with
  | 0 => simp [mixedMonomialShift]
  | 1 => simp [mixedMonomialShift]
  | 2 => exact (h2 rfl).elim
  | 3 => exact (h3 rfl).elim
  | 4 => simp [mixedMonomialShift]
  | 5 => simp [mixedMonomialShift]
  | 6 => simp [mixedMonomialShift]
  | 7 => simp [mixedMonomialShift, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  | 8 => simp [mixedMonomialShift, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  | 9 => simp [mixedMonomialShift]
  | 10 => simp [mixedMonomialShift]
  | n + 11 => simp [mixedMonomialShift]

private theorem sep_shift_keeps_netH {μ : MixedMonomial} {t : ℕ}
    (h4 : t ≠ 4) (h5 : t ≠ 5) (h9 : t ≠ 9) (h10 : t ≠ 10) :
    (mixedMonomialShift μ t).detuningPower = μ.detuningPower ∧
      (mixedMonomialShift μ t).inverseDetuningPower = μ.inverseDetuningPower := by
  match t with
  | 0 => simp [mixedMonomialShift]
  | 1 => simp [mixedMonomialShift]
  | 2 => simp [mixedMonomialShift]
  | 3 => simp [mixedMonomialShift]
  | 4 => exact (h4 rfl).elim
  | 5 => exact (h5 rfl).elim
  | 6 => simp [mixedMonomialShift]
  | 7 => simp [mixedMonomialShift]
  | 8 => simp [mixedMonomialShift]
  | 9 => exact (h9 rfl).elim
  | 10 => exact (h10 rfl).elim
  | n + 11 => simp [mixedMonomialShift]

private theorem sep_shift_netL (μ : MixedMonomial) (t : ℕ) :
    sepNetL μ - 1 ≤ sepNetL (mixedMonomialShift μ t) ∧
      sepNetL (mixedMonomialShift μ t) ≤ sepNetL μ := by
  by_cases h2 : t = 2
  · subst t
    simp only [sepNetL, mixedMonomialShift, Function.update_self]
    have h := sep_cast_pred (μ.clockPower 0)
    constructor <;> omega
  by_cases h3 : t = 3
  · subst t
    simp only [sepNetL, mixedMonomialShift, Function.update_self]
    have hcast : ((μ.inversePower 0 + 1 : ℕ) : ℤ) = (μ.inversePower 0 : ℤ) + 1 := by simp
    rw [hcast]
    constructor <;> omega
  obtain ⟨hcp, hip⟩ := sep_shift_keeps_netL (μ := μ) h2 h3
  simp only [sepNetL, hcp, hip]
  constructor <;> omega

private theorem sep_shift_netH (μ : MixedMonomial) (t : ℕ) :
    sepNetH μ - 1 ≤ sepNetH (mixedMonomialShift μ t) ∧
      sepNetH (mixedMonomialShift μ t) ≤ sepNetH μ := by
  by_cases h4 : t = 4
  · subst t
    simp only [sepNetH, mixedMonomialShift]
    have h := sep_cast_pred μ.detuningPower
    constructor <;> omega
  by_cases h5 : t = 5
  · subst t
    simp only [sepNetH, mixedMonomialShift]
    have hcast : ((μ.inverseDetuningPower + 1 : ℕ) : ℤ) =
        (μ.inverseDetuningPower : ℤ) + 1 := by simp
    rw [hcast]
    constructor <;> omega
  by_cases h9 : t = 9
  · subst t
    simp only [sepNetH, mixedMonomialShift]
    have h := sep_cast_pred μ.detuningPower
    constructor <;> omega
  by_cases h10 : t = 10
  · subst t
    simp only [sepNetH, mixedMonomialShift]
    have hcast : ((μ.inverseDetuningPower + 1 : ℕ) : ℤ) =
        (μ.inverseDetuningPower : ℤ) + 1 := by simp
    rw [hcast]
    constructor <;> omega
  obtain ⟨hdp, hip⟩ := sep_shift_keeps_netH (μ := μ) h4 h5 h9 h10
  simp only [sepNetH, hdp, hip]
  constructor <;> omega

private theorem sep_jet_index (p rest : ℕ) :
    (p / 11) / 11 ^ rest = p / 11 ^ (rest + 1) := by
  rw [Nat.div_div_eq_div_mul]
  congr 1
  rw [Nat.pow_succ, Nat.mul_comm]

private theorem sep_jet_net_bounds {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (word : List (Fin a)) (R : MixedComplexRecipe S) (p : ℕ) :
    let base := R.monomial (p / 11 ^ word.length)
    let jet := (MixedComplexRecipe.jet C word R).monomial p
    (sepNetL base - (word.length : ℤ) ≤ sepNetL jet ∧ sepNetL jet ≤ sepNetL base) ∧
      (sepNetH base - (word.length : ℤ) ≤ sepNetH jet ∧ sepNetH jet ≤ sepNetH base) ∧
      jet.rate = base.rate ∧ jet.slope = base.slope := by
  induction word generalizing p with
  | nil =>
      simp [MixedComplexRecipe.jet]
  | cons j rest ih =>
      simp only [List.length_cons]
      have hmon : (MixedComplexRecipe.jet C (j :: rest) R).monomial p =
          mixedMonomialShift ((MixedComplexRecipe.jet C rest R).monomial (p / 11)) (p % 11) := rfl
      have hdiv := sep_jet_index p rest.length
      have hih := ih (p / 11)
      simp only [List.length_cons, hdiv] at hih
      rw [hmon]
      obtain ⟨hL, hH, hr, hs⟩ := hih
      obtain ⟨hL1, hL2⟩ := sep_shift_netL
        ((MixedComplexRecipe.jet C rest R).monomial (p / 11)) (p % 11)
      obtain ⟨hH1, hH2⟩ := sep_shift_netH
        ((MixedComplexRecipe.jet C rest R).monomial (p / 11)) (p % 11)
      obtain ⟨hrS, hsS⟩ := sep_shift_rate
        ((MixedComplexRecipe.jet C rest R).monomial (p / 11)) (p % 11)
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · omega
      · omega
      · omega
      · omega
      · rw [hrS, hr]
      · rw [hsS, hs]

private theorem sep_toNat_sub (z : ℤ) : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by
  cases z with
  | ofNat n => simp
  | negSucc n => simp [Int.negSucc_eq]

private theorem sep_separated_powers {S : MixedSpec} (c₀ : ℝ)
    (ν : mixedTreeChargeSet S c₀) (B : ℚ) (l : ℕ) (e : ℤ) :
    let μ := mixedSeparatedMonomial c₀ (some ⟨ν, B, l, e⟩)
    sepNetL μ = (l : ℤ) - e ∧ sepNetH μ = e ∧ sepLp μ = l ∧
      μ.rate 0 = (ν : ℝ) - (B : ℝ) * c₀ ∧ μ.rate 1 = (B : ℝ) ∧ μ.slope = c₀ ∧
      μ.clockPower 1 = 0 ∧ μ.inversePower 1 = 0 := by
  have hneg : -((l : ℤ) - e) = e - (l : ℤ) := by ring
  have hL : sepNetL (mixedSeparatedMonomial c₀ (some ⟨ν, B, l, e⟩)) = (l : ℤ) - e := by
    simpa [mixedSeparatedMonomial, sepNetL, Matrix.cons_val_zero, Matrix.cons_val_one, hneg]
      using sep_toNat_sub ((l : ℤ) - e)
  have hH : sepNetH (mixedSeparatedMonomial c₀ (some ⟨ν, B, l, e⟩)) = e := by
    simpa [mixedSeparatedMonomial, sepNetH] using sep_toNat_sub e
  refine ⟨hL, hH, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sepLp, hL, hH]
  · simp [mixedSeparatedMonomial, Matrix.cons_val_zero]
  · simp [mixedSeparatedMonomial, Matrix.cons_val_one, Matrix.head_cons]
  · simp [mixedSeparatedMonomial]
  · simp [mixedSeparatedMonomial, Matrix.cons_val_one, Matrix.head_cons]
  · simp [mixedSeparatedMonomial, Matrix.cons_val_one, Matrix.head_cons]

private theorem sep_free_powers {S : MixedSpec} (c₀ : ℝ) :
    let μ := mixedSeparatedMonomial (S := S) c₀ none
    sepLp μ = 0 ∧ sepEz μ = 0 ∧ μ.rate 0 = 0 ∧
      μ.rate 1 = (if S.damped then 1 else 0) ∧ μ.clockPower 1 = 0 ∧ μ.inversePower 1 = 0 := by
  simp [mixedSeparatedMonomial, sepLp, sepEz, sepNetL, sepNetH, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]

private theorem sep_derivative_coeff_zero {S : MixedSpec} (R : MixedComplexRecipe S)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ) {q : ℕ}
    (h : ∀ x oL oW, R.coefficient q x oL oW = 0) (p : ℕ) (hp : p / 11 = q) :
    ∀ x oL oW, (R.derivative v vL vW).coefficient p x oL oW = 0 := by
  intro x oL oW
  simp only [MixedComplexRecipe.derivative, hp]
  by_cases hmod : p % 11 = 0
  · simp only [hmod, if_true]
    have hfun : (fun y => R.coefficient q y oL oW) = fun _ => (0 : ℂ) := by
      funext y
      exact h y oL oW
    have hL : (fun s => R.coefficient q x s oW) = fun _ => (0 : ℂ) := by
      funext s
      exact h x s oW
    have hW : (fun s => R.coefficient q x oL s) = fun _ => (0 : ℂ) := by
      funext s
      exact h x oL s
    rw [hfun, hL, hW, fderiv_const_apply, deriv_const, deriv_const]
    simp
  · simp only [hmod, if_false, h]
    ring

private theorem sep_jet_coeff_zero {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (word : List (Fin a)) (R : MixedComplexRecipe S) {p : ℕ}
    (h : ∀ x oL oW, R.coefficient (p / 11 ^ word.length) x oL oW = 0) :
    ∀ x oL oW, (MixedComplexRecipe.jet C word R).coefficient p x oL oW = 0 := by
  induction word generalizing p with
  | nil =>
      simpa [MixedComplexRecipe.jet] using h
  | cons j rest ih =>
      have hbase : ∀ x oL oW,
          (MixedComplexRecipe.jet C rest R).coefficient (p / 11) x oL oW = 0 := by
        intro x oL oW
        apply ih
        intro y aL aW
        simpa [sep_jet_index p rest.length, List.length_cons] using h y aL aW
      have hjet : MixedComplexRecipe.jet C (j :: rest) R =
          MixedComplexRecipe.derivative (mixedDirection (C.layout (Pi.single j 1)))
            (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1
            (MixedComplexRecipe.jet C rest R) := rfl
      rw [hjet]
      exact sep_derivative_coeff_zero _ _ _ _ hbase p rfl

private theorem sep_base_coeff_dichotomy {S : MixedSpec} (c₀ : ℝ) (q : ℕ) :
    (∀ x oL oW, (mixedSeparatedComplexRecipe S c₀).coefficient q x oL oW = 0) ∨
      ∃ i, mixedSeparatedNumbering S c₀ i = q := by
  classical
  by_cases h : ∃ i, mixedSeparatedNumbering S c₀ i = q
  · exact Or.inr h
  · left
    intro x oL oW
    simp [mixedSeparatedComplexRecipe, h]

private theorem sep_separatedSum_witness {S : MixedSpec} (c₀ ν : ℝ) (B : ℚ) (l : ℕ) (e : ℤ)
    {x : MixedCoefficientPoint S} (hx : mixedTreeSeparatedSum c₀ ν B l e x ≠ 0) :
    ∃ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ ∧
      mixedSeparatedCoefficient T.cost c₀ ν B l e ≠ 0 := by
  classical
  by_contra hno
  push_neg at hno
  have hzero (T : OrderedMixedTree S) :
      (if ν ∈ mixedMainCharges T.cost c₀ then
        T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e else 0) = 0 := by
    by_cases hν : ν ∈ mixedMainCharges T.cost c₀
    · simp [hν, hno T hν]
    · simp [hν]
  have hsum : mixedTreeSeparatedSum c₀ ν B l e x = 0 := by
    unfold mixedTreeSeparatedSum
    rw [show (fun T : OrderedMixedTree S =>
        if ν ∈ mixedMainCharges T.cost c₀ then
          T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e else 0) = fun _ => 0 from
      funext hzero]
    exact tsum_zero
  exact hx hsum

private theorem sep_separatedCoefficient_bounds {rr : ℕ} (cost : MixedCostList rr)
    (c₀ ν : ℝ) (B : ℚ) (l : ℕ) (e : ℤ)
    (hne : mixedSeparatedCoefficient cost c₀ ν B l e ≠ 0) :
    l < (mixedCollisionCluster cost c₀ ν).card ∧
      -(mixedCollisionCluster cost c₀ ν).card ≤ e ∧
      ∃ j ∈ mixedCollisionCluster cost c₀ ν, (cost j).2 = B := by
  classical
  let slope := mixedSlopeGroup cost c₀ ν B
  let cluster := mixedCollisionCluster cost c₀ ν
  let other := cluster \ slope
  let term : ℕ → ℂ := fun t =>
    if 0 ≤ e + (other.card : ℤ) + t then
      iteratedDeriv t (mixedInnerFactor cost c₀ ν B) 0 / (t.factorial : ℂ) *
        taylorCoeffTwo (mixedOuterFactor cost c₀ ν B)
          (slope.card - 1 - l - t) (e + (other.card : ℤ) + t).toNat / (l.factorial : ℂ)
    else 0
  have hsum : ∑ t ∈ Finset.range (slope.card - l), term t ≠ 0 := by
    simpa [mixedSeparatedCoefficient, term, slope, other, cluster] using hne
  have hex : ∃ t ∈ Finset.range (slope.card - l), term t ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hsum (Finset.sum_eq_zero hall)
  obtain ⟨k, hk, hkne⟩ := hex
  have hklt : k < slope.card - l := Finset.mem_range.mp hk
  have hcond : 0 ≤ e + (other.card : ℤ) + k := by
    by_contra hlt
    have : term k = 0 := by simp [term, hlt]
    exact hkne this
  have hslope_subset : slope ⊆ cluster := Finset.filter_subset _ _
  have hother_card : other.card + slope.card = cluster.card := by
    have hdisj : Disjoint other slope := by
      rw [Finset.disjoint_left]
      intro x hx ho
      exact (Finset.mem_sdiff.mp hx).2 ho
    have hunion : other ∪ slope = cluster := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact (Finset.mem_sdiff.mp hx).1
        · exact hslope_subset hx
      · intro hx
        by_cases hb : x ∈ slope
        · exact Finset.mem_union.mpr (Or.inr hb)
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hb⟩))
    have hcard := (Finset.card_union_of_disjoint hdisj).symm
    rw [hunion] at hcard
    exact hcard
  have hl : l < slope.card := by omega
  have hlcluster : l < cluster.card := lt_of_lt_of_le hl (Finset.card_le_card hslope_subset)
  have hotherk : other.card + k ≤ cluster.card := by
    have hkbound : k ≤ slope.card - 1 := by omega
    have hspos : 0 < slope.card := by omega
    omega
  have he : -(cluster.card : ℤ) ≤ e := by
    have hcast : (other.card : ℤ) + (k : ℤ) ≤ (cluster.card : ℤ) := by exact_mod_cast hotherk
    linarith
  have hspos : 0 < slope.card := by omega
  have hneSlope : slope.Nonempty := Finset.card_pos.mp hspos
  refine ⟨hlcluster, he, ?_⟩
  refine ⟨slope.min' hneSlope, hslope_subset (slope.min'_mem hneSlope), ?_⟩
  simpa [slope, mixedSlopeGroup] using
    (Finset.mem_filter.mp (slope.min'_mem hneSlope)).2

private theorem sep_live_index_bounds {S : MixedSpec} (c₀ : ℝ)
    (ν : mixedTreeChargeSet S c₀) (B : ℚ) (l : ℕ) (e : ℤ)
    (hne : ∃ x : MixedCoefficientPoint S, mixedTreeSeparatedSum c₀ (ν : ℝ) B l e x ≠ 0) :
    ∃ T : OrderedMixedTree S,
      (ν : ℝ) ∈ mixedMainCharges T.cost c₀ ∧
        l < (mixedCollisionCluster T.cost c₀ (ν : ℝ)).card ∧
        -((mixedCollisionCluster T.cost c₀ (ν : ℝ)).card : ℤ) ≤ e ∧
        ∃ j ∈ mixedCollisionCluster T.cost c₀ (ν : ℝ), (T.cost j).2 = B := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨T, hν, hcoeff⟩ := sep_separatedSum_witness c₀ (ν : ℝ) B l e hx
  obtain ⟨hl, he, hj⟩ := sep_separatedCoefficient_bounds T.cost c₀ (ν : ℝ) B l e hcoeff
  exact ⟨T, hν, hl, he, hj⟩

private theorem sep_recipe_monomial_of_index {S : MixedSpec} (c₀ : ℝ)
    (i : MixedSeparatedIndex S c₀) :
    (mixedSeparatedComplexRecipe S c₀).monomial (mixedSeparatedNumbering S c₀ i) =
      mixedSeparatedMonomial c₀ i := by
  classical
  have hex : ∃ j, mixedSeparatedNumbering S c₀ j = mixedSeparatedNumbering S c₀ i := ⟨i, rfl⟩
  unfold mixedSeparatedComplexRecipe
  simp only [dif_pos hex]
  have hc : hex.choose = i :=
    (Countable.exists_injective_nat (MixedSeparatedIndex S c₀)).choose_spec hex.choose_spec
  rw [hc]

private theorem sep_recipe_coeff_of_index {S : MixedSpec} (c₀ : ℝ)
    (i : MixedSeparatedIndex S c₀) (x : MixedCoefficientPoint S) (oL oW : ℂ) :
    (mixedSeparatedComplexRecipe S c₀).coefficient (mixedSeparatedNumbering S c₀ i) x oL oW =
      match i with
      | none => x.2.2.1
      | some ⟨ν, B, l, e⟩ => mixedTreeSeparatedSum c₀ (ν : ℝ) B l e x := by
  classical
  have hex : ∃ j, mixedSeparatedNumbering S c₀ j = mixedSeparatedNumbering S c₀ i := ⟨i, rfl⟩
  unfold mixedSeparatedComplexRecipe
  simp only [dif_pos hex]
  have hc : hex.choose = i :=
    (Countable.exists_injective_nat (MixedSeparatedIndex S c₀)).choose_spec hex.choose_spec
  cases i with
  | none => simp [hc]
  | some v =>
      obtain ⟨ν, B, l, e⟩ := v
      simp [hc]

private theorem sep_detuningLead_ne_zero {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.mixed S C) D) {c₀ : ℝ}
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) :
    mixedDetuningLeadCoeff A c₀ ≠ 0 := by
  classical
  intro hzero
  cases hleadI : leadIndex (mixedDetuningCoeff A c₀) with
  | top =>
      have hnode : mixedDetuningNode A c₀ = mixedLeadNode A := by
        unfold mixedDetuningNode
        rw [hleadI]
        rfl
      exact lt_irrefl _ (hnode ▸ hlead)
  | coe i =>
      have hmem : i ∈ Finset.univ.filter fun j => mixedDetuningCoeff A c₀ j ≠ 0 := by
        apply Finset.mem_of_min
        simpa [leadIndex] using hleadI
      have hne : mixedDetuningCoeff A c₀ i ≠ 0 := (Finset.mem_filter.mp hmem).2
      have hval : mixedDetuningLeadCoeff A c₀ = mixedDetuningCoeff A c₀ i := by
        unfold mixedDetuningLeadCoeff leadValue
        rw [hleadI]
        rfl
      exact hne (hval.symm.trans hzero)

private def sepLevel (ν : ℝ) : ℝ := max ν 0

private def sepAMax (S : MixedSpec) (ν : ℝ) (L : ℕ) : ℕ :=
  Nat.floor (2 * sepLevel ν / S.fastLower) + 1 + L

private def sepCostSet {S : MixedSpec} (c₀ N : ℝ) : Set (ℚ × ℚ) :=
  {p | ∃ (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)),
    T.cost g = p ∧ mixedMainCost T.cost c₀ g ≤ N}

private theorem sepCostSet_finite {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (N : ℝ) :
    (sepCostSet (S := S) c₀ N).Finite := by
  simpa [sepCostSet] using mixedCost_finite (S := S) hc₀ hrates N

private def sepSlopes {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (ν : ℝ) : Finset ℚ :=
  (sepCostSet_finite (S := S) hc₀ hrates (sepLevel ν)).toFinset.image Prod.snd ∪ {0, 1}

private def sepSlots {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (L : ℕ) (ν : ℝ) : Finset (ℚ × ℕ × ℕ) :=
  (sepSlopes c₀ hc₀ hrates ν).product
    ((Finset.range (sepAMax S ν L + 1)).product (Finset.range (sepAMax S ν L + 1)))

private theorem sep_zero_triple_mem {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (L : ℕ) (ν : ℝ) :
    ((0 : ℚ), (0 : ℕ), (0 : ℕ)) ∈ sepSlots c₀ hc₀ hrates L ν := by
  refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_union.mpr (Or.inr (by simp))
  · exact Finset.mem_range.mpr (Nat.succ_pos _)
  · exact Finset.mem_range.mpr (Nat.succ_pos _)

private theorem sep_slots_card_pos {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (L : ℕ) (ν : ℝ) :
    0 < (sepSlots c₀ hc₀ hrates L ν).card :=
  Finset.card_pos.mpr ⟨(0, 0, 0), sep_zero_triple_mem hc₀ hrates L ν⟩

private theorem sep_triple_mem {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (L : ℕ) (ν : ℝ) (B : ℚ) (t1 t2 : ℕ)
    (hB : B ∈ sepSlopes c₀ hc₀ hrates ν) (ht1 : t1 ≤ sepAMax S ν L) (ht2 : t2 ≤ sepAMax S ν L) :
    (B, t1, t2) ∈ sepSlots c₀ hc₀ hrates L ν := by
  refine Finset.mem_product.mpr ⟨hB, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le ht1)
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le ht2)

private def sepList {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (L : ℕ) (ν : ℝ) : List (ℚ × ℕ × ℕ) :=
  (sepSlots c₀ hc₀ hrates L ν).toList

private theorem sepList_length {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (L : ℕ) (ν : ℝ) :
    (sepList c₀ hc₀ hrates L ν).length = (sepSlots c₀ hc₀ hrates L ν).card :=
  Finset.length_toList _

private theorem sepList_nodup {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (L : ℕ) (ν : ℝ) : (sepList c₀ hc₀ hrates L ν).Nodup :=
  Finset.nodup_toList _

private def sepDec {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (L : ℕ) (ν : ℝ) (j : Fin (sepSlots c₀ hc₀ hrates L ν).card) : ℚ × ℕ × ℕ :=
  (sepList c₀ hc₀ hrates L ν).get ⟨j.1, by simpa [sepList_length hc₀ hrates L ν] using j.2⟩

private def sepEnc {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (L : ℕ) (ν : ℝ) (x : ℚ × ℕ × ℕ) : Option (Fin (sepSlots c₀ hc₀ hrates L ν).card) :=
  if h : x ∈ sepSlots c₀ hc₀ hrates L ν then
    some ⟨(sepList c₀ hc₀ hrates L ν).idxOf x, by
      have hmem : x ∈ sepList c₀ hc₀ hrates L ν := (Finset.mem_toList).2 h
      simpa [sepList_length hc₀ hrates L ν] using List.idxOf_lt_length_of_mem hmem⟩
  else none

private theorem sep_enc_dec {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (L : ℕ) (ν : ℝ) (j : Fin (sepSlots c₀ hc₀ hrates L ν).card) :
    sepEnc c₀ hc₀ hrates L ν (sepDec c₀ hc₀ hrates L ν j) = some j := by
  classical
  have hlt : j.1 < (sepList c₀ hc₀ hrates L ν).length := by
    simpa [sepList_length hc₀ hrates L ν] using j.2
  have hidx := List.get_idxOf (sepList_nodup hc₀ hrates L ν) ⟨j.1, hlt⟩
  have hmem : sepDec c₀ hc₀ hrates L ν j ∈ sepSlots c₀ hc₀ hrates L ν := by
    rw [sepDec]
    refine (Finset.mem_toList).mp ?_
    exact List.get_mem _ _
  rw [sepEnc, dif_pos hmem]
  apply congrArg some
  exact Fin.ext (by simpa [sepDec] using hidx)

private theorem sep_dec_enc {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (L : ℕ) (ν : ℝ) (x : ℚ × ℕ × ℕ) (j : Fin (sepSlots c₀ hc₀ hrates L ν).card)
    (h : sepEnc c₀ hc₀ hrates L ν x = some j) :
    sepDec c₀ hc₀ hrates L ν j = x := by
  classical
  unfold sepEnc at h
  by_cases hx : x ∈ sepSlots c₀ hc₀ hrates L ν
  · rw [dif_pos hx] at h
    have hlt : (sepList c₀ hc₀ hrates L ν).idxOf x < (sepList c₀ hc₀ hrates L ν).length :=
      List.idxOf_lt_length_of_mem ((Finset.mem_toList).2 hx)
    have hj : j.1 = (sepList c₀ hc₀ hrates L ν).idxOf x := by
      have hinj := Option.some_injective _ h
      exact (Fin.ext_iff.mp hinj).symm
    have hget := List.idxOf_get (l := sepList c₀ hc₀ hrates L ν) (a := x)
      (by simpa [sepList_length hc₀ hrates L ν] using hlt)
    simpa [sepDec, hj] using hget.symm
  · rw [dif_neg hx] at h
    cases h

private def sepRho {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν : ℝ) : ℝ :=
  if h : 0 ≤ ν then
    ((mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast).2.2 ν h).choose
  else 1

private theorem sepRho_pos {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν : ℝ) :
    0 < sepRho c₀ hc₀ hrates hfast ν := by
  by_cases h : 0 ≤ ν
  · simp only [sepRho, h, dite_true]
    exact (((mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast).2.2 ν h).choose_spec).choose_spec.1
  · simp [sepRho, h]

private theorem sep_toNat_le {z : ℤ} {n : ℕ} (h : z ≤ (n : ℤ)) : z.toNat ≤ n :=
  Int.toNat_le.mpr h

private theorem sep_lp_le_base {μb μj : MixedMonomial} {L : ℕ}
    (hL : sepNetL μb - (L : ℤ) ≤ sepNetL μj ∧ sepNetL μj ≤ sepNetL μb)
    (hH : sepNetH μb - (L : ℤ) ≤ sepNetH μj ∧ sepNetH μj ≤ sepNetH μb) :
    sepLp μj ≤ sepLp μb ∧ sepLp μb - (2 * (L : ℤ)) ≤ sepLp μj ∧
      sepNetH μb - (L : ℤ) ≤ sepNetH μj := by
  constructor
  · unfold sepLp; linarith
  constructor
  · unfold sepLp; linarith
  · exact hH.1

private theorem sep_isOpen_coefBox (S : MixedSpec) (rE rv rp : ℝ) :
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

private theorem sep_isOpen_slotRoom {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D} {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) (c₀ : ℝ) (Q : ℕ) (rA rI rP ρb θ : ℝ) (hθ : θ ≤ 1 / 2) :
    IsOpen {y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n |
      y.2 ∈ Y.ordinaryDomain ∧
      (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2 ∈
        mixedCoefficientBox S rA rI rP ∧
      ‖mixedSepThetaL Y Q y‖ < θ ∧ ‖mixedSepThetaH Y c₀ Q y‖ < θ ∧
      ‖mixedSepDelta Y c₀ Q y‖ < ρb ∧ ‖y.1 ⟨Q, by omega⟩‖ < ρb} := by
  have hO : IsOpen Y.ordinaryDomain := isOpen_mixedChartData_ordinaryDomain Y
  have hOs : IsOpen {y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n | y.2 ∈ Y.ordinaryDomain} :=
    hO.preimage continuous_snd
  have hsubB : ∀ j : Fin a, Y.ordinaryDomain ⊆ (Y.bounded j).domain := fun j w hw => by
    unfold MixedChartData.ordinaryDomain at hw
    exact Set.mem_iInter.1 hw.2 j
  have hsub0 : Y.ordinaryDomain ⊆ (Y.clock 0).domain := fun w hw => by
    unfold MixedChartData.ordinaryDomain at hw
    exact hw.1.1.2
  have hsub1 : Y.ordinaryDomain ⊆ (Y.clock 1).domain := fun w hw => by
    unfold MixedChartData.ordinaryDomain at hw
    exact hw.1.2
  have hV : ∀ j : Fin a, ContinuousOn (fun w : ComplexSpace n => (Y.bounded j).value w)
      Y.ordinaryDomain := fun j => ((Y.bounded j).analytic.continuousOn).mono (hsubB j)
  have hC0 : ContinuousOn (fun w : ComplexSpace n => (Y.clock 0).value w) Y.ordinaryDomain :=
    ((Y.clock 0).analytic.continuousOn).mono hsub0
  have hC1 : ContinuousOn (fun w : ComplexSpace n => (Y.clock 1).value w) Y.ordinaryDomain :=
    ((Y.clock 1).analytic.continuousOn).mono hsub1
  have hLay1 : ContinuousOn (fun w : ComplexSpace n =>
      mixedComplexLayout C (fun j => (Y.bounded j).value w)) Y.ordinaryDomain := by
    unfold mixedComplexLayout
    exact continuousOn_finsetSum _ fun j _ => (hV j).smul continuousOn_const
  have hLay : ContinuousOn (fun y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n =>
      (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2)
      {y | y.2 ∈ Y.ordinaryDomain} :=
    (continuous_snd.comp_continuousOn hLay1).comp continuous_snd.continuousOn (fun y hy => hy)
  have hClock0 : ContinuousOn (fun y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n =>
      (Y.clock 0).value y.2) {y | y.2 ∈ Y.ordinaryDomain} :=
    hC0.comp continuous_snd.continuousOn (fun y hy => hy)
  have hClock1 : ContinuousOn (fun y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n =>
      (Y.clock 1).value y.2) {y | y.2 ∈ Y.ordinaryDomain} :=
    hC1.comp continuous_snd.continuousOn (fun y hy => hy)
  have hThL : ContinuousOn (fun y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n =>
      mixedSepThetaL Y Q y) {y | y.2 ∈ Y.ordinaryDomain} := by
    unfold mixedSepThetaL
    refine ContinuousOn.add (continuousOn_finsetSum _ fun l _ => ?_) ?_
    · exact continuousOn_const.mul ((continuous_apply _).comp continuous_fst).continuousOn
    · exact hClock0.mul ((continuous_apply _).comp continuous_fst).continuousOn
  have hDet : ContinuousOn (fun y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n =>
      mixedSepDetuningOrdinary Y c₀ y.2) {y | y.2 ∈ Y.ordinaryDomain} := by
    unfold mixedSepDetuningOrdinary
    exact hClock1.sub (continuousOn_const.mul hClock0)
  have hThH : ContinuousOn (fun y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n =>
      mixedSepThetaH Y c₀ Q y) {y | y.2 ∈ Y.ordinaryDomain} := by
    unfold mixedSepThetaH
    refine ContinuousOn.add (continuousOn_finsetSum _ fun l _ => ?_) ?_
    · exact continuousOn_const.mul ((continuous_apply _).comp continuous_fst).continuousOn
    · exact hDet.mul ((continuous_apply _).comp continuous_fst).continuousOn
  let half : Set ((Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) :=
    {y | y.2 ∈ Y.ordinaryDomain ∧ ‖mixedSepThetaL Y Q y‖ < 1 / 2}
  have hHalf : IsOpen half :=
    hThL.norm.isOpen_inter_preimage hOs (isOpen_Iio (a := (1 / 2 : ℝ)))
  have hDen : ∀ y ∈ half, 1 + mixedSepThetaL Y Q y ≠ 0 := by
    intro y hy hz
    have hθeq : mixedSepThetaL Y Q y = -1 := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hz
    have hnorm : ‖mixedSepThetaL Y Q y‖ = 1 := by simp [hθeq]
    linarith [hy.2]
  have hDelta : ContinuousOn (fun y => mixedSepDelta Y c₀ Q y) half := by
    have hInv : ContinuousOn (fun y => (1 + mixedSepThetaL Y Q y)⁻¹) half :=
      (continuousOn_const.add (hThL.mono (fun y hy => hy.1))).inv₀ hDen
    have hSlot : ContinuousOn
        (fun y => y.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩) half :=
      ((continuous_apply _).comp continuous_fst).continuousOn
    have hOneH : ContinuousOn (fun y => 1 + mixedSepThetaH Y c₀ Q y) half :=
      continuousOn_const.add (hThH.mono (fun y hy => hy.1))
    have hfun : (fun y => mixedSepDelta Y c₀ Q y) =
        fun y => ((mixedDetuningLeadCoeff A c₀ : ℂ) * (mixedLeadCoeff A : ℂ)⁻¹) *
          y.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩ *
          (1 + mixedSepThetaH Y c₀ Q y) * (1 + mixedSepThetaL Y Q y)⁻¹ := by
      funext y
      unfold mixedSepDelta
      rw [div_eq_mul_inv, div_eq_mul_inv]
    rw [hfun]
    exact (((continuousOn_const.mul hSlot).mul hOneH).mul hInv)
  have hX1 : IsOpen {y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n | y.2 ∈ Y.ordinaryDomain ∧
      (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2 ∈
        mixedCoefficientBox S rA rI rP} :=
    hLay.isOpen_inter_preimage hOs (sep_isOpen_coefBox S rA rI rP)
  have hX2 : IsOpen {y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n |
      y.2 ∈ Y.ordinaryDomain ∧ ‖mixedSepThetaL Y Q y‖ < θ} :=
    hThL.norm.isOpen_inter_preimage hOs (isOpen_Iio (a := θ))
  have hX3 : IsOpen {y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n |
      y.2 ∈ Y.ordinaryDomain ∧ ‖mixedSepThetaH Y c₀ Q y‖ < θ} :=
    hThH.norm.isOpen_inter_preimage hOs (isOpen_Iio (a := θ))
  have hX4 : IsOpen {y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n |
      y ∈ half ∧ ‖mixedSepDelta Y c₀ Q y‖ < ρb} :=
    hDelta.norm.isOpen_inter_preimage hHalf (isOpen_Iio (a := ρb))
  have hX5 : IsOpen {y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n |
      y.2 ∈ Y.ordinaryDomain ∧ ‖y.1 ⟨Q, by omega⟩‖ < ρb} :=
    hOs.inter (isOpen_lt (continuous_norm.comp ((continuous_apply _).comp continuous_fst))
      continuous_const)
  convert ((hX1.inter hX2).inter (hX3.inter (hX4.inter hX5))) using 1
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hy, hbox, hL, hH, hd, hh⟩
    exact ⟨⟨⟨hy, hbox⟩, ⟨hy, hL⟩⟩,
      ⟨⟨hy, hH⟩, ⟨⟨⟨hy, lt_of_lt_of_le hL hθ⟩, hd⟩, ⟨hy, hh⟩⟩⟩⟩
  · rintro ⟨⟨⟨hy, hbox⟩, ⟨_, hL⟩⟩, ⟨⟨_, hH⟩, ⟨⟨⟨_, _⟩, hd⟩, ⟨_, hh⟩⟩⟩⟩
    exact ⟨hy, hbox, hL, hH, hd, hh⟩

private theorem sep_lp_expr (μ : MixedMonomial) :
    ((μ.clockPower 0 : ℤ) - μ.inversePower 0 + (μ.detuningPower : ℤ) - μ.inverseDetuningPower) =
      sepLp μ := by
  unfold sepLp sepNetL sepNetH
  ring

private theorem sep_ez_expr (μ : MixedMonomial) :
    ((μ.detuningPower : ℤ) - μ.inverseDetuningPower) = sepEz μ := by
  unfold sepEz sepNetH
  rfl

private theorem sep_enc_isSome {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (word : List (Fin a)) (ν : ℝ) (p : ℕ)
    (hcoeff : (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).coefficient p ≠ 0)
    (hcharge : ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 0 +
      c₀ * ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 1 = ν) :
    ∃ B : ℚ, (B : ℝ) =
        ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 1 ∧
      (sepEnc c₀ hc₀ hrates word.length ν
        (B,
          (((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).clockPower 0 : ℤ) -
            ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).inversePower 0 +
            ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).detuningPower -
            ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).inverseDetuningPower
              |>.toNat,
          (-((((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).detuningPower : ℤ) -
            ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).inverseDetuningPower)).toNat)).isSome := by
  classical
  let R0 := mixedSeparatedComplexRecipe S c₀
  let R := MixedComplexRecipe.jet C word R0
  let q := p / 11 ^ word.length
  let μ := R.monomial p
  let μ0 := R0.monomial q
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hcoeff
  obtain ⟨oL, hx⟩ := Function.ne_iff.mp hx
  obtain ⟨oW, hx⟩ := Function.ne_iff.mp hx
  have hnot : ¬ ∀ y aL aW, R0.coefficient q y aL aW = 0 := by
    intro hall
    exact hx (sep_jet_coeff_zero C word R0 hall x oL oW)
  rcases sep_base_coeff_dichotomy c₀ q with hall | ⟨i, hi⟩
  · exact (hnot hall).elim
  have hmon0 : μ0 = mixedSeparatedMonomial c₀ i := by
    simpa [μ0, R0, q, hi] using sep_recipe_monomial_of_index c₀ i
  obtain ⟨hL, hH, hr, _hs⟩ := sep_jet_net_bounds C word R0 p
  have hrate : μ.rate = μ0.rate := by simpa [μ, μ0, R, R0, q] using hr
  have hcharge0 : μ0.rate 0 + c₀ * μ0.rate 1 = ν := by
    rw [← hrate]
    simpa [μ, R] using hcharge
  have hAmaxL : word.length ≤ sepAMax S ν word.length := by
    unfold sepAMax
    omega
  cases i with
  | none =>
      have hfree := sep_free_powers (S := S) c₀
      rw [← hmon0] at hfree
      obtain ⟨hlp0, hez0, _hr0, hr1, _hc1, _hi1⟩ := hfree
      refine ⟨if S.damped then 1 else 0, ?_, ?_⟩
      · rw [hrate, hr1]
        split_ifs <;> norm_num
      · have ha0 : sepLp μ ≤ 0 := by
          have hle := (sep_lp_le_base (μb := μ0) (μj := μ) hL hH).1
          rw [hlp0] at hle
          exact hle
        have ha : (sepLp μ).toNat = 0 := by
          exact le_antisymm (sep_toNat_le ha0) (Nat.zero_le _)
        have hHlo : -(word.length : ℤ) ≤ sepNetH μ := by
          have hlo := hH.1
          rw [show sepNetH μ0 = sepEz μ0 from rfl, hez0] at hlo
          linarith
        have hτz : -sepNetH μ ≤ (sepAMax S ν word.length : ℤ) := by
          have hLcast : (word.length : ℤ) ≤ (sepAMax S ν word.length : ℤ) := by exact_mod_cast hAmaxL
          linarith
        have hτ : (-sepNetH μ).toNat ≤ sepAMax S ν word.length := sep_toNat_le hτz
        have hBmem : (if S.damped then (1 : ℚ) else 0) ∈ sepSlopes c₀ hc₀ hrates ν := by
          refine Finset.mem_union.mpr (Or.inr ?_)
          split_ifs <;> simp
        have htri : (if S.damped then (1 : ℚ) else 0, (sepLp μ).toNat, (-sepNetH μ).toNat) ∈
            sepSlots c₀ hc₀ hrates word.length ν :=
          sep_triple_mem hc₀ hrates word.length ν (if S.damped then (1 : ℚ) else 0)
            (sepLp μ).toNat (-sepNetH μ).toNat hBmem (by simpa [ha] using Nat.zero_le _) hτ
        have hmem :
            (if S.damped then (1 : ℚ) else 0,
              (((μ.clockPower 0 : ℤ) - μ.inversePower 0 + (μ.detuningPower : ℤ) -
                μ.inverseDetuningPower)).toNat,
              (-(((μ.detuningPower : ℤ) - μ.inverseDetuningPower))).toNat) ∈
              sepSlots c₀ hc₀ hrates word.length ν := by
          simpa [sep_lp_expr, sep_ez_expr, sepEz] using htri
        rw [sepEnc, dif_pos hmem]
        exact Option.isSome_some
  | some v =>
      obtain ⟨νi, B, l, e⟩ := v
      have hpow := sep_separated_powers c₀ νi B l e
      rw [← hmon0] at hpow
      obtain ⟨hnL, hnH, hlpb, hr0, hr1, _hslope, _hc1, _hi1⟩ := hpow
      have hνi : (νi : ℝ) = ν := by
        have hcalc : μ0.rate 0 + c₀ * μ0.rate 1 = (νi : ℝ) := by
          rw [hr0, hr1]
          ring
        exact hcalc.symm.trans hcharge0
      obtain ⟨T0, hT0⟩ := νi.property
      have hν0 : 0 ≤ (νi : ℝ) := mixedMainCharge_nonneg hrates hc₀.le T0 hT0
      have hν0' : 0 ≤ ν := by simpa [hνi] using hν0
      have hnefun : R0.coefficient q ≠ (0 : MixedCoefficientPoint S → ℂ → ℂ → ℂ) := by
        intro hz
        apply hnot
        intro y aL aW
        exact congr_fun (congr_fun (congr_fun hz y) aL) aW
      obtain ⟨y, hy⟩ := Function.ne_iff.mp hnefun
      obtain ⟨aL, hy⟩ := Function.ne_iff.mp hy
      obtain ⟨aW, hy⟩ := Function.ne_iff.mp hy
      have hsumne : mixedTreeSeparatedSum c₀ (νi : ℝ) B l e y ≠ 0 := by
        have hcoe := sep_recipe_coeff_of_index c₀ (some ⟨νi, B, l, e⟩) y aL aW
        rw [hi] at hcoe
        simpa [R0, q] using hcoe.symm.trans_ne hy
      obtain ⟨T, hTν, hl, he, hj⟩ :=
        sep_live_index_bounds c₀ νi B l e ⟨y, hsumne⟩
      have hcard : (mixedCollisionCluster T.cost c₀ (νi : ℝ)).card ≤
          ⌊2 * (νi : ℝ) / S.fastLower⌋₊ + 1 :=
        mixedCollisionCluster_card_le S.fastLower_positive T
          (fun g g' => mixedMainCost_pair_lower hrates hfast hc₀.le T g g')
      have hlA : l ≤ sepAMax S ν word.length := by
        have hlf : l ≤ ⌊2 * (νi : ℝ) / S.fastLower⌋₊ := by omega
        unfold sepAMax sepLevel
        rw [max_eq_left hν0', hνi.symm]
        exact hlf.trans (le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
      have hlpj : sepLp μ ≤ (l : ℤ) := by
        have hle := (sep_lp_le_base (μb := μ0) (μj := μ) hL hH).1
        simpa [hlpb] using hle
      have ha : (sepLp μ).toNat ≤ sepAMax S ν word.length := by
        have hle : sepLp μ ≤ (sepAMax S ν word.length : ℤ) := by
          have : (l : ℤ) ≤ (sepAMax S ν word.length : ℤ) := by exact_mod_cast hlA
          linarith
        exact sep_toNat_le hle
      have hτz : -sepNetH μ ≤ (sepAMax S ν word.length : ℤ) := by
        have hlo := hH.1
        rw [hnH] at hlo
        have hecard : -(mixedCollisionCluster T.cost c₀ (νi : ℝ)).card ≤ e := he
        have hcardz : ((mixedCollisionCluster T.cost c₀ (νi : ℝ)).card : ℤ) ≤
            (sepAMax S ν word.length : ℤ) - (word.length : ℤ) := by
          have hcardN : (mixedCollisionCluster T.cost c₀ (νi : ℝ)).card ≤
              ⌊2 * (νi : ℝ) / S.fastLower⌋₊ + 1 := hcard
          have : ⌊2 * (νi : ℝ) / S.fastLower⌋₊ + 1 + word.length = sepAMax S ν word.length := by
            unfold sepAMax sepLevel
            rw [show ν = (νi : ℝ) from hνi.symm, max_eq_left hν0]
          omega
        linarith
      have hτ : (-sepNetH μ).toNat ≤ sepAMax S ν word.length := sep_toNat_le hτz
      have hBslope : B ∈ sepSlopes c₀ hc₀ hrates ν := by
        obtain ⟨j, hjmem, hjB⟩ := hj
        have hmain : mixedMainCost T.cost c₀ j = (νi : ℝ) := by
          simpa [mixedCollisionCluster] using hjmem
        have hin : T.cost j ∈ sepCostSet (S := S) c₀ (sepLevel ν) := by
          refine ⟨T, j, rfl, ?_⟩
          rw [hmain, hνi, sepLevel]
          exact le_max_left _ _
        have hfin : T.cost j ∈ (sepCostSet_finite (S := S) hc₀ hrates (sepLevel ν)).toFinset :=
          (Set.Finite.mem_toFinset _).2 hin
        have himg : B ∈ (sepCostSet_finite (S := S) hc₀ hrates (sepLevel ν)).toFinset.image Prod.snd := by
          refine Finset.mem_image.mpr ⟨T.cost j, hfin, ?_⟩
          simpa [hjB]
        exact Finset.mem_union.mpr (Or.inl himg)
      have htri : (B, (sepLp μ).toNat, (-sepNetH μ).toNat) ∈
          sepSlots c₀ hc₀ hrates word.length ν :=
        sep_triple_mem hc₀ hrates word.length ν B (sepLp μ).toNat (-sepNetH μ).toNat hBslope ha hτ
      refine ⟨B, ?_, ?_⟩
      · rw [hrate, hr1]
      · have hmem : (B,
            (((μ.clockPower 0 : ℤ) - μ.inversePower 0 + (μ.detuningPower : ℤ) -
              μ.inverseDetuningPower)).toNat,
            (-(((μ.detuningPower : ℤ) - μ.inverseDetuningPower))).toNat) ∈
            sepSlots c₀ hc₀ hrates word.length ν := by
          simpa [sep_lp_expr, sep_ez_expr, sepEz] using htri
        rw [sepEnc, dif_pos hmem]
        exact Option.isSome_some

private theorem sep_fastMonomial_smul {n : ℕ} (lam : ℂ) (v : ComplexSpace n) (μ : Fin n → ℕ) :
    fastMonomial (lam • v) μ = lam ^ additiveFastDegree μ * fastMonomial v μ := by
  unfold fastMonomial additiveFastDegree
  calc
    _ = ∏ i : Fin n, (lam ^ μ i) * (v i ^ μ i) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    _ = (∏ i : Fin n, lam ^ μ i) * ∏ i : Fin n, v i ^ μ i := by
      rw [Finset.prod_mul_distrib]
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum]

private theorem sep_weight_scale (T : OrderedMixedTree S) (lam : ℂ) (x : MixedCoefficientPoint S) :
    T.weight (lam • x.1, lam • x.2.1, x.2.2.1, x.2.2.2) =
      lam ^ (∑ p, additiveFastDegree (T.index p)) * T.weight x := by
  classical
  change x.2.2.1 ^ T.inputCount *
      (∏ p : Fin T.eventCount,
        mixedEventCoefficient S (T.index p) (T.children p).length
            (lam • x.1, lam • x.2.1, x.2.2.1, x.2.2.2) *
          fastMonomial (Fin.append (lam • x.1) (lam • x.2.1)) (T.index p)) =
    lam ^ (∑ p : Fin T.eventCount, additiveFastDegree (T.index p)) *
      (x.2.2.1 ^ T.inputCount *
        (∏ p : Fin T.eventCount,
          mixedEventCoefficient S (T.index p) (T.children p).length x *
            fastMonomial (Fin.append x.1 x.2.1) (T.index p)))
  have happend : Fin.append (lam • x.1) (lam • x.2.1) = lam • Fin.append x.1 x.2.1 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul]
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul]
  have hcoeff (p : Fin T.eventCount) :
      mixedEventCoefficient S (T.index p) (T.children p).length
          (lam • x.1, lam • x.2.1, x.2.2.1, x.2.2.2) =
        mixedEventCoefficient S (T.index p) (T.children p).length x := rfl
  have hprod :
      (∏ p : Fin T.eventCount,
        mixedEventCoefficient S (T.index p) (T.children p).length x *
          (lam ^ additiveFastDegree (T.index p) *
            fastMonomial (Fin.append x.1 x.2.1) (T.index p))) =
        lam ^ (∑ p : Fin T.eventCount, additiveFastDegree (T.index p)) *
          ∏ p : Fin T.eventCount,
            mixedEventCoefficient S (T.index p) (T.children p).length x *
              fastMonomial (Fin.append x.1 x.2.1) (T.index p) := by
    calc
      _ = ∏ p : Fin T.eventCount,
            (lam ^ additiveFastDegree (T.index p)) *
              (mixedEventCoefficient S (T.index p) (T.children p).length x *
                fastMonomial (Fin.append x.1 x.2.1) (T.index p)) := by
        apply Finset.prod_congr rfl
        intro p hp
        ring
      _ = (∏ p : Fin T.eventCount, lam ^ additiveFastDegree (T.index p)) *
            ∏ p : Fin T.eventCount,
              mixedEventCoefficient S (T.index p) (T.children p).length x *
                fastMonomial (Fin.append x.1 x.2.1) (T.index p) := by
        rw [Finset.prod_mul_distrib]
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum]
  calc
    _ = x.2.2.1 ^ T.inputCount *
          (∏ p : Fin T.eventCount,
            mixedEventCoefficient S (T.index p) (T.children p).length x *
              (lam ^ additiveFastDegree (T.index p) *
                fastMonomial (Fin.append x.1 x.2.1) (T.index p))) := by
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      rw [hcoeff p, happend, sep_fastMonomial_smul]
    _ = x.2.2.1 ^ T.inputCount *
          (lam ^ (∑ p : Fin T.eventCount, additiveFastDegree (T.index p)) *
            ∏ p : Fin T.eventCount,
              mixedEventCoefficient S (T.index p) (T.children p).length x *
                fastMonomial (Fin.append x.1 x.2.1) (T.index p)) := by
      rw [hprod]
    _ = lam ^ (∑ p : Fin T.eventCount, additiveFastDegree (T.index p)) *
          (x.2.2.1 ^ T.inputCount *
            (∏ p : Fin T.eventCount,
              mixedEventCoefficient S (T.index p) (T.children p).length x *
                fastMonomial (Fin.append x.1 x.2.1) (T.index p))) := by
      ring

private theorem sep_eventCount_le_fastDegree (T : OrderedMixedTree S) :
    T.eventCount ≤ ∑ p, additiveFastDegree (T.index p) := by
  calc
    T.eventCount = ∑ _p : Fin T.eventCount, 1 := by simp
    _ ≤ ∑ p : Fin T.eventCount, additiveFastDegree (T.index p) := by
      apply Finset.sum_le_sum
      intro p hp
      rcases T.fast_event p with ⟨j, hj, hpos⟩ | ⟨j, hj, hpos⟩
      · have hle : T.index p (Fin.castAdd S.right.count j) ≤ additiveFastDegree (T.index p) := by
          unfold additiveFastDegree
          exact Finset.single_le_sum (fun i hi => Nat.zero_le _) (Finset.mem_univ _)
        omega
      · have hle : T.index p (Fin.natAdd S.left.count j) ≤ additiveFastDegree (T.index p) := by
          unfold additiveFastDegree
          exact Finset.single_le_sum (fun i hi => Nat.zero_le _) (Finset.mem_univ _)
        omega

private theorem sep_two_tree_le_G32 (G : MixedTreeCoefficients S) :
    2 * (mixedTreeSize G).amplitude ≤ G.amplitude / 32 ∧
    2 * (mixedTreeSize G).inputRadius ≤ G.inputRadius / 32 ∧
    2 * (mixedTreeSize G).parameterRadius ≤ G.parameterRadius / 32 := by
  have hK : (1 : ℝ) ≤ mixedContourBase (mixedRoomData S) := one_le_mixedContourBase _
  have hden : 0 < mixedContourBase (mixedRoomData S) := by positivity
  have h32 : (32 : ℝ) ≤ 32 * mixedContourBase (mixedRoomData S) := by nlinarith
  have hdiv (a : ℝ) (ha : 0 ≤ a) :
      a / (32 * mixedContourBase (mixedRoomData S)) ≤ a / 32 :=
    div_le_div_of_nonneg_left ha (by norm_num) h32
  have hmul (a : ℝ) :
      2 * (mixedRoomFraction (mixedRoomData S) * a) =
        a / (32 * mixedContourBase (mixedRoomData S)) := by
    unfold mixedRoomFraction
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [show (mixedTreeSize G).amplitude = mixedRoomFraction (mixedRoomData S) * G.amplitude from rfl,
      hmul G.amplitude]
    exact hdiv _ G.amplitude_positive.le
  · rw [show (mixedTreeSize G).inputRadius =
        mixedRoomFraction (mixedRoomData S) * G.inputRadius from rfl, hmul G.inputRadius]
    exact hdiv _ G.input_positive.le
  · rw [show (mixedTreeSize G).parameterRadius =
        mixedRoomFraction (mixedRoomData S) * G.parameterRadius from rfl, hmul G.parameterRadius]
    exact hdiv _ G.parameter_positive.le

private theorem sep_box_mono {aE aI aP bE bI bP : ℝ}
    (hE : aE ≤ bE) (hI : aI ≤ bI) (hP : aP ≤ bP) :
    mixedCoefficientBox S aE aI aP ⊆ mixedCoefficientBox S bE bI bP := by
  rintro x ⟨h1, h2, h3, h4⟩
  exact ⟨lt_of_lt_of_le h1 hE, lt_of_lt_of_le h2 hE, lt_of_lt_of_le h3 hI, lt_of_lt_of_le h4 hP⟩

private theorem sep_wideBox_subset_G (G : MixedTreeCoefficients S) :
    mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
        (2 * (mixedTreeSize G).parameterRadius) ⊆
      mixedCoefficientBox S (G.amplitude / 32) (G.inputRadius / 32) (G.parameterRadius / 32) := by
  obtain ⟨hE, hI, hP⟩ := sep_two_tree_le_G32 (S := S) G
  exact sep_box_mono hE hI hP

private def sepK1 {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν : ℝ) : ℝ :=
  if h : 0 ≤ ν then
    (((mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast).2.2 ν h).choose_spec).choose
  else 0

private theorem sep_weight_small (G : MixedTreeCoefficients S) (T : OrderedMixedTree S)
    (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (3 * (mixedTreeSize G).amplitude)
      (3 * (mixedTreeSize G).inputRadius) (3 * (mixedTreeSize G).parameterRadius)) :
    ‖T.weight x‖ ≤ G.majorant T / (64 * mixedContourBase (mixedRoomData S)) ^ T.eventCount := by
  let Kc : ℝ := mixedContourBase (mixedRoomData S)
  let lam : ℂ := (64 * Kc : ℝ)
  have hK : 1 ≤ Kc := one_le_mixedContourBase _
  have hKc : 0 < Kc := by positivity
  have hlam : ‖lam‖ = 64 * Kc := by
    simp only [lam, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 64 * Kc)]
  let xs : MixedCoefficientPoint S := (lam • x.1, lam • x.2.1, x.2.2.1, x.2.2.2)
  have hxs : xs ∈ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius) := by
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
    have hamp : ‖lam • x.1‖ < 4 * G.amplitude := by
      rw [norm_smul, hlam]
      have htree : (mixedTreeSize G).amplitude = mixedRoomFraction (mixedRoomData S) * G.amplitude := rfl
      have hfr : mixedRoomFraction (mixedRoomData S) = 1 / (64 * Kc) := rfl
      have hx1' : ‖x.1‖ < 3 * (1 / (64 * Kc) * G.amplitude) := by simpa [htree, hfr] using hx1
      have hpos : 0 < 64 * Kc := by positivity
      calc (64 * Kc) * ‖x.1‖
          < (64 * Kc) * (3 * (1 / (64 * Kc) * G.amplitude)) := by
            gcongr
          _ = 3 * G.amplitude := by field_simp
          _ ≤ 4 * G.amplitude := by nlinarith [G.amplitude_positive]
    have hamp2 : ‖lam • x.2.1‖ < 4 * G.amplitude := by
      rw [norm_smul, hlam]
      have htree : (mixedTreeSize G).amplitude = mixedRoomFraction (mixedRoomData S) * G.amplitude := rfl
      have hfr : mixedRoomFraction (mixedRoomData S) = 1 / (64 * Kc) := rfl
      have hx2' : ‖x.2.1‖ < 3 * (1 / (64 * Kc) * G.amplitude) := by simpa [htree, hfr] using hx2
      calc (64 * Kc) * ‖x.2.1‖
          < (64 * Kc) * (3 * (1 / (64 * Kc) * G.amplitude)) := by gcongr
          _ = 3 * G.amplitude := by field_simp
          _ ≤ 4 * G.amplitude := by nlinarith [G.amplitude_positive]
    have hin : ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < 4 * G.inputRadius := by
      have htree : (mixedTreeSize G).inputRadius =
          mixedRoomFraction (mixedRoomData S) * G.inputRadius := rfl
      have hfr : mixedRoomFraction (mixedRoomData S) = 1 / (64 * Kc) := rfl
      have hx3' : ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < 3 * (1 / (64 * Kc) * G.inputRadius) := by
        simpa [htree, hfr] using hx3
      have h3 : 3 * (1 / (64 * Kc) * G.inputRadius) ≤ 4 * G.inputRadius := by
        have hpos : 0 < 64 * Kc := by positivity
        have hG : 0 < G.inputRadius := G.input_positive
        calc 3 * (1 / (64 * Kc) * G.inputRadius) = 3 * G.inputRadius / (64 * Kc) := by ring
          _ ≤ 3 * G.inputRadius := by
            apply div_le_self (by nlinarith) (by nlinarith)
          _ ≤ 4 * G.inputRadius := by nlinarith
      exact lt_of_lt_of_le hx3' h3
    have hp : ‖x.2.2.2 - complexify S.parameterCenter‖ < 4 * G.parameterRadius := by
      have htree : (mixedTreeSize G).parameterRadius =
          mixedRoomFraction (mixedRoomData S) * G.parameterRadius := rfl
      have hfr : mixedRoomFraction (mixedRoomData S) = 1 / (64 * Kc) := rfl
      have hx4' : ‖x.2.2.2 - complexify S.parameterCenter‖ <
          3 * (1 / (64 * Kc) * G.parameterRadius) := by simpa [htree, hfr] using hx4
      have h3 : 3 * (1 / (64 * Kc) * G.parameterRadius) ≤ 4 * G.parameterRadius := by
        have hpos : 0 < 64 * Kc := by positivity
        have hG : 0 < G.parameterRadius := G.parameter_positive
        calc 3 * (1 / (64 * Kc) * G.parameterRadius) = 3 * G.parameterRadius / (64 * Kc) := by ring
          _ ≤ 3 * G.parameterRadius := by
            apply div_le_self (by nlinarith) (by nlinarith)
          _ ≤ 4 * G.parameterRadius := by nlinarith
      exact lt_of_lt_of_le hx4' h3
    exact ⟨hamp, hamp2, hin, hp⟩
  have hdeg : T.eventCount ≤ ∑ p, additiveFastDegree (T.index p) := sep_eventCount_le_fastDegree T
  have hpow : ‖lam ^ (∑ p, additiveFastDegree (T.index p))‖ =
      (64 * Kc) ^ (∑ p, additiveFastDegree (T.index p)) := by
    rw [norm_pow, hlam]
  have hscale := sep_weight_scale T lam x
  have hne : lam ^ (∑ p, additiveFastDegree (T.index p)) ≠ 0 := by
    exact pow_ne_zero _ (by simp [lam, hKc.ne'])
  have hw : ‖T.weight x‖ =
      ‖T.weight xs‖ / ‖lam ^ (∑ p, additiveFastDegree (T.index p))‖ := by
    have hmul : T.weight xs = lam ^ (∑ p, additiveFastDegree (T.index p)) * T.weight x := hscale
    have hinv : T.weight x =
        (lam ^ (∑ p, additiveFastDegree (T.index p)))⁻¹ * T.weight xs := by
      rw [hmul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [hinv, norm_mul, norm_inv]
    ring
  have hmaj : ‖T.weight xs‖ * (1 + 4 / S.fastLower) ^ T.eventCount ≤ G.majorant T :=
    G.majorizes T xs hxs
  have hdrop : ‖T.weight xs‖ ≤ G.majorant T := by
    have hfac : (1 : ℝ) ≤ (1 + 4 / S.fastLower) ^ T.eventCount := one_le_pow₀ (by
      have := S.fastLower_positive
      have : 0 ≤ 4 / S.fastLower := by positivity
      linarith)
    have hnn : 0 ≤ ‖T.weight xs‖ := norm_nonneg _
    nlinarith
  have hden : (64 * Kc) ^ T.eventCount ≤ (64 * Kc) ^ (∑ p, additiveFastDegree (T.index p)) :=
    pow_le_pow_right₀ (by nlinarith) hdeg
  have heq : ‖T.weight x‖ * (64 * Kc) ^ (∑ p, additiveFastDegree (T.index p)) = ‖T.weight xs‖ := by
    rw [hw, hpow, div_mul_cancel₀ _ (by positivity)]
  rw [le_div_iff₀ (by positivity)]
  calc ‖T.weight x‖ * (64 * Kc) ^ T.eventCount
      ≤ ‖T.weight x‖ * (64 * Kc) ^ (∑ p, additiveFastDegree (T.index p)) :=
        mul_le_mul_of_nonneg_left hden (norm_nonneg _)
    _ = ‖T.weight xs‖ := heq
    _ ≤ G.majorant T := hdrop

private theorem sep_sum_bound (G : MixedTreeCoefficients S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    {ν : ℝ} (hν : 0 ≤ ν) (B : ℚ) (l : ℕ) (e : ℤ) (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (3 * (mixedTreeSize G).amplitude)
      (3 * (mixedTreeSize G).inputRadius) (3 * (mixedTreeSize G).parameterRadius)) :
    ‖mixedTreeSeparatedSum c₀ ν B l e x‖ ≤
      (sepK1 c₀ hc₀ hrates hfast ν * mixedContourBase (mixedRoomData S) *
        ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)) /
        sepRho c₀ hc₀ hrates hfast ν ^ e.toNat := by
  let Kc : ℝ := mixedContourBase (mixedRoomData S)
  let ρ : ℝ := sepRho c₀ hc₀ hrates hfast ν
  let K₁ : ℝ := sepK1 c₀ hc₀ hrates hfast ν
  have hρ : 0 < ρ := sepRho_pos c₀ hc₀ hrates hfast ν
  have hspec :=
    ((mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast).2.2 ν hν).choose_spec.choose_spec
  have hρeq : ρ =
      ((mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast).2.2 ν hν).choose := by
    simp [ρ, sepRho, hν]
  have hK1eq : K₁ =
      (((mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast).2.2 ν hν).choose_spec).choose := by
    simp [K₁, sepK1, hν]
  have hK1 : 0 ≤ K₁ := by
    rw [hK1eq]
    exact hspec.2.1
  have hcoef : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ →
      ‖mixedSeparatedCoefficient T.cost c₀ ν B l e‖ ≤
        K₁ * (Kc ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) / ρ ^ e.toNat := by
    intro T hT
    have hbd := hspec.2.2 T hT B l e
    simpa [hρeq, hK1eq, Kc] using hbd
  have hterm : ∀ T : OrderedMixedTree S,
      ‖if ν ∈ mixedMainCharges T.cost c₀ then
          T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e else 0‖ ≤
        (K₁ * Kc / ρ ^ e.toNat) * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
    intro T
    by_cases hT : ν ∈ mixedMainCharges T.cost c₀
    · rw [if_pos hT, norm_mul]
      have hw := sep_weight_small G T x hx
      have hc := hcoef T hT
      have hKbase : 1 ≤ Kc := one_le_mixedContourBase _
      have hfac : (0 : ℝ) < (T.eventCount.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hmaj := G.majorant_nonnegative T
      calc ‖T.weight x‖ * ‖mixedSeparatedCoefficient T.cost c₀ ν B l e‖
          ≤ (G.majorant T / (64 * Kc) ^ T.eventCount) *
              (K₁ * (Kc ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) / ρ ^ e.toNat) :=
            mul_le_mul hw hc (norm_nonneg _) (by positivity)
        _ = K₁ * Kc / ρ ^ e.toNat * (G.majorant T / (T.eventCount.factorial : ℝ)) *
              (Kc / (64 * Kc)) ^ T.eventCount := by
            rw [div_pow]
            field_simp
            ring
        _ ≤ K₁ * Kc / ρ ^ e.toNat * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
            have hle : (Kc / (64 * Kc)) ^ T.eventCount ≤ 1 :=
              pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith)
            have hnn :
                0 ≤ K₁ * Kc / ρ ^ e.toNat * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
              positivity
            nlinarith
    · rw [if_neg hT, norm_zero]
      exact mul_nonneg
        (div_nonneg (mul_nonneg hK1 (le_trans zero_le_one (one_le_mixedContourBase _)))
          (pow_nonneg hρ.le _))
        (div_nonneg (G.majorant_nonnegative T) (by exact_mod_cast (Nat.factorial_pos _).le))
  have hright : Summable (fun T : OrderedMixedTree S =>
      (K₁ * Kc / ρ ^ e.toNat) * (G.majorant T / (T.eventCount.factorial : ℝ))) :=
    G.summable.mul_left _
  have hleft : Summable (fun T : OrderedMixedTree S =>
      ‖if ν ∈ mixedMainCharges T.cost c₀ then
          T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e else 0‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hright
  have hfun : mixedTreeSeparatedSum c₀ ν B l e x =
      ∑' T : OrderedMixedTree S, if ν ∈ mixedMainCharges T.cost c₀ then
        T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e else 0 := by
    simp [mixedTreeSeparatedSum]
  rw [hfun]
  refine le_trans (norm_tsum_le_tsum_norm hleft) ?_
  refine le_trans (Summable.tsum_le_tsum hterm hleft hright) ?_
  rw [tsum_mul_left]
  apply le_of_eq
  simp only [div_eq_mul_inv]
  dsimp only [Kc, ρ, K₁]
  ac_rfl

private def sepTreeR (G : MixedTreeCoefficients S) : ℝ :=
  min (mixedTreeSize G).amplitude
    (min (mixedTreeSize G).inputRadius (mixedTreeSize G).parameterRadius)

private theorem sepTreeR_pos (G : MixedTreeCoefficients S) : 0 < sepTreeR G := by
  have hfr : 0 < mixedRoomFraction (mixedRoomData S) := by
    unfold mixedRoomFraction
    have : 0 < mixedContourBase (mixedRoomData S) := by
      linarith [one_le_mixedContourBase (mixedRoomData S)]
    positivity
  have ha : 0 < (mixedTreeSize G).amplitude := by
    have : (mixedTreeSize G).amplitude = mixedRoomFraction (mixedRoomData S) * G.amplitude := rfl
    rw [this]
    exact mul_pos hfr G.amplitude_positive
  have hi : 0 < (mixedTreeSize G).inputRadius := by
    have : (mixedTreeSize G).inputRadius = mixedRoomFraction (mixedRoomData S) * G.inputRadius := rfl
    rw [this]
    exact mul_pos hfr G.input_positive
  have hp : 0 < (mixedTreeSize G).parameterRadius := by
    have : (mixedTreeSize G).parameterRadius =
        mixedRoomFraction (mixedRoomData S) * G.parameterRadius := rfl
    rw [this]
    exact mul_pos hfr G.parameter_positive
  exact lt_min ha (lt_min hi hp)

private theorem sepTreeR_le_amp (G : MixedTreeCoefficients S) :
    sepTreeR G ≤ (mixedTreeSize G).amplitude := min_le_left _ _

private theorem sepTreeR_le_input (G : MixedTreeCoefficients S) :
    sepTreeR G ≤ (mixedTreeSize G).inputRadius :=
  le_trans (min_le_right _ _) (min_le_left _ _)

private theorem sepTreeR_le_param (G : MixedTreeCoefficients S) :
    sepTreeR G ≤ (mixedTreeSize G).parameterRadius :=
  le_trans (min_le_right _ _) (min_le_right _ _)

/-- Coefficient box of radii `(2 + t)` times the tree radii. `t = 0` is the wide room and `t = 1` is the
three-times box used for the weight bound. -/
private def sepScaledBox (G : MixedTreeCoefficients S) (t : ℝ) : Set (MixedCoefficientPoint S) :=
  mixedCoefficientBox S ((2 + t) * (mixedTreeSize G).amplitude)
    ((2 + t) * (mixedTreeSize G).inputRadius) ((2 + t) * (mixedTreeSize G).parameterRadius)

private theorem sep_closedBall_subset_scaled (G : MixedTreeCoefficients S) {t s : ℝ}
    (hts : t ≤ s) (x y : MixedCoefficientPoint S) (hx : x ∈ sepScaledBox G t)
    (hy : ‖y - x‖ ≤ (s - t) * sepTreeR G) : y ∈ sepScaledBox G s := by
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  have hnn : 0 ≤ s - t := sub_nonneg.mpr hts
  have hrA : (s - t) * sepTreeR G ≤ (s - t) * (mixedTreeSize G).amplitude :=
    mul_le_mul_of_nonneg_left (sepTreeR_le_amp G) hnn
  have hrI : (s - t) * sepTreeR G ≤ (s - t) * (mixedTreeSize G).inputRadius :=
    mul_le_mul_of_nonneg_left (sepTreeR_le_input G) hnn
  have hrP : (s - t) * sepTreeR G ≤ (s - t) * (mixedTreeSize G).parameterRadius :=
    mul_le_mul_of_nonneg_left (sepTreeR_le_param G) hnn
  have hgapA : (2 + t) * (mixedTreeSize G).amplitude + (s - t) * sepTreeR G ≤
      (2 + s) * (mixedTreeSize G).amplitude := by linarith
  have hgapI : (2 + t) * (mixedTreeSize G).inputRadius + (s - t) * sepTreeR G ≤
      (2 + s) * (mixedTreeSize G).inputRadius := by linarith
  have hgapP : (2 + t) * (mixedTreeSize G).parameterRadius + (s - t) * sepTreeR G ≤
      (2 + s) * (mixedTreeSize G).parameterRadius := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcomp : ‖y.1‖ ≤ ‖x.1‖ + ‖y - x‖ := by
      calc ‖y.1‖ = ‖x.1 + (y.1 - x.1)‖ := by
            congr 1
            exact (add_sub_cancel x.1 y.1).symm
        _ ≤ ‖x.1‖ + ‖y.1 - x.1‖ := norm_add_le _ _
        _ = ‖x.1‖ + ‖(y - x).1‖ := rfl
        _ ≤ ‖x.1‖ + ‖y - x‖ := by gcongr; exact norm_fst_le _
    exact lt_of_le_of_lt hcomp (lt_of_lt_of_le (add_lt_add_of_lt_of_le hx1 hy) hgapA)
  · have hcomp : ‖y.2.1‖ ≤ ‖x.2.1‖ + ‖y - x‖ := by
      calc ‖y.2.1‖ = ‖x.2.1 + (y.2.1 - x.2.1)‖ := by
            congr 1
            exact (add_sub_cancel x.2.1 y.2.1).symm
        _ ≤ ‖x.2.1‖ + ‖y.2.1 - x.2.1‖ := norm_add_le _ _
        _ = ‖x.2.1‖ + ‖(y - x).2.1‖ := rfl
        _ ≤ ‖x.2.1‖ + ‖(y - x).2‖ := by gcongr; exact norm_fst_le _
        _ ≤ ‖x.2.1‖ + ‖y - x‖ := by gcongr; exact norm_snd_le _
    exact lt_of_le_of_lt hcomp (lt_of_lt_of_le (add_lt_add_of_lt_of_le hx2 hy) hgapA)
  · have hcomp : ‖y.2.2.1 - (S.stateCenter : ℂ)‖ ≤
        ‖x.2.2.1 - (S.stateCenter : ℂ)‖ + ‖y - x‖ := by
      have hsum : y.2.2.1 - (S.stateCenter : ℂ) =
          (x.2.2.1 - (S.stateCenter : ℂ)) + (y.2.2.1 - x.2.2.1) := by ring
      have hproj : y.2.2.1 - x.2.2.1 = (y - x).2.2.1 := rfl
      calc ‖y.2.2.1 - (S.stateCenter : ℂ)‖
          = ‖(x.2.2.1 - (S.stateCenter : ℂ)) + (y - x).2.2.1‖ := by rw [hsum, hproj]
        _ ≤ ‖x.2.2.1 - (S.stateCenter : ℂ)‖ + ‖(y - x).2.2.1‖ := norm_add_le _ _
        _ ≤ ‖x.2.2.1 - (S.stateCenter : ℂ)‖ + ‖(y - x).2.2‖ := by
            gcongr; exact norm_fst_le _
        _ ≤ ‖x.2.2.1 - (S.stateCenter : ℂ)‖ + ‖(y - x).2‖ := by
            gcongr; exact norm_snd_le _
        _ ≤ ‖x.2.2.1 - (S.stateCenter : ℂ)‖ + ‖y - x‖ := by
            gcongr; exact norm_snd_le _
    exact lt_of_le_of_lt hcomp (lt_of_lt_of_le (add_lt_add_of_lt_of_le hx3 hy) hgapI)
  · have hcomp : ‖y.2.2.2 - complexify S.parameterCenter‖ ≤
        ‖x.2.2.2 - complexify S.parameterCenter‖ + ‖y - x‖ := by
      have hsum : y.2.2.2 - complexify S.parameterCenter =
          (x.2.2.2 - complexify S.parameterCenter) + (y.2.2.2 - x.2.2.2) := by
        ext i
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      have hproj : y.2.2.2 - x.2.2.2 = (y - x).2.2.2 := rfl
      calc ‖y.2.2.2 - complexify S.parameterCenter‖
          = ‖(x.2.2.2 - complexify S.parameterCenter) + (y - x).2.2.2‖ := by rw [hsum, hproj]
        _ ≤ ‖x.2.2.2 - complexify S.parameterCenter‖ + ‖(y - x).2.2.2‖ := norm_add_le _ _
        _ ≤ ‖x.2.2.2 - complexify S.parameterCenter‖ + ‖(y - x).2.2‖ := by
            gcongr; exact norm_snd_le _
        _ ≤ ‖x.2.2.2 - complexify S.parameterCenter‖ + ‖(y - x).2‖ := by
            gcongr; exact norm_snd_le _
        _ ≤ ‖x.2.2.2 - complexify S.parameterCenter‖ + ‖y - x‖ := by
            gcongr; exact norm_snd_le _
    exact lt_of_le_of_lt hcomp (lt_of_lt_of_le (add_lt_add_of_lt_of_le hx4 hy) hgapP)

private theorem sep_scaled_one_three (G : MixedTreeCoefficients S) (x : MixedCoefficientPoint S)
    (hx : x ∈ sepScaledBox G 1) :
    x ∈ mixedCoefficientBox S (3 * (mixedTreeSize G).amplitude)
      (3 * (mixedTreeSize G).inputRadius) (3 * (mixedTreeSize G).parameterRadius) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [show (2 + 1) * (mixedTreeSize G).amplitude = 3 * (mixedTreeSize G).amplitude from by ring]
      using h1
  · simpa [show (2 + 1) * (mixedTreeSize G).amplitude = 3 * (mixedTreeSize G).amplitude from by ring]
      using h2
  · simpa [show (2 + 1) * (mixedTreeSize G).inputRadius = 3 * (mixedTreeSize G).inputRadius from by ring]
      using h3
  · simpa [show (2 + 1) * (mixedTreeSize G).parameterRadius =
        3 * (mixedTreeSize G).parameterRadius from by ring] using h4

/-- Cauchy estimate along a complex direction: a function holomorphic on the closed ball of radius `R`
about `z`, bounded by `M` on its sphere, has directional derivative at most `M ‖v‖ / R`. -/
private theorem sep_norm_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {z v : E} {R M : ℝ} (hR : 0 < R) (hv : v ≠ 0)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z R))
    (hM : ∀ w ∈ Metric.sphere z R, ‖f w‖ ≤ M) :
    ‖fderiv ℂ f z v‖ ≤ M * ‖v‖ / R := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set r : ℝ := R / ‖v‖ with hr
  let l : ℂ → E := fun t => z + t • v
  have hl : ∀ t : ℂ, ‖t‖ ≤ r → l t ∈ Metric.closedBall z R := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖v‖ ≤ r * ‖v‖ := mul_le_mul_of_nonneg_right ht hvpos.le
      _ = R := by rw [hr]; field_simp
  have hlin : HasDerivAt l v 0 := by
    have h1 : HasDerivAt (fun t : ℂ => t • v) ((1 : ℂ) • v) 0 :=
      (hasDerivAt_id (0 : ℂ)).smul_const v
    simpa [l] using h1.const_add z
  have hfz : DifferentiableAt ℂ f z :=
    hf.differentiableAt (Metric.closedBall_mem_nhds z hR)
  have hfz' : HasFDerivAt f (fderiv ℂ f z) (l 0) := by
    simpa [l] using hfz.hasFDerivAt
  have hcomp : HasDerivAt (f ∘ l) (fderiv ℂ f z v) 0 := hfz'.comp_hasDerivAt (0 : ℂ) hlin
  have hgdiff : DifferentiableOn ℂ (f ∘ l) (Metric.ball (0 : ℂ) r) := by
    intro t ht
    have ht' : ‖t‖ ≤ r := by
      rw [Metric.mem_ball, dist_zero_right] at ht
      exact ht.le
    have hmem : l t ∈ Metric.closedBall z R := hl t ht'
    have hlt : DifferentiableAt ℂ l t := by
      simp only [l]
      fun_prop
    exact (hf (l t) hmem).comp t hlt.differentiableWithinAt
      (fun s hs => hl s (by
        rw [Metric.mem_ball, dist_zero_right] at hs
        exact hs.le))
  have hcont : ContinuousOn (f ∘ l) (Metric.closedBall (0 : ℂ) r) := by
    intro t ht
    have ht' : ‖t‖ ≤ r := by
      rw [Metric.mem_closedBall, dist_zero_right] at ht
      exact ht
    have hmem : l t ∈ Metric.closedBall z R := hl t ht'
    have hlt : ContinuousAt l t := by
      simp only [l]
      fun_prop
    exact ((hf (l t) hmem).continuousWithinAt).comp hlt.continuousWithinAt
      (fun s hs => hl s (by
        rw [Metric.mem_closedBall, dist_zero_right] at hs
        exact hs))
  have hd : DiffContOnCl ℂ (f ∘ l) (Metric.ball (0 : ℂ) r) :=
    ⟨hgdiff, hcont.mono Metric.closure_ball_subset_closedBall⟩
  have hC : ∀ t ∈ Metric.sphere (0 : ℂ) r, ‖(f ∘ l) t‖ ≤ M := by
    intro t ht
    have hnorm : ‖t‖ = r := by rwa [Metric.mem_sphere, dist_zero_right] at ht
    have hsph : l t ∈ Metric.sphere z R := by
      rw [Metric.mem_sphere, dist_eq_norm]
      simp only [l, add_sub_cancel_left, norm_smul]
      rw [hnorm, hr]
      field_simp
    exact hM (l t) hsph
  have hrpos : 0 < r := div_pos hR hvpos
  have key := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hrpos hd hC
  rw [hcomp.deriv] at key
  calc ‖fderiv ℂ f z v‖ ≤ M / r := key
    _ = M * ‖v‖ / R := by rw [hr]; field_simp

private def sepMono (μ : MixedMonomial) : ℝ :=
  1 + |μ.rate 0| + |μ.rate 1| + |μ.slope| + (μ.clockPower 0 : ℝ) + (μ.clockPower 1 : ℝ) +
    (μ.inversePower 0 : ℝ) + (μ.inversePower 1 : ℝ) + (μ.detuningPower : ℝ) +
    (μ.inverseDetuningPower : ℝ)

private theorem sep_shift_mono (μ : MixedMonomial) (k : ℕ) :
    sepMono (mixedMonomialShift μ k) ≤ sepMono μ + 1 := by
  have hsub : ∀ c : ℕ, ((c - 1 : ℕ) : ℝ) ≤ (c : ℝ) := fun c => by exact_mod_cast Nat.sub_le c 1
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp only [mixedMonomialShift, sepMono, Function.update_apply] <;> simp <;>
    first
    | linarith
    | (have := hsub (μ.clockPower 0); linarith)
    | (have := hsub (μ.clockPower 1); linarith)
    | (have := hsub μ.detuningPower; linarith)

private theorem sep_factor_le (μ : MixedMonomial) (vL vW : ℝ) (k : ℕ) :
    ‖mixedMonomialFactor μ vL vW k‖ ≤ sepMono μ ^ 2 * (|vL| + |vW|) := by
  have h0r0 : 0 ≤ |μ.rate 0| := abs_nonneg _
  have h0r1 : 0 ≤ |μ.rate 1| := abs_nonneg _
  have h0s : 0 ≤ |μ.slope| := abs_nonneg _
  have h0c0 : 0 ≤ (μ.clockPower 0 : ℝ) := Nat.cast_nonneg _
  have h0c1 : 0 ≤ (μ.clockPower 1 : ℝ) := Nat.cast_nonneg _
  have h0i0 : 0 ≤ (μ.inversePower 0 : ℝ) := Nat.cast_nonneg _
  have h0i1 : 0 ≤ (μ.inversePower 1 : ℝ) := Nat.cast_nonneg _
  have h0d : 0 ≤ (μ.detuningPower : ℝ) := Nat.cast_nonneg _
  have h0id : 0 ≤ (μ.inverseDetuningPower : ℝ) := Nat.cast_nonneg _
  have hone : (1 : ℝ) ≤ sepMono μ := by unfold sepMono; linarith
  have hrate0 : |μ.rate 0| ≤ sepMono μ := by unfold sepMono; linarith
  have hrate1 : |μ.rate 1| ≤ sepMono μ := by unfold sepMono; linarith
  have hslope : |μ.slope| ≤ sepMono μ := by unfold sepMono; linarith
  have hc0 : (μ.clockPower 0 : ℝ) ≤ sepMono μ := by unfold sepMono; linarith
  have hc1 : (μ.clockPower 1 : ℝ) ≤ sepMono μ := by unfold sepMono; linarith
  have hi0 : (μ.inversePower 0 : ℝ) ≤ sepMono μ := by unfold sepMono; linarith
  have hi1 : (μ.inversePower 1 : ℝ) ≤ sepMono μ := by unfold sepMono; linarith
  have hd : (μ.detuningPower : ℝ) ≤ sepMono μ := by unfold sepMono; linarith
  have hid : (μ.inverseDetuningPower : ℝ) ≤ sepMono μ := by unfold sepMono; linarith
  have hlin (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ sepMono μ) :
      c * |vL| ≤ sepMono μ ^ 2 * (|vL| + |vW|) ∧
        c * |vW| ≤ sepMono μ ^ 2 * (|vL| + |vW|) := by
    have hsq : c ≤ sepMono μ * sepMono μ := by
      have : sepMono μ ≤ sepMono μ * sepMono μ := by nlinarith
      linarith
    have hnn : 0 ≤ sepMono μ * sepMono μ := by nlinarith
    constructor
    · calc c * |vL| ≤ (sepMono μ * sepMono μ) * |vL| :=
            mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
        _ ≤ (sepMono μ * sepMono μ) * (|vL| + |vW|) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hnn
        _ = sepMono μ ^ 2 * (|vL| + |vW|) := by rw [pow_two]
    · calc c * |vW| ≤ (sepMono μ * sepMono μ) * |vW| :=
            mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
        _ ≤ (sepMono μ * sepMono μ) * (|vL| + |vW|) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hnn
        _ = sepMono μ ^ 2 * (|vL| + |vW|) := by rw [pow_two]
  have hpair (c d : ℝ) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) (hc : c ≤ sepMono μ) (hd : d ≤ sepMono μ) :
      c * d * |vL| ≤ sepMono μ ^ 2 * (|vL| + |vW|) ∧
        c * d * |vW| ≤ sepMono μ ^ 2 * (|vL| + |vW|) := by
    have hcd : c * d ≤ sepMono μ * sepMono μ := mul_le_mul hc hd hd0 (by linarith)
    have hnn : 0 ≤ sepMono μ * sepMono μ := by nlinarith
    constructor
    · calc c * d * |vL| ≤ (sepMono μ * sepMono μ) * |vL| :=
            mul_le_mul_of_nonneg_right hcd (abs_nonneg _)
        _ ≤ (sepMono μ * sepMono μ) * (|vL| + |vW|) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hnn
        _ = sepMono μ ^ 2 * (|vL| + |vW|) := by rw [pow_two]
    · calc c * d * |vW| ≤ (sepMono μ * sepMono μ) * |vW| :=
            mul_le_mul_of_nonneg_right hcd (abs_nonneg _)
        _ ≤ (sepMono μ * sepMono μ) * (|vL| + |vW|) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hnn
        _ = sepMono μ ^ 2 * (|vL| + |vW|) := by rw [pow_two]
  have hr0 := hlin |μ.rate 0| h0r0 hrate0
  have hr1 := hlin |μ.rate 1| h0r1 hrate1
  have hc0b := hlin (μ.clockPower 0 : ℝ) h0c0 hc0
  have hc1b := hlin (μ.clockPower 1 : ℝ) h0c1 hc1
  have hi0b := hlin (μ.inversePower 0 : ℝ) h0i0 hi0
  have hi1b := hlin (μ.inversePower 1 : ℝ) h0i1 hi1
  have hdb := hlin (μ.detuningPower : ℝ) h0d hd
  have hidb := hlin (μ.inverseDetuningPower : ℝ) h0id hid
  have hsdb := hpair |μ.slope| (μ.detuningPower : ℝ) h0s h0d hslope hd
  have hsid := hpair |μ.slope| (μ.inverseDetuningPower : ℝ) h0s h0id hslope hid
  have hnnR : 0 ≤ sepMono μ ^ 2 * (|vL| + |vW|) := by positivity
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp only [mixedMonomialFactor, norm_zero, norm_mul, norm_neg, Complex.norm_real,
      Complex.norm_natCast, Real.norm_eq_abs] <;>
    linarith [hr0.1, hr0.2, hr1.1, hr1.2, hc0b.1, hc0b.2, hc1b.1, hc1b.2, hi0b.1, hi0b.2,
      hi1b.1, hi1b.2, hdb.1, hdb.2, hidb.1, hidb.2, hsdb.1, hsdb.2, hsid.1, hsid.2, hnnR]

private theorem sep_jet_mono {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (R0 : MixedComplexRecipe S) (word : List (Fin a)) (p : ℕ) :
    sepMono ((MixedComplexRecipe.jet C word R0).monomial p) ≤
      sepMono (R0.monomial (p / 11 ^ word.length)) + word.length := by
  induction word generalizing p with
  | nil =>
      simp [MixedComplexRecipe.jet]
  | cons j rest ih =>
      have hmono : (MixedComplexRecipe.jet C (j :: rest) R0).monomial p =
          mixedMonomialShift ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) (p % 11) := rfl
      have hih := ih (p / 11)
      rw [sep_jet_index p rest.length] at hih
      rw [hmono, List.length_cons]
      have hshift := sep_shift_mono
        ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) (p % 11)
      push_cast
      linarith

private def sepIndexBound (G : MixedTreeCoefficients S) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (q : ℕ) : ℝ := by
  classical
  exact if h : ∃ i, mixedSeparatedNumbering S c₀ i = q then
    match h.choose with
    | none => ‖(S.stateCenter : ℂ)‖ + 3 * (mixedTreeSize G).inputRadius
    | some ⟨ν, _, _, e⟩ =>
        (sepK1 c₀ hc₀ hrates hfast (ν : ℝ) * mixedContourBase (mixedRoomData S) *
            ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)) /
          sepRho c₀ hc₀ hrates hfast (ν : ℝ) ^ e.toNat
  else 0

private theorem sep_base_on_three (G : MixedTreeCoefficients S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (q : ℕ) (x : MixedCoefficientPoint S) (hx : x ∈ sepScaledBox G 1) :
    ‖(mixedSeparatedComplexRecipe S c₀).coefficient q x 0 0‖ ≤
      sepIndexBound G c₀ hc₀ hrates hfast q := by
  classical
  unfold sepIndexBound
  by_cases h : ∃ i, mixedSeparatedNumbering S c₀ i = q
  · rw [dif_pos h]
    cases hidx : h.choose with
    | none =>
        have hq : mixedSeparatedNumbering S c₀ h.choose = q := h.choose_spec
        have hcoe := sep_recipe_coeff_of_index c₀ h.choose x 0 0
        rw [hidx] at hcoe
        rw [← hq, hidx, hcoe]
        obtain ⟨_, _, hx3, _⟩ := hx
        have h3 : ‖x.2.2.1 - (S.stateCenter : ℂ)‖ ≤ 3 * (mixedTreeSize G).inputRadius := by
          have hrad : (2 + 1) * (mixedTreeSize G).inputRadius = 3 * (mixedTreeSize G).inputRadius := by
            ring
          exact hx3.le.trans (by rw [hrad])
        have hsum : (S.stateCenter : ℂ) + (x.2.2.1 - (S.stateCenter : ℂ)) = x.2.2.1 := by ring
        calc ‖x.2.2.1‖ = ‖(S.stateCenter : ℂ) + (x.2.2.1 - (S.stateCenter : ℂ))‖ := by rw [hsum]
          _ ≤ ‖(S.stateCenter : ℂ)‖ + ‖x.2.2.1 - (S.stateCenter : ℂ)‖ := norm_add_le _ _
          _ ≤ ‖(S.stateCenter : ℂ)‖ + 3 * (mixedTreeSize G).inputRadius := by gcongr
    | some v =>
        obtain ⟨ν, B, l, e⟩ := v
        have hq : mixedSeparatedNumbering S c₀ h.choose = q := h.choose_spec
        have hcoe := sep_recipe_coeff_of_index c₀ h.choose x 0 0
        rw [hidx] at hcoe
        rw [← hq, hidx, hcoe]
        have hν : 0 ≤ (ν : ℝ) := by
          obtain ⟨T, hT⟩ := ν.property
          exact mixedMainCharge_nonneg hrates hc₀.le T hT
        exact sep_sum_bound G hc₀ hrates hfast hν B l e x (sep_scaled_one_three G x hx)
  · rw [dif_neg h]
    have hz := (sep_base_coeff_dichotomy c₀ q).resolve_right h
    rw [hz x 0 0, norm_zero]

private theorem sep_three_subset_analytic (G : MixedTreeCoefficients S) :
    mixedCoefficientBox S (3 * (mixedTreeSize G).amplitude)
        (3 * (mixedTreeSize G).inputRadius)
        (3 * (mixedTreeSize G).parameterRadius) ⊆
      mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius)
        (4 * G.parameterRadius) := by
  have hfrac := mixedRoomFraction_le (mixedRoomData S)
  have hstep (r a : ℝ) (hr : r = mixedRoomFraction (mixedRoomData S) * a) (ha : 0 ≤ a) :
      3 * r ≤ 4 * a := by
    rw [hr]
    have h1 : mixedRoomFraction (mixedRoomData S) * a ≤ (1 / 32) * a :=
      mul_le_mul_of_nonneg_right hfrac ha
    have h2 : 3 * (mixedRoomFraction (mixedRoomData S) * a) ≤ 3 * ((1 / 32) * a) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h3 : 3 * ((1 / 32) * a) ≤ 4 * a := by nlinarith
    exact h2.trans h3
  refine sep_box_mono ?_ ?_ ?_
  · exact hstep _ _ rfl G.amplitude_positive.le
  · exact hstep _ _ rfl G.input_positive.le
  · exact hstep _ _ rfl G.parameter_positive.le

private theorem sep_scaledOne_eq_three (G : MixedTreeCoefficients S) :
    sepScaledBox G 1 =
      mixedCoefficientBox S (3 * (mixedTreeSize G).amplitude)
        (3 * (mixedTreeSize G).inputRadius) (3 * (mixedTreeSize G).parameterRadius) := by
  unfold sepScaledBox
  have h1 : (2 + 1) * (mixedTreeSize G).amplitude = 3 * (mixedTreeSize G).amplitude := by ring
  have h2 : (2 + 1) * (mixedTreeSize G).inputRadius = 3 * (mixedTreeSize G).inputRadius := by ring
  have h3 : (2 + 1) * (mixedTreeSize G).parameterRadius =
      3 * (mixedTreeSize G).parameterRadius := by ring
  rw [h1, h2, h3]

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

private theorem sep_sum_analytic_on_three (G : MixedTreeCoefficients S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    {ν : ℝ} (hν : 0 ≤ ν) (B : ℚ) (l : ℕ) (e : ℤ) :
    AnalyticOnNhd ℂ (mixedTreeSeparatedSum c₀ ν B l e)
      (mixedCoefficientBox S (3 * (mixedTreeSize G).amplitude)
        (3 * (mixedTreeSize G).inputRadius) (3 * (mixedTreeSize G).parameterRadius)) := by
  set box := mixedCoefficientBox S (3 * (mixedTreeSize G).amplitude)
    (3 * (mixedTreeSize G).inputRadius) (3 * (mixedTreeSize G).parameterRadius) with hbox
  have hopen : IsOpen box := sep_isOpen_coefBox S _ _ _
  have hsub : box ⊆ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius)
      (4 * G.parameterRadius) := by
    simpa [hbox] using sep_three_subset_analytic (S := S) G
  let Kc : ℝ := mixedContourBase (mixedRoomData S)
  let ρ : ℝ := sepRho c₀ hc₀ hrates hfast ν
  let K₁ : ℝ := sepK1 c₀ hc₀ hrates hfast ν
  have hρ : 0 < ρ := sepRho_pos c₀ hc₀ hrates hfast ν
  have hspec :=
    ((mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast).2.2 ν hν).choose_spec.choose_spec
  have hρeq : ρ =
      ((mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast).2.2 ν hν).choose := by
    simp [ρ, sepRho, hν]
  have hK1eq : K₁ =
      (((mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast).2.2 ν hν).choose_spec).choose := by
    simp [K₁, sepK1, hν]
  have hK1 : 0 ≤ K₁ := by
    rw [hK1eq]
    exact hspec.2.1
  have hKbase : 1 ≤ Kc := one_le_mixedContourBase _
  have hcoef : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ →
      ‖mixedSeparatedCoefficient T.cost c₀ ν B l e‖ ≤
        K₁ * (Kc ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) / ρ ^ e.toNat := by
    intro T hT
    have hbd := hspec.2.2 T hT B l e
    simpa [hρeq, hK1eq, Kc] using hbd
  let f : OrderedMixedTree S → MixedCoefficientPoint S → ℂ := fun T x =>
    if ν ∈ mixedMainCharges T.cost c₀ then
      T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e else 0
  let u : OrderedMixedTree S → ℝ := fun T =>
    (K₁ * Kc / ρ ^ e.toNat) * (G.majorant T / (T.eventCount.factorial : ℝ))
  have hu : Summable u := by
    simpa only [u] using (G.summable.mul_left (K₁ * Kc / ρ ^ e.toNat))
  have hb : ∀ T, ∀ x ∈ box, ‖f T x‖ ≤ u T := by
    intro T x hx
    by_cases hT : ν ∈ mixedMainCharges T.cost c₀
    · have hw := sep_weight_small G T x (by simpa [hbox] using hx)
      have hc := hcoef T hT
      have hfac : (0 : ℝ) < (T.eventCount.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hmaj := G.majorant_nonnegative T
      simp only [f, if_pos hT, u]
      rw [norm_mul]
      calc ‖T.weight x‖ * ‖mixedSeparatedCoefficient T.cost c₀ ν B l e‖
          ≤ (G.majorant T / (64 * Kc) ^ T.eventCount) *
              (K₁ * (Kc ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) / ρ ^ e.toNat) :=
            mul_le_mul hw hc (norm_nonneg _) (by positivity)
        _ = K₁ * Kc / ρ ^ e.toNat * (G.majorant T / (T.eventCount.factorial : ℝ)) *
              (Kc / (64 * Kc)) ^ T.eventCount := by
            rw [div_pow]
            field_simp
            ring
        _ ≤ K₁ * Kc / ρ ^ e.toNat * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
            have hle : (Kc / (64 * Kc)) ^ T.eventCount ≤ 1 :=
              pow_le_one₀ (by positivity) (by
                rw [div_le_one (by positivity)]
                nlinarith [hKbase])
            have hnn :
                0 ≤ K₁ * Kc / ρ ^ e.toNat * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
              positivity
            nlinarith
    · simp only [f, if_neg hT, norm_zero, u]
      exact mul_nonneg
        (div_nonneg (mul_nonneg hK1 (le_trans zero_le_one (one_le_mixedContourBase _)))
          (pow_nonneg hρ.le _))
        (div_nonneg (G.majorant_nonnegative T) (by exact_mod_cast (Nat.factorial_pos _).le))
  have hf : ∀ T, AnalyticOnNhd ℂ (f T) box := by
    intro T
    by_cases hT : ν ∈ mixedMainCharges T.cost c₀
    · have hw := (G.analytic T).mono hsub
      simpa [f, if_pos hT] using hw.mul analyticOnNhd_const
    · simpa [f, if_neg hT] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : MixedCoefficientPoint S => (0 : ℂ)) box)
  have han := sep_tsum_analytic hopen hf hu hb
  have hfun : mixedTreeSeparatedSum c₀ ν B l e = fun x => ∑' T, f T x := by
    funext x
    simp [mixedTreeSeparatedSum, f]
  rw [hfun]
  exact han

private theorem sep_state_analytic (S : MixedSpec) {U : Set (MixedCoefficientPoint S)} :
    AnalyticOnNhd ℂ (fun x : MixedCoefficientPoint S => x.2.2.1) U := by
  let φ : MixedCoefficientPoint S →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
      ((ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count)
          (ℂ × ComplexSpace S.ordinaryDimension)).comp
        (ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count)
          (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension))))
  have hφ : ∀ x, φ x = x.2.2.1 := by
    intro x
    rcases x with ⟨_e, _d, _z, _η⟩
    simp [φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
  have heq : (fun x : MixedCoefficientPoint S => x.2.2.1) = φ := by
    funext x
    exact (hφ x).symm
  rw [heq]
  exact φ.analyticOnNhd U

private theorem sep_base_data (G : MixedTreeCoefficients S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (q : ℕ) :
    (∀ x oL oW, (mixedSeparatedComplexRecipe S c₀).coefficient q x oL oW =
      (mixedSeparatedComplexRecipe S c₀).coefficient q x 0 0) ∧
    AnalyticOnNhd ℂ (fun x => (mixedSeparatedComplexRecipe S c₀).coefficient q x 0 0)
      (sepScaledBox G 1) := by
  classical
  constructor
  · intro x oL oW
    by_cases h : ∃ i, mixedSeparatedNumbering S c₀ i = q
    · obtain ⟨i, hi⟩ := h
      have hcoe := sep_recipe_coeff_of_index c₀ i x oL oW
      have hcoe0 := sep_recipe_coeff_of_index c₀ i x 0 0
      rw [hi] at hcoe hcoe0
      cases i with
      | none =>
          rw [hcoe, hcoe0]
      | some v =>
          obtain ⟨ν, B, l, e⟩ := v
          rw [hcoe, hcoe0]
    · have hz := (sep_base_coeff_dichotomy c₀ q).resolve_right h
      rw [hz x oL oW, hz x 0 0]
  · have hopen : IsOpen (sepScaledBox G 1) := by
      simpa [sepScaledBox] using
        sep_isOpen_coefBox S ((2 + 1) * (mixedTreeSize G).amplitude)
          ((2 + 1) * (mixedTreeSize G).inputRadius)
          ((2 + 1) * (mixedTreeSize G).parameterRadius)
    by_cases h : ∃ i, mixedSeparatedNumbering S c₀ i = q
    · obtain ⟨i, hi⟩ := h
      cases i with
      | none =>
          have hfun : ∀ x, (mixedSeparatedComplexRecipe S c₀).coefficient q x 0 0 = x.2.2.1 := by
            intro x
            have hcoe := sep_recipe_coeff_of_index c₀ none x 0 0
            rw [hi] at hcoe
            exact hcoe
          refine (sep_state_analytic (S := S) (U := sepScaledBox G 1)).congr hopen ?_
          intro x _hx
          exact (hfun x).symm
      | some v =>
          obtain ⟨ν, B, l, e⟩ := v
          have hν : 0 ≤ (ν : ℝ) := by
            obtain ⟨T, hT⟩ := ν.property
            exact mixedMainCharge_nonneg hrates hc₀.le T hT
          have han := sep_sum_analytic_on_three G hc₀ hrates hfast hν B l e
          rw [← sep_scaledOne_eq_three G] at han
          refine han.congr hopen ?_
          intro x _hx
          have hcoe := sep_recipe_coeff_of_index c₀ (some (ν, B, l, e)) x 0 0
          rw [hi] at hcoe
          exact hcoe.symm
    · refine (analyticOnNhd_const :
          AnalyticOnNhd ℂ (fun _ : MixedCoefficientPoint S => (0 : ℂ)) (sepScaledBox G 1)).congr
        hopen ?_
      intro x _hx
      have hz := (sep_base_coeff_dichotomy c₀ q).resolve_right h
      exact (hz x 0 0).symm

private theorem sepIndexBound_nonneg (G : MixedTreeCoefficients S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (q : ℕ) :
    0 ≤ sepIndexBound G c₀ hc₀ hrates hfast q := by
  classical
  unfold sepIndexBound
  by_cases h : ∃ i, mixedSeparatedNumbering S c₀ i = q
  · rw [dif_pos h]
    cases h.choose with
    | none =>
        have hamp : 0 ≤ (mixedTreeSize G).inputRadius :=
          (lt_of_lt_of_le (sepTreeR_pos G) (sepTreeR_le_input G)).le
        have hnn : 0 ≤ ‖(S.stateCenter : ℂ)‖ := norm_nonneg _
        positivity
    | some v =>
        obtain ⟨ν, _, _, e⟩ := v
        have hν : 0 ≤ (ν : ℝ) := by
          obtain ⟨T, hT⟩ := ν.property
          exact mixedMainCharge_nonneg hrates hc₀.le T hT
        have hρ : 0 < sepRho c₀ hc₀ hrates hfast (ν : ℝ) := sepRho_pos _ hc₀ hrates hfast _
        have hK1 : 0 ≤ sepK1 c₀ hc₀ hrates hfast (ν : ℝ) := by
          have hspec :=
            ((mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast).2.2 (ν : ℝ)
              hν).choose_spec.choose_spec
          have hK1eq : sepK1 c₀ hc₀ hrates hfast (ν : ℝ) =
              (((mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast).2.2 (ν : ℝ)
                hν).choose_spec).choose := by
            simp [sepK1, hν]
          rw [hK1eq]
          exact hspec.2.1
        have hbase : 0 ≤ mixedContourBase (mixedRoomData S) :=
          (one_le_mixedContourBase _).trans' zero_le_one
        have hsum : 0 ≤ ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ) :=
          tsum_nonneg fun T =>
            div_nonneg (G.majorant_nonnegative T) (by exact_mod_cast (Nat.factorial_pos _).le)
        have hnum : 0 ≤ sepK1 c₀ hc₀ hrates hfast (ν : ℝ) * mixedContourBase (mixedRoomData S) *
            ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ) :=
          mul_nonneg (mul_nonneg hK1 hbase) hsum
        exact div_nonneg hnum (pow_nonneg hρ.le _)
  · rw [dif_neg h]

private def sepDirBound {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S) : ℝ :=
  (∑ j : Fin a, (‖(mixedDirection (C.layout (Pi.single j 1))).2‖ +
      |(C.layout (Pi.single j 1)).1| + |(C.layout (Pi.single j 1)).2.1|)) + 1

private theorem sepDirBound_pos {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S) :
    0 < sepDirBound C := by
  have hnn : 0 ≤ ∑ j : Fin a, (‖(mixedDirection (C.layout (Pi.single j 1))).2‖ +
      |(C.layout (Pi.single j 1)).1| + |(C.layout (Pi.single j 1)).2.1|) :=
    Finset.sum_nonneg fun _ _ => by positivity
  unfold sepDirBound
  linarith

private theorem sepDirBound_spec {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (j : Fin a) :
    ‖(mixedDirection (C.layout (Pi.single j 1))).2‖ ≤ sepDirBound C ∧
      |(C.layout (Pi.single j 1)).1| + |(C.layout (Pi.single j 1)).2.1| ≤ sepDirBound C := by
  unfold sepDirBound
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin a)),
      0 ≤ ‖(mixedDirection (C.layout (Pi.single i 1))).2‖ +
        |(C.layout (Pi.single i 1)).1| + |(C.layout (Pi.single i 1)).2.1| :=
    fun _ _ => by positivity
  have hle := Finset.single_le_sum hnn (Finset.mem_univ j)
  have habs1 : 0 ≤ |(C.layout (Pi.single j 1)).1| := abs_nonneg _
  have habs2 : 0 ≤ |(C.layout (Pi.single j 1)).2.1| := abs_nonneg _
  have hdir : 0 ≤ ‖(mixedDirection (C.layout (Pi.single j 1))).2‖ := norm_nonneg _
  constructor <;> linarith

private theorem sepMono_one (μ : MixedMonomial) : (1 : ℝ) ≤ sepMono μ := by
  unfold sepMono
  have hc0 : (0 : ℝ) ≤ μ.clockPower 0 := Nat.cast_nonneg _
  have hc1 : (0 : ℝ) ≤ μ.clockPower 1 := Nat.cast_nonneg _
  have hi0 : (0 : ℝ) ≤ μ.inversePower 0 := Nat.cast_nonneg _
  have hi1 : (0 : ℝ) ≤ μ.inversePower 1 := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ μ.detuningPower := Nat.cast_nonneg _
  have hid : (0 : ℝ) ≤ μ.inverseDetuningPower := Nat.cast_nonneg _
  linarith [abs_nonneg (μ.rate 0), abs_nonneg (μ.rate 1), abs_nonneg μ.slope,
    hc0, hc1, hi0, hi1, hd, hid]

private theorem sep_scaled_anti (G : MixedTreeCoefficients S) {t s : ℝ} (hts : t ≤ s) :
    sepScaledBox G t ⊆ sepScaledBox G s := by
  have ha : 0 ≤ (mixedTreeSize G).amplitude :=
    (lt_of_lt_of_le (sepTreeR_pos G) (sepTreeR_le_amp G)).le
  have hi : 0 ≤ (mixedTreeSize G).inputRadius :=
    (lt_of_lt_of_le (sepTreeR_pos G) (sepTreeR_le_input G)).le
  have hp : 0 ≤ (mixedTreeSize G).parameterRadius :=
    (lt_of_lt_of_le (sepTreeR_pos G) (sepTreeR_le_param G)).le
  have hgrow : (2 : ℝ) + t ≤ 2 + s := by linarith
  refine sep_box_mono ?_ ?_ ?_
  · exact mul_le_mul_of_nonneg_right hgrow ha
  · exact mul_le_mul_of_nonneg_right hgrow hi
  · exact mul_le_mul_of_nonneg_right hgrow hp

private theorem sep_half_gap (L : ℕ) :
    (1 / 2 : ℝ) ^ (L + 1) < (1 / 2 : ℝ) ^ L ∧
      (1 / 2 : ℝ) ^ L - (1 / 2 : ℝ) ^ (L + 1) = (1 / 2 : ℝ) ^ (L + 1) := by
  have hpow : (1 / 2 : ℝ) ^ (L + 1) = (1 / 2 : ℝ) ^ L * (1 / 2) := by
    rw [pow_succ]
  have hpos : 0 < (1 / 2 : ℝ) ^ L := by positivity
  constructor
  · rw [hpow]
    nlinarith
  · rw [hpow]
    ring

private theorem sep_jet_coeff_step {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (j : Fin a) (rest : List (Fin a)) (R : MixedComplexRecipe S)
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

private theorem sep_jet_num (Kp Λ R M0 : ℝ) (L : ℕ)
    (hKp : 0 ≤ Kp) (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (hM : 1 ≤ M0) :
    Kp * Λ * (2 : ℝ) ^ (L + 1) * (M0 + L) ^ (2 * L) ≤
      Kp * Λ * (2 : ℝ) ^ (L + 1) * (R + 1) * (M0 + L + 1) ^ (2 * (L + 1)) ∧
    Kp * Λ * R * (M0 + L) ^ (2 * L + 2) ≤
      Kp * Λ * (2 : ℝ) ^ (L + 1) * (R + 1) * (M0 + L + 1) ^ (2 * (L + 1)) := by
  have hLnn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hbase : 0 ≤ M0 + (L : ℝ) := by linarith
  have hbase1 : (1 : ℝ) ≤ M0 + L + 1 := by linarith
  have hgrow : M0 + (L : ℝ) ≤ M0 + L + 1 := by linarith
  have hpow : (M0 + L) ^ (2 * L) ≤ (M0 + L + 1) ^ (2 * (L + 1)) :=
    (pow_le_pow_left₀ hbase hgrow _).trans (pow_le_pow_right₀ hbase1 (by omega))
  have hsq : (M0 + L) ^ (2 * L + 2) ≤ (M0 + L + 1) ^ (2 * (L + 1)) := by
    simpa [show 2 * (L + 1) = 2 * L + 2 by omega] using pow_le_pow_left₀ hbase hgrow _
  have htwo : (1 : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
    have hpow : (1 : ℝ) ^ (L + 1) ≤ (2 : ℝ) ^ (L + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    simpa [one_pow] using hpow
  have hR1 : (1 : ℝ) ≤ R + 1 := by linarith
  have hpow_nn : 0 ≤ (M0 + L + 1) ^ (2 * (L + 1)) := pow_nonneg (by linarith) _
  have hKpΛ : 0 ≤ Kp * Λ := mul_nonneg hKp hΛ
  have htwo_nn : 0 ≤ (2 : ℝ) ^ (L + 1) := pow_nonneg (by norm_num) _
  constructor
  · have hrest : (M0 + L) ^ (2 * L) ≤ (R + 1) * (M0 + L + 1) ^ (2 * (L + 1)) := by
      calc (M0 + L) ^ (2 * L)
          ≤ (M0 + L + 1) ^ (2 * (L + 1)) := hpow
        _ ≤ (R + 1) * (M0 + L + 1) ^ (2 * (L + 1)) := by
            simpa using mul_le_mul_of_nonneg_right hR1 hpow_nn
    have hfac : 0 ≤ Kp * Λ * (2 : ℝ) ^ (L + 1) := mul_nonneg hKpΛ htwo_nn
    calc Kp * Λ * (2 : ℝ) ^ (L + 1) * (M0 + L) ^ (2 * L)
        ≤ Kp * Λ * (2 : ℝ) ^ (L + 1) * ((R + 1) * (M0 + L + 1) ^ (2 * (L + 1))) :=
          mul_le_mul_of_nonneg_left hrest hfac
      _ = Kp * Λ * (2 : ℝ) ^ (L + 1) * (R + 1) * (M0 + L + 1) ^ (2 * (L + 1)) := by ring
  · have hrest : R * (M0 + L) ^ (2 * L + 2) ≤
        (2 : ℝ) ^ (L + 1) * (R + 1) * (M0 + L + 1) ^ (2 * (L + 1)) := by
      have hRle : R ≤ R + 1 := by linarith
      have hnn : 0 ≤ (M0 + L) ^ (2 * L + 2) := pow_nonneg hbase _
      have hmid : (R + 1) * (M0 + L) ^ (2 * L + 2) ≤
          (R + 1) * (M0 + L + 1) ^ (2 * (L + 1)) :=
        mul_le_mul_of_nonneg_left hsq (by linarith)
      have hbig : (R + 1) * (M0 + L + 1) ^ (2 * (L + 1)) ≤
          (2 : ℝ) ^ (L + 1) * ((R + 1) * (M0 + L + 1) ^ (2 * (L + 1))) := by
        simpa using mul_le_mul_of_nonneg_right htwo
          (mul_nonneg (by linarith : (0 : ℝ) ≤ R + 1) hpow_nn)
      calc R * (M0 + L) ^ (2 * L + 2)
          ≤ (R + 1) * (M0 + L) ^ (2 * L + 2) := mul_le_mul_of_nonneg_right hRle hnn
        _ ≤ (R + 1) * (M0 + L + 1) ^ (2 * (L + 1)) := hmid
        _ ≤ (2 : ℝ) ^ (L + 1) * ((R + 1) * (M0 + L + 1) ^ (2 * (L + 1))) := hbig
        _ = (2 : ℝ) ^ (L + 1) * (R + 1) * (M0 + L + 1) ^ (2 * (L + 1)) := by ring
    calc Kp * Λ * R * (M0 + L) ^ (2 * L + 2)
        = Kp * Λ * (R * (M0 + L) ^ (2 * L + 2)) := by ring
      _ ≤ Kp * Λ * ((2 : ℝ) ^ (L + 1) * (R + 1) * (M0 + L + 1) ^ (2 * (L + 1))) :=
          mul_le_mul_of_nonneg_left hrest hKpΛ
      _ = Kp * Λ * (2 : ℝ) ^ (L + 1) * (R + 1) * (M0 + L + 1) ^ (2 * (L + 1)) := by ring

private theorem sep_jet_bound {a : ℕ} {K : ScalarKernel a} (G : MixedTreeCoefficients S)
    (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) :
    ∀ L : ℕ, ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ word : List (Fin a), word.length = L → ∀ p : ℕ,
      let R := MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)
      (∀ x oL oW, R.coefficient p x oL oW = R.coefficient p x 0 0) ∧
      AnalyticOnNhd ℂ (fun x => R.coefficient p x 0 0) (sepScaledBox G ((1 / 2 : ℝ) ^ L)) ∧
      ∀ x ∈ sepScaledBox G ((1 / 2 : ℝ) ^ L),
        ‖R.coefficient p x 0 0‖ ≤
          Kc * (sepMono ((mixedSeparatedComplexRecipe S c₀).monomial (p / 11 ^ L)) + (L : ℝ)) ^
              (2 * L) *
            sepIndexBound G c₀ hc₀ hrates hfast (p / 11 ^ L) / sepTreeR G ^ L := by
  intro L
  induction L with
  | zero =>
      refine ⟨1, zero_le_one, fun word hword p => ?_⟩
      have hw : word = [] := List.eq_nil_of_length_eq_zero hword
      subst hw
      have hdata := sep_base_data G hc₀ hrates hfast p
      have hbox : sepScaledBox G ((1 / 2 : ℝ) ^ 0) = sepScaledBox G 1 := by simp
      refine ⟨?_, ?_, ?_⟩
      · simpa [MixedComplexRecipe.jet] using hdata.1
      · simpa [MixedComplexRecipe.jet, hbox] using hdata.2
      · intro x hx
        have hx1 : x ∈ sepScaledBox G 1 := by simpa [hbox] using hx
        have hb := sep_base_on_three G hc₀ hrates hfast p x hx1
        simpa [MixedComplexRecipe.jet, Nat.cast_zero, pow_zero, one_mul, mul_one, div_one] using hb
  | succ L ih =>
      obtain ⟨Kp, hKp0, hKp⟩ := ih
      let Λ : ℝ := sepDirBound C
      have hΛ : 0 < Λ := sepDirBound_pos C
      have htree : 0 < sepTreeR G := sepTreeR_pos G
      have hKc0 : 0 ≤ Kp * (Λ * (2 : ℝ) ^ (L + 1) * (sepTreeR G + 1)) := by
        have h2 : 0 ≤ (2 : ℝ) ^ (L + 1) := pow_nonneg (by norm_num) _
        have hR1 : 0 ≤ sepTreeR G + 1 := by linarith
        exact mul_nonneg hKp0 (mul_nonneg (mul_nonneg hΛ.le h2) hR1)
      refine ⟨Kp * (Λ * (2 : ℝ) ^ (L + 1) * (sepTreeR G + 1)), hKc0, ?_⟩
      intro word hword p
      cases word with
      | nil => simp at hword
      | cons j rest =>
          have hrest : rest.length = L := by simpa using hword
          obtain ⟨hind, han, hbnd⟩ := hKp rest hrest (p / 11)
          have hdiv := sep_jet_index p L
          rw [hdiv] at hbnd
          let R0 : MixedComplexRecipe S := mixedSeparatedComplexRecipe S c₀
          let g : MixedCoefficientPoint S → ℂ :=
            fun y => (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) y 0 0
          let dir : MixedCoefficientPoint S := (mixedDirection (C.layout (Pi.single j 1))).2
          let s : ℝ := (1 / 2 : ℝ) ^ L
          let t : ℝ := (1 / 2 : ℝ) ^ (L + 1)
          have hgap := sep_half_gap L
          have hts : t ≤ s := hgap.1.le
          have hopenS : IsOpen (sepScaledBox G s) := by
            simpa [sepScaledBox, s] using sep_isOpen_coefBox S
              ((2 + s) * (mixedTreeSize G).amplitude)
              ((2 + s) * (mixedTreeSize G).inputRadius)
              ((2 + s) * (mixedTreeSize G).parameterRadius)
          have hsub : sepScaledBox G t ⊆ sepScaledBox G s := sep_scaled_anti G hts
          have hM0 : 1 ≤ sepMono (R0.monomial (p / 11 ^ (L + 1))) := sepMono_one _
          have hcast : sepMono (R0.monomial (p / 11 ^ (L + 1))) + ((L + 1 : ℕ) : ℝ) =
              sepMono (R0.monomial (p / 11 ^ (L + 1))) + (L : ℝ) + 1 := by
            push_cast
            ring
          by_cases hk : p % 11 = 0
          · have hclock : ∀ x oL oW,
                (MixedComplexRecipe.jet C (j :: rest) R0).coefficient p x oL oW =
                  (MixedComplexRecipe.jet C (j :: rest) R0).coefficient p x 0 0 := by
              intro x oL oW
              rw [sep_jet_coeff_step, sep_jet_coeff_step, if_pos hk, if_pos hk]
              have hslice : (fun y =>
                    (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) y oL oW) = g := by
                funext y
                simpa [g] using hind y oL oW
              have hL : deriv (fun u =>
                    (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x u oW) oL = 0 := by
                have hfun : (fun u =>
                      (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x u oW) =
                    fun _ => g x := by
                  funext u
                  simpa [g] using hind x u oW
                rw [hfun]
                exact deriv_const _ _
              have hW : deriv (fun u =>
                    (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x oL u) oW = 0 := by
                have hfun : (fun u =>
                      (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x oL u) =
                    fun _ => g x := by
                  funext u
                  simpa [g] using hind x oL u
                rw [hfun]
                exact deriv_const _ _
              have hL0 : deriv (fun u =>
                    (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x u 0) 0 = 0 := by
                have hfun : (fun u =>
                      (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x u 0) =
                    fun _ => g x := by
                  funext u
                  simpa [g] using hind x u 0
                rw [hfun]
                exact deriv_const _ _
              have hW0 : deriv (fun u =>
                    (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x 0 u) 0 = 0 := by
                have hfun : (fun u =>
                      (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x 0 u) =
                    fun _ => g x := by
                  funext u
                  simpa [g] using hind x 0 u
                rw [hfun]
                exact deriv_const _ _
              rw [hslice, show (fun y =>
                    (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) y 0 0) = g from rfl,
                hL, hW, hL0, hW0]
            have heq : ∀ x,
                (MixedComplexRecipe.jet C (j :: rest) R0).coefficient p x 0 0 =
                  fderiv ℂ g x dir := by
              intro x
              rw [sep_jet_coeff_step, if_pos hk]
              have hL0 : deriv (fun u =>
                    (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x u 0) 0 = 0 := by
                have hfun : (fun u =>
                      (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x u 0) =
                    fun _ => g x := by
                  funext u
                  simpa [g] using hind x u 0
                rw [hfun]
                exact deriv_const _ _
              have hW0 : deriv (fun u =>
                    (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x 0 u) 0 = 0 := by
                have hfun : (fun u =>
                      (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) x 0 u) =
                    fun _ => g x := by
                  funext u
                  simpa [g] using hind x 0 u
                rw [hfun]
                exact deriv_const _ _
              rw [show (fun y => (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) y 0 0) = g
                from rfl, hL0, hW0]
              simp [dir, mul_zero, add_zero]
            have hder : AnalyticOnNhd ℂ (fun x => fderiv ℂ g x dir) (sepScaledBox G s) := by
              dsimp only [g, dir, s]
              simpa [Function.comp_def, ContinuousLinearMap.apply_apply] using
                ((ContinuousLinearMap.apply ℂ ℂ
                    ((mixedDirection (C.layout (Pi.single j 1))).2)).comp_analyticOnNhd
                  (han.fderiv_of_isOpen (by simpa [s] using hopenS)))
            refine ⟨hclock, ?_, ?_⟩
            · have hsmall : IsOpen (sepScaledBox G t) := by
                simpa [sepScaledBox, t] using sep_isOpen_coefBox S
                  ((2 + t) * (mixedTreeSize G).amplitude)
                  ((2 + t) * (mixedTreeSize G).inputRadius)
                  ((2 + t) * (mixedTreeSize G).parameterRadius)
              refine (hder.congr hopenS fun x _hx => (heq x).symm).mono hsub
            · intro x hx
              rw [heq x]
              set M0 : ℝ := sepMono (R0.monomial (p / 11 ^ (L + 1)))
              set Bb : ℝ := sepIndexBound G c₀ hc₀ hrates hfast (p / 11 ^ (L + 1))
              have hBb : 0 ≤ Bb := sepIndexBound_nonneg G hc₀ hrates hfast _
              have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
              have hbase : 0 ≤ M0 + (L : ℝ) := by linarith [hM0, hL]
              have hMnn : 0 ≤ Kp * (M0 + (L : ℝ)) ^ (2 * L) * Bb / sepTreeR G ^ L :=
                div_nonneg (mul_nonneg (mul_nonneg hKp0 (pow_nonneg hbase _)) hBb)
                  (pow_nonneg htree.le _)
              let Rball : ℝ := (s - t) * sepTreeR G
              have hRball : 0 < Rball := by
                have : 0 < s - t := sub_pos.mpr hgap.1
                exact mul_pos this htree
              have hRform : Rball = (1 / 2 : ℝ) ^ (L + 1) * sepTreeR G := by
                simp only [Rball, s, t, hgap.2]
              by_cases hv : dir = 0
              · rw [hv, ContinuousLinearMap.map_zero, norm_zero, hcast]
                have hbase1 : 0 ≤ M0 + (L : ℝ) + 1 := by linarith
                exact div_nonneg (mul_nonneg (mul_nonneg hKc0 (pow_nonneg hbase1 _)) hBb)
                  (pow_nonneg htree.le _)
              · have hball : Metric.closedBall x Rball ⊆ sepScaledBox G s := by
                  intro y hy
                  rw [Metric.mem_closedBall, dist_eq_norm] at hy
                  exact sep_closedBall_subset_scaled G hts x y hx hy
                have hdiff : DifferentiableOn ℂ g (Metric.closedBall x Rball) := by
                  intro y hy
                  exact (han y (hball hy)).differentiableWithinAt
                have hsph : ∀ w ∈ Metric.sphere x Rball, ‖g w‖ ≤
                    Kp * (M0 + (L : ℝ)) ^ (2 * L) * Bb / sepTreeR G ^ L := by
                  intro w hw
                  have hw' : w ∈ sepScaledBox G s :=
                    hball (Metric.sphere_subset_closedBall hw)
                  simpa [M0, Bb] using hbnd w hw'
                have key := sep_norm_fderiv_le hRball hv hdiff hsph
                have hdir : ‖dir‖ ≤ Λ := (sepDirBound_spec C j).1
                have hderle : ‖fderiv ℂ g x dir‖ ≤
                    (Kp * (M0 + (L : ℝ)) ^ (2 * L) * Bb / sepTreeR G ^ L) * Λ / Rball := by
                  have hinv : 0 ≤ Rball⁻¹ := inv_nonneg.mpr hRball.le
                  have hmulv : (Kp * (M0 + (L : ℝ)) ^ (2 * L) * Bb / sepTreeR G ^ L) * ‖dir‖ ≤
                      (Kp * (M0 + (L : ℝ)) ^ (2 * L) * Bb / sepTreeR G ^ L) * Λ :=
                    mul_le_mul_of_nonneg_left hdir hMnn
                  calc ‖fderiv ℂ g x dir‖
                      ≤ (Kp * (M0 + (L : ℝ)) ^ (2 * L) * Bb / sepTreeR G ^ L) * ‖dir‖ / Rball := key
                    _ ≤ (Kp * (M0 + (L : ℝ)) ^ (2 * L) * Bb / sepTreeR G ^ L) * Λ / Rball := by
                        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hmulv hinv
                have hdiv : (Kp * (M0 + (L : ℝ)) ^ (2 * L) * Bb / sepTreeR G ^ L) * Λ / Rball =
                    Kp * Λ * (2 : ℝ) ^ (L + 1) * (M0 + (L : ℝ)) ^ (2 * L) * Bb /
                      sepTreeR G ^ (L + 1) := by
                  rw [hRform]
                  have hinv : ((1 / 2 : ℝ) ^ (L + 1))⁻¹ = (2 : ℝ) ^ (L + 1) := by
                    rw [← inv_pow]
                    congr 1
                    norm_num
                  have hpow : sepTreeR G ^ (L + 1) = sepTreeR G ^ L * sepTreeR G := pow_succ _ _
                  rw [div_eq_mul_inv, mul_inv, hinv, hpow]
                  simp only [div_eq_mul_inv, mul_inv]
                  have hpowL : sepTreeR G ^ L ≠ 0 := pow_ne_zero _ htree.ne'
                  have hpos : sepTreeR G ≠ 0 := htree.ne'
                  field_simp
                rw [hdiv] at hderle
                have hnum := (sep_jet_num Kp Λ (sepTreeR G) M0 L hKp0 hΛ.le htree.le hM0).1
                have hnnDiv : 0 ≤ Bb / sepTreeR G ^ (L + 1) :=
                  div_nonneg hBb (pow_nonneg htree.le _)
                have hmul := mul_le_mul_of_nonneg_right hnum hnnDiv
                have hleft : Kp * Λ * (2 : ℝ) ^ (L + 1) * (M0 + (L : ℝ)) ^ (2 * L) * Bb /
                      sepTreeR G ^ (L + 1) =
                    (Kp * Λ * (2 : ℝ) ^ (L + 1) * (M0 + (L : ℝ)) ^ (2 * L)) *
                      (Bb / sepTreeR G ^ (L + 1)) := by ring
                have hright : Kp * (Λ * (2 : ℝ) ^ (L + 1) * (sepTreeR G + 1)) *
                      (M0 + ((L + 1 : ℕ) : ℝ)) ^ (2 * (L + 1)) * Bb / sepTreeR G ^ (L + 1) =
                    (Kp * Λ * (2 : ℝ) ^ (L + 1) * (sepTreeR G + 1) *
                      (M0 + (L : ℝ) + 1) ^ (2 * (L + 1))) * (Bb / sepTreeR G ^ (L + 1)) := by
                  rw [hcast]
                  ring
                rw [hleft] at hderle
                refine hderle.trans ?_
                rw [hright]
                exact hmul
          · have hclock : ∀ x oL oW,
                (MixedComplexRecipe.jet C (j :: rest) R0).coefficient p x oL oW =
                  (MixedComplexRecipe.jet C (j :: rest) R0).coefficient p x 0 0 := by
              intro x oL oW
              rw [sep_jet_coeff_step, sep_jet_coeff_step, if_neg hk, if_neg hk]
              congr 1
              exact hind x oL oW
            have heq : ∀ x,
                (MixedComplexRecipe.jet C (j :: rest) R0).coefficient p x 0 0 =
                  mixedMonomialFactor ((MixedComplexRecipe.jet C rest R0).monomial (p / 11))
                    (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1 (p % 11) * g x := by
              intro x
              rw [sep_jet_coeff_step, if_neg hk]
            refine ⟨hclock, ?_, ?_⟩
            · have hmul : AnalyticOnNhd ℂ (fun x =>
                  mixedMonomialFactor ((MixedComplexRecipe.jet C rest R0).monomial (p / 11))
                    (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1 (p % 11) * g x)
                  (sepScaledBox G s) :=
                (analyticOnNhd_const).mul han
              refine (hmul.congr hopenS fun x _hx => (heq x).symm).mono hsub
            · intro x hx
              rw [heq x, norm_mul]
              set M0 : ℝ := sepMono (R0.monomial (p / 11 ^ (L + 1)))
              set Bb : ℝ := sepIndexBound G c₀ hc₀ hrates hfast (p / 11 ^ (L + 1))
              have hparent := sep_jet_mono C R0 rest (p / 11)
              rw [hrest, hdiv] at hparent
              have hfac := sep_factor_le ((MixedComplexRecipe.jet C rest R0).monomial (p / 11))
                (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1 (p % 11)
              have hμ : sepMono ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) ≤ M0 + (L : ℝ) :=
                hparent
              have hΛvw : |(C.layout (Pi.single j 1)).1| + |(C.layout (Pi.single j 1)).2.1| ≤ Λ :=
                (sepDirBound_spec C j).2
              have hsq : 0 ≤ sepMono ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) := by
                linarith [sepMono_one ((MixedComplexRecipe.jet C rest R0).monomial (p / 11))]
              have hfac' : ‖mixedMonomialFactor ((MixedComplexRecipe.jet C rest R0).monomial (p / 11))
                  (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1 (p % 11)‖ ≤
                  (M0 + (L : ℝ)) ^ 2 * Λ := by
                refine le_trans hfac ?_
                have hmono2 : sepMono ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) ^ 2 ≤
                    (M0 + (L : ℝ)) ^ 2 := by
                  have : sepMono ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) ≤ M0 + L := hμ
                  nlinarith
                have hnn : 0 ≤ |((C.layout (Pi.single j 1)).1)| +
                    |((C.layout (Pi.single j 1)).2.1)| := by positivity
                calc sepMono ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) ^ 2 *
                      (|((C.layout (Pi.single j 1)).1)| + |((C.layout (Pi.single j 1)).2.1)|)
                    ≤ (M0 + (L : ℝ)) ^ 2 *
                      (|((C.layout (Pi.single j 1)).1)| + |((C.layout (Pi.single j 1)).2.1)|) :=
                      mul_le_mul_of_nonneg_right hmono2 hnn
                  _ ≤ (M0 + (L : ℝ)) ^ 2 * Λ := mul_le_mul_of_nonneg_left hΛvw (by positivity)
              have hBb : 0 ≤ Bb := sepIndexBound_nonneg G hc₀ hrates hfast _
              have hfacnn : 0 ≤ (M0 + (L : ℝ)) ^ 2 * Λ := by
                have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
                have : 0 ≤ M0 + (L : ℝ) := by linarith [hM0, hL0]
                exact mul_nonneg (pow_nonneg this _) hΛ.le
              have hnum := (sep_jet_num Kp Λ (sepTreeR G) M0 L hKp0 hΛ.le htree.le hM0).2
              have hexp : (M0 + (L : ℝ)) ^ (2 * L + 2) =
                  (M0 + (L : ℝ)) ^ 2 * (M0 + (L : ℝ)) ^ (2 * L) := by
                rw [← pow_add]
                congr 1
                omega
              have htree' : sepTreeR G ≠ 0 := htree.ne'
              have hstep : ‖mixedMonomialFactor ((MixedComplexRecipe.jet C rest R0).monomial (p / 11))
                    (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1 (p % 11)‖ * ‖g x‖ ≤
                  Kp * Λ * sepTreeR G * (M0 + (L : ℝ)) ^ (2 * L + 2) * Bb /
                    sepTreeR G ^ (L + 1) := by
                have hg' : ‖g x‖ ≤ Kp * (M0 + (L : ℝ)) ^ (2 * L) * Bb / sepTreeR G ^ L := by
                  simpa [M0, Bb] using hbnd x (hsub hx)
                have hprod' := mul_le_mul hfac' hg' (norm_nonneg _) hfacnn
                have heq : ((M0 + (L : ℝ)) ^ 2 * Λ) *
                      (Kp * (M0 + (L : ℝ)) ^ (2 * L) * Bb / sepTreeR G ^ L) =
                    Kp * Λ * sepTreeR G * (M0 + (L : ℝ)) ^ (2 * L + 2) * Bb /
                      sepTreeR G ^ (L + 1) := by
                  rw [hexp]
                  have hpowL : sepTreeR G ^ L ≠ 0 := pow_ne_zero _ htree'
                  have hpowS : sepTreeR G ^ (L + 1) ≠ 0 := pow_ne_zero _ htree'
                  field_simp
                  ring
                exact le_trans hprod' (le_of_eq heq)
              have hnnDiv : 0 ≤ Bb / sepTreeR G ^ (L + 1) :=
                div_nonneg hBb (pow_nonneg htree.le _)
              have hmul := mul_le_mul_of_nonneg_right hnum hnnDiv
              have hleft : Kp * Λ * sepTreeR G * (M0 + (L : ℝ)) ^ (2 * L + 2) * Bb /
                    sepTreeR G ^ (L + 1) =
                  (Kp * Λ * sepTreeR G * (M0 + (L : ℝ)) ^ (2 * L + 2)) *
                    (Bb / sepTreeR G ^ (L + 1)) := by ring
              have hright : Kp * (Λ * (2 : ℝ) ^ (L + 1) * (sepTreeR G + 1)) *
                    (M0 + ((L + 1 : ℕ) : ℝ)) ^ (2 * (L + 1)) * Bb / sepTreeR G ^ (L + 1) =
                  (Kp * Λ * (2 : ℝ) ^ (L + 1) * (sepTreeR G + 1) *
                    (M0 + (L : ℝ) + 1) ^ (2 * (L + 1))) * (Bb / sepTreeR G ^ (L + 1)) := by
                rw [hcast]
                ring
              rw [hleft] at hstep
              refine le_trans hstep ?_
              rw [hright]
              exact hmul

/-- On the wide room, `‖Θ‖ < 1/2` keeps `1 + Θ` invertible with inverse of norm at most `2`. -/
private theorem sep_norm_shift (z : ℂ) (hz : ‖z‖ < 1 / 2) :
    1 / 2 ≤ ‖(1 : ℂ) + z‖ ∧ ‖(1 : ℂ) + z‖ ≤ 3 / 2 ∧ ‖((1 : ℂ) + z)⁻¹‖ ≤ 2 := by
  have hsum : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) + z‖ + ‖z‖ := by
    simpa using norm_add_le ((1 : ℂ) + z) (-z)
  have hlow : 1 / 2 ≤ ‖(1 : ℂ) + z‖ := by
    have : (1 : ℝ) ≤ ‖(1 : ℂ) + z‖ + ‖z‖ := by simpa using hsum
    linarith
  have hup : ‖(1 : ℂ) + z‖ ≤ 3 / 2 := by
    calc ‖(1 : ℂ) + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ = 1 + ‖z‖ := by simp
      _ ≤ 3 / 2 := by linarith
  have hinv : ‖((1 : ℂ) + z)⁻¹‖ ≤ 2 := by
    have hle := norm_inv_le_of_le (z := (1 : ℂ) + z) (c := 1 / 2) (by norm_num) hlow
    have htwo : (1 : ℝ) / (1 / 2) = 2 := by norm_num
    simpa [htwo] using hle
  exact ⟨hlow, hup, hinv⟩

private theorem sep_toNat_abs (z : ℤ) :
    (z.toNat : ℝ) + ((-z).toNat : ℝ) = |(z : ℝ)| := by
  cases z with
  | ofNat n =>
      have hneg : (-(n : ℤ)).toNat = 0 :=
        Int.toNat_eq_zero.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
      simp [Int.ofNat_eq_coe, Int.toNat_natCast, hneg, abs_of_nonneg (Nat.cast_nonneg (n : ℝ))]
  | negSucc n =>
      have hz : (Int.negSucc n).toNat = 0 := Int.toNat_negSucc n
      have hn : (-(Int.negSucc n)).toNat = n + 1 := by
        rw [Int.negSucc_eq, neg_neg, ← Nat.cast_one, ← Nat.cast_add]
        exact Int.toNat_natCast (n + 1)
      have habs : |(Int.negSucc n : ℝ)| = (n + 1 : ℝ) := by
        rw [Int.negSucc_eq, Int.cast_neg, ← Nat.cast_one, ← Nat.cast_add, Int.cast_natCast, abs_neg]
        have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg (n + 1)
        rw [abs_of_nonneg hnn, Nat.cast_add, Nat.cast_one]
      rw [hz, hn, habs]
      simp

/-- A nonnegative power at most `N` is at most the `N`-th power of `max(1, x)`. -/
private theorem sep_pow_le_max (x : ℝ) (hx : 0 ≤ x) (n N : ℕ) (hn : n ≤ N) :
    x ^ n ≤ (max (1 : ℝ) x) ^ N := by
  have hbase : (1 : ℝ) ≤ max 1 x := le_max_left _ _
  by_cases hx1 : x ≤ 1
  · have hxn : x ^ n ≤ 1 := pow_le_one₀ hx hx1
    have hpow : (1 : ℝ) ≤ (max 1 x) ^ N := one_le_pow₀ hbase
    exact hxn.trans hpow
  · have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hxm : max (1 : ℝ) x = x := max_eq_right hx1'
    rw [hxm]
    exact pow_le_pow_right₀ hx1' hn

private theorem sep_mono_separated {S : MixedSpec} (c₀ : ℝ)
    (ν : mixedTreeChargeSet S c₀) (B : ℚ) (l : ℕ) (e : ℤ) :
    sepMono (mixedSeparatedMonomial c₀ (some ⟨ν, B, l, e⟩)) =
      1 + |(ν : ℝ) - (B : ℝ) * c₀| + |(B : ℝ)| + |c₀| +
        |((l : ℤ) - e : ℝ)| + |(e : ℝ)| := by
  set μ := mixedSeparatedMonomial c₀ (some ⟨ν, B, l, e⟩)
  have h0 : μ.clockPower 0 = ((l : ℤ) - e).toNat := by
    simp [μ, mixedSeparatedMonomial, Matrix.cons_val_zero]
  have h1 : μ.clockPower 1 = 0 := by
    simp [μ, mixedSeparatedMonomial, Matrix.cons_val_one, Matrix.head_cons]
  have hi0 : μ.inversePower 0 = (e - (l : ℤ)).toNat := by
    simp [μ, mixedSeparatedMonomial, Matrix.cons_val_zero]
  have hi1 : μ.inversePower 1 = 0 := by
    simp [μ, mixedSeparatedMonomial, Matrix.cons_val_one, Matrix.head_cons]
  have hd : μ.detuningPower = e.toNat := by
    simp [μ, mixedSeparatedMonomial]
  have hid : μ.inverseDetuningPower = (-e).toNat := by
    simp [μ, mixedSeparatedMonomial]
  have hr0 : μ.rate 0 = (ν : ℝ) - (B : ℝ) * c₀ := by
    simp [μ, mixedSeparatedMonomial, Matrix.cons_val_zero]
  have hr1 : μ.rate 1 = (B : ℝ) := by
    simp [μ, mixedSeparatedMonomial, Matrix.cons_val_one, Matrix.head_cons]
  have hs : μ.slope = c₀ := by
    simp [μ, mixedSeparatedMonomial]
  unfold sepMono
  rw [h0, h1, hi0, hi1, hd, hid, hr0, hr1, hs]
  have hpair := sep_toNat_abs ((l : ℤ) - e)
  have hneg : -((l : ℤ) - e) = e - (l : ℤ) := by ring
  rw [hneg] at hpair
  have heabs := sep_toNat_abs e
  have hpush : (((l : ℤ) - e : ℤ) : ℝ) = (l : ℝ) - (e : ℝ) := by
    push_cast
    ring
  simp only [Nat.cast_zero, add_zero]
  have hre : |(((l : ℤ) - e : ℤ) : ℝ)| = |(l : ℝ) - (e : ℝ)| := congrArg abs hpush
  calc
      1 + |(ν : ℝ) - (B : ℝ) * c₀| + |(B : ℝ)| + |c₀| +
          (((l : ℤ) - e).toNat : ℝ) + ((e - (l : ℤ)).toNat : ℝ) +
          (e.toNat : ℝ) + ((-e).toNat : ℝ)
        = 1 + |(ν : ℝ) - (B : ℝ) * c₀| + |(B : ℝ)| + |c₀| +
          ((((l : ℤ) - e).toNat : ℝ) + ((e - (l : ℤ)).toNat : ℝ)) +
          ((e.toNat : ℝ) + ((-e).toNat : ℝ)) := by ring
      _ = 1 + |(ν : ℝ) - (B : ℝ) * c₀| + |(B : ℝ)| + |c₀| +
          |(((l : ℤ) - e : ℤ) : ℝ)| + |(e : ℝ)| := by rw [hpair, heabs]
      _ = 1 + |(ν : ℝ) - (B : ℝ) * c₀| + |(B : ℝ)| + |c₀| +
          |(l : ℝ) - (e : ℝ)| + |(e : ℝ)| := by rw [hre]

/-- The narrow room sits inside the wide room. -/
private theorem sep_room_subset_wide (G : MixedTreeCoefficients S)
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (c₀ : ℝ) (Q : ℕ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    mixedSepRoom G Y c₀ Q ρ ⊆ mixedSepWideRoom G Y c₀ Q ρ := by
  intro y hy
  simp only [mixedSepRoom, mixedSepWideRoom, Set.mem_setOf_eq] at hy ⊢
  obtain ⟨hord, hbox, hL, hH, hδ, hh⟩ := hy
  have ha : 0 ≤ (mixedTreeSize G).amplitude := (mixedTreeSize G).amplitude_positive.le
  have hi : 0 ≤ (mixedTreeSize G).inputRadius := (mixedTreeSize G).input_positive.le
  have hp : 0 ≤ (mixedTreeSize G).parameterRadius := (mixedTreeSize G).parameter_positive.le
  refine ⟨hord, sep_box_mono ?_ ?_ ?_ hbox, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · linarith
  · linarith
  · nlinarith
  · nlinarith

private theorem sep_two_eq_scaled (G : MixedTreeCoefficients S) :
    sepScaledBox G 0 =
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius)
        (2 * (mixedTreeSize G).parameterRadius) := by
  unfold sepScaledBox
  have h1 : (2 + 0) * (mixedTreeSize G).amplitude = 2 * (mixedTreeSize G).amplitude := by ring
  have h2 : (2 + 0) * (mixedTreeSize G).inputRadius =
      2 * (mixedTreeSize G).inputRadius := by ring
  have h3 : (2 + 0) * (mixedTreeSize G).parameterRadius =
      2 * (mixedTreeSize G).parameterRadius := by ring
  rw [h1, h2, h3]

private theorem sep_wide_subset_half (G : MixedTreeCoefficients S) (L : ℕ) :
    sepScaledBox G 0 ⊆ sepScaledBox G ((1 / 2 : ℝ) ^ L) :=
  sep_scaled_anti G (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L)

/-- Height `(n + 1)^k / 8^n`, summable in `n`. -/
private def sepSeries (k n : ℕ) : ℝ := ((n : ℝ) + 1) ^ k * (1 / 8 : ℝ) ^ n

private theorem sepSeries_nonneg (k n : ℕ) : 0 ≤ sepSeries k n := by
  unfold sepSeries
  positivity

private theorem sepSeries_zero (k : ℕ) : sepSeries k 0 = 1 := by
  unfold sepSeries
  simp

private theorem sep_series_summable (k : ℕ) : Summable (fun n : ℕ => sepSeries k n) := by
  have hf := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k (r := (1 / 8 : ℝ)) (by norm_num)
  have h2 := ((summable_nat_add_iff 1).mpr hf).mul_left (8 : ℝ)
  refine h2.congr fun n => ?_
  unfold sepSeries
  push_cast
  field_simp
  ring

/-- The tail `e ↦ (e.toNat + 1)^k / 8^{e.toNat}` from any nonpositive cutoff is summable on `ℤ`. -/
private theorem sep_int_tail_summable (k : ℕ) (eMin : ℤ) (heMin : eMin ≤ 0) :
    Summable (fun e : ℤ => if eMin ≤ e then sepSeries k e.toNat else 0) := by
  have hpos_sum : Summable (fun e : ℤ => if 0 ≤ e then sepSeries k e.toNat else 0) := by
    have hser := sep_series_summable k
    let g : ℕ → ℤ := fun n => n
    have hg : Function.Injective g := Nat.cast_injective
    have hzero : ∀ x : ℤ, x ∉ Set.range g → (if 0 ≤ x then sepSeries k x.toNat else 0) = 0 := by
      intro x hx
      have hxlt : ¬ 0 ≤ x := by
        intro hx0
        apply hx
        refine ⟨x.toNat, ?_⟩
        simpa [g, Int.toNat_of_nonneg hx0]
      simp [hxlt]
    have hcomp : (fun e : ℤ => if 0 ≤ e then sepSeries k e.toNat else 0) ∘ g =
        fun n => sepSeries k n := by
      funext n
      simp [g, Int.toNat_natCast]
    exact (hg.summable_iff hzero).1 (by simpa [hcomp] using hser)
  have hneg_sum : Summable (fun e : ℤ =>
      if eMin ≤ e ∧ e < 0 then sepSeries k e.toNat else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.Icc eMin (-1)) ?_
    intro e he
    by_cases h1 : eMin ≤ e
    · by_cases h2 : e < 0
      · have he1 : e ≤ -1 := by omega
        exact (he (Finset.mem_Icc.mpr ⟨h1, he1⟩)).elim
      · simp [h1, h2]
    · simp [h1]
  have heq : (fun e : ℤ => if eMin ≤ e then sepSeries k e.toNat else 0) =
      (fun e => (if 0 ≤ e then sepSeries k e.toNat else 0) +
        (if eMin ≤ e ∧ e < 0 then sepSeries k e.toNat else 0)) := by
    funext e
    by_cases h0 : 0 ≤ e
    · have hmin : eMin ≤ e := le_trans heMin h0
      simp [h0, hmin]
    · simp only [h0, ite_false, zero_add]
      by_cases hmin : eMin ≤ e
      · simp [hmin, h0]
      · simp [hmin]
  simpa [heq] using hpos_sum.add hneg_sum

/-- Majorant of one separated index: `1` on the free term, and `(e₊ + 1)^{2L} / 8^{e₊}` on the
live slopes of charge `ν` (`e₊ = max e 0`). -/
private def sepIndexMajorant {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (ν : ℝ) (L : ℕ) (i : MixedSeparatedIndex S c₀) : ℝ := by
  classical
  exact match i with
    | none => 1
    | some ⟨t, B, l, e⟩ =>
        if (t : ℝ) = ν ∧ B ∈ sepSlopes c₀ hc₀ hrates ν ∧ l ≤ sepAMax S ν L ∧
            -(sepAMax S ν L : ℤ) ≤ e then
          sepSeries (2 * L) e.toNat
        else 0

private theorem sepIndexMajorant_nonneg {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (ν : ℝ) (L : ℕ) (i : MixedSeparatedIndex S c₀) :
    0 ≤ sepIndexMajorant c₀ hc₀ hrates ν L i := by
  cases i with
  | none =>
      unfold sepIndexMajorant
      simp
  | some v =>
      obtain ⟨t, B, l, e⟩ := v
      unfold sepIndexMajorant
      dsimp
      split_ifs
      · exact sepSeries_nonneg _ _
      · exact le_refl (0 : ℝ)

private theorem sep_indexMajorant_summable {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (ν : ℝ) (L : ℕ) :
    Summable (sepIndexMajorant (S := S) c₀ hc₀ hrates ν L) := by
  classical
  by_cases hνt : ∃ t : mixedTreeChargeSet S c₀, (t : ℝ) = ν
  · obtain ⟨t0, ht0⟩ := hνt
    let eMin : ℤ := -(sepAMax S ν L : ℤ)
    have heMin : eMin ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
    let s : Finset (ℚ × ℕ) :=
      (sepSlopes c₀ hc₀ hrates ν).product (Finset.range (sepAMax S ν L + 1))
    let line (p : ℚ × ℕ) : MixedSeparatedIndex S c₀ → ℝ := fun i =>
      match i with
      | some ⟨t, B, l, e⟩ =>
          if (t : ℝ) = ν ∧ B = p.1 ∧ l = p.2 ∧ eMin ≤ e then sepSeries (2 * L) e.toNat else 0
      | none => 0
    have htail := sep_int_tail_summable (2 * L) eMin heMin
    have hline : ∀ p : ℚ × ℕ, Summable (line p) := by
      intro p
      let g : ℤ → MixedSeparatedIndex S c₀ := fun e => some ⟨t0, p.1, p.2, e⟩
      have hg : Function.Injective g := by
        intro e1 e2 he
        have h' := Option.some_injective _ he
        obtain ⟨_, h2⟩ := Prod.ext_iff.mp h'
        obtain ⟨_, h3⟩ := Prod.ext_iff.mp h2
        obtain ⟨_, h4⟩ := Prod.ext_iff.mp h3
        exact h4
      have hzero : ∀ x, x ∉ Set.range g → line p x = 0 := by
        intro x hx
        cases x with
        | none => rfl
        | some v =>
            obtain ⟨t, B, l, e⟩ := v
            by_cases h : (t : ℝ) = ν ∧ B = p.1 ∧ l = p.2 ∧ eMin ≤ e
            · exfalso
              apply hx
              have ht : t = t0 := Subtype.ext (h.1.trans ht0.symm)
              exact ⟨e, by simp [g, ht, h.2.1, h.2.2.1]⟩
            · simp [line, h]
      have hcomp : line p ∘ g =
          fun e => if eMin ≤ e then sepSeries (2 * L) e.toNat else 0 := by
        funext e
        by_cases he : eMin ≤ e
        · simp [line, g, ht0, he]
        · simp [line, g, ht0, he]
      exact (hg.summable_iff hzero).1 (hcomp.symm ▸ htail)
    have hsum : Summable (fun i => ∑ p ∈ s, line p i) := by
      refine Finset.induction_on s ?_ ?_
      · simp only [Finset.sum_empty]
        exact summable_of_ne_finset_zero (s := (∅ : Finset (MixedSeparatedIndex S c₀)))
          (fun _ _ => rfl)
      · intro p t hp ht
        simpa [Finset.sum_insert hp] using (hline p).add ht
    have hnone : Summable (fun i : MixedSeparatedIndex S c₀ => if i = none then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := ({none} : Finset (MixedSeparatedIndex S c₀)))
        (fun i hi => by
          have hine : i ≠ none := by simpa using hi
          simp [hine])
    have heq : sepIndexMajorant c₀ hc₀ hrates ν L =
        (fun i => (if i = none then (1 : ℝ) else 0) + ∑ p ∈ s, line p i) := by
      funext i
      cases i with
      | none =>
          have hline0 : ∀ p ∈ s, line p none = 0 := fun _ _ => rfl
          simp [sepIndexMajorant, Finset.sum_eq_zero hline0]
      | some v =>
          obtain ⟨t, B, l, e⟩ := v
          by_cases hcond : (t : ℝ) = ν ∧ B ∈ sepSlopes c₀ hc₀ hrates ν ∧
              l ≤ sepAMax S ν L ∧ eMin ≤ e
          · have hmem : (B, l) ∈ s :=
              Finset.mem_product.mpr ⟨hcond.2.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hcond.2.2.1)⟩
            have hzero : ∀ p ∈ s, p ≠ (B, l) → line p (some ⟨t, B, l, e⟩) = 0 := by
              intro p _ hne
              dsimp only [line]
              split_ifs with h
              · exact (hne (Prod.ext h.2.1.symm h.2.2.1.symm)).elim
              · rfl
            have hone : line (B, l) (some ⟨t, B, l, e⟩) = sepSeries (2 * L) e.toNat := by
              dsimp only [line]
              exact if_pos ⟨hcond.1, rfl, rfl, hcond.2.2.2⟩
            have hsum1 := Finset.sum_eq_single (a := (B, l)) (s := s)
              (f := fun p => line p (some ⟨t, B, l, e⟩)) hzero (fun h => (h hmem).elim)
            have heLive : (t : ℝ) = ν ∧ B ∈ sepSlopes c₀ hc₀ hrates ν ∧
                l ≤ sepAMax S ν L ∧ -(sepAMax S ν L : ℤ) ≤ e :=
              ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2⟩
            unfold sepIndexMajorant
            dsimp
            rw [if_pos heLive, hsum1, hone]
            simp
          · have hsum0 : ∑ p ∈ s, line p (some ⟨t, B, l, e⟩) = 0 := by
              apply Finset.sum_eq_zero
              intro p hp
              dsimp only [line]
              split_ifs with h
              · have hB : B ∈ sepSlopes c₀ hc₀ hrates ν := by
                  simpa [h.2.1] using (Finset.mem_product.mp hp).1
                have hl : l ≤ sepAMax S ν L := by
                  have hp2 := (Finset.mem_product.mp hp).2
                  rw [Finset.mem_range] at hp2
                  rw [h.2.2.1]
                  exact Nat.le_of_lt_succ hp2
                exact (hcond ⟨h.1, hB, hl, h.2.2.2⟩).elim
              · rfl
            have hnot : ¬ ((t : ℝ) = ν ∧ B ∈ sepSlopes c₀ hc₀ hrates ν ∧
                l ≤ sepAMax S ν L ∧ -(sepAMax S ν L : ℤ) ≤ e) := by
              intro h
              exact hcond ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
            unfold sepIndexMajorant
            dsimp
            rw [if_neg hnot, hsum0]
            simp
    rw [heq]
    exact hnone.add hsum
  · refine summable_of_ne_finset_zero (s := ({none} : Finset (MixedSeparatedIndex S c₀))) ?_
    intro i hi
    cases i with
    | none =>
        exact (hi (by simp)).elim
    | some v =>
        obtain ⟨t, B, l, e⟩ := v
        have ht : ¬ (t : ℝ) = ν := fun h => hνt ⟨t, h⟩
        unfold sepIndexMajorant
        simp [ht]

/-- The same majorant pulled back along the separated numbering. -/
private def sepBaseMajorant {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (ν : ℝ) (L : ℕ) (q : ℕ) : ℝ := by
  classical
  exact if h : ∃ i, mixedSeparatedNumbering S c₀ i = q then
    sepIndexMajorant c₀ hc₀ hrates ν L h.choose
  else 0

private theorem sepBaseMajorant_nonneg {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (ν : ℝ) (L : ℕ) (q : ℕ) : 0 ≤ sepBaseMajorant c₀ hc₀ hrates ν L q := by
  classical
  unfold sepBaseMajorant
  split_ifs with h
  · exact sepIndexMajorant_nonneg c₀ hc₀ hrates ν L _
  · exact le_refl _

private theorem sep_baseMajorant_summable {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (ν : ℝ) (L : ℕ) : Summable (sepBaseMajorant (S := S) c₀ hc₀ hrates ν L) := by
  classical
  let W := sepBaseMajorant (S := S) c₀ hc₀ hrates ν L
  let num := mixedSeparatedNumbering (S := S) c₀
  have hinj : Function.Injective num :=
    (Countable.exists_injective_nat (MixedSeparatedIndex S c₀)).choose_spec
  have hW : ∀ i, W (num i) = sepIndexMajorant c₀ hc₀ hrates ν L i := by
    intro i
    have hex : ∃ j, num j = num i := ⟨i, rfl⟩
    have hch : hex.choose = i := hinj hex.choose_spec
    simp only [W, sepBaseMajorant, num, dif_pos hex]
    rw [hch]
  have hzero : ∀ q, q ∉ Set.range num → W q = 0 := by
    intro q hq
    have hnot : ¬ ∃ i, num i = q := fun ⟨i, hi⟩ => hq ⟨i, hi⟩
    simp only [W, sepBaseMajorant, num, dif_neg hnot]
  have hcomp : W ∘ num = sepIndexMajorant c₀ hc₀ hrates ν L := funext hW
  exact (hinj.summable_iff hzero).1
    (by simpa [hcomp] using sep_indexMajorant_summable c₀ hc₀ hrates ν L)

/-- Dividing the index by `M ≥ 1` hits each value at most `M` times, so summability is kept. -/
private theorem sep_summable_div (f : ℕ → ℝ) (hf : Summable f) (M : ℕ) (hM : 0 < M) :
    Summable (fun p : ℕ => f (p / M)) := by
  classical
  let g : Fin M → ℕ → ℝ := fun r p => if p % M = r.1 then f (p / M) else 0
  have hg : ∀ r : Fin M, Summable (g r) := by
    intro r
    let emb : ℕ → ℕ := fun n => n * M + r.1
    have hem : Function.Injective emb := by
      intro n1 n2 h
      have hdiv := congrArg (fun p : ℕ => p / M) h
      have hd1 : (n1 * M + r.1) / M = n1 := by
        rw [Nat.mul_comm n1 M, Nat.mul_add_div hM, Nat.div_eq_of_lt r.2, Nat.add_zero]
      have hd2 : (n2 * M + r.1) / M = n2 := by
        rw [Nat.mul_comm n2 M, Nat.mul_add_div hM, Nat.div_eq_of_lt r.2, Nat.add_zero]
      simpa [emb, hd1, hd2] using hdiv
    have hzero : ∀ p, p ∉ Set.range emb → g r p = 0 := by
      intro p hp
      by_cases hmod : p % M = r.1
      · exfalso
        apply hp
        refine ⟨p / M, ?_⟩
        have hsplit := Nat.div_add_mod p M
        rw [hmod, Nat.mul_comm M (p / M)] at hsplit
        dsimp [emb]
        exact hsplit
      · simp [g, hmod]
    have hcomp : g r ∘ emb = f := by
      funext n
      have hmod : (n * M + r.1) % M = r.1 := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self]
        simp [Nat.mod_eq_of_lt r.2]
      have hdiv : (n * M + r.1) / M = n := by
        rw [Nat.mul_comm n M, Nat.mul_add_div hM, Nat.div_eq_of_lt r.2, Nat.add_zero]
      simp [g, emb, hmod, hdiv]
    exact (hem.summable_iff hzero).1 (by simpa [hcomp] using hf)
  have hsum : ∀ t : Finset (Fin M), Summable (fun p => ∑ r ∈ t, g r p) := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · simp only [Finset.sum_empty]
      exact summable_of_ne_finset_zero (s := (∅ : Finset ℕ)) (fun _ _ => rfl)
    · intro a u ha hu
      simpa [Finset.sum_insert ha] using (hg a).add hu
  have heq : (fun p => f (p / M)) = fun p => ∑ r : Fin M, g r p := by
    funext p
    let r0 : Fin M := ⟨p % M, Nat.mod_lt p hM⟩
    have hsingle := Finset.sum_eq_single (a := r0) (s := (Finset.univ : Finset (Fin M)))
      (f := fun r => g r p)
      (fun r _ hr => by
        have hne : p % M ≠ r.1 := fun h => hr (Fin.ext (show r.1 = r0.1 from h.symm))
        simp [g, hne])
      (fun h => (h (Finset.mem_univ _)).elim)
    simpa [g, r0] using hsingle.symm
  simpa [heq] using hsum Finset.univ

private theorem sep_chargeMajorant_summable {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (ν : ℝ) (L : ℕ) :
    Summable (fun p : ℕ => sepBaseMajorant (S := S) c₀ hc₀ hrates ν L (p / 11 ^ L)) :=
  sep_summable_div _ (sep_baseMajorant_summable c₀ hc₀ hrates ν L) (11 ^ L)
    (Nat.pow_pos (by decide : 0 < 11))

private theorem sep_geom_identity {ρ : ℝ} (hρ : 0 < ρ) {m n : ℕ} (hmn : m ≤ n) :
    (ρ / 8) ^ m / ρ ^ n = (8 / ρ) ^ (n - m) * (1 / 8) ^ n := by
  have hsub : m + (n - m) = n := Nat.add_sub_of_le hmn
  have hρsplit : ρ ^ n = ρ ^ m * ρ ^ (n - m) := by rw [← pow_add, hsub]
  have h8split : (8 : ℝ) ^ n = (8 : ℝ) ^ (n - m) * (8 : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  rw [div_pow, one_div_pow, div_pow, hρsplit, h8split]
  field_simp

private theorem sep_tail_absorb (A : ℝ) (n : ℕ) :
    A + 2 * (n : ℝ) ≤ max A 2 * ((n : ℝ) + 1) := by
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  by_cases h : A ≤ 2
  · rw [max_eq_right h]
    linarith
  · have hA : 2 ≤ A := le_of_not_ge h
    rw [max_eq_left hA]
    nlinarith [hnn]

private theorem sep_series_at_least {n L : ℕ} (hn : n ≤ L) :
    (1 / 8 : ℝ) ^ L ≤ sepSeries (2 * L) n := by
  have hsub : n + (L - n) = L := Nat.add_sub_of_le hn
  have hsplit : (1 / 8 : ℝ) ^ L = (1 / 8) ^ n * (1 / 8) ^ (L - n) := by
    rw [← pow_add, hsub]
  have htail : (1 / 8 : ℝ) ^ (L - n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hgeom : (1 / 8 : ℝ) ^ L ≤ (1 / 8) ^ n := by
    rw [hsplit]
    calc (1 / 8 : ℝ) ^ n * (1 / 8) ^ (L - n)
        ≤ (1 / 8) ^ n * 1 :=
          mul_le_mul_of_nonneg_left htail (pow_nonneg (by norm_num) _)
      _ = (1 / 8) ^ n := mul_one _
  unfold sepSeries
  have hpoly : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (2 * L) := one_le_pow₀ (by linarith)
  calc (1 / 8 : ℝ) ^ L
      ≤ (1 / 8) ^ n := hgeom
    _ = 1 * (1 / 8) ^ n := by ring
    _ ≤ ((n : ℝ) + 1) ^ (2 * L) * (1 / 8) ^ n :=
        mul_le_mul_of_nonneg_right hpoly (pow_nonneg (by norm_num) _)

private theorem sepK1_nonneg {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν : ℝ) :
    0 ≤ sepK1 c₀ hc₀ hrates hfast ν := by
  unfold sepK1
  by_cases h : 0 ≤ ν
  · rw [dif_pos h]
    exact (((mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast).2.2 ν
      h).choose_spec).choose_spec.2.1
  · rw [dif_neg h]

private theorem sep_indexBound_none (G : MixedTreeCoefficients S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (q : ℕ)
    (hq : mixedSeparatedNumbering S c₀ none = q) :
    sepIndexBound G c₀ hc₀ hrates hfast q =
      ‖(S.stateCenter : ℂ)‖ + 3 * (mixedTreeSize G).inputRadius := by
  classical
  have hinj : Function.Injective (mixedSeparatedNumbering S c₀) :=
    (Countable.exists_injective_nat (MixedSeparatedIndex S c₀)).choose_spec
  have hex : ∃ i, mixedSeparatedNumbering S c₀ i = q := ⟨none, hq⟩
  have hch : hex.choose = none := hinj (hex.choose_spec.trans hq.symm)
  unfold sepIndexBound
  rw [dif_pos hex, hch]

private theorem sep_indexBound_some (G : MixedTreeCoefficients S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (q : ℕ)
    {ν : mixedTreeChargeSet S c₀} {B : ℚ} {l : ℕ} {e : ℤ}
    (hq : mixedSeparatedNumbering S c₀ (some ⟨ν, B, l, e⟩) = q) :
    sepIndexBound G c₀ hc₀ hrates hfast q =
      (sepK1 c₀ hc₀ hrates hfast (ν : ℝ) * mixedContourBase (mixedRoomData S) *
          ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)) /
        sepRho c₀ hc₀ hrates hfast (ν : ℝ) ^ e.toNat := by
  classical
  have hinj : Function.Injective (mixedSeparatedNumbering S c₀) :=
    (Countable.exists_injective_nat (MixedSeparatedIndex S c₀)).choose_spec
  have hex : ∃ i, mixedSeparatedNumbering S c₀ i = q := ⟨some ⟨ν, B, l, e⟩, hq⟩
  have hch : hex.choose = some ⟨ν, B, l, e⟩ := hinj (hex.choose_spec.trans hq.symm)
  unfold sepIndexBound
  rw [dif_pos hex, hch]

private theorem sep_baseMajorant_of_index {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (ν : ℝ) (L : ℕ) (q : ℕ) (i : MixedSeparatedIndex S c₀)
    (hq : mixedSeparatedNumbering S c₀ i = q) :
    sepBaseMajorant (S := S) c₀ hc₀ hrates ν L q = sepIndexMajorant c₀ hc₀ hrates ν L i := by
  classical
  have hinj : Function.Injective (mixedSeparatedNumbering S c₀) :=
    (Countable.exists_injective_nat (MixedSeparatedIndex S c₀)).choose_spec
  have hex : ∃ j, mixedSeparatedNumbering S c₀ j = q := ⟨i, hq⟩
  have hch : hex.choose = i := hinj (hex.choose_spec.trans hq.symm)
  unfold sepBaseMajorant
  rw [dif_pos hex, hch]

private theorem sep_indexMajorant_live {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (ν : ℝ) (L : ℕ) {t : mixedTreeChargeSet S c₀} {B : ℚ} {l : ℕ} {e : ℤ}
    (ht : (t : ℝ) = ν) (hB : B ∈ sepSlopes c₀ hc₀ hrates ν) (hl : l ≤ sepAMax S ν L)
    (he : -(sepAMax S ν L : ℤ) ≤ e) :
    sepIndexMajorant c₀ hc₀ hrates ν L (some ⟨t, B, l, e⟩) = sepSeries (2 * L) e.toNat := by
  unfold sepIndexMajorant
  dsimp
  exact if_pos ⟨ht, hB, hl, he⟩

private theorem sep_indexMajorant_none {S : MixedSpec} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (ν : ℝ) (L : ℕ) :
    sepIndexMajorant (S := S) c₀ hc₀ hrates ν L none = 1 := by
  unfold sepIndexMajorant
  rfl

private theorem sep_mono_free {S : MixedSpec} (c₀ : ℝ) :
    sepMono (mixedSeparatedMonomial (S := S) c₀ none) ≤ 2 + |c₀| := by
  unfold sepMono mixedSeparatedMonomial
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
    Nat.cast_zero, abs_zero, add_zero]
  split_ifs <;> norm_num

private theorem sep_one_add_ne_zero {z : ℂ} (hz : ‖z‖ < 1 / 2) : (1 : ℂ) + z ≠ 0 := by
  intro h
  have hz1 : z = -1 := by linear_combination h
  rw [hz1] at hz
  norm_num at hz

private theorem sep_h0_factor_lt {z h0 : ℂ} {ρ : ℝ} (hz : ‖z‖ < 1 / 2) (hh : ‖h0‖ < ρ / 8)
    (_hρ : 0 < ρ) : ‖h0 * ((1 : ℂ) + z)⁻¹‖ < ρ / 4 := by
  have hinv := (sep_norm_shift z hz).2.2
  calc ‖h0 * ((1 : ℂ) + z)⁻¹‖
      = ‖h0‖ * ‖((1 : ℂ) + z)⁻¹‖ := norm_mul _ _
    _ ≤ ‖h0‖ * 2 := mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
    _ < (ρ / 8) * 2 := mul_lt_mul_of_pos_right hh (by norm_num)
    _ = ρ / 4 := by ring

private theorem sep_lead_factor_le {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.mixed S C) D) {z : ℂ}
    (hz : ‖z‖ < 1 / 2) :
    ‖(mixedLeadCoeff A : ℂ) * ((1 : ℂ) + z)‖ ≤ (3 / 2) * mixedLeadCoeff A := by
  have hAL : ‖(mixedLeadCoeff A : ℂ)‖ = mixedLeadCoeff A := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mixedLeadCoeff_pos A)]
  calc ‖(mixedLeadCoeff A : ℂ) * ((1 : ℂ) + z)‖
      = ‖(mixedLeadCoeff A : ℂ)‖ * ‖(1 : ℂ) + z‖ := norm_mul _ _
    _ = mixedLeadCoeff A * ‖(1 : ℂ) + z‖ := by rw [hAL]
    _ ≤ mixedLeadCoeff A * (3 / 2) :=
        mul_le_mul_of_nonneg_left (sep_norm_shift z hz).2.1 (mixedLeadCoeff_pos A).le
    _ = (3 / 2) * mixedLeadCoeff A := by ring

private theorem sep_ratio_factor_le {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.mixed S C) D) {c₀ : ℝ}
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) {zL zH : ℂ}
    (hzL : ‖zL‖ < 1 / 2) (hzH : ‖zH‖ < 1 / 2) :
    ‖(mixedLeadCoeff A : ℂ) / (mixedDetuningLeadCoeff A c₀ : ℂ) *
        ((1 : ℂ) + zL) / ((1 : ℂ) + zH)‖ ≤
      3 * mixedLeadCoeff A / |mixedDetuningLeadCoeff A c₀| := by
  have hAL : ‖(mixedLeadCoeff A : ℂ)‖ = mixedLeadCoeff A := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mixedLeadCoeff_pos A)]
  have hAH : ‖(mixedDetuningLeadCoeff A c₀ : ℂ)‖ = |mixedDetuningLeadCoeff A c₀| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hden : (1 : ℂ) + zH ≠ 0 := sep_one_add_ne_zero hzH
  have hform : (mixedLeadCoeff A : ℂ) / (mixedDetuningLeadCoeff A c₀ : ℂ) *
        ((1 : ℂ) + zL) / ((1 : ℂ) + zH) =
      ((mixedLeadCoeff A : ℂ) / (mixedDetuningLeadCoeff A c₀ : ℂ)) *
        ((1 : ℂ) + zL) * ((1 : ℂ) + zH)⁻¹ := by
    rw [div_eq_mul_inv]
  rw [hform, norm_mul, norm_mul, norm_div, hAL, hAH]
  have hAHpos : 0 < |mixedDetuningLeadCoeff A c₀| :=
    abs_pos.mpr (sep_detuningLead_ne_zero A hlead)
  have hquot : 0 ≤ mixedLeadCoeff A / |mixedDetuningLeadCoeff A c₀| :=
    div_nonneg (mixedLeadCoeff_pos A).le hAHpos.le
  calc mixedLeadCoeff A / |mixedDetuningLeadCoeff A c₀| * ‖(1 : ℂ) + zL‖ *
          ‖((1 : ℂ) + zH)⁻¹‖
      ≤ mixedLeadCoeff A / |mixedDetuningLeadCoeff A c₀| * (3 / 2) *
          ‖((1 : ℂ) + zH)⁻¹‖ := by
        gcongr
        exact (sep_norm_shift zL hzL).2.1
    _ ≤ mixedLeadCoeff A / |mixedDetuningLeadCoeff A c₀| * (3 / 2) * 2 := by
        gcongr
        exact (sep_norm_shift zH hzH).2.2
    _ = 3 * mixedLeadCoeff A / |mixedDetuningLeadCoeff A c₀| := by ring

private theorem sep_analyticAt_coord {Q : ℕ} (t : Fin (Q + 2 * m + 2))
    (y0 : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) :
    AnalyticAt ℂ (fun y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n => y.1 t) y0 :=
  ((ContinuousLinearMap.proj t : (Fin (Q + 2 * m + 2) → ℂ) →L[ℂ] ℂ).analyticAt y0.1).comp
    analyticAt_fst

private theorem sep_analyticAt_on_ordinary {Q : ℕ} {f : ComplexSpace n → ℂ}
    {U : Set (ComplexSpace n)} (hf : AnalyticOnNhd ℂ f U)
    (y0 : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) (hy0 : y0.2 ∈ U) :
    AnalyticAt ℂ (fun y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n => f y.2) y0 :=
  (hf y0.2 hy0).comp analyticAt_snd

private theorem sep_analyticAt_layout {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) {Q : ℕ}
    (y0 : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n)
    (hord : y0.2 ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n =>
      (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2) y0 := by
  have hterm : ∀ j : Fin a, AnalyticAt ℂ
      (fun y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n =>
        (Y.bounded j).value y.2 • (mixedDirection (C.layout (Pi.single j 1))).2) y0 := by
    intro j
    have hdom : y0.2 ∈ (Y.bounded j).domain := by
      unfold MixedChartData.ordinaryDomain at hord
      exact Set.mem_iInter.mp hord.2 j
    exact ((sep_analyticAt_on_ordinary (Y.bounded j).analytic y0 hdom).smul analyticAt_const)
  have hsum := Finset.analyticAt_sum (Finset.univ : Finset (Fin a))
    (f := fun j (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) =>
      (Y.bounded j).value y.2 • (mixedDirection (C.layout (Pi.single j 1))).2)
    (fun j _ => hterm j)
  have heq : (fun y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n =>
      (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2) =
      ∑ j : Fin a, fun y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n =>
        (Y.bounded j).value y.2 • (mixedDirection (C.layout (Pi.single j 1))).2 := by
    funext y
    simp only [mixedComplexLayout, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply]
  rw [heq]
  exact hsum

private theorem sep_analyticAt_thetaL {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (Q : ℕ) (y0 : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n)
    (hord : y0.2 ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun y => mixedSepThetaL Y Q y) y0 := by
  have hm0 : y0.2 ∈ (Y.clock 0).domain := by
    unfold MixedChartData.ordinaryDomain at hord
    exact hord.1.1.2
  unfold mixedSepThetaL
  refine AnalyticAt.add ?_ ?_
  · let f : Fin m → (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n → ℂ := fun l y =>
      (mixedRatioCoeff A l : ℂ) * y.1 ⟨Q + 1 + l.val, by omega⟩
    have hsum := Finset.analyticAt_sum (Finset.univ : Finset (Fin m))
      (f := f) (fun l _ =>
        ((analyticAt_const : AnalyticAt ℂ
            (fun _ : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n =>
              (mixedRatioCoeff A l : ℂ)) y0).mul
          (sep_analyticAt_coord ⟨Q + 1 + l.val, by omega⟩ y0)))
    have heq : (∑ l : Fin m, f l) = fun y => ∑ l : Fin m, f l y := by
      funext y
      simp [Finset.sum_apply, f]
    rw [← heq]
    exact hsum
  · exact (sep_analyticAt_on_ordinary (Y.clock 0).analytic y0 hm0).mul
      (sep_analyticAt_coord ⟨Q, by omega⟩ y0)

private theorem sep_analyticAt_thetaH {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (c₀ : ℝ) (Q : ℕ) (y0 : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n)
    (hord : y0.2 ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun y => mixedSepThetaH Y c₀ Q y) y0 := by
  have hm0 : y0.2 ∈ (Y.clock 0).domain := by
    unfold MixedChartData.ordinaryDomain at hord
    exact hord.1.1.2
  have hm1 : y0.2 ∈ (Y.clock 1).domain := by
    unfold MixedChartData.ordinaryDomain at hord
    exact hord.1.2
  unfold mixedSepThetaH
  refine AnalyticAt.add ?_ ?_
  · let f : Fin m → (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n → ℂ := fun l y =>
      (mixedDetuningRatioCoeff A c₀ l : ℂ) * y.1 ⟨Q + 2 + m + l.val, by omega⟩
    have hsum := Finset.analyticAt_sum (Finset.univ : Finset (Fin m))
      (f := f) (fun l _ =>
        ((analyticAt_const : AnalyticAt ℂ
            (fun _ : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n =>
              (mixedDetuningRatioCoeff A c₀ l : ℂ)) y0).mul
          (sep_analyticAt_coord ⟨Q + 2 + m + l.val, by omega⟩ y0)))
    have heq : (∑ l : Fin m, f l) = fun y => ∑ l : Fin m, f l y := by
      funext y
      simp [Finset.sum_apply, f]
    rw [← heq]
    exact hsum
  · have hdet : AnalyticAt ℂ
        (fun y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n => mixedSepDetuningOrdinary Y c₀ y.2) y0 := by
      unfold mixedSepDetuningOrdinary
      exact (sep_analyticAt_on_ordinary (Y.clock 1).analytic y0 hm1).sub
        ((analyticAt_const : AnalyticAt ℂ
            (fun _ : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n => (c₀ : ℂ)) y0).mul
          (sep_analyticAt_on_ordinary (Y.clock 0).analytic y0 hm0))
    exact hdet.mul (sep_analyticAt_coord ⟨Q + 1 + m, by omega⟩ y0)

private theorem sep_analyticAt_delta {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (c₀ : ℝ) (Q : ℕ) (y0 : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n)
    (hord : y0.2 ∈ Y.ordinaryDomain) (hθ : ‖mixedSepThetaL Y Q y0‖ < 1 / 2) :
    AnalyticAt ℂ (fun y => mixedSepDelta Y c₀ Q y) y0 := by
  have hθLA := sep_analyticAt_thetaL Y Q y0 hord
  have hθHA := sep_analyticAt_thetaH Y c₀ Q y0 hord
  have hden : (1 : ℂ) + mixedSepThetaL Y Q y0 ≠ 0 := sep_one_add_ne_zero hθ
  have hfun : (fun y => mixedSepDelta Y c₀ Q y) =
      fun y => ((mixedDetuningLeadCoeff A c₀ : ℂ) * (mixedLeadCoeff A : ℂ)⁻¹) *
        y.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩ *
        (1 + mixedSepThetaH Y c₀ Q y) * (1 + mixedSepThetaL Y Q y)⁻¹ := by
    funext y
    unfold mixedSepDelta
    rw [div_eq_mul_inv, div_eq_mul_inv]
  rw [hfun]
  exact (((analyticAt_const.mul (sep_analyticAt_coord _ y0)).mul
    (analyticAt_const.add hθHA)).mul ((analyticAt_const.add hθLA).inv hden))

private theorem sep_analyticAt_zeroClock {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) (c₀ : ℝ) (Q : ℕ) (μ : MixedMonomial)
    (y0 : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n)
    (hord : y0.2 ∈ Y.ordinaryDomain) (hθ : ‖mixedSepThetaL Y Q y0‖ < 1 / 2) :
    AnalyticAt ℂ (fun y => mixedSepZeroClockPart Y c₀ Q μ y) y0 := by
  have hθLA := sep_analyticAt_thetaL Y Q y0 hord
  have hden : (1 : ℂ) + mixedSepThetaL Y Q y0 ≠ 0 := sep_one_add_ne_zero hθ
  unfold mixedSepZeroClockPart
  set lp : ℤ := (μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower
  set ez : ℤ := (μ.detuningPower : ℤ) - μ.inverseDetuningPower
  by_cases hcond : lp ≤ 0 ∧ 0 ≤ ez
  · simp only [hcond]
    have hinv : AnalyticAt ℂ (fun y => (1 + mixedSepThetaL Y Q y)⁻¹) y0 :=
      (analyticAt_const.add hθLA).inv hden
    exact (((sep_analyticAt_coord _ y0).mul hinv).pow _).mul
      ((sep_analyticAt_delta Y c₀ Q y0 hord hθ).pow _)
  · simp only [hcond, ite_false]
    exact analyticAt_const

private theorem sep_analyticAt_clockPart {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) (c₀ : ℝ) (Q : ℕ) (enc : ℚ × ℕ × ℕ → Option (Fin Q))
    (B : ℚ) (μ : MixedMonomial) (y0 : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n)
    (hord : y0.2 ∈ Y.ordinaryDomain) (hθL : ‖mixedSepThetaL Y Q y0‖ < 1 / 2)
    (hθH : ‖mixedSepThetaH Y c₀ Q y0‖ < 1 / 2) :
    AnalyticAt ℂ (fun y => mixedSepClockPart Y c₀ Q enc B μ y) y0 := by
  have hθLA := sep_analyticAt_thetaL Y Q y0 hord
  have hθHA := sep_analyticAt_thetaH Y c₀ Q y0 hord
  have hdenL : (1 : ℂ) + mixedSepThetaL Y Q y0 ≠ 0 := sep_one_add_ne_zero hθL
  have hdenH : (1 : ℂ) + mixedSepThetaH Y c₀ Q y0 ≠ 0 := sep_one_add_ne_zero hθH
  unfold mixedSepClockPart
  set lp : ℤ := (μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower
  set ez : ℤ := (μ.detuningPower : ℤ) - μ.inverseDetuningPower
  cases henc : enc (B, lp.toNat, (-ez).toNat) with
  | none =>
      simp [henc]
      exact analyticAt_const
  | some j =>
      simp only [henc]
      by_cases he : 0 ≤ ez
      · simp only [he, ite_true]
        have hinv : AnalyticAt ℂ (fun y => (1 + mixedSepThetaL Y Q y)⁻¹) y0 :=
          (analyticAt_const.add hθLA).inv hdenL
        exact ((((sep_analyticAt_coord _ y0).mul
          ((analyticAt_const.mul (analyticAt_const.add hθLA)).pow _)).mul
          (((sep_analyticAt_coord _ y0).mul hinv).pow _)).mul
          ((sep_analyticAt_delta Y c₀ Q y0 hord hθL).pow _))
      · simp only [he, ite_false]
        have hinvL : AnalyticAt ℂ (fun y => (1 + mixedSepThetaL Y Q y)⁻¹) y0 :=
          (analyticAt_const.add hθLA).inv hdenL
        have hinvH : AnalyticAt ℂ (fun y => (1 + mixedSepThetaH Y c₀ Q y)⁻¹) y0 :=
          (analyticAt_const.add hθHA).inv hdenH
        have hratio : AnalyticAt ℂ (fun y =>
            ((mixedLeadCoeff A : ℂ) / (mixedDetuningLeadCoeff A c₀ : ℂ) *
              (1 + mixedSepThetaL Y Q y) / (1 + mixedSepThetaH Y c₀ Q y)) ^ (-ez).toNat) y0 := by
          have hfun : (fun y =>
                ((mixedLeadCoeff A : ℂ) / (mixedDetuningLeadCoeff A c₀ : ℂ) *
                  (1 + mixedSepThetaL Y Q y) / (1 + mixedSepThetaH Y c₀ Q y)) ^ (-ez).toNat) =
              fun y => (((mixedLeadCoeff A : ℂ) / (mixedDetuningLeadCoeff A c₀ : ℂ)) *
                (1 + mixedSepThetaL Y Q y) * (1 + mixedSepThetaH Y c₀ Q y)⁻¹) ^ (-ez).toNat := by
            funext y
            rw [div_eq_mul_inv]
          rw [hfun]
          exact (((analyticAt_const.mul (analyticAt_const.add hθLA)).mul hinvH).pow _)
        exact ((((sep_analyticAt_coord _ y0).mul
          ((analyticAt_const.mul (analyticAt_const.add hθLA)).pow _)).mul
          (((sep_analyticAt_coord _ y0).mul hinvL).pow _)).mul hratio)

private def sepTerm {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (R : MixedComplexRecipe S) (c₀ ν : ℝ) (Q : ℕ) (enc : ℚ × ℕ × ℕ → Option (Fin Q))
    (p : ℕ) (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) : ℂ := by
  classical
  exact if (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν ∧
      (R.monomial p).clockPower 1 = 0 ∧ (R.monomial p).inversePower 1 = 0 then
    R.coefficient p (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2
        ((Y.clock 0).value y.2) ((Y.clock 1).value y.2) *
      (if ν = 0 then mixedSepZeroClockPart Y c₀ Q (R.monomial p) y
      else if h : ∃ B : ℚ, (B : ℝ) = (R.monomial p).rate 1 then
        mixedSepClockPart Y c₀ Q enc h.choose (R.monomial p) y else 0)
    else 0

private theorem sep_value_eq {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (R : MixedComplexRecipe S) (c₀ ν : ℝ) (Q : ℕ) (enc : ℚ × ℕ × ℕ → Option (Fin Q))
    (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) :
    mixedSepChargeValue Y R c₀ ν Q enc y = ∑' p : ℕ, sepTerm Y R c₀ ν Q enc p y := by
  unfold mixedSepChargeValue sepTerm
  rfl

private theorem sep_analyticAt_coeff (G : MixedTreeCoefficients S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (Q : ℕ) (p : ℕ)
    (y0 : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n)
    (hord : y0.2 ∈ Y.ordinaryDomain)
    (hbox : (mixedComplexLayout C (fun j => (Y.bounded j).value y0.2)).2 ∈
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius)) :
    AnalyticAt ℂ (fun y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n =>
      (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).coefficient p
        (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2
        ((Y.clock 0).value y.2) ((Y.clock 1).value y.2)) y0 := by
  have hboxG := sep_wideBox_subset_G G hbox
  have hjet := sep_jet_analytic G C c₀ hc₀ hrates hfast word p
  have hAt := hjet.2 ((mixedComplexLayout C (fun j => (Y.bounded j).value y0.2)).2) hboxG
  have hlay := sep_analyticAt_layout Y y0 hord
  refine (hAt.comp_of_eq hlay rfl).congr (Filter.Eventually.of_forall fun y => ?_)
  exact (hjet.1 (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2
    ((Y.clock 0).value y.2) ((Y.clock 1).value y.2)).symm

private theorem sep_analyticAt_term (G : MixedTreeCoefficients S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    {ρ ν : ℝ} (Q : ℕ) (enc : ℚ × ℕ × ℕ → Option (Fin Q))
    (p : ℕ) (y0 : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n)
    (hy0 : y0 ∈ mixedSepWideRoom G Y c₀ Q ρ) :
    AnalyticAt ℂ (fun y => sepTerm Y
      (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν Q enc p y) y0 := by
  classical
  let R := MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)
  have hR : MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀) = R := rfl
  simp only [mixedSepWideRoom] at hy0
  obtain ⟨hord, hbox, hθL, hθH, _, _⟩ := hy0
  have hcoef := sep_analyticAt_coeff G hc₀ hrates hfast word Y Q p y0 hord hbox
  let coef : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n → ℂ := fun y =>
    R.coefficient p (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2
      ((Y.clock 0).value y.2) ((Y.clock 1).value y.2)
  have hcoefR : AnalyticAt ℂ coef y0 := by simpa [coef, hR] using hcoef
  let clk : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n → ℂ := fun y =>
    if ν = 0 then mixedSepZeroClockPart Y c₀ Q (R.monomial p) y
    else if h : ∃ B : ℚ, (B : ℝ) = (R.monomial p).rate 1 then
      mixedSepClockPart Y c₀ Q enc h.choose (R.monomial p) y else 0
  by_cases hf : (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν ∧
      (R.monomial p).clockPower 1 = 0 ∧ (R.monomial p).inversePower 1 = 0
  · have hinner : AnalyticAt ℂ (fun y => coef y * clk y) y0 := by
      by_cases h0 : ν = 0
      · have hfun : clk = fun y => mixedSepZeroClockPart Y c₀ Q (R.monomial p) y := by
          funext y
          simp only [clk, if_pos h0]
        have hmul : (fun y => coef y * clk y) =
            fun y => coef y * mixedSepZeroClockPart Y c₀ Q (R.monomial p) y := by
          funext y
          rw [hfun]
        rw [hmul]
        exact hcoefR.mul (sep_analyticAt_zeroClock Y c₀ Q (R.monomial p) y0 hord hθL)
      · have hrest : clk = fun y =>
            if h : ∃ B : ℚ, (B : ℝ) = (R.monomial p).rate 1 then
              mixedSepClockPart Y c₀ Q enc h.choose (R.monomial p) y else 0 := by
          funext y
          simp only [clk, if_neg h0]
        have hmul : (fun y => coef y * clk y) = fun y => coef y *
            (if h : ∃ B : ℚ, (B : ℝ) = (R.monomial p).rate 1 then
              mixedSepClockPart Y c₀ Q enc h.choose (R.monomial p) y else 0) := by
          funext y
          rw [hrest]
        rw [hmul]
        by_cases hB : ∃ B : ℚ, (B : ℝ) = (R.monomial p).rate 1
        · have hfunB : (fun y => coef y *
              (if h : ∃ B : ℚ, (B : ℝ) = (R.monomial p).rate 1 then
                mixedSepClockPart Y c₀ Q enc h.choose (R.monomial p) y else 0)) =
            fun y => coef y * mixedSepClockPart Y c₀ Q enc hB.choose (R.monomial p) y := by
            funext y
            simp only [dif_pos hB]
          rw [hfunB]
          exact hcoefR.mul
            (sep_analyticAt_clockPart Y c₀ Q enc hB.choose (R.monomial p) y0 hord hθL hθH)
        · have hfunB : (fun y => coef y *
              (if h : ∃ B : ℚ, (B : ℝ) = (R.monomial p).rate 1 then
                mixedSepClockPart Y c₀ Q enc h.choose (R.monomial p) y else 0)) =
            fun y => coef y * 0 := by
            funext y
            simp only [dif_neg hB]
          rw [hfunB]
          exact hcoefR.mul analyticAt_const
    refine hinner.congr (Filter.Eventually.of_forall fun y => ?_)
    unfold sepTerm
    simp only [hR, coef, clk]
    split_ifs <;> first | rfl | (exfalso; tauto)
  · refine (analyticAt_const : AnalyticAt ℂ
        (fun _ : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n => (0 : ℂ)) y0).congr
      (Filter.Eventually.of_forall fun y => ?_)
    unfold sepTerm
    simp only [hR]
    split_ifs <;> first | rfl | (exfalso; tauto)

private theorem sep_isOpen_slotBound (Q : ℕ) (M : ℝ) :
    IsOpen {y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n |
      ∀ t : Fin (Q + 2 * m + 2), t.val < Q → ‖y.1 t‖ < M} := by
  have hset : {y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n |
      ∀ t : Fin (Q + 2 * m + 2), t.val < Q → ‖y.1 t‖ < M} =
      ⋂ t : Fin (Q + 2 * m + 2),
        {y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n | t.val < Q → ‖y.1 t‖ < M} := by
    ext y
    simp
  rw [hset]
  refine isOpen_iInter_of_finite ?_
  intro t
  by_cases ht : t.val < Q
  · simp only [ht, true_implies]
    exact isOpen_lt (continuous_norm.comp ((continuous_apply t).comp continuous_fst)) continuous_const
  · simp only [ht, false_implies]
    exact isOpen_univ

private theorem sep_exists_slotBound (Q : ℕ)
    (y0 : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : Fin (Q + 2 * m + 2), t.val < Q → ‖y0.1 t‖ < M := by
  refine ⟨1 + ∑ s : Fin (Q + 2 * m + 2), ‖y0.1 s‖, ?_, fun t _ => ?_⟩
  · have hsum := Finset.sum_nonneg
      (s := (Finset.univ : Finset (Fin (Q + 2 * m + 2))))
      (f := fun s => ‖y0.1 s‖) (fun s _ => norm_nonneg (y0.1 s))
    linarith
  · have hle := Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin (Q + 2 * m + 2))))
      (f := fun s => ‖y0.1 s‖) (fun s _ => norm_nonneg (y0.1 s)) (Finset.mem_univ t)
    linarith

/-- Compare a positive power of `ρ/8` with the separated series in the exponent. -/
private theorem sep_geom_series {ρ : ℝ} (hρ : 0 < ρ) {m n L : ℕ} (hmn : m ≤ n)
    (hgap : n - m ≤ L) :
    (ρ / 8) ^ m / ρ ^ n ≤ (max (1 : ℝ) (8 / ρ)) ^ L * (1 / 8) ^ n := by
  rw [sep_geom_identity hρ hmn]
  have hx : (0 : ℝ) ≤ 8 / ρ := div_nonneg (by norm_num) hρ.le
  have hpow := sep_pow_le_max (8 / ρ) hx (n - m) L hgap
  exact mul_le_mul_of_nonneg_right hpow (pow_nonneg (by norm_num) _)

/-- A nonnegative integer below `N - 1` has `toNat` at most `N`. -/
private theorem sep_toNat_of_pred {e : ℤ} {L : ℕ} (he : e ≤ (L : ℤ) - 1) :
    e.toNat ≤ L := by
  by_cases h : 0 ≤ e
  · have hcast : (e.toNat : ℤ) = e := Int.toNat_of_nonneg h
    have h1 : (e.toNat : ℤ) + 1 ≤ (L : ℤ) := by
      rw [hcast]
      linarith
    have hnat : e.toNat + 1 ≤ L := by exact_mod_cast h1
    omega
  · rw [Int.toNat_eq_zero.mpr (le_of_not_ge h)]
    exact Nat.zero_le _

/-- The gap of two nonnegative integers at most `L` apart is at most `L` after `toNat`. -/
private theorem sep_toNat_gap {a b : ℤ} {L : ℕ} (hlo : a - (L : ℤ) ≤ b) (hhi : b ≤ a)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : a.toNat - b.toNat ≤ L := by
  have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
  have hb' : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
  have hsum : (a.toNat : ℤ) ≤ (b.toNat : ℤ) + (L : ℤ) := by
    rw [ha', hb']
    linarith
  have hnat : a.toNat ≤ b.toNat + L := by exact_mod_cast hsum
  omega

/-- `(A + L + 2n)^{2L}` is absorbed by `(max(A + L, 2) · (n + 1))^{2L}`. -/
private theorem sep_poly_absorb (A : ℝ) (hA : 0 ≤ A) (n L : ℕ) :
    (A + (L : ℝ) + 2 * (n : ℝ)) ^ (2 * L) ≤
      (max (A + (L : ℝ)) 2) ^ (2 * L) * ((n : ℝ) + 1) ^ (2 * L) := by
  have htail := sep_tail_absorb (A + (L : ℝ)) n
  have hL : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnn : (0 : ℝ) ≤ A + (L : ℝ) + 2 * (n : ℝ) := by linarith
  have hpow := pow_le_pow_left₀ hnn htail (2 * L)
  have hmul : (max (A + (L : ℝ)) 2 * ((n : ℝ) + 1)) ^ (2 * L) =
      (max (A + (L : ℝ)) 2) ^ (2 * L) * ((n : ℝ) + 1) ^ (2 * L) := mul_pow _ _ _
  exact hpow.trans (le_of_eq hmul)

/-- The same absorption, written against the separated series. -/
private theorem sep_poly_series (A : ℝ) (hA : 0 ≤ A) (n L : ℕ) :
    (A + (L : ℝ) + 2 * (n : ℝ)) ^ (2 * L) * (1 / 8 : ℝ) ^ n ≤
      (max (A + (L : ℝ)) 2) ^ (2 * L) * sepSeries (2 * L) n := by
  have hpoly := sep_poly_absorb A hA n L
  have hnn : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ n := pow_nonneg (by norm_num) _
  unfold sepSeries
  calc (A + (L : ℝ) + 2 * (n : ℝ)) ^ (2 * L) * (1 / 8) ^ n
      ≤ (max (A + (L : ℝ)) 2) ^ (2 * L) * ((n : ℝ) + 1) ^ (2 * L) * (1 / 8) ^ n :=
        mul_le_mul_of_nonneg_right hpoly hnn
    _ = (max (A + (L : ℝ)) 2) ^ (2 * L) *
        (((n : ℝ) + 1) ^ (2 * L) * (1 / 8) ^ n) := by rw [mul_assoc]

/-- On a short negative tail the series is at least `8^{-L}`, so `8^L` restores a unit. -/
private theorem sep_eight_series {n L : ℕ} (hn : n ≤ L) :
    (1 : ℝ) ≤ (8 : ℝ) ^ L * sepSeries (2 * L) n := by
  have h := sep_series_at_least hn
  have hone : (8 : ℝ) ^ L * (1 / 8) ^ L = 1 := by
    rw [← mul_pow]
    norm_num
  have hmul := mul_le_mul_of_nonneg_left h (pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) L)
  rw [hone] at hmul
  exact hmul

/-- The slope contribution of a separated monomial, once `|B| ≤ K₀ ν`. -/
private theorem sep_rate_le (c₀ ν : ℝ) (K₀ : ℝ) (B : ℚ) (hc₀ : 0 ≤ c₀)
    (hB : |(B : ℝ)| ≤ K₀ * ν) :
    |ν - (B : ℝ) * c₀| + |(B : ℝ)| ≤ |ν| + (K₀ * ν) * (c₀ + 1) := by
  have hBc : |(B : ℝ) * c₀| = |(B : ℝ)| * c₀ := by
    rw [abs_mul, abs_of_nonneg hc₀]
  have hBν : |(B : ℝ)| * c₀ ≤ (K₀ * ν) * c₀ := mul_le_mul_of_nonneg_right hB hc₀
  have htri : |ν - (B : ℝ) * c₀| ≤ |ν| + |(B : ℝ) * c₀| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le ν (-((B : ℝ) * c₀))
  calc |ν - (B : ℝ) * c₀| + |(B : ℝ)|
      ≤ |ν| + |(B : ℝ) * c₀| + |(B : ℝ)| := by linarith
    _ = |ν| + |(B : ℝ)| * c₀ + |(B : ℝ)| := by rw [hBc]
    _ ≤ |ν| + (K₀ * ν) * c₀ + K₀ * ν := by linarith
    _ = |ν| + (K₀ * ν) * (c₀ + 1) := by ring

/-- `|l - e| + |e| ≤ 3A` when both `l` and `e` are bounded by `A`. -/
private theorem sep_abs_pair_le (l A : ℕ) (e : ℤ) (hl : l ≤ A)
    (he1 : -(A : ℤ) ≤ e) (he2 : e ≤ (A : ℤ)) :
    |((l : ℤ) - e : ℝ)| + |(e : ℝ)| ≤ 3 * (A : ℝ) := by
  have hcast : |((l : ℤ) - e : ℝ)| = |(l : ℝ) - (e : ℝ)| := by
    apply congrArg abs
    push_cast
    ring
  have heAbs : |(e : ℝ)| ≤ (A : ℝ) := by
    have hlo : (-(A : ℝ)) ≤ (e : ℝ) := by exact_mod_cast he1
    have hhi : (e : ℝ) ≤ (A : ℝ) := by exact_mod_cast he2
    exact abs_le.mpr ⟨hlo, hhi⟩
  have hlA : (l : ℝ) ≤ (A : ℝ) := by exact_mod_cast hl
  have hpair : |((l : ℤ) - e : ℝ)| ≤ (A : ℝ) + |(e : ℝ)| := by
    rw [hcast]
    have htri := abs_sub (l : ℝ) (e : ℝ)
    have hl0 : |(l : ℝ)| = (l : ℝ) := abs_of_nonneg (Nat.cast_nonneg l)
    linarith
  linarith

/-- For a nonnegative detuning exponent the monomial weight grows at most linearly in `e₊`. -/
private theorem sep_mono_pos_le (c₀ ν : ℝ) (K₀ : ℝ) (B : ℚ) (l : ℕ) (e : ℤ)
    (A : ℕ) (hc₀ : 0 ≤ c₀) (hB : |(B : ℝ)| ≤ K₀ * ν) (hl : l ≤ A) (he : 0 ≤ e) :
    1 + |ν - (B : ℝ) * c₀| + |(B : ℝ)| + |c₀| + |((l : ℤ) - e : ℝ)| + |(e : ℝ)| ≤
      1 + |ν| + (K₀ * ν) * (c₀ + 1) + |c₀| + (A : ℝ) + 2 * (e.toNat : ℝ) := by
  have hrate := sep_rate_le c₀ ν K₀ B hc₀ hB
  have heabs := sep_toNat_abs e
  have hneg0 : (-e).toNat = 0 := Int.toNat_eq_zero.mpr (neg_nonpos.mpr he)
  have heq : (e.toNat : ℝ) = |(e : ℝ)| := by
    have h0 : ((-e).toNat : ℝ) = 0 := by simp [hneg0]
    rw [h0, add_zero] at heabs
    exact heabs
  have hcast : |((l : ℤ) - e : ℝ)| = |(l : ℝ) - (e : ℝ)| := by
    apply congrArg abs
    push_cast
    ring
  have hlA : (l : ℝ) ≤ (A : ℝ) := by exact_mod_cast hl
  have hpair : |((l : ℤ) - e : ℝ)| + |(e : ℝ)| ≤ (A : ℝ) + 2 * (e.toNat : ℝ) := by
    rw [hcast]
    have htri := abs_sub (l : ℝ) (e : ℝ)
    have hl0 : |(l : ℝ)| = (l : ℝ) := abs_of_nonneg (Nat.cast_nonneg l)
    rw [← heq]
    linarith
  linarith

/-- A crude monomial weight when the detuning exponent may be negative. -/
private theorem sep_mono_crude_le (c₀ ν : ℝ) (K₀ : ℝ) (B : ℚ) (l : ℕ) (e : ℤ)
    (A : ℕ) (hc₀ : 0 ≤ c₀) (hB : |(B : ℝ)| ≤ K₀ * ν) (hl : l ≤ A)
    (he1 : -(A : ℤ) ≤ e) (he2 : e ≤ (A : ℤ)) :
    1 + |ν - (B : ℝ) * c₀| + |(B : ℝ)| + |c₀| + |((l : ℤ) - e : ℝ)| + |(e : ℝ)| ≤
      1 + |ν| + (K₀ * ν) * (c₀ + 1) + |c₀| + 3 * (A : ℝ) := by
  have hrate := sep_rate_le c₀ ν K₀ B hc₀ hB
  have hpair := sep_abs_pair_le l A e hl he1 he2
  linarith

/-- A nonzero jet coefficient of charge `ν` has its base index in the separated window, and the
jet clock exponents stay within the slot cut. -/
private theorem sep_window (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (word : List (Fin a)) {ν : ℝ} (hν : 0 ≤ ν) (p : ℕ) (K₀ : ℝ)
    (hK₀ : ∀ (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)),
      |((T.cost g).2 : ℝ)| ≤ K₀ * mixedMainCost T.cost c₀ g)
    (hcoeff : (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).coefficient p ≠ 0)
    (hcharge : ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 0 +
      c₀ * ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 1 = ν) :
    ∃ i : MixedSeparatedIndex S c₀,
      mixedSeparatedNumbering S c₀ i = p / 11 ^ word.length ∧
      (sepLp ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p)).toNat ≤
        sepAMax S ν word.length ∧
      (-(sepLp ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p))).toNat ≤
        2 * word.length ∧
      (-(sepEz ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p))).toNat ≤
        sepAMax S ν word.length ∧
      sepEz ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p) ≤
        sepEz ((mixedSeparatedComplexRecipe S c₀).monomial (p / 11 ^ word.length)) ∧
      sepEz ((mixedSeparatedComplexRecipe S c₀).monomial (p / 11 ^ word.length)) -
          (word.length : ℤ) ≤
        sepEz ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p) ∧
      ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).rate 1 =
        ((mixedSeparatedComplexRecipe S c₀).monomial (p / 11 ^ word.length)).rate 1 ∧
      (i = none ∨
        ∃ (νi : mixedTreeChargeSet S c₀) (B : ℚ) (l : ℕ) (e : ℤ),
          i = some ⟨νi, B, l, e⟩ ∧
          (νi : ℝ) = ν ∧
          B ∈ sepSlopes c₀ hc₀ hrates ν ∧
          l ≤ sepAMax S ν word.length ∧
          -(sepAMax S ν word.length : ℤ) ≤ e ∧
          sepLp ((mixedSeparatedComplexRecipe S c₀).monomial (p / 11 ^ word.length)) = (l : ℤ) ∧
          sepEz ((mixedSeparatedComplexRecipe S c₀).monomial (p / 11 ^ word.length)) = e ∧
          |(B : ℝ)| ≤ K₀ * ν) := by
  classical
  let R0 := mixedSeparatedComplexRecipe S c₀
  let R := MixedComplexRecipe.jet C word R0
  let q := p / 11 ^ word.length
  let μ := R.monomial p
  let μ0 := R0.monomial q
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hcoeff
  obtain ⟨oL, hx⟩ := Function.ne_iff.mp hx
  obtain ⟨oW, hx⟩ := Function.ne_iff.mp hx
  have hnot : ¬ ∀ y aL aW, R0.coefficient q y aL aW = 0 := by
    intro hall
    exact hx (sep_jet_coeff_zero C word R0 hall x oL oW)
  rcases sep_base_coeff_dichotomy c₀ q with hall | ⟨i, hi⟩
  · exact (hnot hall).elim
  have hmon0 : μ0 = mixedSeparatedMonomial c₀ i := by
    simpa [μ0, R0, q, hi] using sep_recipe_monomial_of_index c₀ i
  obtain ⟨hL, hH, hr, _hs⟩ := sep_jet_net_bounds C word R0 p
  have hrate : μ.rate = μ0.rate := by simpa [μ, μ0, R, R0, q] using hr
  have hcharge0 : μ0.rate 0 + c₀ * μ0.rate 1 = ν := by
    rw [← hrate]
    simpa [μ, R] using hcharge
  have hAmaxL : word.length ≤ sepAMax S ν word.length := by
    unfold sepAMax
    omega
  have hez_le : sepEz μ ≤ sepEz μ0 := by
    unfold sepEz
    exact hH.2
  have hez_gap : sepEz μ0 - (word.length : ℤ) ≤ sepEz μ := by
    unfold sepEz
    exact hH.1
  have hrate1 : μ.rate 1 = μ0.rate 1 := congr_fun hrate 1
  cases i with
  | none =>
      have hfree := sep_free_powers (S := S) c₀
      rw [← hmon0] at hfree
      obtain ⟨hlp0, hez0, _hr0, _hr1, _hc1, _hi1⟩ := hfree
      have ha0 : sepLp μ ≤ 0 := by
        have hle := (sep_lp_le_base (μb := μ0) (μj := μ) hL hH).1
        rw [hlp0] at hle
        exact hle
      have ha : (sepLp μ).toNat = 0 := le_antisymm (sep_toNat_le ha0) (Nat.zero_le _)
      have ha_le : (sepLp μ).toNat ≤ sepAMax S ν word.length := by
        rw [ha]
        exact Nat.zero_le _
      have hnegLp : (-(sepLp μ)).toNat ≤ 2 * word.length := by
        have hlo := (sep_lp_le_base (μb := μ0) (μj := μ) hL hH).2.1
        rw [hlp0] at hlo
        have hneg : -(sepLp μ) ≤ (2 * word.length : ℤ) := by linarith
        exact sep_toNat_le hneg
      have hτz : -(sepEz μ) ≤ (sepAMax S ν word.length : ℤ) := by
        have hlo := hez_gap
        rw [hez0] at hlo
        have hLcast : (word.length : ℤ) ≤ (sepAMax S ν word.length : ℤ) := by
          exact_mod_cast hAmaxL
        linarith
      have hτ : (-(sepEz μ)).toNat ≤ sepAMax S ν word.length := sep_toNat_le hτz
      refine ⟨none, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl rfl⟩
      · simpa [q] using hi
      · simpa [μ] using ha_le
      · simpa [μ] using hnegLp
      · simpa [μ] using hτ
      · simpa [μ, μ0] using hez_le
      · simpa [μ, μ0] using hez_gap
      · simpa [μ, μ0] using hrate1
  | some v =>
      obtain ⟨νi, B, l, e⟩ := v
      have hpow := sep_separated_powers c₀ νi B l e
      rw [← hmon0] at hpow
      obtain ⟨_hnL, hnH, hlpb, hr0, hr1, _hslope, _hc1, _hi1⟩ := hpow
      have hνi : (νi : ℝ) = ν := by
        have hcalc : μ0.rate 0 + c₀ * μ0.rate 1 = (νi : ℝ) := by
          rw [hr0, hr1]
          ring
        exact hcalc.symm.trans hcharge0
      obtain ⟨T0, hT0⟩ := νi.property
      have hν0 : 0 ≤ (νi : ℝ) := mixedMainCharge_nonneg hrates hc₀.le T0 hT0
      have hν0' : 0 ≤ ν := hν
      have hnefun : R0.coefficient q ≠ (0 : MixedCoefficientPoint S → ℂ → ℂ → ℂ) := by
        intro hz
        apply hnot
        intro y aL aW
        exact congr_fun (congr_fun (congr_fun hz y) aL) aW
      obtain ⟨y, hy⟩ := Function.ne_iff.mp hnefun
      obtain ⟨aL, hy⟩ := Function.ne_iff.mp hy
      obtain ⟨aW, hy⟩ := Function.ne_iff.mp hy
      have hsumne : mixedTreeSeparatedSum c₀ (νi : ℝ) B l e y ≠ 0 := by
        have hcoe := sep_recipe_coeff_of_index c₀ (some ⟨νi, B, l, e⟩) y aL aW
        rw [hi] at hcoe
        simpa [R0, q] using hcoe.symm.trans_ne hy
      obtain ⟨T, _hTν, hl, he, hj⟩ :=
        sep_live_index_bounds c₀ νi B l e ⟨y, hsumne⟩
      have hcard : (mixedCollisionCluster T.cost c₀ (νi : ℝ)).card ≤
          ⌊2 * (νi : ℝ) / S.fastLower⌋₊ + 1 :=
        mixedCollisionCluster_card_le S.fastLower_positive T
          (fun g g' => mixedMainCost_pair_lower hrates hfast hc₀.le T g g')
      have hlA : l ≤ sepAMax S ν word.length := by
        have hlf : l ≤ ⌊2 * (νi : ℝ) / S.fastLower⌋₊ := by omega
        unfold sepAMax sepLevel
        rw [max_eq_left hν0', hνi.symm]
        exact hlf.trans (le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
      have hlpj : sepLp μ ≤ (l : ℤ) := by
        have hle := (sep_lp_le_base (μb := μ0) (μj := μ) hL hH).1
        simpa [hlpb] using hle
      have ha : (sepLp μ).toNat ≤ sepAMax S ν word.length := by
        have hle : sepLp μ ≤ (sepAMax S ν word.length : ℤ) := by
          have : (l : ℤ) ≤ (sepAMax S ν word.length : ℤ) := by exact_mod_cast hlA
          linarith
        exact sep_toNat_le hle
      have hτz : -sepNetH μ ≤ (sepAMax S ν word.length : ℤ) := by
        have hlo := hH.1
        rw [hnH] at hlo
        have hcardz : ((mixedCollisionCluster T.cost c₀ (νi : ℝ)).card : ℤ) ≤
            (sepAMax S ν word.length : ℤ) - (word.length : ℤ) := by
          have hcardN : (mixedCollisionCluster T.cost c₀ (νi : ℝ)).card ≤
              ⌊2 * (νi : ℝ) / S.fastLower⌋₊ + 1 := hcard
          have : ⌊2 * (νi : ℝ) / S.fastLower⌋₊ + 1 + word.length = sepAMax S ν word.length := by
            unfold sepAMax sepLevel
            rw [show ν = (νi : ℝ) from hνi.symm, max_eq_left hν0]
          omega
        linarith
      have hτ : (-sepNetH μ).toNat ≤ sepAMax S ν word.length := sep_toNat_le hτz
      have hBslope : B ∈ sepSlopes c₀ hc₀ hrates ν := by
        obtain ⟨j, hjmem, hjB⟩ := hj
        have hmain : mixedMainCost T.cost c₀ j = (νi : ℝ) := by
          simpa [mixedCollisionCluster] using hjmem
        have hin : T.cost j ∈ sepCostSet (S := S) c₀ (sepLevel ν) := by
          refine ⟨T, j, rfl, ?_⟩
          rw [hmain, hνi, sepLevel]
          exact le_max_left _ _
        have hfin : T.cost j ∈ (sepCostSet_finite (S := S) hc₀ hrates (sepLevel ν)).toFinset :=
          (Set.Finite.mem_toFinset _).2 hin
        have himg : B ∈
            (sepCostSet_finite (S := S) hc₀ hrates (sepLevel ν)).toFinset.image Prod.snd := by
          refine Finset.mem_image.mpr ⟨T.cost j, hfin, ?_⟩
          simpa [hjB]
        exact Finset.mem_union.mpr (Or.inl himg)
      have hnegLp : (-(sepLp μ)).toNat ≤ 2 * word.length := by
        have hlo := (sep_lp_le_base (μb := μ0) (μj := μ) hL hH).2.1
        rw [hlpb] at hlo
        have hl0 : (0 : ℤ) ≤ (l : ℤ) := by exact_mod_cast Nat.zero_le l
        have hneg : -(sepLp μ) ≤ (2 * word.length : ℤ) := by linarith
        exact sep_toNat_le hneg
      have hsumEq : ⌊2 * (νi : ℝ) / S.fastLower⌋₊ + 1 + word.length =
          sepAMax S ν word.length := by
        unfold sepAMax sepLevel
        rw [show ν = (νi : ℝ) from hνi.symm, max_eq_left hν0]
      have hcardA : (mixedCollisionCluster T.cost c₀ (νi : ℝ)).card ≤
          sepAMax S ν word.length := by
        have hle := Nat.add_le_add_right hcard word.length
        rw [hsumEq] at hle
        exact (Nat.le_add_right _ _).trans hle
      have heA : -(sepAMax S ν word.length : ℤ) ≤ e := by
        have hneg : -(sepAMax S ν word.length : ℤ) ≤
            -((mixedCollisionCluster T.cost c₀ (νi : ℝ)).card : ℤ) :=
          neg_le_neg (by exact_mod_cast hcardA)
        exact hneg.trans he
      have hBabs : |(B : ℝ)| ≤ K₀ * ν := by
        obtain ⟨j, hjmem, hjB⟩ := hj
        have hmain : mixedMainCost T.cost c₀ j = (νi : ℝ) := by
          simpa [mixedCollisionCluster] using hjmem
        have hleB := hK₀ T j
        rw [hjB, hmain, hνi] at hleB
        exact hleB
      have hlpExplicit :
          sepLp ((mixedSeparatedComplexRecipe S c₀).monomial (p / 11 ^ word.length)) = (l : ℤ) := by
        simpa [μ0, R0, q] using hlpb
      have hezExplicit :
          sepEz ((mixedSeparatedComplexRecipe S c₀).monomial (p / 11 ^ word.length)) = e := by
        unfold sepEz
        simpa [μ0, R0, q] using hnH
      refine ⟨some ⟨νi, B, l, e⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [q] using hi
      · simpa [μ] using ha
      · simpa [μ] using hnegLp
      · simpa [μ, sepEz] using hτ
      · simpa [μ, μ0] using hez_le
      · simpa [μ, μ0] using hez_gap
      · simpa [μ, μ0] using hrate1
      · exact Or.inr ⟨νi, B, l, e, rfl, hνi, hBslope, hlA, heA, hlpExplicit, hezExplicit, hBabs⟩


/-- A power of length at most `N` is at most `(max 1 C) ^ N`. -/
private theorem sep_norm_pow_le (z : ℂ) {C : ℝ} {n N : ℕ}
    (hz : ‖z‖ ≤ C) (hC : 0 ≤ C) (hn : n ≤ N) :
    ‖z ^ n‖ ≤ (max (1 : ℝ) C) ^ N := by
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hz n).trans (sep_pow_le_max C hC n N hn)

private theorem sep_one_le_max_pow (x : ℝ) (n : ℕ) :
    (1 : ℝ) ≤ (max (1 : ℝ) x) ^ n :=
  one_le_pow₀ (le_max_left (1 : ℝ) x)

private theorem sep_toNat_mono {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a.toNat ≤ b.toNat := by
  have hb : 0 ≤ b := le_trans ha hab
  have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
  have hb' : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
  have hle : (a.toNat : ℤ) ≤ (b.toNat : ℤ) := by
    rw [ha', hb']
    exact hab
  exact_mod_cast hle

private theorem sep_word_le_Amax (S : MixedSpec) (ν : ℝ) (L : ℕ) :
    L ≤ sepAMax S ν L := by
  unfold sepAMax
  omega

private theorem sep_mul4_le {a b c d A B C D : ℝ}
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D)
    (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) :
    a * b * c * d ≤ A * B * C * D := by
  have h1 : a * b ≤ A * B := mul_le_mul ha hb hb0 hA0
  have h2 : a * b * c ≤ A * B * C :=
    mul_le_mul h1 hc hc0 (mul_nonneg hA0 hB0)
  exact mul_le_mul h2 hd hd0 (mul_nonneg (mul_nonneg hA0 hB0) hC0)

private theorem sep_leadPow_le {A : PrimitiveFlagMap (.mixed S C) D} {z : ℂ}
    (hz : ‖z‖ < 1 / 2) {n N : ℕ} (hn : n ≤ N) :
    ‖((mixedLeadCoeff A : ℂ) * ((1 : ℂ) + z)) ^ n‖ ≤
      (max (1 : ℝ) ((3 / 2) * mixedLeadCoeff A)) ^ N := by
  have hle := sep_lead_factor_le A hz
  have hC : (0 : ℝ) ≤ (3 / 2) * mixedLeadCoeff A :=
    mul_nonneg (by norm_num) (mixedLeadCoeff_pos A).le
  exact sep_norm_pow_le _ hle hC hn

private theorem sep_h0Pow_le {z h0 : ℂ} {ρ : ℝ} (hz : ‖z‖ < 1 / 2)
    (hh : ‖h0‖ < ρ / 8) (hρ : 0 < ρ) {n N : ℕ} (hn : n ≤ N) :
    ‖(h0 * ((1 : ℂ) + z)⁻¹) ^ n‖ ≤ (max (1 : ℝ) (ρ / 4)) ^ N := by
  have hle : ‖h0 * ((1 : ℂ) + z)⁻¹‖ ≤ ρ / 4 := (sep_h0_factor_lt hz hh hρ).le
  have hC : (0 : ℝ) ≤ ρ / 4 := div_nonneg hρ.le (by norm_num)
  exact sep_norm_pow_le _ hle hC hn

private theorem sep_ratioPow_le {A : PrimitiveFlagMap (.mixed S C) D} {c₀ : ℝ}
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) {zL zH : ℂ}
    (hzL : ‖zL‖ < 1 / 2) (hzH : ‖zH‖ < 1 / 2) {n N : ℕ} (hn : n ≤ N) :
    ‖((mixedLeadCoeff A : ℂ) / (mixedDetuningLeadCoeff A c₀ : ℂ) *
        ((1 : ℂ) + zL) / ((1 : ℂ) + zH)) ^ n‖ ≤
      (max (1 : ℝ) (3 * mixedLeadCoeff A / |mixedDetuningLeadCoeff A c₀|)) ^ N := by
  have hle := sep_ratio_factor_le A hlead hzL hzH
  have hAH : 0 < |mixedDetuningLeadCoeff A c₀| :=
    abs_pos.mpr (sep_detuningLead_ne_zero A hlead)
  have hC : (0 : ℝ) ≤ 3 * mixedLeadCoeff A / |mixedDetuningLeadCoeff A c₀| :=
    div_nonneg (mul_nonneg (by norm_num) (mixedLeadCoeff_pos A).le) hAH.le
  exact sep_norm_pow_le _ hle hC hn

private theorem sep_deltaPow_le {δ : ℂ} {ρ : ℝ} (hδ : ‖δ‖ ≤ ρ / 8) (_hρ : 0 < ρ) (n : ℕ) :
    ‖δ ^ n‖ ≤ (ρ / 8) ^ n := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hδ n

/-- The ordinary clock factor on a wide point, once the jet exponents sit in the slot cut. -/
private theorem sep_clockPart_le {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) (c₀ : ℝ)
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) (Q : ℕ)
    (enc : ℚ × ℕ × ℕ → Option (Fin Q)) (B : ℚ) (μ : MixedMonomial) {ρ : ℝ}
    (hρ : 0 < ρ) (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n)
    (hθL : ‖mixedSepThetaL Y Q y‖ < 1 / 2) (hθH : ‖mixedSepThetaH Y c₀ Q y‖ < 1 / 2)
    (hδ : ‖mixedSepDelta Y c₀ Q y‖ ≤ ρ / 8) (hh : ‖y.1 ⟨Q, by omega⟩‖ < ρ / 8)
    {M : ℝ} (hM : 0 ≤ M) (hslot : ∀ t : Fin (Q + 2 * m + 2), t.val < Q → ‖y.1 t‖ ≤ M)
    {N H : ℕ} (hLead : (sepLp μ).toNat ≤ N) (hH0 : (-(sepLp μ)).toNat ≤ H)
    (hNeg : (-(sepEz μ)).toNat ≤ N) :
    ‖mixedSepClockPart Y c₀ Q enc B μ y‖ ≤
      M * (max (1 : ℝ) ((3 / 2) * mixedLeadCoeff A)) ^ N *
        (max (1 : ℝ) (ρ / 4)) ^ H *
        (if 0 ≤ sepEz μ then (ρ / 8) ^ (sepEz μ).toNat
         else (max (1 : ℝ) (3 * mixedLeadCoeff A / |mixedDetuningLeadCoeff A c₀|)) ^ N) := by
  unfold mixedSepClockPart
  set lp : ℤ := (μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower
  set ez : ℤ := (μ.detuningPower : ℤ) - μ.inverseDetuningPower
  have hlp : lp = sepLp μ := sep_lp_expr μ
  have hez : ez = sepEz μ := sep_ez_expr μ
  set LeadCap : ℝ := (max (1 : ℝ) ((3 / 2) * mixedLeadCoeff A)) ^ N
  set H0Cap : ℝ := (max (1 : ℝ) (ρ / 4)) ^ H
  set RatioCap : ℝ :=
    (max (1 : ℝ) (3 * mixedLeadCoeff A / |mixedDetuningLeadCoeff A c₀|)) ^ N
  set branch : ℝ :=
    if 0 ≤ sepEz μ then (ρ / 8) ^ (sepEz μ).toNat else RatioCap
  have hLead0 : 0 ≤ LeadCap :=
    pow_nonneg (le_trans zero_le_one (le_max_left (1 : ℝ) _)) _
  have hH00 : 0 ≤ H0Cap :=
    pow_nonneg (le_trans zero_le_one (le_max_left (1 : ℝ) _)) _
  have hRatio0 : 0 ≤ RatioCap :=
    pow_nonneg (le_trans zero_le_one (le_max_left (1 : ℝ) _)) _
  have hbranch0 : 0 ≤ branch := by
    by_cases h : 0 ≤ sepEz μ
    · simp only [branch, h, ite_true]
      exact pow_nonneg (div_nonneg hρ.le (by norm_num)) _
    · simp only [branch, h, ite_false]
      exact hRatio0
  cases henc : enc (B, lp.toNat, (-ez).toNat) with
  | none =>
      simp only [henc, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hM hLead0) hH00) hbranch0
  | some j =>
      simp only [henc]
      set slot : ℂ := y.1 ⟨j.val, by omega⟩
      set leadPow : ℂ := ((mixedLeadCoeff A : ℂ) * (1 + mixedSepThetaL Y Q y)) ^ lp.toNat
      set h0Pow : ℂ :=
        (y.1 ⟨Q, by omega⟩ * (1 + mixedSepThetaL Y Q y)⁻¹) ^ (-lp).toNat
      set tail : ℂ :=
        if 0 ≤ ez then mixedSepDelta Y c₀ Q y ^ ez.toNat
        else ((mixedLeadCoeff A : ℂ) / (mixedDetuningLeadCoeff A c₀ : ℂ) *
          (1 + mixedSepThetaL Y Q y) / (1 + mixedSepThetaH Y c₀ Q y)) ^ (-ez).toNat
      have hs : ‖slot‖ ≤ M := by
        have hlt : (⟨j.val, by omega⟩ : Fin (Q + 2 * m + 2)).val < Q := j.isLt
        simpa [slot] using hslot ⟨j.val, by omega⟩ hlt
      have hLeadB : ‖leadPow‖ ≤ LeadCap := by
        have hn : lp.toNat ≤ N := by simpa [hlp] using hLead
        simpa [leadPow, LeadCap] using sep_leadPow_le (z := mixedSepThetaL Y Q y) hθL hn
      have hH0B : ‖h0Pow‖ ≤ H0Cap := by
        have hn : (-lp).toNat ≤ H := by simpa [hlp] using hH0
        simpa [h0Pow, H0Cap] using
          sep_h0Pow_le (z := mixedSepThetaL Y Q y) (h0 := y.1 ⟨Q, by omega⟩) hθL hh hρ hn
      have htail : ‖tail‖ ≤ branch := by
        by_cases he : 0 ≤ ez
        · have hδp := sep_deltaPow_le hδ hρ ez.toNat
          have hge : 0 ≤ sepEz μ := by simpa [hez] using he
          simp only [tail, branch, he, hge, ite_true, hez]
          exact hδp
        · have hn : (-ez).toNat ≤ N := by simpa [hez] using hNeg
          have hrp := sep_ratioPow_le (A := A) hlead
            (zL := mixedSepThetaL Y Q y) (zH := mixedSepThetaH Y c₀ Q y) hθL hθH hn
          have hlt : ¬ 0 ≤ sepEz μ := by simpa [hez] using he
          simp only [tail, branch, he, hlt, ite_false, hez, RatioCap]
          exact hrp
      have hprod :
          ‖slot * leadPow * h0Pow * tail‖ = ‖slot‖ * ‖leadPow‖ * ‖h0Pow‖ * ‖tail‖ := by
        rw [norm_mul, norm_mul, norm_mul]
      rw [hprod]
      exact sep_mul4_le hs hLeadB hH0B htail (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        hM hLead0 hH00

/-- The charge-zero clock factor is the same shape, with the missing slot and lead power absorbed
by `M ≥ 1` and the lead cap. -/
private theorem sep_zeroClock_le {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) (c₀ : ℝ) (Q : ℕ) (μ : MixedMonomial) {ρ : ℝ} (hρ : 0 < ρ)
    (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n)
    (hθL : ‖mixedSepThetaL Y Q y‖ < 1 / 2)
    (hδ : ‖mixedSepDelta Y c₀ Q y‖ ≤ ρ / 8) (hh : ‖y.1 ⟨Q, by omega⟩‖ < ρ / 8)
    {M : ℝ} (hM : 1 ≤ M) {N H : ℕ} (hH0 : (-(sepLp μ)).toNat ≤ H) :
    ‖mixedSepZeroClockPart Y c₀ Q μ y‖ ≤
      M * (max (1 : ℝ) ((3 / 2) * mixedLeadCoeff A)) ^ N *
        (max (1 : ℝ) (ρ / 4)) ^ H *
        (if 0 ≤ sepEz μ then (ρ / 8) ^ (sepEz μ).toNat
         else (max (1 : ℝ) (3 * mixedLeadCoeff A / |mixedDetuningLeadCoeff A c₀|)) ^ N) := by
  unfold mixedSepZeroClockPart
  set lp : ℤ := (μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower
  set ez : ℤ := (μ.detuningPower : ℤ) - μ.inverseDetuningPower
  have hlp : lp = sepLp μ := sep_lp_expr μ
  have hez : ez = sepEz μ := sep_ez_expr μ
  set LeadCap : ℝ := (max (1 : ℝ) ((3 / 2) * mixedLeadCoeff A)) ^ N
  set H0Cap : ℝ := (max (1 : ℝ) (ρ / 4)) ^ H
  set RatioCap : ℝ :=
    (max (1 : ℝ) (3 * mixedLeadCoeff A / |mixedDetuningLeadCoeff A c₀|)) ^ N
  set branch : ℝ :=
    if 0 ≤ sepEz μ then (ρ / 8) ^ (sepEz μ).toNat else RatioCap
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hLead0 : 0 ≤ LeadCap :=
    pow_nonneg (le_trans zero_le_one (le_max_left (1 : ℝ) _)) _
  have hH00 : 0 ≤ H0Cap :=
    pow_nonneg (le_trans zero_le_one (le_max_left (1 : ℝ) _)) _
  have hRatio0 : 0 ≤ RatioCap :=
    pow_nonneg (le_trans zero_le_one (le_max_left (1 : ℝ) _)) _
  have hbranch0 : 0 ≤ branch := by
    by_cases h : 0 ≤ sepEz μ
    · simp only [branch, h, ite_true]
      exact pow_nonneg (div_nonneg hρ.le (by norm_num)) _
    · simp only [branch, h, ite_false]
      exact hRatio0
  have hML : (1 : ℝ) ≤ M * LeadCap := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ M * LeadCap :=
          mul_le_mul hM (sep_one_le_max_pow _ N) zero_le_one hM0
  by_cases hcond : lp ≤ 0 ∧ 0 ≤ ez
  · simp only [hcond, true_and, ite_true]
    rw [norm_mul]
    have hn : (-lp).toNat ≤ H := by simpa [hlp] using hH0
    have hHpow := sep_h0Pow_le (z := mixedSepThetaL Y Q y) (h0 := y.1 ⟨Q, by omega⟩)
      hθL hh hρ hn
    have hDpow := sep_deltaPow_le hδ hρ ez.toNat
    have hpair : ‖(y.1 ⟨Q, by omega⟩ * (1 + mixedSepThetaL Y Q y)⁻¹) ^ (-lp).toNat‖ *
        ‖mixedSepDelta Y c₀ Q y ^ ez.toNat‖ ≤ H0Cap * (ρ / 8) ^ ez.toNat :=
      mul_le_mul (by simpa [H0Cap] using hHpow) hDpow (norm_nonneg _) hH00
    have hge : 0 ≤ sepEz μ := by simpa [hez] using hcond.2
    have hbr : branch =
        (if 0 ≤ sepEz μ then (ρ / 8) ^ (sepEz μ).toNat else RatioCap) := rfl
    rw [hbr, if_pos hge]
    have hpowEq : (ρ / 8) ^ ez.toNat = (ρ / 8) ^ (sepEz μ).toNat := by simp [hez]
    have hpair' : ‖(y.1 ⟨Q, by omega⟩ * (1 + mixedSepThetaL Y Q y)⁻¹) ^ (-lp).toNat‖ *
        ‖mixedSepDelta Y c₀ Q y ^ ez.toNat‖ ≤
        H0Cap * (ρ / 8) ^ (sepEz μ).toNat := by
      simpa [hpowEq] using hpair
    have hd0 : 0 ≤ H0Cap * (ρ / 8) ^ (sepEz μ).toNat :=
      mul_nonneg hH00 (pow_nonneg (div_nonneg hρ.le (by norm_num)) _)
    have hscale := mul_le_mul_of_nonneg_right hML hd0
    have hleft : 1 * (H0Cap * (ρ / 8) ^ (sepEz μ).toNat) =
        H0Cap * (ρ / 8) ^ (sepEz μ).toNat := one_mul _
    have hright : (M * LeadCap) * (H0Cap * (ρ / 8) ^ (sepEz μ).toNat) =
        M * LeadCap * H0Cap * (ρ / 8) ^ (sepEz μ).toNat := by ring
    rw [hleft] at hscale
    rw [hright] at hscale
    exact le_trans hpair' hscale
  · simp only [hcond, ite_false, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hM0 hLead0) hH00) hbranch0

private theorem sep_clock_rhs_nonneg (AL AH ρ M : ℝ) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (ez : ℤ) (N H : ℕ) :
    0 ≤ M * (max (1 : ℝ) ((3 / 2) * AL)) ^ N * (max (1 : ℝ) (ρ / 4)) ^ H *
      (if 0 ≤ ez then (ρ / 8) ^ ez.toNat
       else (max (1 : ℝ) (3 * AL / AH)) ^ N) := by
  have h1 : 0 ≤ (max (1 : ℝ) ((3 / 2) * AL)) ^ N :=
    pow_nonneg (le_trans zero_le_one (le_max_left (1 : ℝ) _)) _
  have h2 : 0 ≤ (max (1 : ℝ) (ρ / 4)) ^ H :=
    pow_nonneg (le_trans zero_le_one (le_max_left (1 : ℝ) _)) _
  have h3 : 0 ≤ if 0 ≤ ez then (ρ / 8) ^ ez.toNat
      else (max (1 : ℝ) (3 * AL / AH)) ^ N := by
    by_cases h : 0 ≤ ez
    · simp only [h, ite_true]
      exact pow_nonneg (div_nonneg hρ.le (by norm_num)) _
    · simp only [h, ite_false]
      exact pow_nonneg (le_trans zero_le_one (le_max_left (1 : ℝ) _)) _
  exact mul_nonneg (mul_nonneg (mul_nonneg hM h1) h2) h3

open Classical in
/-- Either clock factor, ordinary or charge zero, is at most the slot cut. -/
private theorem sep_clk_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) (c₀ : ℝ)
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) (Q : ℕ)
    (enc : ℚ × ℕ × ℕ → Option (Fin Q)) (μ : MixedMonomial) {ρ : ℝ} (hρ : 0 < ρ)
    (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n)
    (hθL : ‖mixedSepThetaL Y Q y‖ < 1 / 2) (hθH : ‖mixedSepThetaH Y c₀ Q y‖ < 1 / 2)
    (hδ : ‖mixedSepDelta Y c₀ Q y‖ ≤ ρ / 8) (hh : ‖y.1 ⟨Q, by omega⟩‖ < ρ / 8)
    {M : ℝ} (hM : 1 ≤ M) (hslot : ∀ t : Fin (Q + 2 * m + 2), t.val < Q → ‖y.1 t‖ ≤ M)
    {N H : ℕ} (hLead : (sepLp μ).toNat ≤ N) (hH0 : (-(sepLp μ)).toNat ≤ H)
    (hNeg : (-(sepEz μ)).toNat ≤ N) (ν : ℝ) :
    ‖(if ν = 0 then mixedSepZeroClockPart Y c₀ Q μ y
      else if h : ∃ B : ℚ, (B : ℝ) = μ.rate 1 then
        mixedSepClockPart Y c₀ Q enc h.choose μ y else 0)‖ ≤
      M * (max (1 : ℝ) ((3 / 2) * mixedLeadCoeff A)) ^ N *
        (max (1 : ℝ) (ρ / 4)) ^ H *
        (if 0 ≤ sepEz μ then (ρ / 8) ^ (sepEz μ).toNat
         else (max (1 : ℝ) (3 * mixedLeadCoeff A / |mixedDetuningLeadCoeff A c₀|)) ^ N) := by
  by_cases h0 : ν = 0
  · simp only [if_pos h0]
    exact sep_zeroClock_le Y c₀ Q μ hρ y hθL hδ hh hM hH0
  · simp only [if_neg h0]
    by_cases hB : ∃ B : ℚ, (B : ℝ) = μ.rate 1
    · simp only [dif_pos hB]
      exact sep_clockPart_le Y c₀ hlead Q enc hB.choose μ hρ y hθL hθH hδ hh
        (le_trans zero_le_one hM) hslot hLead hH0 hNeg
    · simp only [dif_neg hB, norm_zero]
      exact sep_clock_rhs_nonneg _ _ ρ M hρ (le_trans zero_le_one hM) (sepEz μ) N H

private theorem sep_pos_arith
    {Kc Cidx Lead H0 Geom MonoPow M tree ρ pow : ℝ} {m n L : ℕ}
    (hKc : 0 ≤ Kc) (hCidx : 0 ≤ Cidx) (hLead : 0 ≤ Lead) (hH0 : 0 ≤ H0)
    (hGeom : 0 ≤ Geom) (hMono : 0 ≤ MonoPow) (hM : 0 ≤ M)
    (htree : 0 < tree) (hρ : 0 < ρ) (hpow0 : 0 ≤ pow)
    (hpow : pow * (1 / 8 : ℝ) ^ n ≤ MonoPow * sepSeries (2 * L) n)
    (hgeom : (ρ / 8) ^ m / ρ ^ n ≤ Geom * (1 / 8 : ℝ) ^ n) :
    (Kc * pow * (Cidx / ρ ^ n) / tree ^ L) * (M * Lead * H0 * (ρ / 8) ^ m) ≤
      (Kc * Cidx * Lead * H0 * MonoPow * Geom / tree ^ L) * M *
        sepSeries (2 * L) n := by
  have ht : 0 < tree ^ L := pow_pos htree L
  have hr : 0 < ρ ^ n := pow_pos hρ n
  have hconst0 : 0 ≤ Kc * Cidx * M * Lead * H0 / tree ^ L :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKc hCidx) hM) hLead) hH0)
      (pow_pos htree L).le
  have hmid : pow * ((ρ / 8) ^ m / ρ ^ n) ≤ MonoPow * Geom * sepSeries (2 * L) n := by
    have h1 : pow * ((ρ / 8) ^ m / ρ ^ n) ≤ pow * (Geom * (1 / 8) ^ n) :=
      mul_le_mul_of_nonneg_left hgeom hpow0
    have h1' : pow * (Geom * (1 / 8) ^ n) = Geom * (pow * (1 / 8) ^ n) := by ring
    have h2 : Geom * (pow * (1 / 8) ^ n) ≤ Geom * (MonoPow * sepSeries (2 * L) n) :=
      mul_le_mul_of_nonneg_left hpow hGeom
    have h2' : Geom * (MonoPow * sepSeries (2 * L) n) =
        MonoPow * Geom * sepSeries (2 * L) n := by ring
    exact le_trans h1 (le_trans (le_of_eq h1') (le_trans h2 (le_of_eq h2')))
  have hL :
      (Kc * pow * (Cidx / ρ ^ n) / tree ^ L) * (M * Lead * H0 * (ρ / 8) ^ m) =
        (Kc * Cidx * M * Lead * H0 / tree ^ L) * (pow * ((ρ / 8) ^ m / ρ ^ n)) := by
    field_simp
  have hR :
      (Kc * Cidx * Lead * H0 * MonoPow * Geom / tree ^ L) * M * sepSeries (2 * L) n =
        (Kc * Cidx * M * Lead * H0 / tree ^ L) *
          (MonoPow * Geom * sepSeries (2 * L) n) := by
    field_simp
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_left hmid hconst0

private theorem sep_neg_arith
    {Kc Cidx Inv Lead H0 Ratio MonoPow M tree ρ pow : ℝ} {n L : ℕ}
    (hKc : 0 ≤ Kc) (hCidx : 0 ≤ Cidx) (hInv : 0 ≤ Inv) (hLead : 0 ≤ Lead)
    (hH0 : 0 ≤ H0) (hRatio : 0 ≤ Ratio) (hMono : 0 ≤ MonoPow) (hM : 0 ≤ M)
    (htree : 0 < tree) (hρ : 0 < ρ) (hpow0 : 0 ≤ pow)
    (hpow : pow ≤ MonoPow) (hinv : 1 / ρ ^ n ≤ Inv) (hn : n ≤ L) :
    (Kc * pow * (Cidx / ρ ^ n) / tree ^ L) * (M * Lead * H0 * Ratio) ≤
      ((Kc * Cidx * Inv * MonoPow * Lead * H0 * Ratio / tree ^ L) * (8 : ℝ) ^ L) *
        M * sepSeries (2 * L) n := by
  have ht : 0 < tree ^ L := pow_pos htree L
  have hr : 0 < ρ ^ n := pow_pos hρ n
  have hconst0 : 0 ≤ Kc * Cidx * M * Lead * H0 * Ratio / tree ^ L :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKc hCidx) hM) hLead)
      hH0) hRatio) (pow_pos htree L).le
  have hfrac : pow / ρ ^ n ≤ MonoPow * Inv := by
    have hdiv : pow / ρ ^ n = pow * (1 / ρ ^ n) := by rw [div_eq_mul_inv, ← one_div]
    rw [hdiv]
    exact mul_le_mul hpow hinv (div_nonneg zero_le_one hr.le) hMono
  have hInner :
      (Kc * pow * (Cidx / ρ ^ n) / tree ^ L) * (M * Lead * H0 * Ratio) ≤
        (Kc * Cidx * Inv * MonoPow * Lead * H0 * Ratio / tree ^ L) * M := by
    have hL :
        (Kc * pow * (Cidx / ρ ^ n) / tree ^ L) * (M * Lead * H0 * Ratio) =
          (Kc * Cidx * M * Lead * H0 * Ratio / tree ^ L) * (pow / ρ ^ n) := by
      field_simp
    have hR :
        (Kc * Cidx * Inv * MonoPow * Lead * H0 * Ratio / tree ^ L) * M =
          (Kc * Cidx * M * Lead * H0 * Ratio / tree ^ L) * (MonoPow * Inv) := by
      field_simp
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hfrac hconst0
  have hunit : (Kc * Cidx * Inv * MonoPow * Lead * H0 * Ratio / tree ^ L) * M ≤
      ((Kc * Cidx * Inv * MonoPow * Lead * H0 * Ratio / tree ^ L) * (8 : ℝ) ^ L) *
        M * sepSeries (2 * L) n := by
    set Inner : ℝ := Kc * Cidx * Inv * MonoPow * Lead * H0 * Ratio / tree ^ L
    have hbase : (1 : ℝ) ≤ (8 : ℝ) ^ L * sepSeries (2 * L) n := sep_eight_series hn
    have hnn : 0 ≤ Inner * M := by
      have hI : 0 ≤ Inner := by
        simp only [Inner]
        exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg hKc hCidx) hInv) hMono) hLead) hH0) hRatio) ht.le
      exact mul_nonneg hI hM
    have hmul := mul_le_mul_of_nonneg_left hbase hnn
    rw [mul_one] at hmul
    have heq : (Inner * M) * ((8 : ℝ) ^ L * sepSeries (2 * L) n) =
        (Inner * (8 : ℝ) ^ L) * M * sepSeries (2 * L) n := by ring
    rw [heq] at hmul
    simpa [Inner] using hmul
  exact le_trans hInner hunit

private theorem sep_free_arith
    {Kc Cfree Lead H0 Ratio MonoPow M tree pow : ℝ} {L : ℕ}
    (hKc : 0 ≤ Kc) (hCfree : 0 ≤ Cfree) (hLead : 0 ≤ Lead) (hH0 : 0 ≤ H0)
    (hRatio : 0 ≤ Ratio) (hMono : 0 ≤ MonoPow) (hM : 0 ≤ M) (htree : 0 < tree)
    (hpow0 : 0 ≤ pow) (hpow : pow ≤ MonoPow) :
    (Kc * pow * Cfree / tree ^ L) * (M * Lead * H0 * Ratio) ≤
      (Kc * Cfree * Lead * H0 * Ratio * MonoPow / tree ^ L) * M := by
  have ht : 0 < tree ^ L := pow_pos htree L
  have hconst0 : 0 ≤ Kc * Cfree * M * Lead * H0 * Ratio / tree ^ L :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKc hCfree) hM) hLead)
      hH0) hRatio) (pow_pos htree L).le
  have hL :
      (Kc * pow * Cfree / tree ^ L) * (M * Lead * H0 * Ratio) =
        (Kc * Cfree * M * Lead * H0 * Ratio / tree ^ L) * pow := by
    field_simp
  have hR :
      (Kc * Cfree * Lead * H0 * Ratio * MonoPow / tree ^ L) * M =
        (Kc * Cfree * M * Lead * H0 * Ratio / tree ^ L) * MonoPow := by
    field_simp
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_left hpow hconst0

private theorem sep_inv_pow_le {ρ : ℝ} (hρ : 0 < ρ) {n L : ℕ} (hn : n ≤ L) :
    (1 : ℝ) / ρ ^ n ≤ (max (1 : ℝ) (1 / ρ)) ^ L := by
  have hbase : (0 : ℝ) ≤ 1 / ρ := div_nonneg zero_le_one hρ.le
  have hpow := sep_pow_le_max (1 / ρ) hbase n L hn
  have heq : (1 / ρ) ^ n = 1 / ρ ^ n := by
    rw [div_pow, one_pow]
  simpa [heq] using hpow

private theorem sep_scale_cap {a c Cap M w : ℝ} (hc : c ≤ Cap) (hM : 0 ≤ M) (hw : 0 ≤ w)
    (hle : a ≤ c * M * w) : a ≤ Cap * M * w :=
  hle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hM) hw)

set_option maxHeartbeats 2000000 in
/-- On the wide room, each separated charge term is at most a constant times the slot-cut majorant. -/
private theorem sep_term_le (G : MixedTreeCoefficients S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) {ν : ℝ} (hν : 0 ≤ ν) (Q : ℕ)
    (enc : ℚ × ℕ × ℕ → Option (Fin Q)) :
    ∃ Cap : ℝ, 0 ≤ Cap ∧ ∀ (M : ℝ), 1 ≤ M → ∀ p : ℕ,
      ∀ y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n,
        y ∈ mixedSepWideRoom G Y c₀ Q (sepRho c₀ hc₀ hrates hfast ν / 16) →
        (∀ t : Fin (Q + 2 * m + 2), t.val < Q → ‖y.1 t‖ ≤ M) →
        ‖sepTerm Y (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀))
            c₀ ν Q enc p y‖ ≤
          Cap * M * sepBaseMajorant c₀ hc₀ hrates ν word.length (p / 11 ^ word.length) := by
  classical
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_mixedSlopeCost_bound hc₀ hrates
  obtain ⟨Kc, hKc0, hjetPack⟩ := sep_jet_bound G C hc₀ hrates hfast word.length
  have hρpos : 0 < sepRho c₀ hc₀ hrates hfast ν := sepRho_pos c₀ hc₀ hrates hfast ν
  have htreepos : 0 < sepTreeR G := sepTreeR_pos G
  have hνa : 0 ≤ |ν| := abs_nonneg ν
  have hca : 0 ≤ |c₀| := abs_nonneg c₀
  have hKν : 0 ≤ K₀ * ν := mul_nonneg hK₀0 hν
  have hc1 : 0 ≤ c₀ + 1 := by linarith [hc₀.le]
  have hprod : 0 ≤ (K₀ * ν) * (c₀ + 1) := mul_nonneg hKν hc1
  have hAm0 : 0 ≤ (sepAMax S ν word.length : ℝ) := Nat.cast_nonneg _
  have hL0 : 0 ≤ (word.length : ℝ) := Nat.cast_nonneg _
  let ρ : ℝ := sepRho c₀ hc₀ hrates hfast ν
  have hρdef : ρ = sepRho c₀ hc₀ hrates hfast ν := rfl
  have hρ : 0 < ρ := by simpa [hρdef] using hρpos
  let tree : ℝ := sepTreeR G
  have htreedef : tree = sepTreeR G := rfl
  have htree : 0 < tree := by simpa [htreedef] using htreepos
  have htreeL : 0 < tree ^ word.length := pow_pos htree word.length
  let AL : ℝ := mixedLeadCoeff A
  have hALdef : AL = mixedLeadCoeff A := rfl
  let AH : ℝ := |mixedDetuningLeadCoeff A c₀|
  have hAHdef : AH = |mixedDetuningLeadCoeff A c₀| := rfl
  let Cidx : ℝ := sepK1 c₀ hc₀ hrates hfast ν * mixedContourBase (mixedRoomData S) *
    ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)
  have hCidx : Cidx = sepK1 c₀ hc₀ hrates hfast ν * mixedContourBase (mixedRoomData S) *
      ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ) := rfl
  have hcont : (0 : ℝ) ≤ mixedContourBase (mixedRoomData S) :=
    le_trans zero_le_one (one_le_mixedContourBase (mixedRoomData S))
  have htsum0 : 0 ≤ ∑' T : OrderedMixedTree S,
      G.majorant T / (T.eventCount.factorial : ℝ) :=
    tsum_nonneg fun T => div_nonneg (G.majorant_nonnegative T) (Nat.cast_nonneg _)
  have hK1 : 0 ≤ sepK1 c₀ hc₀ hrates hfast ν := sepK1_nonneg c₀ hc₀ hrates hfast ν
  have hCidx0 : 0 ≤ Cidx := by
    rw [hCidx]
    exact mul_nonneg (mul_nonneg hK1 hcont) htsum0
  let Cfree : ℝ := ‖(S.stateCenter : ℂ)‖ + 3 * (mixedTreeSize G).inputRadius
  have hCfreedef : Cfree =
      ‖(S.stateCenter : ℂ)‖ + 3 * (mixedTreeSize G).inputRadius := rfl
  have hCfree0 : 0 ≤ Cfree := by
    rw [hCfreedef]
    exact add_nonneg (norm_nonneg _)
      (mul_nonneg (by norm_num) (mixedTreeSize G).input_positive.le)
  let A0 : ℝ := 1 + |ν| + (K₀ * ν) * (c₀ + 1) + |c₀| + (sepAMax S ν word.length : ℝ)
  have hA0def : A0 =
      1 + |ν| + (K₀ * ν) * (c₀ + 1) + |c₀| + (sepAMax S ν word.length : ℝ) := rfl
  have hA00 : 0 ≤ A0 := by
    rw [hA0def]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg zero_le_one hνa) hprod) hca) hAm0
  let MonoCap : ℝ := max (A0 + (word.length : ℝ)) 2
  have hMonoCap : MonoCap = max (A0 + (word.length : ℝ)) 2 := rfl
  have hMonoCap0 : 0 ≤ MonoCap := by
    rw [hMonoCap]
    exact le_trans (by norm_num) (le_max_right _ _)
  let MonoNeg : ℝ := 1 + |ν| + (K₀ * ν) * (c₀ + 1) + |c₀| +
    3 * (sepAMax S ν word.length : ℝ) + (word.length : ℝ)
  have hMonoNeg : MonoNeg = 1 + |ν| + (K₀ * ν) * (c₀ + 1) + |c₀| +
      3 * (sepAMax S ν word.length : ℝ) + (word.length : ℝ) := rfl
  have hMonoNeg0 : 0 ≤ MonoNeg := by
    rw [hMonoNeg]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg zero_le_one hνa) hprod) hca)
      (mul_nonneg (by norm_num) hAm0)) hL0
  let MonoFree : ℝ := 2 + |c₀| + (word.length : ℝ)
  have hMonoFree : MonoFree = 2 + |c₀| + (word.length : ℝ) := rfl
  have hMonoFree0 : 0 ≤ MonoFree := by
    rw [hMonoFree]
    exact add_nonneg (add_nonneg (by norm_num) hca) hL0
  let LeadCap : ℝ := (max (1 : ℝ) ((3 / 2) * AL)) ^ sepAMax S ν word.length
  have hLeaddef : LeadCap = (max (1 : ℝ) ((3 / 2) * AL)) ^ sepAMax S ν word.length := rfl
  have hLead0 : 0 ≤ LeadCap := by
    rw [hLeaddef]
    exact pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  let H0Cap : ℝ := (max (1 : ℝ) (ρ / 4)) ^ (2 * word.length)
  have hH0def : H0Cap = (max (1 : ℝ) (ρ / 4)) ^ (2 * word.length) := rfl
  have hH0nonneg : 0 ≤ H0Cap := by
    rw [hH0def]
    exact pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  let RatioCap : ℝ := (max (1 : ℝ) (3 * AL / AH)) ^ sepAMax S ν word.length
  have hRatdef : RatioCap = (max (1 : ℝ) (3 * AL / AH)) ^ sepAMax S ν word.length := rfl
  have hRatio0 : 0 ≤ RatioCap := by
    rw [hRatdef]
    exact pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  let GeomCap : ℝ := (max (1 : ℝ) (8 / ρ)) ^ word.length
  have hGeomdef : GeomCap = (max (1 : ℝ) (8 / ρ)) ^ word.length := rfl
  have hGeom0 : 0 ≤ GeomCap := by
    rw [hGeomdef]
    exact pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  let InvCap : ℝ := (max (1 : ℝ) (1 / ρ)) ^ word.length
  have hInvdef : InvCap = (max (1 : ℝ) (1 / ρ)) ^ word.length := rfl
  have hInv0 : 0 ≤ InvCap := by
    rw [hInvdef]
    exact pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  let MonoPow : ℝ := MonoCap ^ (2 * word.length)
  have hMonoPow : MonoPow = MonoCap ^ (2 * word.length) := rfl
  have hMonoPow0 : 0 ≤ MonoPow := by
    rw [hMonoPow]
    exact pow_nonneg hMonoCap0 _
  let MonoPowNeg : ℝ := MonoNeg ^ (2 * word.length)
  have hMonoPowNeg : MonoPowNeg = MonoNeg ^ (2 * word.length) := rfl
  have hMonoPowNeg0 : 0 ≤ MonoPowNeg := by
    rw [hMonoPowNeg]
    exact pow_nonneg hMonoNeg0 _
  let MonoPowFree : ℝ := MonoFree ^ (2 * word.length)
  have hMonoPowFree : MonoPowFree = MonoFree ^ (2 * word.length) := rfl
  have hMonoPowFree0 : 0 ≤ MonoPowFree := by
    rw [hMonoPowFree]
    exact pow_nonneg hMonoFree0 _
  let CapPos : ℝ :=
    Kc * Cidx * LeadCap * H0Cap * MonoPow * GeomCap / tree ^ word.length
  have hCapPos : CapPos =
      Kc * Cidx * LeadCap * H0Cap * MonoPow * GeomCap / tree ^ word.length := rfl
  have hCapPos0 : 0 ≤ CapPos := by
    rw [hCapPos]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKc0 hCidx0)
      hLead0) hH0nonneg) hMonoPow0) hGeom0) htreeL.le
  let CapNeg : ℝ :=
    (Kc * Cidx * InvCap * MonoPowNeg * LeadCap * H0Cap * RatioCap / tree ^ word.length) *
      (8 : ℝ) ^ word.length
  have hCapNeg : CapNeg =
      (Kc * Cidx * InvCap * MonoPowNeg * LeadCap * H0Cap * RatioCap / tree ^ word.length) *
        (8 : ℝ) ^ word.length := rfl
  have hCapNeg0 : 0 ≤ CapNeg := by
    rw [hCapNeg]
    have hinner : 0 ≤ Kc * Cidx * InvCap * MonoPowNeg * LeadCap * H0Cap * RatioCap /
        tree ^ word.length :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKc0 hCidx0)
        hInv0) hMonoPowNeg0) hLead0) hH0nonneg) hRatio0) htreeL.le
    exact mul_nonneg hinner (pow_nonneg (by norm_num) _)
  let CapFree : ℝ :=
    Kc * Cfree * LeadCap * H0Cap * RatioCap * MonoPowFree / tree ^ word.length
  have hCapFree : CapFree =
      Kc * Cfree * LeadCap * H0Cap * RatioCap * MonoPowFree / tree ^ word.length := rfl
  have hCapFree0 : 0 ≤ CapFree := by
    rw [hCapFree]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKc0 hCfree0)
      hLead0) hH0nonneg) hRatio0) hMonoPowFree0) htreeL.le
  let Cap : ℝ := max CapPos (max CapNeg CapFree)
  have hCap : Cap = max CapPos (max CapNeg CapFree) := rfl
  have hCap0 : 0 ≤ Cap := by
    rw [hCap]
    exact le_trans hCapPos0 (le_max_left _ _)
  have hPosLe : CapPos ≤ Cap := by
    rw [hCap]
    exact le_max_left _ _
  have hNegLe : CapNeg ≤ Cap := by
    rw [hCap]
    exact le_trans (le_max_left CapNeg CapFree) (le_max_right _ _)
  have hFreeLe : CapFree ≤ Cap := by
    rw [hCap]
    exact le_trans (le_max_right CapNeg CapFree) (le_max_right _ _)
  refine ⟨Cap, hCap0, ?_⟩
  intro M hM p y hy hslot
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hW0 := sepBaseMajorant_nonneg c₀ hc₀ hrates ν word.length (p / 11 ^ word.length)
  have hnonneg : 0 ≤ Cap * M *
      sepBaseMajorant c₀ hc₀ hrates ν word.length (p / 11 ^ word.length) :=
    mul_nonneg (mul_nonneg hCap0 hM0) hW0
  let R := MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)
  have hR : MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀) = R := rfl
  simp only [hR]
  have hy' := hy
  simp only [mixedSepWideRoom, Set.mem_setOf_eq] at hy'
  obtain ⟨_, hbox, hθL, hθH, hδlt, hhlt⟩ := hy'
  have h8 : 2 * (sepRho c₀ hc₀ hrates hfast ν / 16) = ρ / 8 := by
    rw [hρdef]
    ring
  have hδlt' := hδlt
  rw [h8] at hδlt'
  have hδle : ‖mixedSepDelta Y c₀ Q y‖ ≤ ρ / 8 := hδlt'.le
  have hhlt' := hhlt
  rw [h8] at hhlt'
  have hh : ‖y.1 ⟨Q, by omega⟩‖ < ρ / 8 := hhlt'
  let x : MixedCoefficientPoint S :=
    (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2
  let cL : ℂ := (Y.clock 0).value y.2
  let cW : ℂ := (Y.clock 1).value y.2
  let coef : ℂ := R.coefficient p x cL cW
  let clk : ℂ :=
    if ν = 0 then mixedSepZeroClockPart Y c₀ Q (R.monomial p) y
    else if h : ∃ B : ℚ, (B : ℝ) = (R.monomial p).rate 1 then
      mixedSepClockPart Y c₀ Q enc h.choose (R.monomial p) y else 0
  have heq : sepTerm Y R c₀ ν Q enc p y =
      if (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν ∧
          (R.monomial p).clockPower 1 = 0 ∧ (R.monomial p).inversePower 1 = 0 then
        coef * clk else 0 := by
    unfold sepTerm
    simp only [coef, clk, x, cL, cW]
  rw [heq]
  by_cases hf : (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν ∧
      (R.monomial p).clockPower 1 = 0 ∧ (R.monomial p).inversePower 1 = 0
  · rw [if_pos hf]
    by_cases hz : R.coefficient p = 0
    · have happ : coef = 0 := by
        have h0 := congr_fun (congr_fun (congr_fun hz x) cL) cW
        simpa [coef, x, cL, cW] using h0
      rw [happ, zero_mul, norm_zero]
      exact hnonneg
    · obtain ⟨i, hnum, hLead, hH0, hNeg, hez_le, hez_gap, _hrate1, hbranch⟩ :=
        sep_window C hc₀ hrates hfast word hν p K₀ hK₀ hz hf.1
      have hpack := hjetPack word rfl p
      dsimp only at hpack
      obtain ⟨hfree, _, hbnd⟩ := hpack
      have hx0 : x ∈ sepScaledBox G 0 := by
        rw [sep_two_eq_scaled]
        simpa [x] using hbox
      have hx : x ∈ sepScaledBox G ((1 / 2 : ℝ) ^ word.length) :=
        sep_wide_subset_half G word.length hx0
      have hcoe0 := hbnd x hx
      have hclock := hfree x cL cW
      rw [← hclock] at hcoe0
      let pow : ℝ :=
        (sepMono ((mixedSeparatedComplexRecipe S c₀).monomial (p / 11 ^ word.length)) +
          (word.length : ℝ)) ^ (2 * word.length)
      have hpowdef : pow =
          (sepMono ((mixedSeparatedComplexRecipe S c₀).monomial (p / 11 ^ word.length)) +
            (word.length : ℝ)) ^ (2 * word.length) := rfl
      have hpow0 : 0 ≤ pow := by
        rw [hpowdef]
        exact pow_nonneg (add_nonneg (le_trans zero_le_one (sepMono_one _)) hL0) _
      have hcoe1 := hcoe0
      rw [← hpowdef] at hcoe1
      rw [← htreedef] at hcoe1
      have hclk0 := sep_clk_bound Y c₀ hlead Q enc (R.monomial p) hρ y hθL hθH hδle hh hM
        hslot hLead hH0 hNeg ν
      have hclkEq : clk =
          (if ν = 0 then mixedSepZeroClockPart Y c₀ Q (R.monomial p) y
           else if h : ∃ B : ℚ, (B : ℝ) = (R.monomial p).rate 1 then
             mixedSepClockPart Y c₀ Q enc h.choose (R.monomial p) y else 0) := rfl
      rw [← hclkEq] at hclk0
      rw [← hALdef] at hclk0
      rw [← hAHdef] at hclk0
      rw [← hLeaddef] at hclk0
      rw [← hH0def] at hclk0
      rw [← hRatdef] at hclk0
      have hbase0 : 0 ≤ sepMono ((mixedSeparatedComplexRecipe S c₀).monomial
          (p / 11 ^ word.length)) + (word.length : ℝ) :=
        add_nonneg (le_trans zero_le_one (sepMono_one _)) hL0
      rcases hbranch with hnone | ⟨νi, B, l, e, hi, hνi, hBslope, hlA, heA, _hlpb, hezb, hBabs⟩
      · have hnumN : mixedSeparatedNumbering S c₀ none = p / 11 ^ word.length := by
          simpa [hnone] using hnum
        have hmu0 := sep_recipe_monomial_of_index (S := S) c₀ none
        have hmu : (mixedSeparatedComplexRecipe S c₀).monomial (p / 11 ^ word.length) =
            mixedSeparatedMonomial (S := S) c₀ none := by
          simpa [hnumN] using hmu0
        have hidx0 := sep_indexBound_none G hc₀ hrates hfast (p / 11 ^ word.length) hnumN
        have hidx : sepIndexBound G c₀ hc₀ hrates hfast (p / 11 ^ word.length) = Cfree := by
          simpa [hCfreedef] using hidx0
        have hmaj0 := sep_baseMajorant_of_index (S := S) c₀ hc₀ hrates ν word.length
          (p / 11 ^ word.length) none hnumN
        have hmaj : sepBaseMajorant c₀ hc₀ hrates ν word.length (p / 11 ^ word.length) = 1 := by
          rw [hmaj0, sep_indexMajorant_none]
        have hmono_le : sepMono ((mixedSeparatedComplexRecipe S c₀).monomial
            (p / 11 ^ word.length)) ≤ 2 + |c₀| := by
          simpa [hmu] using sep_mono_free (S := S) c₀
        have hsum : sepMono ((mixedSeparatedComplexRecipe S c₀).monomial
            (p / 11 ^ word.length)) + (word.length : ℝ) ≤ MonoFree := by
          rw [hMonoFree]
          linarith
        have hpow_le : pow ≤ MonoPowFree := by
          rw [hpowdef, hMonoPowFree]
          exact pow_le_pow_left₀ hbase0 hsum _
        have hcoe := hcoe1
        rw [hidx] at hcoe
        have hclkB : ‖clk‖ ≤ M * LeadCap * H0Cap * RatioCap := by
          by_cases hge : 0 ≤ sepEz (R.monomial p)
          · have hfreeP := sep_free_powers (S := S) c₀
            dsimp at hfreeP
            have hEzFree : sepEz (mixedSeparatedMonomial (S := S) c₀ none) = 0 := hfreeP.2.1
            have hbaseEz : sepEz ((mixedSeparatedComplexRecipe S c₀).monomial
                (p / 11 ^ word.length)) = 0 := by
              simpa [hmu] using hEzFree
            have hjet_le : sepEz (R.monomial p) ≤ 0 := by simpa [hbaseEz] using hez_le
            have hEz0 : sepEz (R.monomial p) = 0 := le_antisymm hjet_le hge
            have hpowρ : (ρ / 8) ^ (sepEz (R.monomial p)).toNat = 1 := by
              rw [hEz0]
              simp
            have hclk' := hclk0
            rw [if_pos hge, hpowρ] at hclk'
            have hone : (1 : ℝ) ≤ RatioCap := by
              rw [hRatdef]
              exact sep_one_le_max_pow _ _
            have hc0 : 0 ≤ M * LeadCap * H0Cap :=
              mul_nonneg (mul_nonneg hM0 hLead0) hH0nonneg
            exact le_trans hclk' (mul_le_mul_of_nonneg_left hone hc0)
          · have hclk' := hclk0
            rw [if_neg hge] at hclk'
            exact hclk'
        have hcoef : ‖coef‖ ≤ Kc * pow * Cfree / tree ^ word.length := by
          simpa [coef] using hcoe
        have hcoef0 : 0 ≤ Kc * pow * Cfree / tree ^ word.length :=
          div_nonneg (mul_nonneg (mul_nonneg hKc0 hpow0) hCfree0) htreeL.le
        have hmul := mul_le_mul hcoef hclkB (norm_nonneg _) hcoef0
        have hfreeA := sep_free_arith (L := word.length) hKc0 hCfree0 hLead0 hH0nonneg hRatio0
          hMonoPowFree0 hM0 htree hpow0 hpow_le
        have hstep : ‖coef‖ * ‖clk‖ ≤ CapFree * M := by
          simpa [← hCapFree] using hmul.trans hfreeA
        have hstep' : ‖coef * clk‖ ≤ CapFree * M * sepBaseMajorant c₀ hc₀ hrates ν word.length
            (p / 11 ^ word.length) := by
          rw [norm_mul, hmaj, mul_one]
          exact hstep
        exact sep_scale_cap hFreeLe hM0 hW0 hstep'
      · have hnumS : mixedSeparatedNumbering S c₀ (some ⟨νi, B, l, e⟩) =
            p / 11 ^ word.length := by simpa [hi] using hnum
        have hmu0 := sep_recipe_monomial_of_index c₀ (some ⟨νi, B, l, e⟩)
        have hmu : (mixedSeparatedComplexRecipe S c₀).monomial (p / 11 ^ word.length) =
            mixedSeparatedMonomial c₀ (some ⟨νi, B, l, e⟩) := by
          simpa [hnumS] using hmu0
        have hidx0 := sep_indexBound_some G hc₀ hrates hfast (p / 11 ^ word.length) hnumS
        have hidx1 : sepIndexBound G c₀ hc₀ hrates hfast (p / 11 ^ word.length) =
            (sepK1 c₀ hc₀ hrates hfast ν * mixedContourBase (mixedRoomData S) *
              ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)) /
            sepRho c₀ hc₀ hrates hfast ν ^ e.toNat := by
          simpa [hνi] using hidx0
        have hidx : sepIndexBound G c₀ hc₀ hrates hfast (p / 11 ^ word.length) =
            Cidx / ρ ^ e.toNat := by
          rw [← hCidx, ← hρdef] at hidx1
          exact hidx1
        have hmaj0 := sep_baseMajorant_of_index c₀ hc₀ hrates ν word.length
          (p / 11 ^ word.length) (some ⟨νi, B, l, e⟩) hnumS
        have hmaj1 := sep_indexMajorant_live c₀ hc₀ hrates ν word.length hνi hBslope hlA heA
        have hmaj := hmaj0.trans hmaj1
        have hsep := sep_mono_separated c₀ νi B l e
        have habs : |(νi : ℝ) - (B : ℝ) * c₀| = |ν - (B : ℝ) * c₀| := by rw [hνi]
        rw [habs] at hsep
        have hmono : sepMono ((mixedSeparatedComplexRecipe S c₀).monomial
            (p / 11 ^ word.length)) =
            1 + |ν - (B : ℝ) * c₀| + |(B : ℝ)| + |c₀| + |((l : ℤ) - e : ℝ)| + |(e : ℝ)| := by
          simpa [hmu] using hsep
        have hcoe := hcoe1
        rw [hidx] at hcoe
        have hcoef : ‖coef‖ ≤ Kc * pow * (Cidx / ρ ^ e.toNat) / tree ^ word.length := by
          simpa [coef] using hcoe
        have hcoef0 : 0 ≤ Kc * pow * (Cidx / ρ ^ e.toNat) / tree ^ word.length :=
          div_nonneg (mul_nonneg (mul_nonneg hKc0 hpow0)
            (div_nonneg hCidx0 (pow_nonneg hρ.le _))) htreeL.le
        by_cases hge : 0 ≤ sepEz (R.monomial p)
        · have hjet_le_e : sepEz (R.monomial p) ≤ e := by simpa [hezb] using hez_le
          have he0 : 0 ≤ e := le_trans hge hjet_le_e
          have hmle : (sepEz (R.monomial p)).toNat ≤ e.toNat := sep_toNat_mono hge hjet_le_e
          have hlo : e - (word.length : ℤ) ≤ sepEz (R.monomial p) := by
            simpa [hezb] using hez_gap
          have hgap := sep_toNat_gap hlo hjet_le_e he0 hge
          have hgeom := sep_geom_series hρ hmle hgap
          have hgeom' : (ρ / 8) ^ (sepEz (R.monomial p)).toNat / ρ ^ e.toNat ≤
              GeomCap * (1 / 8 : ℝ) ^ e.toNat := by
            simpa [hGeomdef] using hgeom
          have hlin := sep_mono_pos_le c₀ ν K₀ B l e (sepAMax S ν word.length) hc₀.le hBabs hlA he0
          have hmono_le : sepMono ((mixedSeparatedComplexRecipe S c₀).monomial
              (p / 11 ^ word.length)) ≤ A0 + 2 * (e.toNat : ℝ) := by
            calc
              sepMono ((mixedSeparatedComplexRecipe S c₀).monomial (p / 11 ^ word.length))
                  = 1 + |ν - (B : ℝ) * c₀| + |(B : ℝ)| + |c₀| + |((l : ℤ) - e : ℝ)| + |(e : ℝ)| :=
                    hmono
              _ ≤ A0 + 2 * (e.toNat : ℝ) := by simpa [hA0def] using hlin
          have hsum : sepMono ((mixedSeparatedComplexRecipe S c₀).monomial
              (p / 11 ^ word.length)) + (word.length : ℝ) ≤
              A0 + (word.length : ℝ) + 2 * (e.toNat : ℝ) := by linarith
          have hpow_le : pow ≤ (A0 + (word.length : ℝ) + 2 * (e.toNat : ℝ)) ^ (2 * word.length) := by
            rw [hpowdef]
            exact pow_le_pow_left₀ hbase0 hsum _
          have hpoly := sep_poly_series A0 hA00 e.toNat word.length
          have hpowI : pow * (1 / 8 : ℝ) ^ e.toNat ≤
              MonoPow * sepSeries (2 * word.length) e.toNat := by
            have h1 : pow * (1 / 8 : ℝ) ^ e.toNat ≤
                (A0 + (word.length : ℝ) + 2 * (e.toNat : ℝ)) ^ (2 * word.length) *
                  (1 / 8 : ℝ) ^ e.toNat :=
              mul_le_mul_of_nonneg_right hpow_le
                (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) e.toNat)
            exact h1.trans (by simpa [hMonoCap, hMonoPow] using hpoly)
          have hclk' := hclk0
          rw [if_pos hge] at hclk'
          have hmul := mul_le_mul hcoef hclk' (norm_nonneg _) hcoef0
          have hpos := sep_pos_arith (Kc := Kc) (Cidx := Cidx) (Lead := LeadCap) (H0 := H0Cap)
            (Geom := GeomCap) (MonoPow := MonoPow) (M := M) (tree := tree) (ρ := ρ) (pow := pow)
            (m := (sepEz (R.monomial p)).toNat) (n := e.toNat) (L := word.length)
            hKc0 hCidx0 hLead0 hH0nonneg hGeom0 hMonoPow0 hM0 htree hρ hpow0 hpowI hgeom'
          have hstep : ‖coef‖ * ‖clk‖ ≤ CapPos * M * sepSeries (2 * word.length) e.toNat := by
            simpa [← hCapPos] using hmul.trans hpos
          have hstep' : ‖coef * clk‖ ≤ CapPos * M *
              sepBaseMajorant c₀ hc₀ hrates ν word.length (p / 11 ^ word.length) := by
            rw [norm_mul, hmaj]
            exact hstep
          exact sep_scale_cap hPosLe hM0 hW0 hstep'
        · have hej : sepEz (R.monomial p) ≤ -1 := by
            have hlt : sepEz (R.monomial p) < 0 := lt_of_not_ge hge
            omega
          have hlo : e - (word.length : ℤ) ≤ sepEz (R.monomial p) := by
            simpa [hezb] using hez_gap
          have heL : e ≤ (word.length : ℤ) - 1 := by
            have hsum : e ≤ sepEz (R.monomial p) + (word.length : ℤ) := by linarith
            linarith
          have hnL : e.toNat ≤ word.length := sep_toNat_of_pred heL
          have heUpper : e ≤ (sepAMax S ν word.length : ℤ) := by
            have hLz : (word.length : ℤ) ≤ sepAMax S ν word.length := by
              exact_mod_cast sep_word_le_Amax S ν word.length
            linarith
          have hcrude := sep_mono_crude_le c₀ ν K₀ B l e (sepAMax S ν word.length) hc₀.le
            hBabs hlA heA heUpper
          have hmono_le : sepMono ((mixedSeparatedComplexRecipe S c₀).monomial
              (p / 11 ^ word.length)) ≤
              1 + |ν| + (K₀ * ν) * (c₀ + 1) + |c₀| + 3 * (sepAMax S ν word.length : ℝ) := by
            calc
              sepMono ((mixedSeparatedComplexRecipe S c₀).monomial (p / 11 ^ word.length))
                  = 1 + |ν - (B : ℝ) * c₀| + |(B : ℝ)| + |c₀| + |((l : ℤ) - e : ℝ)| + |(e : ℝ)| :=
                    hmono
              _ ≤ 1 + |ν| + (K₀ * ν) * (c₀ + 1) + |c₀| + 3 * (sepAMax S ν word.length : ℝ) := hcrude
          have hsum : sepMono ((mixedSeparatedComplexRecipe S c₀).monomial
              (p / 11 ^ word.length)) + (word.length : ℝ) ≤ MonoNeg := by
            rw [hMonoNeg]
            linarith
          have hpow_le : pow ≤ MonoPowNeg := by
            rw [hpowdef, hMonoPowNeg]
            exact pow_le_pow_left₀ hbase0 hsum _
          have hinv : 1 / ρ ^ e.toNat ≤ InvCap := by
            simpa [hInvdef] using sep_inv_pow_le hρ hnL
          have hclk' := hclk0
          rw [if_neg hge] at hclk'
          have hmul := mul_le_mul hcoef hclk' (norm_nonneg _) hcoef0
          have hneg := sep_neg_arith (Kc := Kc) (Cidx := Cidx) (Inv := InvCap) (Lead := LeadCap)
            (H0 := H0Cap) (Ratio := RatioCap) (MonoPow := MonoPowNeg) (M := M) (tree := tree)
            (ρ := ρ) (pow := pow) (n := e.toNat) (L := word.length)
            hKc0 hCidx0 hInv0 hLead0 hH0nonneg hRatio0 hMonoPowNeg0 hM0 htree hρ hpow0 hpow_le hinv hnL
          have hstep : ‖coef‖ * ‖clk‖ ≤
              CapNeg * M * sepSeries (2 * word.length) e.toNat := by
            simpa [← hCapNeg] using hmul.trans hneg
          have hstep' : ‖coef * clk‖ ≤ CapNeg * M *
              sepBaseMajorant c₀ hc₀ hrates ν word.length (p / 11 ^ word.length) := by
            rw [norm_mul, hmaj]
            exact hstep
          exact sep_scale_cap hNegLe hM0 hW0 hstep'
  · rw [if_neg hf, norm_zero]
    exact hnonneg

set_option maxHeartbeats 800000 in
private theorem sep_wide_value_analytic (G : MixedTreeCoefficients S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) {ν : ℝ} (hν : 0 ≤ ν) (Q : ℕ)
    (enc : ℚ × ℕ × ℕ → Option (Fin Q)) :
    AnalyticOnNhd ℂ (mixedSepChargeValue Y
      (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν Q enc)
      (mixedSepWideRoom G Y c₀ Q (sepRho c₀ hc₀ hrates hfast ν / 16)) := by
  obtain ⟨Cap, _, hterm⟩ := sep_term_le G hc₀ hrates hfast word Y hlead hν Q enc
  intro y0 hy0
  obtain ⟨M, hM1, hMy⟩ := sep_exists_slotBound Q y0
  have hWide : IsOpen (mixedSepWideRoom G Y c₀ Q (sepRho c₀ hc₀ hrates hfast ν / 16)) := by
    unfold mixedSepWideRoom
    exact sep_isOpen_slotRoom Y c₀ Q
      (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
      (2 * (mixedTreeSize G).parameterRadius)
      (2 * (sepRho c₀ hc₀ hrates hfast ν / 16)) (1 / 2) le_rfl
  set U : Set ((Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) :=
    mixedSepWideRoom G Y c₀ Q (sepRho c₀ hc₀ hrates hfast ν / 16) ∩
      {y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n |
        ∀ t : Fin (Q + 2 * m + 2), t.val < Q → ‖y.1 t‖ < M} with hUdef
  have hU : IsOpen U := by
    rw [hUdef]
    exact hWide.inter (sep_isOpen_slotBound Q M)
  have hsum : AnalyticOnNhd ℂ (fun y => ∑' p : ℕ, sepTerm Y
      (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν Q enc p y) U := by
    refine sep_tsum_analytic hU ?_
      ((sep_chargeMajorant_summable c₀ hc₀ hrates ν word.length).mul_left (Cap * M)) ?_
    · intro p z hz
      exact sep_analyticAt_term G hc₀ hrates hfast word Y Q enc p z hz.1
    · intro p z hz
      have hz1 : z ∈ mixedSepWideRoom G Y c₀ Q (sepRho c₀ hc₀ hrates hfast ν / 16) := by
        rw [hUdef] at hz
        exact hz.1
      have hz2 : ∀ t : Fin (Q + 2 * m + 2), t.val < Q → ‖z.1 t‖ ≤ M := by
        intro t ht
        have hlt : ‖z.1 t‖ < M := by
          rw [hUdef] at hz
          exact hz.2 t ht
        exact hlt.le
      exact hterm M hM1 p z hz1 hz2
  have hEq : U.EqOn
      (fun y => ∑' p : ℕ, sepTerm Y
        (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν Q enc p y)
      (mixedSepChargeValue Y
        (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν Q enc) := by
    intro y _
    exact (sep_value_eq Y _ c₀ ν Q enc y).symm
  have hyU : y0 ∈ U := by
    rw [hUdef]
    exact ⟨hy0, hMy⟩
  exact (hsum.congr hU hEq) y0 hyU

set_option maxHeartbeats 400000 in
private theorem sep_wide_value_bounded (G : MixedTreeCoefficients S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) {ν : ℝ} (hν : 0 ≤ ν) (Q : ℕ)
    (enc : ℚ × ℕ × ℕ → Option (Fin Q)) :
    ∃ Bound : ℝ, ∀ y ∈ mixedSepWideRoom G Y c₀ Q (sepRho c₀ hc₀ hrates hfast ν / 16),
      (∀ t : Fin (Q + 2 * m + 2), t.val < Q → ‖y.1 t‖ ≤ 1) →
        ‖mixedSepChargeValue Y
          (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν Q enc y‖ ≤
          Bound := by
  obtain ⟨Cap, _, hterm⟩ := sep_term_le G hc₀ hrates hfast word Y hlead hν Q enc
  refine ⟨∑' p : ℕ, Cap * (1 : ℝ) *
      sepBaseMajorant c₀ hc₀ hrates ν word.length (p / 11 ^ word.length), fun y hy hy1 => ?_⟩
  rw [sep_value_eq]
  exact tsum_of_norm_bounded
    ((sep_chargeMajorant_summable c₀ hc₀ hrates ν word.length).mul_left (Cap * 1)).hasSum
    (fun p => hterm 1 le_rfl p y hy hy1)

/- Proof sketch (larger; split freely; as `exists_mixedChargeRooms_of_bound`, Pending/MixedChargeRoomsBound.lean). For each charge
`ν ≥ 0`: the triples `(B, a, τ)` of the terms of the jet recipe of charge `ν` with nonzero coefficient are finitely many
(`|B| ≤ K₀ ν`, `exists_mixedSlopeCost_bound`; `a ≤ 2ν/λ`, `τ ≤ 2ν/λ` by the cluster-size bound; the derivative pieces change them by
at most the word length): enumerate them as `dec ν`, `enc ν` (a finite set with an equivalence to `Fin`); `radius ν := ρ_ν / 16`
with `ρ_ν` from `(mixedContourBase_spec …).2.2 ν` (separated estimate). Rooms open: preimages of open sets under maps continuous on
the open ordinary domain (`Θ_L`, `Θ_H`, `δ` are rational in the slots with nonvanishing denominators on the rooms). Holomorphy and
the wide bound: the charge value is a normally convergent sum (tree sums of weights times the residue coefficients, bounded by
`K₁ K^{r+1}/r! ρ^{-e}`, against the weights `(64K)^{-r} majorant_T`, `G.summable`; powers `δ^e` with `|δ| < 2 radius ν`).
`size_pos`: when no term of a positive charge `ν` has a clock slot, enumerate the single triple `(0, 0, 0)` (a slot no term uses);
`detuning_lead := hlead`. -/
/-- Separated room data exist for chart data of a comparable substitution without proportional clocks. -/
theorem exists_mixedSepChargeRooms {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D)
    {E : FlagChartExtension D} (Y : MixedChartData A E) (hlead : mixedLeadNode A < mixedDetuningNode A c₀) :
    Nonempty (MixedSepChargeRooms G Y (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀) := by
  classical
  refine ⟨{
    size := fun ν => (sepSlots c₀ hc₀ hrates word.length ν).card
    dec := fun ν => sepDec c₀ hc₀ hrates word.length ν
    enc := fun ν => sepEnc c₀ hc₀ hrates word.length ν
    enc_dec := fun ν j => sep_enc_dec hc₀ hrates word.length ν j
    dec_enc := fun ν x j h => sep_dec_enc hc₀ hrates word.length ν x j h
    radius := fun ν => sepRho c₀ hc₀ hrates hfast ν / 16
    radius_pos := fun ν => div_pos (sepRho_pos c₀ hc₀ hrates hfast ν) (by norm_num)
    room_open := fun ν => by
      unfold mixedSepRoom
      exact sep_isOpen_slotRoom Y c₀ ((sepSlots c₀ hc₀ hrates word.length ν).card)
        (5 / 4 * (mixedTreeSize G).amplitude) (5 / 4 * (mixedTreeSize G).inputRadius)
        (5 / 4 * (mixedTreeSize G).parameterRadius)
        (sepRho c₀ hc₀ hrates hfast ν / 16) (1 / 4) (by norm_num)
    analytic := fun ν hν =>
      (sep_wide_value_analytic G hc₀ hrates hfast word Y hlead hν
          ((sepSlots c₀ hc₀ hrates word.length ν).card)
          (sepEnc c₀ hc₀ hrates word.length ν)).mono
        (sep_room_subset_wide G Y c₀ ((sepSlots c₀ hc₀ hrates word.length ν).card)
          ((div_pos (sepRho_pos c₀ hc₀ hrates hfast ν) (by norm_num)).le))
    wide_open := fun ν => by
      unfold mixedSepWideRoom
      exact sep_isOpen_slotRoom Y c₀ ((sepSlots c₀ hc₀ hrates word.length ν).card)
        (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
        (2 * (mixedTreeSize G).parameterRadius)
        (2 * (sepRho c₀ hc₀ hrates hfast ν / 16)) (1 / 2) le_rfl
    wide_analytic := fun ν hν =>
      sep_wide_value_analytic G hc₀ hrates hfast word Y hlead hν
        ((sepSlots c₀ hc₀ hrates word.length ν).card)
        (sepEnc c₀ hc₀ hrates word.length ν)
    wide_bounded := fun ν hν =>
      sep_wide_value_bounded G hc₀ hrates hfast word Y hlead hν
        ((sepSlots c₀ hc₀ hrates word.length ν).card)
        (sepEnc c₀ hc₀ hrates word.length ν)
    enc_complete := fun ν p hcoeff hcharge _ _ =>
      sep_enc_isSome C c₀ hc₀ hrates hfast word ν p hcoeff hcharge
    size_pos := fun ν _ => sep_slots_card_pos hc₀ hrates word.length ν
    detuning_lead := hlead
  }⟩

end Hilbert16.MixedLayers
