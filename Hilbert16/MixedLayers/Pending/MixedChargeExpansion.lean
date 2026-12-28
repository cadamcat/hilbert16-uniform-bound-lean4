import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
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
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparableFlag
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.BaseCoefficientAnalytic
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.BaseExpansion
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ChargeSeriesDerivative
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterAggregate
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterCoefficientBound
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterSeries
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.FunctionJets
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.JetCoefficientAnalytic
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.JetCoefficientBound
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.LowChargeJets
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Nonpositive
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.NormalMajorant
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Numbering
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Reconstruction
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.TreeTaylor
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.WordExpansion
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Pieces of the charge expansion of a comparable mixed passage
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {E : FlagChartExtension D}

/-! ### Cluster-size bound for the comparable tree sums (private helpers) -/

/-- Left contribution of one event to the main costs of a tree. -/
private def mcLeft (S : MixedSpec) (c₀ : ℝ) (μ : MixedFastIndex S) : ℝ :=
  ∑ j : Fin S.left.count, S.left.rate c₀ j * ((μ (Fin.castAdd S.right.count j) : ℕ) : ℝ)

/-- Right contribution of one event to the main costs of a tree. -/
private def mcRight (S : MixedSpec) (c₀ : ℝ) (μ : MixedFastIndex S) : ℝ :=
  ∑ j : Fin S.right.count, S.right.rate c₀ j * ((μ (Fin.natAdd S.left.count j) : ℕ) : ℝ)

private theorem mcLeft_nonneg {S : MixedSpec} {c₀ : ℝ} (hr : ∀ j, 0 < S.left.rate c₀ j)
    (μ : MixedFastIndex S) : 0 ≤ mcLeft S c₀ μ :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hr j).le (Nat.cast_nonneg _)

private theorem mcRight_nonneg {S : MixedSpec} {c₀ : ℝ} (hr : ∀ j, 0 < S.right.rate c₀ j)
    (μ : MixedFastIndex S) : 0 ≤ mcRight S c₀ μ :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hr j).le (Nat.cast_nonneg _)

private theorem mcHom_nonneg {S : MixedSpec} (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) :
    0 ≤ T.homogeneousCost g := by
  unfold OrderedMixedTree.homogeneousCost
  apply add_nonneg
  · split_ifs <;> norm_num
  · apply Finset.sum_nonneg
    intro parent _
    apply List.sum_nonneg
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    rcases c with _ | i
    · dsimp only
      split_ifs <;> norm_num
    · dsimp only
      split_ifs <;> norm_num

/-- A main cost of a tree is the sum of the per-event contributions, the left ones at events
not before the gap, the right ones before it, plus the homogeneous part when damped. -/
private theorem mcCost_eq {S : MixedSpec} {c₀ : ℝ} (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) :
    mixedMainCost T.cost c₀ g =
      (∑ p : Fin T.eventCount, if g.val ≤ p.val then mcLeft S c₀ (T.index p) else mcRight S c₀ (T.index p))
        + (if S.damped then c₀ * (T.homogeneousCost g : ℝ) else 0) := by
  unfold mixedMainCost OrderedMixedTree.cost mcLeft mcRight mixedLeftCost mixedRightCost MixedRateList.rate
  have hcite : ∀ (P : Prop) [Decidable P] (x y : ℚ), ((if P then x else y : ℚ) : ℝ) = if P then (x : ℝ) else (y : ℝ) := by
    intro P _ x y
    split_ifs <;> rfl
  simp only [Bool.false_eq_true, ite_false, ite_true, hcite, Rat.cast_sum, Rat.cast_add, Rat.cast_mul,
    Rat.cast_zero, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_ofNat]
  rw [mul_add, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro p _
    split_ifs
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
  · split_ifs <;> simp

/-- Every event of a tree carries a fast factor, so its left and right contributions add up to at
least the fast lower bound. -/
private theorem mcEvent_fast {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (T : OrderedMixedTree S) (p : Fin T.eventCount) :
    S.fastLower ≤ mcLeft S c₀ (T.index p) + mcRight S c₀ (T.index p) := by
  have hL := mcLeft_nonneg hrates.1 (T.index p)
  have hR := mcRight_nonneg hrates.2 (T.index p)
  rcases T.fast_event p with ⟨j, hj, hpos⟩ | ⟨j, hj, hpos⟩
  · have hle : S.left.rate c₀ j * ((T.index p (Fin.castAdd S.right.count j) : ℕ) : ℝ) ≤ mcLeft S c₀ (T.index p) :=
      Finset.single_le_sum (f := fun i : Fin S.left.count =>
        S.left.rate c₀ i * ((T.index p (Fin.castAdd S.right.count i) : ℕ) : ℝ))
        (fun i _ => mul_nonneg (hrates.1 i).le (Nat.cast_nonneg _)) (Finset.mem_univ j)
    have hone : (1 : ℝ) ≤ ((T.index p (Fin.castAdd S.right.count j) : ℕ) : ℝ) := by
      exact_mod_cast hpos
    have hr := (hrates.1 j).le
    have h1 : S.left.rate c₀ j ≤ S.left.rate c₀ j * ((T.index p (Fin.castAdd S.right.count j) : ℕ) : ℝ) := by
      nlinarith
    linarith [hfast.1 j hj]
  · have hle : S.right.rate c₀ j * ((T.index p (Fin.natAdd S.left.count j) : ℕ) : ℝ) ≤ mcRight S c₀ (T.index p) :=
      Finset.single_le_sum (f := fun i : Fin S.right.count =>
        S.right.rate c₀ i * ((T.index p (Fin.natAdd S.left.count i) : ℕ) : ℝ))
        (fun i _ => mul_nonneg (hrates.2 i).le (Nat.cast_nonneg _)) (Finset.mem_univ j)
    have hone : (1 : ℝ) ≤ ((T.index p (Fin.natAdd S.left.count j) : ℕ) : ℝ) := by
      exact_mod_cast hpos
    have hr := (hrates.2 j).le
    have h1 : S.right.rate c₀ j ≤ S.right.rate c₀ j * ((T.index p (Fin.natAdd S.left.count j) : ℕ) : ℝ) := by
      nlinarith
    linarith [hfast.2 j hj]

/-- Counting the events `a ≤ p < b`. -/
private theorem mcCount {r : ℕ} (a b : ℕ) (hb : b ≤ r) :
    ∑ p : Fin r, (if a ≤ (p : ℕ) ∧ (p : ℕ) < b then (1 : ℝ) else 0) = ((b - a : ℕ) : ℝ) := by
  have h := Fin.sum_univ_eq_sum_range (fun i : ℕ => if a ≤ i ∧ i < b then (1 : ℝ) else 0) r
  rw [h, Finset.sum_boole]
  have hf : (Finset.range r).filter (fun i => a ≤ i ∧ i < b) = Finset.Ico a b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hf, Nat.card_Ico]

/-- Pair bound for ordered gaps. -/
private theorem mcPair_le {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 ≤ c₀) (T : OrderedMixedTree S) (g g' : Fin (T.eventCount + 1)) (hgg : (g : ℕ) ≤ (g' : ℕ)) :
    S.fastLower * (((g' : ℕ) : ℝ) - ((g : ℕ) : ℝ)) ≤ mixedMainCost T.cost c₀ g + mixedMainCost T.cost c₀ g' := by
  rw [mcCost_eq, mcCost_eq]
  have hpt : ∀ p : Fin T.eventCount,
      S.fastLower * (if (g : ℕ) ≤ (p : ℕ) ∧ (p : ℕ) < (g' : ℕ) then (1 : ℝ) else 0) ≤
        (if (g : ℕ) ≤ (p : ℕ) then mcLeft S c₀ (T.index p) else mcRight S c₀ (T.index p)) +
        (if (g' : ℕ) ≤ (p : ℕ) then mcLeft S c₀ (T.index p) else mcRight S c₀ (T.index p)) := by
    intro p
    have hf := mcEvent_fast hrates hfast T p
    have hL := mcLeft_nonneg hrates.1 (T.index p)
    have hR := mcRight_nonneg hrates.2 (T.index p)
    by_cases h1 : (g : ℕ) ≤ (p : ℕ) <;> by_cases h2 : (g' : ℕ) ≤ (p : ℕ)
    · rw [if_neg (by omega), if_pos h1, if_pos h2, mul_zero]
      linarith
    · rw [if_pos (show (g : ℕ) ≤ (p : ℕ) ∧ (p : ℕ) < (g' : ℕ) by constructor <;> omega), if_pos h1,
        if_neg h2, mul_one]
      exact hf
    · exact absurd (by omega) h1
    · rw [if_neg (by omega), if_neg h1, if_neg h2, mul_zero]
      linarith
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset (Fin T.eventCount))) => hpt p)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, mcCount (g : ℕ) (g' : ℕ) (by omega),
    Nat.cast_sub hgg] at hsum
  have hhom : 0 ≤ (if S.damped then c₀ * (T.homogeneousCost g : ℝ) else 0) +
      (if S.damped then c₀ * (T.homogeneousCost g' : ℝ) else 0) := by
    split_ifs
    · have h1 : (0 : ℝ) ≤ (T.homogeneousCost g : ℝ) := Rat.cast_nonneg.2 (mcHom_nonneg T g)
      have h2 : (0 : ℝ) ≤ (T.homogeneousCost g' : ℝ) := Rat.cast_nonneg.2 (mcHom_nonneg T g')
      nlinarith
    · norm_num
  linarith

/-- Symmetric pair bound for the main costs of a tree. -/
private theorem mcPair {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 ≤ c₀) (T : OrderedMixedTree S) (g g' : Fin (T.eventCount + 1)) :
    S.fastLower * |((g : ℕ) : ℝ) - ((g' : ℕ) : ℝ)| ≤ mixedMainCost T.cost c₀ g + mixedMainCost T.cost c₀ g' := by
  rcases le_total (g : ℕ) (g' : ℕ) with h | h
  · have hr : ((g : ℕ) : ℝ) ≤ ((g' : ℕ) : ℝ) := by exact_mod_cast h
    have := mcPair_le hrates hfast hc₀ T g g' h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact this
  · have hr : ((g' : ℕ) : ℝ) ≤ ((g : ℕ) : ℝ) := by exact_mod_cast h
    have := mcPair_le hrates hfast hc₀ T g' g h
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ ((g : ℕ) : ℝ) - ((g' : ℕ) : ℝ))]
    linarith

/-- A finite set of gaps whose indices are pairwise within `t` has at most `⌊t⌋₊ + 1` elements. -/
private theorem mcSpread {r : ℕ} (s : Finset (Fin (r + 1))) {t : ℝ}
    (h : ∀ j ∈ s, ∀ j' ∈ s, ((j : ℕ) : ℝ) - ((j' : ℕ) : ℝ) ≤ t) : s.card ≤ ⌊t⌋₊ + 1 := by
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

/-- The cluster of gaps at one main charge has at most `⌊2ν/λ⌋₊ + 1` gaps. -/
private theorem mcCluster_card {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 ≤ c₀) (T : OrderedMixedTree S) (ν : ℝ) :
    (mixedCollisionCluster T.cost c₀ ν).card ≤ ⌊2 * ν / S.fastLower⌋₊ + 1 := by
  apply mcSpread
  intro j hj j' hj'
  have hj1 : mixedMainCost T.cost c₀ j = ν := by simpa [mixedCollisionCluster] using hj
  have hj2 : mixedMainCost T.cost c₀ j' = ν := by simpa [mixedCollisionCluster] using hj'
  have hab := mcPair hrates hfast hc₀ T j j'
  rw [hj1, hj2] at hab
  have hlam := S.fastLower_positive
  rw [le_div_iff₀ hlam]
  have h3 : S.fastLower * (((j : ℕ) : ℝ) - ((j' : ℕ) : ℝ)) ≤
      S.fastLower * |((j : ℕ) : ℝ) - ((j' : ℕ) : ℝ)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hlam.le
  linarith

private theorem mcLeft_nonneg_nn {S : MixedSpec} {c₀ : ℝ} (hr : ∀ j, 0 ≤ S.left.rate c₀ j)
    (μ : MixedFastIndex S) : 0 ≤ mcLeft S c₀ μ :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hr j) (Nat.cast_nonneg _)

private theorem mcRight_nonneg_nn {S : MixedSpec} {c₀ : ℝ} (hr : ∀ j, 0 ≤ S.right.rate c₀ j)
    (μ : MixedFastIndex S) : 0 ≤ mcRight S c₀ μ :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hr j) (Nat.cast_nonneg _)

private theorem mcEvent_fast_nn {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 ≤ S.left.rate c₀ j) ∧ ∀ j, 0 ≤ S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (T : OrderedMixedTree S) (p : Fin T.eventCount) :
    S.fastLower ≤ mcLeft S c₀ (T.index p) + mcRight S c₀ (T.index p) := by
  have hL := mcLeft_nonneg_nn hrates.1 (T.index p)
  have hR := mcRight_nonneg_nn hrates.2 (T.index p)
  rcases T.fast_event p with ⟨j, hj, hpos⟩ | ⟨j, hj, hpos⟩
  · have hle : S.left.rate c₀ j * ((T.index p (Fin.castAdd S.right.count j) : ℕ) : ℝ) ≤ mcLeft S c₀ (T.index p) :=
      Finset.single_le_sum (f := fun i : Fin S.left.count =>
        S.left.rate c₀ i * ((T.index p (Fin.castAdd S.right.count i) : ℕ) : ℝ))
        (fun i _ => mul_nonneg (hrates.1 i) (Nat.cast_nonneg _)) (Finset.mem_univ j)
    have hone : (1 : ℝ) ≤ ((T.index p (Fin.castAdd S.right.count j) : ℕ) : ℝ) := by
      exact_mod_cast hpos
    have hr := (hrates.1 j)
    have h1 : S.left.rate c₀ j ≤ S.left.rate c₀ j * ((T.index p (Fin.castAdd S.right.count j) : ℕ) : ℝ) := by
      nlinarith
    linarith [hfast.1 j hj]
  · have hle : S.right.rate c₀ j * ((T.index p (Fin.natAdd S.left.count j) : ℕ) : ℝ) ≤ mcRight S c₀ (T.index p) :=
      Finset.single_le_sum (f := fun i : Fin S.right.count =>
        S.right.rate c₀ i * ((T.index p (Fin.natAdd S.left.count i) : ℕ) : ℝ))
        (fun i _ => mul_nonneg (hrates.2 i) (Nat.cast_nonneg _)) (Finset.mem_univ j)
    have hone : (1 : ℝ) ≤ ((T.index p (Fin.natAdd S.left.count j) : ℕ) : ℝ) := by
      exact_mod_cast hpos
    have hr := (hrates.2 j)
    have h1 : S.right.rate c₀ j ≤ S.right.rate c₀ j * ((T.index p (Fin.natAdd S.left.count j) : ℕ) : ℝ) := by
      nlinarith
    linarith [hfast.2 j hj]

private theorem mcPair_le_nn {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 ≤ S.left.rate c₀ j) ∧ ∀ j, 0 ≤ S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 ≤ c₀) (T : OrderedMixedTree S) (g g' : Fin (T.eventCount + 1)) (hgg : (g : ℕ) ≤ (g' : ℕ)) :
    S.fastLower * (((g' : ℕ) : ℝ) - ((g : ℕ) : ℝ)) ≤ mixedMainCost T.cost c₀ g + mixedMainCost T.cost c₀ g' := by
  rw [mcCost_eq, mcCost_eq]
  have hpt : ∀ p : Fin T.eventCount,
      S.fastLower * (if (g : ℕ) ≤ (p : ℕ) ∧ (p : ℕ) < (g' : ℕ) then (1 : ℝ) else 0) ≤
        (if (g : ℕ) ≤ (p : ℕ) then mcLeft S c₀ (T.index p) else mcRight S c₀ (T.index p)) +
        (if (g' : ℕ) ≤ (p : ℕ) then mcLeft S c₀ (T.index p) else mcRight S c₀ (T.index p)) := by
    intro p
    have hf := mcEvent_fast_nn hrates hfast T p
    have hL := mcLeft_nonneg_nn hrates.1 (T.index p)
    have hR := mcRight_nonneg_nn hrates.2 (T.index p)
    by_cases h1 : (g : ℕ) ≤ (p : ℕ) <;> by_cases h2 : (g' : ℕ) ≤ (p : ℕ)
    · rw [if_neg (by omega), if_pos h1, if_pos h2, mul_zero]
      linarith
    · rw [if_pos (show (g : ℕ) ≤ (p : ℕ) ∧ (p : ℕ) < (g' : ℕ) by constructor <;> omega), if_pos h1,
        if_neg h2, mul_one]
      exact hf
    · exact absurd (by omega) h1
    · rw [if_neg (by omega), if_neg h1, if_neg h2, mul_zero]
      linarith
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset (Fin T.eventCount))) => hpt p)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, mcCount (g : ℕ) (g' : ℕ) (by omega),
    Nat.cast_sub hgg] at hsum
  have hhom : 0 ≤ (if S.damped then c₀ * (T.homogeneousCost g : ℝ) else 0) +
      (if S.damped then c₀ * (T.homogeneousCost g' : ℝ) else 0) := by
    split_ifs
    · have h1 : (0 : ℝ) ≤ (T.homogeneousCost g : ℝ) := Rat.cast_nonneg.2 (mcHom_nonneg T g)
      have h2 : (0 : ℝ) ≤ (T.homogeneousCost g' : ℝ) := Rat.cast_nonneg.2 (mcHom_nonneg T g')
      nlinarith
    · norm_num
  linarith

private theorem mcPair_nn {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 ≤ S.left.rate c₀ j) ∧ ∀ j, 0 ≤ S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 ≤ c₀) (T : OrderedMixedTree S) (g g' : Fin (T.eventCount + 1)) :
    S.fastLower * |((g : ℕ) : ℝ) - ((g' : ℕ) : ℝ)| ≤ mixedMainCost T.cost c₀ g + mixedMainCost T.cost c₀ g' := by
  rcases le_total (g : ℕ) (g' : ℕ) with h | h
  · have hr : ((g : ℕ) : ℝ) ≤ ((g' : ℕ) : ℝ) := by exact_mod_cast h
    have := mcPair_le_nn hrates hfast hc₀ T g g' h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact this
  · have hr : ((g' : ℕ) : ℝ) ≤ ((g : ℕ) : ℝ) := by exact_mod_cast h
    have := mcPair_le_nn hrates hfast hc₀ T g' g h
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ ((g : ℕ) : ℝ) - ((g' : ℕ) : ℝ))]
    linarith

private theorem mcCluster_card_nn {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 ≤ S.left.rate c₀ j) ∧ ∀ j, 0 ≤ S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 ≤ c₀) (T : OrderedMixedTree S) (ν : ℝ) :
    (mixedCollisionCluster T.cost c₀ ν).card ≤ ⌊2 * ν / S.fastLower⌋₊ + 1 := by
  apply mcSpread
  intro j hj j' hj'
  have hj1 : mixedMainCost T.cost c₀ j = ν := by simpa [mixedCollisionCluster] using hj
  have hj2 : mixedMainCost T.cost c₀ j' = ν := by simpa [mixedCollisionCluster] using hj'
  have hab := mcPair_nn hrates hfast hc₀ T j j'
  rw [hj1, hj2] at hab
  have hlam := S.fastLower_positive
  rw [le_div_iff₀ hlam]
  have h3 : S.fastLower * (((j : ℕ) : ℝ) - ((j' : ℕ) : ℝ)) ≤
      S.fastLower * |((j : ℕ) : ℝ) - ((j' : ℕ) : ℝ)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hlam.le
  linarith

/-! ### Flag scales: the dependent nodes are fixed points (private helpers) -/

private theorem flagScaleStep_free {m k : ℕ} {F : FlagSignature m k} {B : ComplexSpace m}
    {X : ComplexSpace k} {i : Fin m} (hfree : i ∈ Set.range F.freeNode) (Z : Fin m → ℂ) :
    flagScaleStep F B X Z i = X (Classical.choose hfree) := by
  unfold flagScaleStep
  rw [dif_pos hfree]

private theorem flagScaleStep_dep {m k : ℕ} {F : FlagSignature m k} {B : ComplexSpace m}
    {X : ComplexSpace k} {i : Fin m} (hdep : i ∉ Set.range F.freeNode) (Z : Fin m → ℂ) :
    flagScaleStep F B X Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i) := by
  unfold flagScaleStep
  rw [dif_neg hdep]

/-- The `s`-th iterate of the triangular scale step is stable at node `i` once `s` reaches
`m - i`, because a dependent node uses only strictly later nodes. -/
private theorem flagScaleStep_iterate_stable {m k : ℕ} (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) (d : ℕ) :
    ∀ i : Fin m, m - i.val ≤ d → ∀ s : ℕ, d ≤ s →
      (flagScaleStep F B X)^[s + 1] 0 i = (flagScaleStep F B X)^[s] 0 i := by
  induction d with
  | zero =>
    intro i hi
    have := i.isLt
    omega
  | succ d ih =>
    intro i hi s hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have e2 : (flagScaleStep F B X)^[s' + 1] 0 = flagScaleStep F B X ((flagScaleStep F B X)^[s'] 0) :=
      Function.iterate_succ_apply' _ _ _
    have e3 : (flagScaleStep F B X)^[s' + 1 + 1] 0 =
        flagScaleStep F B X ((flagScaleStep F B X)^[s' + 1] 0) :=
      Function.iterate_succ_apply' _ _ _
    rw [e3]
    rw [congrFun e2 i]
    by_cases hfree : i ∈ Set.range F.freeNode
    · rw [flagScaleStep_free hfree, flagScaleStep_free hfree]
    · rw [flagScaleStep_dep hfree, flagScaleStep_dep hfree]
      congr 2
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : F.coefficient i j = 0
      · simp [hj]
      · have hlt : i < j := by
          by_contra h
          exact hj (F.triangular i j (not_lt.mp h))
        have hmj : m - j.val ≤ d := by
          have := j.isLt
          have : i.val < j.val := hlt
          omega
        rw [ih j hmj s' (by omega)]

/-- A dependent flag scale is the exponential of its triangular formula in the later scales. -/
private theorem flagScaleVector_dep {m k : ℕ} (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) (i : Fin m) (hdep : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F B X j + B i) := by
  have hst := flagScaleStep_iterate_stable F B X m i (by have := i.isLt; omega) m le_rfl
  have hfix : flagScaleVector F B X i = flagScaleStep F B X (flagScaleVector F B X) i := by
    unfold flagScaleVector
    rw [← Function.iterate_succ_apply' (flagScaleStep F B X) m 0]
    exact hst.symm
  rw [hfix, flagScaleStep_dep hdep]

/-- The real clock ratio along the reference sequence tends to the coefficient ratio `c₀` of hprop:
both clocks are affine in the flag scales with proportional coefficients, and their ordinary
remainders converge, while the first clock diverges. -/
private theorem mixed_clockRatio_tendsto {m n k a : ℕ} {S : MixedSpec} {K : ScalarKernel a}
    {C : MixedCertificate K S} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) {c₀ : ℝ}
    (hprop : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0)) :
    Tendsto (fun q => (.mixed S C : PrimitiveCertificate K).clock 1 (A.arguments (D.reference q)) /
      (.mixed S C : PrimitiveCertificate K).clock 0 (A.arguments (D.reference q))) atTop (nhds c₀) := by
  have hreg : (A.clockExpression 0).IsPrimary ∧ (A.clockExpression 1).IsPrimary ∧
      Tendsto (fun q => (.mixed S C : PrimitiveCertificate K).clock 0 (A.arguments (D.reference q))) atTop atTop ∧
      Tendsto (fun q => (.mixed S C : PrimitiveCertificate K).clock 1 (A.arguments (D.reference q))) atTop atTop :=
    ⟨A.large_clock_regime.1, A.large_clock_regime.2.1, A.large_clock_regime.2.2.1,
      A.large_clock_regime.2.2.2.1⟩
  obtain ⟨i0, hi0⟩ : ∃ i, A.clockExpression 0 = .primary i := by
    cases h : A.clockExpression 0 with
    | primary i => exact ⟨i, rfl⟩
    | ordinary v =>
      have hp := hreg.1
      rw [h] at hp
      exact hp.elim
  obtain ⟨i1, hi1⟩ : ∃ i, A.clockExpression 1 = .primary i := by
    cases h : A.clockExpression 1 with
    | primary i => exact ⟨i, rfl⟩
    | ordinary v =>
      have hp := hreg.2.1
      rw [h] at hp
      exact hp.elim
  have hc : (A.primary i1).coefficient = c₀ • (A.primary i0).coefficient := by
    have h := hprop
    rw [hi0, hi1] at h
    exact h
  -- the clocks are affine in the flag scales along the reference sequence
  have hclock : ∀ j : Fin 2, ∀ q, (.mixed S C : PrimitiveCertificate K).clock j (A.arguments (D.reference q)) =
      ∑ l, (if j = 0 then (A.primary i0).coefficient l else (A.primary i1).coefficient l) * D.scale (D.reference q) l +
        (if j = 0 then (A.primary i0).ordinary.value else (A.primary i1).ordinary.value)
          (fun t => D.reference q (Fin.castAdd k t)) := by
    intro j q
    have hmem : D.reference q ∈ D.domain := ⟨D.reference_ordinary q, D.reference_free q⟩
    rw [A.clock_identity _ hmem j]
    fin_cases j
    · simp [hi0, ClockExpression.eval, PrimaryCombination.eval]
    · simp [hi1, ClockExpression.eval, PrimaryCombination.eval]
  have h0 : ∀ q, (.mixed S C : PrimitiveCertificate K).clock 0 (A.arguments (D.reference q)) =
      ∑ l, (A.primary i0).coefficient l * D.scale (D.reference q) l +
        (A.primary i0).ordinary.value (fun t => D.reference q (Fin.castAdd k t)) := fun q => by
    simpa using hclock 0 q
  have h1 : ∀ q, (.mixed S C : PrimitiveCertificate K).clock 1 (A.arguments (D.reference q)) =
      ∑ l, (A.primary i1).coefficient l * D.scale (D.reference q) l +
        (A.primary i1).ordinary.value (fun t => D.reference q (Fin.castAdd k t)) := fun q => by
    simpa using hclock 1 q
  -- the ordinary remainders converge to their values at the base point
  have hord : ∀ P : PrimaryCombination D, Tendsto (fun q => P.ordinary.value (fun t => D.reference q (Fin.castAdd k t)))
      atTop (nhds (P.ordinary.value b)) := fun P =>
    ((P.ordinary.analytic b D.ordinary_contains).continuousAt.tendsto).comp D.ordinary_limit
  -- the first clock is `c₀` times the scale part of the zeroth clock plus a convergent remainder
  have hsplit : ∀ q, (.mixed S C : PrimitiveCertificate K).clock 1 (A.arguments (D.reference q)) =
      c₀ * (.mixed S C : PrimitiveCertificate K).clock 0 (A.arguments (D.reference q)) +
        ((A.primary i1).ordinary.value (fun t => D.reference q (Fin.castAdd k t)) -
          c₀ * (A.primary i0).ordinary.value (fun t => D.reference q (Fin.castAdd k t))) := by
    intro q
    rw [h0 q, h1 q]
    have hs : ∑ l, (A.primary i1).coefficient l * D.scale (D.reference q) l =
        c₀ * ∑ l, (A.primary i0).coefficient l * D.scale (D.reference q) l := by
      rw [hc, Finset.mul_sum]
      simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hs]
    ring
  have hT0 : Tendsto (fun q => (.mixed S C : PrimitiveCertificate K).clock 0 (A.arguments (D.reference q)))
      atTop atTop := hreg.2.2.1
  have hX : Tendsto (fun q => (A.primary i1).ordinary.value (fun t => D.reference q (Fin.castAdd k t)) -
      c₀ * (A.primary i0).ordinary.value (fun t => D.reference q (Fin.castAdd k t))) atTop
      (nhds ((A.primary i1).ordinary.value b - c₀ * (A.primary i0).ordinary.value b)) :=
    (hord _).sub ((hord _).const_mul c₀)
  have hlim : Tendsto (fun q => c₀ +
      ((A.primary i1).ordinary.value (fun t => D.reference q (Fin.castAdd k t)) -
        c₀ * (A.primary i0).ordinary.value (fun t => D.reference q (Fin.castAdd k t))) /
      (.mixed S C : PrimitiveCertificate K).clock 0 (A.arguments (D.reference q))) atTop (nhds (c₀ + 0)) :=
    tendsto_const_nhds.add (hX.div_atTop hT0)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hT0.eventually_gt_atTop 0] with q hq
  rw [hsplit q, add_div, mul_div_assoc, div_self hq.ne', mul_one]

/-- The coefficient ratio `c₀` of a mixed flag map: `c₀` is the limiting slope for a non-damped
model, and it is nonnegative in general (both clocks diverge). -/
private theorem mixed_coeffRatio_facts {m n k a : ℕ} {S : MixedSpec} {K : ScalarKernel a}
    {C : MixedCertificate K S} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) {c₀ : ℝ}
    (hprop : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0)) :
    (S.damped = false → c₀ = S.slopeLimit) ∧ 0 ≤ c₀ := by
  have hlim := mixed_clockRatio_tendsto A hprop
  have hT0 : Tendsto (fun q => (.mixed S C : PrimitiveCertificate K).clock 0 (A.arguments (D.reference q)))
      atTop atTop := A.large_clock_regime.2.2.1
  have hT1 : Tendsto (fun q => (.mixed S C : PrimitiveCertificate K).clock 1 (A.arguments (D.reference q)))
      atTop atTop := A.large_clock_regime.2.2.2.1
  refine ⟨fun hd => tendsto_nhds_unique hlim (A.large_clock_regime.2.2.2.2.1 hd), ?_⟩
  apply ge_of_tendsto hlim
  filter_upwards [hT0.eventually_gt_atTop 0, hT1.eventually_gt_atTop 0] with q h0 h1
  exact div_nonneg h1.le h0.le

/-- At a ratio `c₀ ≥ 0` that is the limiting slope of a non-damped model, or any ratio of a damped
model, every rate is nonnegative and every fast rate is at least `fastLower`. -/
private theorem mixed_rates_at (S : MixedSpec) {c₀ : ℝ} (hd : S.damped = false → c₀ = S.slopeLimit) :
    (∀ j, 0 ≤ S.left.rate c₀ j) ∧ (∀ j, 0 ≤ S.right.rate c₀ j) ∧
      (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      (∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) := by
  by_cases hdamp : S.damped = true
  · obtain ⟨hL, hR⟩ := S.damped_rates hdamp
    have hrL : ∀ c j, S.left.rate c j = S.left.intercept j := fun c j => by
      simp [MixedRateList.rate, (hL j).1]
    have hrR : ∀ c j, S.right.rate c j = S.right.intercept j := fun c j => by
      simp [MixedRateList.rate, (hR j).1]
    refine ⟨fun j => ?_, fun j => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hrL]; exact_mod_cast (hL j).2.1.le
    · rw [hrR]; exact_mod_cast (hR j).2.1.le
    · have h := S.fast_rates.1 j hj
      rw [hrL] at h ⊢
      exact h
    · have h := S.fast_rates.2 j hj
      rw [hrR] at h ⊢
      exact h
  · have hf : S.damped = false := by simpa using hdamp
    have hc0 := hd hf
    subst hc0
    refine ⟨fun j => ?_, fun j => ?_, S.fast_rates.1, S.fast_rates.2⟩
    · rcases S.slopeLimit_nonnegative.eq_or_lt with h0 | hpos
      · have h := (S.zero_limit_rates hf h0.symm).1 j
        simpa [MixedRateList.rate, ← h0] using h.1
      · exact le_of_lt ((S.positive_limit_rates hf hpos).1 j)
    · rcases S.slopeLimit_nonnegative.eq_or_lt with h0 | hpos
      · have h := (S.zero_limit_rates hf h0.symm).2 j
        simpa [MixedRateList.rate, ← h0] using h.1
      · exact le_of_lt ((S.positive_limit_rates hf hpos).2 j)

/-- A tree coefficient of clock power `a` above the cluster bound `⌊2ν/λ⌋₊` is zero. -/
private theorem mixedTreeClusterSum_eq_zero {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 ≤ S.left.rate c₀ j) ∧ ∀ j, 0 ≤ S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 ≤ c₀) (ν : ℝ) (a q : ℕ) (hbad : ⌊2 * ν / S.fastLower⌋₊ < a)
    (x : MixedCoefficientPoint S) (H : ℂ) : mixedTreeClusterSum c₀ ν a q x H = 0 := by
  unfold mixedTreeClusterSum
  refine (tsum_congr fun T => ?_).trans tsum_zero
  split_ifs with h
  · exfalso
    have hcard := mcCluster_card_nn hrates hfast hc₀ T ν
    have h2 := h.2
    omega
  · rfl

/-! ### Invariants of the jet recipes (private helpers) -/

/-- The derivative of `s ↦ g (a - c s)` at `s0` is `-c` times the derivative of `g` at `a - c s0`. -/
private theorem deriv_affine_neg (g : ℂ → ℂ) (a c s0 : ℂ) :
    deriv (fun s => g (a - c * s)) s0 = -(c * deriv g (a - c * s0)) := by
  have hml := deriv_comp_mul_left (f := fun u => g (a - u)) (c := c) (x := s0)
  have hcs := deriv_comp_const_sub (f := g) (a := a) (x := c * s0)
  simp only [smul_eq_mul] at hml
  rw [hcs] at hml
  rw [show (fun s => g (a - c * s)) = (fun s => (fun u => g (a - u)) (c * s)) from rfl, hml]
  ring

/-- The coefficients of a recipe depend on the clock remainders only through `o_W - c₀ o_L`. -/
private def MixedRecipeTranslation {S : MixedSpec} (c₀ : ℝ) (R : MixedComplexRecipe S) : Prop :=
  ∀ (p : ℕ) (x : MixedCoefficientPoint S) (oL oW : ℂ),
    R.coefficient p x oL oW = R.coefficient p x 0 (oW - (c₀ : ℂ) * oL)

/-- The coefficients of a recipe vanish at monomials whose clock power exceeds the cluster bound
`⌊2ν/λ⌋₊` of their charge `ν`. -/
private def MixedRecipeClusterVanishing {S : MixedSpec} (R : MixedComplexRecipe S) : Prop :=
  ∀ (p : ℕ) (x : MixedCoefficientPoint S) (oL oW : ℂ),
    ⌊2 * (R.monomial p).rate 0 / S.fastLower⌋₊ < (R.monomial p).clockPower 0 →
      R.coefficient p x oL oW = 0

private theorem mixedMonomialShift_rate (μ : MixedMonomial) (k : ℕ) :
    (mixedMonomialShift μ k).rate = μ.rate := by
  unfold mixedMonomialShift
  split <;> rfl

private theorem mixedMonomialShift_clockPower_le (μ : MixedMonomial) (k : ℕ) :
    (mixedMonomialShift μ k).clockPower 0 ≤ μ.clockPower 0 := by
  unfold mixedMonomialShift
  split <;> simp [Function.update]

private theorem translation_derivative {S : MixedSpec} {c₀ : ℝ} {R : MixedComplexRecipe S}
    (hR : MixedRecipeTranslation c₀ R) (v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ) :
    MixedRecipeTranslation c₀ (MixedComplexRecipe.derivative v vL vW R) := by
  intro p x oL oW
  simp only [MixedComplexRecipe.derivative]
  by_cases hp : p % 11 = 0
  · simp only [hp, if_true]
    have e1 : (fun y => R.coefficient (p / 11) y oL oW) =
        fun y => R.coefficient (p / 11) y 0 (oW - (c₀ : ℂ) * oL) := funext fun y => hR _ y oL oW
    have hd1 : deriv (fun s => R.coefficient (p / 11) x s oW) oL =
        -((c₀ : ℂ) * deriv (fun u => R.coefficient (p / 11) x 0 u) (oW - (c₀ : ℂ) * oL)) := by
      have e : (fun s => R.coefficient (p / 11) x s oW) =
          fun s => (fun u => R.coefficient (p / 11) x 0 u) (oW - (c₀ : ℂ) * s) :=
        funext fun s => hR _ x s oW
      rw [e]
      exact deriv_affine_neg _ _ _ _
    have hd2 : deriv (fun s => R.coefficient (p / 11) x oL s) oW =
        deriv (fun u => R.coefficient (p / 11) x 0 u) (oW - (c₀ : ℂ) * oL) := by
      have e : (fun s => R.coefficient (p / 11) x oL s) =
          fun s => (fun u => R.coefficient (p / 11) x 0 u) (s - (c₀ : ℂ) * oL) :=
        funext fun s => hR _ x oL s
      rw [e]
      exact deriv_comp_sub_const (fun u => R.coefficient (p / 11) x 0 u) (c₀ * oL : ℂ) oW
    have hd3 : deriv (fun s => R.coefficient (p / 11) x s (oW - (c₀ : ℂ) * oL)) 0 =
        -((c₀ : ℂ) * deriv (fun u => R.coefficient (p / 11) x 0 u) (oW - (c₀ : ℂ) * oL)) := by
      have e : (fun s => R.coefficient (p / 11) x s (oW - (c₀ : ℂ) * oL)) =
          fun s => (fun u => R.coefficient (p / 11) x 0 u) ((oW - (c₀ : ℂ) * oL) - (c₀ : ℂ) * s) :=
        funext fun s => hR _ x s _
      rw [e, deriv_affine_neg, mul_zero, sub_zero]
    rw [e1, hd1, hd2, hd3]
  · simp only [hp, if_false]
    rw [hR (p / 11) x oL oW]

/-- The base comparable recipe depends on the clock remainders only through `o_W - c₀ o_L`. -/
private theorem mixedComparableComplexRecipe_translation (S : MixedSpec) [Countable (OrderedMixedTree S)]
    (c₀ : ℝ) : MixedRecipeTranslation c₀ (mixedComparableComplexRecipe S c₀) := by
  intro p x oL oW
  unfold mixedComparableComplexRecipe
  by_cases h : ∃ i, mixedComparableNumbering S c₀ i = p
  · simp only [dif_pos h]
    generalize h.choose = o
    cases o with
    | none => rfl
    | some t =>
      obtain ⟨ν, a, q⟩ := t
      simp [mixedTreeClusterSum]
  · simp only [dif_neg h]

/-- The base comparable recipe vanishes at monomials whose clock power exceeds the cluster bound. -/
private theorem mixedComparableComplexRecipe_clusterVanishing (S : MixedSpec)
    [Countable (OrderedMixedTree S)] (c₀ : ℝ)
    (hrates : (∀ j, 0 ≤ S.left.rate c₀ j) ∧ ∀ j, 0 ≤ S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 ≤ c₀) : MixedRecipeClusterVanishing (mixedComparableComplexRecipe S c₀) := by
  intro p x oL oW hbad
  unfold mixedComparableComplexRecipe at hbad ⊢
  by_cases h : ∃ i, mixedComparableNumbering S c₀ i = p
  · simp only [dif_pos h] at hbad ⊢
    generalize h.choose = o at hbad ⊢
    cases o with
    | none => simp [mixedComparableMonomial] at hbad
    | some t =>
      obtain ⟨ν, a, q⟩ := t
      simp only [mixedComparableMonomial, Matrix.cons_val_zero] at hbad
      exact mixedTreeClusterSum_eq_zero hrates hfast hc₀ ν a q hbad _ _
  · simp only [dif_neg h]

/-- The derivative of a cluster-vanishing recipe is cluster-vanishing. -/
private theorem clusterVanishing_derivative {S : MixedSpec} {R : MixedComplexRecipe S}
    (hR : MixedRecipeClusterVanishing R) (v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ) :
    MixedRecipeClusterVanishing (MixedComplexRecipe.derivative v vL vW R) := by
  intro p x oL oW hbad
  simp only [MixedComplexRecipe.derivative] at hbad ⊢
  have hshift : (mixedMonomialShift (R.monomial (p / 11)) (p % 11)).clockPower 0 ≤
      (R.monomial (p / 11)).clockPower 0 := mixedMonomialShift_clockPower_le _ _
  have hrate : (mixedMonomialShift (R.monomial (p / 11)) (p % 11)).rate 0 =
      (R.monomial (p / 11)).rate 0 := by
    rw [mixedMonomialShift_rate]
  have hbad' : ⌊2 * (R.monomial (p / 11)).rate 0 / S.fastLower⌋₊ <
      (R.monomial (p / 11)).clockPower 0 := by
    rw [hrate] at hbad
    omega
  by_cases hp : p % 11 = 0
  · simp only [hp, if_true]
    have hz : ∀ (y : MixedCoefficientPoint S) (s t : ℂ), R.coefficient (p / 11) y s t = 0 :=
      fun y s t => hR (p / 11) y s t hbad'
    simp only [hz, fderiv_const_apply, deriv_const, add_zero, mul_zero, ContinuousLinearMap.zero_apply]
  · simp only [hp, if_false, hR (p / 11) x oL oW hbad', mul_zero]

/-- Every ambient jet of the base comparable recipe is translation invariant. -/
private theorem jet_translation {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (C : MixedCertificate K S) (c₀ : ℝ) :
    ∀ word : List (Fin a),
      MixedRecipeTranslation c₀ (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀))
  | [] => mixedComparableComplexRecipe_translation S c₀
  | _ :: rest => translation_derivative (jet_translation C c₀ rest) _ _ _

/-- Every ambient jet of the base comparable recipe is cluster-vanishing. -/
private theorem jet_clusterVanishing {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    [Countable (OrderedMixedTree S)] (C : MixedCertificate K S) (c₀ : ℝ)
    (hrates : (∀ j, 0 ≤ S.left.rate c₀ j) ∧ ∀ j, 0 ≤ S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 ≤ c₀) :
    ∀ word : List (Fin a),
      MixedRecipeClusterVanishing (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀))
  | [] => mixedComparableComplexRecipe_clusterVanishing S c₀ hrates hfast hc₀
  | _ :: rest => clusterVanishing_derivative (jet_clusterVanishing C c₀ hrates hfast hc₀ rest) _ _ _

/-- The second clock rate of every monomial of the base comparable recipe is nonnegative. -/
private theorem mixedComparableComplexRecipe_rate1 (S : MixedSpec) [Countable (OrderedMixedTree S)]
    (c₀ : ℝ) : ∀ p, 0 ≤ ((mixedComparableComplexRecipe S c₀).monomial p).rate 1 := by
  intro p
  unfold mixedComparableComplexRecipe
  by_cases h : ∃ i, mixedComparableNumbering S c₀ i = p
  · simp only [dif_pos h]
    generalize h.choose = o
    cases o with
    | none =>
      simp only [mixedComparableMonomial, Matrix.cons_val_one, Matrix.head_cons]
      split_ifs <;> norm_num
    | some t =>
      obtain ⟨ν, a, q⟩ := t
      simp [mixedComparableMonomial]
  · simp only [dif_neg h]
    simp only [mixedComparableMonomial, Matrix.cons_val_one, Matrix.head_cons]
    split_ifs <;> norm_num

/-- Ambient derivatives keep the nonnegativity of the second clock rate. -/
private theorem rate1_nonneg_derivative {S : MixedSpec} {R : MixedComplexRecipe S}
    (hR : ∀ p, 0 ≤ (R.monomial p).rate 1) (v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ) :
    ∀ p, 0 ≤ ((MixedComplexRecipe.derivative v vL vW R).monomial p).rate 1 := by
  intro p
  simp only [MixedComplexRecipe.derivative]
  rw [mixedMonomialShift_rate]
  exact hR _

/-- Every ambient jet of the base comparable recipe has nonnegative second clock rates. -/
private theorem jet_rate1_nonneg {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    [Countable (OrderedMixedTree S)] (C : MixedCertificate K S) (c₀ : ℝ) :
    ∀ word : List (Fin a), ∀ p,
      0 ≤ ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1
  | [] => mixedComparableComplexRecipe_rate1 S c₀
  | _ :: rest => rate1_nonneg_derivative (jet_rate1_nonneg C c₀ rest) _ _ _

/-- The first clock is `A_L Z_i (1 + Θ)` at a passage point whose slots carry the flag values:
the lead slot is `1/(A_L Z_i)` and a used ratio slot is `Z_l / Z_i`. -/
private theorem mixed_clock_eq_leadTheta {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D}
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (P : ℕ)
    (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n) (Zs : Fin m → ℂ) (Lc oL : ℂ)
    (hLc : Lc = ∑ l, ((clockCoefficients (A.clockExpression 0) l : ℝ) : ℂ) * Zs l + oL)
    (hoL : oL = (Y.clock 0).value y.2)
    (hZi : Zs (mixedLeadNode A) ≠ 0)
    (hlead : y.1 ⟨P + 1, by omega⟩ = 1 / ((mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A)))
    (hslot : ∀ l : Fin m, MixedRatioUsed A l → y.1 ⟨P + 2 + l.val, by omega⟩ = Zs l / Zs (mixedLeadNode A))
    (hcoef : ∀ l, (mixedPrimary A).coefficient l = clockCoefficients (A.clockExpression 0) l) :
    Lc = (mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A) * (1 + mixedTheta Y P y) := by
  have hAL : (mixedLeadCoeff A : ℂ) ≠ 0 := by
    exact_mod_cast (mixedLeadCoeff_pos A).ne'
  have hAZ : (mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A) ≠ 0 := mul_ne_zero hAL hZi
  have hterm : ∀ l : Fin m,
      (mixedRatioCoeff A l : ℂ) * y.1 ⟨P + 2 + l.val, by omega⟩ * ((mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A)) =
        (if l = mixedLeadNode A then 0 else (clockCoefficients (A.clockExpression 0) l : ℂ)) * Zs l := by
    intro l
    by_cases hl : l = mixedLeadNode A
    · subst hl
      simp [mixedRatioCoeff]
    · by_cases hc : (mixedPrimary A).coefficient l = 0
      · have hc' : clockCoefficients (A.clockExpression 0) l = 0 := by rw [← hcoef, hc]
        simp [mixedRatioCoeff, hl, hc, hc']
      · have hused : MixedRatioUsed A l := ⟨hl, hc⟩
        have hc' : ((clockCoefficients (A.clockExpression 0) l : ℝ) : ℂ) =
            (((mixedPrimary A).coefficient l : ℝ) : ℂ) := by rw [hcoef]
        simp only [mixedRatioCoeff, hl, if_false, ite_false]
        rw [hslot l hused, hc']
        push_cast
        field_simp
  have hsum : ∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * y.1 ⟨P + 2 + l.val, by omega⟩ *
      ((mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A)) =
      ∑ l : Fin m, (if l = mixedLeadNode A then 0 else (clockCoefficients (A.clockExpression 0) l : ℂ)) * Zs l :=
    Finset.sum_congr rfl fun l _ => hterm l
  have hci : (clockCoefficients (A.clockExpression 0) (mixedLeadNode A) : ℂ) = (mixedLeadCoeff A : ℂ) := by
    rw [← hcoef]
    rfl
  have hcsplit : ∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) * Zs l =
      (mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A) +
        ∑ l : Fin m, (if l = mixedLeadNode A then 0 else (clockCoefficients (A.clockExpression 0) l : ℂ)) * Zs l := by
    have h1 : ∀ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) * Zs l =
        (if l = mixedLeadNode A then (mixedLeadCoeff A : ℂ) * Zs l else 0) +
          (if l = mixedLeadNode A then 0 else (clockCoefficients (A.clockExpression 0) l : ℂ)) * Zs l := by
      intro l
      by_cases hl : l = mixedLeadNode A
      · subst hl
        simp [hci]
      · simp [hl]
    rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hS1 : (∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * y.1 ⟨P + 2 + l.val, by omega⟩) *
      ((mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A)) =
      ∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * y.1 ⟨P + 2 + l.val, by omega⟩ *
        ((mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A)) :=
    Finset.sum_mul _ _ _
  have hy : (mixedLeadCoeff A : ℂ) * Zs (mixedLeadNode A) * (oL * y.1 ⟨P + 1, by omega⟩) = oL := by
    rw [hlead]
    field_simp
  unfold mixedTheta
  rw [← hoL] at *
  linear_combination hLc + hcsplit - hsum - hS1 - hy

/-- A dependent lead scale is the exponential of its triangular formula. -/
private theorem flagScales_lead {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D}
    (A : PrimitiveFlagMap (.mixed S C) D) (x : ComplexSpace (n + k)) :
    flagScales E x (mixedLeadNode A) = Complex.exp
      (∑ j, (F.coefficient (mixedLeadNode A) j : ℂ) * flagScales E x j +
        E.background (complexOrdinaryPart x) (mixedLeadNode A)) :=
  flagScaleVector_dep F _ _ _ ((mixedPrimary A).primary_logs _ (mixedLeadCoeff_pos A).ne')

/-- A used ratio node is dependent, so its scale is the exponential of its triangular formula. -/
private theorem flagScales_slot {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D}
    (A : PrimitiveFlagMap (.mixed S C) D) (x : ComplexSpace (n + k)) (l : Fin m)
    (hl : (mixedPrimary A).coefficient l ≠ 0) :
    flagScales E x l = Complex.exp
      (∑ j, (F.coefficient l j : ℂ) * flagScales E x j + E.background (complexOrdinaryPart x) l) :=
  flagScaleVector_dep F _ _ _ ((mixedPrimary A).primary_logs l hl)

/-- The lead slot `P + 1` of the presentation is `1 / (A_L Z_i)`. -/
private theorem argument_lead_value {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D}
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (ν : ℝ) (P : ℕ)
    (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 (mixedExponent A ν P ⟨P + 1, by omega⟩) x *
        mixedFactor Y ν P ⟨P + 1, by omega⟩ (complexOrdinaryPart x) =
      1 / ((mixedLeadCoeff A : ℂ) * flagScales E x (mixedLeadNode A)) := by
  have hZ := flagScales_lead (E := E) A x
  have hAL : (mixedLeadCoeff A : ℂ) ≠ 0 := by
    exact_mod_cast (mixedLeadCoeff_pos A).ne'
  simp only [mixedExponent, mixedFactor, flagShiftFrom, Fin.val_mk, le_refl, if_true, lt_irrefl,
    Nat.lt_irrefl, Nat.add_one_ne_zero, if_false, ite_true, ite_false, not_le]
  rw [hZ]
  simp only [Nat.not_succ_le_self, if_false, ite_false, Complex.exp_add, Complex.exp_neg, zero_le, if_true]
  have h1 : Complex.exp (E.background (complexOrdinaryPart x) (mixedLeadNode A)) ≠ 0 := Complex.exp_ne_zero _
  have h2 : Complex.exp (∑ j, (F.coefficient (mixedLeadNode A) j : ℂ) * flagScales E x j) ≠ 0 :=
    Complex.exp_ne_zero _
  field_simp

/-- An extracted slot `t ≤ P` at a nonzero charge is `exp(-ν L) Z_i^t`, with `L` the complex clock. -/
private theorem argument_low_value {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D}
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (ν : ℝ) (hν : ν ≠ 0) (P : ℕ)
    (t : Fin (P + m + 2)) (ht : t.val ≤ P) (x : ComplexSpace (n + k))
    (hcoef : ∀ l, (mixedPrimary A).coefficient l = clockCoefficients (A.clockExpression 0) l) :
    flagShiftFrom E 0 (mixedExponent A ν P t) x * mixedFactor Y ν P t (complexOrdinaryPart x) =
      Complex.exp (-(ν : ℂ) * (∑ l, (clockCoefficients (A.clockExpression 0) l : ℂ) * flagScales E x l +
        (Y.clock 0).value (complexOrdinaryPart x))) * flagScales E x (mixedLeadNode A) ^ t.val := by
  have hZ := flagScales_lead (E := E) A x
  simp only [mixedExponent, mixedFactor, flagShiftFrom, ht, if_true, hν, if_false]
  rw [hZ, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcoef, zero_le, if_true, Finset.sum_sub_distrib,
    Finset.mul_sum, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sub,
    Nat.cast_sum, sub_mul, mul_sub, neg_sub]
  simp only [mul_assoc]
  simp only [← Finset.mul_sum]
  ring

/-- A used ratio slot is the ratio `Z_l / Z_i` of the flag scales. -/
private theorem argument_used_value {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D}
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (ν : ℝ) (P : ℕ) (l : Fin m)
    (hl : MixedRatioUsed A l) (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 (mixedExponent A ν P ⟨P + 2 + l.val, by omega⟩) x *
        mixedFactor Y ν P ⟨P + 2 + l.val, by omega⟩ (complexOrdinaryPart x) =
      flagScales E x l / flagScales E x (mixedLeadNode A) := by
  have hZi := flagScales_lead (E := E) A x
  have hZl := flagScales_slot (E := E) A x l hl.2
  have h1 : ¬ (P + 2 + l.val ≤ P) := by omega
  have h2 : ¬ (P + 2 + l.val = P + 1) := by omega
  have h3 : P + 2 ≤ P + 2 + l.val := by omega
  have hidx : P + 2 + l.val - (P + 2) = l.val := by omega
  simp only [mixedExponent, mixedFactor, flagShiftFrom, h1, h2, h3, dif_pos, hidx, Fin.eta, hl,
    if_true, if_false, not_le, Nat.add_sub_cancel_left]
  rw [hZl, hZi, ← Complex.exp_sub, ← Complex.exp_add]
  congr 1
  simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, zero_le, if_true,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sub]
  ring

/-- Powers of the clock: `L^c (L⁻¹)^d = L^(c-d)` when `d ≤ c`, and `= (L⁻¹)^(d-c)` when `c ≤ d`. -/
private theorem pow_mul_inv_pow_sub {L : ℂ} (hL : L ≠ 0) (c d : ℕ) :
    (d ≤ c → L ^ c * (L⁻¹) ^ d = L ^ (c - d)) ∧ (c ≤ d → L ^ c * (L⁻¹) ^ d = (L⁻¹) ^ (d - c)) := by
  constructor
  · intro h
    obtain ⟨e, rfl⟩ : ∃ e, c = d + e := ⟨c - d, by omega⟩
    have hcancel : L ^ d * (L⁻¹) ^ d = 1 := by rw [← mul_pow, mul_inv_cancel₀ hL, one_pow]
    rw [Nat.add_sub_cancel_left, pow_add]
    linear_combination (L ^ e) * hcancel
  · intro h
    obtain ⟨e, rfl⟩ : ∃ e, d = c + e := ⟨d - c, by omega⟩
    have hcancel : L ^ c * (L⁻¹) ^ c = 1 := by rw [← mul_pow, mul_inv_cancel₀ hL, one_pow]
    rw [Nat.add_sub_cancel_left, pow_add]
    linear_combination ((L⁻¹) ^ e) * hcancel

/-- The clock part of a monomial is `exp(-ν L) L^c (L⁻¹)^d` at a passage point, whenever the
monomial is not one of the zero terms: at charge zero `c ≤ d`, and at a nonzero charge the extracted
power `c - d` lies within the presentation size. -/
private theorem mixedClockPart_eq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D}
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (ν : ℝ) (P : ℕ)
    (μ : MixedMonomial) (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n) (L AL Zi : ℂ)
    (hL : L = AL * Zi * (1 + mixedTheta Y P y)) (hu : 1 + mixedTheta Y P y ≠ 0)
    (hAZ : AL * Zi ≠ 0) (hlead : y.1 ⟨P + 1, by omega⟩ * (1 + mixedTheta Y P y)⁻¹ = L⁻¹)
    (hlow : ν ≠ 0 → ∀ t : ℕ, (ht : t ≤ P) → y.1 ⟨t, by omega⟩ = Complex.exp (-(ν : ℂ) * L) * Zi ^ t)
    (hAL : ν ≠ 0 → (mixedLeadCoeff A : ℂ) = AL)
    (hν0 : ν = 0 → μ.clockPower 0 ≤ μ.inversePower 0)
    (hν1 : ν ≠ 0 → μ.inversePower 0 ≤ μ.clockPower 0 → μ.clockPower 0 - μ.inversePower 0 ≤ P) :
    mixedClockPart Y ν P μ y =
      Complex.exp (-(ν : ℂ) * L) * L ^ μ.clockPower 0 * (L⁻¹) ^ μ.inversePower 0 := by
  have hL0 : L ≠ 0 := by
    rw [hL]
    exact mul_ne_zero hAZ hu
  obtain ⟨hdc, hcd⟩ := pow_mul_inv_pow_sub hL0 (μ.clockPower 0) (μ.inversePower 0)
  unfold mixedClockPart
  by_cases hν : ν = 0
  · subst hν
    have hc := hν0 rfl
    simp only [if_true, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul]
    rw [if_pos hc, hcd hc, hlead]
  · simp only [if_neg hν]
    by_cases hdc' : μ.inversePower 0 ≤ μ.clockPower 0
    · rw [if_pos hdc']
      have hP := hν1 hν hdc'
      rw [dif_pos hP, hAL hν, hlow hν _ hP]
      rw [mul_assoc, hdc hdc', hL, mul_pow (AL * Zi) (1 + mixedTheta Y P y), mul_pow AL (1 + mixedTheta Y P y)]
      ring
    · rw [if_neg hdc', hlow hν 0 (Nat.zero_le _), hlead, pow_zero, mul_one, mul_assoc,
        hcd (by omega)]

/-- At band zero no small argument is extracted, so the evaluation point has the actual arguments. -/
private theorem pointAt_zero_fst {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {E : FlagChartExtension C} (P : FlagPresentation E)
    (x : ComplexSpace (n + k)) (t : Fin P.count) : (P.pointAt 0 x).1 t = P.argument t x := by
  simp [FlagPresentation.pointAt, FlagPresentation.Early]

/-- The lead primary coefficients are the coefficients of the first clock. -/
private theorem mixedPrimary_coefficient_eq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D) (l : Fin m) :
    (mixedPrimary A).coefficient l = clockCoefficients (A.clockExpression 0) l := by
  unfold mixedPrimary
  have h := (mixed_first_clock_primary A).choose_spec
  generalize (mixed_first_clock_primary A).choose = r at h ⊢
  rw [h]
  rfl

/- Proof sketch. `x ∈ (M.presentation ν hν).extractDomain 0`: `pointAt 0 x` has all slots at their actual values (no slot is
early at band `0`). Term by term (`mixedRecipeChargeValue`, `mixedChargeFunction`, same filter): the coefficient at
`(coef, o_L, o_W)` equals the coefficient at `(coef, 0, o_W - c₀ o_L)` (the jet coefficients of the comparable recipe depend on
`(o_L, o_W)` only through `o_W - c₀ o_L`: induction on `word` — `mixedTreeClusterSum … (oW - c₀ oL)` and the free coordinate
for the empty word; `∂_{oL} = -c₀ ∂_H`, `∂_{oW} = ∂_H` on such functions); `o_W - c₀ o_L = W - c₀ L` at the passage point
(`flagComplexClock` with `X.proportional`-type coefficient identity, here `hprop`); the clock part at actual arguments is
`e^{-νL} L^{c-d}` (`Q_p = Z_i^p e^{-νL}` times its factor is `(A_L Z_i)^{...}`-type: `argument p x = exp (p B_i - ν o_L) ·
flagShiftFrom E 0 (ν c - p F_i) x`, and `L = A_L Z_i (1 + Θ)`, `h₀ (1 + Θ)⁻¹ = L⁻¹`), for every term with `c ≤ d + size ν`, which
holds for all terms with nonzero coefficient (`M.size_bound`: clock powers of the jet recipe are at most the cluster size minus
one, `≤ ⌈2ν/a⌉₊`); at charge zero `c = 0`. -/
/-- At a point of the band-zero extraction domain the charge part is the charge function at the passage point. -/
theorem mixed_chargePart_eq_function {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
    {A : PrimitiveFlagMap (.mixed S C) D}
    (hprop : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0))
    (Y : MixedChartData A E)
    (M : MixedChargeRooms G Y (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀)
    (ν : ℝ) (hν : 0 ≤ ν) {x : ComplexSpace (n + k)} (hx : x ∈ (M.presentation ν hν).extractDomain 0) :
    M.chargePart ν x = mixedChargeFunction (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν
      (Y.point x) := by
  obtain ⟨hd, hc0⟩ := mixed_coeffRatio_facts A hprop
  obtain ⟨hr0, hr1, hf0, hf1⟩ := mixed_rates_at S hd
  have hTr := jet_translation (S := S) C c₀ word
  have hCV := jet_clusterVanishing (S := S) C c₀ ⟨hr0, hr1⟩ ⟨hf0, hf1⟩ hc0 word
  have hN1 := jet_rate1_nonneg (S := S) C c₀ word
  have hsz := M.size_bound ν
  have hroom : ‖mixedTheta Y (M.size ν) ((M.presentation ν hν).pointAt 0 x)‖ < 1 / 4 := hx.2.2.2.1
  rw [MixedChargeRooms.chargePart, dif_pos hν]
  show mixedRecipeChargeValue Y (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν
    (M.size ν) ((M.presentation ν hν).pointAt 0 x) = _
  unfold mixedRecipeChargeValue mixedChargeFunction
  obtain ⟨y0, hy0⟩ : ∃ y0 : (Fin (M.size ν + m + 2) → ℂ) × ComplexSpace n,
      y0 = (M.presentation ν hν).pointAt 0 x := ⟨_, rfl⟩
  rw [← hy0] at hroom ⊢
  have hy2 : y0.2 = complexOrdinaryPart x := by rw [hy0]; rfl
  have hy1 : ∀ t : Fin (M.size ν + m + 2), y0.1 t = (M.presentation ν hν).argument t x := fun t => by
    rw [hy0]
    exact pointAt_zero_fst (M.presentation ν hν) x t
  have hAL : (mixedLeadCoeff A : ℂ) ≠ 0 := by
    exact_mod_cast (mixedLeadCoeff_pos A).ne'
  have hZi : flagScales E x (mixedLeadNode A) ≠ 0 := by
    rw [flagScales_lead A x]
    exact Complex.exp_ne_zero _
  have hlead : y0.1 ⟨M.size ν + 1, by omega⟩ =
      1 / ((mixedLeadCoeff A : ℂ) * flagScales E x (mixedLeadNode A)) := by
    rw [hy1]
    exact argument_lead_value Y ν (M.size ν) x
  have hslot : ∀ l : Fin m, MixedRatioUsed A l →
      y0.1 ⟨M.size ν + 2 + l.val, by omega⟩ = flagScales E x l / flagScales E x (mixedLeadNode A) :=
    fun l hl => by
      rw [hy1]
      exact argument_used_value Y ν (M.size ν) l hl x
  have hlow : ν ≠ 0 → ∀ t : ℕ, (ht : t ≤ M.size ν) → y0.1 ⟨t, by omega⟩ =
      Complex.exp (-(ν : ℂ) * flagComplexClock E (A.clockExpression 0) (Y.clock 0) x) *
        flagScales E x (mixedLeadNode A) ^ t := by
    intro hν0 t ht
    rw [hy1]
    exact argument_low_value Y ν hν0 (M.size ν) ⟨t, by omega⟩ ht x (fun l => mixedPrimary_coefficient_eq A l)
  have hu : 1 + mixedTheta Y (M.size ν) y0 ≠ 0 := by
    intro h
    have h' : mixedTheta Y (M.size ν) y0 = -1 := by linear_combination h
    rw [h'] at hroom
    norm_num at hroom
  have hL := mixed_clock_eq_leadTheta Y (M.size ν) y0 (flagScales E x)
    (flagComplexClock E (A.clockExpression 0) (Y.clock 0) x) ((Y.clock 0).value (complexOrdinaryPart x))
    rfl (by rw [hy2]) hZi hlead hslot (fun l => mixedPrimary_coefficient_eq A l)
  have hAZ : (mixedLeadCoeff A : ℂ) * flagScales E x (mixedLeadNode A) ≠ 0 := mul_ne_zero hAL hZi
  have hlead' : y0.1 ⟨M.size ν + 1, by omega⟩ * (1 + mixedTheta Y (M.size ν) y0)⁻¹ =
      (flagComplexClock E (A.clockExpression 0) (Y.clock 0) x)⁻¹ := by
    rw [hlead, hL]
    field_simp
  have hW : flagComplexClock E (A.clockExpression 1) (Y.clock 1) x -
      (c₀ : ℂ) * flagComplexClock E (A.clockExpression 0) (Y.clock 0) x =
      (Y.clock 1).value (complexOrdinaryPart x) - (c₀ : ℂ) * (Y.clock 0).value (complexOrdinaryPart x) := by
    have hc1 : ∀ l, clockCoefficients (A.clockExpression 1) l = c₀ * clockCoefficients (A.clockExpression 0) l :=
      fun l => by simpa using congrFun hprop l
    have hsum : ∑ l, ((clockCoefficients (A.clockExpression 1) l : ℝ) : ℂ) * flagScales E x l =
        (c₀ : ℂ) * ∑ l, ((clockCoefficients (A.clockExpression 0) l : ℝ) : ℂ) * flagScales E x l := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [hc1 l]
      push_cast
      ring
    unfold flagComplexClock
    rw [hsum]
    ring
  refine tsum_congr fun p => ?_
  dsimp only [MixedChartData.point]
  rw [hy2]
  split_ifs with hc
  · obtain ⟨hcr, -, -, -, -⟩ := hc
    by_cases hz : (ν = 0 → ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 0 ≤ ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 0) ∧
        (ν ≠ 0 → ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 0 ≤ ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 0 →
          ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 0 - ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 0 ≤ M.size ν)
    · rw [hW, hTr p (mixedComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart x))).2
        ((Y.clock 0).value (complexOrdinaryPart x)) ((Y.clock 1).value (complexOrdinaryPart x)),
        mixedClockPart_eq Y ν (M.size ν) ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p) y0 (flagComplexClock E (A.clockExpression 0) (Y.clock 0) x)
          (mixedLeadCoeff A : ℂ) (flagScales E x (mixedLeadNode A)) hL hu (mul_ne_zero hAL hZi) hlead'
          hlow (fun _ => rfl) hz.1 hz.2]
      simp only [mixedDetuning]
      ring
    · have hbad : ⌊2 * ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 / S.fastLower⌋₊ < ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 0 := by
        have hr1p := hN1 p
        have hrate0 : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 ≤ ν := by
          have := mul_nonneg hc0 hr1p
          linarith
        by_cases hν' : ν = 0
        · have hcd : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 0 < ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 0 := by
            by_contra hh
            exact hz ⟨fun _ => not_lt.mp hh, fun h => absurd hν' h⟩
          have hr0' : 2 * ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 / S.fastLower ≤ 0 := by
            apply div_nonpos_of_nonpos_of_nonneg
            · have := mul_nonneg hc0 hr1p
              linarith
            · exact S.fastLower_positive.le
          rw [Nat.floor_eq_zero.mpr (lt_of_le_of_lt hr0' zero_lt_one)]
          exact lt_of_le_of_lt (Nat.zero_le _) hcd
        · have hdc : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 0 ≤ ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 0 := by
            by_contra hh
            exact hz ⟨fun h => absurd h hν', fun _ hh' => absurd hh' hh⟩
          have hPc : M.size ν < ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 0 - ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 0 := by
            by_contra hh
            exact hz ⟨fun h => absurd h hν', fun _ _ => not_lt.mp hh⟩
          have hmono : ⌊2 * ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 / S.fastLower⌋₊ ≤ ⌊2 * ν / S.fastLower⌋₊ := by
            apply Nat.floor_le_floor
            apply div_le_div_of_nonneg_right _ S.fastLower_positive.le
            linarith
          have hceil : ⌊2 * ν / S.fastLower⌋₊ ≤ ⌈2 * ν / S.fastLower⌉₊ := Nat.floor_le_ceil _
          omega
      have hz0 := hCV p (mixedComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart x))).2
        ((Y.clock 0).value (complexOrdinaryPart x)) ((Y.clock 1).value (complexOrdinaryPart x)) hbad
      have hz0' : (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p (mixedComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart x))).2
          0 ((Y.clock 1).value (complexOrdinaryPart x) - (c₀ : ℂ) * (Y.clock 0).value (complexOrdinaryPart x)) = 0 := by
        rw [← hTr p (mixedComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart x))).2
          ((Y.clock 0).value (complexOrdinaryPart x)) ((Y.clock 1).value (complexOrdinaryPart x))]
        exact hz0
      rw [hW, hz0', hz0]
      simp
  · rfl

/- Proof sketch (larger, assembly; split freely). Write `R₀ := mixedComparableComplexRecipe S c₀`, `R := jet C word R₀`.
(1) Plain identity on the passage domain with `Re L ≥ L₀(N)`: `P.output q - mixedFreeOutput S W x = ∑' T w_T(x) conv_T(L, W)`
(`P.tree_expansion`); split `conv_T = ∑_{ν ∈ mainCharges T, ν < N} clusterContribution_ν(L, H) + high_T` with
`‖high_T‖ ≤ K_N K^{r+1}/r! e^{-(N - ε/2) Re L}` (`mixedContourBase_spec`, high-residue part, on the passage domain after enlarging the threshold,
with the power premise `‖L‖ ≤ (Re L)^{σ + 1}`, which holds on the Cauchy polydiscs of step (3) about a point with `‖L‖ ≤ (Re L)^σ` once `Re L ≥ L₀`;
the cluster contribution radius is that of `mixedReducedCluster`); `clusterContribution_ν = e^{-νL} L^{|J|-1} ∑_q c^T_q(H) L^{-q}` for `|1/L| < ρ_ν`
(Taylor series of the reduced cluster function, `mixedClusterCoefficient`, uniform radius from the contour base); regroup the
absolutely convergent double sum by `(ν, a, q)` (`mixedTreeClusterSum`), which is `∑_{ν<N} mixedChargeFunction R₀ c₀ ν q`
(the free term lies in the charge `0` or `c₀` function). (2) Jets: both sides are holomorphic on the open domain, so their word
jets agree; the word jet of `mixedChargeFunction R₀ c₀ ν` is `mixedChargeFunction R c₀ ν` (induction on `word`: the derivative of
`coef(x, H) e^{-ρ₁ H} e^{-νL} L^{c-d}` in the direction `((vL, vW), v_x)` is the sum of the eleven pieces of
`MixedComplexRecipe.derivative` — coefficient derivative, `∂_L` of the exponential and the powers; pieces of second-clock and
detuning powers have zero coefficient). (3) Tail jets: Cauchy estimates on polydiscs of radius `1/2` in `L, W` (margin of the
domain) and the box margin; the polynomial losses are absorbed by `e^{(ε/2) Re L}`. The detuning bound `‖H‖ ≤ δ₁ Re L` with
`δ₁` small for `N, ε` (from `mixedContourBase_spec`; also `K₀ δ₁ (N + 1) ≤ ε/8`, `|B_j| ≤ K₀ ν_j`) keeps the shifts `e^{-B_j H}`
within `e^{(ε/8) Re L}` of `1` relative to `e^{-ν Re L}`, so the cluster coefficients at `|H| ≤ δ₁ Re L` (bounds on `ball 0 Hb`,
`Hb := ‖H‖ + 1`, constants `e^{O(ν Hb)}`) and the regrouping are absorbed by the slack. -/
/-- Below any charge `N` the passage jet is the sum of the charge functions of the jet recipe up to `e^{-(N - ε) Re L}`, where
`‖L‖` is at most a power of `Re L` (on the logarithmic sector alone the charges just above `N` carry powers of `L` that
`e^{ε Re L}` does not absorb). -/
theorem mixed_passage_charge_expansion {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) (C : MixedCertificate K S) (word : List (Fin a)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (P : MixedComparablePassage G c₀) :
    ∀ (N ε : ℝ) (σ : ℕ), 0 < ε → ∃ K₁ L₀ δ₁ : ℝ, 0 < δ₁ ∧ ∀ q ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
      mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude) (5 / 4 * (mixedTreeSize G).inputRadius)
        (5 / 4 * (mixedTreeSize G).parameterRadius),
      L₀ ≤ q.1.1.re → ‖q.1.1‖ ≤ q.1.1.re ^ σ → ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ δ₁ * q.1.1.re →
      ‖mixedComplexJet P C word q -
          ∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N},
            mixedChargeFunction (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν q‖ ≤
        K₁ * Real.exp (-((N - ε) * q.1.1.re)) := by
  intro N ε σ hε
  by_cases hN : N ≤ 0
  · obtain ⟨K₁, hK₁⟩ := MixedChargeExpansion.nonpositive_cutoff G C word hc₀.le hrates P hN hε
    exact ⟨K₁, 0, 1, one_pos, fun q hq hL _ _ => hK₁ q hq hL⟩
  · have hNpos : 0 < N := lt_of_not_ge hN
    cases word with
    | nil =>
      obtain ⟨K₁, L₀, δ₁, hδ₁, hb⟩ :=
        MixedChargeExpansion.exists_base_expansion G hc₀ hrates hfast P N ε σ hNpos hε
      refine ⟨K₁, L₀, δ₁, hδ₁, fun q hq hL hσ hH => ?_⟩
      have hbox : q.2 ∈ mixedCoefficientBox S (3 / 2 * (mixedTreeSize G).amplitude)
          (3 / 2 * (mixedTreeSize G).inputRadius) (3 / 2 * (mixedTreeSize G).parameterRadius) := by
        have ha := (mixedTreeSize G).amplitude_positive
        have hi := (mixedTreeSize G).input_positive
        have hp := (mixedTreeSize G).parameter_positive
        exact ⟨by linarith [hq.2.1], by linarith [hq.2.2.1],
          by linarith [hq.2.2.2.1], by linarith [hq.2.2.2.2]⟩
      exact hb q ⟨hq.1, hbox⟩ hL hσ hH
    | cons j rest =>
      obtain ⟨K₁, L₀, δ₁, hδ₁, hb⟩ :=
        MixedChargeExpansion.exists_word_expansion G C (j :: rest) hc₀ hrates hfast P N ε σ hNpos hε
      exact ⟨K₁, L₀, δ₁, hδ₁, fun q hq hL hσ hH => hb q hq.2 hL hσ hH⟩

end Hilbert16.MixedLayers
