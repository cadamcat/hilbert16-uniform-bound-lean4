import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ChartBounds
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableFlag
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Extraction domains of a proportional chart choice from small late arguments
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Enlarging the radii of a coefficient box by the factor `5/4` keeps its points. -/
private theorem mem_coefficientBox_five_fourths {x : MixedCoefficientPoint S} {am ir pr : ℝ}
    (hx : x ∈ mixedCoefficientBox S am ir pr) :
    x ∈ mixedCoefficientBox S (5 / 4 * am) (5 / 4 * ir) (5 / 4 * pr) := by
  simp only [mixedCoefficientBox, Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have ha : 0 ≤ am := ((norm_nonneg _).trans_lt h1).le
  have hi : 0 ≤ ir := ((norm_nonneg _).trans_lt h3).le
  have hp : 0 ≤ pr := ((norm_nonneg _).trans_lt h4).le
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The first-clock correction is bounded by the sum of its ratio coefficients plus the clock
bound, times the bound on the slots. -/
private theorem norm_mixedTheta_le_of_small (X : MixedComparableChart G c₀ word A) (P : ℕ)
    (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n) {δ K : ℝ} (hK : 0 ≤ K)
    (hy : ∀ t, ‖y.1 t‖ ≤ δ) (hclock : ‖(X.data.clock 0).value y.2‖ ≤ K) :
    ‖mixedTheta X.data P y‖ ≤ ((∑ l : Fin m, |mixedRatioCoeff A l|) + K) * δ := by
  unfold mixedTheta
  rw [add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hy _) (abs_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul hclock (hy _) (norm_nonneg _) hK

/- Proof sketch. `K₀` from `X.exists_clock_bound`; `δ := min (X.rooms.radius ν / 2) (1 / (8 * (1 + ∑ l, |mixedRatioCoeff A l| +
|K₀|)))` (`X.rooms.radius_pos`, `mixedLeadCoeff_pos`). `extractDomain j`: the ordinary part is in
`X.data.ordinaryDomain` (box room); `pointAt j x ∈ mixedRoom`: coefficient point in the `1×` box `⊆` doubled box; early slots are
`0`, late ones are the arguments, of modulus `≤ δ`; `Θ (pointAt j x) = ∑ l, ρ_l y_{P+2+l} + o_L y_{P+1}` has modulus
`≤ (∑ |ρ_l| + |K₀|) δ < 1/4` (`‖o_L‖ ≤ K₀` on the ball); the `h₀` slot is `≤ δ < ρ_ν`; the detuning is `< Hb / 2 < Hb`. -/
/-- Points over the box room whose late arguments are small lie in the extraction domains of a charge presentation. -/
theorem mixed_extractDomain_of_small (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (j : ℕ) (x : ComplexSpace (n + k)), complexOrdinaryPart x ∈ X.boxRoom →
      (∀ t, ¬ (X.rooms.presentation ν hν).Early j t → ‖(X.rooms.presentation ν hν).argument t x‖ ≤ δ) →
      x ∈ (X.rooms.presentation ν hν).extractDomain j := by
  obtain ⟨K₀, hK₀⟩ := X.exists_clock_bound
  have hA : 0 < mixedLeadCoeff A := mixedLeadCoeff_pos A
  have hρ : 0 < X.rooms.radius ν := X.rooms.radius_pos ν
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = 1 + (∑ l : Fin m, |mixedRatioCoeff A l|) + |K₀| := ⟨_, rfl⟩
  have hMpos : 0 < M := by
    have h1 : 0 ≤ ∑ l : Fin m, |mixedRatioCoeff A l| :=
      Finset.sum_nonneg fun l _ => abs_nonneg _
    have h2 : 0 ≤ |K₀| := abs_nonneg _
    rw [hM]; linarith
  have hMle : (∑ l : Fin m, |mixedRatioCoeff A l|) + |K₀| ≤ M := by
    rw [hM]; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (X.rooms.radius ν / 2) (1 / (8 * M)) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]; exact lt_min (by linarith) (one_div_pos.mpr (by linarith))
  have hδρ : δ ≤ X.rooms.radius ν / 2 := by
    rw [hδ]; exact min_le_left _ _
  have hδM : δ * (8 * M) ≤ 1 := by
    have h : δ ≤ 1 / (8 * M) := by
      rw [hδ]; exact min_le_right _ _
    exact (le_div_iff₀ (by linarith)).mp h
  refine ⟨δ, hδpos, fun j x hbox hsmall => ?_⟩
  simp only [MixedComparableChart.boxRoom, Set.mem_inter_iff, Set.mem_ofPred_eq] at hbox
  obtain ⟨⟨hdom, hball⟩, hcoef, hdet⟩ := hbox
  have hwball : complexOrdinaryPart x ∈ Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius) :=
    Metric.ball_subset_ball (by linarith [X.radius_pos]) hball
  have hclock : ‖(X.data.clock 0).value (complexOrdinaryPart x)‖ ≤ |K₀| :=
    (hK₀ _ hwball 0).trans (le_abs_self _)
  have hdet' : ‖mixedDetuning X.data c₀ (complexOrdinaryPart x)‖ < X.rooms.detuningBound := by
    linarith [X.rooms.detuningBound_pos]
  have hslot : ∀ t, ‖((X.rooms.presentation ν hν).pointAt j x).1 t‖ ≤ δ := by
    intro t
    by_cases ht : (X.rooms.presentation ν hν).Early j t
    · simp [FlagPresentation.pointAt, ht, hδpos.le]
    · have h := hsmall t ht
      simpa [FlagPresentation.pointAt, ht] using h
  have hθlt : ‖mixedTheta X.data (X.rooms.size ν)
      ((X.rooms.presentation ν hν).pointAt j x)‖ < 1 / 4 := by
    have hθ := norm_mixedTheta_le_of_small X (X.rooms.size ν)
      ((X.rooms.presentation ν hν).pointAt j x) (abs_nonneg K₀) hslot hclock
    have hmul : ((∑ l : Fin m, |mixedRatioCoeff A l|) + |K₀|) * δ ≤ M * δ :=
      mul_le_mul_of_nonneg_right hMle hδpos.le
    have hMδ : M * δ ≤ 1 / 8 := by linarith
    linarith
  simp only [FlagPresentation.extractDomain, Set.mem_ofPred_eq]
  refine ⟨hdom, ?_⟩
  show (X.rooms.presentation ν hν).pointAt j x ∈
    mixedRoom G X.data c₀ (X.rooms.size ν) (X.rooms.radius ν) X.rooms.detuningBound
  simp only [mixedRoom]
  refine ⟨hdom, mem_coefficientBox_five_fourths hcoef, hθlt, ?_, hdet'⟩
  exact lt_of_le_of_lt (hslot _) (by linarith)

end Hilbert16.MixedLayers
