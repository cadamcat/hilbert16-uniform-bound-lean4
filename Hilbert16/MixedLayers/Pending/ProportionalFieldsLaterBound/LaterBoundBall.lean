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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ChartBounds
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableFlag
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedTaylorBound
import Hilbert16.MixedLayers.Pending.ProportionalFieldsLaterBound.ThetaMotion
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLaterBound.LaterBoundMotion
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers.ProportionalFieldsLaterBound

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private lemma clockSlot_flagFirstIndex_le {ν : Space m} (i : Fin m) (hi : ν i ≠ 0) :
    flagFirstIndex ν ≤ i.val := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := ⟨i.val, i.isLt, by simpa using hi⟩
  have hfind : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex]
    exact dif_pos hex
  rw [hfind]
  exact Nat.find_min' hex ⟨i.isLt, by simpa using hi⟩

/-- After the leading node the clock-weighted slots of the base presentation vanish. -/
private theorem base_pointAt_clockSlot (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : ℕ) (hl : (mixedLeadNode A).val < j) (x : ComplexSpace (n + k))
    (t : Fin (X.baseRooms.size ν + m + 2)) (ht : t.val ≤ X.baseRooms.size ν) :
    ((X.baseRooms.presentation ν hν).pointAt j x).1 t = 0 := by
  by_cases hν0 : ν = 0
  · by_cases hearly : (X.baseRooms.presentation ν hν).Early j t
    · simp [FlagPresentation.pointAt, hearly]
    · have hfac : (X.baseRooms.presentation ν hν).factor t (complexOrdinaryPart x) = 0 := by
        change mixedFactor X.baseData ν (X.baseRooms.size ν) t (complexOrdinaryPart x) = 0
        unfold mixedFactor
        rw [if_pos ht, if_pos hν0]
      simp [FlagPresentation.pointAt, FlagPresentation.argument, hearly, hfac]
  · have hνpos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hν0)
    have hcoord :
        mixedExponent A ν (X.baseRooms.size ν) t (mixedLeadNode A) = ν * mixedLeadCoeff A := by
      simp [mixedExponent, ht, hν0, mixedLeadCoeff, F.triangular]
    have hne : mixedExponent A ν (X.baseRooms.size ν) t (mixedLeadNode A) ≠ 0 := by
      rw [hcoord]
      exact ne_of_gt (mul_pos hνpos (mixedLeadCoeff_pos A))
    have hearly : (X.baseRooms.presentation ν hν).Early j t := by
      change flagFirstIndex (mixedExponent A ν (X.baseRooms.size ν) t) < j
      exact (clockSlot_flagFirstIndex_le (mixedLeadNode A) hne).trans_lt hl
    simp [FlagPresentation.pointAt, hearly]

/- Use `X.exists_clock_bound` on the inner ball, `theta_motion_same_ordinary`, and
`sep_pointAt_succ_sub_le` to bound total slot motion by `5/4 * ρ`. Choose `ρ ≤ 4/5`,
`5/4 * ρ ≤ radius ν / 2`, and `(sum |ratio| + |K₀|) * (5/4 * ρ) ≤ 1/16`.
The ordinary coordinate and detuning are fixed; enlarge the coefficient box to the wide box.
Use `mixedPointAt_clockSlot` (restricted and base pointAt are definitionally equal) and
`X.baseRooms.wide_bounded`, as in the separated bounded-clock proof. Source: `08-mixed.tex:100–208,1239–1246`. -/
theorem later_bound_restrictBall (X : MixedComparableChart G c₀ word A) : ∀ ν (hν : 0 ≤ ν) (j : ℕ), (mixedLeadNode A).val < j → ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ x ∈ ((X.baseRooms.presentation ν hν).restrictBall X.radius X.radius_pos).extractDomain j,
      (∀ t, (X.baseRooms.presentation ν hν).Early (j + 1) t → ¬ (X.baseRooms.presentation ν hν).Early j t →
        ‖(X.baseRooms.presentation ν hν).argument t x‖ ≤ ρ / 4) →
      ∀ y : (Fin (X.baseRooms.presentation ν hν).count → ℂ) × ComplexSpace n,
        y.2 = ((X.baseRooms.presentation ν hν).pointAt (j + 1) x).2 →
        (∀ t, ‖y.1 t - ((X.baseRooms.presentation ν hν).pointAt (j + 1) x).1 t‖ ≤ ρ) →
        y ∈ mixedWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν) X.baseRooms.detuningBound ∧
          ‖(X.baseRooms.presentation ν hν).value y‖ ≤ M := by
  classical
  intro ν hν j hl
  obtain ⟨K₀, hK₀⟩ := X.exists_clock_bound
  obtain ⟨M₀, hM₀⟩ := X.baseRooms.wide_bounded ν hν
  let Q := X.baseRooms.size ν
  let rν := X.baseRooms.radius ν
  let Hb := X.baseRooms.detuningBound
  have hrν : 0 < rν := X.baseRooms.radius_pos ν
  have hHb : 0 < Hb := X.baseRooms.detuningBound_pos
  let Cmot : ℝ := 1 + (∑ l : Fin m, |mixedRatioCoeff A l|) + |K₀|
  have hCpos : 0 < Cmot := by
    have hs : 0 ≤ ∑ l : Fin m, |mixedRatioCoeff A l| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [Cmot]
    linarith [abs_nonneg K₀]
  let ρ : ℝ := min (4 / 5) (min (2 / 5 * rν) (1 / (20 * Cmot)))
  have hρpos : 0 < ρ := by
    dsimp only [ρ]
    exact lt_min (by norm_num) (lt_min (by positivity) (div_pos (by norm_num) (by positivity)))
  have hρ45 : ρ ≤ 4 / 5 := by
    dsimp only [ρ]
    exact min_le_left _ _
  have hρ1 : ρ ≤ 1 := hρ45.trans (by norm_num)
  have hρr : 5 / 4 * ρ ≤ rν / 2 := by
    have hρrν : ρ ≤ 2 / 5 * rν := by
      dsimp only [ρ]
      exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hslot1 : 5 / 4 * ρ ≤ 1 := by linarith
  have h5ρ : 5 / 4 * ρ ≤ 1 / (16 * Cmot) := by
    have hρC : ρ ≤ 1 / (20 * Cmot) := by
      dsimp only [ρ]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have h20 : ρ * (20 * Cmot) ≤ 1 := (le_div_iff₀ (by positivity)).mp hρC
    have h16 : (5 / 4 * ρ) * (16 * Cmot) ≤ 1 := by nlinarith
    exact (le_div_iff₀ (by positivity)).mpr h16
  have hθ16 : ((∑ l : Fin m, |mixedRatioCoeff A l|) + |K₀|) * (5 / 4 * ρ) ≤ 1 / 16 := by
    have hS : (∑ l : Fin m, |mixedRatioCoeff A l|) + |K₀| ≤ Cmot := by
      dsimp only [Cmot]
      linarith
    calc
      ((∑ l : Fin m, |mixedRatioCoeff A l|) + |K₀|) * (5 / 4 * ρ)
          ≤ Cmot * (5 / 4 * ρ) :=
            mul_le_mul_of_nonneg_right hS (by positivity)
      _ ≤ Cmot * (1 / (16 * Cmot)) := mul_le_mul_of_nonneg_left h5ρ hCpos.le
      _ = 1 / 16 := by field_simp [hCpos.ne']
  refine ⟨ρ, max M₀ 0, hρpos, hρ1, ?_⟩
  intro x hx hcurr y hy2 hyd
  let P := X.baseRooms.presentation ν hν
  have hpsucc :=
    SeparatedFieldsLaterBoundDiagnostic.sep_pointAt_succ_sub_le P j x (by positivity : 0 ≤ ρ / 4) hcurr
  have hy0d : ∀ t : Fin P.count, ‖y.1 t - (P.pointAt j x).1 t‖ ≤ 5 / 4 * ρ := by
    intro t
    have h1 := norm_add_le (y.1 t - (P.pointAt (j + 1) x).1 t)
      ((P.pointAt (j + 1) x).1 t - (P.pointAt j x).1 t)
    rw [sub_add_sub_cancel] at h1
    linarith [hyd t, hpsucc t]
  have hy2_0 : y.2 = (P.pointAt j x).2 := by
    rw [hy2]
    rfl
  have hball : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) X.radius := hx.1.2
  have hball3 : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * X.radius) :=
    Metric.ball_subset_ball (by linarith [X.radius_pos]) hball
  have hroom : P.pointAt j x ∈ mixedRoom G X.baseData c₀ Q rν Hb := hx.2.1
  have hclock : ‖(X.baseData.clock 0).value (P.pointAt j x).2‖ ≤ |K₀| := by
    rw [show (P.pointAt j x).2 = complexOrdinaryPart x by rfl]
    exact (hK₀ _ hball3 0).trans (le_abs_self _)
  have hθd := theta_motion_same_ordinary (Y := X.baseData) (P := Q)
    (y₀ := P.pointAt j x) (y := y) (H := 5 / 4 * ρ) (K₀ := |K₀|)
    (abs_nonneg _) hy2_0 hclock hy0d
  have hθy : ‖mixedTheta X.baseData Q y‖ < 1 / 2 := by
    have hsplit : ‖mixedTheta X.baseData Q y‖ ≤
        ‖mixedTheta X.baseData Q (P.pointAt j x)‖ +
          ‖mixedTheta X.baseData Q y - mixedTheta X.baseData Q (P.pointAt j x)‖ := by
      have h := norm_add_le (mixedTheta X.baseData Q (P.pointAt j x))
        (mixedTheta X.baseData Q y - mixedTheta X.baseData Q (P.pointAt j x))
      rw [add_sub_cancel] at h
      exact h
    have h0 : ‖mixedTheta X.baseData Q (P.pointAt j x)‖ < 1 / 4 := hroom.2.2.1
    linarith [hsplit, h0, hθd, hθ16]
  let h₀ : Fin (Q + m + 2) := ⟨Q + 1, by omega⟩
  have hh₀ : ‖y.1 h₀‖ < 2 * rν := by
    have hy0h : ‖(P.pointAt j x).1 h₀‖ < rν := hroom.2.2.2.1
    have hsum := norm_add_le (y.1 h₀ - (P.pointAt j x).1 h₀) ((P.pointAt j x).1 h₀)
    rw [sub_add_cancel] at hsum
    have hle : ‖y.1 h₀‖ ≤ 5 / 4 * ρ + ‖(P.pointAt j x).1 h₀‖ :=
      hsum.trans (add_le_add (hy0d h₀) le_rfl)
    have hlt : 5 / 4 * ρ + ‖(P.pointAt j x).1 h₀‖ < rν / 2 + rν :=
      add_lt_add_of_le_of_lt hρr hy0h
    linarith
  have hdet : ‖mixedDetuning X.baseData c₀ y.2‖ < 2 * Hb := by
    rw [hy2_0]
    have h0 : ‖mixedDetuning X.baseData c₀ (P.pointAt j x).2‖ < Hb := hroom.2.2.2.2
    linarith
  have hyOrd : y.2 ∈ X.baseData.ordinaryDomain := by
    rw [hy2_0]
    exact hroom.1
  have hbox :
      (mixedComplexLayout C (fun i => (X.baseData.bounded i).value y.2)).2 ∈
        mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
          (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) := by
    rw [hy2_0]
    rcases hroom.2.1 with ⟨hb1, hb2, hb3, hb4⟩
    exact ⟨lt_of_lt_of_le hb1 (by nlinarith [(mixedTreeSize G).amplitude_positive]),
      lt_of_lt_of_le hb2 (by nlinarith [(mixedTreeSize G).amplitude_positive]),
      lt_of_lt_of_le hb3 (by nlinarith [(mixedTreeSize G).input_positive]),
      lt_of_lt_of_le hb4 (by nlinarith [(mixedTreeSize G).parameter_positive])⟩
  have hwide : y ∈ mixedWideRoom G X.baseData c₀ Q rν Hb :=
    ⟨hyOrd, hbox, hθy, hh₀, hdet⟩
  have hslots : ∀ t : Fin (Q + m + 2), t.val ≤ Q → ‖y.1 t‖ ≤ 1 := by
    intro t ht
    have h0 : (P.pointAt j x).1 t = 0 := base_pointAt_clockSlot X ν hν j hl x t ht
    have hdiff := hy0d t
    rw [h0, sub_zero] at hdiff
    exact hdiff.trans hslot1
  exact ⟨hwide, (hM₀ y hwide hslots).trans (le_max_left _ _)⟩


end Hilbert16.MixedLayers.ProportionalFieldsLaterBound
