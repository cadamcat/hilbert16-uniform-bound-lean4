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
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem exists_complex_bound_in_ball {N : ℕ} {f : ComplexSpace N → ℂ}
    {U : Set (ComplexSpace N)} {c : ComplexSpace N} {ρ : ℝ}
    (hf : AnalyticOnNhd ℂ f U) (hρ : 0 < ρ)
    (hU : Metric.ball c (2 * ρ) ⊆ U) :
    ∃ M : ℝ, ∀ w ∈ Metric.ball c (3 / 2 * ρ), ‖f w‖ ≤ M := by
  have hsub : Metric.closedBall c (3 / 2 * ρ) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hU
  obtain ⟨M, hM⟩ := (isCompact_closedBall c (3 / 2 * ρ)).exists_bound_of_continuousOn
    (fun w hw => (hf w (hsub hw)).continuousAt.continuousWithinAt)
  exact ⟨M, fun w hw => hM w (Metric.ball_subset_closedBall hw)⟩

namespace MixedSeparatedChart

variable (X : MixedSeparatedChart G c₀ word A)

/- Proof sketch. As `mixed_extractDomain_of_small` (Pending/MixedCoverage.lean) with `Θ_L`, `Θ_H`, `δ` and `h₀` linear or
rational in the late arguments (`δ` is the ratio slot of `i'` times a unit), small for small arguments. -/
theorem extract_small : ∀ ν (hν : 0 ≤ ν), ∃ δ : ℝ, 0 < δ ∧ ∀ (j : ℕ) (x : ComplexSpace (n + k)),
    complexOrdinaryPart x ∈ X.boxRoom →
    (∀ t, ¬ (X.baseRooms.presentation ν hν).Early j t → ‖(X.baseRooms.presentation ν hν).argument t x‖ ≤ δ) →
    x ∈ ((X.baseRooms.presentation ν hν).restrictBall X.radius X.radius_pos).extractDomain j := by
  intro ν hν
  let P := X.baseRooms.presentation ν hν
  let Q := X.baseRooms.size ν
  have hPcount : P.count = Q + 2 * m + 2 := rfl
  have hQlt : Q < P.count := by rw [hPcount]; omega
  let AL := mixedLeadCoeff A
  let AH := mixedDetuningLeadCoeff A c₀
  have hAL : 0 < AL := mixedLeadCoeff_pos A
  have hAH : AH ≠ 0 := X.detuning_coeff
  have hAHpos : 0 < |AH| := abs_pos.mpr hAH
  have hcenter : complexify b = (fun j => (b j : ℂ)) := rfl
  have hball4 : Metric.ball (complexify b) (2 * (2 * X.radius)) ⊆ X.baseData.ordinaryDomain := by
    rw [hcenter, show 2 * (2 * X.radius) = 4 * X.radius by ring]
    exact X.ball_inside
  have hclockDomain : ∀ i : Fin 2,
      Metric.ball (complexify b) (2 * (2 * X.radius)) ⊆ (X.baseData.clock i).domain := by
    intro i w hw
    have hmem := hball4 hw
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at hmem
    fin_cases i <;> tauto
  choose Kclock hKclock using fun i : Fin 2 =>
    exists_complex_bound_in_ball (X.baseData.clock i).analytic (by
      nlinarith [X.radius_pos]) (hclockDomain i)
  let K₀ := ∑ i : Fin 2, |Kclock i|
  have hK₀ : 0 ≤ K₀ := by positivity
  have hclock : ∀ w, w ∈ Metric.ball (complexify b) (3 * X.radius) → ∀ i : Fin 2,
      ‖(X.baseData.clock i).value w‖ ≤ K₀ := by
    intro w hw i
    have hw' : w ∈ Metric.ball (complexify b) (3 / 2 * (2 * X.radius)) := by
      rw [show 3 / 2 * (2 * X.radius) = 3 * X.radius by ring_nf]
      exact hw
    have hi := hKclock i w hw'
    have hsum : |Kclock i| ≤ K₀ :=
      Finset.single_le_sum (f := fun l : Fin 2 => |Kclock l|)
        (fun l _ => abs_nonneg _) (Finset.mem_univ i)
    exact hi.trans ((le_abs_self _).trans hsum)
  let cL := (∑ l : Fin m, |mixedRatioCoeff A l|) + K₀
  let cH := (∑ l : Fin m, |mixedDetuningRatioCoeff A c₀ l|) +
    (1 + |c₀|) * K₀
  have hcL : 0 ≤ cL := by positivity
  have hcH : 0 ≤ cH := by positivity
  let δ := min (X.baseRooms.radius ν / 2)
    (min (1 / (8 * (1 + cL + cH))) (AL * X.baseRooms.radius ν / (4 * (1 + |AH|))))
  have hδpos : 0 < δ := by
    dsimp [δ]
    apply lt_min (half_pos (X.baseRooms.radius_pos ν))
    apply lt_min
    · exact one_div_pos.mpr (by positivity)
    · exact div_pos (mul_pos hAL (X.baseRooms.radius_pos ν)) (by positivity)
  have hδradius : δ ≤ X.baseRooms.radius ν / 2 := min_le_left _ _
  have hδtheta : δ ≤ 1 / (8 * (1 + cL + cH)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδdetune : δ ≤ AL * X.baseRooms.radius ν / (4 * (1 + |AH|)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδpos, ?_⟩
  intro j x hx hsmall
  have hxbox := hx
  simp only [MixedSeparatedChart.boxRoom, Set.mem_inter_iff, Set.mem_setOf_eq] at hxbox
  rcases hxbox with ⟨⟨hordinaryRestr, hball⟩, hcoeff⟩
  have hordinary := (X.baseData.mem_restrict_ordinaryDomain X.radius X.radius_pos).1 hordinaryRestr
  have hball3 : complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 * X.radius) :=
    Metric.ball_subset_ball (by nlinarith [X.radius_pos]) (by
      rw [hcenter]
      exact hball)
  have hclock0 := hclock (complexOrdinaryPart x) hball3 0
  have hclock1 := hclock (complexOrdinaryPart x) hball3 1
  have hslot : ∀ t : Fin P.count, ‖(P.pointAt j x).1 t‖ ≤ δ := by
    intro t
    by_cases he : P.Early j t
    · simpa [FlagPresentation.pointAt, he] using (le_of_lt hδpos)
    · simpa [FlagPresentation.pointAt, he] using hsmall t he
  have hcoef : (mixedComplexLayout C (fun j => (X.baseData.bounded j).value (complexOrdinaryPart x))).2 ∈
      mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
        (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius) := by
    simp only [mixedCoefficientBox, Set.mem_setOf_eq] at hcoeff ⊢
    rcases hcoeff with ⟨h1, h2, h3, h4⟩
    refine ⟨lt_of_lt_of_le h1 (by nlinarith [(mixedTreeSize G).amplitude_positive]),
      lt_of_lt_of_le h2 (by nlinarith [(mixedTreeSize G).amplitude_positive]),
      lt_of_lt_of_le h3 (by nlinarith [(mixedTreeSize G).input_positive]),
      lt_of_lt_of_le h4 (by nlinarith [(mixedTreeSize G).parameter_positive])⟩
  have hsumL : ‖∑ l : Fin m, (mixedRatioCoeff A l : ℂ) *
      (P.pointAt j x).1 ⟨Q + 1 + l.val, by omega⟩‖ ≤
      (∑ l : Fin m, |mixedRatioCoeff A l|) * δ := by
    calc
      _ ≤ ∑ l : Fin m, ‖(mixedRatioCoeff A l : ℂ) *
          (P.pointAt j x).1 ⟨Q + 1 + l.val, by omega⟩‖ := norm_sum_le _ _
      _ ≤ ∑ l : Fin m, |mixedRatioCoeff A l| * δ :=
        Finset.sum_le_sum fun l _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hslot ⟨Q + 1 + l.val, by omega⟩) (abs_nonneg _)
      _ = (∑ l : Fin m, |mixedRatioCoeff A l|) * δ := by rw [← Finset.sum_mul]
  have hsumH : ‖∑ l : Fin m, (mixedDetuningRatioCoeff A c₀ l : ℂ) *
      (P.pointAt j x).1 ⟨Q + 2 + m + l.val, by omega⟩‖ ≤
      (∑ l : Fin m, |mixedDetuningRatioCoeff A c₀ l|) * δ := by
    calc
      _ ≤ ∑ l : Fin m, ‖(mixedDetuningRatioCoeff A c₀ l : ℂ) *
          (P.pointAt j x).1 ⟨Q + 2 + m + l.val, by omega⟩‖ := norm_sum_le _ _
      _ ≤ ∑ l : Fin m, |mixedDetuningRatioCoeff A c₀ l| * δ :=
        Finset.sum_le_sum fun l _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hslot ⟨Q + 2 + m + l.val, by omega⟩) (abs_nonneg _)
      _ = (∑ l : Fin m, |mixedDetuningRatioCoeff A c₀ l|) * δ := by rw [← Finset.sum_mul]
  have hclock0div : ‖(X.baseData.clock 0).value (complexOrdinaryPart x) / (AL : ℂ)‖ ≤ K₀ / AL := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hAL]
    exact div_le_div_of_nonneg_right hclock0 hAL.le
  have hdetuningOrdinary : ‖mixedSepDetuningOrdinary X.baseData c₀ (complexOrdinaryPart x)‖ ≤
      (1 + |c₀|) * K₀ := by
    dsimp [mixedSepDetuningOrdinary]
    calc
      ‖(X.baseData.clock 1).value (complexOrdinaryPart x) -
          (c₀ : ℂ) * (X.baseData.clock 0).value (complexOrdinaryPart x)‖ ≤
          ‖(X.baseData.clock 1).value (complexOrdinaryPart x)‖ +
            ‖(c₀ : ℂ) * (X.baseData.clock 0).value (complexOrdinaryPart x)‖ := norm_sub_le _ _
      _ ≤ K₀ + |c₀| * K₀ := by
        rw [norm_mul, Complex.norm_real]
        exact add_le_add hclock1 (mul_le_mul_of_nonneg_left hclock0 (abs_nonneg _))
      _ = (1 + |c₀|) * K₀ := by ring
  have hdetuningDiv : ‖mixedSepDetuningOrdinary X.baseData c₀ (complexOrdinaryPart x) / (AH : ℂ)‖ ≤
      ((1 + |c₀|) * K₀) / |AH| := by
    rw [norm_div, Complex.norm_real]
    exact div_le_div_of_nonneg_right hdetuningOrdinary (abs_nonneg _)
  have hthetaL : ‖mixedSepThetaL X.baseData Q (P.pointAt j x)‖ < 1 / 4 := by
    have hmul : cL * δ ≤ 1 / 8 := by
      calc
        cL * δ ≤ cL * (1 / (8 * (1 + cL + cH))) :=
          mul_le_mul_of_nonneg_left hδtheta hcL
        _ = cL / (8 * (1 + cL + cH)) := by ring
        _ ≤ 1 / 8 := (div_le_iff₀ (by positivity)).2 (by nlinarith)
    have hest : ‖mixedSepThetaL X.baseData Q (P.pointAt j x)‖ ≤ cL * δ := by
      unfold mixedSepThetaL cL
      calc
        ‖(∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * (P.pointAt j x).1
              ⟨Q + 1 + l.val, by omega⟩) +
            (X.baseData.clock 0).value (P.pointAt j x).2 *
              (P.pointAt j x).1 ⟨Q, by omega⟩‖ ≤
            ‖∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * (P.pointAt j x).1
              ⟨Q + 1 + l.val, by omega⟩‖ +
            ‖(X.baseData.clock 0).value (P.pointAt j x).2 *
              (P.pointAt j x).1 ⟨Q, by omega⟩‖ := norm_add_le _ _
        _ ≤ (∑ l : Fin m, |mixedRatioCoeff A l|) * δ + K₀ * δ := by
          apply add_le_add hsumL
          rw [norm_mul]
          exact mul_le_mul hclock0 (hslot ⟨Q, by omega⟩) (norm_nonneg _) hK₀
        _ = ((∑ l : Fin m, |mixedRatioCoeff A l|) + K₀) * δ := by ring
    exact lt_of_le_of_lt hest (lt_of_le_of_lt hmul (by norm_num))
  have hthetaH : ‖mixedSepThetaH X.baseData c₀ Q (P.pointAt j x)‖ < 1 / 4 := by
    have hmul : cH * δ ≤ 1 / 8 := by
      calc
        cH * δ ≤ cH * (1 / (8 * (1 + cL + cH))) :=
          mul_le_mul_of_nonneg_left hδtheta hcH
        _ = cH / (8 * (1 + cL + cH)) := by ring
        _ ≤ 1 / 8 := (div_le_iff₀ (by positivity)).2 (by nlinarith)
    have hest : ‖mixedSepThetaH X.baseData c₀ Q (P.pointAt j x)‖ ≤ cH * δ := by
      unfold mixedSepThetaH cH
      calc
        ‖(∑ l : Fin m, (mixedDetuningRatioCoeff A c₀ l : ℂ) * (P.pointAt j x).1
              ⟨Q + 2 + m + l.val, by omega⟩) +
            mixedSepDetuningOrdinary X.baseData c₀ (P.pointAt j x).2 *
              (P.pointAt j x).1 ⟨Q + 1 + m, by omega⟩‖ ≤
            ‖∑ l : Fin m, (mixedDetuningRatioCoeff A c₀ l : ℂ) * (P.pointAt j x).1
              ⟨Q + 2 + m + l.val, by omega⟩‖ +
            ‖mixedSepDetuningOrdinary X.baseData c₀ (P.pointAt j x).2 *
              (P.pointAt j x).1 ⟨Q + 1 + m, by omega⟩‖ := norm_add_le _ _
        _ ≤ (∑ l : Fin m, |mixedDetuningRatioCoeff A c₀ l|) * δ +
            ((1 + |c₀|) * K₀) * δ := by
          apply add_le_add hsumH
          rw [norm_mul]
          exact mul_le_mul hdetuningOrdinary (hslot ⟨Q + 1 + m, by omega⟩)
            (norm_nonneg _) (mul_nonneg (by positivity) hK₀)
        _ = ((∑ l : Fin m, |mixedDetuningRatioCoeff A c₀ l|) +
            (1 + |c₀|) * K₀) * δ := by ring
    exact lt_of_le_of_lt hest (lt_of_le_of_lt hmul (by norm_num))
  have hnum : ‖(1 : ℂ) + mixedSepThetaH X.baseData c₀ Q (P.pointAt j x)‖ ≤ 5 / 4 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖mixedSepThetaH X.baseData c₀ Q (P.pointAt j x)‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 4 := by rw [norm_one]; nlinarith [hthetaH.le]
      _ = 5 / 4 := by norm_num
  have hdenLower : (3 / 4 : ℝ) ≤
      ‖(1 : ℂ) + mixedSepThetaL X.baseData Q (P.pointAt j x)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-mixedSepThetaL X.baseData Q (P.pointAt j x))
    have h' : 1 - ‖mixedSepThetaL X.baseData Q (P.pointAt j x)‖ ≤
        ‖(1 : ℂ) + mixedSepThetaL X.baseData Q (P.pointAt j x)‖ := by
      simpa [norm_neg, norm_one, sub_neg_eq_add] using h
    linarith [hthetaL]
  have hdenPos : 0 < ‖(1 : ℂ) + mixedSepThetaL X.baseData Q (P.pointAt j x)‖ :=
    lt_of_lt_of_le (by norm_num) hdenLower
  have hinv : ‖((1 : ℂ) + mixedSepThetaL X.baseData Q (P.pointAt j x))⁻¹‖ ≤ 4 / 3 := by
    calc
      _ = 1 / ‖(1 : ℂ) + mixedSepThetaL X.baseData Q (P.pointAt j x)‖ := by
        rw [norm_inv, ← one_div]
      _ ≤ 1 / (3 / 4) := one_div_le_one_div_of_le (by norm_num) hdenLower
      _ = 4 / 3 := by norm_num
  have hratio : ‖((1 : ℂ) + mixedSepThetaH X.baseData c₀ Q (P.pointAt j x)) /
      ((1 : ℂ) + mixedSepThetaL X.baseData Q (P.pointAt j x))‖ ≤ 5 / 3 := by
    rw [norm_div]
    calc
      _ = ‖(1 : ℂ) + mixedSepThetaH X.baseData c₀ Q (P.pointAt j x)‖ *
          ‖((1 : ℂ) + mixedSepThetaL X.baseData Q (P.pointAt j x))⁻¹‖ := by
        rw [norm_inv, div_eq_mul_inv]
      _ ≤ (5 / 4) * (4 / 3) :=
        mul_le_mul hnum hinv (norm_nonneg _) (by norm_num)
      _ = 5 / 3 := by norm_num
  have hcoeff : ‖(AH : ℂ) / (AL : ℂ)‖ = |AH| / AL := by
    simp [norm_div, Complex.norm_real, abs_of_pos hAL]
  have hdeltaNorm : ‖mixedSepDelta X.baseData c₀ Q (P.pointAt j x)‖ ≤
      (|AH| / AL) * δ * (5 / 3) := by
    have hprod : ‖(AH : ℂ) / (AL : ℂ)‖ *
        ‖(P.pointAt j x).1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩‖ ≤
        (|AH| / AL) * δ :=
      mul_le_mul hcoeff.le (hslot ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩)
        (norm_nonneg _) (div_nonneg (abs_nonneg _) hAL.le)
    unfold mixedSepDelta
    calc
      _ = (‖(AH : ℂ) / (AL : ℂ)‖ *
          ‖(P.pointAt j x).1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩‖) *
          ‖((1 : ℂ) + mixedSepThetaH X.baseData c₀ Q (P.pointAt j x)) /
            ((1 : ℂ) + mixedSepThetaL X.baseData Q (P.pointAt j x))‖ := by
        simp only [norm_mul, norm_div, div_eq_mul_inv]
        ac_rfl
      _ ≤ ((|AH| / AL) * δ) * (5 / 3) :=
        mul_le_mul hprod hratio (norm_nonneg _)
          (mul_nonneg (div_nonneg (abs_nonneg _) hAL.le) hδpos.le)
  have hdeltaRoom : ‖mixedSepDelta X.baseData c₀ Q (P.pointAt j x)‖ < X.baseRooms.radius ν := by
    have hcap : (|AH| / AL) * δ * (5 / 3) ≤
        (|AH| / AL) * (AL * X.baseRooms.radius ν / (4 * (1 + |AH|))) * (5 / 3) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hδdetune (div_nonneg (abs_nonneg _) hAL.le)) (by norm_num)
    have hstrict : (|AH| / AL) * (AL * X.baseRooms.radius ν / (4 * (1 + |AH|))) * (5 / 3) <
        X.baseRooms.radius ν := by
      have hfrac : (5 * |AH|) / (12 * (1 + |AH|)) < 1 := by
        apply (div_lt_iff₀ (by positivity)).2
        nlinarith [abs_nonneg AH]
      have heq : (|AH| / AL) * (AL * X.baseRooms.radius ν / (4 * (1 + |AH|))) * (5 / 3) =
          X.baseRooms.radius ν * ((5 * |AH|) / (12 * (1 + |AH|))) := by
        field_simp [ne_of_gt hAL]
        <;> ring
      rw [heq]
      exact (mul_lt_mul_of_pos_left hfrac (X.baseRooms.radius_pos ν)).trans_eq (by ring)
    exact lt_of_le_of_lt hdeltaNorm (lt_of_le_of_lt hcap hstrict)
  have hh₀Room : ‖(P.pointAt j x).1 ⟨Q, by omega⟩‖ < X.baseRooms.radius ν := by
    exact lt_of_le_of_lt (hslot ⟨Q, hQlt⟩)
      (lt_of_le_of_lt hδradius (by nlinarith [X.baseRooms.radius_pos ν]))
  have hroomBase : P.pointAt j x ∈ P.room := by
    change (P.pointAt j x).2 ∈ X.baseData.ordinaryDomain ∧
      (mixedComplexLayout C (fun j => (X.baseData.bounded j).value (P.pointAt j x).2)).2 ∈
        mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
          (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius) ∧
      ‖mixedSepThetaL X.baseData Q (P.pointAt j x)‖ < 1 / 4 ∧
      ‖mixedSepThetaH X.baseData c₀ Q (P.pointAt j x)‖ < 1 / 4 ∧
      ‖mixedSepDelta X.baseData c₀ Q (P.pointAt j x)‖ < X.baseRooms.radius ν ∧
      ‖(P.pointAt j x).1 ⟨Q, hQlt⟩‖ < X.baseRooms.radius ν
    refine ⟨?_, ?_, hthetaL, hthetaH, hdeltaRoom, hh₀Room⟩
    · simpa [FlagPresentation.pointAt] using hordinary.1
    · simpa [FlagPresentation.pointAt] using hcoef
  have hpoint : (P.restrictBall X.radius X.radius_pos).pointAt j x = P.pointAt j x := rfl
  have hroomRestrict : (P.restrictBall X.radius X.radius_pos).pointAt j x ∈
      (P.restrictBall X.radius X.radius_pos).room := by
    rw [hpoint]
    change P.pointAt j x ∈ P.room ∧
      (P.pointAt j x).2 ∈ Metric.ball (complexify b) X.radius
    exact ⟨hroomBase, by
      have hballComplex : complexOrdinaryPart x ∈ Metric.ball (complexify b) X.radius := by
        rw [hcenter]
        exact hball
      simpa [FlagPresentation.pointAt] using hballComplex⟩
  have hordinaryRestrict : complexOrdinaryPart x ∈
      (P.restrictBall X.radius X.radius_pos).ordinaryDomain := by
    change complexOrdinaryPart x ∈ P.ordinaryDomain ∧
      complexOrdinaryPart x ∈ Metric.ball (complexify b) X.radius
    exact hordinary
  exact ⟨hordinaryRestrict, hroomRestrict⟩

end MixedSeparatedChart

end Hilbert16.MixedLayers
