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
import Hilbert16.MixedLayers.Pending.MixedLatePointMotion
import Hilbert16.MixedLayers.Pending.MixedPointAtMotion
import Hilbert16.MixedLayers.Pending.MixedTaylorBound
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.ShiftBound
/-!
# Charge extractions after the leading node on small balls

After the leading node of the first clock every clock-weighted exponential of a
charge presentation is extracted, so the extraction at a prefix is a finite sum
of Taylor coefficients of the charge value at the evaluation point times shift
powers. On a complex ball of radius `exp (-C s) (C₀ W)^{-(m+1)}` about a point of
the extraction domain, where the scales from node `j` on are
bounded by `W` and their real parts by `s`, it is holomorphic and bounded by
`M exp (C s)`: `Θ`, `h₀` and the detuning move little, so the evaluation point
stays in the wide room, the Taylor coefficients stay bounded and each shift power
has modulus at most `exp (|ν|₁ (s + 1))`.

Source: `08-mixed.tex:438–517,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- A point near a point of a coefficient box lies in the box enlarged by the distance. -/
theorem mixedCoefficientBox_of_near {am ir pr d : ℝ} {x y : MixedCoefficientPoint S}
    (hx : x ∈ mixedCoefficientBox S am ir pr) (hd : ‖y - x‖ ≤ d) :
    y ∈ mixedCoefficientBox S (am + d) (ir + d) (pr + d) := by
  have h1 : ‖y.1 - x.1‖ ≤ d := (norm_fst_le (y - x)).trans hd
  have h2 : ‖y.2.1 - x.2.1‖ ≤ d :=
    ((norm_fst_le (y - x).2).trans (norm_snd_le (y - x))).trans hd
  have h3 : ‖y.2.2.1 - x.2.2.1‖ ≤ d :=
    (((norm_fst_le (y - x).2.2).trans (norm_snd_le (y - x).2)).trans (norm_snd_le (y - x))).trans hd
  have h4 : ‖y.2.2.2 - x.2.2.2‖ ≤ d :=
    (((norm_snd_le (y - x).2.2).trans (norm_snd_le (y - x).2)).trans (norm_snd_le (y - x))).trans hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc ‖y.1‖ = ‖(y.1 - x.1) + x.1‖ := by rw [sub_add_cancel]
      _ ≤ ‖y.1 - x.1‖ + ‖x.1‖ := norm_add_le _ _
      _ < am + d := by linarith [hx.1]
  · calc ‖y.2.1‖ = ‖(y.2.1 - x.2.1) + x.2.1‖ := by rw [sub_add_cancel]
      _ ≤ ‖y.2.1 - x.2.1‖ + ‖x.2.1‖ := norm_add_le _ _
      _ < am + d := by linarith [hx.2.1]
  · calc ‖y.2.2.1 - (S.stateCenter : ℂ)‖ = ‖(y.2.2.1 - x.2.2.1) + (x.2.2.1 - (S.stateCenter : ℂ))‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖y.2.2.1 - x.2.2.1‖ + ‖x.2.2.1 - (S.stateCenter : ℂ)‖ := norm_add_le _ _
      _ < ir + d := by linarith [hx.2.2.1]
  · calc ‖y.2.2.2 - complexify S.parameterCenter‖ =
          ‖(y.2.2.2 - x.2.2.2) + (x.2.2.2 - complexify S.parameterCenter)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y.2.2.2 - x.2.2.2‖ + ‖x.2.2.2 - complexify S.parameterCenter‖ := norm_add_le _ _
      _ < pr + d := by linarith [hx.2.2.2]

set_option maxHeartbeats 1600000 in
/-- After the leading node, the extraction of a nonnegative charge presentation at a prefix is holomorphic and bounded by
`M exp (c s)` on complex balls of radius `ε₀ exp (-c s) (C₀ W)^{-(m+1)}` about every point of its extraction domain whose scales from node `j` on are bounded by `W ≥ 1` and have real parts of modulus at most `s`.
Source: `08-mixed.tex:438–517,1138–1225`. -/
theorem mixedPrefix_ball (X : MixedComparableChart G c₀ word A) (j : Fin m) (α : Space j.val)
    (hl : (mixedLeadNode A).val < j.val) (hν : 0 ≤ mixedLeadCharge A α) :
    ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ (X.rooms.presentation _ hν).extractDomain j.val,
        (∀ l, j ≤ l → ‖flagScales X.extension x₀ l‖ ≤ W) →
        (∀ l, j ≤ l → |(flagScales X.extension x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ ((X.rooms.presentation _ hν).extract j.val j.isLt.le α)
          (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
          ‖(X.rooms.presentation _ hν).extract j.val j.isLt.le α x‖ ≤ M * Real.exp (c * s) := by
  classical
  set ν := mixedLeadCharge A α with hνdef
  set Pr := X.rooms.presentation ν hν with hPr
  set Pw := X.baseRooms.widePresentation ν hν with hPw
  set P := X.rooms.size ν with hP
  have hj : j.val ≤ m := j.isLt.le
  obtain ⟨K₀, hK₀⟩ := X.exists_clock_bound
  obtain ⟨K₁, hK₁⟩ := X.exists_factor_bound ν P
  set K₁' := max 1 K₁ with hK₁'
  have hK₁'1 : 1 ≤ K₁' := le_max_left _ _
  obtain ⟨C₀, hC₀, hmot⟩ := mixedLatePoint_motion X ν P
  obtain ⟨c₁, κ₁, hc₁, hκ₁, hθ⟩ := mixedPointAt_motion X ν hν j.val K₁' K₀
  have hfin := Pr.matches_finite j.val hj α
  choose Mb hMb using fun β : Fin (P + m + 2) → ℕ => mixedValue_smallTaylorCoeff_bound X ν hν β
  -- constants
  set nν : Fin (P + m + 2) → ℝ := fun t => ∑ l, |mixedExponent A ν P t l| with hnν
  have hnν0 : ∀ t, 0 ≤ nν t := fun t => Finset.sum_nonneg fun l _ => abs_nonneg _
  set cβ : (Fin (P + m + 2) → ℕ) → ℝ := fun β => ∑ t, (β t : ℝ) * nν t with hcβ
  have hcβ0 : ∀ β, 0 ≤ cβ β := fun β => Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (hnν0 t)
  set c := c₁ + ∑ β ∈ hfin.toFinset, cβ β with hc
  have hc0 : 0 ≤ c := add_nonneg hc₁ (Finset.sum_nonneg fun β _ => hcβ0 β)
  have hc₁c : c₁ ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg fun β _ => hcβ0 β)
  have hcβc : ∀ β ∈ hfin.toFinset, cβ β ≤ c := fun β hβ =>
    (Finset.single_le_sum (fun β _ => hcβ0 β) hβ).trans (le_add_of_nonneg_left hc₁)
  set M := ∑ β ∈ hfin.toFinset, |Mb β| * K₁' ^ (∑ t, β t) * Real.exp c with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun β _ => by positivity
  set B := mixedTreeSize G with hB
  set μ := min B.amplitude (min B.inputRadius B.parameterRadius) / 2 with hμ
  have hμ0 : 0 < μ := by
    have := B.amplitude_positive; have := B.input_positive; have := B.parameter_positive
    simp only [hμ]; positivity
  have hμa : μ ≤ B.amplitude / 2 := by
    simp only [hμ]; linarith [min_le_left B.amplitude (min B.inputRadius B.parameterRadius)]
  have hμi : μ ≤ B.inputRadius / 2 := by
    simp only [hμ]
    linarith [min_le_right B.amplitude (min B.inputRadius B.parameterRadius),
      min_le_left B.inputRadius B.parameterRadius]
  have hμp : μ ≤ B.parameterRadius / 2 := by
    simp only [hμ]
    linarith [min_le_right B.amplitude (min B.inputRadius B.parameterRadius),
      min_le_right B.inputRadius B.parameterRadius]
  set ρν := X.rooms.radius ν with hρν
  have hρν0 : 0 < ρν := X.rooms.radius_pos ν
  set Hb := X.rooms.detuningBound with hHb
  have hHb0 : 0 < Hb := X.rooms.detuningBound_pos
  set ε₀ := min 1 (min μ (min (1 / (8 * κ₁)) (min (ρν / (2 * κ₁)) (Hb / (2 * (1 + |c₀|)))))) with hε₀
  have hε₀0 : 0 < ε₀ := by
    simp only [hε₀]
    refine lt_min one_pos (lt_min hμ0 (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀μ : ε₀ ≤ μ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀κ : ε₀ ≤ 1 / (8 * κ₁) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀ρ : ε₀ ≤ ρν / (2 * κ₁) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₀H : ε₀ ≤ Hb / (2 * (1 + |c₀|)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε₀κ' : ε₀ * κ₁ ≤ 1 / 8 := by
    rw [le_div_iff₀ (by positivity)] at hε₀κ; linarith
  have hε₀ρ' : ε₀ * κ₁ ≤ ρν / 2 := by
    rw [le_div_iff₀ (by positivity)] at hε₀ρ; linarith
  have hε₀H' : (1 + |c₀|) * ε₀ ≤ Hb / 2 := by
    rw [le_div_iff₀ (by positivity)] at hε₀H; linarith
  refine ⟨C₀, ε₀, M, c, hC₀, hε₀0, hM0, hc0, ?_⟩
  intro W s hW hs x₀ hx₀ hWx hsx
  set ε := ε₀ * Real.exp (-(c * s)) with hε
  have hεpos : 0 < ε := by positivity
  have hexp1 : Real.exp (-(c * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hεε₀ : ε ≤ ε₀ := by
    calc ε = ε₀ * Real.exp (-(c * s)) := rfl
      _ ≤ ε₀ * 1 := mul_le_mul_of_nonneg_left hexp1 hε₀0.le
      _ = ε₀ := mul_one _
  have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
  have hεκ : ε * κ₁ * Real.exp (c₁ * s) ≤ ε₀ * κ₁ := by
    have h1 : Real.exp (-(c * s)) * Real.exp (c₁ * s) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    calc ε * κ₁ * Real.exp (c₁ * s) = ε₀ * κ₁ * (Real.exp (-(c * s)) * Real.exp (c₁ * s)) := by
          rw [hε]; ring
      _ ≤ ε₀ * κ₁ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε₀ * κ₁ := mul_one _
  -- facts at the centre
  have hx₀ball : complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) X.radius :=
    ((X.baseData.mem_restrict_ordinaryDomain X.radius X.radius_pos).1 hx₀.1).2
  have hx₀ball' : complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * X.radius) :=
    Metric.ball_subset_ball (by linarith [X.radius_pos]) hx₀ball
  have hx₀room : Pr.pointAt j.val x₀ ∈ mixedRoom G X.data c₀ P ρν Hb := hx₀.2
  have hx₀box : (X.data.point x₀).2 ∈ mixedCoefficientBox S (5 / 4 * B.amplitude) (5 / 4 * B.inputRadius)
      (5 / 4 * B.parameterRadius) := hx₀room.2.1
  -- facts on the ball
  have hfacts : ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
      complexOrdinaryPart x ∈ X.baseData.ordinaryDomain ∧
      complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * X.radius) ∧
      (X.data.point x).2 ∈ mixedCoefficientBox S (7 / 4 * B.amplitude) (7 / 4 * B.inputRadius)
        (7 / 4 * B.parameterRadius) ∧
      ‖mixedTheta X.data P (Pr.pointAt j.val x)‖ ≤ 3 / 8 ∧
      ‖(Pr.pointAt j.val x).1 (⟨P + 1, by omega⟩ : Fin (P + m + 2))‖ ≤ 3 / 2 * ρν ∧
      ‖mixedDetuning X.data c₀ (complexOrdinaryPart x)‖ ≤ 3 / 2 * Hb ∧
      (∀ l : Fin m, j.val ≤ l.val → |(flagScales X.extension x l).re| ≤ s + 1) ∧
      x ∈ Pw.extractDomain j.val := by
    intro x hx
    have hd : ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) := by
      rw [Metric.mem_ball, dist_eq_norm] at hx; exact hx
    obtain ⟨hxo, hxb, hbpt, hclk, hsc, hfac⟩ := hmot j W ε hW hεpos hε1 x₀ x hx₀ball hWx hd
    have hbox : (X.data.point x).2 ∈ mixedCoefficientBox S (7 / 4 * B.amplitude) (7 / 4 * B.inputRadius)
        (7 / 4 * B.parameterRadius) := by
      have h := mixedCoefficientBox_of_near hx₀box (hbpt.trans (hεε₀.trans hε₀μ))
      exact ⟨h.1.trans_le (by linarith), h.2.1.trans_le (by linarith), h.2.2.1.trans_le (by linarith),
        h.2.2.2.trans_le (by linarith)⟩
    obtain ⟨hpt, hθx⟩ := hθ s ε x₀ x hs hεpos.le
      (fun l hl => hsx l (Fin.le_iff_val_le_val.mpr hl))
      (fun l hl => hsc l (Fin.le_iff_val_le_val.mpr hl))
      (fun t => (hK₁ _ hxb t).trans (le_max_right _ _)) hfac (hK₀ _ hx₀ball' 0) (hclk 0)
      (hεκ.trans (by linarith))
    have hθ38 : ‖mixedTheta X.data P (Pr.pointAt j.val x)‖ ≤ 3 / 8 := by
      have := norm_sub_norm_le (mixedTheta X.data P (Pr.pointAt j.val x))
        (mixedTheta X.data P (Pr.pointAt j.val x₀))
      linarith [hx₀room.2.2.1]
    have hh₀ : ‖(Pr.pointAt j.val x).1 (⟨P + 1, by omega⟩ : Fin (P + m + 2))‖ ≤ 3 / 2 * ρν := by
      have h1 := hpt (⟨P + 1, by omega⟩ : Fin (P + m + 2))
      have := norm_sub_norm_le ((Pr.pointAt j.val x).1 (⟨P + 1, by omega⟩ : Fin (P + m + 2)))
        ((Pr.pointAt j.val x₀).1 (⟨P + 1, by omega⟩ : Fin (P + m + 2)))
      linarith [hx₀room.2.2.2.1]
    have hH : ‖mixedDetuning X.data c₀ (complexOrdinaryPart x)‖ ≤ 3 / 2 * Hb := by
      have hdiff : mixedDetuning X.data c₀ (complexOrdinaryPart x) - mixedDetuning X.data c₀ (complexOrdinaryPart x₀) =
          ((X.data.clock 1).value (complexOrdinaryPart x) - (X.data.clock 1).value (complexOrdinaryPart x₀)) -
            (c₀ : ℂ) * ((X.data.clock 0).value (complexOrdinaryPart x) -
              (X.data.clock 0).value (complexOrdinaryPart x₀)) := by
        simp only [mixedDetuning]; ring
      have hnd : ‖mixedDetuning X.data c₀ (complexOrdinaryPart x) -
          mixedDetuning X.data c₀ (complexOrdinaryPart x₀)‖ ≤ (1 + |c₀|) * ε := by
        rw [hdiff]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [hclk 0, hclk 1, abs_nonneg c₀]
      have := norm_sub_norm_le (mixedDetuning X.data c₀ (complexOrdinaryPart x))
        (mixedDetuning X.data c₀ (complexOrdinaryPart x₀))
      have hεH : (1 + |c₀|) * ε ≤ Hb / 2 :=
        (mul_le_mul_of_nonneg_left hεε₀ (by positivity)).trans hε₀H'
      have hH0 : ‖mixedDetuning X.data c₀ (complexOrdinaryPart x₀)‖ < Hb := hx₀room.2.2.2.2
      linarith
    have hre : ∀ l : Fin m, j.val ≤ l.val → |(flagScales X.extension x l).re| ≤ s + 1 := by
      intro l hl
      have h1 := hsx l (Fin.le_iff_val_le_val.mpr hl)
      have h2 := hsc l (Fin.le_iff_val_le_val.mpr hl)
      have h3 : |(flagScales X.extension x l).re - (flagScales X.extension x₀ l).re| ≤ ε := by
        rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans h2
      have h4 := abs_sub_abs_le_abs_sub (flagScales X.extension x l).re (flagScales X.extension x₀ l).re
      linarith
    have hbox2 : (X.data.point x).2 ∈ mixedCoefficientBox S (2 * B.amplitude) (2 * B.inputRadius)
        (2 * B.parameterRadius) :=
      ⟨hbox.1.trans_le (by linarith [B.amplitude_positive]),
        hbox.2.1.trans_le (by linarith [B.amplitude_positive]),
        hbox.2.2.1.trans_le (by linarith [B.input_positive]),
        hbox.2.2.2.trans_le (by linarith [B.parameter_positive])⟩
    have hwide : Pr.pointAt j.val x ∈ mixedWideRoom G X.baseData c₀ P ρν Hb :=
      ⟨hxo, hbox2, show ‖mixedTheta X.data P (Pr.pointAt j.val x)‖ < 1 / 2 by linarith,
        show ‖(Pr.pointAt j.val x).1 (⟨P + 1, by omega⟩ : Fin (P + m + 2))‖ < 2 * ρν by linarith,
        show ‖mixedDetuning X.data c₀ (complexOrdinaryPart x)‖ < 2 * Hb by linarith⟩
    exact ⟨hxo, hxb, hbox, hθ38, hh₀, hH, hre, hxo, hwide⟩
  have hext : Pr.extract j.val hj α = Pw.extract j.val hj α := rfl
  constructor
  · intro x hx
    rw [hext]
    exact Pw.analyticOnNhd_extract j.val hj α x (hfacts x hx).2.2.2.2.2.2.2
  · intro x hx
    obtain ⟨hxY, hxb, hbox, hθ38, hh₀, hH, hre, -⟩ := hfacts x hx
    rw [Pr.extract_eq_sum j.val hj α hfin x, hM, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β hβ => ?_)
    have hearly : ∀ t : Fin (P + m + 2), t.val ≤ P → (Pr.pointAt j.val x).1 t = 0 :=
      fun t ht => mixedPointAt_clockSlot X ν hν j.val hl x t ht
    have hcoef : ‖smallTaylorCoeff Pr.value (Pr.pointAt j.val x) β‖ ≤ |Mb β| :=
      (hMb β (Pr.pointAt j.val x) hxY hxb
        ⟨hbox.1.trans_le (by linarith [B.amplitude_positive]),
          hbox.2.1.trans_le (by linarith [B.amplitude_positive]),
          hbox.2.2.1.trans_le (by linarith [B.input_positive]),
          hbox.2.2.2.trans_le (by linarith [B.parameter_positive])⟩
        hearly hθ38 hh₀ hH).trans (le_abs_self _)
    have hsh : ∀ t, ‖Pr.shifted j.val t x‖ ≤ Real.exp (nν t * (s + 1)) * K₁' := by
      intro t
      simp only [FlagPresentation.shifted, norm_mul]
      exact mul_le_mul (norm_flagShiftFrom_le _ j.val (mixedExponent A ν P t) x (by linarith) hre)
        ((hK₁ _ hxb t).trans (le_max_right _ _)) (norm_nonneg _) (Real.exp_pos _).le
    have hprod : ‖∏ t, Pr.shifted j.val t x ^ β t‖ ≤ Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := by
      rw [norm_prod]
      have hprodEq : ∏ t, (Real.exp (nν t * (s + 1)) * K₁') ^ β t =
          Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := by
        rw [Finset.prod_congr rfl (fun t _ => mul_pow (Real.exp (nν t * (s + 1))) K₁' (β t)),
          Finset.prod_mul_distrib]
        congr 1
        · rw [Finset.prod_congr rfl (fun t _ => (Real.exp_nat_mul (nν t * (s + 1)) (β t)).symm),
            ← Real.exp_sum]
          congr 1
          show ∑ t, (β t : ℝ) * (nν t * (s + 1)) = (∑ t, (β t : ℝ) * nν t) * (s + 1)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
        · exact Finset.prod_pow_eq_pow_sum _ _ _
      calc ∏ t, ‖Pr.shifted j.val t x ^ β t‖
          ≤ ∏ t, (Real.exp (nν t * (s + 1)) * K₁') ^ β t := by
            refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) (fun t _ => ?_)
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hsh t) _
        _ = Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := hprodEq
    have hexpc : Real.exp (cβ β * (s + 1)) ≤ Real.exp c * Real.exp (c * s) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hcβc β hβ, hcβ0 β])
    rw [norm_mul]
    calc ‖smallTaylorCoeff Pr.value (Pr.pointAt j.val x) β‖ * ‖∏ t, Pr.shifted j.val t x ^ β t‖
        ≤ |Mb β| * (Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t)) :=
          mul_le_mul hcoef hprod (norm_nonneg _) (abs_nonneg _)
      _ ≤ |Mb β| * (Real.exp c * Real.exp (c * s) * K₁' ^ (∑ t, β t)) := by
          gcongr
      _ = |Mb β| * K₁' ^ (∑ t, β t) * Real.exp c * Real.exp (c * s) := by ring

end Hilbert16.MixedLayers
