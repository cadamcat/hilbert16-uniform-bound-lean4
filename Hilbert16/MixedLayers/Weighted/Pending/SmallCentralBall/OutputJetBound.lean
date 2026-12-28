import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralAnalytic.ChartPoint
/-!
# Cauchy bounds for word jets of the small-slope passage

At points whose clocks keep a margin `1/2` inside the outer small-slope clocks and whose
coefficient point lies in the inner coefficient box, the word jet `mixedOutputJet` of
`mixedSmallTreeOutput G` is holomorphic and uniformly bounded.
Source: `08-mixed.tex:209–325`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem analyticOnNhd_mixedOutputJet_ball
    (C : MixedCertificate K S) (f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ)
    {q : (ℂ × ℂ) × MixedCoefficientPoint S} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball q R)) (word : List (Fin a)) :
    AnalyticOnNhd ℂ (mixedOutputJet C f word) (Metric.ball q R) := by
  intro z hz
  exact analyticAt_mixedOutputJet_of_analyticAt C f (hf z hz) word

private theorem mixedOutputJet_norm_le_of_ball
    (C : MixedCertificate K S) (word : List (Fin a))
    (f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ)
    {q : (ℂ × ℂ) × MixedCoefficientPoint S} {R M δ : ℝ}
    (hδ : 0 < δ) (_hM : 0 ≤ M)
    (hana : AnalyticOnNhd ℂ f (Metric.ball q R))
    (hbnd : ∀ z ∈ Metric.ball q R, ‖f z‖ ≤ M)
    {y : (ℂ × ℂ) × MixedCoefficientPoint S}
    (hy : y ∈ Metric.ball q (R - (word.length : ℝ) * δ)) :
    ‖mixedOutputJet C f word y‖ ≤
      M * (word.map (fun j => 2 * (‖mixedDirection (C.layout (Pi.single j 1))‖ + 1))).prod /
        δ ^ word.length := by
  induction word generalizing y with
  | nil =>
      have hy' : y ∈ Metric.ball q R := by simpa using hy
      simpa [mixedOutputJet] using hbnd y hy'
  | cons j rest ih =>
      let e := mixedDirection (C.layout (Pi.single j 1))
      let ρ : ℝ := δ / (2 * (‖e‖ + 1))
      have hρ : 0 < ρ := div_pos hδ (by positivity)
      have hlen : (((j :: rest).length : ℕ) : ℝ) = (rest.length : ℝ) + 1 := by
        simp only [List.length_cons]
        push_cast
        ring
      rw [hlen] at hy
      have hdist : dist y q < R - ((rest.length : ℝ) + 1) * δ :=
        Metric.mem_ball.mp hy
      have hdeltaNorm : ρ * ‖e‖ < δ / 2 := by
        have hratio : ‖e‖ / (‖e‖ + 1) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith [norm_nonneg e]
        have heq : ρ * ‖e‖ = (δ / 2) * (‖e‖ / (‖e‖ + 1)) := by
          dsimp [ρ]
          field_simp
        rw [heq]
        simpa only [mul_one] using
          (mul_lt_mul_of_pos_left hratio (div_pos hδ zero_lt_two))
      have hjetana : AnalyticOnNhd ℂ (mixedOutputJet C f rest) (Metric.ball q R) :=
        analyticOnNhd_mixedOutputJet_ball C f hana rest
      have hdistR : dist y q < R := by
        have hpositive : 0 < ((rest.length : ℝ) + 1) * δ := mul_pos (by positivity) hδ
        linarith
      have hyR : y ∈ Metric.ball q R := Metric.mem_ball.mpr hdistR
      have hdiffAt : DifferentiableAt ℂ (mixedOutputJet C f rest) y :=
        (hjetana y hyR).differentiableAt
      have hline : HasDerivAt (fun t : ℂ => y + t • e) e 0 := by
        have h1 := (hasDerivAt_id (0 : ℂ)).smul_const e
        rw [one_smul] at h1
        have h2 := (hasDerivAt_const (0 : ℂ) y).add h1
        rw [zero_add] at h2
        exact h2
      have hdiffAtLine : DifferentiableAt ℂ (mixedOutputJet C f rest) (y + (0 : ℂ) • e) := by
        simpa using hdiffAt
      have hcomp := hdiffAtLine.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hline
      have hstep : mixedOutputJet C f (j :: rest) y =
          deriv (fun t : ℂ => mixedOutputJet C f rest (y + t • e)) 0 := by
        simpa [mixedOutputJet, e, Function.comp_def] using hcomp.deriv.symm
      have hlineAnalytic : AnalyticOnNhd ℂ
          (fun t : ℂ => mixedOutputJet C f rest (y + t • e))
          ((fun t : ℂ => y + t • e) ⁻¹' Metric.ball q R) := by
        intro t ht
        have hlineAt : AnalyticAt ℂ (fun u : ℂ => y + u • e) t :=
          analyticAt_const.add (analyticAt_id.smul analyticAt_const)
        have hcompAt := AnalyticAt.comp (g := mixedOutputJet C f rest)
          (f := fun u : ℂ => y + u • e) (x := t) (hjetana _ ht) hlineAt
        simpa only [Function.comp_def] using hcompAt
      have hsub : Metric.closedBall (0 : ℂ) ρ ⊆
          (fun t : ℂ => y + t • e) ⁻¹' Metric.ball q R := by
        intro t ht
        have htNorm : ‖t‖ ≤ ρ := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
        have htri : dist (y + t • e) q ≤ dist y q + ‖t‖ * ‖e‖ := by
          have heq : (y + t • e) - q = (y - q) + t • e := by abel
          calc
            dist (y + t • e) q = ‖(y + t • e) - q‖ := dist_eq_norm _ _
            _ = ‖(y - q) + t • e‖ := by rw [heq]
            _ ≤ ‖y - q‖ + ‖t • e‖ := norm_add_le _ _
            _ = dist y q + ‖t‖ * ‖e‖ := by rw [dist_eq_norm, norm_smul]
        have hte : ‖t‖ * ‖e‖ ≤ ρ * ‖e‖ :=
          mul_le_mul_of_nonneg_right htNorm (norm_nonneg _)
        have hlenNonneg : 0 ≤ (rest.length : ℝ) * δ :=
          mul_nonneg (Nat.cast_nonneg _) hδ.le
        apply Metric.mem_ball.mpr
        change dist (y + t • e) q < R
        linarith
      have hdiffCl : DiffContOnCl ℂ
          (fun t : ℂ => mixedOutputJet C f rest (y + t • e)) (Metric.ball (0 : ℂ) ρ) :=
        hlineAnalytic.differentiableOn.diffContOnCl_ball hsub
      have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) ρ,
          ‖(fun t : ℂ => mixedOutputJet C f rest (y + t • e)) z‖ ≤
            M * (rest.map (fun i =>
              2 * (‖mixedDirection (C.layout (Pi.single i 1))‖ + 1))).prod /
                δ ^ rest.length := by
        intro z hz
        have hzNorm : ‖z‖ = ρ := by
          simpa [dist_eq_norm] using Metric.mem_sphere.mp hz
        have htri : dist (y + z • e) q ≤ dist y q + ‖z‖ * ‖e‖ := by
          have heq : (y + z • e) - q = (y - q) + z • e := by abel
          calc
            dist (y + z • e) q = ‖(y + z • e) - q‖ := dist_eq_norm _ _
            _ = ‖(y - q) + z • e‖ := by rw [heq]
            _ ≤ ‖y - q‖ + ‖z • e‖ := norm_add_le _ _
            _ = dist y q + ‖z‖ * ‖e‖ := by rw [dist_eq_norm, norm_smul]
        have hmargin : dist (y + z • e) q < R - (rest.length : ℝ) * δ := by
          rw [hzNorm] at htri
          linarith [hdist, hdeltaNorm]
        exact ih (Metric.mem_ball.mpr hmargin)
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdiffCl hsphere
      have hpow :
          (M * (rest.map (fun i => 2 * (‖mixedDirection (C.layout (Pi.single i 1))‖ + 1))).prod /
            δ ^ rest.length) / ρ =
          M * (2 * (‖e‖ + 1) *
            (rest.map (fun i => 2 * (‖mixedDirection (C.layout (Pi.single i 1))‖ + 1))).prod) /
            δ ^ (rest.length + 1) := by
        dsimp [ρ]
        field_simp
        ring
      have hprod :
          ((j :: rest).map (fun i =>
            2 * (‖mixedDirection (C.layout (Pi.single i 1))‖ + 1))).prod =
          2 * (‖e‖ + 1) *
            (rest.map (fun i =>
              2 * (‖mixedDirection (C.layout (Pi.single i 1))‖ + 1))).prod := by
        simp [e]
      calc
        ‖mixedOutputJet C f (j :: rest) y‖ = ‖deriv
            (fun t : ℂ => mixedOutputJet C f rest (y + t • e)) 0‖ := by rw [hstep]
        _ ≤ (M * (rest.map (fun i =>
              2 * (‖mixedDirection (C.layout (Pi.single i 1))‖ + 1))).prod /
                δ ^ rest.length) / ρ := hcauchy
        _ = M * (((j :: rest).map (fun i =>
              2 * (‖mixedDirection (C.layout (Pi.single i 1))‖ + 1))).prod) /
                δ ^ (j :: rest).length := by rw [hpow, hprod, List.length_cons]

/-- The word jet of the continued small-slope passage is holomorphic and uniformly bounded at
points whose clocks have a margin `1/2` in the outer clocks and whose coefficient point lies in the
inner box. Source: `08-mixed.tex:209–325`. -/
theorem mixedSmallOutputJet_bound {G : MixedTreeCoefficients S} (P : MixedSmallPassage G)
    (C : MixedCertificate K S) (word : List (Fin a)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : ℂ × ℂ) (x : MixedCoefficientPoint S),
      Metric.ball p (1 / 2) ⊆ mixedSmallClocks S (P.threshold / 2) (P.offset / 2) 17 →
        x ∈ mixedSmallInnerBox G →
          AnalyticAt ℂ (mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) word) (p, x) ∧
            ‖mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) word (p, x)‖ ≤ M := by
  have hA : 0 < G.amplitude := G.amplitude_positive
  have hI : 0 < G.inputRadius := G.input_positive
  have hP : 0 < G.parameterRadius := G.parameter_positive
  let r : ℝ := min (1 / 4) (min (G.amplitude / 2)
    (min (G.inputRadius / 2) (G.parameterRadius / 2)))
  let δ : ℝ := r / ((word.length : ℝ) + 1)
  let M : ℝ := max 0 P.outputBound *
    (word.map (fun j => 2 *
      (‖mixedDirection (C.layout (Pi.single j 1))‖ + 1))).prod / δ ^ word.length
  have hr : 0 < r :=
    lt_min (by norm_num) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hr_clock : r ≤ 1 / 4 := min_le_left _ _
  have hr_amp : r ≤ G.amplitude / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_input : r ≤ G.inputRadius / 2 :=
    le_trans (min_le_right _ _) <| le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_param : r ≤ G.parameterRadius / 2 :=
    le_trans (min_le_right _ _) <| le_trans (min_le_right _ _) (min_le_right _ _)
  have hδ : 0 < δ := div_pos hr (by positivity)
  have hM : 0 ≤ M := by
    apply div_nonneg
    · apply mul_nonneg (le_max_left _ _)
      apply List.prod_nonneg
      intro t ht
      rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
      positivity
    · exact pow_nonneg hδ.le _
  refine ⟨M, hM, fun p x hclock hx => ?_⟩
  have hmem_outer : ∀ z ∈ Metric.ball (p, x) r,
      z.1 ∈ mixedSmallClocks S (P.threshold / 2) (P.offset / 2) 17 ∧
        z.2 ∈ mixedSmallOuterBox G := by
    intro z hz
    have hdist : ‖z - (p, x)‖ < r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hclockDist : ‖z.1 - p‖ < r := by
      simpa using (norm_fst_le (x := z - (p, x))).trans_lt hdist
    have hcoeffDist : ‖z.2 - x‖ < r := by
      simpa using (norm_snd_le (x := z - (p, x))).trans_lt hdist
    have hclockMem : z.1 ∈ Metric.ball p (1 / 2) := by
      apply Metric.mem_ball.mpr
      simpa [dist_eq_norm] using lt_of_lt_of_le hclockDist (by linarith [hr_clock])
    have hleft : ‖z.2.1 - x.1‖ < r := by
      simpa using (norm_fst_le (x := z.2 - x)).trans_lt hcoeffDist
    have htail : ‖(z.2 - x).2‖ < r :=
      (norm_snd_le (x := z.2 - x)).trans_lt hcoeffDist
    have hright : ‖z.2.2.1 - x.2.1‖ < r := by
      simpa using (norm_fst_le (x := (z.2 - x).2)).trans_lt htail
    have hstateTail : ‖((z.2 - x).2).2‖ < r :=
      (norm_snd_le (x := (z.2 - x).2)).trans_lt htail
    have hstate : ‖z.2.2.2.1 - x.2.2.1‖ < r := by
      simpa using (norm_fst_le (x := ((z.2 - x).2).2)).trans_lt hstateTail
    have hparam : ‖z.2.2.2.2 - x.2.2.2‖ < r := by
      simpa using (norm_snd_le (x := ((z.2 - x).2).2)).trans_lt hstateTail
    rcases hx with ⟨hAmpL, hAmpR, hState, hParam⟩
    refine ⟨hclock hclockMem, ?_, ?_, ?_, ?_⟩
    · calc
        ‖z.2.1‖ = ‖x.1 + (z.2.1 - x.1)‖ := by congr 1; abel
        _ ≤ ‖x.1‖ + ‖z.2.1 - x.1‖ := norm_add_le _ _
        _ < 2 * G.amplitude := by linarith [hAmpL, hr_amp, hA]
    · calc
        ‖z.2.2.1‖ = ‖x.2.1 + (z.2.2.1 - x.2.1)‖ := by congr 1; abel
        _ ≤ ‖x.2.1‖ + ‖z.2.2.1 - x.2.1‖ := norm_add_le _ _
        _ < 2 * G.amplitude := by linarith [hAmpR, hr_amp, hA]
    · calc
        ‖z.2.2.2.1 - (S.stateCenter : ℂ)‖ =
            ‖(x.2.2.1 - (S.stateCenter : ℂ)) + (z.2.2.2.1 - x.2.2.1)‖ := by congr 1; abel
        _ ≤ ‖x.2.2.1 - (S.stateCenter : ℂ)‖ + ‖z.2.2.2.1 - x.2.2.1‖ := norm_add_le _ _
        _ < 2 * G.inputRadius := by linarith [hState, hr_input, hI]
    · calc
        ‖z.2.2.2.2 - complexify S.parameterCenter‖ =
            ‖(x.2.2.2 - complexify S.parameterCenter) + (z.2.2.2.2 - x.2.2.2)‖ := by
              congr 1; abel
        _ ≤ ‖x.2.2.2 - complexify S.parameterCenter‖ + ‖z.2.2.2.2 - x.2.2.2‖ := norm_add_le _ _
        _ < 2 * G.parameterRadius := by linarith [hParam, hr_param, hP]
  have hball_analytic : AnalyticOnNhd ℂ (Function.uncurry (mixedSmallTreeOutput G))
      (Metric.ball (p, x) r) := fun z hz => P.analytic z (hmem_outer z hz)
  have hbound : ∀ z ∈ Metric.ball (p, x) r,
      ‖Function.uncurry (mixedSmallTreeOutput G) z‖ ≤ max 0 P.outputBound :=
    fun z hz => (P.output_bounded z.1 (hmem_outer z hz).1 z.2 (hmem_outer z hz).2).trans
      (le_max_right _ _)
  have hinner : 0 < r - (word.length : ℝ) * δ := by
    have heq : r - (word.length : ℝ) * δ = δ := by
      dsimp [δ]
      field_simp
      ring
    rw [heq]
    exact hδ
  have hcenter : (p, x) ∈ Metric.ball (p, x) (r - (word.length : ℝ) * δ) :=
    Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hinner)
  have hjetBound := mixedOutputJet_norm_le_of_ball C word (Function.uncurry (mixedSmallTreeOutput G))
    hδ (le_max_left _ _) hball_analytic hbound hcenter
  have hpoint : (p, x) ∈ Metric.ball (p, x) r := Metric.mem_ball_self hr
  have hanaJetPoint := analyticAt_mixedOutputJet_of_analyticAt C
    (Function.uncurry (mixedSmallTreeOutput G)) (hball_analytic (p, x) hpoint) word
  exact ⟨hanaJetPoint, by simpa [M] using hjetBound⟩

end Hilbert16.MixedLayers
