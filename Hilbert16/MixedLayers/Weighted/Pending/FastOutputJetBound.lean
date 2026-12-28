import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Room
import Hilbert16.MixedLayers.Pending.MixedCoefficientBoxOpen
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastClocksOpen
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem analyticAt_mixedOutputJet_of_analyticAt
    (C : MixedCertificate K S) (f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ)
    {q : (ℂ × ℂ) × MixedCoefficientPoint S} (hf : AnalyticAt ℂ f q)
    (word : List (Fin a)) :
    AnalyticAt ℂ (mixedOutputJet C f word) q := by
  induction word with
  | nil => simpa [mixedOutputJet] using hf
  | cons j rest ih =>
      change AnalyticAt ℂ (fun z =>
        fderiv ℂ (mixedOutputJet C f rest) z
          (mixedDirection (C.layout (Pi.single j 1)))) q
      exact ((ContinuousLinearMap.apply ℂ ℂ
        (mixedDirection (C.layout (Pi.single j 1)))).analyticAt _).comp ih.fderiv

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
    (hδ : 0 < δ) (hM : 0 ≤ M)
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
      have hρ : 0 < ρ := by
        dsimp [ρ]
        positivity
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
          <;> ring
        rw [heq]
        simpa only [mul_one] using
          (mul_lt_mul_of_pos_left hratio (show 0 < δ / 2 by positivity))
      have hjetana : AnalyticOnNhd ℂ (mixedOutputJet C f rest) (Metric.ball q R) :=
        analyticOnNhd_mixedOutputJet_ball C f hana rest
      have hdistR : dist y q < R := by
        have hpositive : 0 < ((rest.length : ℝ) + 1) * δ := by positivity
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
          have hmem := Metric.mem_closedBall.mp ht
          simpa [dist_eq_norm] using hmem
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
      have hdiffU : DifferentiableOn ℂ
          (fun t : ℂ => mixedOutputJet C f rest (y + t • e))
          ((fun t : ℂ => y + t • e) ⁻¹' Metric.ball q R) :=
        hlineAnalytic.differentiableOn
      have hdiffCl : DiffContOnCl ℂ
          (fun t : ℂ => mixedOutputJet C f rest (y + t • e)) (Metric.ball (0 : ℂ) ρ) :=
        hdiffU.diffContOnCl_ball hsub
      have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) ρ,
          ‖(fun t : ℂ => mixedOutputJet C f rest (y + t • e)) z‖ ≤
            M * (rest.map (fun i =>
              2 * (‖mixedDirection (C.layout (Pi.single i 1))‖ + 1))).prod /
                δ ^ rest.length := by
        intro z hz
        have hzNorm : ‖z‖ = ρ := by
          have hmem := Metric.mem_sphere.mp hz
          simpa [dist_eq_norm] using hmem
        have htri : dist (y + z • e) q ≤ dist y q + ‖z‖ * ‖e‖ := by
          have heq : (y + z • e) - q = (y - q) + z • e := by abel
          calc
            dist (y + z • e) q = ‖(y + z • e) - q‖ := dist_eq_norm _ _
            _ = ‖(y - q) + z • e‖ := by rw [heq]
            _ ≤ ‖y - q‖ + ‖z • e‖ := norm_add_le _ _
            _ = dist y q + ‖z‖ * ‖e‖ := by rw [dist_eq_norm, norm_smul]
        have hmargin : dist (y + z • e) q < R - (rest.length : ℝ) * δ := by
          rw [hzNorm] at htri
          have hlenNonneg : 0 ≤ (rest.length : ℝ) * δ :=
            mul_nonneg (Nat.cast_nonneg _) hδ.le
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
        <;> ring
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

private theorem mixedCoefficientPoint_inner_subset_outer (S : MixedSpec) :
    mixedFastInnerBox S ⊆ mixedFastOuterBox S := by
  intro x hx
  have hA : 0 < mixedFastPassageAmplitude (mixedRoomData S) :=
    mixedFastPassageAmplitude_pos S
  have hS : 0 < S.stateRadius := S.stateRadius_positive
  have hP : 0 < S.parameterRadius := S.parameterRadius_positive
  rcases hx with ⟨hL, hR, hstate, hparam⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_trans hL (by nlinarith)
  · exact lt_trans hR (by nlinarith)
  · exact lt_trans hstate (by nlinarith)
  · exact lt_trans hparam (by nlinarith)

/- Proof sketch. Let `r := min (1/2) (min a (min (S.stateRadius / 8) (S.parameterRadius / 4)))`, `a = mixedFastPassageAmplitude (mixedRoomData S)`.
If `ball p (1/2)` lies in the outer clocks and `x` in the inner box, the polydisc (sup-norm ball) of radius `r` about `(p, x)` lies in the
open set `outer clocks ×ˢ mixedFastOuterBox S` (the inner and outer box radii differ by `a`, `ρ_s/8`, `ρ_η/4`), where `Function.uncurry P.output`
is analytic and bounded by `P.outputBound`. Analyticity of the jet: induction on `word` (`AnalyticOnNhd.fderiv` on the open set; evaluation
at a fixed vector). Bound: the jet is the iterated derivative applied to the fixed directions `mixedDirection (C.layout (Pi.single j 1))`;
Cauchy estimates on the polydisc of radius `r` (e.g. one-variable Cauchy along each direction, induction on the word with the radius
halved at each step, or `HasFPowerSeriesOnBall` coefficient bounds) give `M := P.outputBound⁺ · |word|! · (2^{|word|} / r^{|word|}) · Π ‖dir‖`. -/
/-- The jet of the continued passage is holomorphic and uniformly bounded at points whose clocks have a margin `1/2` in the outer
clocks and whose coefficient point lies in the inner box. Source: `08-mixed.tex:209–305`. -/
theorem mixedOutputJet_bound (P : MixedFastPassage S) (C : MixedCertificate K S) (word : List (Fin a)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : ℂ × ℂ) (x : MixedCoefficientPoint S),
      Metric.ball p (1 / 2) ⊆ mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 → x ∈ mixedFastInnerBox S →
        AnalyticAt ℂ (mixedOutputJet C (Function.uncurry P.output) word) (p, x) ∧
          ‖mixedOutputJet C (Function.uncurry P.output) word (p, x)‖ ≤ M := by
  let A₀ := mixedFastPassageAmplitude (mixedRoomData S)
  let r : ℝ := min (1 / 4) (min (A₀ / 2)
    (min (S.stateRadius / 16) (S.parameterRadius / 8)))
  let δ : ℝ := r / ((word.length : ℝ) + 1)
  let M : ℝ := max 0 P.outputBound *
    (word.map (fun j => 2 *
      (‖mixedDirection (C.layout (Pi.single j 1))‖ + 1))).prod / δ ^ word.length
  have hA : 0 < A₀ := mixedFastPassageAmplitude_pos S
  have hS : 0 < S.stateRadius := S.stateRadius_positive
  have hP : 0 < S.parameterRadius := S.parameterRadius_positive
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hr_clock : r ≤ 1 / 4 := by
    dsimp [r]
    exact min_le_left _ _
  have hr_amp : r ≤ A₀ / 2 := by
    dsimp [r]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_state : r ≤ S.stateRadius / 16 := by
    dsimp [r]
    exact le_trans (min_le_right _ _) <| le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_param : r ≤ S.parameterRadius / 8 := by
    dsimp [r]
    exact le_trans (min_le_right _ _) <| le_trans (min_le_right _ _) (min_le_right _ _)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hM : 0 ≤ M := by
    dsimp [M]
    apply div_nonneg
    · apply mul_nonneg
      · exact le_max_left _ _
      · apply List.prod_nonneg
        intro t ht
        rcases List.mem_map.mp ht with ⟨j, hj, rfl⟩
        positivity
    · exact pow_nonneg hδ.le _
  refine ⟨M, hM, ?_⟩
  intro p x hclock hx
  have hbox : x ∈ mixedFastOuterBox S :=
    mixedCoefficientPoint_inner_subset_outer S hx
  have hball_analytic : AnalyticOnNhd ℂ (Function.uncurry P.output)
      (Metric.ball (p, x) r) := by
    intro z hz
    have hdist : ‖z - (p, x)‖ < r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hclockDist : ‖z.1 - p‖ < r := by
      have h := (norm_fst_le (x := z - (p, x))).trans_lt hdist
      simpa using h
    have hcoeffDist : ‖z.2 - x‖ < r := by
      have h := (norm_snd_le (x := z - (p, x))).trans_lt hdist
      simpa using h
    have hclockMem : z.1 ∈ Metric.ball p (1 / 2) := by
      apply Metric.mem_ball.mpr
      simpa [dist_eq_norm] using lt_of_lt_of_le hclockDist (by linarith [hr_clock])
    have hclockOuter : z.1 ∈ mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 :=
      hclock hclockMem
    have hleft : ‖z.2.1 - x.1‖ < r := by
      have h := (norm_fst_le (x := z.2 - x)).trans_lt hcoeffDist
      simpa using h
    have htail : ‖(z.2 - x).2‖ < r := by
      have h := (norm_snd_le (x := z.2 - x)).trans_lt hcoeffDist
      exact h
    have hright : ‖z.2.2.1 - x.2.1‖ < r := by
      have h := (norm_fst_le (x := (z.2 - x).2)).trans_lt htail
      simpa using h
    have hstateTail : ‖((z.2 - x).2).2‖ < r := by
      have h := (norm_snd_le (x := (z.2 - x).2)).trans_lt htail
      exact h
    have hstate : ‖z.2.2.2.1 - x.2.2.1‖ < r := by
      have h := (norm_fst_le (x := ((z.2 - x).2).2)).trans_lt hstateTail
      simpa using h
    have hparam : ‖z.2.2.2.2 - x.2.2.2‖ < r := by
      have h := (norm_snd_le (x := ((z.2 - x).2).2)).trans_lt hstateTail
      simpa using h
    have hboxOuter : z.2 ∈ mixedFastOuterBox S := by
      rcases hx with ⟨hAmpL, hAmpR, hState, hParam⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc
          ‖z.2.1‖ = ‖x.1 + (z.2.1 - x.1)‖ := by congr 1 <;> abel
          _ ≤ ‖x.1‖ + ‖z.2.1 - x.1‖ := norm_add_le _ _
          _ < 2 * A₀ := by nlinarith [hAmpL, hr_amp, hA]
      · calc
          ‖z.2.2.1‖ = ‖x.2.1 + (z.2.2.1 - x.2.1)‖ := by congr 1 <;> abel
          _ ≤ ‖x.2.1‖ + ‖z.2.2.1 - x.2.1‖ := norm_add_le _ _
          _ < 2 * A₀ := by nlinarith [hAmpR, hr_amp, hA]
      · calc
          ‖z.2.2.2.1 - (S.stateCenter : ℂ)‖ =
              ‖(x.2.2.1 - (S.stateCenter : ℂ)) + (z.2.2.2.1 - x.2.2.1)‖ := by
                congr 1 <;> abel
          _ ≤ ‖x.2.2.1 - (S.stateCenter : ℂ)‖ + ‖z.2.2.2.1 - x.2.2.1‖ := norm_add_le _ _
          _ < S.stateRadius / 4 := by nlinarith [hState, hr_state, hS]
      · calc
          ‖z.2.2.2.2 - complexify S.parameterCenter‖ =
              ‖(x.2.2.2 - complexify S.parameterCenter) + (z.2.2.2.2 - x.2.2.2)‖ := by
                congr 1 <;> abel
          _ ≤ ‖x.2.2.2 - complexify S.parameterCenter‖ + ‖z.2.2.2.2 - x.2.2.2‖ := norm_add_le _ _
          _ < S.parameterRadius / 2 := by nlinarith [hParam, hr_param, hP]
    exact P.analytic z ⟨hclockOuter, hboxOuter⟩
  have hbound : ∀ z ∈ Metric.ball (p, x) r,
      ‖Function.uncurry P.output z‖ ≤ max 0 P.outputBound := by
    intro z hz
    have hdist : ‖z - (p, x)‖ < r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hclockDist : ‖z.1 - p‖ < r := by
      have h := (norm_fst_le (x := z - (p, x))).trans_lt hdist
      simpa using h
    have hclockMem : z.1 ∈ Metric.ball p (1 / 2) := by
      apply Metric.mem_ball.mpr
      simpa [dist_eq_norm] using lt_of_lt_of_le hclockDist (by linarith [hr_clock])
    have hclockOuter : z.1 ∈ mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 :=
      hclock hclockMem
    have hcoeffDist : ‖z.2 - x‖ < r := by
      have h := (norm_snd_le (x := z - (p, x))).trans_lt hdist
      simpa using h
    have hleft : ‖z.2.1 - x.1‖ < r := by
      have h := (norm_fst_le (x := z.2 - x)).trans_lt hcoeffDist
      simpa using h
    have htail : ‖(z.2 - x).2‖ < r := by
      have h := (norm_snd_le (x := z.2 - x)).trans_lt hcoeffDist
      exact h
    have hright : ‖z.2.2.1 - x.2.1‖ < r := by
      have h := (norm_fst_le (x := (z.2 - x).2)).trans_lt htail
      simpa using h
    have hstateTail : ‖((z.2 - x).2).2‖ < r := by
      have h := (norm_snd_le (x := (z.2 - x).2)).trans_lt htail
      exact h
    have hstate : ‖z.2.2.2.1 - x.2.2.1‖ < r := by
      have h := (norm_fst_le (x := ((z.2 - x).2).2)).trans_lt hstateTail
      simpa using h
    have hparam : ‖z.2.2.2.2 - x.2.2.2‖ < r := by
      have h := (norm_snd_le (x := ((z.2 - x).2).2)).trans_lt hstateTail
      simpa using h
    have hboxOuter : z.2 ∈ mixedFastOuterBox S := by
      rcases hx with ⟨hAmpL, hAmpR, hState, hParam⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc
          ‖z.2.1‖ = ‖x.1 + (z.2.1 - x.1)‖ := by congr 1 <;> abel
          _ ≤ ‖x.1‖ + ‖z.2.1 - x.1‖ := norm_add_le _ _
          _ < 2 * A₀ := by nlinarith [hAmpL, hr_amp, hA]
      · calc
          ‖z.2.2.1‖ = ‖x.2.1 + (z.2.2.1 - x.2.1)‖ := by congr 1 <;> abel
          _ ≤ ‖x.2.1‖ + ‖z.2.2.1 - x.2.1‖ := norm_add_le _ _
          _ < 2 * A₀ := by nlinarith [hAmpR, hr_amp, hA]
      · calc
          ‖z.2.2.2.1 - (S.stateCenter : ℂ)‖ =
              ‖(x.2.2.1 - (S.stateCenter : ℂ)) + (z.2.2.2.1 - x.2.2.1)‖ := by
                congr 1 <;> abel
          _ ≤ ‖x.2.2.1 - (S.stateCenter : ℂ)‖ + ‖z.2.2.2.1 - x.2.2.1‖ := norm_add_le _ _
          _ < S.stateRadius / 4 := by nlinarith [hState, hr_state, hS]
      · calc
          ‖z.2.2.2.2 - complexify S.parameterCenter‖ =
              ‖(x.2.2.2 - complexify S.parameterCenter) + (z.2.2.2.2 - x.2.2.2)‖ := by
                congr 1 <;> abel
          _ ≤ ‖x.2.2.2 - complexify S.parameterCenter‖ + ‖z.2.2.2.2 - x.2.2.2‖ := norm_add_le _ _
          _ < S.parameterRadius / 2 := by nlinarith [hParam, hr_param, hP]
    have hval := P.output_bounded z.1 hclockOuter z.2 hboxOuter
    exact hval.trans (le_max_right _ _)
  have hanaJet : AnalyticOnNhd ℂ (mixedOutputJet C (Function.uncurry P.output) word)
      (Metric.ball (p, x) r) :=
    analyticOnNhd_mixedOutputJet_ball C (Function.uncurry P.output) hball_analytic word
  have hinner : 0 < r - (word.length : ℝ) * δ := by
    dsimp [δ]
    have hn : 0 < (word.length : ℝ) + 1 := by positivity
    have heq : r - (word.length : ℝ) * (r / ((word.length : ℝ) + 1)) =
        r / ((word.length : ℝ) + 1) := by
      field_simp
      <;> ring
    rw [heq]
    positivity
  have hcenter : (p, x) ∈ Metric.ball (p, x) (r - (word.length : ℝ) * δ) := by
    apply Metric.mem_ball.mpr
    simpa [dist_eq_norm] using hinner
  have hjetBound := mixedOutputJet_norm_le_of_ball C word (Function.uncurry P.output)
    hδ (by positivity) hball_analytic hbound hcenter
  have hpoint : (p, x) ∈ Metric.ball (p, x) r := by
    apply Metric.mem_ball.mpr
    simpa [dist_eq_norm] using hr
  have hanapoint := hball_analytic (p, x) hpoint
  have hanaJetPoint := analyticAt_mixedOutputJet_of_analyticAt C (Function.uncurry P.output)
    hanapoint word
  refine ⟨hanaJetPoint, ?_⟩
  simpa [M] using hjetBound

end Hilbert16.MixedLayers
