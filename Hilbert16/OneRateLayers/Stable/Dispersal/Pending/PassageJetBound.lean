import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.PassageJetBound
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Bounded passage jets near the passage sector

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {a : ℕ} {K : ScalarKernel a}

private theorem fderiv_slice_deriv_complex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {x v : E} (hg : DifferentiableAt ℂ g x) :
    (fderiv ℂ g x) v = deriv (fun w : ℂ => g (x + w • v)) 0 := by
  have h1 : HasDerivAt (fun w : ℂ => w • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).smul_const v
    rw [one_smul] at h
    exact h
  have hline : HasDerivAt (fun w : ℂ => x + w • v) v 0 := by
    have h2 := (hasDerivAt_const (0 : ℂ) x).add h1
    rw [zero_add] at h2
    exact h2
  have hline_diff : DifferentiableAt ℂ (fun w : ℂ => x + w • v) 0 :=
    hline.differentiableAt
  have e0 : (fun w : ℂ => x + w • v) (0 : ℂ) = x := by simp
  have hg0 : DifferentiableAt ℂ g ((fun w : ℂ => x + w • v) 0) := by
    rw [e0]
    exact hg
  have hcomp := fderiv_comp_deriv (f := fun w : ℂ => x + w • v) (x := 0)
    hg0 hline_diff
  rw [hline.deriv] at hcomp
  simp only [zero_smul, add_zero] at hcomp
  simpa only [Function.comp_def] using hcomp.symm

private theorem analyticOnNhd_stableComplexJet
    (Φ : StableComplexPassage B) (C : StableCertificate K S)
    {U : Set (ℂ × StableBoundedPoint S)}
    (hana : AnalyticOnNhd ℂ (Function.uncurry Φ.output) U)
    (word : List (Fin a)) :
    AnalyticOnNhd ℂ (fun p => stableComplexJet Φ C word p) U := by
  induction word with
  | nil =>
      simpa only [stableComplexJet] using hana
  | cons j rest ih =>
      intro p hp
      have hrest := ih p hp
      have hderiv : AnalyticAt ℂ
          (fderiv ℂ (fun z => stableComplexJet Φ C rest z)) p := hrest.fderiv
      have hOn : AnalyticOnNhd ℂ
          (fderiv ℂ (fun z => stableComplexJet Φ C rest z)) ({p} : Set (ℂ × StableBoundedPoint S)) := by
        intro z hz
        have hzp : z = p := Set.mem_singleton_iff.mp hz
        subst z
        exact hderiv
      let evalCLM : ((ℂ × StableBoundedPoint S) →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ (stableDirection (C.layout (Pi.single j 1)))
      have hEval := evalCLM.comp_analyticOnNhd hOn
      change AnalyticAt ℂ
        (fun z => (fderiv ℂ (fun z => stableComplexJet Φ C rest z) z)
          (stableDirection (C.layout (Pi.single j 1)))) p
      have hEvalAt := hEval p (Set.mem_singleton p)
      have hEvalEq :
          (evalCLM ∘ fderiv ℂ (fun z => stableComplexJet Φ C rest z)) =
            (fun z => (fderiv ℂ (fun z => stableComplexJet Φ C rest z) z)
              (stableDirection (C.layout (Pi.single j 1)))) := by
        funext z
        simp [evalCLM]
      rw [hEvalEq] at hEvalAt
      exact hEvalAt

private theorem stableComplexJet_bound_of_ball
    (Φ : StableComplexPassage B) (C : StableCertificate K S)
    {x : ℂ × StableBoundedPoint S} {R M δ V : ℝ}
    (hana : AnalyticOnNhd ℂ (Function.uncurry Φ.output) (Metric.ball x R))
    (hbnd : ∀ y ∈ Metric.ball x R, ‖Function.uncurry Φ.output y‖ ≤ M)
    (hδ : 0 < δ) (hV : 0 ≤ V)
    (hdir : ∀ j : Fin a, ‖stableDirection (C.layout (Pi.single j 1))‖ ≤ V)
    (word : List (Fin a)) {y : ℂ × StableBoundedPoint S}
    (hy : y ∈ Metric.ball x (R - (word.length : ℝ) * δ)) :
    ‖stableComplexJet Φ C word y‖ ≤ M * ((1 + V) / δ) ^ word.length := by
  induction word generalizing y with
  | nil =>
      have hy' : y ∈ Metric.ball x R := by simpa using hy
      simpa only [stableComplexJet, List.length_nil, Nat.cast_zero, zero_mul,
        sub_zero, pow_zero, div_one, mul_one] using hbnd y hy'
  | cons j rest ih =>
      have hlen : (((j :: rest).length : ℕ) : ℝ) = (rest.length : ℝ) + 1 := by
        simp
      rw [hlen] at hy
      have hnδ : 0 ≤ (rest.length : ℝ) * δ :=
        mul_nonneg (Nat.cast_nonneg _) hδ.le
      have hyR : y ∈ Metric.ball x R := by
        apply Metric.mem_ball.mpr
        have hdist := Metric.mem_ball.mp hy
        linarith
      have hjetana : AnalyticOnNhd ℂ (fun z => stableComplexJet Φ C rest z)
          (Metric.ball x R) :=
        analyticOnNhd_stableComplexJet Φ C hana rest
      have hdiff : DifferentiableAt ℂ (fun z => stableComplexJet Φ C rest z) y :=
        (hjetana y hyR).differentiableAt
      let d : ℂ × StableBoundedPoint S := stableDirection (C.layout (Pi.single j 1))
      let A : ℝ := (1 + V) / δ
      let r : ℝ := δ / (1 + V)
      have hA : 0 < A := div_pos (by linarith) hδ
      have hr : 0 < r := div_pos hδ (by linarith)
      have hfrac : V / (1 + V) ≤ 1 :=
        (div_le_one (by linarith)).2 (by linarith)
      have hmove (t : ℂ) (ht : ‖t‖ ≤ r) : ‖t • d‖ ≤ δ := by
        calc
          ‖t • d‖ = ‖t‖ * ‖d‖ := norm_smul _ _
          _ ≤ r * V := mul_le_mul ht (hdir j) (norm_nonneg _) hr.le
          _ = δ * (V / (1 + V)) := by dsimp [r]; field_simp
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hfrac hδ.le
          _ = δ := by ring
      have hlineDist (t : ℂ) : dist (y + t • d) y = ‖t • d‖ := by
        rw [dist_eq_norm]
        congr 1
        abel
      have hsub : Metric.closedBall (0 : ℂ) r ⊆
          (fun t : ℂ => y + t • d) ⁻¹' (Metric.ball x R) := by
        intro t ht
        have htNorm : ‖t‖ ≤ r := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
        have hmove' := hmove t htNorm
        have hsum : dist y x + ‖t • d‖ < R := by
          have hdist := Metric.mem_ball.mp hy
          nlinarith
        apply Metric.mem_ball.mpr
        calc
          dist (y + t • d) x ≤ dist (y + t • d) y + dist y x := dist_triangle _ _ _
          _ = ‖t • d‖ + dist y x := by rw [hlineDist]
          _ < R := by linarith
      have hSana : AnalyticOnNhd ℂ
          (fun t : ℂ => stableComplexJet Φ C rest (y + t • d))
          ((fun t : ℂ => y + t • d) ⁻¹' (Metric.ball x R)) := by
        intro t ht
        have hline : AnalyticAt ℂ (fun u : ℂ => y + u • d) t :=
          analyticAt_const.add (analyticAt_id.smul analyticAt_const)
        have hcomp := AnalyticAt.comp
          (g := fun z => stableComplexJet Φ C rest z)
          (f := fun u : ℂ => y + u • d) (x := t) (hjetana _ ht) hline
        simpa only [Function.comp_def] using hcomp
      have hdiffU : DifferentiableOn ℂ
          (fun t : ℂ => stableComplexJet Φ C rest (y + t • d))
          ((fun t : ℂ => y + t • d) ⁻¹' (Metric.ball x R)) :=
        hSana.differentiableOn
      have hdiffCl : DiffContOnCl ℂ
          (fun t : ℂ => stableComplexJet Φ C rest (y + t • d))
          (Metric.ball (0 : ℂ) r) := hdiffU.diffContOnCl_ball hsub
      have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r,
          ‖stableComplexJet Φ C rest (y + z • d)‖ ≤ M * A ^ rest.length := by
        intro z hz
        have hznorm : ‖z‖ = r := by
          have hmem := Metric.mem_sphere.mp hz
          simpa [dist_eq_norm] using hmem
        have hmove' := hmove z (le_of_eq hznorm)
        have hdist : dist (y + z • d) x < R - (rest.length : ℝ) * δ := by
          have hdisty := Metric.mem_ball.mp hy
          calc
            dist (y + z • d) x ≤ dist (y + z • d) y + dist y x :=
              dist_triangle _ _ _
            _ = ‖z • d‖ + dist y x := by rw [hlineDist]
            _ ≤ δ + dist y x := add_le_add hmove' le_rfl
            _ < R - (rest.length : ℝ) * δ := by nlinarith
        exact ih (Metric.mem_ball.mpr hdist)
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        hr hdiffCl hsphere
      have hstep :
          (fderiv ℂ (fun z => stableComplexJet Φ C rest z) y) d =
            deriv (fun t : ℂ => stableComplexJet Φ C rest (y + t • d)) 0 :=
        fderiv_slice_deriv_complex hdiff
      have hrInv : r⁻¹ = A := by
        dsimp [A, r]
        field_simp [ne_of_gt hδ, ne_of_gt (show 0 < 1 + V by linarith)]
      have hfactor : (M * A ^ rest.length) / r = M * A ^ (rest.length + 1) := by
        rw [div_eq_mul_inv, hrInv, pow_succ]
        ring
      change ‖(fderiv ℂ (fun z => stableComplexJet Φ C rest z) y) d‖ ≤
        M * A ^ (rest.length + 1)
      rw [hstep, ← hfactor]
      exact hcauchy

/- Proof sketch. Set `δ₀ := min (1/2) (min (B.inputRadius / 2) (B.parameterRadius / 2)) > 0`. The product ball of radius `δ₀` around an admissible point lies in the wider passage domain: its clock coordinate is within distance `1` of the sector point, and each bounded coordinate moves by at most half its radius. The output is analytic and bounded there. Iterated Cauchy estimates along the fixed directions `stableDirection (C.layout (Pi.single j 1))`, whose norms are bounded by their finite sum `V`, give the bound `max 0 Φ.outputBound * ((1 + V) * (word.length + 1) / δ₀) ^ word.length`. -/
/-- The passage jets of a fixed word are bounded at points whose clock is within `1/2` of the passage sector and whose bounded arguments lie in the box of radii `3/2` times the library radii. -/
theorem StableComplexPassage.exists_jet_bound (Φ : StableComplexPassage B) (C : StableCertificate K S)
    (word : List (Fin a)) :
    ∃ M : ℝ, ∀ q₀ ∈ clockSector Φ.sectorThreshold Φ.sectorSlope, ∀ p : ℂ × StableBoundedPoint S,
      ‖p.1 - q₀‖ < 1 / 2 →
      p.2 ∈ stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
        ‖stableComplexJet Φ C word p‖ ≤ M := by
  let ρ : ℝ := min (1 / 2) (min (B.inputRadius / 2) (B.parameterRadius / 2))
  let δ : ℝ := ρ / ((word.length : ℝ) + 1)
  let V : ℝ := ∑ j : Fin a, ‖stableDirection (C.layout (Pi.single j 1))‖
  let M : ℝ := max 0 Φ.outputBound
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min (by norm_num) (lt_min (by linarith [B.input_positive])
      (by linarith [B.parameter_positive]))
  have hρhalf : ρ ≤ 1 / 2 := by
    dsimp [ρ]
    exact min_le_left _ _
  have hρinput : ρ ≤ B.inputRadius / 2 := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hρparameter : ρ ≤ B.parameterRadius / 2 := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos hρ (by positivity)
  have hremain : 0 < ρ - (word.length : ℝ) * δ := by
    dsimp [δ]
    have hn : 0 ≤ (word.length : ℝ) := Nat.cast_nonneg _
    have hden : 0 < (word.length : ℝ) + 1 := by positivity
    have hratio : (word.length : ℝ) / ((word.length : ℝ) + 1) < 1 := by
      apply (div_lt_one hden).2
      linarith
    have hmul := mul_lt_mul_of_pos_left hratio hρ
    have heq : (word.length : ℝ) *
        (ρ / ((word.length : ℝ) + 1)) =
        ρ * ((word.length : ℝ) / ((word.length : ℝ) + 1)) := by ring
    rw [heq]
    linarith
  have hV : 0 ≤ V := by
    dsimp [V]
    exact Finset.sum_nonneg fun j _ => norm_nonneg _
  have hdir : ∀ j : Fin a, ‖stableDirection (C.layout (Pi.single j 1))‖ ≤ V := by
    intro j
    dsimp [V]
    exact Finset.single_le_sum
      (s := Finset.univ)
      (f := fun i : Fin a => ‖stableDirection (C.layout (Pi.single i 1))‖)
      (fun i _ => norm_nonneg _)
      (Finset.mem_univ j)
  refine ⟨M * ((1 + V) / δ) ^ word.length, ?_⟩
  intro q₀ hq₀ p hpclock hpbox
  have hball : Metric.ball p ρ ⊆
      clockSector Φ.outerThreshold Φ.outerSlope ×ˢ
        stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) := by
    intro y hy
    have hdist : dist y p < ρ := Metric.mem_ball.mp hy
    have hclockdist : dist y.1 p.1 ≤ dist y p := by
      rw [dist_eq_norm, dist_eq_norm]
      calc
        ‖y.1 - p.1‖ = ‖(y - p).1‖ := by rfl
        _ ≤ ‖y - p‖ := norm_fst_le _
    have hboxdist : dist y.2 p.2 ≤ dist y p := by
      rw [dist_eq_norm, dist_eq_norm]
      calc
        ‖y.2 - p.2‖ = ‖(y - p).2‖ := by rfl
        _ ≤ ‖y - p‖ := norm_snd_le _
    have hinputdist : dist y.2.1 p.2.1 ≤ dist y p := by
      calc
        dist y.2.1 p.2.1 ≤ dist y.2 p.2 := by
          rw [dist_eq_norm, dist_eq_norm]
          calc
            ‖y.2.1 - p.2.1‖ = ‖(y.2 - p.2).1‖ := by rfl
            _ ≤ ‖y.2 - p.2‖ := norm_fst_le _
        _ ≤ dist y p := hboxdist
    have hparameterdist : dist y.2.2 p.2.2 ≤ dist y p := by
      calc
        dist y.2.2 p.2.2 ≤ dist y.2 p.2 := by
          rw [dist_eq_norm, dist_eq_norm]
          calc
            ‖y.2.2 - p.2.2‖ = ‖(y.2 - p.2).2‖ := by rfl
            _ ≤ ‖y.2 - p.2‖ := norm_snd_le _
        _ ≤ dist y p := hboxdist
    have hpbox' : ‖p.2.1‖ < (3 / 2 : ℝ) * B.inputRadius ∧
        ‖p.2.2 - complexify S.parameterCenter‖ <
          (3 / 2 : ℝ) * B.parameterRadius := by
      simpa [stableBoundedBox] using hpbox
    have hinputnear : ‖y.2.1 - p.2.1‖ < B.inputRadius / 2 := by
      have h' : dist y.2.1 p.2.1 < ρ := lt_of_le_of_lt hinputdist hdist
      rw [dist_eq_norm] at h'
      exact lt_of_lt_of_le h' hρinput
    have hparameternear : ‖y.2.2 - p.2.2‖ < B.parameterRadius / 2 := by
      have h' : dist y.2.2 p.2.2 < ρ := lt_of_le_of_lt hparameterdist hdist
      rw [dist_eq_norm] at h'
      exact lt_of_lt_of_le h' hρparameter
    have hyinput : ‖y.2.1‖ < 2 * B.inputRadius := by
      calc
        ‖y.2.1‖ ≤ ‖y.2.1 - p.2.1‖ + ‖p.2.1‖ := by
          calc
            ‖y.2.1‖ = ‖(y.2.1 - p.2.1) + p.2.1‖ := by congr 1; abel
            _ ≤ ‖y.2.1 - p.2.1‖ + ‖p.2.1‖ := norm_add_le _ _
        _ < B.inputRadius / 2 + (3 / 2 : ℝ) * B.inputRadius :=
          add_lt_add hinputnear hpbox'.1
        _ = 2 * B.inputRadius := by ring
    have hyparameter : ‖y.2.2 - complexify S.parameterCenter‖ <
        2 * B.parameterRadius := by
      calc
        ‖y.2.2 - complexify S.parameterCenter‖ ≤
            ‖y.2.2 - p.2.2‖ + ‖p.2.2 - complexify S.parameterCenter‖ := by
          calc
            ‖y.2.2 - complexify S.parameterCenter‖ =
                ‖(y.2.2 - p.2.2) + (p.2.2 - complexify S.parameterCenter)‖ :=
                  by congr 1; abel
            _ ≤ ‖y.2.2 - p.2.2‖ +
                ‖p.2.2 - complexify S.parameterCenter‖ := norm_add_le _ _
        _ < B.parameterRadius / 2 + (3 / 2 : ℝ) * B.parameterRadius :=
          add_lt_add hparameternear hpbox'.2
        _ = 2 * B.parameterRadius := by ring
    have hclock : y.1 ∈ clockSector Φ.outerThreshold Φ.outerSlope := by
      apply Φ.sector_margin q₀ hq₀
      apply Metric.mem_ball.mpr
      have hpdist : dist p.1 q₀ = ‖p.1 - q₀‖ := by rw [dist_eq_norm]
      calc
        dist y.1 q₀ ≤ dist y.1 p.1 + dist p.1 q₀ := dist_triangle _ _ _
        _ < 1 := by rw [hpdist]; linarith [hclockdist.trans_lt hdist, hpclock, hρhalf]
    exact ⟨hclock, ⟨hyinput, hyparameter⟩⟩
  have hana : AnalyticOnNhd ℂ (Function.uncurry Φ.output) (Metric.ball p ρ) := by
    intro y hy
    exact Φ.outer_analytic y (hball hy)
  have hbnd : ∀ y ∈ Metric.ball p ρ,
      ‖Function.uncurry Φ.output y‖ ≤ M := by
    intro y hy
    calc
      ‖Function.uncurry Φ.output y‖ ≤ Φ.outputBound := Φ.output_bounded y (hball hy)
      _ ≤ M := le_max_right _ _
  have hcenter : p ∈ Metric.ball p (ρ - (word.length : ℝ) * δ) := by
    apply Metric.mem_ball.mpr
    simpa using hremain
  have hjet := stableComplexJet_bound_of_ball Φ C hana hbnd hδ hV hdir word hcenter
  exact hjet

end Hilbert16.OneRateLayers
