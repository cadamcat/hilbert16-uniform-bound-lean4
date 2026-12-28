import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastBaseUniformBound
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastInverseSlopeDisk
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastBaseStageDiff.ChargeExpansion
import Hilbert16.MixedLayers.Weighted.Pending.FastBaseStageDiff.DiskMarginWide
import Hilbert16.MixedLayers.Weighted.Pending.FastBaseStageDiff.DiskRemainder
import Hilbert16.MixedLayers.Weighted.Pending.FastBaseStageDiff.FalseLayers
import Hilbert16.MixedLayers.Weighted.Pending.FastBaseStageDiff.GradedTail
import Hilbert16.MixedLayers.Weighted.Pending.FastBaseStageDiff.LowDegreeTerms
import Hilbert16.MixedLayers.Weighted.Pending.FastBaseStageDiff.StepsAdditive
import Hilbert16.MixedLayers.Weighted.Pending.FastBaseStageDiff.TrueExpansion
import Hilbert16.MixedLayers.Weighted.Pending.FastChargeCutoffTail
import Hilbert16.MixedLayers.Weighted.Pending.FastChartUniversalGraph
import Hilbert16.MixedLayers.Weighted.Pending.FastEndpointDisk
import Hilbert16.MixedLayers.Weighted.Pending.FastEndpointGevrey
import Hilbert16.MixedLayers.Weighted.PoleDefs
/-!
# The two stages of a natural charge at a point of the bin

At a separated point of bin `p` inside the `3/2` rooms whose ratio exceeds `128 ε 2^p`, the stage-false value (the
charge term of the chart of cutoff `N_p`) and the stage-true value (the endpoint recipe truncated at inverse-ratio
degree `Q_p`) differ by `K (1 + ‖C‖ + δ⁻¹)^P e^{-a 2^p}`. Scale the endpoint amplitudes by `t`: both values are graded
series in `t` by the endpoint degree `M₀`. Below a degree `J ≍ 2^p` every index has charges below `N_p`, so the chart
terms are the recipe's endpoint factors, and their inverse-ratio disks `|h| < ε_A / (1 + M₀)` contain `h = C⁻¹` with a
fixed margin: the truncation error is `(1/2)^{Q_p}`. From degree `J` on, the stage-false value is bounded on the disk
`|t| < 4/3` (amplitudes below half the chart radius) and the stage-true terms carry the spare weight `(3/4)^{M₀}`.
Source: `08-mixed.tex:707–768` (`lem:mixed-small-formal`: the split `M₀ ≤ ε'' |C|` against `M₀ > ε'' |C|`),
`:1046–1062`, `:1073–1137`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-! ### Auxiliary lemmas of the stage comparison -/

/-- The endpoint index of the graded expansions: an endpoint pair and a balanced degree. -/
private abbrev StageIdx (S : MixedSpec) := (MixedFastIndex S × MixedFastIndex S) × ℕ

/-- The endpoint degree of a graded index. -/
private def stageDeg {S : MixedSpec} (z : StageIdx S) : ℕ :=
  additiveFastDegree z.1.1 + additiveFastDegree z.1.2

/-- The amplitude, damping and balanced weight of a graded endpoint term. -/
private def stageWeight {S : MixedSpec} (X : ComplexSpace (S.left.count + S.right.count)) (Dv LDv : ℂ)
    (z : StageIdx S) : ℂ :=
  fastMonomial X (fun t => z.1.1 t + z.1.2 t) * Dv ^ (fastPairSteps S z.1 - z.2) * LDv ^ z.2

/-- The coefficient point with its endpoint amplitudes scaled by `t`. -/
private def scalePoint {S : MixedSpec} (t : ℂ) (pt : MixedCoefficientPoint S) : MixedCoefficientPoint S :=
  (t • pt.1, t • pt.2.1, pt.2.2)

private theorem fastAmplitudes_scalePoint {S : MixedSpec} (t : ℂ) (pt : MixedCoefficientPoint S) :
    fastAmplitudes (scalePoint t pt) = t • fastAmplitudes pt := by
  funext i
  refine Fin.addCases (motive := fun i => fastAmplitudes (scalePoint t pt) i = (t • fastAmplitudes pt) i)
    (fun j => ?_) (fun j => ?_) i
  · simp [fastAmplitudes, scalePoint, Fin.append_left]
  · simp [fastAmplitudes, scalePoint, Fin.append_right]

private theorem scalePoint_one {S : MixedSpec} (pt : MixedCoefficientPoint S) : scalePoint 1 pt = pt := by
  simp [scalePoint]

private theorem fastMonomial_smul {d : ℕ} (t : ℂ) (X : ComplexSpace d) (μ : Fin d → ℕ) :
    fastMonomial (t • X) μ = t ^ additiveFastDegree μ * fastMonomial X μ := by
  unfold fastMonomial additiveFastDegree
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private theorem additiveFastDegree_add {d : ℕ} (μ ν : Fin d → ℕ) :
    additiveFastDegree (fun t => μ t + ν t) = additiveFastDegree μ + additiveFastDegree ν := by
  simp [additiveFastDegree, Finset.sum_add_distrib]

private theorem stageWeight_scale {S : MixedSpec} (t : ℂ) (X : ComplexSpace (S.left.count + S.right.count))
    (Dv LDv : ℂ) (z : StageIdx S) :
    stageWeight (t • X) Dv LDv z = stageWeight X Dv LDv z * t ^ stageDeg z := by
  unfold stageWeight stageDeg
  rw [fastMonomial_smul, additiveFastDegree_add]
  ring


/-- A charge bound per degree: the left and right charges of a fast index are at most a fixed multiple of its degree. -/
private def chargeRate (S : MixedSpec) : ℝ :=
  1 + ∑ j, |((S.left.intercept j : ℚ) : ℝ)| + ∑ j, |((S.right.intercept j : ℚ) : ℝ)|

private theorem chargeRate_pos (S : MixedSpec) : 0 < chargeRate S := by
  unfold chargeRate; positivity

private theorem leftCharge_le_rate (S : MixedSpec) (κ : MixedFastIndex S) :
    ((mixedChartLeftCharge S κ : ℚ) : ℝ) ≤ chargeRate S * additiveFastDegree κ := by
  have hdeg : ∀ j : Fin S.left.count, ((κ (Fin.castAdd S.right.count j) : ℕ) : ℝ) ≤ additiveFastDegree κ := by
    intro j
    exact_mod_cast Finset.single_le_sum (f := fun i => κ i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  unfold mixedChartLeftCharge mixedLeftCost
  simp only [Bool.false_eq_true, ↓reduceIte]
  push_cast
  calc ∑ j, ((S.left.intercept j : ℚ) : ℝ) * ((κ (Fin.castAdd S.right.count j) : ℕ) : ℝ)
      ≤ ∑ j, |((S.left.intercept j : ℚ) : ℝ)| * (additiveFastDegree κ : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc _ ≤ |((S.left.intercept j : ℚ) : ℝ)| * ((κ (Fin.castAdd S.right.count j) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left (hdeg j) (abs_nonneg _)
    _ = (∑ j, |((S.left.intercept j : ℚ) : ℝ)|) * (additiveFastDegree κ : ℝ) := by rw [Finset.sum_mul]
    _ ≤ chargeRate S * additiveFastDegree κ := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        unfold chargeRate
        have := Finset.sum_nonneg (fun j _ => abs_nonneg ((S.right.intercept j : ℚ) : ℝ)) (s := Finset.univ)
        linarith

private theorem rightCharge_le_rate (S : MixedSpec) (κ : MixedFastIndex S) :
    ((mixedChartRightCharge S κ : ℚ) : ℝ) ≤ chargeRate S * additiveFastDegree κ := by
  have hdeg : ∀ j : Fin S.right.count, ((κ (Fin.natAdd S.left.count j) : ℕ) : ℝ) ≤ additiveFastDegree κ := by
    intro j
    exact_mod_cast Finset.single_le_sum (f := fun i => κ i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  unfold mixedChartRightCharge mixedRightCost
  simp only [Bool.false_eq_true, ↓reduceIte]
  push_cast
  calc ∑ j, ((S.right.intercept j : ℚ) : ℝ) * ((κ (Fin.natAdd S.left.count j) : ℕ) : ℝ)
      ≤ ∑ j, |((S.right.intercept j : ℚ) : ℝ)| * (additiveFastDegree κ : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc _ ≤ |((S.right.intercept j : ℚ) : ℝ)| * ((κ (Fin.natAdd S.left.count j) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left (hdeg j) (abs_nonneg _)
    _ = (∑ j, |((S.right.intercept j : ℚ) : ℝ)|) * (additiveFastDegree κ : ℝ) := by rw [Finset.sum_mul]
    _ ≤ chargeRate S * additiveFastDegree κ := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        unfold chargeRate
        have := Finset.sum_nonneg (fun j _ => abs_nonneg ((S.left.intercept j : ℚ) : ℝ)) (s := Finset.univ)
        linarith

/-- Indices below an endpoint pair of small degree have charges below the cutoff. -/
private theorem stage_low_charges (S : MixedSpec) {N J : ℕ} (hJN : chargeRate S * J < N) (z : StageIdx S)
    (hz : stageDeg z < J) :
    ∀ κ : MixedFastIndex S, (κ ≤ z.1.1 ∨ κ ≤ z.1.2) →
      mixedChartLeftCharge S κ < N ∧ mixedChartRightCharge S κ < N := by
  intro κ hκ
  have hdeg : additiveFastDegree κ ≤ stageDeg z := by
    unfold stageDeg
    rcases hκ with h | h
    · exact (additiveFastDegree_mono h).trans (Nat.le_add_right _ _)
    · exact (additiveFastDegree_mono h).trans (Nat.le_add_left _ _)
  have hdegJ : (additiveFastDegree κ : ℝ) ≤ J := by exact_mod_cast (hdeg.trans hz.le)
  have hK := chargeRate_pos S
  have hb : chargeRate S * additiveFastDegree κ < N :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdegJ hK.le) hJN
  constructor
  · have := leftCharge_le_rate S κ
    have h' : ((mixedChartLeftCharge S κ : ℚ) : ℝ) < ((N : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast h'
  · have := rightCharge_le_rate S κ
    have h' : ((mixedChartRightCharge S κ : ℚ) : ℝ) < ((N : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast h'

/-- A power of a fraction against an exponential of a lower bound of its exponent. -/
private theorem pow_le_inv_mul_exp {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {x : ℕ} {s : ℝ} (hx : s - 1 ≤ x) :
    θ ^ x ≤ θ⁻¹ * Real.exp (Real.log θ * s) := by
  have hl : Real.log θ ≤ 0 := Real.log_nonpos hθ0.le hθ1
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hθ0]
  have : Real.log θ * (x : ℝ) ≤ Real.log θ * (s - 1) := mul_le_mul_of_nonpos_left hx hl
  calc Real.exp (Real.log θ * (x : ℝ)) ≤ Real.exp (Real.log θ * (s - 1)) := Real.exp_le_exp.mpr this
    _ = θ⁻¹ * Real.exp (Real.log θ * s) := by
      rw [show Real.log θ * (s - 1) = -Real.log θ + Real.log θ * s by ring, Real.exp_add, Real.exp_neg,
        Real.exp_log hθ0]

/-- The abstract comparison: a graded series with a bounded generating function on the disk of radius `4/3`, against
a graded absolutely convergent series, agreeing up to `G` in low degree. -/
private theorem stageDiff_core {Z : Type*} (deg : Z → ℕ) (eN τ : Z → ℂ) (F : ℂ → ℂ) (VT : ℂ)
    {BF ST ε : ℝ} (J : ℕ)
    (hsum : ∀ t : ℂ, ‖t‖ < 4 / 3 → Summable fun z => ‖eN z‖ * ‖t‖ ^ deg z)
    (hF : ∀ t : ℂ, ‖t‖ < 4 / 3 → HasSum (fun z => eN z * t ^ deg z) (F t))
    (hB : ∀ t : ℂ, ‖t‖ < 4 / 3 → ‖F t‖ ≤ BF)
    (hτs : Summable fun z => ‖τ z‖) (hτ : HasSum τ VT)
    (hτtail : (∑' z, if J ≤ deg z then ‖τ z‖ else 0) ≤ ST)
    (G : Z → ℝ) (hG0 : ∀ z, 0 ≤ G z) (hG : Summable G) (hlow : ∀ z, deg z < J → ‖eN z - τ z‖ ≤ G z)
    (hGε : (∑' z, G z) ≤ ε) :
    ‖F 1 - VT‖ ≤ ε + BF * 5 * (4 / 5) ^ J + ST := by
  classical
  have h1 : ‖(1 : ℂ)‖ < 4 / 3 := by norm_num
  have hF1 : HasSum eN (F 1) := by simpa using hF 1 h1
  have hs1 : Summable fun z => ‖eN z‖ := by simpa using hsum 1 h1
  set eL : Z → ℂ := fun z => if deg z < J then eN z else 0 with heL
  set eH : Z → ℂ := fun z => if J ≤ deg z then eN z else 0 with heH
  set τL : Z → ℂ := fun z => if deg z < J then τ z else 0 with hτL
  set τH : Z → ℂ := fun z => if J ≤ deg z then τ z else 0 with hτH
  have hsplit : ∀ (f : Z → ℂ) (z : Z), f z = (if deg z < J then f z else 0) + (if J ≤ deg z then f z else 0) := by
    intro f z
    by_cases hz : deg z < J
    · simp [hz, not_le.mpr hz]
    · simp [hz, not_lt.mp hz]
  have hsumm : ∀ (f : Z → ℂ), Summable (fun z => ‖f z‖) → ∀ (P : Z → Prop) [DecidablePred P],
      Summable (fun z => if P z then f z else 0) ∧ Summable (fun z => ‖if P z then f z else 0‖) := by
    intro f hf P _
    have hn : Summable (fun z => ‖if P z then f z else 0‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun z => by by_cases hz : P z <;> simp [hz]) hf
    exact ⟨hn.of_norm, hn⟩
  obtain ⟨heLs, heLn⟩ := hsumm eN hs1 (fun z => deg z < J)
  obtain ⟨heHs, -⟩ := hsumm eN hs1 (fun z => J ≤ deg z)
  obtain ⟨hτLs, hτLn⟩ := hsumm τ hτs (fun z => deg z < J)
  obtain ⟨hτHs, hτHn⟩ := hsumm τ hτs (fun z => J ≤ deg z)
  have hF1' : F 1 = (∑' z, eL z) + ∑' z, eH z := by
    rw [hF1.tsum_eq.symm, ← heLs.tsum_add heHs]
    exact tsum_congr fun z => hsplit eN z
  have hVT : VT = (∑' z, τL z) + ∑' z, τH z := by
    rw [hτ.tsum_eq.symm, ← hτLs.tsum_add hτHs]
    exact tsum_congr fun z => hsplit τ z
  have hdiffL : Summable fun z => ‖eL z - τL z‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => norm_sub_le _ _) (heLn.add hτLn)
  have hLow : ‖(∑' z, eL z) - ∑' z, τL z‖ ≤ ε := by
    rw [← heLs.tsum_sub hτLs]
    refine (norm_tsum_le_tsum_norm hdiffL).trans ?_
    refine le_trans (Summable.tsum_le_tsum (fun z => ?_) hdiffL hG) hGε
    by_cases hz : deg z < J
    · simp only [heL, hτL, hz, if_true]; exact hlow z hz
    · simp only [heL, hτL, hz, if_false, sub_zero, norm_zero]; exact hG0 z
  have hHigh : ‖∑' z, eH z‖ ≤ BF * 5 * (4 / 5) ^ J := by
    have := graded_tail_norm_le deg eN F (R := 4 / 3) (B := BF) (ρ := 5 / 4) (by norm_num) (by norm_num)
      hsum hF hB J
    convert this using 2 <;> norm_num
  have hτHigh : ‖∑' z, τH z‖ ≤ ST := by
    refine (norm_tsum_le_tsum_norm hτHn).trans (le_trans (le_of_eq ?_) hτtail)
    refine tsum_congr fun z => ?_
    by_cases hz : J ≤ deg z <;> simp [hτH, hz]
  rw [hF1', hVT]
  set A₁ : ℂ := ∑' z, eL z
  set A₂ : ℂ := ∑' z, eH z
  set B₁ : ℂ := ∑' z, τL z
  set B₂ : ℂ := ∑' z, τH z
  have heq : A₁ + A₂ - (B₁ + B₂) = (A₁ - B₁) + A₂ - B₂ := by ring
  rw [heq]
  have e1 := norm_sub_le ((A₁ - B₁) + A₂) B₂
  have e2 := norm_add_le (A₁ - B₁) A₂
  linarith


open Lean in
local macro "cutoffTailHelper% " n:ident : term => do
  let base := Name.mkNum `_private.Hilbert16.MixedLayers.Weighted.Pending.FastChargeCutoffTail 0
  pure (mkCIdent (base ++ `Hilbert16.MixedLayers ++ n.getId.eraseMacroScopes))

/-- The graded data of the stage-false value of a charge `r` at the chart points of every cutoff: an absolutely
convergent graded expansion in the amplitude scale `t`, bounded on `‖t‖ < 4/3` with a polynomial pole loss, whose terms
with all lower indices below the cutoff are the endpoint terms of the recipe. -/
private def StageFalseGraded (S : MixedSpec) (Φ : MixedFastChartLibrary S) (M r : ℕ) (hM : 1 ≤ M) (L₀ KF : ℝ)
    (PF : ℕ) : Prop :=
  ∀ (N : ℕ) (hN : 1 ≤ N) (c Dv LDv q : ℂ) (pt : MixedCoefficientPoint S) (δ : ℝ), 0 < δ → δ ≤ 1 →
    ((c, (0 : ℂ), pt.2.2.2) : MixedChartParameter S) ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius) →
    mixedChartPoleMargin S M (c, 0, pt.2.2.2) δ →
    (∀ z : ℂ, ‖z‖ ≤ ‖Dv‖ → mixedChartPoleFree S M c z) →
    ‖Dv‖ ≤ 1 / 2 → ‖LDv‖ ≤ L₀ → ‖q‖ ≤ 1 → ‖pt.2.2.1‖ < Φ.stateRadius →
    ‖fastAmplitudes pt‖ ≤ 3 / 8 * Φ.amplitude →
    ∃ (eN : StageIdx S → ℂ) (Fv : ℂ → ℂ),
      (∀ t : ℂ, ‖t‖ < 4 / 3 → Summable (fun z => ‖eN z‖ * ‖t‖ ^ stageDeg z) ∧
        HasSum (fun z => eN z * t ^ stageDeg z) (Fv t) ∧ ‖Fv t‖ ≤ KF * (1 + ‖c‖ + δ⁻¹) ^ PF) ∧
      Fv 1 = fastChargeTerm S (Φ.chart N M hN hM).graph (Φ.chart N M hN hM).beta ((Φ.chart N M hN hM).fiber r)
        (Φ.chart N M hN hM).inputLog (Φ.chart N M hN hM).inputConstant r c Dv LDv q pt ∧
      ∀ z : StageIdx S, (∀ κ : MixedFastIndex S, (κ ≤ z.1.1 ∨ κ ≤ z.1.2) →
          mixedChartLeftCharge S κ < N ∧ mixedChartRightCharge S κ < N) →
        eN z = (if r = 0 then (1 : ℂ) else q) *
          fastEndpointFactor S r z.2 z.1.1 z.1.2 pt.2.2.2 pt.2.2.1 c * stageWeight (fastAmplitudes pt) Dv LDv z

private theorem scalePoint_amp_lt {S : MixedSpec} (Φ : MixedFastChartLibrary S) {pt : MixedCoefficientPoint S}
    (hamp : ‖fastAmplitudes pt‖ ≤ 3 / 8 * Φ.amplitude) {t : ℂ} (ht : ‖t‖ < 4 / 3) :
    ‖fastAmplitudes (scalePoint t pt)‖ < Φ.amplitude / 2 := by
  rw [fastAmplitudes_scalePoint, norm_smul]
  have hA := Φ.amplitude_positive
  calc ‖t‖ * ‖fastAmplitudes pt‖ ≤ ‖t‖ * (3 / 8 * Φ.amplitude) :=
        mul_le_mul_of_nonneg_left hamp (norm_nonneg _)
    _ < 4 / 3 * (3 / 8 * Φ.amplitude) := mul_lt_mul_of_pos_right ht (by positivity)
    _ = Φ.amplitude / 2 := by ring

private theorem stageFalseGraded_pos (h : S.damped = true) (Φ : MixedFastChartLibrary S) (M r : ℕ) (hM : 1 ≤ M)
    (hr1 : 1 ≤ r) (hrM : r ≤ M) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ (KF : ℝ) (PF : ℕ), 0 ≤ KF ∧ StageFalseGraded S Φ M r hM L₀ KF PF := by
  classical
  obtain ⟨KF, PF, hKF, hlay⟩ := fastStageFalse_layers h Φ M r hM hr1 hrM L₀ hL₀
  refine ⟨KF, PF, hKF, ?_⟩
  intro N hN c Dv LDv q pt δ hδ hδ1 hx hmar hpf hDv hLDv hq hv hamp
  have hr0 : r ≠ 0 := by omega
  set χ := Φ.chart N M hN hM with hχ
  set x : MixedChartParameter S := (c, 0, pt.2.2.2) with hxdef
  set β : MixedFastIndex S → ℂ := fun κ => χ.beta κ x with hβdef
  set O : MixedFastIndex S → ℂ := fun κ => mixedDetuningSubstitution S (χ.fiber r) χ.beta x κ with hOdef
  set I : MixedFastIndex S → ℂ := fun κ =>
    mixedInputDetuningSubstitution S χ.inputLog χ.inputConstant χ.beta x pt.2.2.1 κ with hIdef
  set cfz : StageIdx S → ℂ := fun z => (r : ℂ) ^ z.2 / (z.2.factorial : ℂ) *
      mixedCoefficientProduct (fastCoefficientPower β z.2) O z.1.1 * fastCoefficientPower I r z.1.2 with hcfz
  have hβsupp : ∀ κ, β κ ≠ 0 → 1 ≤ fastDampingSteps S false κ := by
    intro κ hκ
    have hne : κ ≠ 0 ∧ mixedChartImbalance S κ = 0 := by
      refine ⟨fun h0 => hκ ?_, by_contra fun hb => hκ ?_⟩
      · exact χ.beta_support κ x (Or.inr (Or.inr h0))
      · exact χ.beta_support κ x (Or.inl hb)
    exact (cutoffTailHelper% one_le_fastDampingSteps_of_balanced_ne_zero) S h false hne.1 hne.2
  have hterm : ∀ (t : ℂ) (z : StageIdx S),
      (r : ℂ) ^ z.2 / (z.2.factorial : ℂ) * mixedCoefficientProduct (fastCoefficientPower β z.2) O z.1.1 *
          fastCoefficientPower I r z.1.2 * fastMonomial (fastAmplitudes (scalePoint t pt)) (fun s => z.1.1 s + z.1.2 s) *
          Dv ^ (fastPairSteps S z.1 - z.2) * LDv ^ z.2 =
        cfz z * stageWeight (fastAmplitudes pt) Dv LDv z * t ^ stageDeg z := by
    intro t z
    simp only [hcfz, stageWeight, stageDeg, fastAmplitudes_scalePoint, fastMonomial_smul, additiveFastDegree_add]
    ring
  refine ⟨fun z => q * (cfz z * stageWeight (fastAmplitudes pt) Dv LDv z),
    fun t => fastChargeTerm S χ.graph χ.beta (χ.fiber r) χ.inputLog χ.inputConstant r c Dv LDv q (scalePoint t pt),
    ?_, ?_, ?_⟩
  · intro t ht
    have hpt := scalePoint_amp_lt Φ hamp ht
    obtain ⟨hβs, hOs, hIs, hbd⟩ := hlay N hN c Dv LDv q (scalePoint t pt) δ hδ hδ1 hx hmar hpf hDv hLDv hq hv hpt
    obtain ⟨hEs, hE⟩ := fastChargeExpansion_hasSum h r β O I (fastAmplitudes (scalePoint t pt)) Dv LDv hβsupp
      hβs hOs hIs
    refine ⟨?_, ?_, hbd⟩
    · refine (hEs.mul_left ‖q‖).congr fun z => ?_
      beta_reduce
      rw [hterm t z]
      simp only [norm_mul, norm_pow]
      ring
    · have hval : fastChargeTerm S χ.graph χ.beta (χ.fiber r) χ.inputLog χ.inputConstant r c Dv LDv q
          (scalePoint t pt) = q * (Complex.exp ((r : ℂ) * fastBetaQuotient S β (fastAmplitudes (scalePoint t pt)) Dv *
            LDv) * fastLayerEval S false O (fastAmplitudes (scalePoint t pt)) Dv *
            fastLayerEval S true I (fastAmplitudes (scalePoint t pt)) Dv ^ r) := by
        simp only [fastChargeTerm, hr0, ↓reduceIte]
        simp only [mul_assoc]
        rfl
      beta_reduce
      rw [hval]
      refine (hE.mul_left q).congr_fun fun z => ?_
      beta_reduce
      rw [hterm t z]
      ring
  · beta_reduce
    rw [scalePoint_one]
  · intro z hlow
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hdisk : ∀ w ∈ Metric.ball (0 : ℂ) (δ / (4 * M)),
        ((c, w, pt.2.2.2) : MixedChartParameter S) ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius) :=
      fun w hw => (fastStageDiff_disk_domain hM hδ hδ1 hDv hx hmar hpf
        ((le_of_lt (mem_ball_zero_iff.mp hw)).trans (le_max_right _ _))).1
    have hv4 : ‖pt.2.2.1‖ < 4 * Φ.stateRadius := by linarith [Φ.state_positive]
    have heq := fastChart_endpointTerm_eq_of_low h Φ hN hM r hr1 hrM c pt.2.2.2 pt.2.2.1 hv4
      (by positivity) hdisk z.2 z.1.1 z.1.2 hlow
    simp only [hr0, ↓reduceIte]
    rw [← heq]
    simp only [hcfz]
    ring

private theorem stageFalseGraded_zero (h : S.damped = true) (Φ : MixedFastChartLibrary S) (M : ℕ) (hM : 1 ≤ M)
    (L₀ : ℝ) : ∃ (KF : ℝ) (PF : ℕ), 0 ≤ KF ∧ StageFalseGraded S Φ M 0 hM L₀ KF PF := by
  classical
  refine ⟨Φ.stateRadius / 16, 0, by linarith [Φ.state_positive], ?_⟩
  intro N hN c Dv LDv q pt δ hδ hδ1 hx hmar hpf hDv hLDv hq hv hamp
  set χ := Φ.chart N M hN hM with hχ
  set x : MixedChartParameter S := (c, 0, pt.2.2.2) with hxdef
  have hA := Φ.amplitude_positive
  have hgm0 : ∀ μ, 0 ≤ χ.graphMajorant μ := fun μ => (χ.majorants_nonnegative μ).1
  -- the graph series at scaled amplitudes
  set gt : ℂ → MixedFastIndex S → ℂ := fun t μ =>
    χ.graph μ x * fastMonomial (fastAmplitudes (scalePoint t pt)) μ * Dv ^ fastDampingSteps S false μ with hgt
  have hgt_le : ∀ t : ℂ, ‖t‖ < 4 / 3 → ∀ μ,
      ‖gt t μ‖ ≤ χ.graphMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ := by
    intro t ht μ
    have hpt := scalePoint_amp_lt Φ hamp ht
    have hmon : ‖fastMonomial (fastAmplitudes (scalePoint t pt)) μ‖ ≤ (4 * Φ.amplitude) ^ additiveFastDegree μ :=
      (norm_fastMonomial_le_of_le _ μ (A := Φ.amplitude / 2)
        (fun i => (norm_le_pi_norm _ i).trans hpt.le)).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
    have hD1 : ‖Dv ^ fastDampingSteps S false μ‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (by linarith)
    have hx0 : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius) := hx
    simp only [hgt, norm_mul]
    calc _ ≤ χ.graphMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ * 1 :=
          mul_le_mul (mul_le_mul (χ.graph_bound μ x hx0) hmon (norm_nonneg _) (hgm0 μ)) hD1 (norm_nonneg _)
            (mul_nonneg (hgm0 μ) (by positivity))
      _ = _ := mul_one _
  have hgts : ∀ t : ℂ, ‖t‖ < 4 / 3 → Summable (fun μ => ‖gt t μ‖) := fun t ht =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hgt_le t ht) χ.graph_summable
  -- the embedding of the output indices
  let ι : MixedFastIndex S → StageIdx S := fun μ => ((μ, 0), 0)
  have hι : Function.Injective ι := fun μ μ' hμ => by simpa [ι] using congrArg (fun z => z.1.1) hμ
  have hsteps0 : fastDampingSteps S true (0 : MixedFastIndex S) = 0 := by
    simp [fastDampingSteps, mixedChartRightCharge, mixedRightCost]
  have hpair : ∀ μ : MixedFastIndex S, fastPairSteps S (μ, 0) = fastDampingSteps S false μ := by
    intro μ
    rw [(fastSteps_additive h).2 (μ, 0), hsteps0, add_zero]
  set eN : StageIdx S → ℂ := fun z => if z.2 = 0 ∧ z.1.2 = 0 then
      χ.graph z.1.1 x * fastMonomial (fastAmplitudes pt) z.1.1 * Dv ^ fastDampingSteps S false z.1.1 else 0
    with heN
  have heN_off : ∀ t : ℂ, ∀ z ∉ Set.range ι, eN z * t ^ stageDeg z = 0 := by
    intro t z hz
    have : ¬ (z.2 = 0 ∧ z.1.2 = 0) := by
      rintro ⟨h2, h12⟩
      exact hz ⟨z.1.1, by rcases z with ⟨⟨a, b⟩, e⟩; simp_all [ι]⟩
    simp [heN, this]
  have heN_comp : ∀ t : ℂ, (fun z => eN z * t ^ stageDeg z) ∘ ι = gt t := by
    intro t
    funext μ
    simp only [Function.comp, ι, heN, hgt, true_and, if_true, stageDeg, fastAmplitudes_scalePoint,
      fastMonomial_smul]
    have : additiveFastDegree (0 : MixedFastIndex S) = 0 := by simp [additiveFastDegree]
    rw [this, add_zero]
    ring
  refine ⟨eN, fun t => fastChargeTerm S χ.graph χ.beta (χ.fiber 0) χ.inputLog χ.inputConstant 0 c Dv LDv q
    (scalePoint t pt), ?_, ?_, ?_⟩
  · intro t ht
    have hval : fastChargeTerm S χ.graph χ.beta (χ.fiber 0) χ.inputLog χ.inputConstant 0 c Dv LDv q
        (scalePoint t pt) = ∑' μ, gt t μ := by
      simp only [fastChargeTerm, ↓reduceIte, fastLayerEval, hgt]
      rfl
    have hHas : HasSum (fun z => eN z * t ^ stageDeg z)
        (fastChargeTerm S χ.graph χ.beta (χ.fiber 0) χ.inputLog χ.inputConstant 0 c Dv LDv q (scalePoint t pt)) := by
      rw [hval, ← hι.hasSum_iff (heN_off t), heN_comp t]
      exact (hgts t ht).of_norm.hasSum
    have hnorm : Summable (fun z => ‖eN z‖ * ‖t‖ ^ stageDeg z) := by
      have hs : Summable (fun z => ‖eN z * t ^ stageDeg z‖) := by
        rw [← hι.summable_iff (fun z hz => by rw [heN_off t z hz, norm_zero])]
        refine (hgts t ht).congr fun μ => ?_
        simp only [Function.comp]
        rw [← heN_comp t]
        rfl
      exact hs.congr fun z => by rw [norm_mul, norm_pow]
    refine ⟨hnorm, hHas, ?_⟩
    beta_reduce
    rw [hval, pow_zero, mul_one]
    refine (norm_tsum_le_tsum_norm (hgts t ht)).trans ?_
    refine (Summable.tsum_le_tsum (hgt_le t ht) (hgts t ht) χ.graph_summable).trans ?_
    exact χ.graph_small.le
  · beta_reduce
    rw [scalePoint_one]
  · intro z hlow
    simp only [if_pos rfl, one_mul]
    rcases z with ⟨⟨μ1, μ2⟩, ell⟩
    by_cases hz : ell = 0 ∧ μ2 = 0
    · obtain ⟨rfl, rfl⟩ := hz
      have hlc : mixedChartLeftCharge S μ1 < N := (hlow μ1 (Or.inl le_rfl)).1
      have hgr : χ.graph μ1 (c, 0, pt.2.2.2) = fastGraph S μ1 (c, 0, pt.2.2.2) := by
        rw [mixedFastChart_graph_eq_leftTrunc h Φ hN hM _ hx μ1]
        simp [leftTrunc, hlc, hxdef]
      simp only [heN, and_self, ↓reduceIte, fastEndpointFactor, stageWeight, hpair, pow_zero, mul_one,
        Nat.sub_zero, add_zero, Pi.zero_apply, hxdef]
      rw [hgr]
      ring
    · simp [heN, hz, fastEndpointFactor]


set_option maxHeartbeats 2000000 in
/-- At a separated point of bin `p` inside the `3/2` rooms whose ratio exceeds `128 ε 2^p`, the stage-false and
stage-true values of a charge differ by `K (1 + ‖C‖ + δ⁻¹)^P e^{-a 2^p}`, uniformly in the bin; no transversality of the
ratio is needed. Source: `08-mixed.tex:707–768,1046–1137`. -/
theorem fastBaseValueAt_stage_diff_core (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) :
    ∃ (K a' : ℝ) (P : ℕ), 0 ≤ K ∧ 0 < a' ∧
      ∀ (p : ℤ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S)
        (δ : ℝ), 0 < δ → δ ≤ 1 →
        ‖fastAmplitudes pt‖ ≤ 3 / 2 * κ.amplitude →
        ‖pt.2.2.1‖ < 3 / 2 * κ.state →
        ‖pt.2.2.2 - complexify S.parameterCenter‖ < 3 / 2 * κ.parameter →
        (∀ t, t ≠ (fastPoleRatio g (fastExtension D)).inverseSlot → ‖y.1 t‖ ≤ 3 / 2 * κ.slot) →
        ((fastPoleRatio g (fastExtension D)).value y, (0 : ℂ), pt.2.2.2) ∈
          mixedFastChartDomain S (fastCutoff κ.cutoff p) (fastFiberOrder ν) (2 * κ.parameter) →
        (∀ z : ℂ, ‖z‖ ≤ ‖fastSlotAt g y.1 .shift trivial‖ →
          mixedChartPoleFree S (fastFiberOrder ν) ((fastPoleRatio g (fastExtension D)).value y) z) →
        mixedChartPoleMargin S (fastFiberOrder ν) ((fastPoleRatio g (fastExtension D)).value y, 0, pt.2.2.2) δ →
        128 * κ.cutoff * (2 : ℝ) ^ p < ‖(fastPoleRatio g (fastExtension D)).value y‖ →
        ‖fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p y pt -
            fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p y pt‖ ≤
          K * (1 + ‖(fastPoleRatio g (fastExtension D)).value y‖ + δ⁻¹) ^ P * Real.exp (-(a' * 2 ^ p)) := by
  classical
  by_cases hν : ∃ j : ℕ, (j : ℝ) = ν
  swap
  · refine ⟨0, 1, 0, le_rfl, one_pos, ?_⟩
    intro p y pt δ _ _ _ _ _ _ _ _ _ _
    simp [fastBaseValueAt, dif_neg hν]
  set r : ℕ := hν.choose with hr_def
  have hrν : (r : ℝ) = ν := hν.choose_spec
  set M : ℕ := fastFiberOrder ν with hM_def
  have hM : 1 ≤ M := le_max_right _ _
  have hrM : r ≤ M := by
    have : ⌈ν⌉₊ = r := by rw [← hrν, Nat.ceil_natCast]
    simp only [hM_def, fastFiberOrder, this]
    exact le_max_left _ _
  set card : ℕ := Fintype.card (FastSlotIndex g) with hcard
  set R : ℝ := (card : ℝ) + 1 with hR_def
  have hR1 : 1 ≤ R := by have := (Nat.cast_nonneg (α := ℝ) card); linarith
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨KF, PF, hKF, hfalse⟩ : ∃ (KF : ℝ) (PF : ℕ), 0 ≤ KF ∧ StageFalseGraded S Φ M r hM R KF PF := by
    rcases Nat.eq_zero_or_pos r with hr0 | hr1
    · rw [hr0]; exact stageFalseGraded_zero h Φ M hM R
    · exact stageFalseGraded_pos h Φ M r hM hr1 hrM R hR0
  obtain ⟨maj, hmaj0, hmajsum, hmajbd⟩ := κ.endpoint_gevrey r R hR1
  obtain ⟨Ad, hAd, hAdsum⟩ := κ.endpoint_disk r R hR1
  have hamp := κ.amplitude_pos
  have hcut := κ.cutoff_pos
  have hgev := κ.gevrey_pos
  have hrate := κ.gevreyRate_pos
  have hdR := κ.diskRadius_pos r
  set Sm : ℝ := ∑' z : StageIdx S, maj z.1 z.2 * (2 * κ.amplitude) ^ stageDeg z * R ^ z.2 with hSm
  set SA : ℝ := ∑' z : StageIdx S, Ad z.1 z.2 * (3 / 2 * (2 * κ.amplitude)) ^ stageDeg z * R ^ z.2 with hSA
  have hAd0 : ∀ z : StageIdx S, 0 ≤ Ad z.1 z.2 := fun z => (hAd z.2).1 z.1
  have hSm0 : 0 ≤ Sm := tsum_nonneg fun z => by have := hmaj0 z.1 z.2; positivity
  have hSA0 : 0 ≤ SA := tsum_nonneg fun z => by have := hAd0 z; positivity
  set cJ : ℝ := min (κ.cutoff / chargeRate S) (32 * κ.cutoff * κ.diskRadius r) with hcJ
  have hcR := chargeRate_pos S
  have hcJ0 : 0 < cJ := lt_min (by positivity) (by positivity)
  set a' : ℝ := min (Real.log 2 * κ.gevrey) (Real.log (5 / 4) * cJ) with ha'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog54 : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have ha'0 : 0 < a' := lt_min (by positivity) (by positivity)
  refine ⟨4 * SA + 25 / 4 * KF + 5 / 2 * Sm, a', PF, by positivity, ha'0, ?_⟩
  intro p y pt δ hδ hδ1 hampP hstate hparam hslot hdom hpf hmar hbig
  -- notation
  set c : ℂ := (fastPoleRatio g (fastExtension D)).value y with hc
  set N : ℕ := fastCutoff κ.cutoff p with hN_def
  have hN : 1 ≤ N := Nat.le_add_left 1 _
  set Q : ℕ := fastGevreyDegree κ.gevrey p with hQ_def
  set Dv : ℂ := fastSlotAt g y.1 .shift trivial with hDv_def
  set LDv : ℂ := fastLDValue g y.1 with hLDv_def
  set q : ℂ := fastSlotAt g y.1 .charge trivial with hq_def
  set T : ℝ := (2 : ℝ) ^ p with hT
  have hT0 : 0 < T := by positivity
  set J : ℕ := ⌊cJ * T⌋₊ with hJ_def
  -- the slots
  have hsl := κ.slot_le
  have hsl0 := κ.slot_pos
  have hsmall : ∀ s : FastSlotIndex g, s.1 ≠ .inverse → ‖y.1 (fastSlotEquiv g s)‖ ≤ 1 / 8 := by
    intro s hs'
    have := hslot _ (fastSlotEquiv_ne_inverse g s hs')
    linarith
  have hDv : ‖Dv‖ ≤ 1 / 8 := hsmall ⟨.shift, trivial⟩ (by simp)
  have hq : ‖q‖ ≤ 1 := by have := hsmall ⟨.charge, trivial⟩ (by simp); simp only [hq_def, fastSlotAt]; linarith
  have hLD : ‖LDv‖ ≤ R := by
    simp only [hLDv_def, fastLDValue]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ s : FastSlotIndex g, ‖(match s.1 with
        | .shiftNode _ => 1
        | .shiftOrdinary => 1
        | _ => 0 : ℂ) * y.1 (fastSlotEquiv g s)‖ ≤ 1 := by
      intro s
      rcases s with ⟨s1, hs1⟩
      cases s1 with
      | shiftNode l =>
        have := hsmall ⟨.shiftNode l, hs1⟩ (by simp)
        simp only [one_mul]; linarith
      | shiftOrdinary =>
        have := hsmall ⟨.shiftOrdinary, hs1⟩ (by simp)
        simp only [one_mul]; linarith
      | _ => simp
    calc ∑ s : FastSlotIndex g, _ ≤ ∑ _s : FastSlotIndex g, (1 : ℝ) := Finset.sum_le_sum fun s _ => hterm s
      _ = (card : ℝ) := by simp [hcard]
      _ ≤ R := by linarith
  -- the ratio
  have hbig' : 128 * κ.cutoff * T < ‖c‖ := hbig
  have hcpos : 0 < ‖c‖ := lt_of_le_of_lt (by positivity) hbig'
  have hc0 : c ≠ 0 := norm_pos_iff.mp hcpos
  set hh : ℂ := c⁻¹ with hhh
  have hhnorm : ‖hh‖ ≤ (128 * κ.cutoff * T)⁻¹ := by
    rw [hhh, norm_inv]; exact inv_anti₀ (by positivity) hbig'.le
  have hhne : hh ≠ 0 := inv_ne_zero hc0
  -- coefficient point
  set a := fastAmplitudes pt with ha_def
  have hstate' : ‖pt.2.2.1‖ < 3 / 2 * κ.state := hstate
  have hv1 : ‖pt.2.2.1‖ < Φ.stateRadius := by have := κ.state_le; have := κ.state_pos; linarith
  have hamp38 : ‖a‖ ≤ 3 / 8 * Φ.amplitude := by have := κ.amplitude_le; linarith
  have hxdom : ((c, (0 : ℂ), pt.2.2.2) : MixedChartParameter S) ∈
      mixedFastChartDomain S N M (4 * Φ.parameterRadius) := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hdom
    refine ⟨h1, h2, h3, ?_, h5, h6⟩
    have := κ.parameter_le; have := Φ.parameter_positive; linarith
  -- stage-false graded data
  obtain ⟨eN, Fv, hE1, hF1, hE2⟩ := hfalse N hN c Dv LDv q pt δ hδ hδ1 hxdom hmar hpf (by linarith) hLD hq hv1
    hamp38
  -- stage-true graded data
  have hbd : ∀ (ell i : ℕ) (μ : MixedFastIndex S × MixedFastIndex S),
      ‖iteratedDeriv i (fastInfinityExtension (fastEndpointFactor S r ell μ.1 μ.2 pt.2.2.2 pt.2.2.1)) 0 /
          (i.factorial : ℂ)‖ ≤ κ.gevreyRate ^ i * (i.factorial : ℝ) * maj μ ell := by
    intro ell i μ
    have := κ.state_pos; have := κ.parameter_pos
    exact hmajbd ell i μ pt.2.2.1 pt.2.2.2 (by linarith) (by linarith)
  have hQle : (Q : ℝ) ≤ κ.gevrey * T := Nat.floor_le (by positivity)
  have hgevdom : (Q : ℝ) * κ.gevreyRate * ‖hh‖ ≤ 1 / 2 := by
    have hgs := κ.gevrey_small
    calc (Q : ℝ) * κ.gevreyRate * ‖hh‖ ≤ (κ.gevrey * T) * κ.gevreyRate * (128 * κ.cutoff * T)⁻¹ := by
          gcongr
      _ = κ.gevrey * κ.gevreyRate / (128 * κ.cutoff) := by field_simp
      _ ≤ 64 * κ.cutoff / (128 * κ.cutoff) := by gcongr
      _ = 1 / 2 := by field_simp; ring
  obtain ⟨hτs, hτ, hτtail⟩ := fastFullChargeTerm_graded r Q Dv LDv q hh pt maj hrate hR1 (by positivity) hmaj0
    hmajsum hbd (by linarith) (by linarith) hLD hq hgevdom
  -- the values
  have hVF : fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p y pt = Fv 1 := by
    rw [hF1]
    simp only [fastBaseValueAt, dif_pos hν]
    rfl
  have hVT : fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p y pt =
      fastFullChargeTerm S Q r Dv LDv q hh pt := by
    simp only [fastBaseValueAt, dif_pos hν]
    rfl
  rw [hVF, hVT]
  -- low degrees
  have hJT : (J : ℝ) ≤ cJ * T := Nat.floor_le (by positivity)
  have hJN : chargeRate S * J < N := by
    have h1 : chargeRate S * J ≤ κ.cutoff * T := by
      calc chargeRate S * J ≤ chargeRate S * (cJ * T) := by gcongr
        _ ≤ chargeRate S * (κ.cutoff / chargeRate S * T) := by
            gcongr; exact min_le_left _ _
        _ = κ.cutoff * T := by field_simp
    have h2 : κ.cutoff * T < N := by
      simp only [hN_def, fastCutoff]; push_cast; exact Nat.lt_floor_add_one _
    linarith
  set G : StageIdx S → ℝ := fun z =>
    2 * (1 / 2) ^ Q * (Ad z.1 z.2 * (3 / 2 * (2 * κ.amplitude)) ^ stageDeg z * R ^ z.2) with hGdef
  have hG0 : ∀ z, 0 ≤ G z := fun z => by have := hAd0 z; positivity
  have hGs : Summable G := hAdsum.mul_left _
  have hGsum : (∑' z, G z) = 2 * (1 / 2) ^ Q * SA := by rw [hGdef, tsum_mul_left]
  have hlow : ∀ z : StageIdx S, stageDeg z < J →
      ‖eN z - (if r = 0 then (1 : ℂ) else q) * ∑ i ∈ Finset.range Q, hh ^ i *
        (iteratedDeriv i (fastInfinityExtension (fastEndpointFactor S r z.2 z.1.1 z.1.2 pt.2.2.2 pt.2.2.1)) 0 /
            (i.factorial : ℂ) * fastMonomial (fastAmplitudes pt) (fun t => z.1.1 t + z.1.2 t) *
          Dv ^ (fastPairSteps S z.1 - z.2) * LDv ^ z.2)‖ ≤ G z := by
    intro z hz
    rw [hE2 z (stage_low_charges S hJN z hz)]
    set w := stageWeight (fastAmplitudes pt) Dv LDv z with hw
    set q' : ℂ := if r = 0 then (1 : ℂ) else q with hq'
    have hq'1 : ‖q'‖ ≤ 1 := by rw [hq']; split_ifs <;> simp [hq]
    have hsum_eq : ∑ i ∈ Finset.range Q, hh ^ i *
        (iteratedDeriv i (fastInfinityExtension (fastEndpointFactor S r z.2 z.1.1 z.1.2 pt.2.2.2 pt.2.2.1)) 0 /
            (i.factorial : ℂ) * fastMonomial (fastAmplitudes pt) (fun t => z.1.1 t + z.1.2 t) *
          Dv ^ (fastPairSteps S z.1 - z.2) * LDv ^ z.2) =
        (∑ i ∈ Finset.range Q,
          iteratedDeriv i (fastInfinityExtension (fastEndpointFactor S r z.2 z.1.1 z.1.2 pt.2.2.2 pt.2.2.1)) 0 /
            (i.factorial : ℂ) * hh ^ i) * w := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hw, stageWeight]
      ring
    rw [hsum_eq]
    have hrem := InverseSlopeDisk.taylor_remainder (hdR) (hAd z.2) z.1 (pt.2.2.1, pt.2.2.2)
      (by
        refine ⟨?_, ?_⟩
        · show ‖pt.2.2.1 - (S.stateCenter : ℂ)‖ < 2 * κ.state
          have := κ.state_pos
          rw [S.damped_center h]; simp only [Complex.ofReal_zero, sub_zero]; linarith
        · show ‖pt.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter
          have := κ.parameter_pos
          linarith)
      hh hhne (by
        have hdz : (stageDeg z : ℝ) + 1 ≤ J := by exact_mod_cast hz
        have hdz' : (stageDeg z : ℝ) + 1 ≤ 32 * κ.cutoff * κ.diskRadius r * T :=
          hdz.trans (hJT.trans (by gcongr; exact min_le_right _ _))
        have hpos : (0 : ℝ) < 4 * ((stageDeg z : ℝ) + 1) := by positivity
        show ‖hh‖ ≤ κ.diskRadius r / (4 * ((stageDeg z : ℝ) + 1))
        rw [le_div_iff₀ hpos]
        calc ‖hh‖ * (4 * ((stageDeg z : ℝ) + 1)) ≤ (128 * κ.cutoff * T)⁻¹ *
              (4 * (32 * κ.cutoff * κ.diskRadius r * T)) := by gcongr
          _ = κ.diskRadius r := by field_simp; ring) Q
    have hcinv : hh⁻¹ = c := by rw [hhh, inv_inv]
    simp only [hcinv] at hrem
    have hwle : ‖w‖ ≤ (3 / 2 * (2 * κ.amplitude)) ^ stageDeg z * R ^ z.2 := by
      simp only [hw, stageWeight, norm_mul, norm_pow]
      have hmon : ‖fastMonomial (fastAmplitudes pt) (fun t => z.1.1 t + z.1.2 t)‖ ≤
          (3 / 2 * (2 * κ.amplitude)) ^ stageDeg z := by
        have := norm_fastMonomial_le_of_le (fastAmplitudes pt) (fun t => z.1.1 t + z.1.2 t)
          (A := 3 / 2 * (2 * κ.amplitude)) (fun i => (norm_le_pi_norm _ i).trans (by linarith))
        rwa [additiveFastDegree_add] at this
      have hD1 : ‖Dv‖ ^ (fastPairSteps S z.1 - z.2) ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      have hL : ‖LDv‖ ^ z.2 ≤ R ^ z.2 := pow_le_pow_left₀ (norm_nonneg _) hLD _
      calc _ ≤ (3 / 2 * (2 * κ.amplitude)) ^ stageDeg z * 1 * R ^ z.2 := by gcongr
        _ = _ := by ring
    calc ‖q' * fastEndpointFactor S r z.2 z.1.1 z.1.2 pt.2.2.2 pt.2.2.1 c * w -
          q' * ((∑ i ∈ Finset.range Q,
            iteratedDeriv i (fastInfinityExtension (fastEndpointFactor S r z.2 z.1.1 z.1.2 pt.2.2.2 pt.2.2.1)) 0 /
              (i.factorial : ℂ) * hh ^ i) * w)‖
        = ‖q'‖ * ‖w‖ * ‖fastEndpointFactor S r z.2 z.1.1 z.1.2 pt.2.2.2 pt.2.2.1 c - ∑ i ∈ Finset.range Q,
            iteratedDeriv i (fastInfinityExtension (fastEndpointFactor S r z.2 z.1.1 z.1.2 pt.2.2.2 pt.2.2.1)) 0 /
              (i.factorial : ℂ) * hh ^ i‖ := by
          rw [← norm_mul, ← norm_mul]; congr 1; ring
      _ ≤ 1 * ((3 / 2 * (2 * κ.amplitude)) ^ stageDeg z * R ^ z.2) * (2 * Ad z.1 z.2 * (1 / 2) ^ Q) := by
          gcongr
      _ = G z := by simp only [hGdef]; ring
  -- the abstract comparison
  have hcore := stageDiff_core stageDeg eN (fun z : StageIdx S => (if r = 0 then (1 : ℂ) else q) *
      ∑ i ∈ Finset.range Q, hh ^ i *
        (iteratedDeriv i (fastInfinityExtension (fastEndpointFactor S r z.2 z.1.1 z.1.2 pt.2.2.2 pt.2.2.1)) 0 /
            (i.factorial : ℂ) * fastMonomial (fastAmplitudes pt) (fun t => z.1.1 t + z.1.2 t) *
          Dv ^ (fastPairSteps S z.1 - z.2) * LDv ^ z.2)) Fv (fastFullChargeTerm S Q r Dv LDv q hh pt) J
    (fun t ht => (hE1 t ht).1) (fun t ht => (hE1 t ht).2.1)
    (fun t ht => (hE1 t ht).2.2) hτs hτ (hτtail J) G hG0 hGs hlow (le_of_eq hGsum)
  refine hcore.trans ?_
  -- arithmetic
  set X : ℝ := 1 + ‖c‖ + δ⁻¹ with hX
  have hX1 : 1 ≤ X := by have := inv_nonneg.mpr hδ.le; have := norm_nonneg c; linarith
  have hXP : 1 ≤ X ^ PF := one_le_pow₀ hX1
  set e : ℝ := Real.exp (-(a' * T)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hQe : (1 / 2 : ℝ) ^ Q ≤ 2 * e := by
    have h1 := pow_le_inv_mul_exp (θ := 1 / 2) (by norm_num) (by norm_num) (x := Q) (s := κ.gevrey * T)
      (by have := Nat.lt_floor_add_one (κ.gevrey * T); simp only [hQ_def, fastGevreyDegree]; linarith)
    refine h1.trans ?_
    rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
    have : a' ≤ Real.log 2 * κ.gevrey := min_le_left _ _
    nlinarith
  have hJe : (4 / 5 : ℝ) ^ J ≤ 5 / 4 * e := by
    have h1 := pow_le_inv_mul_exp (θ := 4 / 5) (by norm_num) (by norm_num) (x := J) (s := cJ * T)
      (by have := Nat.lt_floor_add_one (cJ * T); simp only [hJ_def]; linarith)
    refine h1.trans ?_
    rw [show (4 / 5 : ℝ)⁻¹ = 5 / 4 by norm_num]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [show Real.log (4 / 5 : ℝ) = -Real.log (5 / 4) by
      rw [show (4 / 5 : ℝ) = (5 / 4)⁻¹ by norm_num, Real.log_inv]]
    have : a' ≤ Real.log (5 / 4) * cJ := min_le_right _ _
    nlinarith
  have hJe' : (3 / 4 : ℝ) ^ J ≤ 5 / 4 * e :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num) J).trans hJe
  have hXP0 : 0 ≤ X ^ PF := by positivity
  have t1 : 2 * (1 / 2 : ℝ) ^ Q * SA ≤ 2 * (2 * e) * SA :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQe (by norm_num)) hSA0
  have t2 : KF * X ^ PF * 5 * (4 / 5 : ℝ) ^ J ≤ KF * X ^ PF * 5 * (5 / 4 * e) :=
    mul_le_mul_of_nonneg_left hJe (mul_nonneg (mul_nonneg hKF hXP0) (by norm_num))
  have t3 : 2 * Sm * (3 / 4 : ℝ) ^ J ≤ 2 * Sm * (5 / 4 * e) :=
    mul_le_mul_of_nonneg_left hJe' (mul_nonneg (by norm_num) hSm0)
  have h1 : SA * e ≤ SA * X ^ PF * e :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hSA0 hXP) he0.le
  have h2 : Sm * e ≤ Sm * X ^ PF * e :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hSm0 hXP) he0.le
  calc 2 * (1 / 2 : ℝ) ^ Q * SA + KF * X ^ PF * 5 * (4 / 5) ^ J + 2 * Sm * (3 / 4) ^ J
      ≤ 2 * (2 * e) * SA + KF * X ^ PF * 5 * (5 / 4 * e) + 2 * Sm * (5 / 4 * e) := by linarith
    _ ≤ (4 * SA + 25 / 4 * KF + 5 / 2 * Sm) * X ^ PF * e := by nlinarith
    _ = (4 * SA + 25 / 4 * KF + 5 / 2 * Sm) * (1 + ‖(fastPoleRatio g (fastExtension D)).value y‖ + δ⁻¹) ^ PF *
          Real.exp (-(a' * 2 ^ p)) := rfl

end Hilbert16.MixedLayers
