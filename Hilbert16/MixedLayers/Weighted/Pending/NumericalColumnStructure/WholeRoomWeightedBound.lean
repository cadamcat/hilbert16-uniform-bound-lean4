import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinRangeContainment
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.WholeRoomWeightedAux
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.WholeRoomWeightedLog
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Affine logarithmic jet bounds for weighted values under scalar scale and margin budgets

Source: `08-mixed.tex:553–570,646–675,1138–1225,1299–1303`; `04-calculus.tex:90–158,245–313`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Pole regularity, sector membership and lattice separation premise at `x₀`. -/
def WeightedPolePremise (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m)
    (x₀ : ComplexSpace (n + k)) (delta : ℝ) : Prop :=
  (X.poleRatio ν hν).Regular ((X.basePres ν hν).pointAt j.val x₀) ∧
  poleRatioSector (X.poleInverseRadius ν hν)
    ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val x₀)) ∧
  (X.poleLattices ν hν j.val).Separated
    ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val x₀)) delta

private structure WeightedExtractionBounds (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν)
    (stage : Bool) (j : Fin m) (α : Space j.val) where
  C₀ : ℝ
  ε₀ : ℝ
  M : ℝ
  c : ℝ
  N : ℕ
  C₀_ge_one : 1 ≤ C₀
  ε₀_pos : 0 < ε₀
  M_nonneg : 0 ≤ M
  c_nonneg : 0 ≤ c
  estimate : ∀ (p : ℤ) (W s delta : ℝ), 1 ≤ W → 0 ≤ s → 0 < delta → delta ≤ 1 →
    ∀ x₀ ∈ (X.rawPres ν hν stage p).extractDomain j.val,
      binModulus X.extension X.binNode x₀ ∈ binRange p →
      (∀ l, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ W) →
      (∀ l, j ≤ l → |(flagScales X.baseExtension x₀ l).re| ≤ s) →
      (stage = false → WeightedPolePremise X ν hν j x₀ delta) →
      AnalyticOnNhd ℂ ((X.rawPres ν hν stage p).extract j.val j.isLt.le α)
        (Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s delta)) ∧
      ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s delta),
        ‖(X.rawPres ν hν stage p).extract j.val j.isLt.le α x‖ ≤
          M * W ^ N * delta⁻¹ ^ N * Real.exp (c * s)

theorem MixedWeightedChart.rawPres_extract_eq (X : MixedWeightedChart word A)
    (ν : ℝ) (hν : 0 ≤ ν) (stage : Bool) (p : ℤ) (j : Fin m) (α : Space j.val) :
    (X.rawPres ν hν stage p).extract j.val j.isLt.le α =
      (X.pres ν hν stage p).extract j.val j.isLt.le α := by
  funext x
  unfold FlagPresentation.extract
  apply finsum_congr
  intro β
  rfl

private theorem weightedBound_extractionBounds (X : MixedWeightedChart word A)
    (j : Fin m) (α : Space j.val) (hν : 0 ≤ X.charge α) (hlead : X.lead < j)
    (hbin : j.val < X.binLimit) :
    Nonempty (WeightedExtractionBounds X (X.charge α) hν (bandStage X.binNode j.val) j α) := by
  by_cases hmerom : j ≤ X.binNode
  · obtain ⟨C₀, ε₀, M, c, N, hC₀, hε₀, hM, hc, hball⟩ := X.prefix_pole_ball j α hlead hmerom hν
    have hstage : bandStage X.binNode j.val = false := by simp [bandStage]; omega
    rw [hstage]
    refine ⟨⟨C₀, ε₀, M, c, N, hC₀, hε₀, hM, hc, ?_⟩⟩
    intro p W s delta hW hs hδ hδ1 x₀ hx₀ hbinR hsc hre hPole
    obtain ⟨hreg, hsec, hsep⟩ := hPole rfl
    have heq : (X.rawPres (X.charge α) hν false p).extract j.val j.isLt.le α =
        ((X.basePres (X.charge α) hν).withRoomValue (X.room (X.charge α) hν false p)
          (X.room_open (X.charge α) hν false p) (X.value (X.charge α) hν false p)
          (X.value_analytic (X.charge α) hν false p)).extract j.val j.isLt.le α := by
      simpa [MixedWeightedChart.pres, MixedWeightedChart.charge] using
        X.rawPres_extract_eq (X.charge α) hν false p j α
    have hb := hball p W s delta hW hs hδ hδ1 x₀ hx₀ hbinR hsc hre hreg hsec hsep
    exact ⟨heq ▸ hb.1, fun x hx => heq ▸ hb.2 x hx⟩
  · have hafter : X.binNode.val < j.val := Fin.not_le.mp hmerom
    obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hball⟩ := X.prefix_ball j α hafter hbin hν
    refine ⟨⟨C₀, ε₀, M, c, 0, hC₀, hε₀, hM, hc, ?_⟩⟩
    intro p W s delta hW hs _ _ x₀ hx₀ hbinR hsc hre _
    have hb := hball p W s hW hs x₀ hx₀ hbinR hsc hre
    have heq : (X.rawPres (X.charge α) hν (bandStage X.binNode j.val) p).extract j.val j.isLt.le α =
        ((X.basePres (X.charge α) hν).withRoomValue
          (X.room (X.charge α) hν (bandStage X.binNode j.val) p)
          (X.room_open (X.charge α) hν (bandStage X.binNode j.val) p)
          (X.value (X.charge α) hν (bandStage X.binNode j.val) p)
          (X.value_analytic (X.charge α) hν (bandStage X.binNode j.val) p)).extract
          j.val j.isLt.le α := by
      simpa [MixedWeightedChart.pres, MixedWeightedChart.charge] using
        X.rawPres_extract_eq (X.charge α) hν (bandStage X.binNode j.val) p j α
    have hrad : poleCauchyRadius m 0 C₀ ε₀ c W s delta =
        ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1) := by simp [poleCauchyRadius]
    refine ⟨by rw [heq, hrad]; exact hb.1, fun x hx => ?_⟩
    rw [heq]; simpa [MixedWeightedChart.charge] using hb.2 x (hrad ▸ hx)

private theorem weightedBound_smallRadius (N : ℕ) (C₀ ε₀ c W s delta Cpt εw : ℝ)
    (hC₀ : 1 ≤ C₀) (hε₀ : 0 < ε₀) (hc : 0 ≤ c) (hW : 1 ≤ W) (hs : 0 ≤ s)
    (hδ : 0 < delta) (hδ1 : delta ≤ 1) (hCpt : 1 ≤ Cpt) (hεw : 0 < εw) :
    let ρ₀ : ℝ := min 1 (min ε₀ εw) / 2
    let r : ℝ := ρ₀ * delta ^ N * Real.exp (-(c * s)) / (C₀ * Cpt * W) ^ (m + 1 + N)
    0 < r ∧ r ≤ 1 ∧ r ≤ poleCauchyRadius m N C₀ ε₀ c W s delta ∧ r ≤ εw / (Cpt * W) ^ (m + 1) := by
  dsimp
  let ρ₀ : ℝ := min 1 (min ε₀ εw) / 2
  let r : ℝ := ρ₀ * delta ^ N * Real.exp (-(c * s)) / (C₀ * Cpt * W) ^ (m + 1 + N)
  have hρpos : 0 < ρ₀ := by dsimp [ρ₀]; positivity
  have hρ1 : ρ₀ ≤ 1 := by dsimp [ρ₀]; linarith [min_le_left 1 (min ε₀ εw)]
  have hρε₀ : ρ₀ ≤ ε₀ := by
    dsimp [ρ₀]; linarith [min_le_right 1 (min ε₀ εw), min_le_left ε₀ εw, hε₀, hεw]
  have hρεw : ρ₀ ≤ εw := by
    dsimp [ρ₀]; linarith [min_le_right 1 (min ε₀ εw), min_le_right ε₀ εw, hε₀, hεw]
  have hpowδ : delta ^ N ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hexp : Real.exp (-(c * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hs))
  have hnum1 : ρ₀ * delta ^ N * Real.exp (-(c * s)) ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) hexp).trans (by nlinarith [hρ1, hpowδ])
  have hbase : 1 ≤ C₀ * Cpt * W :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₀ hCpt) hW
  have hden : 0 < (C₀ * Cpt * W) ^ (m + 1 + N) := pow_pos (by positivity) _
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := (div_le_one hden).2 (hnum1.trans (one_le_pow₀ hbase))
  have hdenP : (C₀ * W) ^ (m + 1 + N) ≤ (C₀ * Cpt * W) ^ (m + 1 + N) :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [le_mul_of_one_le_left (by positivity : 0 ≤ C₀ * W) hCpt]) _
  have hrP : r ≤ ε₀ * delta ^ N * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1 + N) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hρε₀ (by positivity)) (by positivity)) hden.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hdenP)
  have hdenW : (Cpt * W) ^ (m + 1) ≤ (C₀ * Cpt * W) ^ (m + 1 + N) :=
    (pow_le_pow_left₀ (by positivity) (by nlinarith [le_mul_of_one_le_left (by positivity : 0 ≤ Cpt * W) hC₀]) _).trans
      (pow_le_pow_right₀ hbase (Nat.le_add_right _ _))
  have hnumW : ρ₀ * delta ^ N * Real.exp (-(c * s)) ≤ εw :=
    (mul_le_of_le_one_right (by positivity) hexp).trans ((mul_le_of_le_one_right hρpos.le hpowδ).trans hρεw)
  have hrW : r ≤ εw / (Cpt * W) ^ (m + 1) :=
    (div_le_div_of_nonneg_right hnumW hden.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hdenW)
  exact ⟨hrpos, hr1, by simpa [poleCauchyRadius] using hrP, hrW⟩

private theorem weightedBound_logInv_radius {c V ρ delta C₀ Cpt : ℝ} {Q D : ℕ} {r : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < delta) (hC₀ : 0 < C₀) (hCpt : 0 < Cpt)
    (hr : r = ρ * delta ^ Q * Real.exp (-(c * V)) / (C₀ * Cpt * Real.exp V) ^ D) :
    Real.log r⁻¹ = -Real.log ρ + (Q : ℝ) * Real.log delta⁻¹ + c * V +
      (D : ℝ) * (Real.log C₀ + Real.log Cpt + V) := by
  have hE : 0 < Real.exp V := Real.exp_pos V
  rw [hr, Real.log_inv, Real.log_div (by positivity) (by positivity), Real.log_pow,
    show C₀ * Cpt * Real.exp V = C₀ * (Cpt * Real.exp V) by ring,
    Real.log_mul hC₀.ne' (mul_ne_zero hCpt.ne' hE.ne'),
    Real.log_mul hCpt.ne' hE.ne', Real.log_exp,
    show ρ * delta ^ Q * Real.exp (-(c * V)) = ρ * (delta ^ Q * Real.exp (-(c * V))) by ring,
    Real.log_mul hρ.ne' (by positivity),
    Real.log_mul (pow_ne_zero Q hδ.ne') (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp, Real.log_inv]
  ring

/-- Affine logarithmic jet bound for `X.weightedValue` under a scalar scale-and-margin budget `V`.
Source: `08-mixed.tex:553–570,646–675,1138–1225,1299–1303`; `04-calculus.tex:90–158,245–313`. -/
theorem MixedWeightedChart.weightedValue_logJetBound (X : MixedWeightedChart word A)
    (j : Fin m) (α : Space j.val) (hν : 0 ≤ X.charge α) (hlead : X.lead < j)
    (hbin : j.val < X.binLimit) (Nw : ℕ) (Ka : ℝ) (hKa : 0 ≤ Ka) :
    ∃ Kw : ℝ, 0 ≤ Kw ∧ ∀ (x₀ : ComplexSpace (n + k)) (V delta : ℝ),
      0 ≤ V → 0 < delta → delta ≤ 1 →
      x₀ ∈ X.weightedDomain (X.charge α) hν (bandStage X.binNode j.val) j.val →
      (∀ l, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ Real.exp V) →
      (∀ l, j ≤ l → |(flagScales X.baseExtension x₀ l).re| ≤ V) →
      (bandStage X.binNode j.val = false → WeightedPolePremise X (X.charge α) hν j x₀ delta) →
      Real.log delta⁻¹ ≤ Ka * V + Ka →
      ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ Nw →
        logPlusNorm (complexIndependentJet wd
          (X.weightedValue (X.charge α) hν (bandStage X.binNode j.val) j.val j.isLt.le α) x₀) ≤
          Kw * V + Kw := by
  classical
  let EB := Classical.choice (weightedBound_extractionBounds X j α hν hlead hbin)
  obtain ⟨Cj, hCj1, hcauchy⟩ := X.exists_weightedValue_cauchyFactor Nw
  obtain ⟨Cwgt, εwgt, hCwgt, hεwgt, hεwgt1, hosc⟩ := X.weightLog_oscillation_unit j hbin
  obtain ⟨Cmot, hCmot, hmotion⟩ := X.point_motion
  let Cpt : ℝ := max Cwgt Cmot
  have hCpt : 1 ≤ Cpt := hCwgt.trans (le_max_left _ _)
  let ρ₀ : ℝ := min 1 (min EB.ε₀ εwgt) / 2
  have hρpos : 0 < ρ₀ := div_pos (lt_min one_pos (lt_min EB.ε₀_pos hεwgt)) (by norm_num)
  have hρ1 : ρ₀ ≤ 1 := by dsimp [ρ₀]; linarith [min_le_left 1 (min EB.ε₀ εwgt)]
  let Dnat : ℕ := m + 1 + EB.N
  let cDelta : ℝ := (EB.N : ℝ) + ((2 * Nw : ℕ) : ℝ) * (EB.N : ℝ)
  have hcDelta0 : 0 ≤ cDelta := by dsimp [cDelta]; positivity
  let Kw₀ : ℝ := Real.log Cj + Real.log (max 1 EB.M) +
    ((2 * Nw : ℕ) : ℝ) * (-Real.log ρ₀ + (Dnat : ℝ) * (Real.log EB.C₀ + Real.log Cpt)) +
    cDelta * Ka
  let Kw₁ : ℝ := (EB.N : ℝ) + EB.c + ((2 * Nw : ℕ) : ℝ) * (EB.c + (Dnat : ℝ)) + cDelta * Ka
  have hKw₀ : 0 ≤ Kw₀ := by
    have h1 : 0 ≤ Real.log Cj := Real.log_nonneg hCj1
    have h2 : 0 ≤ Real.log (max 1 EB.M) := Real.log_nonneg (le_max_left _ _)
    have h3 : 0 ≤ -Real.log ρ₀ := neg_nonneg.mpr (Real.log_nonpos hρpos.le hρ1)
    have h4 : 0 ≤ Real.log EB.C₀ + Real.log Cpt :=
      add_nonneg (Real.log_nonneg EB.C₀_ge_one) (Real.log_nonneg hCpt)
    dsimp [Kw₀]; positivity
  have hKw₁ : 0 ≤ Kw₁ := by have := EB.c_nonneg; dsimp [Kw₁]; positivity
  let Kw : ℝ := max Kw₀ Kw₁
  refine ⟨Kw, hKw₀.trans (le_max_left _ _), ?_⟩
  intro x₀ V delta hV hδ hδ1 hx₀ hsc hre hPole hlogδ wd hwd
  let W : ℝ := Real.exp V
  have hW : 1 ≤ W := Real.one_le_exp hV
  rcases Set.mem_iUnion.mp hx₀ with ⟨p, ⟨⟨hAnnulus, hExM⟩, hEx0⟩, hExP⟩
  have hOrd₀ : complexOrdinaryPart x₀ ∈ Metric.ball (fun q => (b q : ℂ)) X.radius := hAnnulus.1.2
  let r : ℝ := ρ₀ * delta ^ EB.N * Real.exp (-(EB.c * V)) / (EB.C₀ * Cpt * W) ^ Dnat
  obtain ⟨hr, hr1, hrPole, hrWgt⟩ : 0 < r ∧ r ≤ 1 ∧
      r ≤ poleCauchyRadius m EB.N EB.C₀ EB.ε₀ EB.c W V delta ∧ r ≤ εwgt / (Cpt * W) ^ (m + 1) := by
    simpa [r, ρ₀, Dnat] using weightedBound_smallRadius EB.N EB.C₀ EB.ε₀ EB.c W V delta Cpt εwgt
      EB.C₀_ge_one EB.ε₀_pos EB.c_nonneg hW hV hδ hδ1 hCpt hεwgt
  let g : ComplexSpace (n + k) → ℂ := fun y =>
    (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) +
      X.baseExtension.background (complexOrdinaryPart y) X.binNode
  have hga : AnalyticOnNhd ℂ g (Metric.ball x₀ r) := X.analyticOnNhd_weightLog.mono fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hden : (Cmot * W) ^ (m + 1) ≤ (Cpt * W) ^ (m + 1) :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_right Cwgt Cmot) (by positivity)) _
    have hd := lt_of_lt_of_le hy (hrWgt.trans (div_le_div_of_nonneg_left hεwgt.le (by positivity) hden))
    exact (hmotion j W εwgt hW hεwgt hεwgt1 x₀ y hOrd₀ hsc hd).1.1.1.1
  have hoscBall : ∀ y ∈ Metric.ball x₀ r, ‖g y - g x₀‖ ≤ 1 := fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hden : (Cwgt * W) ^ (m + 1) ≤ (Cpt * W) ^ (m + 1) :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_left Cwgt Cmot) (by positivity)) _
    have hd := lt_of_lt_of_le hy (hrWgt.trans (div_le_div_of_nonneg_left hεwgt.le (by positivity) hden))
    exact hosc x₀ W hW hOrd₀ hsc y hd
  let Mext : ℝ := EB.M * W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * V)
  have hEx : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      AnalyticOnNhd ℂ ((X.rawPres (X.charge α) hν (bandStage X.binNode j.val) q).extract
        j.val j.isLt.le α) (Metric.ball x₀ r) ∧
      ∀ y ∈ Metric.ball x₀ r,
        ‖(X.rawPres (X.charge α) hν (bandStage X.binNode j.val) q).extract j.val j.isLt.le α y‖ ≤
          Mext := fun q hq => by
    have hqeq : q = p - 1 ∨ q = p ∨ q = p + 1 := by simpa using hq
    have hqR : binModulus X.extension X.binNode x₀ ∈ binRange q :=
      binOpen_subset_binRange (by omega) hAnnulus.2
    have hqD : x₀ ∈ (X.rawPres (X.charge α) hν (bandStage X.binNode j.val) q).extractDomain j.val := by
      rcases hqeq with rfl | rfl | rfl; exacts [hExM, hEx0, hExP]
    have hp := EB.estimate q W V delta hW hV hδ hδ1 x₀ hqD hqR hsc hre hPole
    exact ⟨hp.1.mono (Metric.ball_subset_ball hrPole),
      fun y hy => hp.2 y (Metric.ball_subset_ball hrPole hy)⟩
  let U : Set (ComplexSpace (n + k)) := Metric.ball x₀ r ∩ X.binAnnulus p
  have hNorm := hcauchy (X.charge α) hν (bandStage X.binNode j.val) j α p x₀ r hr hr1 U
    (Metric.isOpen_ball.inter (X.isOpen_binAnnulus_aux p)) ⟨Metric.mem_ball_self hr, hAnnulus⟩
    inter_subset_left inter_subset_right (fun q hq => (hEx q hq).1) Mext (fun q hq => (hEx q hq).2)
    g hga (fun y _ => X.binModulus_eq_exp_weightLog y) hoscBall wd hwd
  let Mbar : ℝ := max 1 EB.M * W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * V)
  have hδinv1 : 1 ≤ delta⁻¹ := (one_le_inv₀ hδ).2 hδ1
  have hMbar1 : 1 ≤ Mbar := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (le_max_left 1 EB.M) (one_le_pow₀ hW))
      (one_le_pow₀ hδinv1)) (Real.one_le_exp (mul_nonneg EB.c_nonneg hV))
  have hMaxM : max 1 Mext ≤ Mbar := max_le hMbar1 (by
    dsimp [Mext, Mbar]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 EB.M) (by positivity)) (by positivity))
      (by positivity))
  let Pprod : ℝ := Cj * Mbar * (r⁻¹) ^ (2 * Nw)
  have hPprod1 : 1 ≤ Pprod := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCj1 hMbar1) (one_le_pow₀ ((one_le_inv₀ hr).2 hr1))
  have hJetLe : max 1 ‖complexIndependentJet wd
      (X.weightedValue (X.charge α) hν (bandStage X.binNode j.val) j.val j.isLt.le α) x₀‖ ≤ Pprod :=
    max_le hPprod1 (hNorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMaxM (zero_le_one.trans hCj1)) (by positivity)))
  have hlogR := weightedBound_logInv_radius hρpos hδ (lt_of_lt_of_le zero_lt_one EB.C₀_ge_one)
    (lt_of_lt_of_le zero_lt_one hCpt) (r := r) (Q := EB.N) (D := Dnat) rfl
  have hlogP : Real.log Pprod = Real.log Cj + Real.log (max 1 EB.M) +
      (EB.N : ℝ) * V + (EB.N : ℝ) * Real.log delta⁻¹ + EB.c * V +
      ((2 * Nw : ℕ) : ℝ) * Real.log r⁻¹ := by
    dsimp [Pprod, Mbar, W]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp, Real.log_pow, Real.log_exp, Real.log_pow]
    ring
  have hlogJet : logPlusNorm (complexIndependentJet wd
      (X.weightedValue (X.charge α) hν (bandStage X.binNode j.val) j.val j.isLt.le α) x₀) ≤
      Real.log Pprod := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hJetLe
  have haff : Real.log Pprod ≤ Kw₀ + Kw₁ * V := by
    rw [hlogP, hlogR]
    have hδbound : cDelta * Real.log delta⁻¹ ≤ cDelta * (Ka * V + Ka) :=
      mul_le_mul_of_nonneg_left hlogδ hcDelta0
    dsimp [Kw₀, Kw₁, cDelta] at hδbound ⊢
    linarith
  have hKw0Le : Kw₀ ≤ Kw := le_max_left _ _
  have hKw1Le : Kw₁ ≤ Kw := le_max_right _ _
  have hKwV : Kw₁ * V ≤ Kw * V := mul_le_mul_of_nonneg_right hKw1Le hV
  linarith

end Hilbert16.MixedLayers
