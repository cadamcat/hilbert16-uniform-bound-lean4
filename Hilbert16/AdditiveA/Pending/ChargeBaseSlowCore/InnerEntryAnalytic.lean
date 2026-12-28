import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerCongr
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerPointMem
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Analyticity of the inner entries -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private lemma isOpen_additiveABoundedBox (S : AdditiveASpec) (r ρ : ℝ) :
    IsOpen (additiveABoundedBox S r ρ) := by
  have h1 : IsOpen {y : AdditiveABoundedPoint S | ‖y.1‖ < r} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h2 : IsOpen {y : AdditiveABoundedPoint S | ‖y.2.1‖ < r} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have h3 : IsOpen {y : AdditiveABoundedPoint S | ‖y.2.2.1‖ < r} :=
    isOpen_lt
      (continuous_norm.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      continuous_const
  have h4 : IsOpen {y : AdditiveABoundedPoint S |
      ‖y.2.2.2 - complexify S.parameterCenter‖ < ρ} :=
    isOpen_lt
      (continuous_norm.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        continuous_const))
      continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private lemma isOpen_additiveABoundedImag (S : AdditiveASpec) (κ : ℝ) :
    IsOpen {y : AdditiveABoundedPoint S | |y.1.im| < κ} :=
  isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const

private lemma isOpen_additiveAChargeRoom {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (κ r ρ : ℝ) : IsOpen (additiveAChargeRoom C κ r ρ) := by
  have h : additiveAChargeRoom C κ r ρ =
      additiveAComplexBoundedCLM C ⁻¹'
        (additiveABoundedBox S r ρ ∩
          {y : AdditiveABoundedPoint S | |y.1.im| < κ}) := rfl
  rw [h]
  exact ((isOpen_additiveABoundedBox S r ρ).inter
    (isOpen_additiveABoundedImag S κ)).preimage (additiveAComplexBoundedCLM C).continuous

private lemma isOpen_additiveInnerRoom (threshold angle : ℝ) (upper : Bool) :
    IsOpen (additiveInnerRoom threshold angle upper) := by
  have h1 : IsOpen {q : ℂ | threshold < q.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {q : ℂ | -(angle * q.re) < (if upper then q.im else -q.im)} := by
    cases upper
    · exact isOpen_lt (continuous_const.mul Complex.continuous_re).neg Complex.continuous_im.neg
    · exact isOpen_lt (continuous_const.mul Complex.continuous_re).neg Complex.continuous_im
  exact h1.inter h2

private lemma innerModulus_admissible {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {θ₀ : ℝ} (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) {upper : Bool} {α₀ : ℝ}
    (R : ℝ) {q : ℂ} (hq_room : q ∈ additiveInnerRoom θ₀ α₀ upper) (hq_R : ‖q‖ < 2 * R) :
    let R₀ := innerOuterModulus L R
    let q₀ := innerModulus L q R
    InnerAdmissible L q q₀ R₀ ∧ (R₀ ≤ 2 * R ∨ R₀ ≤ 4 * ‖q‖) := by
  intro R₀ q₀
  have hq_norm : θ₀ < ‖q‖ :=
    lt_of_lt_of_le hq_room.1 ((le_abs_self q.re).trans (Complex.abs_re_le_norm q))
  have hθ1 : (1 : ℝ) + 2 ≤ θ₀ := by linarith [le_max_left (1 : ℝ) L.geometry.threshold]
  have hθL : L.geometry.threshold + 2 ≤ θ₀ := by linarith [le_max_right (1 : ℝ) L.geometry.threshold]
  have hq_pos : 0 < ‖q‖ := by linarith
  have hLq : L.geometry.threshold < ‖q‖ := by linarith
  have h4q : ‖q‖ / 4 < ‖q‖ := by linarith
  have hq_R₀ : ‖q‖ < R₀ := lt_of_lt_of_le hq_R (le_max_left (2 * R) (4 * L.geometry.threshold + 8))
  have hL_R₀ : L.geometry.threshold < R₀ / 4 := by
    have : 4 * L.geometry.threshold + 8 ≤ R₀ := le_max_right (2 * R) (4 * L.geometry.threshold + 8)
    linarith
  have h4_R₀ : ‖q‖ / 4 < R₀ / 4 := by linarith
  have hab : max L.geometry.threshold (‖q‖ / 4) < min ‖q‖ (R₀ / 4) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hLq, hL_R₀⟩, ⟨h4q, h4_R₀⟩⟩
  have hadm : InnerAdmissible L q q₀ R₀ := by
    dsimp [InnerAdmissible, q₀, innerModulus]
    refine ⟨by linarith [le_max_left L.geometry.threshold (‖q‖ / 4)],
      by linarith [le_max_right L.geometry.threshold (‖q‖ / 4)],
      by linarith [min_le_left ‖q‖ (R₀ / 4)],
      by linarith [min_le_right ‖q‖ (R₀ / 4)]⟩
  have hR0 : R₀ ≤ 2 * R ∨ R₀ ≤ 4 * ‖q‖ := by
    dsimp [R₀, innerOuterModulus]
    by_cases h : 4 * L.geometry.threshold + 8 ≤ 2 * R
    · left
      rw [max_eq_left h]
    · right
      have h' : 2 * R ≤ 4 * L.geometry.threshold + 8 := by linarith
      rw [max_eq_right h']
      linarith
  exact ⟨hadm, hR0⟩

private lemma innerPoint_analytic (S : AdditiveASpec) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) {p₀ : ℂ × ℂ × ComplexSpace a} (hqre : 0 < p₀.1.re) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a =>
      innerPoint S p.1 p.2.1 (additiveAComplexBoundedCLM C p.2.2)) p₀ ∧
    AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a =>
      (additiveAComplexBoundedCLM C p.2.2).2.2.1) p₀ := by
  have hY : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a =>
      additiveAComplexBoundedCLM C p.2.2) p₀ :=
    ((additiveAComplexBoundedCLM C).analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)
  have hY1 : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a =>
      (additiveAComplexBoundedCLM C p.2.2).1) p₀ :=
    analyticAt_fst.comp hY
  have hY21 : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a =>
      (additiveAComplexBoundedCLM C p.2.2).2.1) p₀ :=
    analyticAt_fst.comp (analyticAt_snd.comp hY)
  have hY221 : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a =>
      (additiveAComplexBoundedCLM C p.2.2).2.2.1) p₀ :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp hY))
  have hY222 : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a =>
      (additiveAComplexBoundedCLM C p.2.2).2.2.2) p₀ :=
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp hY))
  have hq : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a => p.1) p₀ := analyticAt_fst
  have hz : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a => p.2.1) p₀ :=
    analyticAt_fst.comp analyticAt_snd
  have hslit : p₀.1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hqre)
  have hlog : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a => Complex.log p.1) p₀ :=
    hq.clog hslit
  have h_amp : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a =>
      innerAmplitudes S p.1 p.2.1 (additiveAComplexBoundedCLM C p.2.2)) p₀ := by
    apply analyticAt_pi_iff.mpr
    intro i
    refine Fin.addCases (fun k => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun z => ?_) k
      · simp only [innerAmplitudes, Fin.append_left]
        have hχj : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a =>
            (additiveAComplexBoundedCLM C p.2.2).2.1 j) p₀ :=
          ((ContinuousLinearMap.proj (R := ℂ) j :
            ComplexSpace S.slow.count →L[ℂ] ℂ).analyticAt _).comp hY21
        by_cases he : S.slow.exponent j < 0
        · simp only [he, ↓reduceIte]
          exact hχj.mul analyticAt_const
        · simp only [he, ↓reduceIte]
          have hc : AnalyticAt ℂ (fun _ : ℂ × ℂ × ComplexSpace a =>
              -((S.slow.exponent j : ℚ) : ℂ)) p₀ := analyticAt_const
          have hexp : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a =>
              Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log p.1)) p₀ :=
            analyticAt_cexp.comp (hc.mul hlog)
          exact hχj.mul ((hz.pow (innerPositivePower S j)).mul hexp)
      · fin_cases z
        simp only [innerAmplitudes, Fin.append_left, Fin.append_right]
        exact analyticAt_const.mul hY1
    · simp only [innerAmplitudes, Fin.append_right]
      exact ((ContinuousLinearMap.proj (R := ℂ) l :
        ComplexSpace S.ordinaryDimension →L[ℂ] ℂ).analyticAt _).comp hY222
  have hpt : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a =>
      innerPoint S p.1 p.2.1 (additiveAComplexBoundedCLM C p.2.2)) p₀ :=
    (hq.div_const (c := 2)).prod (hq.prod h_amp)
  exact ⟨hpt, hY221⟩

/-- The inner entries are analytic on the domain of the inner factors.
Proof sketch: fix `R` and a point `p₀ = (q₁, z₁, w₁)`; `q₀ := innerModulus L q₁ R` is admissible for every `q` near `q₁`
(strict inequalities, continuous in `‖q‖`; `innerOuterModulus` is fixed), so by `lateral_moduli_congr` (same inner point,
moduli `innerModulus L q R` and `q₀`; `innerPoint_mem` with `R₀ = innerOuterModulus L R ≤ 2 R` or `≤ 4 ‖q‖`: if
`2 R < 4 θ + 8` then `R₀ = 4 θ + 8 ≤ 4 ‖q‖`... use `‖q‖ > θ₀ ≥ θ + 2`; else `R₀ = 2 R`) the entry equals
`lateralInnerValue L inv m upper q₀ R₀ (innerPoint S q z y) y.2.2.1` near `p₀`. That is analytic: `L.inverse_analytic`,
`L.coefficient_analytic` at fixed moduli composed with `p ↦ (innerPoint S p.1 p.2.1 (CLM p.2.2), state)` (analytic: `q / 2`,
`q`, `z ^ k`, `Complex.exp (c * Complex.log q)` for `0 < re q`, the continuous linear map), whose values lie in the open
parameter domain (`innerPoint_mem`). `AnalyticAt.congr` with the eventual equality. Source: `06-additive.tex:666–726`. -/
theorem innerEntry_analytic {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) (inv : Bool) (m : ℕ) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∀ R : ℝ, AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a =>
        innerEntry L inv m upper R p.1 p.2.1 (additiveAComplexBoundedCLM C p.2.2))
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧
        p.2.2 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖} := by
  intro d r room R p₀ hp0
  dsimp at hp0
  obtain ⟨hq_room, hq_R, hz_r, hw_room, hcap⟩ := hp0
  set R₀ := innerOuterModulus L R
  set q₀ := innerModulus L p₀.1 R
  obtain ⟨hadm0, hR0_0⟩ := innerModulus_admissible L hθ₀ R hq_room hq_R
  have hq0_th : L.geometry.threshold < q₀ := hadm0.1
  have hq0_low : ‖p₀.1‖ / 4 < q₀ := hadm0.2.1
  have hq0_high : q₀ < ‖p₀.1‖ := hadm0.2.2.1
  have hq0_R₀ : 4 * q₀ < R₀ := hadm0.2.2.2
  have hqre_pos : 0 < p₀.1.re := by
    have hθ1 : (1 : ℝ) + 2 ≤ θ₀ := by linarith [le_max_left (1 : ℝ) L.geometry.threshold]
    linarith [hq_room.1]
  set g : (ℂ × ℂ × ComplexSpace a) → ℂ := fun p =>
    lateralInnerValue L inv m upper q₀ R₀
      (innerPoint S p.1 p.2.1 (additiveAComplexBoundedCLM C p.2.2))
      (additiveAComplexBoundedCLM C p.2.2).2.2.1
  have hpt_an := innerPoint_analytic S C hqre_pos
  set x₀ := innerPoint S p₀.1 p₀.2.1 (additiveAComplexBoundedCLM C p₀.2.2)
  set v₀ := (additiveAComplexBoundedCLM C p₀.2.2).2.2.1
  have hvalid0 : InnerValid θ₀ α₀ upper d r R p₀.1 p₀.2.1 := ⟨hq_room, hq_R, hz_r, hcap⟩
  have hmem0 := innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m R R q₀ R₀
    p₀.1 p₀.2.1 p₀.2.2 hvalid0 hw_room hadm0 hR0_0
  have hg : AnalyticAt ℂ g p₀ := by
    cases inv
    · dsimp [lateralInnerValue, g]
      have hcoeff := L.coefficient_analytic upper q₀ R₀ m hq0_th hq0_R₀ x₀ hmem0.1
      exact hcoeff.comp (f := fun (p : ℂ × ℂ × ComplexSpace a) =>
        innerPoint S p.1 p.2.1 (additiveAComplexBoundedCLM C p.2.2)) hpt_an.1
    · dsimp [lateralInnerValue, g]
      have hinv := L.inverse_analytic upper q₀ R₀ hq0_th hq0_R₀ (x₀, v₀) ⟨hmem0.1, hmem0.2.2.2.2⟩
      exact hinv.comp (f := fun (p : ℂ × ℂ × ComplexSpace a) =>
        (innerPoint S p.1 p.2.1 (additiveAComplexBoundedCLM C p.2.2),
          (additiveAComplexBoundedCLM C p.2.2).2.2.1)) (hpt_an.1.prod hpt_an.2)
  set V := {p : ℂ × ℂ × ComplexSpace a |
    p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧
    ‖p.1‖ < 2 * R ∧
    ‖p.2.1‖ < 2 * r ∧
    p.2.2 ∈ room ∧
    ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖ ∧
    ‖p.1‖ / 4 < q₀ ∧
    q₀ < ‖p.1‖}
  have hV1 : IsOpen {p : ℂ × ℂ × ComplexSpace a | p.1 ∈ additiveInnerRoom θ₀ α₀ upper} :=
    (isOpen_additiveInnerRoom θ₀ α₀ upper).preimage continuous_fst
  have hV2 : IsOpen {p : ℂ × ℂ × ComplexSpace a | ‖p.1‖ < 2 * R} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have hV3 : IsOpen {p : ℂ × ℂ × ComplexSpace a | ‖p.2.1‖ < 2 * r} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have hV4 : IsOpen {p : ℂ × ℂ × ComplexSpace a | p.2.2 ∈ room} :=
    (isOpen_additiveAChargeRoom C κ _ _).preimage (continuous_snd.comp continuous_snd)
  have hV5 : IsOpen {p : ℂ × ℂ × ComplexSpace a | ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖} :=
    isOpen_lt
      (((continuous_norm.comp (continuous_fst.comp continuous_snd)).pow d).mul continuous_const)
      (continuous_const.mul (continuous_norm.comp continuous_fst))
  have hV6 : IsOpen {p : ℂ × ℂ × ComplexSpace a | ‖p.1‖ / 4 < q₀} :=
    isOpen_lt ((continuous_norm.comp continuous_fst).div_const 4) continuous_const
  have hV7 : IsOpen {p : ℂ × ℂ × ComplexSpace a | q₀ < ‖p.1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
  have hV_open : IsOpen V :=
    hV1.inter (hV2.inter (hV3.inter (hV4.inter (hV5.inter (hV6.inter hV7)))))
  have hp0_V : p₀ ∈ V := ⟨hq_room, hq_R, hz_r, hw_room, hcap, hq0_low, hq0_high⟩
  have h_eventually : Filter.EventuallyEq (nhds p₀)
      (fun p : ℂ × ℂ × ComplexSpace a =>
        innerEntry L inv m upper R p.1 p.2.1 (additiveAComplexBoundedCLM C p.2.2)) g := by
    filter_upwards [hV_open.eventually_mem hp0_V]
    intro p hp
    obtain ⟨hq_room_p, hq_R_p, hz_r_p, hw_room_p, hcap_p, hq0_low_p, hq0_high_p⟩ := hp
    have hvalid_p : InnerValid θ₀ α₀ upper d r R p.1 p.2.1 := ⟨hq_room_p, hq_R_p, hz_r_p, hcap_p⟩
    have hadm_p := innerModulus_admissible L hθ₀ R hq_room_p hq_R_p
    have hadm_q0_p : InnerAdmissible L p.1 q₀ R₀ := ⟨hq0_th, hq0_low_p, hq0_high_p, hq0_R₀⟩
    have hmem1 := innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m R R
      (innerModulus L p.1 R) R₀ p.1 p.2.1 p.2.2 hvalid_p hw_room_p hadm_p.1 hadm_p.2
    have hmem2 := innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m R R
      q₀ R₀ p.1 p.2.1 p.2.2 hvalid_p hw_room_p hadm_q0_p hadm_p.2
    have heq := lateral_moduli_congr L inv m upper hadm_p.1.1 hadm_p.1.2.2.2
      hadm_q0_p.1 hadm_q0_p.2.2.2 hmem1.1 hmem2.1 rfl hmem1.2.2.1 hmem2.2.2.1
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) hmem1.2.2.2.2
    exact heq
  exact hg.congr h_eventually.symm

end Hilbert16.AdditiveA
