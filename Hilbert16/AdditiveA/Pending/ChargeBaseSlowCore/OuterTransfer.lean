import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterAnalytic
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterArguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterEndpointArgs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Outer series from a Gevrey expansion at the outer endpoint -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The room fraction of the slow core is at most `1 / 2000`. -/
private theorem coreFraction_le_two_thousandth (D : AdditiveARoomData) :
    additiveAChargeCoreFraction D ≤ 1 / 2000 := by
  unfold additiveAChargeCoreFraction additiveAChargeFraction
  have h1 : passageFraction D ≤ 1 / 2000 := by unfold passageFraction; exact min_le_left _ _
  have h0 : 0 < passageFraction D := passageFraction_pos D
  have hr : 1 ≤ 8 * additiveAChargeRadius (additiveARoomDenominator D) := by
    unfold additiveAChargeRadius
    have := Nat.cast_nonneg (α := ℝ) (additiveARoomDenominator D)
    nlinarith
  have hpow : 1 ≤ (8 * additiveAChargeRadius (additiveARoomDenominator D)) ^
      (additiveARoomDenominator D * (1 + additiveARoomExponentBound D)) := one_le_pow₀ hr
  calc passageFraction D / _ ≤ passageFraction D := div_le_self h0.le hpow
    _ ≤ 1 / 2000 := h1

/-- A complex number within `1 / 8` of `1` has inverse of norm at most `8 / 7`. -/
private theorem inv_norm_le_of_sub_one {u : ℂ} (h : ‖u - 1‖ < 1 / 8) : ‖u⁻¹‖ ≤ 8 / 7 := by
  have hu : 7 / 8 ≤ ‖u‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (1 - u)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at h1
    linarith
  have hu0 : 0 < ‖u‖ := by linarith
  rw [norm_inv, inv_eq_one_div, div_le_iff₀ hu0]
  linarith

private theorem lt_four_mul_of_lt_quarter {t ρ : ℝ} (ht : 0 ≤ t) (h : t < 4 * (ρ / 4)) :
    t < 4 * ρ := by
  linarith

/-- Halving the profile and parameter radii of the common formal room of the slow coefficients keeps
a point of the room with the original radii. -/
private theorem formalSlowRoom_of_quarter {S : AdditiveASpec} {ρ η : ℝ}
    {x : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hx : x ∈ formalSlowRoom S (ρ / 4) (η / 4)) : x ∈ formalSlowRoom S ρ η := by
  simp only [formalSlowRoom, Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨h1, h2⟩ := hx
  exact ⟨lt_four_mul_of_lt_quarter (norm_nonneg _) h1,
    lt_four_mul_of_lt_quarter (norm_nonneg _) h2⟩

/-- The correction slot of a point of the charge room lies below the radius of the room. -/
private theorem chargeRoom_bound {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (κ r ρ : ℝ) {w : ComplexSpace a}
    (hw : w ∈ additiveAChargeRoom C κ r ρ) : ‖(additiveAComplexBoundedCLM C w).2.2.1‖ < r := by
  simp only [additiveAChargeRoom, additiveABoundedBox, Set.mem_ofPred_eq] at hw
  exact hw.1.2.2.1

/-- A factor `U⁻¹ ^ j` with `‖U - 1‖ < 1 / 8` times a coefficient bounded by `G ^ (j + 1) j!` is bounded by
`(2 G) ^ (j + 1) j!`. -/
private theorem outer_term_bound {U x : ℂ} {G : ℝ} (j : ℕ) (hG : 0 ≤ G) (hU : ‖U - 1‖ < 1 / 8)
    (hx : ‖x‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)) :
    ‖U⁻¹ ^ j * x‖ ≤ (2 * G) ^ (j + 1) * (j.factorial : ℝ) := by
  have hn := inv_norm_le_of_sub_one hU
  have h1 : ‖U⁻¹‖ ^ j ≤ (8 / 7 : ℝ) ^ j := pow_le_pow_left₀ (norm_nonneg _) hn j
  have h2 : (8 / 7 : ℝ) ^ j ≤ 2 ^ (j + 1) :=
    ((pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 7) (by norm_num : (8 / 7 : ℝ) ≤ 2) j).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ j)))
  rw [norm_mul, norm_pow]
  calc ‖U⁻¹‖ ^ j * ‖x‖ ≤ 2 ^ (j + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) :=
        mul_le_mul (h1.trans h2) hx (norm_nonneg _) (by positivity)
    _ = (2 * G) ^ (j + 1) * (j.factorial : ℝ) := by ring

/-- The endpoint remainder `K ^ (J + 1) J! / w ^ J` is at most `K exp (-(log 2) p x / 2)` when
`J ≤ p x ≤ 2 J`, `x ≤ 2 w` and `p ≤ 1 / (4 K)`. -/
private theorem endpoint_remainder_bound {K p x w : ℝ} {J : ℕ} (hK : 0 < K) (hp : 0 < p)
    (hpK : p ≤ 1 / (4 * K)) (hx : 1 < x) (hxw : x ≤ 2 * w) (hJup : (J : ℝ) ≤ p * x)
    (hJlow : p * x ≤ 2 * (J : ℝ)) :
    K ^ (J + 1) * (J.factorial : ℝ) * (w ^ J)⁻¹ ≤ K * Real.exp (-(Real.log 2 * p / 2 * x)) := by
  have hw0 : 0 < w := by linarith
  have hfac : (J.factorial : ℝ) ≤ (J : ℝ) ^ J := by exact_mod_cast Nat.factorial_le_pow J
  have hJw : (J : ℝ) / w ≤ 2 * p := by
    rw [div_le_iff₀ hw0]
    have : p * x ≤ p * (2 * w) := mul_le_mul_of_nonneg_left hxw hp.le
    linarith
  have hpK' : p * (4 * K) ≤ 1 := (le_div_iff₀ (by linarith)).mp hpK
  have h2pK : 2 * p * K ≤ 1 / 2 := by linarith
  have hA : K ^ (J + 1) * (J.factorial : ℝ) * (w ^ J)⁻¹ ≤ K ^ (J + 1) * (2 * p) ^ J := by
    calc K ^ (J + 1) * (J.factorial : ℝ) * (w ^ J)⁻¹
        ≤ K ^ (J + 1) * (J : ℝ) ^ J * (w ^ J)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (pow_nonneg hK.le _))
            (inv_nonneg.mpr (pow_nonneg hw0.le _))
      _ = K ^ (J + 1) * ((J : ℝ) / w) ^ J := by rw [div_pow]; ring
      _ ≤ K ^ (J + 1) * (2 * p) ^ J :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hw0.le) hJw J)
            (pow_nonneg hK.le _)
  have hB : K ^ (J + 1) * (2 * p) ^ J = K * (2 * p * K) ^ J := by ring
  have hC : (2 * p * K) ^ J ≤ (1 / 2 : ℝ) ^ J :=
    pow_le_pow_left₀ (mul_pos (mul_pos two_pos hp) hK).le h2pK J
  have hD : (1 / 2 : ℝ) ^ J ≤ Real.exp (-(Real.log 2 * p / 2 * x)) := by
    have hl2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log two_pos]
      norm_num
    rw [← hl2, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have : Real.log 2 * (p * x / 2) ≤ Real.log 2 * J :=
      mul_le_mul_of_nonneg_left (by linarith) hl0
    linarith
  calc K ^ (J + 1) * (J.factorial : ℝ) * (w ^ J)⁻¹ ≤ K ^ (J + 1) * (2 * p) ^ J := hA
    _ = K * (2 * p * K) ^ J := hB
    _ ≤ K * (1 / 2 : ℝ) ^ J := mul_le_mul_of_nonneg_left hC hK.le
    _ ≤ K * Real.exp (-(Real.log 2 * p / 2 * x)) := mul_le_mul_of_nonneg_left hD hK.le

/-- A quantity `f q Q y` at the outer endpoint with a Gevrey expansion in `W⁻¹` (coefficients `c j` analytic and
Gevrey-bounded on the formal room and the fiber disk, evaluated at the lateral formal arguments and the input
state) has the outer series `outer j q ζ w = U'(ζ)^{-j} c j (outerArguments ζ y) v`, independent of `q`.
Proof sketch: `outer j q ζ w := (outerUnit S ζ y)⁻¹ ^ j * c j (outerArguments S ζ y) y.2.2.1` (`y = additiveAComplexBoundedCLM C w`),
`outerFormal j 0 := outer j`, `outerFormal j (k+1) := 0`, `formalRadius := 8 r`, `gevrey := 2 G`; analyticity and bounds from
`outerArguments_analytic` (`‖U' - 1‖ < 1/8`, so `‖U'⁻¹‖ ≤ 8/7`) and `hc_an`, `hc_bd` (`‖y.2.2.1‖ < 7/4 c' fiberRadius <
fiberRadius / 4` on the room). `outer_formal`: the difference is `0` once `J ≥ 1` (`p ‖q‖ ≤ 2 J`, `‖q‖ > 0`).
Link: by `outerEndpoint_arguments`, `exp (-logarithm W) ^ j = Q⁻¹^j (U')⁻¹^j` and the formal arguments agree, so the truncated
outer sum is the truncated expansion of `hf`; for `p ≤ min (c₀ / 2) (1 / (4 K))`, `J ≤ p ‖Q‖ ≤ 2 p ‖W‖ ≤ c₀ ‖W‖` and
`K^{J+1} J! ‖W‖^{-J} ≤ K (2 K p)^J ≤ K 2^{-J} ≤ K exp (-(log 2) p ‖Q‖ / 2)` (`J! ≤ J^J`, `‖W‖ ≥ ‖Q‖/2`); `T := 1`.
Source: `06-additive.tex:1065–1089,1162–1196`. -/
theorem exists_slowChargeOuter_of_endpoint {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool)
    (c : ℕ → ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) → ℂ → ℂ) {G : ℝ} (hG : 1 ≤ G)
    (hc_an : ∀ j, AnalyticOnNhd ℂ
      (fun p : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) × ℂ => c j p.1 p.2)
      (formalSlowRoom S A.formal.profileRadius A.formal.parameterRadius ×ˢ
        Metric.ball 0 (A.formal.fiberRadius / 4)))
    (hc_bd : ∀ j X v, X ∈ formalSlowRoom S A.formal.profileRadius A.formal.parameterRadius →
      ‖v‖ < A.formal.fiberRadius / 4 → ‖c j X v‖ ≤ G ^ (j + 1) * (j.factorial : ℝ))
    (f : ℂ → ℂ → AdditiveABoundedPoint S → ℂ) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    (∃ K₀ c₀ : ℝ, 0 < K₀ ∧ 0 < c₀ ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → ∀ w ∈ room, ∀ J : ℕ, 1 ≤ J →
        (J : ℝ) ≤ c₀ * ‖inverseAction (q, (additiveAComplexBoundedCLM C w).1, Q)‖ →
          ‖f q Q (additiveAComplexBoundedCLM C w) -
              ∑ j ∈ Finset.range J,
                Complex.exp (-L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖)
                    (inverseAction (q, (additiveAComplexBoundedCLM C w).1, Q))) ^ j *
                  c j (lateralFormalArguments L.geometry S upper ‖q‖ (2 * ‖Q‖)
                    (passagePoint S (q, Q, additiveAComplexBoundedCLM C w)
                      (inverseAction (q, (additiveAComplexBoundedCLM C w).1, Q))))
                    (additiveAComplexBoundedCLM C w).2.2.1‖ ≤
            K₀ ^ (J + 1) * (J.factorial : ℝ) *
              (‖inverseAction (q, (additiveAComplexBoundedCLM C w).1, Q)‖ ^ J)⁻¹) →
    ∃ O : SlowChargeOuter r θ₀ α₀ room upper,
      SlowChargeOuterLink d s₀ O (fun _ q Q w => f q Q (additiveAComplexBoundedCLM C w)) := by
  intro d r room
  rintro ⟨K₀, c₀, hK₀, hc₀, hend⟩
  have hr : 0 < r := by
    show 0 < additiveAChargeRadius d
    unfold additiveAChargeRadius
    positivity
  have h2G : 0 ≤ 2 * G := by linarith
  have hG0 : 0 ≤ G := by linarith
  obtain ⟨hUan, hAan, hmem⟩ := outerArguments_analytic (κ := κ) P hc' hcc C
  have hc2000 : c' ≤ 1 / 2000 := hcc.trans (coreFraction_le_two_thousandth _)
  -- the correction slot of the bounded room lies in the fiber disk
  have hv : ∀ w ∈ room, ‖(additiveAComplexBoundedCLM C w).2.2.1‖ < A.formal.fiberRadius / 4 := by
    intro w hw
    have h1 := chargeRoom_bound C κ _ _ hw
    have hm1 : min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤
        A.formal.fiberRadius := (min_le_left _ _).trans (min_le_right _ _)
    have hm0 : 0 < min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt := by
      rcases lt_or_ge 0 (min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt) with h | h
      · exact h
      · have := norm_nonneg ((additiveAComplexBoundedCLM C w).2.2.1)
        nlinarith
    have hcm : c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤
        1 / 2000 * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt :=
      mul_le_mul_of_nonneg_right hc2000 hm0.le
    linarith
  -- the outer series: the endpoint factor expanded in `U⁻¹`
  obtain ⟨F, hF⟩ : ∃ F : ℕ → (Fin 5 → ℂ) → ComplexSpace a → ℂ, ∀ j ζ w,
      F j ζ w = (outerUnit S ζ (additiveAComplexBoundedCLM C w))⁻¹ ^ j *
        c j (outerArguments S ζ (additiveAComplexBoundedCLM C w))
          (additiveAComplexBoundedCLM C w).2.2.1 :=
    ⟨fun j ζ w => (outerUnit S ζ (additiveAComplexBoundedCLM C w))⁻¹ ^ j *
        c j (outerArguments S ζ (additiveAComplexBoundedCLM C w))
          (additiveAComplexBoundedCLM C w).2.2.1, fun _ _ _ => rfl⟩
  have hne : ∀ p ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r) ×ˢ room,
      outerUnit S p.1 (additiveAComplexBoundedCLM C p.2) ≠ 0 := by
    intro p hp h
    have h1 := (hmem p.1 hp.1 p.2 hp.2).1
    rw [h] at h1
    norm_num at h1
  have hCLM : AnalyticOnNhd ℂ (fun w : ComplexSpace a => additiveAComplexBoundedCLM C w) univ :=
    fun w _ => (additiveAComplexBoundedCLM C).analyticAt w
  have hproj : AnalyticOnNhd ℂ (fun y : AdditiveABoundedPoint S => y.2.2.1) univ :=
    analyticOnNhd_fst.comp (analyticOnNhd_snd.comp analyticOnNhd_snd (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hV : AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      (additiveAComplexBoundedCLM C p.2).2.2.1) univ :=
    (hproj.comp hCLM (mapsTo_univ _ _)).comp analyticOnNhd_snd (mapsTo_univ _ _)
  have hAnal : ∀ j, AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => F j p.1 p.2)
      (Metric.ball 0 (8 * r) ×ˢ room) := by
    intro j
    have hinv : AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
        (outerUnit S p.1 (additiveAComplexBoundedCLM C p.2))⁻¹)
        (Metric.ball 0 (8 * r) ×ˢ room) :=
      AnalyticOnNhd.inv hUan hne
    have hpair : AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
        (outerArguments S p.1 (additiveAComplexBoundedCLM C p.2),
          (additiveAComplexBoundedCLM C p.2).2.2.1)) (Metric.ball 0 (8 * r) ×ˢ room) :=
      hAan.prod (hV.mono (subset_univ _))
    have hcomp : AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
        c j (outerArguments S p.1 (additiveAComplexBoundedCLM C p.2))
          (additiveAComplexBoundedCLM C p.2).2.2.1) (Metric.ball 0 (8 * r) ×ˢ room) := by
      refine (hc_an j).comp hpair ?_
      intro p hp
      exact Set.mk_mem_prod (formalSlowRoom_of_quarter (hmem p.1 hp.1 p.2 hp.2).2)
        (mem_ball_zero_iff.mpr (hv p.2 hp.2))
    have hfun : (fun p : (Fin 5 → ℂ) × ComplexSpace a => F j p.1 p.2) = fun p =>
        (outerUnit S p.1 (additiveAComplexBoundedCLM C p.2))⁻¹ ^ j *
          c j (outerArguments S p.1 (additiveAComplexBoundedCLM C p.2))
            (additiveAComplexBoundedCLM C p.2).2.2.1 :=
      funext fun p => hF j p.1 p.2
    rw [hfun]
    exact (hinv.pow j).mul hcomp
  have hFb : ∀ (j : ℕ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r) → w ∈ room →
        ‖F j ζ w‖ ≤ (2 * G) ^ (j + 1) * (j.factorial : ℝ) := by
    intro j ζ w hζ hw
    obtain ⟨hU, hX⟩ := hmem ζ hζ w hw
    rw [hF]
    exact outer_term_bound j hG0 hU (hc_bd j _ _ (formalSlowRoom_of_quarter hX) (hv w hw))
  have hOa : ∀ j, AnalyticOnNhd ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => F j p.2.1 p.2.2)
      (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room) := by
    intro j
    have hsub : AnalyticOnNhd ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => (p.2.1, p.2.2)) univ :=
      (analyticOnNhd_fst.comp analyticOnNhd_snd (mapsTo_univ _ _)).prod
        (analyticOnNhd_snd.comp analyticOnNhd_snd (mapsTo_univ _ _))
    refine (hAnal j).comp (hsub.mono (subset_univ _)) ?_
    intro p hp
    exact Set.mk_mem_prod (Metric.ball_subset_ball (by linarith) hp.2.1) hp.2.2
  have hOb : ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
        ‖F j ζ w‖ ≤ (2 * G) ^ (j + 1) * (j.factorial : ℝ) :=
    fun j _ ζ w _ hζ hw => hFb j ζ w (Metric.ball_subset_ball (by linarith) hζ) hw
  have hOF : ∀ j k, AnalyticOnNhd ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a => if k = 0 then F j p.1 p.2 else 0)
      (Metric.ball 0 (8 * r) ×ˢ room) := by
    intro j k
    by_cases hk : k = 0
    · subst hk
      simpa using hAnal j
    · simp only [hk, ite_false]
      exact analyticOnNhd_const
  have hOFb : ∀ (j k : ℕ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      ζ ∈ Metric.ball 0 (8 * r) → w ∈ room →
        ‖if k = 0 then F j ζ w else 0‖ ≤ (2 * G) ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ) := by
    intro j k ζ w hζ hw
    by_cases hk : k = 0
    · subst hk
      simpa using hFb j ζ w hζ hw
    · simp only [hk, ite_false, norm_zero]
      exact mul_nonneg (mul_nonneg (pow_nonneg h2G _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hOFo : ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖F j ζ w - ∑ k ∈ Finset.range J, (if k = 0 then F j ζ w else 0) * q⁻¹ ^ k‖ ≤
            constant * (2 * G) ^ (j + 1) * (j.factorial : ℝ) * Real.exp (-(decay * ‖q‖)) := by
    refine ⟨1, one_pos, fun proportion hp _ => ⟨1, 1, one_pos, one_pos, ?_⟩⟩
    intro j q ζ w _ hζ hw J h1 h2
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · have h1' : proportion * ‖q‖ ≤ 0 := by simpa using h1
      have hq0 : ‖q‖ = 0 := by nlinarith [norm_nonneg q]
      have hb := hFb j ζ w (Metric.ball_subset_ball (by linarith) hζ) hw
      rw [Finset.range_zero, Finset.sum_empty, sub_zero, hq0, mul_zero, neg_zero, Real.exp_zero,
        mul_one, one_mul]
      exact hb
    · obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
      have hsum : ∑ k ∈ Finset.range (J' + 1), (if k = 0 then F j ζ w else 0) * q⁻¹ ^ k =
          F j ζ w := by
        rw [Finset.sum_range_succ']
        simp
      rw [hsum, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_one (pow_nonneg h2G _)) (Nat.cast_nonneg _))
        (Real.exp_pos _).le
  refine ⟨{ outer := fun j _ ζ w => F j ζ w
            outerFormal := fun j k ζ w => if k = 0 then F j ζ w else 0
            formalRadius := 8 * r
            formalRadius_gt := by linarith
            gevrey := 2 * G
            one_le_gevrey := by linarith
            outer_analytic := hOa
            outer_bound := hOb
            outerFormal_analytic := hOF
            outerFormal_bound := hOFb
            outer_formal := hOFo }, ?_⟩
  -- the link: the endpoint expansion in `W⁻¹` is the outer series in `Q⁻¹`
  have hEnd := outerEndpoint_arguments P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  unfold SlowChargeOuterLink
  refine ⟨min (c₀ / 2) (1 / (4 * K₀)), lt_min (by linarith) (div_pos one_pos (by linarith)),
    fun p hp hple => ?_⟩
  obtain ⟨hpc, hpk⟩ := le_min_iff.mp hple
  refine ⟨1, Real.log 2 * p / 2, K₀, div_pos (mul_pos (Real.log_pos one_lt_two) hp) two_pos, hK₀,
    fun q Q hQ hTQ w hw _ _ _ _ J hJlow hJup => ?_⟩
  dsimp only
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    norm_num at hTQ
  obtain ⟨hWQ, hlog, hargs, -, hWn⟩ := hEnd q Q hQ w hw
  have hU0 : outerUnit S (chargeArguments d q Q) (additiveAComplexBoundedCLM C w) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hWQ
    rw [hWQ, norm_zero] at hWn
    linarith
  have hterm : ∀ j : ℕ, Complex.exp (-L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖)
        (inverseAction (q, (additiveAComplexBoundedCLM C w).1, Q))) ^ j *
      c j (lateralFormalArguments L.geometry S upper ‖q‖ (2 * ‖Q‖)
        (passagePoint S (q, Q, additiveAComplexBoundedCLM C w)
          (inverseAction (q, (additiveAComplexBoundedCLM C w).1, Q))))
        (additiveAComplexBoundedCLM C w).2.2.1 =
      F j (chargeArguments d q Q) w * Q⁻¹ ^ j := by
    intro j
    rw [hlog, hargs, hF, neg_add, Complex.exp_add, Complex.exp_neg, Complex.exp_neg,
      Complex.exp_log hQ0, Complex.exp_log hU0]
    ring
  have hJ1 : 1 ≤ J := by
    have hpos : 0 < p * ‖Q‖ := mul_pos hp (by linarith)
    have h0 : (0 : ℝ) < J := by linarith
    have h0' : 0 < J := by exact_mod_cast h0
    omega
  have hJc : (J : ℝ) ≤ c₀ * ‖inverseAction (q, (additiveAComplexBoundedCLM C w).1, Q)‖ := by
    have h1 : p * ‖Q‖ ≤ c₀ / 2 * ‖Q‖ := mul_le_mul_of_nonneg_right hpc (norm_nonneg _)
    have h2 : c₀ / 2 * ‖Q‖ ≤ c₀ / 2 * (2 * ‖inverseAction (q, (additiveAComplexBoundedCLM C w).1, Q)‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hE := hend q Q hQ w hw J hJ1 hJc
  rw [Finset.sum_congr rfl (fun j _ => hterm j)] at hE
  have hxw : ‖Q‖ ≤ 2 * ‖inverseAction (q, (additiveAComplexBoundedCLM C w).1, Q)‖ := by linarith
  exact hE.trans (endpoint_remainder_bound hK₀ hp (hpk) hTQ hxw hJup hJlow)

end Hilbert16.AdditiveA
