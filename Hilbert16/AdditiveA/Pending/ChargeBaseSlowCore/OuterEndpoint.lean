import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Arguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FiberInverse
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterAnalytic
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterArguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterEndpointArgs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterProduct
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterTransfer
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The outer series of the endpoint factor at the outer endpoint -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/- The endpoint factor is a lateral entry at the outer endpoint (sign `-1`: the graph for `n = 0`, `1` for `n = 1`,
the fiber coefficient for `n ≥ 2`; `A.formal.lateral_remainder`) or the `n`-th power of the inverse fiber change there
(sign `+1`; `exists_fiberInverse_formal`); `exists_slowChargeOuter_of_endpoint` turns each expansion in `W⁻¹` into an
outer series, and `SlowChargeOuter.exists_mul_link` takes powers. -/
/-- The core fraction is at most `1 / 2000`. -/
theorem additiveAChargeCoreFraction_le (D : AdditiveARoomData) :
    additiveAChargeCoreFraction D ≤ 1 / 2000 := by
  unfold additiveAChargeCoreFraction additiveAChargeFraction
  have h1 : passageFraction D ≤ 1 / 2000 := by unfold passageFraction; exact min_le_left _ _
  have h0 : 0 < passageFraction D := passageFraction_pos D
  have hr : 1 ≤ 8 * additiveAChargeRadius (additiveARoomDenominator D) := by
    unfold additiveAChargeRadius; have := Nat.cast_nonneg (α := ℝ) (additiveARoomDenominator D)
    nlinarith
  have hpow : 1 ≤ (8 * additiveAChargeRadius (additiveARoomDenominator D)) ^
      (additiveARoomDenominator D * (1 + additiveARoomExponentBound D)) := one_le_pow₀ hr
  calc passageFraction D / _ ≤ passageFraction D := div_le_self h0.le hpow
    _ ≤ 1 / 2000 := h1

/-- The anchor-free outer series of the endpoint factor at the outer endpoint.
Source: `06-additive.tex:285–316,1065–1089,1162–1196`. -/
theorem exists_slowChargeOuterEndpoint {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) (n : ℕ) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∃ O : SlowChargeOuter r θ₀ α₀ room upper,
      SlowChargeOuterLink d s₀ O
        (fun _ q Q w => slowChargeOuterEndpoint L upper n q Q (additiveAComplexBoundedCLM C w)) := by
  intro d r room
  have hθ1 : 1 ≤ θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  have hargs : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper →
      chargeArguments d q Q ∈ Metric.ball 0 (2 * r) := fun q Q h =>
    (chargeArguments_wide (additiveASlowDenominator_pos S) hθ1 upper h (R := 0)
      (by positivity)).1
  -- the actual hypotheses of the lateral expansions at the outer endpoint
  have hpoint : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → ∀ w ∈ room,
      L.geometry.threshold < ‖q‖ ∧ 4 * ‖q‖ < 2 * ‖Q‖ ∧
      additiveAWorkingPoint L A.formal.profileRadius A.formal.parameterRadius upper ‖q‖ (2 * ‖Q‖)
        (passagePoint S (q, Q, additiveAComplexBoundedCLM C w)
          (inverseAction (q, (additiveAComplexBoundedCLM C w).1, Q))) ∧
      lateralFormalArguments L.geometry S upper ‖q‖ (2 * ‖Q‖)
          (passagePoint S (q, Q, additiveAComplexBoundedCLM C w)
            (inverseAction (q, (additiveAComplexBoundedCLM C w).1, Q))) ∈
        formalSlowRoom S A.formal.profileRadius A.formal.parameterRadius ∧
      ‖(additiveAComplexBoundedCLM C w).2.2.1‖ < A.formal.fiberRadius / 4 := by
    intro q Q hqQ w hw
    have hroom := hqQ
    obtain ⟨hre, h3, -, -, -⟩ := hqQ
    have hthr : L.geometry.threshold < ‖q‖ := by
      have := le_max_right 1 L.geometry.threshold
      linarith [Complex.re_le_norm q]
    have hQpos : 0 < ‖Q‖ := by linarith [norm_nonneg q]
    have h4 : 4 * ‖q‖ < 2 * ‖Q‖ := by linarith [norm_nonneg q]
    obtain ⟨-, -, hlat, hwork, -⟩ :=
      outerEndpoint_arguments P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper q Q hroom w hw
    obtain ⟨-, -, hmem⟩ := outerArguments_analytic (κ := κ) P hc' hcc C
    have hr : 0 < r := by
      show 0 < additiveAChargeRadius (additiveASlowDenominator S)
      unfold additiveAChargeRadius; positivity
    have hζ : chargeArguments d q Q ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r) :=
      Metric.ball_subset_ball (by linarith) (hargs q Q hroom)
    obtain ⟨-, hX⟩ := hmem _ hζ w hw
    have hρ := A.formal.profileRadius_positive
    have hη := A.formal.parameterRadius_positive
    refine ⟨hthr, h4, hwork, ?_, ?_⟩
    · rw [hlat]
      exact ⟨by linarith [hX.1], by linarith [hX.2]⟩
    · have hbox := hw.1
      have hv := hbox.2.2.1
      have hcf : c' ≤ 1 / 2000 := hcc.trans (additiveAChargeCoreFraction_le _)
      have hm : min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤
          A.formal.fiberRadius := (min_le_left _ _).trans (min_le_right _ _)
      have hfib := A.formal.fiberRadius_positive
      have hm0 : 0 ≤ min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt :=
        le_min (le_min P.profileRadius_positive.le hfib.le) L.geometry.tilt_positive.le
      calc ‖(additiveAComplexBoundedCLM C w).2.2.1‖
          < 7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt) := hv
        _ ≤ 7 / 4 * (1 / 2000 * A.formal.fiberRadius) := by gcongr
        _ < A.formal.fiberRadius / 4 := by linarith
  -- the constant outer series `1`
  have hone : ∃ O : SlowChargeOuter r θ₀ α₀ room upper,
      SlowChargeOuterLink d s₀ O (fun _ _ _ _ => (1 : ℂ)) := by
    refine exists_slowChargeOuter_of_endpoint P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
      (fun j _ _ => if j = 0 then (1 : ℂ) else 0) le_rfl (fun j => analyticOnNhd_const)
      (fun j X v _ _ => ?_) (fun _ _ _ => (1 : ℂ))
      ⟨1, 1, one_pos, one_pos, fun q Q _ w _ J hJ _ => ?_⟩
    · split_ifs <;> simp [Nat.one_le_cast.mpr (Nat.factorial_pos j)]
    · have hsum : ∑ j ∈ Finset.range J, Complex.exp (-L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖)
            (inverseAction (q, (additiveAComplexBoundedCLM C w).1, Q))) ^ j *
          (if j = 0 then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (fun h => absurd
          (Finset.mem_range.mpr (by omega)) h)]
        simp
      rw [hsum, sub_self, norm_zero]
      positivity
  -- powers of an outer quantity
  have hpow : ∀ g : ℂ → ℂ → AdditiveABoundedPoint S → ℂ,
      (∃ O : SlowChargeOuter r θ₀ α₀ room upper,
        SlowChargeOuterLink d s₀ O (fun _ q Q w => g q Q (additiveAComplexBoundedCLM C w))) →
      ∀ m : ℕ, ∃ O : SlowChargeOuter r θ₀ α₀ room upper,
        SlowChargeOuterLink d s₀ O (fun _ q Q w => g q Q (additiveAComplexBoundedCLM C w) ^ m) := by
    intro g hg m
    induction m with
    | zero => simpa only [pow_zero] using hone
    | succ m ih =>
      obtain ⟨O₁, h₁⟩ := ih
      obtain ⟨O₂, h₂⟩ := hg
      obtain ⟨O, hO⟩ := SlowChargeOuter.exists_mul_link hargs h₁ h₂
      exact ⟨O, by simpa only [pow_succ] using hO⟩
  -- a single lateral entry at the outer endpoint
  have hentry : ∀ e : AdditiveASlowEntry, ∃ O : SlowChargeOuter r θ₀ α₀ room upper,
      SlowChargeOuterLink d s₀ O (fun _ q Q w => L.entry e upper ‖q‖ (2 * ‖Q‖)
        (passagePoint S (q, Q, additiveAComplexBoundedCLM C w)
          (inverseAction (q, (additiveAComplexBoundedCLM C w).1, Q)))) := by
    intro e
    obtain ⟨K₀, c₀, hK₀, hc₀, hrem⟩ := A.formal.lateral_remainder e 0
    refine exists_slowChargeOuter_of_endpoint P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
      (fun j X _ => A.formal.coefficient e j X)
      (le_max_left 1 (A.formal.constant 1 (fun _ => e)))
      (fun j => AnalyticOnNhd.comp (A.formal.analytic e j) analyticOnNhd_fst
        (fun p hp => hp.1))
      (fun j X v hX _ => ?_)
      (fun q Q y => L.entry e upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y)
        (inverseAction (q, y.1, Q)))) ⟨K₀, c₀, hK₀, hc₀, fun q Q hqQ w hw J hJ hJc => ?_⟩
    · have h := A.formal.gevrey 1 (fun _ => e) 0 j X hX.1 hX.2
      refine h.trans ?_
      gcongr
      · exact (A.formal.constant_positive 1 _).le
      · exact le_max_right _ _
    · obtain ⟨hthr, h4, hwork, -, -⟩ := hpoint q Q hqQ w hw
      have h := hrem upper ‖q‖ (2 * ‖Q‖) _ [] J hthr h4 (le_refl _) hJ hJc hwork
      simp only [complexProfileJet, radialJetWeight, List.map_nil, List.sum_nil, Rat.cast_zero,
        zero_sub] at h
      rw [Real.rpow_eq_pow, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast] at h
      simp only [Prod.mk.eta, additiveASlowPartial] at h
      exact h
  unfold slowChargeOuterEndpoint
  by_cases hs : S.sign = -1
  · simp only [hs, ite_true]
    rcases n with _ | _ | m
    · simpa only [L.zero_coefficient, AdditiveALateralLinearization.entry] using hentry .graph
    · simpa only [L.linear_coefficient] using hone
    · simpa only [AdditiveALateralLinearization.entry] using hentry (.fiber (m + 2) (by omega))
  · simp only [hs, ite_false]
    obtain ⟨V, G, hG, hVan, hVbd, -, K₀, c₀, hK₀, hc₀, hrem⟩ := exists_fiberInverse_formal L A
    refine hpow (fun q Q y => L.inverse upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y)
      (inverseAction (q, y.1, Q))) y.2.2.1) ?_ n
    refine exists_slowChargeOuter_of_endpoint P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper V hG hVan hVbd
      (fun q Q y => L.inverse upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y)
        (inverseAction (q, y.1, Q))) y.2.2.1) ⟨K₀, c₀, hK₀, hc₀, fun q Q hqQ w hw J hJ hJc => ?_⟩
    obtain ⟨hthr, h4, hwork, hX, hv⟩ := hpoint q Q hqQ w hw
    exact hrem upper ‖q‖ (2 * ‖Q‖) _ _ J hthr h4 hJ hJc hwork hX hv

end Hilbert16.AdditiveA
