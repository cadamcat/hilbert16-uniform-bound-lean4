import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerPointMem
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The formal arguments at the inner point -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- For a nonnegative slow exponent, the power `d e_j` of the profile ratio is the real number `d · e_j`. -/
private lemma innerFormalPositivePower_cast (S : AdditiveASpec) (j : Fin S.slow.count)
    (hj : 0 ≤ S.slow.exponent j) :
    ((innerPositivePower S j : ℕ) : ℝ) =
      (additiveASlowDenominator S : ℝ) * ((S.slow.exponent j : ℚ) : ℝ) := by
  obtain ⟨k, hk⟩ := additiveASlowDenominator_dvd S j
  have hkey : S.slow.exponent j * (additiveASlowDenominator S : ℚ) =
      ((((S.slow.exponent j).num * (k : ℤ)) : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hnn : 0 ≤ (S.slow.exponent j).num * (k : ℤ) :=
    mul_nonneg (Rat.num_nonneg.2 hj) (by positivity)
  have hN : ((innerPositivePower S j : ℕ) : ℤ) = (S.slow.exponent j).num * (k : ℤ) := by
    unfold innerPositivePower
    rw [hkey, Rat.num_intCast, Int.toNat_of_nonneg hnn]
  have hQ : ((innerPositivePower S j : ℕ) : ℚ) =
      S.slow.exponent j * (additiveASlowDenominator S : ℚ) := by
    rw [hkey]
    exact_mod_cast hN
  have hR := congrArg (fun q : ℚ => (q : ℝ)) hQ
  push_cast at hR
  linarith

/-- Every slow exponent is bounded by the natural bound of the room data. -/
private lemma innerFormalExponent_abs_le (S : AdditiveASpec) (j : Fin S.slow.count) :
    |((S.slow.exponent j : ℚ) : ℝ)| ≤ (additiveARoomExponentBound (additiveARoomData S) : ℝ) := by
  have h1 : ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤ additiveARoomExponentBound (additiveARoomData S) :=
    Finset.single_le_sum (f := fun j : Fin S.slow.count => ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact (Nat.le_ceil _).trans (by exact_mod_cast h1)

/-- The formal arguments at the inner point lie in the formal room for `‖z‖ < 8 r` and are analytic there.
Proof sketch: see `innerPoint_working` (room by the core fraction; analyticity: polynomial in `z`, continuous linear in `w`). -/
theorem innerFormalArguments_room {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => innerFormalArguments S p.1 (additiveAComplexBoundedCLM C p.2))
        (Metric.ball 0 (8 * r) ×ˢ room) ∧
      ∀ (z : ℂ) (w : ComplexSpace a), ‖z‖ < 8 * r → w ∈ room →
        innerFormalArguments S z (additiveAComplexBoundedCLM C w) ∈ formalSlowRoom S (A.formal.profileRadius / 4) (A.formal.parameterRadius / 4) := by
  intro d r room
  simp only [d, r, room, additiveAChargeRoom, Set.mem_setOf_eq]
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = additiveARoomExponentBound (additiveARoomData S) := ⟨_, rfl⟩
  have hdD : additiveARoomDenominator (additiveARoomData S) = additiveASlowDenominator S := rfl
  have hF : additiveAChargeFraction (additiveARoomData S) ≤ 1 / 2000 := by
    unfold additiveAChargeFraction passageFraction
    exact min_le_left _ _
  have hr8 : (1 : ℝ) ≤ 8 * additiveAChargeRadius (additiveASlowDenominator S) := by
    unfold additiveAChargeRadius
    have : (0 : ℝ) ≤ (additiveASlowDenominator S : ℝ) := Nat.cast_nonneg _
    linarith
  have hX1 : (1 : ℝ) ≤ (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^
      (additiveASlowDenominator S * (1 + E)) := one_le_pow₀ hr8
  have hXpos : (0 : ℝ) < (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^
      (additiveASlowDenominator S * (1 + E)) := by linarith
  have hcX : c' * (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^
      (additiveASlowDenominator S * (1 + E)) ≤ 1 / 2000 := by
    have h := hcc
    unfold additiveAChargeCoreFraction at h
    rw [hdD, ← hE] at h
    exact ((le_div_iff₀ hXpos).1 h).trans hF
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^
      (additiveASlowDenominator S * (1 + E)) := ⟨_, rfl⟩
  rw [← hX] at hX1 hXpos hcX
  have hc1 : c' ≤ 1 / 2000 := (le_mul_of_one_le_right hc'.le hX1).trans hcX
  have hP := P.profileRadius_positive
  have hPin := P.profile_inside
  have hQ := P.parameterRadius_positive
  have hQin := P.parameter_inside
  have hB : 0 < A.formal.profileRadius := by linarith
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ℝ,
      Rr = 7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt) :=
    ⟨_, rfl⟩
  obtain ⟨Rq, hRq⟩ : ∃ Rq : ℝ, Rq = 7 / 4 * (c' * P.parameterRadius) := ⟨_, rfl⟩
  have hkey : Rr * X ≤ P.profileRadius := by
    have hm : min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤ P.profileRadius :=
      (min_le_left _ _).trans (min_le_left _ _)
    have h1 : Rr ≤ 7 / 4 * (c' * P.profileRadius) := by
      rw [hRr]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hc'.le) (by norm_num)
    have h2 : Rr * X ≤ 7 / 4 * (c' * P.profileRadius) * X :=
      mul_le_mul_of_nonneg_right h1 hXpos.le
    have h3 : 7 / 4 * (c' * P.profileRadius) * X = 7 / 4 * P.profileRadius * (c' * X) := by ring
    have h4 : 7 / 4 * P.profileRadius * (c' * X) ≤ 7 / 4 * P.profileRadius * (1 / 2000) :=
      mul_le_mul_of_nonneg_left hcX (by linarith)
    linarith
  have hRq_le : Rq ≤ P.parameterRadius := by
    have h := mul_le_mul_of_nonneg_right hc1 hQ.le
    rw [hRq]
    linarith
  have hzN : ∀ z : ℂ, ‖z‖ < 8 * additiveAChargeRadius (additiveASlowDenominator S) →
      ∀ j : Fin S.slow.count, 0 ≤ S.slow.exponent j → ‖z‖ ^ innerPositivePower S j ≤ X := by
    intro z hz j hj
    have hcast := innerFormalPositivePower_cast S j hj
    have hEj : |((S.slow.exponent j : ℚ) : ℝ)| ≤ (E : ℝ) := by
      rw [hE]
      exact innerFormalExponent_abs_le S j
    have hNle : innerPositivePower S j ≤ additiveASlowDenominator S * (1 + E) := by
      have hreal : ((innerPositivePower S j : ℕ) : ℝ) ≤
          ((additiveASlowDenominator S * (1 + E) : ℕ) : ℝ) := by
        rw [hcast]
        push_cast
        have hd : (0 : ℝ) ≤ (additiveASlowDenominator S : ℝ) := Nat.cast_nonneg _
        have he : ((S.slow.exponent j : ℚ) : ℝ) ≤ 1 + (E : ℝ) := by
          linarith [le_abs_self ((S.slow.exponent j : ℚ) : ℝ)]
        exact mul_le_mul_of_nonneg_left he hd
      exact_mod_cast hreal
    rw [hX]
    exact (pow_le_pow_left₀ (norm_nonneg z) hz.le _).trans (pow_le_pow_right₀ hr8 hNle)
  refine ⟨?_, ?_⟩
  · -- Analyticity on the whole space, hence on the domain.
    have hlin : ∀ ℓ : AdditiveABoundedPoint S →L[ℂ] ℂ,
        AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => ℓ (additiveAComplexBoundedCLM C p.2))
          Set.univ := by
      intro ℓ
      exact (ℓ.comp ((additiveAComplexBoundedCLM C).comp
        (ContinuousLinearMap.snd ℂ ℂ (ComplexSpace a)))).analyticOnNhd Set.univ
    have hcomp : ∀ i : Fin (S.slow.count + 1 + S.ordinaryDimension),
        AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a =>
          innerFormalArguments S p.1 (additiveAComplexBoundedCLM C p.2) i) Set.univ := by
      intro i
      induction i using Fin.addCases with
      | left k =>
        induction k using Fin.addCases with
        | left j =>
          simp only [innerFormalArguments, Fin.append_left]
          have hχ := hlin ((ContinuousLinearMap.proj j : ComplexSpace S.slow.count →L[ℂ] ℂ).comp
            ((ContinuousLinearMap.fst ℂ (ComplexSpace S.slow.count)
              (ℂ × ComplexSpace S.ordinaryDimension)).comp
              (ContinuousLinearMap.snd ℂ ℂ
                (ComplexSpace S.slow.count × (ℂ × ComplexSpace S.ordinaryDimension)))))
          have hite : AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a =>
              (if S.slow.exponent j < 0 then (1 : ℂ) else p.1 ^ innerPositivePower S j)) Set.univ := by
            by_cases hneg : S.slow.exponent j < 0
            · simp only [if_pos hneg]
              exact analyticOnNhd_const
            · simp only [if_neg hneg]
              exact analyticOnNhd_fst.pow _
          exact hχ.mul hite
        | right l =>
          simp only [innerFormalArguments, Fin.append_left, Fin.append_right]
          exact hlin (ContinuousLinearMap.fst ℂ ℂ
            (ComplexSpace S.slow.count × (ℂ × ComplexSpace S.ordinaryDimension)))
      | right l =>
        simp only [innerFormalArguments, Fin.append_right]
        exact hlin ((ContinuousLinearMap.proj l : ComplexSpace S.ordinaryDimension →L[ℂ] ℂ).comp
          ((ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
            ((ContinuousLinearMap.snd ℂ (ComplexSpace S.slow.count)
                (ℂ × ComplexSpace S.ordinaryDimension)).comp
              (ContinuousLinearMap.snd ℂ ℂ
                (ComplexSpace S.slow.count × (ℂ × ComplexSpace S.ordinaryDimension))))))
    exact (AnalyticOnNhd.pi hcomp).mono (Set.subset_univ _)
  · intro z w hz hw
    obtain ⟨hbox, -⟩ := hw
    simp only [additiveABoundedBox, Set.mem_setOf_eq] at hbox
    obtain ⟨hδ, hχ, -, hη⟩ := hbox
    rw [← hRr] at hδ hχ
    rw [← hRq] at hη
    generalize additiveAComplexBoundedCLM C w = y at hδ hχ hη ⊢
    have hRr0 : 0 ≤ Rr := le_of_lt ((norm_nonneg _).trans_lt hδ)
    have hRX : Rr ≤ Rr * X := le_mul_of_one_le_right hRr0 hX1
    simp only [formalSlowRoom, Set.mem_setOf_eq]
    rw [show (4 : ℝ) * (A.formal.profileRadius / 4) = A.formal.profileRadius by ring,
      show (4 : ℝ) * (A.formal.parameterRadius / 4) = A.formal.parameterRadius by ring]
    refine ⟨?_, ?_⟩
    · rw [pi_norm_lt_iff hB]
      intro k
      induction k using Fin.addCases with
      | left j =>
        simp only [innerFormalArguments, Fin.append_left]
        by_cases hneg : S.slow.exponent j < 0
        · rw [if_pos hneg, mul_one]
          have h1 : ‖y.2.1 j‖ ≤ Rr := (norm_le_pi_norm y.2.1 j).trans hχ.le
          linarith
        · rw [if_neg hneg, norm_mul, norm_pow]
          have hnn : 0 ≤ S.slow.exponent j := not_lt.1 hneg
          have h1 : ‖y.2.1 j‖ * ‖z‖ ^ innerPositivePower S j ≤ ‖y.2.1 j‖ * X :=
            mul_le_mul_of_nonneg_left (hzN z hz j hnn) (norm_nonneg _)
          have h2 : ‖y.2.1 j‖ * X ≤ Rr * X :=
            mul_le_mul_of_nonneg_right ((norm_le_pi_norm y.2.1 j).trans hχ.le) hXpos.le
          linarith
      | right l =>
        simp only [innerFormalArguments, Fin.append_left, Fin.append_right]
        linarith
    · have hfun : (fun i : Fin S.ordinaryDimension =>
          innerFormalArguments S z y (Fin.natAdd (S.slow.count + 1) i)) = y.2.2.2 := by
        funext i
        simp [innerFormalArguments]
      rw [hfun]
      linarith

end Hilbert16.AdditiveA
