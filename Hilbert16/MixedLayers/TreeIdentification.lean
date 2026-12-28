import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Carleman
import Hilbert16.MixedLayers.CarlemanBasic
import Hilbert16.MixedLayers.ForestCosts
import Hilbert16.MixedLayers.ForestSplit
import Hilbert16.MixedLayers.ForestSystem
import Hilbert16.MixedLayers.Forests
import Hilbert16.MixedLayers.Pending.CarlemanMajorant
import Hilbert16.MixedLayers.Pending.EventCoeffSumUniform
import Hilbert16.MixedLayers.Pending.EventRateBound
import Hilbert16.MixedLayers.Pending.FieldComplex
import Hilbert16.MixedLayers.Pending.FieldExpansionUniform
import Hilbert16.MixedLayers.Pending.ProfileIntegral
import Hilbert16.MixedLayers.Pending.ProfileMonomial
import Hilbert16.MixedLayers.Pending.ProfileNorm
import Hilbert16.MixedLayers.Pending.SolutionDeviation
import Hilbert16.MixedLayers.RoomPos
/-!
# Identification of the ordered-tree sum with the actual output

Along the actual solution the scalar state, measured from the expansion
state, satisfies `y' = -ω y + ∑ rate_e y ^ arity_e` with the field Taylor
coefficients, by the expansion of the field on small rooms. Every event has a
fast factor, so the weighted rates are integrably small, and the actual
deviation is small. The forest values then sum to `y` (Carleman uniqueness);
the forests with one root slot are the free input leaf and the ordered trees.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

theorem norm_complexify_real {n : ℕ} (x : Space n) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify x) j

/-- The ordered-tree sum, when it converges, is the actual kernel output minus
its exact homogeneous free term: Picard expansion of the integral equation in
the field Taylor coefficients, chronological ordering of the events, and
identification with the actual solution by uniqueness.
The rooms are bounded below by a positive function of the room data.
Source: `08-mixed.tex:306–325,1491–1508`. -/
theorem exists_mixedTree_identification : ∃ κ : MixedRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ S : MixedSpec, ∃ amplitude₁ inputRadius₁ parameterRadius₁ : ℝ,
      κ (mixedRoomData S) ≤ amplitude₁ ∧ κ (mixedRoomData S) ≤ inputRadius₁ ∧
      κ (mixedRoomData S) ≤ parameterRadius₁ ∧
      0 < amplitude₁ ∧ 16 * amplitude₁ < S.profileRadius ∧
      0 < inputRadius₁ ∧ 16 * inputRadius₁ < S.stateRadius ∧
      0 < parameterRadius₁ ∧ 16 * parameterRadius₁ < S.parameterRadius ∧
      ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
        C.amplitude ≤ amplitude₁ → C.inputRadius ≤ inputRadius₁ →
        C.parameterSlack ≤ parameterRadius₁ → ∀ x ∈ K.domain,
        let (L, W, _, _, _, _) := C.layout x
        Summable (fun T : OrderedMixedTree S => T.term (L : ℂ) (W : ℂ) (mixedKernelPoint C x)) →
          ∑' T : OrderedMixedTree S, T.term (L : ℂ) (W : ℂ) (mixedKernelPoint C x) =
            (K.transfer x : ℂ) - mixedFreeOutput S (W : ℂ) (mixedKernelPoint C x) := by
  obtain ⟨A₀f, ρ'f, K₀f, hpos₀, hcoefU⟩ := exists_mixedEventCoefficient_sum_uniform
  obtain ⟨A₁f, ρ₁f, hpos₁, hexpU⟩ := exists_mixedField_expansion_uniform
  let ρf : MixedRoomData → ℝ := fun D => min (ρ'f D / 2) (ρ₁f D / 2)
  let K₂f : MixedRoomData → ℝ := fun D => 4 * D.fieldBound / (D.fastLower * D.profileRadius)
  let Af : MixedRoomData → ℝ := fun D => min (min (A₀f D) (A₁f D))
    (min (min (ρf D * D.fastLower / (8 * (K₀f D + 1)))
      (ρ'f D * D.fastLower / (16 * Real.exp 1 * (K₀f D + 1))))
        (min (ρf D / (2 * (K₂f D + 1))) (D.profileRadius / 32)))
  let If : MixedRoomData → ℝ := fun D => min (ρf D / 2) (D.stateRadius / 32)
  let Pf : MixedRoomData → ℝ := fun D => D.parameterRadius / 32
  refine ⟨fun D => roomPos (min (min (Af D) (If D)) (Pf D)), fun D => roomPos_pos _,
    fun S => ?_⟩
  obtain ⟨hA₀, hρ', hK₀⟩ := hpos₀ (mixedRoomData S)
  obtain ⟨hA₁, hρ₁⟩ := hpos₁ (mixedRoomData S)
  have hcoef := hcoefU S
  have hexp := hexpU S
  set A₀ := A₀f (mixedRoomData S) with hA₀def
  set ρ' := ρ'f (mixedRoomData S) with hρ'def
  set K₀ := K₀f (mixedRoomData S) with hK₀def
  set A₁ := A₁f (mixedRoomData S) with hA₁def
  set ρ₁ := ρ₁f (mixedRoomData S) with hρ₁def
  have hR := S.profileRadius_positive
  have hrs := S.stateRadius_positive
  have hpR := S.parameterRadius_positive
  have hf := S.fastLower_positive
  have hB := S.field.bound_positive
  have he1 := Real.exp_pos 1
  set K₂ := 4 * S.field.bound / (S.fastLower * S.profileRadius) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  set ρ := min (ρ' / 2) (ρ₁ / 2) with hρ_def
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρρ' : ρ < ρ' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρρ₁ : ρ < ρ₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set A := min (min A₀ A₁) (min (min (ρ * S.fastLower / (8 * (K₀ + 1)))
    (ρ' * S.fastLower / (16 * Real.exp 1 * (K₀ + 1))))
      (min (ρ / (2 * (K₂ + 1))) (S.profileRadius / 32))) with hA_def
  have hA : 0 < A := by
    simp only [hA_def, lt_min_iff]
    refine ⟨⟨hA₀, hA₁⟩, ⟨⟨by positivity, by positivity⟩, by positivity, by positivity⟩⟩
  have hAA₀ : A ≤ A₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hAA₁ : A ≤ A₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hA1 : A ≤ ρ * S.fastLower / (8 * (K₀ + 1)) :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hA2 : A ≤ ρ' * S.fastLower / (16 * Real.exp 1 * (K₀ + 1)) :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hA3 : A ≤ ρ / (2 * (K₂ + 1)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hA4 : A ≤ S.profileRadius / 32 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  set I := min (ρ / 2) (S.stateRadius / 32) with hI_def
  have hI : 0 < I := lt_min (by linarith) (by linarith)
  have hIρ : I ≤ ρ / 2 := min_le_left _ _
  have hI32 : I ≤ S.stateRadius / 32 := min_le_right _ _
  set P := S.parameterRadius / 32 with hP_def
  have hP : 0 < P := by positivity
  have hκS : roomPos (min (min (Af (mixedRoomData S)) (If (mixedRoomData S)))
      (Pf (mixedRoomData S))) = min (min A I) P := by
    show roomPos (min (min A I) P) = min (min A I) P
    exact roomPos_of_pos (lt_min (lt_min hA hI) hP)
  refine ⟨A, I, P, ?_, ?_, ?_, hA, by linarith, hI, by linarith, hP, by linarith, ?_⟩
  · show roomPos _ ≤ A
    rw [hκS]; exact (min_le_left _ _).trans (min_le_left _ _)
  · show roomPos _ ≤ I
    rw [hκS]; exact (min_le_left _ _).trans (min_le_right _ _)
  · show roomPos _ ≤ P
    rw [hκS]; exact min_le_right _ _
  intro n K C hCA hCI hCP x hx
  have hadm := (C.admitted x).mp hx
  have hadm' : 0 < (C.layout x).1 ∧ 0 < (C.layout x).2.1 ∧
      (S.damped = false → (C.layout x).2.1 / (C.layout x).1 < C.maxSlope) ∧
      (∀ j, 0 < S.left.rate ((C.layout x).2.1 / (C.layout x).1) j) ∧
      (∀ j, 0 < S.right.rate ((C.layout x).2.1 / (C.layout x).1) j) ∧
      (∀ j ∈ S.left.fast, S.fastLower / 2 < S.left.rate ((C.layout x).2.1 / (C.layout x).1) j) ∧
      (∀ j ∈ S.right.fast, S.fastLower / 2 < S.right.rate ((C.layout x).2.1 / (C.layout x).1) j) ∧
      ‖(C.layout x).2.2.1‖ < C.amplitude ∧ ‖(C.layout x).2.2.2.1‖ < C.amplitude ∧
      |(C.layout x).2.2.2.2.1 - S.stateCenter| < C.inputRadius ∧
      ‖(C.layout x).2.2.2.2.2 - S.parameterCenter‖ < C.parameterSlack := hadm
  rcases hlay : C.layout x with ⟨L, W, e, d, z, η⟩
  rw [hlay] at hadm'
  simp only at hadm'
  obtain ⟨hL, hW, -, hrl, hrr, hfl', hfr', he, hd, hz, hη⟩ := hadm'
  simp only [hlay]
  intro _
  -- the coefficient point
  set pt := mixedKernelPoint C x with hpt_def
  have hpt : pt = (complexify e, complexify d, (z : ℂ), complexify η) := by
    simp only [hpt_def, mixedKernelPoint, hlay]
  set amp := C.amplitude with hamp
  have hamp0 : 0 ≤ amp := C.amplitude_positive.le
  have hampA : amp ≤ A := hCA
  have hbox : pt ∈ mixedCoefficientBox S S.profileRadius (S.stateRadius / 4)
      (S.parameterRadius / 4) := by
    rw [hpt]
    simp only [mixedCoefficientBox, Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [norm_complexify_real]; linarith
    · rw [norm_complexify_real]; linarith
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith
    · have : complexify η - complexify S.parameterCenter = complexify (η - S.parameterCenter) := by
        funext j; simp [complexify]
      rw [this, norm_complexify_real]; linarith
  have hpt1 : ‖pt.1‖ ≤ amp := by rw [hpt]; simp only; rw [norm_complexify_real]; exact he.le
  have hpt2 : ‖pt.2.1‖ ≤ amp := by rw [hpt]; simp only; rw [norm_complexify_real]; exact hd.le
  -- the forest values and the integrated rate bound
  set V := mixedForestValues S hL hW.le pt with hV
  set ψ : ℝ → ℝ := fun s => Real.exp (-(S.fastLower / 2 * L * s)) +
    Real.exp (-(S.fastLower / 2 * L * (1 - s))) with hψ
  set ℓ : ℝ → ℝ := fun s => K₀ * amp * (L * ψ s) with hℓ_def
  have hℓc : ContinuousOn ℓ (Icc 0 1) := by
    apply Continuous.continuousOn
    simp only [hℓ_def, hψ]
    fun_prop
  have hψ0 : ∀ s, 0 ≤ ψ s := fun s => by positivity
  obtain ⟨hcs, hct⟩ := hcoef pt hbox amp hamp0 (hampA.trans hAA₀)
  have hq : RateBound Prod.snd V.rate ℓ ρ' := by
    intro s hs
    have hpt' : ∀ p : MixedEventLabel S, ‖V.rate p s‖ * ρ' ^ p.2 ≤
        (L * ψ s) * (‖mixedEventCoefficient S p.1.1 p.2 pt‖ * amp ^ additiveFastDegree p.1.1 *
          ρ' ^ p.2) := by
      intro p
      have h1 := norm_mixedEventRate_le S hL hrl hrr hfl' hfr' pt hpt1 hpt2 p hs
      calc ‖V.rate p s‖ * ρ' ^ p.2 ≤ (L * (‖mixedEventCoefficient S p.1.1 p.2 pt‖ *
            amp ^ additiveFastDegree p.1.1) * ψ s) * ρ' ^ p.2 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    have hsum : Summable (fun p : MixedEventLabel S => ‖V.rate p s‖ * ρ' ^ p.2) :=
      Summable.of_nonneg_of_le (fun p => by positivity) hpt' (hcs.mul_left _)
    refine ⟨hsum, ?_⟩
    calc ∑' p, ‖V.rate p s‖ * ρ' ^ p.2 ≤ ∑' p : MixedEventLabel S, (L * ψ s) *
          (‖mixedEventCoefficient S p.1.1 p.2 pt‖ * amp ^ additiveFastDegree p.1.1 * ρ' ^ p.2) :=
          Summable.tsum_le_tsum hpt' hsum (hcs.mul_left _)
      _ = (L * ψ s) * ∑' p : MixedEventLabel S,
          (‖mixedEventCoefficient S p.1.1 p.2 pt‖ * amp ^ additiveFastDegree p.1.1 * ρ' ^ p.2) :=
          tsum_mul_left
      _ ≤ (L * ψ s) * (K₀ * amp) := mul_le_mul_of_nonneg_left hct (by have := hψ0 s; positivity)
      _ = ℓ s := by simp only [hℓ_def]; ring
  have hint : ∫ s in (0 : ℝ)..1, ℓ s ≤ 4 * (K₀ + 1) * amp / S.fastLower := by
    have h2 := integral_fastProfiles_le (c := S.fastLower / 2) (by positivity) hL
    have hc : ∫ s in (0 : ℝ)..1, ℓ s = K₀ * amp * ∫ s in (0 : ℝ)..1, L * ψ s :=
      intervalIntegral.integral_const_mul _ _
    rw [hc]
    have h2' : ∫ s in (0 : ℝ)..1, L * ψ s ≤ 4 / S.fastLower := by
      simp only [hψ]; convert h2 using 1; field_simp; norm_num
    calc K₀ * amp * ∫ s in (0 : ℝ)..1, L * ψ s ≤ K₀ * amp * (4 / S.fastLower) :=
          mul_le_mul_of_nonneg_left h2' (by positivity)
      _ ≤ (K₀ + 1) * amp * (4 / S.fastLower) := by gcongr; linarith
      _ = 4 * (K₀ + 1) * amp / S.fastLower := by ring
  have hk : 0 < K₀ + 1 := by linarith
  have hint1 : 4 * (K₀ + 1) * amp / S.fastLower ≤ ρ / 2 := by
    have := hampA.trans hA1
    calc 4 * (K₀ + 1) * amp / S.fastLower ≤
          4 * (K₀ + 1) * (ρ * S.fastLower / (8 * (K₀ + 1))) / S.fastLower := by gcongr
      _ = ρ / 2 := by field_simp; ring
  have hint2 : Real.exp 1 * (4 * (K₀ + 1) * amp / S.fastLower) ≤ ρ' / 4 := by
    have := hampA.trans hA2
    calc Real.exp 1 * (4 * (K₀ + 1) * amp / S.fastLower) ≤ Real.exp 1 * (4 * (K₀ + 1) *
          (ρ' * S.fastLower / (16 * Real.exp 1 * (K₀ + 1))) / S.fastLower) := by gcongr
      _ = ρ' / 4 := by field_simp; ring
  -- the start and the actual deviation
  have hdc : S.damped = true → S.stateCenter = 0 := S.damped_center
  have hzI : S.damped = true → |z| < ρ / 2 := by
    intro h
    have := hdc h
    rw [this, sub_zero] at hz
    linarith
  have hstart : ‖V.start‖ ≤ (if S.damped then |z| else 0) := by
    simp only [hV, mixedForestValues]
    split_ifs with h
    · rw [hpt]; simp
    · simp
  have hstart' : ‖V.start‖ ≤ ρ / 2 := by
    refine hstart.trans ?_
    split_ifs with h
    · exact (hzI h).le
    · linarith
  have hsmall : ‖V.start‖ + ∫ s in (0 : ℝ)..1, ℓ s ≤ ρ := by linarith
  have hsmall' : Real.exp 1 * ∫ s in (0 : ℝ)..1, ℓ s < ρ' - ρ := by
    have : Real.exp 1 * ∫ s in (0 : ℝ)..1, ℓ s ≤ Real.exp 1 * (4 * (K₀ + 1) * amp / S.fastLower) :=
      mul_le_mul_of_nonneg_left hint he1.le
    have hρ2 : ρ ≤ ρ' / 2 := min_le_left _ _
    linarith
  set σ : ℂ := if S.damped then 0 else (z : ℂ) with hσ
  set y : ℝ → ℂ := fun t => (K.solution x t : ℂ) - σ with hy
  have hsol0 : K.solution x 0 = z := by
    rw [K.solution_initial x hx]
    have := C.input_identity x hx
    simp only [hlay] at this
    exact this
  have hy0 : y 0 = V.start := by
    simp only [hy, hsol0, hσ, hV, mixedForestValues, hpt]
    split_ifs <;> simp
  have hyb : ∀ t ∈ Icc (0 : ℝ) 1, ‖y t‖ ≤ ρ := by
    intro t ht
    have h := mixedSolution_deviation_le S C hx hlay ht
    have hK : 4 * S.field.bound * C.amplitude / (S.fastLower * S.profileRadius) = K₂ * amp := by
      rw [hK₂, hamp]; ring
    rw [hK] at h
    have hKa : K₂ * amp ≤ ρ / 2 := by
      have := hampA.trans hA3
      calc K₂ * amp ≤ K₂ * (ρ / (2 * (K₂ + 1))) := by gcongr
        _ = ρ / 2 * (K₂ / (K₂ + 1)) := by field_simp
        _ ≤ ρ / 2 * 1 := by
          gcongr; exact (div_le_one (by positivity)).mpr (by linarith)
        _ = ρ / 2 := mul_one _
    have hz' : (if S.damped then |z| else 0) ≤ ρ / 2 := by
      split_ifs with hd'
      · exact (hzI hd').le
      · linarith
    simp only [hy, hσ]
    linarith
  -- the expanded equation along the actual solution
  have hser : ∀ t ∈ Icc (0 : ℝ) 1, HasSum (fun p : MixedEventLabel S => V.rate p t * y t ^ p.2)
      ((K.field (x, t, K.solution x t) : ℂ) + (V.damping : ℂ) * y t) := by
    intro t ht
    have hEt := norm_complexify_mixedProfiles_le S.left hL hrl ht.1 e
    have hHt := norm_complexify_mixedProfiles_le S.right (t := 1 - t) hL hrr (by linarith [ht.2]) d
    have hE' : ‖complexify (mixedProfiles S.left L W t e)‖ < A₁ := by linarith
    have hH' : ‖complexify (mixedProfiles S.right L W (1 - t) d)‖ < A₁ := by linarith
    have hw : ‖y t‖ < ρ₁ := lt_of_le_of_lt (hyb t ht) hρρ₁
    have h := (hexp pt hbox _ _ (y t) hE' hH' hw).mul_left (L : ℂ)
    have hstate : (if S.damped then 0 else pt.2.2.1) + y t = (K.solution x t : ℂ) := by
      rw [hpt]; simp only [hy, hσ]; split_ifs <;> ring
    rw [hstate, hpt] at h
    simp only at h
    rw [mixedKernel_field_complex S C hx hlay ht]
    have hterm : ∀ p : MixedEventLabel S, (L : ℂ) * (mixedEventCoefficient S p.1.1 p.2 pt *
        fastMonomial (Fin.append (complexify (mixedProfiles S.left L W t e))
          (complexify (mixedProfiles S.right L W (1 - t) d))) p.1.1 * y t ^ p.2) =
        V.rate p t * y t ^ p.2 := by
      intro p
      rw [fastMonomial_mixedProfiles S hL.ne' W t e d p.1.1]
      simp only [hV, mixedForestValues, mixedEventRate, hpt]
      ring
    rw [hpt] at hterm
    rw [funext hterm] at h
    convert h using 1
    simp only [hV, mixedForestValues, hy, hσ]
    split_ifs <;> push_cast <;> ring
  have hyd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt y (-(V.damping : ℂ) * y t + ∑' p, V.rate p t * y t ^ p.2) t := by
    intro t ht
    rw [(hser t ht).tsum_eq]
    have h := ((K.solution_derivative x hx t ht).ofReal_comp).sub_const σ
    convert h using 1
    ring
  have hucont : ContinuousOn (K.solution x) (Icc 0 1) := fun t ht =>
    (K.solution_derivative x hx t ht).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun t => ∑' p, V.rate p t * y t ^ p.2) (Icc 0 1) := by
    have hF : ContinuousOn (fun t => K.field (x, t, K.solution x t)) (Icc 0 1) :=
      K.field_analytic.continuousOn.comp
        (continuousOn_const.prodMk (continuousOn_id.prodMk hucont))
        (fun t ht => K.solution_room x hx t ht)
    have hD : ContinuousOn (fun t => ((K.field (x, t, K.solution x t) : ℝ) : ℂ) +
        (V.damping : ℂ) * y t) (Icc 0 1) := by
      apply ContinuousOn.add (Complex.continuous_ofReal.comp_continuousOn hF)
      apply ContinuousOn.mul continuousOn_const
      exact (Complex.continuous_ofReal.comp_continuousOn hucont).sub continuousOn_const
    exact hD.congr (fun t ht => (hser t ht).tsum_eq)
  have key := V.sum_one_eq hℓc hρ hρρ' hq hsmall hsmall' y hy0 hyb hyd hcont 1
    ⟨zero_le_one, le_rfl⟩
  have hq0 := hq.mono hρ.le hρρ'.le
  have hsumm : Summable (fun F : MixedForests S 1 => F.2.value L W pt 1) :=
    ((V.norm_sum_le hℓc hρ hq0 hsmall 1 1 ⟨zero_le_one, le_rfl⟩).1).of_norm
  have h1 := mixedForest_sum_one hL pt hsumm
  have hV1 : V.sum 1 1 = ∑' F : MixedForests S 1, F.2.value L W pt 1 := rfl
  rw [hV1, h1] at key
  have htr : (K.transfer x : ℂ) = (K.solution x 1 : ℂ) := by rw [K.transfer_identity x hx]
  rw [htr]
  simp only [hy, hσ] at key
  unfold mixedFreeOutput
  rw [hpt] at key ⊢
  simp only at key ⊢
  split_ifs at key ⊢ with hdd
  · linear_combination key
  · linear_combination key

end Hilbert16.MixedLayers
