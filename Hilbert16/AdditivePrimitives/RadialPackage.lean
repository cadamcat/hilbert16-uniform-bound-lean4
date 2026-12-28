import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.AdditivePrimitives.RadialBounds
import Hilbert16.AdditivePrimitives.RadialCompact
import Hilbert16.AdditivePrimitives.RadialComparison
import Hilbert16.AdditivePrimitives.RadialEstimates
import Hilbert16.AdditivePrimitives.RadialInner
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.NormalizedRadialPrimitives
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialWordPartial
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Normalized radial primitives

Assembly of the outer-normalized finite triangular primitives with their
inner bounds and normalized inner Gevrey remainders, uniform in the endpoint
ratio. Source: `06-additive.tex:813–826,836–968`.
-/

noncomputable section

namespace Hilbert16.AdditivePrimitives

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology BigOperators Interval

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

theorem neg_slowWordDegree_le (i k : ℕ) :
    -(slowWordDegree A.degree i k : ℝ) ≤ betaBar (A := A) (D := D) := by
  have h1 : -(slowWordDegree A.degree i k : ℝ) ≤ ∑ e : Fin length, |(A.degree e : ℝ)| := by
    unfold slowWordDegree
    rw [Rat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs
    · exact neg_le_abs ((A.degree e : ℚ) : ℝ)
    · simp
  have h2 : 0 ≤ (D : ℝ) * ∑ a : Fin (S.count + 1), |(additiveSlowWeight S a : ℝ)| :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  unfold betaBar; linarith

/-- The constant of the normalized remainder estimates. -/
def remainderBase : ℝ :=
  (errSum C + comparisonOrder (A := A) (D := D) * formalConst C + 1) *
    errorBase C ^ comparisonOrder (A := A) (D := D) * errorBase C

theorem one_le_remainderBase : 1 ≤ remainderBase C := by
  unfold remainderBase
  have h1 := errSum_nonneg C
  have h2 := formalConst_nonneg C
  have h3 := one_le_errorBase C
  have h4 : 1 ≤ errorBase C ^ comparisonOrder (A := A) (D := D) := one_le_pow₀ h3
  have h5 : 1 ≤ errSum C + comparisonOrder (A := A) (D := D) * formalConst C + 1 := by
    have : 0 ≤ (comparisonOrder (A := A) (D := D) : ℝ) * formalConst C := by positivity
    linarith
  calc (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

theorem remainder_constant_le (J : ℕ) :
    (errSum C + comparisonOrder (A := A) (D := D) * formalConst C) *
        errorBase C ^ comparisonOrder (A := A) (D := D) * errorBase C ^ (J + 1) ≤
      remainderBase C ^ (J + 1) := by
  set a := (errSum C + comparisonOrder (A := A) (D := D) * formalConst C + 1) *
    errorBase C ^ comparisonOrder (A := A) (D := D) with ha
  have h3 := one_le_errorBase C
  have ha1 : 1 ≤ a := by
    have h1 := errSum_nonneg C
    have h2 := formalConst_nonneg C
    have h4 : 1 ≤ errorBase C ^ comparisonOrder (A := A) (D := D) := one_le_pow₀ h3
    have h5 : 1 ≤ errSum C + comparisonOrder (A := A) (D := D) * formalConst C + 1 := by
      have : 0 ≤ (comparisonOrder (A := A) (D := D) : ℝ) * formalConst C := by positivity
      linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ a := by rw [ha]; gcongr
  have hle : (errSum C + comparisonOrder (A := A) (D := D) * formalConst C) *
      errorBase C ^ comparisonOrder (A := A) (D := D) ≤ a := by
    rw [ha]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hpow : a ≤ a ^ (J + 1) := le_self_pow₀ ha1 (Nat.succ_ne_zero J)
  have hH : 0 ≤ errorBase C ^ (J + 1) := by positivity
  calc _ ≤ a * errorBase C ^ (J + 1) := mul_le_mul_of_nonneg_right hle hH
    _ ≤ a ^ (J + 1) * errorBase C ^ (J + 1) := mul_le_mul_of_nonneg_right hpow hH
    _ = remainderBase C ^ (J + 1) := by
        rw [show remainderBase C = a * errorBase C from rfl]; ring

/-- The constant of the inner bounds. -/
def innerConst (ε : ℝ) : ℝ :=
  (remainderBase C ^ 2 + formalConst C * B.constant) +
    smallRadius C ε ^ (betaBar (A := A) (D := D)) *
      ∑ d ∈ Finset.range (length + 1), propConst C (matchBound C ε) (smallRadius C ε) d

theorem innerConst_parts_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 ≤ remainderBase C ^ 2 + formalConst C * B.constant ∧
    0 ≤ smallRadius C ε ^ (betaBar (A := A) (D := D)) *
      ∑ d ∈ Finset.range (length + 1), propConst C (matchBound C ε) (smallRadius C ε) d := by
  have h1 := formalConst_nonneg C
  have h2 := B.constant_positive
  have hq2 := one_le_smallRadius C hε0 hε1
  have hM := matchBound_nonneg C hε0 hε1
  constructor
  · positivity
  · refine mul_nonneg (Real.rpow_nonneg (by linarith) _) (Finset.sum_nonneg fun d _ => ?_)
    exact propConst_nonneg C hM (by linarith) d

theorem formalWord_one_eq {i k : ℕ} (q w : ℝ) (x : ComplexSpace (S.count + 1 + p)) :
    formalWord B i k 1 q w x = radialPower (slowWordDegree A.degree i k) w * formalTerm B i k 0 q w x := by
  simp [formalWord]

/-- The inner bounds. -/
theorem inner_bound_le (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hεG : 4 * B.constant * ε ≤ 1)
    {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) {q R : ℝ} (hq : C.threshold < q) (hR : 4 * q < R)
    (word : List (Fin (S.count + 1 + p))) (hword : word.length ≤ D)
    {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.box R) :
    ‖Elimination.complexProfileJet word (fun x => (radialPower (slowWordDegree A.degree i k) q)⁻¹ *
        radialValue C ε i k q R q x) z‖ ≤ innerConst C ε * q ^ (radialJetWeight S word : ℝ) := by
  have hq1 : 1 < q := lt_trans C.threshold_large hq
  have hq0 : 0 < q := by linarith
  have hqR : q ≤ R := by linarith
  have hU := isOpen_coefBox C R
  have hparts := innerConst_parts_nonneg C hε0 hε1
  have hw1 : 1 ≤ q ^ (radialJetWeight S word : ℝ) :=
    Real.one_le_rpow hq1.le (by exact_mod_cast radialJetWeight_nonneg (S := S) (p := p) word)
  set d : ℚ := slowWordDegree A.degree i k
  set J0 := comparisonOrder (A := A) (D := D)
  have hV := (paramAnalytic_radialValue C ε hik hk hq hR).analytic q ⟨le_rfl, hqR⟩
  by_cases hlarge : ((1 + J0 : ℕ) : ℝ) ≤ min C.cutoff ε * q
  · -- large anchors: the remainder at order one
    have hrem := inner_remainder_le C ε hε0 hε1 hεG hik hk hq hR word hword (J := 1) hlarge hz
    have hW : AnalyticOnNhd ℂ (radialWordPartial B i k 1 q q) (C.box R) :=
      analyticOnNhd_radialWordPartial C hik hk 1 hq0 le_rfl hqR
    have hT0 := analyticOnNhd_formalTerm C hik hk 0 hq0 le_rfl hqR
    have hsplit : (fun x => (radialPower d q)⁻¹ * radialValue C ε i k q R q x) =
        (fun x => (radialPower d q)⁻¹ * (radialValue C ε i k q R q x -
          radialWordPartial B i k 1 q q x)) +
        (fun x => (radialPower d q)⁻¹ * radialWordPartial B i k 1 q q x) := by
      funext x; simp only [Pi.add_apply]; ring
    have hA1 : AnalyticOnNhd ℂ (fun x => (radialPower d q)⁻¹ * (radialValue C ε i k q R q x -
        radialWordPartial B i k 1 q q x)) (C.box R) := analyticOnNhd_const.mul (hV.sub hW)
    have hA2 : AnalyticOnNhd ℂ (fun x => (radialPower d q)⁻¹ * radialWordPartial B i k 1 q q x)
        (C.box R) := analyticOnNhd_const.mul hW
    rw [hsplit, complexProfileJet_add hU hA1 hA2 word z hz]
    have heq : ∀ x ∈ C.box R, (fun x => (radialPower d q)⁻¹ * radialWordPartial B i k 1 q q x) x =
        formalTerm B i k 0 q q x := by
      intro x hx
      simp only
      rw [radialWordPartial_eq C hik hk 1 hq0 le_rfl hqR hx, formalWord_one_eq, ← mul_assoc,
        inv_mul_cancel₀ (radialPower_ne_zero _ _), one_mul]
    rw [complexProfileJet_congr hU heq word z hz]
    have h0 := norm_jet_formalTerm_le C hik hk 0 hq0 le_rfl hqR hword hz
    rw [logWeight_self hq0, one_pow, mul_one] at h0
    have hrem' : ‖Elimination.complexProfileJet word (fun x => (radialPower d q)⁻¹ *
        (radialValue C ε i k q R q x - radialWordPartial B i k 1 q q x)) z‖ ≤
        remainderBase C ^ 2 * q ^ (radialJetWeight S word : ℝ) := by
      refine hrem.trans ?_
      have hc := remainder_constant_le C 1
      have hpow : q ^ ((radialJetWeight S word : ℝ) - ((1 : ℕ) : ℝ)) ≤ q ^ (radialJetWeight S word : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq1.le (by simp)
      have h00 : 0 ≤ q ^ ((radialJetWeight S word : ℝ) - ((1 : ℕ) : ℝ)) := Real.rpow_nonneg hq0.le _
      have hc0 : 0 ≤ (errSum C + J0 * formalConst C) * errorBase C ^ J0 * errorBase C ^ (1 + 1) := by
        have := errSum_nonneg C; have := formalConst_nonneg C; have := one_le_errorBase C
        positivity
      calc (errSum C + J0 * formalConst C) * errorBase C ^ J0 * errorBase C ^ (1 + 1) *
            ((1 : ℕ).factorial : ℝ) * q ^ ((radialJetWeight S word : ℝ) - ((1 : ℕ) : ℝ))
          = ((errSum C + J0 * formalConst C) * errorBase C ^ J0 * errorBase C ^ (1 + 1)) *
            q ^ ((radialJetWeight S word : ℝ) - ((1 : ℕ) : ℝ)) := by simp
        _ ≤ remainderBase C ^ (1 + 1) * q ^ (radialJetWeight S word : ℝ) :=
            mul_le_mul hc hpow h00 (by have := one_le_remainderBase C; positivity)
        _ = _ := by norm_num
    have h0' : ‖Elimination.complexProfileJet word (formalTerm B i k 0 q q) z‖ ≤
        formalConst C * B.constant * q ^ (radialJetWeight S word : ℝ) := by
      refine h0.trans (le_of_eq ?_); simp
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ remainderBase C ^ 2 * q ^ (radialJetWeight S word : ℝ) +
          formalConst C * B.constant * q ^ (radialJetWeight S word : ℝ) := add_le_add hrem' h0'
      _ = (remainderBase C ^ 2 + formalConst C * B.constant) * q ^ (radialJetWeight S word : ℝ) := by ring
      _ ≤ innerConst C ε * q ^ (radialJetWeight S word : ℝ) := by
          unfold innerConst
          exact mul_le_mul_of_nonneg_right (by linarith [hparts.2]) (by linarith)
  · -- small anchors: bounded propagation
    replace hlarge := not_le.mp hlarge
    set q2 := smallRadius C ε
    have hspec := smallRadius_spec C hε0
    have hc : 0 < min C.cutoff ε := lt_min C.cutoff_positive hε0
    have hqq2 : q ≤ q2 := by
      have : min C.cutoff ε * q ≤ min C.cutoff ε * q2 := by
        rw [hspec]; push_cast at hlarge ⊢; linarith
      exact le_of_mul_le_mul_left this hc
    have hq21 := one_le_smallRadius C hε0 hε1
    set T := min R q2
    have hqT : q ≤ T := le_min hqR hqq2
    have hTR : T ≤ R := min_le_left _ _
    have hTQ : T ≤ q2 := min_le_right _ _
    have hM := matchBound_nonneg C hε0 hε1
    have hprop := value_jet_propagate C ε hq hR hqT hTR hTQ hM
      (fun i' k' hik' hk' word' hword' z' hz' =>
        value_jet_at_match C ε hε0 hε1 hεG hq hR hqq2 hik' hk' word' hword' hz')
      (k - i) k (Nat.sub_le k i) hk q ⟨le_rfl, hqT⟩ word hword z hz
    rw [Nat.sub_sub_self hik] at hprop
    rw [complexProfileJet_const_mul hU hV _ word z hz, norm_mul, norm_radialPower_inv _ hq0]
    have hpow : q ^ (-(d : ℝ)) ≤ q2 ^ (betaBar (A := A) (D := D)) :=
      rpow_le_of_bounded hq1.le hqq2 (neg_slowWordDegree_le (A := A) (D := D) i k)
        (betaBar_nonneg (A := A) (D := D))
    have hsum : propConst C (matchBound C ε) q2 (k - i) ≤
        ∑ d ∈ Finset.range (length + 1), propConst C (matchBound C ε) q2 d :=
      Finset.single_le_sum (f := propConst C (matchBound C ε) q2)
        (fun d _ => propConst_nonneg C hM (by linarith) d)
        (Finset.mem_range.mpr (by omega))
    have hP0 := propConst_nonneg C hM (by linarith : (0 : ℝ) ≤ q2) (k - i)
    calc q ^ (-(d : ℝ)) * ‖Elimination.complexProfileJet word (radialValue C ε i k q R q) z‖
        ≤ q2 ^ (betaBar (A := A) (D := D)) * propConst C (matchBound C ε) q2 (k - i) :=
          mul_le_mul hpow hprop (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)
      _ ≤ q2 ^ (betaBar (A := A) (D := D)) *
          ∑ d ∈ Finset.range (length + 1), propConst C (matchBound C ε) q2 d :=
          mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by linarith) _)
      _ ≤ innerConst C ε := by unfold innerConst; linarith [hparts.1]
      _ ≤ innerConst C ε * q ^ (radialJetWeight S word : ℝ) := by
          have : 0 ≤ innerConst C ε := by unfold innerConst; linarith [hparts.1, hparts.2]
          nlinarith

end Hilbert16.AdditivePrimitives

namespace Hilbert16.Blueprint.Packages

open Hilbert16.Blueprint.Elimination Hilbert16.AdditivePrimitives Set

/-- Normalize the actual finite triangular primitive by a frozen proportional
optimal truncation at the outer anchor and propagate inward.
Source: `06-additive.tex:813–826,836–968`. -/
theorem additive_normalized_radial_primitives_proof {S : SlowProfileList} {p length D : ℕ}
    {A : AdditiveSlowSeries S p length} {B : FormalSlowPrimitives A}
    (C : RadialSlowCoefficients A B D) : Nonempty (NormalizedRadialPrimitives C) := by
  set G := B.constant with hG
  have hG0 : 0 < G := B.constant_positive
  set ε : ℝ := 1 / (8 * (G + 1)) with hεdef
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    rw [hεdef, div_lt_one (by positivity)]; linarith
  have hεopt : 4 * G * ε < 1 := by
    rw [hεdef]
    rw [show 4 * G * (1 / (8 * (G + 1))) = G / (2 * (G + 1)) by field_simp; ring]
    rw [div_lt_one (by positivity)]; linarith
  have hεG : 4 * B.constant * ε ≤ 1 := hεopt.le
  set J0 := comparisonOrder (A := A) (D := D)
  set c := min C.cutoff ε with hcdef
  have hc : 0 < c := lt_min C.cutoff_positive hε0
  set cut : ℝ := c / (J0 + 1) with hcut
  have hcut0 : 0 < cut := by positivity
  have hcutc : cut ≤ c := div_le_self hc.le (by linarith)
  set K : ℝ := max (remainderBase C) (innerConst C ε) with hKdef
  have hK1 : 1 ≤ K := (one_le_remainderBase C).trans (le_max_left _ _)
  refine ⟨{ epsilon := ε
            epsilon_positive := hε0
            epsilon_small := hε1
            epsilon_optimal := hεopt
            cutoff := cut
            cutoff_positive := hcut0
            cutoff_small := hcutc
            constant := K
            constant_positive := by linarith
            value := fun i k q R w z => radialValue C ε i k q R w z
            continuous := ?_
            analytic := ?_
            empty_word := ?_
            equation := ?_
            normalization := ?_
            inner_bound := ?_
            inner_remainder := ?_ }⟩
  · intro i k q R z hik hk hq hR hz
    exact (paramAnalytic_radialValue C ε hik hk hq hR).continuousOn_slice hz
  · intro i k q R w hik hk hq hR hw
    exact (paramAnalytic_radialValue C ε hik hk hq hR).analytic w hw
  · intro i q R w z _ _ _ _ _
    exact radialValue_self C ε i q R w z
  · intro e k q R w z hek hk hq hR hw hz
    exact radialValue_hasDerivAt C ε hq hR e hek hk hw hz
  · intro i k q R z hik hk _ _ _
    exact radialValue_outer C ε hik hk q R z
  · intro i k q R word z hik hk hq hR hword hz
    refine (inner_bound_le C ε hε0 hε1 hεG hik hk hq hR word hword hz).trans ?_
    have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hq0.le _)
  · intro i k q R word J z hik hk hq hR hword hJ1 hJc hz
    have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
    have hJq : ((J + J0 : ℕ) : ℝ) ≤ c * q := by
      have h1 : (J : ℝ) ≤ c / (J0 + 1) * q := hJc
      have hJ1' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
      have h2 : ((J0 : ℝ) + 1) ≤ c * q := by
        have : (1 : ℝ) ≤ c / (J0 + 1) * q := hJ1'.trans h1
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
        linarith
      have h3 : (J : ℝ) * (J0 + 1) ≤ c * q := by
        have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ J0 + 1)
        rw [show c / (J0 + 1) * q * (J0 + 1) = c * q by field_simp] at this
        linarith
      push_cast
      nlinarith
    have h := inner_remainder_le C ε hε0 hε1 hεG hik hk hq hR word hword (J := J) hJq hz
    refine h.trans ?_
    have hc' := remainder_constant_le C J
    have hfac0 : 0 ≤ (J.factorial : ℝ) * q ^ ((radialJetWeight S word : ℝ) - J) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hq0.le _)
    have hKJ : remainderBase C ^ (J + 1) ≤ K ^ (J + 1) :=
      pow_le_pow_left₀ (zero_le_one.trans (one_le_remainderBase C)) (le_max_left _ _) _
    calc (errSum C + J0 * formalConst C) * errorBase C ^ J0 * errorBase C ^ (J + 1) *
          (J.factorial : ℝ) * q ^ ((radialJetWeight S word : ℝ) - J)
        = ((errSum C + J0 * formalConst C) * errorBase C ^ J0 * errorBase C ^ (J + 1)) *
          ((J.factorial : ℝ) * q ^ ((radialJetWeight S word : ℝ) - J)) := by ring
      _ ≤ K ^ (J + 1) * ((J.factorial : ℝ) * q ^ ((radialJetWeight S word : ℝ) - J)) :=
          mul_le_mul_of_nonneg_right (hc'.trans hKJ) hfac0
      _ = _ := by simp only [Real.rpow_eq_pow]; ring

#print axioms additive_normalized_radial_primitives_proof

end Hilbert16.Blueprint.Packages
