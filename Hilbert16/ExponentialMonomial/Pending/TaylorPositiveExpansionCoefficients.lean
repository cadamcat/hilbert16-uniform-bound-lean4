import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.TaylorBackgroundFactorCoefficients
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowExponential
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowProductTruncate
import Hilbert16.ExponentialMonomial.Pending.TaylorRateDifferenceCoefficients
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

private lemma coefficientValue_append (v : TermValuation m d) (c : ℝ)
    (x y : TaylorSeries m d) :
    TaylorSeries.coefficientValue v c (x ++ y) =
      TaylorSeries.coefficientValue v c x + TaylorSeries.coefficientValue v c y := by
  simp [TaylorSeries.coefficientValue, TaylorSeries.coeffAt_append,
    List.map_append, List.sum_append]

private lemma coeffAt_smul (c : ℝ) (a : ℂ) (x : TaylorSeries m d) :
    TaylorSeries.coeffAt c (TaylorSeries.smul a x) =
      (TaylorSeries.coeffAt c x).map (fun t => TaylorTerm.smul a t) := by
  simp [TaylorSeries.coeffAt, TaylorSeries.smul, TaylorTerm.smul,
    List.filter_map, Function.comp_def]

private lemma sum_map_mul_left {α : Type} (a : ℂ) (xs : List α) (f : α → ℂ) :
    (xs.map fun x => a * f x).sum = a * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private lemma coefficientValue_smul (v : TermValuation m d) (c : ℝ) (a : ℂ)
    (x : TaylorSeries m d) :
    TaylorSeries.coefficientValue v c (TaylorSeries.smul a x) =
      a * TaylorSeries.coefficientValue v c x := by
  unfold TaylorSeries.coefficientValue
  rw [coeffAt_smul]
  simp only [List.map_map, Function.comp_def]
  have hval (t : TaylorTerm m d) : (TaylorTerm.smul a t).value v = a * t.value v := by
    dsimp [TaylorTerm.value, TaylorTerm.smul]
    ring
  simp_rw [hval]
  exact sum_map_mul_left a (TaylorSeries.coeffAt c x) (fun t => t.value v)

private theorem backgroundProduct_coefficients_stable
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m)
    (T1 T2 M1 M2 : ℝ) (hT1 : M1 ≤ T1) (hT2 : M2 ≤ T2)
    (τ : TaylorTerm m d) (v : TermValuation m (d + 1)) :
    ∀ ls : List (Fin m),
      TaylorSeries.CoefficientsEqBelow v (min M1 M2)
        (ls.foldr
          (fun l acc => TaylorSeries.mulTrunc M1
            (BandExpansion.backgroundFactor (coreChildren C sign d hd T1) M1 τ l) acc)
          TaylorSeries.one)
        (ls.foldr
          (fun l acc => TaylorSeries.mulTrunc M2
            (BandExpansion.backgroundFactor (coreChildren C sign d hd T2) M2 τ l) acc)
          TaylorSeries.one) := by
  intro ls
  induction ls with
  | nil =>
      intro c hc
      rfl
  | cons l ls ih =>
      have hfactor := BandExpansion.backgroundFactor_coefficients_stable
        C sign hd T1 T2 M1 M2 hT1 hT2 τ l v
      have hmul := TaylorSeries.CoefficientsEqBelow.mulTrunc
        v (min M1 M2) M1 M2 0 0
        (BandExpansion.backgroundFactor (coreChildren C sign d hd T1) M1 τ l)
        (BandExpansion.backgroundFactor (coreChildren C sign d hd T2) M2 τ l)
        (ls.foldr
          (fun l acc => TaylorSeries.mulTrunc M1
            (BandExpansion.backgroundFactor (coreChildren C sign d hd T1) M1 τ l) acc)
          TaylorSeries.one)
        (ls.foldr
          (fun l acc => TaylorSeries.mulTrunc M2
            (BandExpansion.backgroundFactor (coreChildren C sign d hd T2) M2 τ l) acc)
          TaylorSeries.one)
        (min_le_left M1 M2) (min_le_right M1 M2)
        (BandExpansion.backgroundFactor_lowerBound (coreChildren C sign d hd T1) M1 τ l)
        (BandExpansion.backgroundFactor_lowerBound (coreChildren C sign d hd T2) M2 τ l)
        (BandExpansion.backgrounds_lowerBound (coreChildren C sign d hd T1) M1 τ ls)
        (BandExpansion.backgrounds_lowerBound (coreChildren C sign d hd T2) M2 τ ls)
        (by simpa using hfactor)
        (by simpa using ih)
      simpa only [List.foldr_cons] using hmul

private theorem laterRateSum_coefficients_stable
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m)
    (T1 T2 M1 M2 : ℝ) (hT1 : M1 ≤ T1) (hT2 : M2 ≤ T2)
    (τ : TaylorTerm m d) (v : TermValuation m (d + 1)) :
    ∀ ls : List (Fin m),
      TaylorSeries.CoefficientsEqBelow v (min M1 M2)
        (ls.flatMap fun l =>
          if d < l.val then
            TaylorSeries.smul (-(τ.rate l : ℂ))
              (BandExpansion.rateDifference F (coreChildren C sign d hd T1) M1 l)
          else [])
        (ls.flatMap fun l =>
          if d < l.val then
            TaylorSeries.smul (-(τ.rate l : ℂ))
              (BandExpansion.rateDifference F (coreChildren C sign d hd T2) M2 l)
          else []) := by
  intro ls
  induction ls with
  | nil =>
      intro c hc
      rfl
  | cons l ls ih =>
      intro c hc
      simp only [List.flatMap_cons]
      rw [coefficientValue_append, coefficientValue_append]
      have hhead :
          TaylorSeries.coefficientValue v c
              (if d < l.val then
                TaylorSeries.smul (-(τ.rate l : ℂ))
                  (BandExpansion.rateDifference F (coreChildren C sign d hd T1) M1 l)
              else []) =
            TaylorSeries.coefficientValue v c
              (if d < l.val then
                TaylorSeries.smul (-(τ.rate l : ℂ))
                  (BandExpansion.rateDifference F (coreChildren C sign d hd T2) M2 l)
              else []) := by
        by_cases h : d < l.val
        · simp only [if_pos h]
          rw [coefficientValue_smul, coefficientValue_smul]
          have hrate := BandExpansion.rateDifference_coefficients_stable
            C sign hd T1 T2 M1 M2 hT1 hT2 v l
          exact congrArg (fun z => (-(τ.rate l : ℂ)) * z) (hrate c hc)
        · simp [h, TaylorSeries.coefficientValue]
      rw [hhead, ih c hc]

/- Source: 04-calculus.tex:245–277,315–346.
Induct over the original finite background-factor fold using nonnegative
supports and mulTrunc stability. For the later-rate sum, use rateDifference
coefficient stability, scalar/append linearity and rateDifference_positive;
apply expTrunc stability. Multiply the two resulting series with mulTrunc.
All factors have lower bound zero; preserve their list multiplicities.
-/
/-- positiveExpansion coefficients stable.
Source: 04-calculus.tex:245–277,315–346. -/
theorem BandExpansion.positiveExpansion_coefficients_stable
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m)
    (T1 T2 M1 M2 : ℝ) (hT1 : M1 ≤ T1) (hT2 : M2 ≤ T2)
    (τ : TaylorTerm m d) (v : TermValuation m (d + 1)) :
    TaylorSeries.CoefficientsEqBelow v (min M1 M2)
      (BandExpansion.positiveExpansion F (coreChildren C sign d hd T1) M1 τ)
      (BandExpansion.positiveExpansion F (coreChildren C sign d hd T2) M2 τ) := by
  let K1 := coreChildren C sign d hd T1
  let K2 := coreChildren C sign d hd T2
  let bg1 := (List.finRange m).foldr
    (fun l acc => TaylorSeries.mulTrunc M1 (BandExpansion.backgroundFactor K1 M1 τ l) acc)
    TaylorSeries.one
  let bg2 := (List.finRange m).foldr
    (fun l acc => TaylorSeries.mulTrunc M2 (BandExpansion.backgroundFactor K2 M2 τ l) acc)
    TaylorSeries.one
  let rate1 := (List.finRange m).flatMap fun l =>
    if d < l.val then TaylorSeries.smul (-(τ.rate l : ℂ))
      (BandExpansion.rateDifference F K1 M1 l) else []
  let rate2 := (List.finRange m).flatMap fun l =>
    if d < l.val then TaylorSeries.smul (-(τ.rate l : ℂ))
      (BandExpansion.rateDifference F K2 M2 l) else []
  have hbg : TaylorSeries.CoefficientsEqBelow v (min M1 M2) bg1 bg2 := by
    simpa [bg1, bg2, K1, K2] using
      backgroundProduct_coefficients_stable C sign hd T1 T2 M1 M2 hT1 hT2 τ v
        (List.finRange m)
  have hrates : TaylorSeries.CoefficientsEqBelow v (min M1 M2) rate1 rate2 := by
    simpa [rate1, rate2, K1, K2] using
      laterRateSum_coefficients_stable C sign hd T1 T2 M1 M2 hT1 hT2 τ v
        (List.finRange m)
  have hpos1 : TaylorSeries.Positive rate1 := by
    apply TaylorSeries.positive_flatMap
    intro l hl
    by_cases h : d < l.val
    · simpa [h, rate1, K1] using TaylorSeries.positive_smul (-(τ.rate l : ℂ))
        (BandExpansion.rateDifference_positive F K1 M1 l)
    · simpa [h] using (TaylorSeries.positive_nil : TaylorSeries.Positive ([] : TaylorSeries m (d + 1)))
  have hpos2 : TaylorSeries.Positive rate2 := by
    apply TaylorSeries.positive_flatMap
    intro l hl
    by_cases h : d < l.val
    · simpa [h, rate2, K2] using TaylorSeries.positive_smul (-(τ.rate l : ℂ))
        (BandExpansion.rateDifference_positive F K2 M2 l)
    · simpa [h] using (TaylorSeries.positive_nil : TaylorSeries.Positive ([] : TaylorSeries m (d + 1)))
  let exp1 := TaylorSeries.expTrunc M1 rate1
  let exp2 := TaylorSeries.expTrunc M2 rate2
  have hexp : TaylorSeries.CoefficientsEqBelow v (min M1 M2) exp1 exp2 := by
    exact TaylorSeries.CoefficientsEqBelow.expTrunc v (min M1 M2) M1 M2
      rate1 rate2 (min_le_left M1 M2) (min_le_right M1 M2) hpos1 hpos2 hrates
  have hbg1 : TaylorSeries.LowerBound 0 bg1 := by
    simpa [bg1, K1] using
      BandExpansion.backgrounds_lowerBound K1 M1 τ (List.finRange m)
  have hbg2 : TaylorSeries.LowerBound 0 bg2 := by
    simpa [bg2, K2] using
      BandExpansion.backgrounds_lowerBound K2 M2 τ (List.finRange m)
  have hexp1 : TaylorSeries.LowerBound 0 exp1 := by
    exact TaylorSeries.lowerBound_expTrunc (TaylorSeries.Positive.lowerBound hpos1)
  have hexp2 : TaylorSeries.LowerBound 0 exp2 := by
    exact TaylorSeries.lowerBound_expTrunc (TaylorSeries.Positive.lowerBound hpos2)
  have hresult := TaylorSeries.CoefficientsEqBelow.mulTrunc
    v (min M1 M2) M1 M2 0 0 bg1 bg2 exp1 exp2
    (min_le_left M1 M2) (min_le_right M1 M2)
    hbg1 hbg2 hexp1 hexp2
    (by simpa using hbg) (by simpa using hexp)
  simpa [BandExpansion.positiveExpansion, bg1, bg2, exp1, exp2, rate1, rate2, K1, K2]
    using hresult

end Hilbert16.ExponentialMonomial
