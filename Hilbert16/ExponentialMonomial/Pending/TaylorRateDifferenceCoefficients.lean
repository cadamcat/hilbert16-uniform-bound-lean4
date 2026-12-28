import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowExpSubOne
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowProductTruncate
import Hilbert16.ExponentialMonomial.Pending.TaylorCoreIncrementCoefficients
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

private theorem coefficientValue_append
    (v : TermValuation m (d + 1)) (c : ℝ)
    (x y : TaylorSeries m (d + 1)) :
    TaylorSeries.coefficientValue v c (x ++ y) =
      TaylorSeries.coefficientValue v c x + TaylorSeries.coefficientValue v c y := by
  simp [TaylorSeries.coefficientValue, TaylorSeries.coeffAt_append,
    List.map_append, List.sum_append]

private theorem termSum_smul
    (v : TermValuation m (d + 1)) (a : ℂ) (xs : List (TaylorTerm m (d + 1))) :
    (xs.map fun τ => (TaylorTerm.smul a τ).value v).sum =
      a * (xs.map fun τ => τ.value v).sum := by
  induction xs with
  | nil => simp
  | cons τ ys ih =>
      simp only [List.map_cons, List.sum_cons]
      have hterm : (TaylorTerm.smul a τ).value v = a * τ.value v := by
        simp [TaylorTerm.value, TaylorTerm.smul]
        ring
      rw [hterm, ih]
      ring

private theorem coefficientValue_smul
    (v : TermValuation m (d + 1)) (c : ℝ) (a : ℂ)
    (x : TaylorSeries m (d + 1)) :
    TaylorSeries.coefficientValue v c (TaylorSeries.smul a x) =
      a * TaylorSeries.coefficientValue v c x := by
  unfold TaylorSeries.coefficientValue
  have hcoeff :
      TaylorSeries.coeffAt c (TaylorSeries.smul a x) =
        (TaylorSeries.coeffAt c x).map (fun τ => TaylorTerm.smul a τ) := by
    simp [TaylorSeries.coeffAt, TaylorSeries.smul, List.filter_map,
      List.map_map, Function.comp_def]
  rw [hcoeff, List.map_map]
  change ((TaylorSeries.coeffAt c x).map
      (fun τ => (TaylorTerm.smul a τ).value v)).sum =
    a * ((TaylorSeries.coeffAt c x).map fun τ => τ.value v).sum
  exact termSum_smul v a (TaylorSeries.coeffAt c x)

private theorem coefficientsEqBelow_smul
    (v : TermValuation m (d + 1)) (M : ℝ) (a : ℂ)
    (x y : TaylorSeries m (d + 1))
    (hxy : TaylorSeries.CoefficientsEqBelow v M x y) :
    TaylorSeries.CoefficientsEqBelow v M
      (TaylorSeries.smul a x) (TaylorSeries.smul a y) := by
  intro c hc
  rw [coefficientValue_smul, coefficientValue_smul, hxy c hc]

private theorem coefficientsEqBelow_append
    (v : TermValuation m (d + 1)) (M : ℝ)
    (x x' y y' : TaylorSeries m (d + 1))
    (hxx : TaylorSeries.CoefficientsEqBelow v M x x')
    (hyy : TaylorSeries.CoefficientsEqBelow v M y y') :
    TaylorSeries.CoefficientsEqBelow v M (x ++ y) (x' ++ y') := by
  intro c hc
  rw [coefficientValue_append, coefficientValue_append, hxx c hc, hyy c hc]

private theorem coefficientsEqBelow_flatMap
    {α : Type} (v : TermValuation m (d + 1)) (M : ℝ)
    (xs : List α) (f g : α → TaylorSeries m (d + 1))
    (hfg : ∀ a ∈ xs,
      TaylorSeries.CoefficientsEqBelow v M (f a) (g a)) :
    TaylorSeries.CoefficientsEqBelow v M (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil =>
      intro c hc
      rfl
  | cons a xs ih =>
      have hhead := hfg a (List.mem_cons_self ..)
      have htail := ih (by
        intro a ha
        exact hfg a (List.mem_cons_of_mem _ ha))
      simpa only [List.flatMap_cons] using
        coefficientsEqBelow_append v M (f a) (g a) (xs.flatMap f) (xs.flatMap g)
          hhead htail

/- Source: 04-calculus.tex:245–277,315–346.
Use descending induction on m-l.val, following rateDifference's own
recursion. Free nodes give empty series. At a dependent node, distribute
evaluated coefficients over the finite later-node sum and scalar factors;
combine the induction hypotheses and backgroundIncrement stability. The
bracket is positive by rateDifference_positive/backgroundIncrement_positive.
Apply expSubOne stability, then mulTrunc stability with the fixed degree-zero
dependentScale term. No analytic path or flag-value identity is needed.
-/
/-- rateDifference coefficients stable.
Source: 04-calculus.tex:245–277,315–346. -/
theorem BandExpansion.rateDifference_coefficients_stable
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m)
    (T1 T2 M1 M2 : ℝ) (hT1 : M1 ≤ T1) (hT2 : M2 ≤ T2)
    (v : TermValuation m (d + 1)) (l : Fin m) :
    TaylorSeries.CoefficientsEqBelow v (min M1 M2)
      (BandExpansion.rateDifference F (coreChildren C sign d hd T1) M1 l)
      (BandExpansion.rateDifference F (coreChildren C sign d hd T2) M2 l) := by
  classical
  let K1 := coreChildren C sign d hd T1
  let K2 := coreChildren C sign d hd T2
  have hcut1 : min M1 M2 ≤ T1 := (min_le_left _ _).trans hT1
  have hcut2 : min M1 M2 ≤ T2 := (min_le_right _ _).trans hT2
  induction hdiff : m - l.val using Nat.strong_induction_on generalizing l with
  | _ r ih =>
      rw [BandExpansion.rateDifference, BandExpansion.rateDifference]
      split_ifs with hfree
      · intro c hc
        rfl
      ·
        let X1 : TaylorSeries m (d + 1) :=
          (List.finRange m).attach.flatMap (fun q =>
            if _h : l < q.1 then
              TaylorSeries.smul (F.coefficient l q.1 : ℂ)
                (BandExpansion.rateDifference F K1 M1 q.1)
            else []) ++ BandExpansion.backgroundIncrement K1 l
        let X2 : TaylorSeries m (d + 1) :=
          (List.finRange m).attach.flatMap (fun q =>
            if _h : l < q.1 then
              TaylorSeries.smul (F.coefficient l q.1 : ℂ)
                (BandExpansion.rateDifference F K2 M2 q.1)
            else []) ++ BandExpansion.backgroundIncrement K2 l
        have hbackground : TaylorSeries.CoefficientsEqBelow v (min M1 M2)
            (BandExpansion.backgroundIncrement K1 l)
            (BandExpansion.backgroundIncrement K2 l) := by
          intro c hc
          unfold TaylorSeries.coefficientValue
          rw [BandExpansion.backgroundIncrement_coeffAt_stable C sign hd T1 T2 c
            (lt_of_lt_of_le hc hcut1) (lt_of_lt_of_le hc hcut2) l]
        have hlater : TaylorSeries.CoefficientsEqBelow v (min M1 M2)
            ((List.finRange m).attach.flatMap (fun q =>
              if _h : l < q.1 then
                TaylorSeries.smul (F.coefficient l q.1 : ℂ)
                  (BandExpansion.rateDifference F K1 M1 q.1)
              else []))
            ((List.finRange m).attach.flatMap (fun q =>
              if _h : l < q.1 then
                TaylorSeries.smul (F.coefficient l q.1 : ℂ)
                  (BandExpansion.rateDifference F K2 M2 q.1)
              else [])) := by
          apply coefficientsEqBelow_flatMap
          intro q hq
          by_cases hqLater : l < q.1
          · have hrec : TaylorSeries.CoefficientsEqBelow v (min M1 M2)
                (BandExpansion.rateDifference F K1 M1 q.1)
                (BandExpansion.rateDifference F K2 M2 q.1) := by
              exact ih (m - q.1.val) (by omega) q.1 rfl
            simpa [hqLater] using coefficientsEqBelow_smul v (min M1 M2)
              (F.coefficient l q.1 : ℂ)
              (BandExpansion.rateDifference F K1 M1 q.1)
              (BandExpansion.rateDifference F K2 M2 q.1) hrec
          · intro c hc
            simp [hqLater, TaylorSeries.coefficientValue]
        have hX : TaylorSeries.CoefficientsEqBelow v (min M1 M2) X1 X2 := by
          exact coefficientsEqBelow_append v (min M1 M2) _ _ _ _ hlater hbackground
        have hpositive1 : TaylorSeries.Positive X1 := by
          apply TaylorSeries.positive_append
          · apply TaylorSeries.positive_flatMap
            intro q hq
            split_ifs
            · exact TaylorSeries.positive_smul _
                (BandExpansion.rateDifference_positive F K1 M1 q.1)
            · exact TaylorSeries.positive_nil
          · exact BandExpansion.backgroundIncrement_positive K1 l
        have hpositive2 : TaylorSeries.Positive X2 := by
          apply TaylorSeries.positive_append
          · apply TaylorSeries.positive_flatMap
            intro q hq
            split_ifs
            · exact TaylorSeries.positive_smul _
                (BandExpansion.rateDifference_positive F K2 M2 q.1)
            · exact TaylorSeries.positive_nil
          · exact BandExpansion.backgroundIncrement_positive K2 l
        have hexpLower1 : TaylorSeries.LowerBound 0 (TaylorSeries.expSubOne M1 X1) :=
          TaylorSeries.lowerBound_expSubOne hpositive1.lowerBound
        have hexpLower2 : TaylorSeries.LowerBound 0 (TaylorSeries.expSubOne M2 X2) :=
          TaylorSeries.lowerBound_expSubOne hpositive2.lowerBound
        have hexp : TaylorSeries.CoefficientsEqBelow v (min M1 M2)
            (TaylorSeries.expSubOne M1 X1) (TaylorSeries.expSubOne M2 X2) :=
          TaylorSeries.CoefficientsEqBelow.expSubOne v (min M1 M2) M1 M2 X1 X2
            (min_le_left _ _) (min_le_right _ _) hpositive1 hpositive2 hX
        have hscale : TaylorSeries.LowerBound 0
            ([(0, BandExpansion.dependentScale F l)] : TaylorSeries m (d + 1)) := by
          intro p hp
          simp only [List.mem_singleton] at hp
          subst hp
          exact le_rfl
        have hscalestable : TaylorSeries.CoefficientsEqBelow v (min M1 M2)
            ([(0, BandExpansion.dependentScale F l)] : TaylorSeries m (d + 1))
            [(0, BandExpansion.dependentScale F l)] := by
          intro c hc
          rfl
        exact TaylorSeries.CoefficientsEqBelow.mulTrunc v (min M1 M2) M1 M2 0 0
          [(0, BandExpansion.dependentScale F l)]
          [(0, BandExpansion.dependentScale F l)]
          (TaylorSeries.expSubOne M1 X1) (TaylorSeries.expSubOne M2 X2)
          (min_le_left _ _) (min_le_right _ _)
          hscale hscale hexpLower1 hexpLower2
          (by simpa using hscalestable) (by simpa using hexp)

end Hilbert16.ExponentialMonomial
