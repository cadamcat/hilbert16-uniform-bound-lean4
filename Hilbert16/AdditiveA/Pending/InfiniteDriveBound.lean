import Hilbert16.AdditiveA.InfiniteConstruction
import Hilbert16.AdditivePrimitives.RadialBounds
import Hilbert16.AdditivePrimitives.RadialEstimates
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.FormalRadialWordJet
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteRadialCoefficientJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteWordJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.SelectedJetWord
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.PrimitiveModels
/-! # Propagating jet bounds through the differentiated triangular equation -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.AdditivePrimitives
open scoped Topology BigOperators

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} {C : RadialSlowCoefficients A B D}

/- Proof sketch. `norm_mul`, `norm_sum_le`; `‖radialPower (A.degree e) t / t‖ = t^(d_e - 1)`
(`norm_radialPower`, `RadialSlow.lean:579`; `t ≥ q > 1`). For each subset `s`:
`T.bounded q e (selectedJetWord word s) t z` (`selectedJetWord_length_le`, `q ≤ t`) gives
`≤ T.constant · t^(w_s)`; `hU` at the complement gives `K · t^(d' + w_{sᶜ} - J) · ℓ^length`.
Exponents: `d_e + d' = slowWordDegree e k` (`slowWordDegree_cons`), `w_s + w_{sᶜ} = w`
(`radialJetWeight_selected`), combine with `Real.rpow_add`. The number of subsets is
`2^word.length ≤ 2^D` (`Finset.card_powerset`). -/
/-- A jet bound for the previous infinite jets minus their formal
truncations propagates through the differentiated triangular equation with
one more inverse power. Source: `06-additive.tex:978–994`. -/
theorem infinite_drive_bound (T : InfiniteRadialCoefficientJets C) (U : InfiniteWordJets S p)
    (e : Fin length) {k : ℕ} (hek : e.val < k) (J : ℕ) {word : List (Fin (S.count + 1 + p))}
    (hword : word.length ≤ D) {q t K : ℝ} (hq : C.threshold < q) (hqt : q ≤ t)
    {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.zeroProfileBox) (hK : 0 ≤ K)
    (hU : ∀ word' : List (Fin (S.count + 1 + p)), word'.length ≤ D →
      ‖U (e.val + 1) k word' q t z - formalRadialWordJet B (e.val + 1) k J word' q t z‖ ≤
        K * (t ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) + (radialJetWeight S word' : ℝ) - J) *
          logWeight q t ^ length)) :
    ‖radialPower (A.degree e) t / (t : ℂ) *
      ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
        T.value q e (selectedJetWord word s) t z *
          (U (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q t z -
            formalRadialWordJet B (e.val + 1) k J (selectedJetWord word (Finset.univ \ s)) q t z)‖ ≤
      2 ^ D * T.constant * K *
        (t ^ ((slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ) - J - 1) *
          logWeight q t ^ length) := by
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  have ht0 : 0 < t := hq0.trans_le hqt
  have hlog : 0 ≤ logWeight q t ^ length :=
    pow_nonneg (zero_le_one.trans (one_le_logWeight hq0 hqt)) _
  set Q : ℝ := T.constant * K *
    (t ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) +
      (radialJetWeight S word : ℝ) - J) * logWeight q t ^ length) with hQdef
  have hprod : ∀ s : Finset (Fin word.length),
      ‖T.value q e (selectedJetWord word s) t z‖ *
        ‖U (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q t z -
          formalRadialWordJet B (e.val + 1) k J (selectedJetWord word (Finset.univ \ s)) q t z‖ ≤ Q := by
    intro s
    have hT := T.bounded q e (selectedJetWord word s) t z hq
      ((selectedJetWord_length_le word s).trans hword) hqt hz
    have hU' := hU (selectedJetWord word (Finset.univ \ s))
      ((selectedJetWord_length_le word _).trans hword)
    have hweights := radialJetWeight_selected (S := S) (p := p) word s
    have hpow :
        Real.rpow t (radialJetWeight S (selectedJetWord word s) : ℝ) *
          t ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) +
            (radialJetWeight S (selectedJetWord word (Finset.univ \ s)) : ℝ) - J) =
        t ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) +
          (radialJetWeight S word : ℝ) - J) := by
      rw [show Real.rpow t (radialJetWeight S (selectedJetWord word s) : ℝ) =
        t ^ (radialJetWeight S (selectedJetWord word s) : ℝ) from rfl]
      rw [← Real.rpow_add ht0]
      congr 1
      have hw : (radialJetWeight S (selectedJetWord word s) : ℝ) +
          (radialJetWeight S (selectedJetWord word (Finset.univ \ s)) : ℝ) =
          (radialJetWeight S word : ℝ) := by exact_mod_cast hweights
      linarith [hw]
    calc
      _ ≤ (T.constant * Real.rpow t (radialJetWeight S (selectedJetWord word s) : ℝ)) *
          (K * (t ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) +
            (radialJetWeight S (selectedJetWord word (Finset.univ \ s)) : ℝ) - J) *
            logWeight q t ^ length)) :=
        mul_le_mul hT hU' (norm_nonneg _) (mul_nonneg T.constant_positive.le
          (Real.rpow_nonneg ht0.le _))
      _ = Q := by
        rw [hQdef]
        calc
          T.constant * Real.rpow t (radialJetWeight S (selectedJetWord word s) : ℝ) *
              (K * (t ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) +
                (radialJetWeight S (selectedJetWord word (Finset.univ \ s)) : ℝ) - J) *
                logWeight q t ^ length)) =
              T.constant * K * ((Real.rpow t
                (radialJetWeight S (selectedJetWord word s) : ℝ) *
                t ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) +
                  (radialJetWeight S (selectedJetWord word (Finset.univ \ s)) : ℝ) - J)) *
                logWeight q t ^ length) := by ring
          _ = T.constant * K * (t ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) +
                (radialJetWeight S word : ℝ) - J) * logWeight q t ^ length) := by
            rw [hpow]
  have hQ0 : 0 ≤ Q := by
    rw [hQdef]
    exact mul_nonneg (mul_nonneg T.constant_positive.le hK)
      (mul_nonneg (Real.rpow_nonneg ht0.le _) hlog)
  have hsum :
      ‖∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
        T.value q e (selectedJetWord word s) t z *
          (U (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q t z -
            formalRadialWordJet B (e.val + 1) k J (selectedJetWord word (Finset.univ \ s)) q t z)‖ ≤
        (2 : ℝ) ^ word.length * Q := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
          ‖T.value q e (selectedJetWord word s) t z *
            (U (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q t z -
              formalRadialWordJet B (e.val + 1) k J (selectedJetWord word (Finset.univ \ s)) q t z)‖
        ≤ ∑ _s ∈ (Finset.univ : Finset (Fin word.length)).powerset, Q :=
          Finset.sum_le_sum fun s _ => by rw [norm_mul]; exact hprod s
      _ = (2 : ℝ) ^ word.length * Q := by
        rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  have h2D : (2 : ℝ) ^ word.length ≤ (2 : ℝ) ^ D :=
    pow_le_pow_right₀ (by norm_num) hword
  have hpowFinal :
      t ^ ((A.degree e : ℝ) - 1) *
        t ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) +
          (radialJetWeight S word : ℝ) - J) =
      t ^ ((slowWordDegree A.degree e.val k : ℝ) +
        (radialJetWeight S word : ℝ) - J - 1) := by
    rw [← Real.rpow_add ht0, slowWordDegree_cons A.degree e hek]
    congr 1
    push_cast
    ring
  rw [norm_mul, norm_radialPower_div ht0]
  calc
    t ^ ((A.degree e : ℝ) - 1) *
        ‖∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
          T.value q e (selectedJetWord word s) t z *
            (U (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q t z -
              formalRadialWordJet B (e.val + 1) k J (selectedJetWord word (Finset.univ \ s)) q t z)‖
      ≤ t ^ ((A.degree e : ℝ) - 1) * ((2 : ℝ) ^ word.length * Q) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg ht0.le _)
    _ ≤ t ^ ((A.degree e : ℝ) - 1) * ((2 : ℝ) ^ D * Q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2D hQ0)
          (Real.rpow_nonneg ht0.le _)
    _ = 2 ^ D * T.constant * K *
        (t ^ ((slowWordDegree A.degree e.val k : ℝ) +
          (radialJetWeight S word : ℝ) - J - 1) * logWeight q t ^ length) := by
      rw [hQdef]
      calc
        t ^ ((A.degree e : ℝ) - 1) *
            ((2 : ℝ) ^ D * (T.constant * K *
              (t ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) +
                (radialJetWeight S word : ℝ) - J) * logWeight q t ^ length))) =
            (2 : ℝ) ^ D * T.constant * K *
              ((t ^ ((A.degree e : ℝ) - 1) *
                t ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) +
                  (radialJetWeight S word : ℝ) - J)) * logWeight q t ^ length) := by ring
        _ = (2 : ℝ) ^ D * T.constant * K *
              (t ^ ((slowWordDegree A.degree e.val k : ℝ) +
                (radialJetWeight S word : ℝ) - J - 1) * logWeight q t ^ length) := by
          rw [hpowFinal]
        _ = _ := by ring

end Hilbert16.AdditiveA
