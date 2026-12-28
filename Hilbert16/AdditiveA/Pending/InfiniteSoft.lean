import Hilbert16.AdditiveA.InfiniteConstruction
import Hilbert16.AdditivePrimitives.RadialEstimates
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.FormalRadialWordJet
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteRadialCoefficientJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteSlowJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteWordDerivative
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteWordJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.SelectedJetWord
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialWordPartial
import Hilbert16.Blueprint.PrimitiveModels
/-! # Unfolding, empty words and profile independence of the infinite jets -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.AdditivePrimitives

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} {C : RadialSlowCoefficients A B D}

/- Proof sketch. (1) As `radialValue_word` (`AdditivePrimitives/RadialSlow.lean:414`):
write `k - e = d + 1`, so `k - (e + 1) = d` and `k - (d + 1) = e`; rewrite with the
`d + 1` equation of `infiniteSolution` (`dif_pos`), identify the `Fin` index by
`Fin.ext`; the integrand is `infiniteIntegrand T (infiniteValue T)` definitionally,
since `infiniteWordDerivative` only reads `U (e + 1) k`. (2) `k - k = 0`, first equation.
(3) Induction on `k - i`. The formal jet already evaluates at `zeroPositiveArguments S z`
(`zeroPositiveArguments_idem`). For `t ∈ Ioi w` the integrands at `z` and at
`zeroPositiveArguments S z` agree: `T.independent` (selected words are no longer than
`word`, `selectedJetWord_length_le`; `q ≤ t`), the induction hypothesis for the
shorter subword, and idempotence in `formalJetDerivative`; then `setIntegral_congr_fun`. -/
/-- The infinite jets satisfy their defining recursion, are trivial on empty
words, and do not depend on the positive-profile inputs.
Source: `06-additive.tex:978–1002`. -/
theorem infiniteValue_soft (T : InfiniteRadialCoefficientJets C) :
    (∀ (e : Fin length) (k : ℕ), e.val < k → infiniteValue T e.val k = fun word q w z =>
      formalRadialWordJet B e.val k (infiniteOrder A D) word q w z -
        ∫ t in Ioi w, infiniteIntegrand T (infiniteValue T) e k word q t z) ∧
    (∀ i word q w z, infiniteValue T i i word q w z = if word = [] then 1 else 0) ∧
    (∀ i k word q w z, i ≤ k → k ≤ length → word.length ≤ D → C.threshold < q → q ≤ w →
      z ∈ C.zeroProfileBox →
      infiniteValue T i k word q w z = infiniteValue T i k word q w (zeroPositiveArguments S z)) := by
  refine ⟨?_, ?_⟩
  · intro e k hek
    have hgap : k - e.val = (k - e.val - 1) + 1 := by omega
    have hidx : k - (k - e.val - 1 + 1) = e.val := by omega
    have hnext : k - (e.val + 1) = k - e.val - 1 := by omega
    have hU : infiniteSolution T (k - e.val - 1) k =
        infiniteValue T (e.val + 1) k := by
      funext word q w z
      change infiniteSolution T (k - e.val - 1) k word q w z =
        infiniteSolution T (k - (e.val + 1)) k word q w z
      rw [hnext]
    funext word q w z
    change infiniteSolution T (k - e.val) k word q w z = _
    rw [hgap]
    dsimp only [infiniteSolution]
    have hcond : k - (k - e.val - 1 + 1) < length := by
      rw [hidx]
      exact e.isLt
    rw [dif_pos hcond]
    have hfin :
        (⟨k - (k - e.val - 1 + 1), hcond⟩ : Fin length) = e := Fin.ext hidx
    congr 1
    · rw [hidx]
    · rw [hfin]
      simp only [infiniteIntegrand, infiniteWordDerivative]
      rw [hU]
  constructor
  · intro i word q w z
    simp [infiniteValue, infiniteSolution]
  · intro i k word q w z
    induction hgap : k - i using Nat.strong_induction_on generalizing i k word q w z with
    | h n ih =>
      by_cases hn : n = 0
      · intro hik hk hword hq hqw hz
        have hki : k = i := by omega
        subst k
        simp [infiniteValue, infiniteSolution]
      · intro hik hk hword hq hqw hz
        have hnpos : 0 < n := by omega
        have hik' : i < k := by omega
        let d := k - i - 1
        have hd : k - i = d + 1 := by dsimp [d]; omega
        have hidx : k - (d + 1) = i := by dsimp [d]; omega
        have hi : i < length := by omega
        let e : Fin length := ⟨i, hi⟩
        have hz0 : zeroPositiveArguments S z ∈ C.zeroProfileBox :=
          zeroPos_mem_zeroProfileBox (C := C) hz
        have hshort : k - (i + 1) < n := by omega
        have hdshort : d = k - (i + 1) := by dsimp [d]; omega
        have hjet (v : List (Fin (S.count + 1 + p))) (t : ℝ)
            (hv : v.length ≤ D) (ht : q ≤ t) :
            infiniteSolution T d k v q t z =
              infiniteSolution T d k v q t (zeroPositiveArguments S z) := by
          have h := ih (k - (i + 1)) hshort (i + 1) k v q t z
            (by omega) (by omega) hk hv hq ht hz
          change infiniteSolution T (k - (i + 1)) k v q t z =
            infiniteSolution T (k - (i + 1)) k v q t (zeroPositiveArguments S z) at h
          rw [← hdshort] at h
          exact h
        have hderiv (t : ℝ) (ht : t ∈ Ioi w) :
            infiniteWordDerivative A T.value (fun _ _ => infiniteSolution T d k)
                e k word q t z =
              infiniteWordDerivative A T.value (fun _ _ => infiniteSolution T d k)
                e k word q t (zeroPositiveArguments S z) := by
          unfold infiniteWordDerivative
          dsimp only
          have htq : q ≤ t := hqw.trans (le_of_lt ht)
          congr 1
          apply Finset.sum_congr rfl
          intro s hs
          have hcoef := T.independent q e (selectedJetWord word s) t z hq
            ((selectedJetWord_length_le word s).trans hword) htq hz
          have hval := hjet (selectedJetWord word (Finset.univ \ s)) t
            ((selectedJetWord_length_le word (Finset.univ \ s)).trans hword) htq
          change T.value q e (selectedJetWord word s) t z *
              infiniteSolution T d k (selectedJetWord word (Finset.univ \ s)) q t z =
            T.value q e (selectedJetWord word s) t (zeroPositiveArguments S z) *
              infiniteSolution T d k (selectedJetWord word (Finset.univ \ s)) q t
                (zeroPositiveArguments S z)
          rw [hcoef, hval]
        have hintegrand (t : ℝ) (ht : t ∈ Ioi w) :
            infiniteIntegrand T (fun _ _ => infiniteSolution T d k) e k word q t z =
              infiniteIntegrand T (fun _ _ => infiniteSolution T d k) e k word q t
                (zeroPositiveArguments S z) := by
          unfold infiniteIntegrand
          rw [hderiv t ht]
          unfold formalJetDerivative
          rw [zeroPositiveArguments_idem]
        have hint :
            (∫ t in Ioi w, infiniteIntegrand T (fun _ _ => infiniteSolution T d k)
              e k word q t z) =
            (∫ t in Ioi w, infiniteIntegrand T (fun _ _ => infiniteSolution T d k)
              e k word q t (zeroPositiveArguments S z)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          exact hintegrand t ht
        have hformal :
            formalRadialWordJet B i k (infiniteOrder A D) word q w z =
              formalRadialWordJet B i k (infiniteOrder A D) word q w
                (zeroPositiveArguments S z) := by
          simp [formalRadialWordJet, zeroPositiveArguments_idem]
        change infiniteSolution T (k - i) k word q w z =
          infiniteSolution T (k - i) k word q w (zeroPositiveArguments S z)
        rw [hd]
        dsimp only [infiniteSolution]
        have hcond : k - (d + 1) < length := by rw [hidx]; exact hi
        rw [dif_pos hcond]
        have hfin : (⟨k - (d + 1), hcond⟩ : Fin length) = e := Fin.ext hidx
        rw [hfin, hidx]
        rw [hformal, hint]

end Hilbert16.AdditiveA
