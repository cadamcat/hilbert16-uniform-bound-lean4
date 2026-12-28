import Hilbert16.AdditiveA.InfiniteConstruction
import Hilbert16.AdditiveA.Pending.FormalJetRegularity
import Hilbert16.AdditivePrimitives.ParametricContinuity
import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.AdditivePrimitives.RadialEstimates
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteRadialCoefficientJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteWordDerivative
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteWordJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.SelectedJetWord
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.PrimitiveModels
/-! # Regularity of the residual integrand -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.AdditivePrimitives
open scoped Topology BigOperators

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} {C : RadialSlowCoefficients A B D}

private theorem paramAnalytic_formalWordDeriv
    (C : RadialSlowCoefficients A B D) (e : Fin length) {k : ℕ}
    (hek : e.val < k) (hk : k ≤ length) (J : ℕ) {q R : ℝ}
    (hq : C.threshold < q) (hR : 4 * q < R) :
    ParamAnalytic (C.box R) (fun s z => formalWordDeriv B e k J q s z) q R := by
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  have h1 := paramAnalytic_radialIntegrand C hq hR e
    (paramAnalytic_formalWord C (i := e.val + 1) (k := k) (by omega) hk J hq0 (R := R))
  have h2 := paramAnalytic_formalResidual C e hek hk J hq hR
  have heq : ∀ s z, formalWordDeriv B e k J q s z =
      radialIntegrand C q R e (fun w y => formalWord B (e.val + 1) k J q w y) s z -
        formalResidual C e k J q R s z := by
    intro s z
    rw [← formalResidual_eq C e hek J q R s z]
    ring
  refine ⟨?_, ?_⟩
  · intro s hs
    have hfun : formalWordDeriv B e k J q s = fun z =>
        radialIntegrand C q R e (fun w y => formalWord B (e.val + 1) k J q w y) s z -
          formalResidual C e k J q R s z := funext (heq s)
    rw [hfun]
    exact (h1.analytic s hs).sub (h2.analytic s hs)
  · have hfun : (fun p : ℝ × ComplexSpace (S.count + 1 + p) =>
        formalWordDeriv B e k J q p.1 p.2) =
      fun p => radialIntegrand C q R e
          (fun w y => formalWord B (e.val + 1) k J q w y) p.1 p.2 -
        formalResidual C e k J q R p.1 p.2 := funext fun p => heq p.1 p.2
    rw [hfun]
    exact h1.continuous.sub h2.continuous

private theorem formalJetDerivative_analytic
    (C : RadialSlowCoefficients A B D) (e : Fin length) {k : ℕ}
    (hek : e.val < k) (hk : k ≤ length) (J : ℕ)
    (word : List (Fin (S.count + 1 + p))) {q t : ℝ}
    (hq : C.threshold < q) (hqt : q ≤ t) :
    AnalyticOnNhd ℂ (formalJetDerivative B e k J word q t) C.zeroProfileBox := by
  let R := max (t + 1) (4 * q + 1)
  have hR : 4 * q < R := by
    dsimp [R]
    calc 4 * q < 4 * q + 1 := by linarith
      _ ≤ max (t + 1) (4 * q + 1) := le_max_right _ _
  have htR : t ≤ R := by
    dsimp [R]
    exact le_trans (by linarith) (le_max_left _ _)
  have hP := paramAnalytic_formalWordDeriv C e hek hk J hq hR
  have hJ := analyticOnNhd_jet (hP.analytic t ⟨hqt, htR⟩) word
  intro z hz
  unfold formalJetDerivative
  exact (hJ _ (zeroPos_mem_box C hz R)).comp (analyticAt_zeroPositiveArguments z)

private theorem continuousOn_halfLine
    (C : RadialSlowCoefficients A B D) {q : ℝ}
    {F : ℝ → ComplexSpace (S.count + 1 + p) → ℂ}
    (hF : ∀ R, q < R →
      ContinuousOn (fun x : ℝ × ComplexSpace (S.count + 1 + p) => F x.1 x.2)
        (Icc q R ×ˢ C.zeroProfileBox)) :
    ContinuousOn (fun x : ℝ × ComplexSpace (S.count + 1 + p) => F x.1 x.2)
      (Ici q ×ˢ C.zeroProfileBox) := by
  intro x hx
  have hR : q < x.1 + 1 := by linarith [Set.mem_Ici.mp hx.1]
  have hloc : Icc q (x.1 + 1) ×ˢ C.zeroProfileBox ∈
      𝓝[Ici q ×ˢ C.zeroProfileBox] x := by
    refine mem_nhdsWithin.2 ⟨Iio (x.1 + 1) ×ˢ univ, isOpen_Iio.prod isOpen_univ,
      ⟨by simp, mem_univ _⟩, ?_⟩
    rintro ⟨t, y⟩ ⟨⟨ht, _⟩, hta, hy⟩
    exact ⟨⟨Set.mem_Ici.mp hta, le_of_lt (Set.mem_Iio.mp ht)⟩, hy⟩
  exact ((hF (x.1 + 1) hR).continuousWithinAt
    ⟨⟨Set.mem_Ici.mp hx.1, by linarith [Set.mem_Ici.mp hx.1]⟩, hx.2⟩).mono_of_mem_nhdsWithin hloc

private theorem formalJetDerivative_continuousOn
    (C : RadialSlowCoefficients A B D) (e : Fin length) {k : ℕ}
    (hek : e.val < k) (hk : k ≤ length) (J : ℕ)
    (word : List (Fin (S.count + 1 + p))) {q : ℝ}
    (hq : C.threshold < q) :
    ContinuousOn (fun x : ℝ × ComplexSpace (S.count + 1 + p) =>
      formalJetDerivative B e k J word q x.1 x.2)
      (Ici q ×ˢ C.zeroProfileBox) := by
  apply continuousOn_halfLine C
  intro R hqR
  let R' := max R (4 * q + 1)
  have hR' : 4 * q < R' := by
    dsimp [R']
    calc 4 * q < 4 * q + 1 := by linarith
      _ ≤ max R (4 * q + 1) := le_max_right _ _
  have hP := paramAnalytic_formalWordDeriv C e hek hk J hq hR'
  have hc := hP.continuousOn_jet (isOpen_coefBox C R') word
  change ContinuousOn (fun x : ℝ × ComplexSpace (S.count + 1 + p) =>
      complexProfileJet word (formalWordDeriv B e k J q x.1)
        (zeroPositiveArguments S x.2)) (Icc q R ×ˢ C.zeroProfileBox)
  exact hc.comp
    (continuousOn_fst.prodMk
      (continuous_zeroPositiveArguments.comp_continuousOn continuousOn_snd))
    (fun x hx => ⟨⟨hx.1.1, le_trans hx.1.2 (le_max_left _ _)⟩,
      zeroPos_mem_box C hx.2 R'⟩)

/-- The residual integrand is jointly continuous on the half-line and
analytic in the remaining slots once the previous infinite jets are.
Source: `06-additive.tex:978–994`. -/
theorem infiniteIntegrand_regular (T : InfiniteRadialCoefficientJets C) (U : InfiniteWordJets S p)
    (e : Fin length) {k : ℕ} (hek : e.val < k) (hk : k ≤ length)
    {word : List (Fin (S.count + 1 + p))} (hword : word.length ≤ D) {q : ℝ}
    (hq : C.threshold < q)
    (hU : ∀ word' : List (Fin (S.count + 1 + p)), word'.length ≤ D →
      ContinuousOn (fun x : ℝ × ComplexSpace (S.count + 1 + p) =>
        U (e.val + 1) k word' q x.1 x.2) (Ici q ×ˢ C.zeroProfileBox) ∧
      ∀ w, q ≤ w → AnalyticOnNhd ℂ (U (e.val + 1) k word' q w) C.zeroProfileBox) :
    ContinuousOn (fun x : ℝ × ComplexSpace (S.count + 1 + p) =>
      infiniteIntegrand T U e k word q x.1 x.2) (Ici q ×ˢ C.zeroProfileBox) ∧
    ∀ t, q ≤ t → AnalyticOnNhd ℂ (infiniteIntegrand T U e k word q t) C.zeroProfileBox := by
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  have hdomain : ∀ x ∈ Ici q ×ˢ C.zeroProfileBox, 0 < x.1 :=
    fun x hx => hq0.trans_le (Set.mem_Ici.mp hx.1)
  have hsumCont : ContinuousOn
      (fun x : ℝ × ComplexSpace (S.count + 1 + p) =>
        ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
          T.value q e (selectedJetWord word s) x.1 x.2 *
            U (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q x.1 x.2)
      (Ici q ×ˢ C.zeroProfileBox) := by
    refine continuousOn_finset_sum _ fun s hs => ?_
    have hslen : (selectedJetWord word s).length ≤ D :=
      (selectedJetWord_length_le word s).trans hword
    have hcomplen : (selectedJetWord word (Finset.univ \ s)).length ≤ D :=
      (selectedJetWord_length_le word (Finset.univ \ s)).trans hword
    exact (T.continuous q e (selectedJetWord word s) hq hslen).mul
      (hU (selectedJetWord word (Finset.univ \ s)) hcomplen).1
  have hformalCont := formalJetDerivative_continuousOn C e hek hk
    (infiniteOrder A D) word hq
  refine ⟨?_, ?_⟩
  · have hfactor : ContinuousOn
        (fun x : ℝ × ComplexSpace (S.count + 1 + p) =>
          radialPower (A.degree e) x.1 / (x.1 : ℂ))
        (Ici q ×ˢ C.zeroProfileBox) := by
      refine ContinuousOn.div
        ((continuousOn_radialPower _).comp continuousOn_fst hdomain)
        (Complex.continuous_ofReal.comp_continuousOn continuousOn_fst) ?_
      intro x hx
      exact Complex.ofReal_ne_zero.mpr (hdomain x hx).ne'
    change ContinuousOn
      (fun x : ℝ × ComplexSpace (S.count + 1 + p) =>
        radialPower (A.degree e) x.1 / (x.1 : ℂ) *
          (∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
            T.value q e (selectedJetWord word s) x.1 x.2 *
              U (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q x.1 x.2) -
          formalJetDerivative B e k (infiniteOrder A D) word q x.1 x.2)
      (Ici q ×ˢ C.zeroProfileBox)
    exact (hfactor.mul hsumCont).sub hformalCont
  · intro t ht
    have hsum : AnalyticOnNhd ℂ
        (fun z : ComplexSpace (S.count + 1 + p) =>
          ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
            T.value q e (selectedJetWord word s) t z *
              U (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q t z)
        C.zeroProfileBox := by
      simpa only [Finset.sum_fn] using
        (Finset.analyticOnNhd_sum
          ((Finset.univ : Finset (Fin word.length)).powerset)
          (fun s hs => by
            have hslen : (selectedJetWord word s).length ≤ D :=
              (selectedJetWord_length_le word s).trans hword
            have hcomplen : (selectedJetWord word (Finset.univ \ s)).length ≤ D :=
              (selectedJetWord_length_le word (Finset.univ \ s)).trans hword
            exact (T.analytic q e (selectedJetWord word s) t hq hslen ht).mul
              ((hU (selectedJetWord word (Finset.univ \ s)) hcomplen).2 t ht)))
    have hderiv : AnalyticOnNhd ℂ
        (fun z : ComplexSpace (S.count + 1 + p) =>
          infiniteWordDerivative A T.value U e k word q t z) C.zeroProfileBox := by
      unfold infiniteWordDerivative
      exact analyticOnNhd_const.mul hsum
    have hformal := formalJetDerivative_analytic C e hek hk
      (infiniteOrder A D) word hq ht
    change AnalyticOnNhd ℂ
      (fun z : ComplexSpace (S.count + 1 + p) =>
        infiniteWordDerivative A T.value U e k word q t z -
          formalJetDerivative B e k (infiniteOrder A D) word q t z)
      C.zeroProfileBox
    exact hderiv.sub hformal

end Hilbert16.AdditiveA
