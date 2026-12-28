import Hilbert16.AdditiveA.InfiniteConstruction
import Hilbert16.AdditivePrimitives.ParametricContinuity
import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.AdditivePrimitives.RadialEstimates
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.FormalRadialWordJet
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialWordPartial
import Hilbert16.Blueprint.PrimitiveModels
/-! # Regularity of formal truncation jets on the half-line -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.AdditivePrimitives
open scoped Topology BigOperators Interval

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A}

private def formalWordJetAtZero (B : FormalSlowPrimitives A) (i k J : ℕ)
    (word : List (Fin (S.count + 1 + p))) (q w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  complexProfileJet word (formalWord B i k J q w) (zeroPositiveArguments S z)

private def formalWordDerivativeJetAtZero (B : FormalSlowPrimitives A) (e : Fin length)
    (k J : ℕ) (word : List (Fin (S.count + 1 + p))) (q w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  complexProfileJet word (formalWordDeriv B e k J q w) (zeroPositiveArguments S z)

private theorem formalWordDeriv_paramAnalytic (C : RadialSlowCoefficients A B D)
    (e : Fin length) {k : ℕ} (hek : e.val < k) (hk : k ≤ length) (J : ℕ)
    {q R : ℝ} (hq : C.threshold < q) (hR : 4 * q < R) :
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
  refine ⟨fun s hs => ?_, ?_⟩
  · have hfun : formalWordDeriv B e k J q s =
        fun z => radialIntegrand C q R e
          (fun w y => formalWord B (e.val + 1) k J q w y) s z -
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

private theorem formalWordJet_analyticOnNhd (C : RadialSlowCoefficients A B D)
    {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) (J : ℕ)
    (word : List (Fin (S.count + 1 + p))) {q w : ℝ} (hq : 0 < q) (hqw : q ≤ w) :
    AnalyticOnNhd ℂ (formalWordJetAtZero B i k J word q w) C.zeroProfileBox := by
  intro z hz
  have hJ := analyticOnNhd_jet
    (analyticOnNhd_formalWord C hik hk J hq hqw le_rfl) word
  exact (hJ _ (zeroPos_mem_box C hz w)).comp (analyticAt_zeroPositiveArguments z)

private theorem formalWordDerivativeJet_analyticOnNhd
    (C : RadialSlowCoefficients A B D) (e : Fin length) {k : ℕ}
    (hek : e.val < k) (hk : k ≤ length) (J : ℕ)
    (word : List (Fin (S.count + 1 + p))) {q w : ℝ}
    (hq : C.threshold < q) (hqw : q ≤ w) :
    AnalyticOnNhd ℂ (formalWordDerivativeJetAtZero B e k J word q w) C.zeroProfileBox := by
  intro z hz
  set R := max (w + 1) (4 * q + 1)
  have hR : 4 * q < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hwR : w ≤ R := le_trans (by linarith) (le_max_left _ _)
  have hJ := analyticOnNhd_jet
    ((formalWordDeriv_paramAnalytic C e hek hk J hq hR).analytic w ⟨hqw, hwR⟩) word
  exact (hJ _ (zeroPos_mem_box C hz R)).comp (analyticAt_zeroPositiveArguments z)

private theorem formalWordJet_halfLine_continuous (C : RadialSlowCoefficients A B D)
    {F : ℝ → ComplexSpace (S.count + 1 + p) → ℂ} {q : ℝ}
    (h : ∀ R, q < R → ContinuousOn
      (fun x : ℝ × ComplexSpace (S.count + 1 + p) => F x.1 x.2)
      (Icc q R ×ˢ C.zeroProfileBox)) :
    ContinuousOn (fun x : ℝ × ComplexSpace (S.count + 1 + p) => F x.1 x.2)
      (Ici q ×ˢ C.zeroProfileBox) := by
  intro x hx
  have hxq : q ≤ x.1 := hx.1
  have hR : q < x.1 + 1 := by linarith
  have hloc : Icc q (x.1 + 1) ×ˢ C.zeroProfileBox ∈
      𝓝[Ici q ×ˢ C.zeroProfileBox] x := by
    refine mem_nhdsWithin.2 ⟨Iio (x.1 + 1) ×ˢ univ, isOpen_Iio.prod isOpen_univ,
      ⟨by simp, mem_univ _⟩, ?_⟩
    rintro ⟨t, y⟩ ⟨⟨ht, _⟩, hta, hy⟩
    exact ⟨⟨hta, le_of_lt ht⟩, hy⟩
  have hxR : x.1 ≤ x.1 + 1 := by linarith
  exact ((h _ hR).continuousWithinAt ⟨⟨hxq, hxR⟩, hx.2⟩).mono_of_mem_nhdsWithin hloc

private theorem formalWordJet_continuousOn (C : RadialSlowCoefficients A B D)
    {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) (J : ℕ)
    (word : List (Fin (S.count + 1 + p))) {q : ℝ} (hq : 0 < q) :
    ContinuousOn
      (fun x : ℝ × ComplexSpace (S.count + 1 + p) =>
        formalWordJetAtZero B i k J word q x.1 x.2)
      (Ici q ×ˢ C.zeroProfileBox) := by
  refine formalWordJet_halfLine_continuous C fun R hqR => ?_
  have hc := (paramAnalytic_formalWord C hik hk J hq (R := R)).continuousOn_jet
    (isOpen_coefBox C R) word
  refine hc.comp (continuousOn_fst.prodMk
    (continuous_zeroPositiveArguments.comp_continuousOn continuousOn_snd)) ?_
  intro x hx
  exact ⟨hx.1, zeroPos_mem_box C hx.2 R⟩

private theorem formalWordDerivativeJet_continuousOn
    (C : RadialSlowCoefficients A B D) (e : Fin length) {k : ℕ}
    (hek : e.val < k) (hk : k ≤ length) (J : ℕ)
    (word : List (Fin (S.count + 1 + p))) {q : ℝ} (hq : C.threshold < q) :
    ContinuousOn
      (fun x : ℝ × ComplexSpace (S.count + 1 + p) =>
        formalWordDerivativeJetAtZero B e k J word q x.1 x.2)
      (Ici q ×ˢ C.zeroProfileBox) := by
  refine formalWordJet_halfLine_continuous C fun R hqR => ?_
  set R' := max R (4 * q + 1)
  have hR' : 4 * q < R' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hc := ((formalWordDeriv_paramAnalytic C e hek hk J hq hR').continuousOn_jet
    (isOpen_coefBox C R') word).mono
      (prod_mono (Icc_subset_Icc le_rfl (le_max_left _ _)) le_rfl)
  refine hc.comp (continuousOn_fst.prodMk
    (continuous_zeroPositiveArguments.comp_continuousOn continuousOn_snd)) ?_
  intro x hx
  exact ⟨hx.1, zeroPos_mem_box C hx.2 R'⟩

private theorem formalWordJet_eq_integral (C : RadialSlowCoefficients A B D)
    (e : Fin length) {k : ℕ} (hek : e.val < k) (hk : k ≤ length) (J : ℕ)
    (word : List (Fin (S.count + 1 + p))) {q s : ℝ}
    (hq : C.threshold < q) (hqs : q ≤ s)
    {y : ComplexSpace (S.count + 1 + p)} (hy : y ∈ C.zeroProfileBox) :
    formalWordJetAtZero B e.val k J word q s y =
      formalWordJetAtZero B e.val k J word q q y +
        ∫ τ in q..s, formalWordDerivativeJetAtZero B e k J word q τ y := by
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  set R := max (s + 1) (4 * q + 1)
  have hR : 4 * q < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hsR : s ≤ R := le_trans (by linarith) (le_max_left _ _)
  have hU := isOpen_coefBox C R
  have hP := (formalWordDeriv_paramAnalytic C e hek hk J hq hR).mono le_rfl hsR
  have hpoint : ∀ z ∈ C.box R, formalWord B e.val k J q s z =
      (fun z => formalWord B e.val k J q q z +
        ∫ τ in q..s, formalWordDeriv B e k J q τ z) z := by
    intro z hz
    change formalWord B e.val k J q s z = formalWord B e.val k J q q z +
      ∫ τ in q..s, formalWordDeriv B e k J q τ z
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ => formalWord B e.val k J q τ z)]
    · ring
    · intro τ hτ
      rw [uIcc_of_le hqs] at hτ
      exact hasDerivAt_formalWord C e hek hk J hq0 hτ.1 (hτ.2.trans hsR) hz
    · exact (hP.continuousOn_slice hz).intervalIntegrable_of_Icc hqs
  have hW := analyticOnNhd_formalWord C hek.le hk J hq0 le_rfl
    (hqs.trans hsR) (R := R)
  let H : ComplexSpace (S.count + 1 + p) → ℂ := fun z =>
    ∫ τ in q..s, formalWordDeriv B e k J q τ z
  have hH : AnalyticOnNhd ℂ H (C.box R) := by
    simpa only [H] using hP.analyticOnNhd_integral hU hqs
  have hz : zeroPositiveArguments S y ∈ C.box R := zeroPos_mem_box C hy R
  unfold formalWordJetAtZero formalWordDerivativeJetAtZero
  calc
    complexProfileJet word (formalWord B e.val k J q s) (zeroPositiveArguments S y) =
        complexProfileJet word (formalWord B e.val k J q q + H) (zeroPositiveArguments S y) := by
          exact complexProfileJet_congr hU
            (fun z hz' => by simpa only [H, Pi.add_apply] using hpoint z hz')
            word _ hz
    _ = complexProfileJet word (formalWord B e.val k J q q) (zeroPositiveArguments S y) +
          complexProfileJet word H (zeroPositiveArguments S y) :=
      complexProfileJet_add hU hW hH word _ hz
    _ = complexProfileJet word (formalWord B e.val k J q q) (zeroPositiveArguments S y) +
          ∫ τ in q..s, complexProfileJet word
            (formalWordDeriv B e k J q τ) (zeroPositiveArguments S y) := by
          rw [hP.jet_integral hU hqs word hz]

private theorem formalWordJet_hasDerivAt (C : RadialSlowCoefficients A B D)
    (e : Fin length) {k : ℕ} (hek : e.val < k) (hk : k ≤ length) (J : ℕ)
    (word : List (Fin (S.count + 1 + p))) {q w : ℝ}
    (hq : C.threshold < q) (hqw : q < w)
    {y : ComplexSpace (S.count + 1 + p)} (hy : y ∈ C.zeroProfileBox) :
    HasDerivAt (fun s => formalWordJetAtZero B e.val k J word q s y)
      (formalWordDerivativeJetAtZero B e k J word q w y) w := by
  have hc : ContinuousOn (fun τ => formalWordDerivativeJetAtZero B e k J word q τ y)
      (Ici q) := by
    have hjoint := formalWordDerivativeJet_continuousOn
      (C := C) e hek hk J word (q := q) hq
    have hmap : ContinuousOn (fun τ : ℝ => (τ, y)) (Ici q) := by
      fun_prop
    have hmaps : ∀ τ ∈ Ici q, (τ, y) ∈ Ici q ×ˢ C.zeroProfileBox := by
      intro τ hτ
      exact ⟨hτ, hy⟩
    have hcomp := hjoint.comp hmap hmaps
    change ContinuousOn (fun τ : ℝ => formalWordDerivativeJetAtZero B e k J word q τ y)
      (Ici q) at hcomp
    exact hcomp
  have heq : (fun s => formalWordJetAtZero B e.val k J word q q y +
      ∫ τ in q..s, formalWordDerivativeJetAtZero B e k J word q τ y) =ᶠ[𝓝 w]
      fun s => formalWordJetAtZero B e.val k J word q s y := by
    filter_upwards [Ioi_mem_nhds hqw] with s hs
    exact (formalWordJet_eq_integral C e hek hk J word hq hs.le hy).symm
  have hint : IntervalIntegrable
      (fun τ => formalWordDerivativeJetAtZero B e k J word q τ y) volume q w :=
    (hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hqw.le
  have hmeas : StronglyMeasurableAtFilter
      (fun τ => formalWordDerivativeJetAtZero B e k J word q τ y) (𝓝 w) :=
    (hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi w hqw
  have hca : ContinuousAt
      (fun τ => formalWordDerivativeJetAtZero B e k J word q τ y) w :=
    hc.continuousAt (Ici_mem_nhds hqw)
  exact HasDerivAt.congr_of_eventuallyEq
    ((intervalIntegral.integral_hasDerivAt_right hint hmeas hca).const_add _)
    heq.symm

private theorem radialWordJet_eq_formalWordJet (C : RadialSlowCoefficients A B D)
    {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) (J : ℕ)
    (word : List (Fin (S.count + 1 + p))) {q w : ℝ} (hq : 0 < q) (hqw : q ≤ w)
    {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.zeroProfileBox) :
    formalRadialWordJet B i k J word q w z = formalWordJetAtZero B i k J word q w z := by
  unfold formalRadialWordJet formalWordJetAtZero
  exact complexProfileJet_congr (isOpen_coefBox C w)
    (fun y hy => radialWordPartial_eq C hik hk J hq hqw le_rfl hy)
    word _ (zeroPos_mem_box C hz w)

/- The formal truncations and their radial derivatives have regular jets on each
bounded radial interval. The radial and formal truncations agree on the open
coefficient boxes, so their jets agree there as well. -/
/-- Formal truncation jets at zero positive profiles are jointly continuous
and analytic on the half-line; their radial derivatives are the jets of the
explicit formal derivative. Source: `06-additive.tex:978–1002`. -/
theorem formal_jet_regularity (C : RadialSlowCoefficients A B D) {i k : ℕ} (hik : i ≤ k)
    (hk : k ≤ length) (J : ℕ) (word : List (Fin (S.count + 1 + p))) {q : ℝ}
    (hq : C.threshold < q) :
    ContinuousOn (fun x : ℝ × ComplexSpace (S.count + 1 + p) =>
        formalRadialWordJet B i k J word q x.1 x.2) (Ici q ×ˢ C.zeroProfileBox) ∧
    (∀ w, q ≤ w → AnalyticOnNhd ℂ (formalRadialWordJet B i k J word q w) C.zeroProfileBox) ∧
    ∀ e : Fin length, e.val = i → i < k →
      ContinuousOn (fun x : ℝ × ComplexSpace (S.count + 1 + p) =>
          formalJetDerivative B e k J word q x.1 x.2) (Ici q ×ˢ C.zeroProfileBox) ∧
      (∀ w, q ≤ w → AnalyticOnNhd ℂ (formalJetDerivative B e k J word q w) C.zeroProfileBox) ∧
      ∀ w z, q < w → z ∈ C.zeroProfileBox →
        HasDerivAt (fun s => formalRadialWordJet B i k J word q s z)
          (formalJetDerivative B e k J word q w z) w := by
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  have hformal := formalWordJet_continuousOn C hik hk J word hq0
  have hradial : ContinuousOn
      (fun x : ℝ × ComplexSpace (S.count + 1 + p) =>
        formalRadialWordJet B i k J word q x.1 x.2) (Ici q ×ˢ C.zeroProfileBox) := by
    refine ContinuousOn.congr hformal ?_
    intro x hx
    exact radialWordJet_eq_formalWordJet C hik hk J word hq0 hx.1 hx.2
  refine ⟨hradial, ?_, ?_⟩
  · intro w hqw
    have hA := formalWordJet_analyticOnNhd C hik hk J word hq0 hqw
    refine hA.congr (isOpen_zeroProfileBox C) ?_
    intro z hz
    exact (radialWordJet_eq_formalWordJet C hik hk J word hq0 hqw hz).symm
  · intro e hei hek
    subst i
    have hcont := formalWordDerivativeJet_continuousOn C e hek hk J word hq
    have hradial : ContinuousOn
        (fun x : ℝ × ComplexSpace (S.count + 1 + p) =>
          formalJetDerivative B e k J word q x.1 x.2) (Ici q ×ˢ C.zeroProfileBox) := by
      exact hcont
    refine ⟨hradial, ?_, ?_⟩
    · intro w hqw
      exact formalWordDerivativeJet_analyticOnNhd C e hek hk J word hq hqw
    · intro w z hqw hz
      have hderiv := formalWordJet_hasDerivAt C e hek hk J word hq hqw hz
      have heq : (fun s => formalRadialWordJet B e.val k J word q s z) =ᶠ[𝓝 w]
          fun s => formalWordJetAtZero B e.val k J word q s z := by
        filter_upwards [Ioi_mem_nhds hqw] with s hs
        exact radialWordJet_eq_formalWordJet C hek.le hk J word hq0 hs.le hz
      exact hderiv.congr_of_eventuallyEq heq

end Hilbert16.AdditiveA
