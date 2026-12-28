import Hilbert16.AdditiveA.InfiniteConstruction
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.JetLeibniz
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
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.SelectedJetWord
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.NormalizedRadialPrimitives
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialWordPartial
import Hilbert16.Blueprint.PrimitiveModels
/-! # Jets of the finite outer-normalized primitives -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.AdditivePrimitives
open scoped Topology BigOperators

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} {C : RadialSlowCoefficients A B D}

private theorem continuousOn_parametricJet_slice {m : ℕ} {U : Set (ComplexSpace m)}
    {G : ℝ → ComplexSpace m → ℂ} {a b : ℝ}
    (hG : ParamAnalytic U G a b) (hU : IsOpen U) (word : List (Fin m))
    {z : ComplexSpace m} (hz : z ∈ U) :
    ContinuousOn (fun t => complexProfileJet word (G t) z) (Icc a b) := by
  have h := hG.continuousOn_jet hU word
  exact h.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, hz⟩

private theorem finiteValue_eq_radialValue (Y : NormalizedRadialPrimitives C)
    {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) {q R w : ℝ}
    (hq : C.threshold < q) (hR : 4 * q < R) (hw : w ∈ Icc q R)
    {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.box R) :
    Y.value i k q R w z = radialValue C Y.epsilon i k q R w z := by
  have hrec : ∀ n : ℕ, ∀ i k : ℕ, ∀ q R w : ℝ,
      ∀ z : ComplexSpace (S.count + 1 + p), i ≤ k → k ≤ length →
      C.threshold < q → 4 * q < R → w ∈ Icc q R → z ∈ C.box R →
      k - i = n → Y.value i k q R w z = radialValue C Y.epsilon i k q R w z := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i k q R w z hik hk hq hR hw hz hki
      by_cases hik' : i = k
      · subst k
        rw [Y.empty_word i q R w z hk hq hR hw hz]
        simp [radialValue_self]
      · have hiklt : i < k := lt_of_le_of_ne hik hik'
        have hstep : k - (i + 1) < n := by omega
        let e : Fin length := ⟨i, by omega⟩
        let f : ℝ → ℂ := fun t => Y.value i k q R t z - radialValue C Y.epsilon i k q R t z
        have hHas : ∀ x ∈ Ioo q R, HasDerivAt f 0 x := by
          intro x hx
          have hnext : Y.value (i + 1) k q R x z =
              radialValue C Y.epsilon (i + 1) k q R x z := by
            exact ih (k - (i + 1)) hstep (i + 1) k q R x z (by omega) hk hq hR
              (Ioo_subset_Icc_self hx) hz rfl
          have hY := Y.equation e k q R x z hiklt hk hq hR hx hz
          have hV := radialValue_hasDerivAt C Y.epsilon hq hR e hiklt hk hx hz
          have hdiff := hY.sub hV
          have hzero :
              (radialPower (A.degree e) x / (x : ℂ) * C.coefficient q R e x z *
                Y.value (i + 1) k q R x z) -
              (radialPower (A.degree e) x / (x : ℂ) * C.coefficient q R e x z *
                radialValue C Y.epsilon (i + 1) k q R x z) = 0 := by
            rw [hnext]
            ring
          have hdiff' := hdiff.congr_deriv hzero
          exact hdiff'
        have hdiff : DifferentiableOn ℝ f (Ioo q R) := fun x hx =>
          (hHas x hx).differentiableAt.differentiableWithinAt
        have hderiv : EqOn (deriv f) (fun _ => (0 : ℂ)) (Ioo q R) :=
          fun x hx => (hHas x hx).deriv
        obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
          isPreconnected_Ioo hdiff hderiv
        have hcontY : ContinuousOn (fun t => Y.value i k q R t z) (Icc q R) :=
          Y.continuous i k q R z hik hk hq hR hz
        have hcontV : ContinuousOn (fun t => radialValue C Y.epsilon i k q R t z) (Icc q R) :=
          (paramAnalytic_radialValue C Y.epsilon hik hk hq hR).continuousOn_slice hz
        have hcont : ContinuousOn f (Icc q R) := by
          dsimp [f]
          exact hcontY.sub hcontV
        have hqR : q < R := by nlinarith [C.threshold_large, hq, hR]
        have hclosure : Icc q R ⊆ closure (Ioo q R) := by
          rw [closure_Ioo hqR.ne]
        have hconstIcc : ∀ t ∈ Icc q R, f t = c :=
          Set.EqOn.of_subset_closure (fun t ht => hc t ht) hcont continuousOn_const
            Ioo_subset_Icc_self hclosure
        have hRval : f R = 0 := by
          dsimp [f]
          rw [Y.normalization i k q R z hik hk hq hR hz,
            radialValue_outer C Y.epsilon hik hk q R z]
          exact sub_self _
        have hc0 : c = 0 := by
          have h := hconstIcc R ⟨hqR.le, le_rfl⟩
          rw [hRval] at h
          exact h.symm
        have hzeroIoo : ∀ t ∈ Ioo q R, f t = 0 := by
          intro t ht
          rw [hc t ht, hc0]
        have hzeroIcc : ∀ t ∈ Icc q R, f t = 0 :=
          Set.EqOn.of_subset_closure hzeroIoo hcont continuousOn_const
            Ioo_subset_Icc_self hclosure
        have h := hzeroIcc w hw
        dsimp [f] at h
        exact sub_eq_zero.mp h
  exact hrec (k - i) i k q R w z hik hk hq hR hw hz rfl

/- Proof sketch. (1) Uniqueness of the triangular solution, by induction on `k - i`:
`f = Y.value i k q R · z - radialValue C Y.epsilon i k q R · z` is continuous on `Icc q R`
(`Y.continuous`, `(paramAnalytic_radialValue …).continuousOn_slice`), zero at `R`
(`Y.normalization`, `radialValue_outer`, `RadialSlow.lean:456`), and on `Ioo q R` has derivative
`rp/w · C.coefficient · (difference of the next word)` (`Y.equation`, `radialValue_hasDerivAt`), which
is zero by the induction hypothesis (empty word: `Y.empty_word`, `radialValue_self`); so `f` is
constant (`constant_of_derivWithin_zero` or `is_const_of_deriv_eq_zero` on the interval) and zero.
(2) `radialWordPartial_eq` (`RadialSlow.lean:247`) on the open box `C.box w`
(`isOpen_coefBox`), `zeroPositiveArguments S z ∈ C.box w` (`zeroPos_mem_box`),
`complexProfileJet_congr`. (3) `radialValue_word` (`RadialSlow.lean:414`):
`radialValue e = P - ∫ s in w..R, radialIntegrand …`; jets commute with the parametric integral
(`ParamAnalytic.jet_integral`, with `paramAnalytic_radialIntegrand` and `paramAnalytic_radialSolution`),
continuity from `ParamAnalytic.continuousOn_jet`, the derivative of the jet of the integrand by
`intervalIntegral.integral_hasDerivAt_left` (as `hasDerivAt_inward`, `RadialSlow.lean:428`), and the
jet of `rp/w · C.coefficient · radialValue (e+1)` by `complexProfileJet_const_mul` and
`complexProfileJet_mul` (`JetLeibniz.lean:131`). -/
/-- The finite normalized primitives are the triangular solutions; their
jets solve the differentiated finite triangular equation; formal truncation
jets at zero positive profiles are the jets of the formal words.
Source: `06-additive.tex:813–826,836–968`. -/
theorem finite_jet_facts (Y : NormalizedRadialPrimitives C) :
    (∀ i k q R w z, i ≤ k → k ≤ length → C.threshold < q → 4 * q < R → w ∈ Icc q R →
      z ∈ C.box R → Y.value i k q R w z = radialValue C Y.epsilon i k q R w z) ∧
    (∀ i k J word q w z, i ≤ k → k ≤ length → C.threshold < q → q ≤ w →
      z ∈ C.zeroProfileBox →
      complexProfileJet word (formalWord B i k J q w) (zeroPositiveArguments S z) =
        formalRadialWordJet B i k J word q w z) ∧
    ∀ (ε : ℝ) (e : Fin length) k word q R x, e.val < k → k ≤ length → C.threshold < q →
      4 * q < R → x ∈ C.box R →
      ContinuousOn (fun w => complexProfileJet word (radialValue C ε e.val k q R w) x) (Icc q R) ∧
      ∀ w ∈ Ioo q R, HasDerivAt (fun w => complexProfileJet word (radialValue C ε e.val k q R w) x)
        (radialPower (A.degree e) w / (w : ℂ) *
          ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
            complexProfileJet (selectedJetWord word s) (C.coefficient q R e w) x *
              complexProfileJet (selectedJetWord word (Finset.univ \ s))
                (radialValue C ε (e.val + 1) k q R w) x) w := by
  refine ⟨?_, ?_, ?_⟩
  · intro i k q R w z hik hk hq hR hw hz
    exact finiteValue_eq_radialValue Y hik hk hq hR hw hz
  · intro i k J word q w z hik hk hq hqw hz
    have hq0 : 0 < q := by nlinarith [C.threshold_large, hq]
    have hz' : zeroPositiveArguments S z ∈ C.box w := zeroPos_mem_box C hz w
    have heq : ∀ y ∈ C.box w,
        radialWordPartial B i k J q w y = formalWord B i k J q w y := by
      intro y hy
      exact radialWordPartial_eq C hik hk J hq0 hqw le_rfl hy
    have hjet := complexProfileJet_congr (isOpen_coefBox C w) heq word
      (zeroPositiveArguments S z) hz'
    change complexProfileJet word (formalWord B i k J q w) (zeroPositiveArguments S z) =
      formalRadialWordJet B i k J word q w z
    rw [formalRadialWordJet]
    exact hjet.symm
  · intro ε e k word q R x hek hk hq hR hx
    have hq0 : 0 < q := by nlinarith [C.threshold_large, hq]
    have hqR : q ≤ R := by nlinarith [C.threshold_large, hq, hR]
    have hU : IsOpen (C.box R) := isOpen_coefBox C R
    have hV : ParamAnalytic (C.box R) (fun t y => radialValue C ε e.val k q R t y) q R :=
      paramAnalytic_radialValue C ε (by omega) hk hq hR
    refine ⟨?_, ?_⟩
    · exact continuousOn_parametricJet_slice hV hU word hx
    · intro w hw
      have hnext : ParamAnalytic (C.box R)
          (fun t y => radialValue C ε (e.val + 1) k q R t y) q R :=
        paramAnalytic_radialValue C ε (by omega) hk hq hR
      have hG := paramAnalytic_radialIntegrand C hq hR e hnext
      let G : ℝ → ComplexSpace (S.count + 1 + p) → ℂ :=
        radialIntegrand C q R e (fun t y => radialValue C ε (e.val + 1) k q R t y)
      let P : ComplexSpace (S.count + 1 + p) → ℂ :=
        radialWordPartial B e.val k (outerOrder ε R) q R
      let F : ℝ → ℂ := fun t => complexProfileJet word (G t) x
      have hGF : ParamAnalytic (C.box R) G q R := hG
      have hFcont : ContinuousOn F (Icc q R) := by
        change ContinuousOn (fun t => complexProfileJet word (G t) x) (Icc q R)
        exact continuousOn_parametricJet_slice hGF hU word hx
      have hIcc : ContinuousOn F (Icc w R) :=
        hFcont.mono (Icc_subset_Icc hw.1.le le_rfl)
      have hint : IntervalIntegrable F volume w R := hIcc.intervalIntegrable_of_Icc hw.2.le
      have hmeas : StronglyMeasurableAtFilter F (𝓝 w) :=
        (hFcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo w hw
      have hca : ContinuousAt F w := hFcont.continuousAt (Icc_mem_nhds hw.1 hw.2)
      have hP : AnalyticOnNhd ℂ P (C.box R) :=
        analyticOnNhd_radialWordPartial C (by omega) hk (outerOrder ε R) hq0 hqR le_rfl
      have hGtail : ParamAnalytic (C.box R) G w R := hGF.mono hw.1.le le_rfl
      have hprimitive : HasDerivAt (fun t => complexProfileJet word P x -
          ∫ s in t..R, F s) (F w) w := by
        have h := (intervalIntegral.integral_hasDerivAt_left hint hmeas hca).const_sub
          (complexProfileJet word P x)
        simpa only [F, neg_neg] using h
      have hwordEq := radialValue_word C ε (q := q) (R := R) e hek
      have hnear : (fun t => complexProfileJet word (radialValue C ε e.val k q R t) x) =ᶠ[𝓝 w]
          fun t => complexProfileJet word P x - ∫ s in t..R, F s := by
        filter_upwards [isOpen_Ioo.mem_nhds hw] with t ht
        have htail : ParamAnalytic (C.box R) G t R := hGF.mono ht.1.le le_rfl
        have hfun : radialValue C ε e.val k q R t = fun y => P y - ∫ s in t..R, G s y := by
          funext y
          exact congrFun (congrFun hwordEq t) y
        rw [hfun]
        rw [complexProfileJet_sub hU hP (htail.analyticOnNhd_integral hU ht.2.le) word hx,
          htail.jet_integral hU ht.2.le word hx]
      have hderiv := hprimitive.congr_of_eventuallyEq hnear
      have hcoef : AnalyticOnNhd ℂ (C.coefficient q R e w) (C.box R) :=
        C.analytic q R e w hq hR ⟨hw.1.le, hw.2.le⟩
      have hnextAnalytic : AnalyticOnNhd ℂ (radialValue C ε (e.val + 1) k q R w)
          (C.box R) := hnext.analytic w ⟨hw.1.le, hw.2.le⟩
      have hGfun : G w = fun y =>
          (radialPower (A.degree e) w / (w : ℂ)) *
            (C.coefficient q R e w y * radialValue C ε (e.val + 1) k q R w y) := by
        funext y
        simp [G, radialIntegrand]
        ring
      have hFvalue : F w = radialPower (A.degree e) w / (w : ℂ) *
          ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
            complexProfileJet (selectedJetWord word s) (C.coefficient q R e w) x *
              complexProfileJet (selectedJetWord word (Finset.univ \ s))
                (radialValue C ε (e.val + 1) k q R w) x := by
        dsimp [F]
        rw [hGfun, complexProfileJet_const_mul hU (hcoef.mul hnextAnalytic)
          (radialPower (A.degree e) w / (w : ℂ)) word x hx,
          complexProfileJet_mul hU hcoef hnextAnalytic word hx]
      rw [hFvalue] at hderiv
      exact hderiv

end Hilbert16.AdditiveA
