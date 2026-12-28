import Hilbert16.AdditiveA.InfiniteConstruction
import Hilbert16.AdditiveA.Pending.FormalJetDecay
import Hilbert16.AdditiveA.Pending.FormalJetRegularity
import Hilbert16.AdditiveA.Pending.InfiniteSoft
import Hilbert16.AdditivePrimitives.ImproperParametric
import Hilbert16.AdditivePrimitives.RadialComparison
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.FormalRadialWordJet
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteRadialCoefficientJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteResidualOrder
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteWordDerivative
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.PrimitiveModels
/-! # Regularity, equation and normalization from the residual integrand -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.AdditivePrimitives
open scoped Topology

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} {C : RadialSlowCoefficients A B D}

set_option maxHeartbeats 0

/- Proof sketch. Unfold with `(infiniteValue_soft T).1 e k hek`:
`V = F_{J₀} - ∫ t in Ioi w, g t z`, `J₀ = infiniteOrder A D`, `g` the integrand.
Continuity: `formal_jet_regularity` (first part) and `hdata.continuousOn`. Analyticity:
`formal_jet_regularity` and `hdata.analyticOnNhd`. Equation: `HasDerivAt` of `F_{J₀}` with
derivative `formalJetDerivative` (`formal_jet_regularity`, third part) minus
`hdata.hasDerivAt` (derivative `-g w z`); `formalJetDerivative + g = infiniteWordDerivative`
by `ring` after unfolding `infiniteIntegrand`. Normalization: for `t > q`,
`deriv (fun s => F_J s z) t = formalJetDerivative … J … t z` (`HasDerivAt.deriv`), so on
`Ioi w` the integrand equals `g + (formalJetDerivative J₀ - formalJetDerivative J)`;
integrable by `hdata.integrableOn` and `formal_jet_decay` (`J₀` satisfies
`InfiniteResidualOrder` by `beta_le_betaBar` and the definition of `comparisonOrder`,
`RadialComparison.lean:26–92`). Its integral equals `-(value - F_J)`:
`∫ (F'_{J₀} - F'_J) = -(F_{J₀} - F_J)(w)` by `integral_Ioi_of_hasDerivAt_of_tendsto`
(limit zero from `formal_jet_decay`). The limit: `value - F_J = -∫_{Ioi w} g + (F_{J₀} - F_J)`;
the tail integral tends to zero (`intervalIntegral_tendsto_integral_Ioi` and
`ImproperData.split`), the second term by `formal_jet_decay`. -/
/-- Once the residual integrand of a word has the parametric integrability
data, its infinite jets are continuous, analytic, solve the differentiated
triangular equation, and are normalized at infinity against every admissible
formal truncation. Source: `06-additive.tex:978–994`. -/
theorem infinite_fields_of_data (T : InfiniteRadialCoefficientJets C) (e : Fin length)
    {k : ℕ} (hek : e.val < k) (hk : k ≤ length) {word : List (Fin (S.count + 1 + p))}
    (hword : word.length ≤ D) {q : ℝ} (hq : C.threshold < q)
    (hdata : ImproperData C.zeroProfileBox
      (fun t z => infiniteIntegrand T (infiniteValue T) e k word q t z) q) :
    ContinuousOn (fun wz : ℝ × ComplexSpace (S.count + 1 + p) =>
      infiniteValue T e.val k word q wz.1 wz.2) (Ici q ×ˢ C.zeroProfileBox) ∧
    (∀ w, q ≤ w → AnalyticOnNhd ℂ (infiniteValue T e.val k word q w) C.zeroProfileBox) ∧
    (∀ w z, q < w → z ∈ C.zeroProfileBox →
      HasDerivAt (fun t => infiniteValue T e.val k word q t z)
        (infiniteWordDerivative A T.value (infiniteValue T) e k word q w z) w) ∧
    ∀ z (J : ℕ), z ∈ C.zeroProfileBox → InfiniteResidualOrder A D J →
      (∀ w, q ≤ w →
        IntegrableOn (fun t => infiniteWordDerivative A T.value (infiniteValue T) e k word q t z -
          deriv (fun s => formalRadialWordJet B e.val k J word q s z) t) (Ioi w) ∧
        infiniteValue T e.val k word q w z - formalRadialWordJet B e.val k J word q w z =
          -∫ t in Ioi w, (infiniteWordDerivative A T.value (infiniteValue T) e k word q t z -
            deriv (fun s => formalRadialWordJet B e.val k J word q s z) t)) ∧
      Tendsto (fun w => infiniteValue T e.val k word q w z -
        formalRadialWordJet B e.val k J word q w z) atTop (𝓝 0) := by
  let J₀ := infiniteOrder A D
  have hJ₀ : InfiniteResidualOrder A D J₀ := by
    intro i k hik hk v hv
    have hlarge := order_large (A := A) (D := D) (J := comparisonOrder (A := A) (D := D))
      le_rfl i k hv
    have hlen : 0 ≤ (length : ℝ) / 2 := by positivity
    change 1 + (slowWordDegree A.degree i k : ℝ) + (radialJetWeight S v : ℝ) <
      (comparisonOrder (A := A) (D := D) + 1 : ℕ) at *
    push_cast
    linarith
  have hsoft := infiniteValue_soft T
  have hsoft_eq := hsoft.1 e k hek
  have hsoft_at (v : List (Fin (S.count + 1 + p))) (w : ℝ)
      (z : ComplexSpace (S.count + 1 + p)) :
      infiniteValue T e.val k v q w z =
        formalRadialWordJet B e.val k J₀ v q w z -
          ∫ t in Ioi w, infiniteIntegrand T (infiniteValue T) e k v q t z := by
    simpa only [hsoft_eq, J₀]
  have hreg₀ := formal_jet_regularity (C := C) (i := e.val) (k := k)
    (Nat.le_of_lt hek) hk J₀ word hq
  have hreg₀_deriv : ∀ w z, q < w → z ∈ C.zeroProfileBox →
      HasDerivAt (fun s => formalRadialWordJet B e.val k J₀ word q s z)
        (formalJetDerivative B e k J₀ word q w z) w :=
    (hreg₀.2.2 e rfl hek).2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ContinuousOn.congr (hreg₀.1.sub hdata.continuousOn) (fun x hx => by
      rcases x with ⟨w, z⟩
      exact hsoft_at word w z)
  · intro w hw
    exact ((hreg₀.2.1 w hw).sub (hdata.analyticOnNhd hw)).congr
      (isOpen_zeroProfileBox (C := C)) (fun z hz => (hsoft_at word w z).symm)
  · intro w z hw hz
    have hbase := (hreg₀_deriv w z hw hz).sub (hdata.hasDerivAt hz hw)
    have hfun : (fun t => infiniteValue T e.val k word q t z) =
        (fun t => formalRadialWordJet B e.val k J₀ word q t z -
          ∫ s in Ioi t, infiniteIntegrand T (infiniteValue T) e k word q s z) := by
      funext t
      exact hsoft_at word t z
    rw [hfun]
    apply hbase.congr_deriv
    simp only [infiniteIntegrand]
    ring
  · intro z J hz hJ
    have hregJ := formal_jet_regularity (C := C) (i := e.val) (k := k)
      (Nat.le_of_lt hek) hk J word hq
    have hregJ_deriv : ∀ w z, q < w → z ∈ C.zeroProfileBox →
        HasDerivAt (fun s => formalRadialWordJet B e.val k J word q s z)
          (formalJetDerivative B e k J word q w z) w :=
      (hregJ.2.2 e rfl hek).2.2
    have hdec := formal_jet_decay (C := C) e hek hk hJ₀ hJ hword hq hz
    have htail : Tendsto (fun w => ∫ t in Ioi w,
        infiniteIntegrand T (infiniteValue T) e k word q t z) atTop (𝓝 0) := by
      have hinterval := intervalIntegral_tendsto_integral_Ioi q
        (hdata.integrableOn hz le_rfl) tendsto_id
      have hlim := Tendsto.const_sub (∫ t in Ioi q,
        infiniteIntegrand T (infiniteValue T) e k word q t z) hinterval
      have hlim0 : Tendsto (fun w => (∫ t in Ioi q,
          infiniteIntegrand T (infiniteValue T) e k word q t z) -
            ∫ t in q..w, infiniteIntegrand T (infiniteValue T) e k word q t z)
          atTop (𝓝 0) := by simpa using hlim
      apply Tendsto.congr' ?_ hlim0
      filter_upwards [eventually_ge_atTop q] with w hw
      exact (hdata.split hz hw).symm
    refine ⟨?_, ?_⟩
    · intro w hw
      have hbaseInt := (hdata.integrableOn hz le_rfl).mono_set (Ioi_subset_Ioi hw)
      have hdecInt := hdec.2.mono_set (Ioi_subset_Ioi hw)
      have hsumInt : IntegrableOn
          (fun t => infiniteIntegrand T (infiniteValue T) e k word q t z +
            (formalJetDerivative B e k J₀ word q t z - formalJetDerivative B e k J word q t z))
          (Ioi w) := hbaseInt.add hdecInt
      have hpoint : ∀ t ∈ Ioi w,
          infiniteWordDerivative A T.value (infiniteValue T) e k word q t z -
            deriv (fun s => formalRadialWordJet B e.val k J word q s z) t =
          infiniteIntegrand T (infiniteValue T) e k word q t z +
            (formalJetDerivative B e k J₀ word q t z - formalJetDerivative B e k J word q t z) := by
        intro t ht
        have hqt : q < t := lt_of_le_of_lt hw ht
        rw [(hregJ_deriv t z hqt hz).deriv]
        simp only [infiniteIntegrand]
        ring
      refine ⟨?_, ?_⟩
      · exact hsumInt.congr (ae_restrict_of_forall_mem measurableSet_Ioi
          (fun t ht => (hpoint t ht).symm))
      ·
        let d : ℝ → ℂ := fun t => formalJetDerivative B e k J₀ word q t z -
          formalJetDerivative B e k J word q t z
        have hdiffInt : IntegrableOn d (Ioi w) := by
          simpa [d] using hdec.2.mono_set (Ioi_subset_Ioi hw)
        have hcont₀ : ContinuousOn (fun t => formalRadialWordJet B e.val k J₀ word q t z)
            (Ici q) := hreg₀.1.comp (continuousOn_id.prodMk continuousOn_const)
              (fun t ht => ⟨ht, hz⟩)
        have hcontJ : ContinuousOn (fun t => formalRadialWordJet B e.val k J word q t z)
            (Ici q) := hregJ.1.comp (continuousOn_id.prodMk continuousOn_const)
              (fun t ht => ⟨ht, hz⟩)
        have hcont : ContinuousWithinAt
            (fun t => formalRadialWordJet B e.val k J₀ word q t z -
              formalRadialWordJet B e.val k J word q t z) (Ici w) w := by
          exact (hcont₀.mono (Ici_subset_Ici.2 hw)).sub
            (hcontJ.mono (Ici_subset_Ici.2 hw)) |>.continuousWithinAt (self_mem_Ici)
        have hderiv : ∀ t ∈ Ioi w,
            HasDerivAt (fun s => formalRadialWordJet B e.val k J₀ word q s z -
              formalRadialWordJet B e.val k J word q s z) (d t) t := by
          intro t ht
          have hqt : q < t := lt_of_le_of_lt hw ht
          have hfun : (fun s => formalRadialWordJet B e.val k J₀ word q s z -
              formalRadialWordJet B e.val k J word q s z) =
              (fun s => formalRadialWordJet B e.val k J₀ word q s z) -
                (fun s => formalRadialWordJet B e.val k J word q s z) := by
            funext s
            rfl
          rw [hfun]
          simpa [d] using (hreg₀_deriv t z hqt hz).sub (hregJ_deriv t z hqt hz)
        have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hdiffInt hdec.1
        have hFTC' : (∫ t in Ioi w, d t) = -
            (formalRadialWordJet B e.val k J₀ word q w z -
              formalRadialWordJet B e.val k J word q w z) := by
          simpa [d] using hFTC
        have hdiffInt' := hdec.2.mono_set (Ioi_subset_Ioi hw)
        have hintEq : (∫ t in Ioi w,
            infiniteWordDerivative A T.value (infiniteValue T) e k word q t z -
              deriv (fun s => formalRadialWordJet B e.val k J word q s z) t) =
            ∫ t in Ioi w, (infiniteIntegrand T (infiniteValue T) e k word q t z + d t) := by
          apply integral_congr_ae
          exact ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => by
            simpa [d] using hpoint t ht)
        rw [hsoft_at word w z]
        rw [hintEq, integral_add hbaseInt hdiffInt']
        rw [hFTC']
        ring
    · have hsumLim := hdec.1.sub htail
      have hlim : Tendsto (fun w =>
          (formalRadialWordJet B e.val k J₀ word q w z -
            formalRadialWordJet B e.val k J word q w z) -
            ∫ t in Ioi w, infiniteIntegrand T (infiniteValue T) e k word q t z)
          atTop (𝓝 0) := by
        simpa using hsumLim
      apply hlim.congr'
      filter_upwards with w
      rw [hsoft_at word w z]
      ring

end Hilbert16.AdditiveA
