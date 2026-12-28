import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
/-!
# The bin-uniform bound of the stage-true presentation values at a free coefficient point

After the ratio transition the presentation value of a bin is the endpoint expansion truncated at
inverse-ratio degree `Q_p = ⌊ε' 2^p⌋`. With Gevrey-1 coefficients of a rate independent of the charge and of
the balanced degree, and the inverse ratio of size `O(2^{-p})` in the bin, the truncated sum is dominated by a
geometric series of ratio `1/2`, so the value is bounded independently of the bin. The coefficient point is free
(the word jets evaluate the value at shifted coefficient points). Source: `08-mixed.tex:1073–1137,1152–1183`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

theorem norm_tsum_tsum_le_of_bound {α β : Type*} {f : α → β → ℂ} {G : α × β → ℝ} (hG : Summable G)
    (hf : ∀ x y, ‖f x y‖ ≤ G (x, y)) : ‖∑' x, ∑' y, f x y‖ ≤ ∑' z, G z := by
  have hrow : ∀ x, Summable (fun y => G (x, y)) := fun x => hG.prod_factor x
  have h1 : ∀ x, ‖∑' y, f x y‖ ≤ ∑' y, G (x, y) := fun x =>
    tsum_of_norm_bounded (hrow x).hasSum (fun y => hf x y)
  rw [hG.tsum_prod' hrow]
  exact tsum_of_norm_bounded hG.prod.hasSum h1

theorem norm_fastMonomial_le_of_le {n : ℕ} (E : ComplexSpace n)
    (μ : Fin n → ℕ) {A : ℝ} (hE : ∀ i, ‖E i‖ ≤ A) :
    ‖fastMonomial E μ‖ ≤ A ^ additiveFastDegree μ := by
  unfold fastMonomial additiveFastDegree
  calc
    ‖∏ i, E i ^ μ i‖ ≤ ∏ i, ‖E i ^ μ i‖ := Finset.norm_prod_le _ _
    _ = ∏ i, ‖E i‖ ^ μ i := by simp
    _ ≤ ∏ i, A ^ μ i := by
      refine Finset.prod_le_prod₀ (fun i hi => pow_nonneg (norm_nonneg _) _) ?_
      intro i hi
      exact pow_le_pow_left₀ (norm_nonneg _) (hE i) _
    _ = A ^ ∑ i, μ i := by rw [Finset.prod_pow_eq_pow_sum]

theorem fastSlotEquiv_ne_inverse {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (s : FastSlotIndex g) (hs : s.1 ≠ .inverse) :
    fastSlotEquiv g s ≠ (fastPoleRatio g (fastExtension D)).inverseSlot := by
  intro h
  apply hs
  have := (fastSlotEquiv g).injective h
  rw [this]

/-- After the ratio transition the presentation value at a free coefficient point is bounded independently of the bin
wherever the truncated inverse-ratio series is geometrically dominated. Source: `08-mixed.tex:1073–1137,1166–1183`. -/
theorem fastBaseValueAt_true_uniform_bound {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (p : ℤ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
      (pt : MixedCoefficientPoint S),
      ‖fastAmplitudes pt‖ ≤ 2 * κ.amplitude →
      ‖pt.2.2.1‖ < 2 * κ.state →
      ‖pt.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter →
      (∀ t, t ≠ (fastPoleRatio g (fastExtension D)).inverseSlot → ‖y.1 t‖ ≤ 2 * κ.slot) →
      (fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate *
          ‖((fastPoleRatio g (fastExtension D)).value y)⁻¹‖ ≤ 1 / 2 →
      ‖fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p y pt‖ ≤ M₀ := by
  classical
  by_cases hν : ∃ j : ℕ, (j : ℝ) = ν
  · set Rr : ℝ := (Fintype.card (FastSlotIndex g) : ℝ) + 1 with hRr
    have hRr1 : 1 ≤ Rr := by
      have := (Nat.cast_nonneg (α := ℝ) (Fintype.card (FastSlotIndex g))); linarith
    obtain ⟨maj, hmaj0, hsum, hbd⟩ := κ.endpoint_gevrey hν.choose Rr hRr1
    set G : (MixedFastIndex S × MixedFastIndex S) × ℕ → ℝ := fun z =>
      maj z.1 z.2 * (2 * κ.amplitude) ^ (additiveFastDegree z.1.1 + additiveFastDegree z.1.2) * Rr ^ z.2
      with hGdef
    have hamp := κ.amplitude_pos
    have hG0 : ∀ z, 0 ≤ G z := fun z => by
      have := hmaj0 z.1 z.2
      simp only [hGdef]; positivity
    set Sm : ℝ := ∑' z, G z with hSm
    have hSm0 : 0 ≤ Sm := tsum_nonneg hG0
    refine ⟨2 * Sm, by positivity, ?_⟩
    intro p y pt ha hs hpar hslot hgev
    have hsl := κ.slot_le
    have hsl0 := κ.slot_pos
    -- the slots other than the inverse one are at most `1/8`
    have hsmall : ∀ s : FastSlotIndex g, s.1 ≠ .inverse → ‖y.1 (fastSlotEquiv g s)‖ ≤ 1 / 8 := by
      intro s hs'
      have := hslot _ (fastSlotEquiv_ne_inverse g s hs')
      linarith
    have hq : ‖fastSlotAt g y.1 .charge trivial‖ ≤ 1 := by
      have := hsmall ⟨.charge, trivial⟩ (by simp)
      simp only [fastSlotAt]; linarith
    have hDv : ‖fastSlotAt g y.1 .shift trivial‖ ≤ 1 := by
      have := hsmall ⟨.shift, trivial⟩ (by simp)
      simp only [fastSlotAt]; linarith
    have hLD : ‖fastLDValue g y.1‖ ≤ Rr := by
      unfold fastLDValue
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ s : FastSlotIndex g, ‖(match s.1 with
          | .shiftNode _ => 1
          | .shiftOrdinary => 1
          | _ => 0 : ℂ) * y.1 (fastSlotEquiv g s)‖ ≤ 1 := by
        intro s
        rcases s with ⟨s1, hs1⟩
        cases s1 with
        | shiftNode l =>
          have := hsmall ⟨.shiftNode l, hs1⟩ (by simp)
          simp only [one_mul]; linarith
        | shiftOrdinary =>
          have := hsmall ⟨.shiftOrdinary, hs1⟩ (by simp)
          simp only [one_mul]; linarith
        | _ => simp
      calc ∑ s : FastSlotIndex g, _ ≤ ∑ _s : FastSlotIndex g, (1 : ℝ) := Finset.sum_le_sum fun s _ => hterm s
        _ = (Fintype.card (FastSlotIndex g) : ℝ) := by simp
        _ ≤ Rr := by linarith
    -- the coefficient room
    have hroom : ∀ (ell q : ℕ) (μ : MixedFastIndex S × MixedFastIndex S),
        ‖fastEndpointInfinityCoefficient S hν.choose ell q μ
          ((pt).2.2.1,
            (pt).2.2.2)‖ ≤
          κ.gevreyRate ^ q * (q.factorial : ℝ) * maj μ ell :=
      fun ell q μ => hbd ell q μ _ _ hs hpar
    have hmono : ∀ μ : MixedFastIndex S × MixedFastIndex S,
        ‖fastMonomial (fastAmplitudes (pt))
          (fun t => μ.1 t + μ.2 t)‖ ≤ (2 * κ.amplitude) ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) := by
      intro μ
      have h1 := norm_fastMonomial_le_of_le (fastAmplitudes (pt))
        (fun t => μ.1 t + μ.2 t) (A := 2 * κ.amplitude) (fun i => (norm_le_pi_norm _ i).trans ha)
      have h2 : additiveFastDegree (fun t => μ.1 t + μ.2 t) = additiveFastDegree μ.1 + additiveFastDegree μ.2 := by
        simp [additiveFastDegree, Finset.sum_add_distrib]
      rwa [h2] at h1
    -- the inner double series at each inverse-ratio degree
    set Dv := fastSlotAt g y.1 .shift trivial with hDvdef
    set LDv := fastLDValue g y.1 with hLDdef
    have hinner : ∀ i : ℕ, ‖∑' (μ : MixedFastIndex S × MixedFastIndex S) (ell : ℕ),
        iteratedDeriv i (fastInfinityExtension
            (fastEndpointFactor S hν.choose ell μ.1 μ.2 pt.2.2.2 pt.2.2.1)) 0 / (i.factorial : ℂ) *
          fastMonomial (fastAmplitudes pt) (fun t => μ.1 t + μ.2 t) *
          Dv ^ (fastPairSteps S μ - ell) * LDv ^ ell‖ ≤ κ.gevreyRate ^ i * (i.factorial : ℝ) * Sm := by
      intro i
      have hK0 : 0 ≤ κ.gevreyRate ^ i * (i.factorial : ℝ) := by
        have := κ.gevreyRate_pos; positivity
      rw [hSm, ← tsum_mul_left]
      refine norm_tsum_tsum_le_of_bound (hsum.mul_left _) (fun μ ell => ?_)
      have hc := hroom ell i μ
      have hc' : ‖iteratedDeriv i (fastInfinityExtension
            (fastEndpointFactor S hν.choose ell μ.1 μ.2 pt.2.2.2 pt.2.2.1)) 0 / (i.factorial : ℂ)‖ ≤
          κ.gevreyRate ^ i * (i.factorial : ℝ) * maj μ ell := hc
      have hD1 : ‖Dv ^ (fastPairSteps S μ - ell)‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hDv
      have hL1 : ‖LDv ^ ell‖ ≤ Rr ^ ell := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hLD ell
      rw [norm_mul, norm_mul, norm_mul]
      have hm0 := hmaj0 μ ell
      calc _ ≤ (κ.gevreyRate ^ i * (i.factorial : ℝ) * maj μ ell) *
            (2 * κ.amplitude) ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) * 1 * Rr ^ ell := by
            gcongr
            · exact hmono μ
        _ = κ.gevreyRate ^ i * (i.factorial : ℝ) * G (μ, ell) := by simp only [hGdef]; ring
    -- the truncated inverse-ratio sum
    set Q := fastGevreyDegree κ.gevrey p with hQ
    set hh := ((fastPoleRatio g (fastExtension D)).value y)⁻¹ with hhh
    have hgeo : ∀ i ∈ Finset.range Q, ‖hh‖ ^ i * (κ.gevreyRate ^ i * (i.factorial : ℝ) * Sm) ≤
        (1 / 2 : ℝ) ^ i * Sm := by
      intro i hi
      have hiQ : i < Q := Finset.mem_range.mp hi
      have hfac : (i.factorial : ℝ) ≤ (Q : ℝ) ^ i := by
        have h1 : i.factorial ≤ i ^ i := Nat.factorial_le_pow i
        have h2 : i ^ i ≤ Q ^ i := Nat.pow_le_pow_left hiQ.le i
        exact_mod_cast h1.trans h2
      have hK := κ.gevreyRate_pos
      have hbase : ‖hh‖ * κ.gevreyRate * (Q : ℝ) ≤ 1 / 2 := by
        calc ‖hh‖ * κ.gevreyRate * (Q : ℝ) = (Q : ℝ) * κ.gevreyRate * ‖hh‖ := by ring
          _ ≤ 1 / 2 := hgev
      calc ‖hh‖ ^ i * (κ.gevreyRate ^ i * (i.factorial : ℝ) * Sm)
          ≤ ‖hh‖ ^ i * (κ.gevreyRate ^ i * (Q : ℝ) ^ i * Sm) := by gcongr
        _ = (‖hh‖ * κ.gevreyRate * (Q : ℝ)) ^ i * Sm := by ring
        _ ≤ (1 / 2 : ℝ) ^ i * Sm := by gcongr
    have hpref : ‖(if hν.choose = 0 then (1 : ℂ) else fastSlotAt g y.1 .charge trivial)‖ ≤ 1 := by
      split_ifs
      · simp
      · exact hq
    simp only [fastBaseValueAt, dif_pos hν, if_true]
    unfold fastFullChargeTerm
    rw [norm_mul]
    calc _ ≤ 1 * ∑ i ∈ Finset.range Q, (1 / 2 : ℝ) ^ i * Sm := by
          refine mul_le_mul hpref ?_ (norm_nonneg _) zero_le_one
          refine (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_pow]
          refine le_trans ?_ (hgeo i hi)
          gcongr
          exact hinner i
      _ = (∑ i ∈ Finset.range Q, (1 / 2 : ℝ) ^ i) * Sm := by rw [one_mul, Finset.sum_mul]
      _ ≤ 2 * Sm := by gcongr; exact sum_geometric_two_le Q
  · refine ⟨0, le_rfl, fun p y _ _ _ _ _ => ?_⟩
    simp [fastBaseValueAt, dif_neg hν]

end Hilbert16.MixedLayers
