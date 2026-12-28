import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastBaseUniformBound
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof sketch. Follow the proof of `fastBaseValueAt_true_uniform_bound` (`MixedLayers/FastBaseUniformBound.lean`, imported here; its
helper lemmas `norm_tsum_tsum_le_of_bound`, `norm_fastMonomial_le_of_le` are public there), with the coefficient point `pt` free
as there. The only change: instead of the geometric domination `Q · rate · ‖c⁻¹‖ ≤ 1/2` use the fixed
degree `Q = fastGevreyDegree κ.gevrey p` and `‖c⁻¹‖ ≤ H`: the `i`-th term is `≤ H^i · κ.gevreyRate^i · i! · ΣG` (`κ.endpoint_gevrey`
at degree `ν`'s natural value and `R = card slots + 1 ≥ ‖LDv‖`; `‖Dv‖, ‖q‖ ≤ 2 κ.slot ≤ 1/8`; monomials `≤ (2 κ.amplitude)^deg`), and the
finite sum over `i < Q` gives `M := Σ_{i<Q} H^i κ.gevreyRate^i i! · ΣG`. Off the natural charges the value is `0`. -/
/-- For a fixed charge and bin, the stage-true value at a free coefficient point is bounded where the coefficient point is
in twice the room radii, the slots in twice the slot radius and the inverse ratio is bounded by `H`.
Source: `08-mixed.tex:1073–1137,1166–1183`. -/
theorem fastBaseValueAt_true_bound_of_inv_le {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ) (H : ℝ) :
    ∃ M : ℝ, ∀ (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S),
      ‖fastAmplitudes pt‖ ≤ 2 * κ.amplitude →
      ‖pt.2.2.1‖ < 2 * κ.state →
      ‖pt.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter →
      (∀ t, ‖y.1 t‖ ≤ 2 * κ.slot) →
      ‖((fastPoleRatio g (fastExtension D)).value y)⁻¹‖ ≤ H →
      ‖fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p y pt‖ ≤ M := by
  classical
  by_cases hν : ∃ j : ℕ, (j : ℝ) = ν
  · set Rr : ℝ := (Fintype.card (FastSlotIndex g) : ℝ) + 1 with hRr
    have hRr1 : 1 ≤ Rr := by
      have := (Nat.cast_nonneg (α := ℝ) (Fintype.card (FastSlotIndex g)))
      linarith
    obtain ⟨maj, hmaj0, hsum, hbd⟩ := κ.endpoint_gevrey hν.choose Rr hRr1
    set G : (MixedFastIndex S × MixedFastIndex S) × ℕ → ℝ := fun z =>
      maj z.1 z.2 * (2 * κ.amplitude) ^ (additiveFastDegree z.1.1 + additiveFastDegree z.1.2) * Rr ^ z.2
      with hGdef
    have hamp := κ.amplitude_pos
    have hG0 : ∀ z, 0 ≤ G z := fun z => by
      have := hmaj0 z.1 z.2
      simp only [hGdef]
      positivity
    set Sm : ℝ := ∑' z, G z with hSm
    set Q := fastGevreyDegree κ.gevrey p with hQ
    let M : ℝ := ∑ i ∈ Finset.range Q,
      H ^ i * (κ.gevreyRate ^ i * (i.factorial : ℝ) * Sm)
    refine ⟨M, ?_⟩
    intro y pt ha hs hpar hslot hInv
    have hsl := κ.slot_le
    have hsmall : ∀ s : FastSlotIndex g, ‖y.1 (fastSlotEquiv g s)‖ ≤ 1 / 8 := by
      intro s
      have := hslot (fastSlotEquiv g s)
      linarith
    have hq : ‖fastSlotAt g y.1 .charge trivial‖ ≤ 1 := by
      have := hsmall ⟨.charge, trivial⟩
      simp only [fastSlotAt]
      linarith
    have hDv : ‖fastSlotAt g y.1 .shift trivial‖ ≤ 1 := by
      have := hsmall ⟨.shift, trivial⟩
      simp only [fastSlotAt]
      linarith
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
          have := hsmall ⟨.shiftNode l, hs1⟩
          simp only [one_mul]
          linarith
        | shiftOrdinary =>
          have := hsmall ⟨.shiftOrdinary, hs1⟩
          simp only [one_mul]
          linarith
        | _ => simp
      calc ∑ s : FastSlotIndex g, _ ≤ ∑ _s : FastSlotIndex g, (1 : ℝ) :=
            Finset.sum_le_sum fun s _ => hterm s
        _ = (Fintype.card (FastSlotIndex g) : ℝ) := by simp
        _ ≤ Rr := by linarith
    have hroom : ∀ (ell q : ℕ) (μ : MixedFastIndex S × MixedFastIndex S),
        ‖fastEndpointInfinityCoefficient S hν.choose ell q μ
          ((pt).2.2.1, (pt).2.2.2)‖ ≤
          κ.gevreyRate ^ q * (q.factorial : ℝ) * maj μ ell :=
      fun ell q μ => hbd ell q μ _ _ hs hpar
    have hmono : ∀ μ : MixedFastIndex S × MixedFastIndex S,
        ‖fastMonomial (fastAmplitudes pt) (fun t => μ.1 t + μ.2 t)‖ ≤
          (2 * κ.amplitude) ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) := by
      intro μ
      have h1 := norm_fastMonomial_le_of_le (fastAmplitudes pt)
        (fun t => μ.1 t + μ.2 t) (A := 2 * κ.amplitude)
        (fun i => (norm_le_pi_norm _ i).trans ha)
      have h2 : additiveFastDegree (fun t => μ.1 t + μ.2 t) =
          additiveFastDegree μ.1 + additiveFastDegree μ.2 := by
        simp [additiveFastDegree, Finset.sum_add_distrib]
      rwa [h2] at h1
    set Dv := fastSlotAt g y.1 .shift trivial with hDvdef
    set LDv := fastLDValue g y.1 with hLDdef
    have hinner : ∀ i : ℕ, ‖∑' (μ : MixedFastIndex S × MixedFastIndex S) (ell : ℕ),
        iteratedDeriv i (fastInfinityExtension
            (fastEndpointFactor S hν.choose ell μ.1 μ.2 pt.2.2.2 pt.2.2.1)) 0 /
          (i.factorial : ℂ) * fastMonomial (fastAmplitudes pt)
            (fun t => μ.1 t + μ.2 t) * Dv ^ (fastPairSteps S μ - ell) * LDv ^ ell‖ ≤
        κ.gevreyRate ^ i * (i.factorial : ℝ) * Sm := by
      intro i
      have hK0 : 0 ≤ κ.gevreyRate ^ i * (i.factorial : ℝ) := by
        have := κ.gevreyRate_pos
        positivity
      rw [hSm, ← tsum_mul_left]
      refine norm_tsum_tsum_le_of_bound (hsum.mul_left _) (fun μ ell => ?_)
      have hc := hroom ell i μ
      have hc' : ‖iteratedDeriv i (fastInfinityExtension
            (fastEndpointFactor S hν.choose ell μ.1 μ.2 pt.2.2.2 pt.2.2.1)) 0 /
            (i.factorial : ℂ)‖ ≤
          κ.gevreyRate ^ i * (i.factorial : ℝ) * maj μ ell := hc
      have hD1 : ‖Dv ^ (fastPairSteps S μ - ell)‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hDv
      have hL1 : ‖LDv ^ ell‖ ≤ Rr ^ ell := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hLD ell
      rw [norm_mul, norm_mul, norm_mul]
      have hm0 := hmaj0 μ ell
      calc _ ≤ (κ.gevreyRate ^ i * (i.factorial : ℝ) * maj μ ell) *
            (2 * κ.amplitude) ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) * 1 * Rr ^ ell := by
            gcongr
            exact hmono μ
        _ = κ.gevreyRate ^ i * (i.factorial : ℝ) * G (μ, ell) := by
          simp only [hGdef]
          ring
    set hh := ((fastPoleRatio g (fastExtension D)).value y)⁻¹
    have hH : ‖hh‖ ≤ H := hInv
    have hH0 : 0 ≤ H := (norm_nonneg hh).trans hH
    have hpref : ‖(if hν.choose = 0 then (1 : ℂ) else fastSlotAt g y.1 .charge trivial)‖ ≤ 1 := by
      split_ifs
      · simp
      · exact hq
    simp only [fastBaseValueAt, dif_pos hν, if_true]
    unfold fastFullChargeTerm
    rw [norm_mul]
    calc _ ≤ 1 * ∑ i ∈ Finset.range Q,
          H ^ i * (κ.gevreyRate ^ i * (i.factorial : ℝ) * Sm) := by
          refine mul_le_mul hpref ?_ (norm_nonneg _) zero_le_one
          refine (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_pow]
          calc ‖hh‖ ^ i * ‖∑' (μ : MixedFastIndex S × MixedFastIndex S) (ell : ℕ),
                iteratedDeriv i (fastInfinityExtension
                    (fastEndpointFactor S hν.choose ell μ.1 μ.2 pt.2.2.2 pt.2.2.1)) 0 /
                  (i.factorial : ℂ) * fastMonomial (fastAmplitudes pt)
                    (fun t => μ.1 t + μ.2 t) * Dv ^ (fastPairSteps S μ - ell) * LDv ^ ell‖
              ≤ H ^ i * ‖∑' (μ : MixedFastIndex S × MixedFastIndex S) (ell : ℕ),
                iteratedDeriv i (fastInfinityExtension
                    (fastEndpointFactor S hν.choose ell μ.1 μ.2 pt.2.2.2 pt.2.2.1)) 0 /
                  (i.factorial : ℂ) * fastMonomial (fastAmplitudes pt)
                    (fun t => μ.1 t + μ.2 t) * Dv ^ (fastPairSteps S μ - ell) * LDv ^ ell‖ := by
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (norm_nonneg hh) hH i) (norm_nonneg _)
            _ ≤ H ^ i * (κ.gevreyRate ^ i * (i.factorial : ℝ) * Sm) :=
                mul_le_mul_of_nonneg_left (hinner i) (by positivity)
      _ = M := by simp [M, Finset.sum_mul]
  · refine ⟨0, ?_⟩
    intro y pt ha hs hpar hslot hInv
    simp [fastBaseValueAt, dif_neg hν]

end Hilbert16.MixedLayers
