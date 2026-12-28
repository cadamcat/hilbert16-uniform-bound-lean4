import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Pending.MixedClockPrimary
import Hilbert16.MixedLayers.Pending.PrimaryLeadingLimit
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # Choice of the primary unbalanced clocks and auxiliary ratio -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology BigOperators

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

private theorem mixedLeadIndex_eq_of_first_nonzero {m : ℕ} (c : Fin m → ℝ) (i : Fin m)
    (hi : 0 < c i) (hbefore : ∀ j, j < i → c j = 0) :
    leadIndex c = i := by
  classical
  unfold leadIndex
  rw [Finset.min_eq_inf_withTop]
  apply le_antisymm
  · exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt hi⟩)
  · apply Finset.le_inf
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, hjne⟩
    have hij : i ≤ j := by
      by_contra hnot
      exact hjne (hbefore j (lt_of_not_ge hnot))
    exact WithTop.coe_le_coe.mpr hij

/-- Every unbalanced substitution has the original primary actions and its stipulated reference ratio witness.
Source: `08-mixed.tex:67–92,105–127`. -/
theorem nonempty_mixedUnbalancedClockData (A : PrimitiveFlagMap (.mixed S C) D)
    (dominant : Fin 2) (reg : MixedRegime) (hreg : reg.order = unbalancedMixedOrder dominant)
    (hA : mixedRegime A = reg) : Nonempty (MixedUnbalancedClockData A dominant) := by
  classical
  choose primaryIndex hprimary using fun j : Fin 2 => mixed_clock_primary A j
  choose leadingNode hleadingPos hleadingBefore using fun j : Fin 2 =>
    (A.primary (primaryIndex j)).positive_leading

  have hleadIndex : ∀ j : Fin 2,
      leadIndex (clockCoefficients (A.clockExpression j)) = leadingNode j := by
    intro j
    have hcoeff : clockCoefficients (A.clockExpression j) =
        (A.primary (primaryIndex j)).coefficient := by
      rw [hprimary j]
      rfl
    rw [hcoeff]
    exact mixedLeadIndex_eq_of_first_nonzero _ _ (hleadingPos j) (hleadingBefore j)

  have horder : compare (leadIndex (clockCoefficients (A.clockExpression 0)))
      (leadIndex (clockCoefficients (A.clockExpression 1))) =
        unbalancedMixedOrder dominant := by
    have h := congrArg MixedRegime.order hA
    change compare (leadIndex (clockCoefficients (A.clockExpression 0)))
        (leadIndex (clockCoefficients (A.clockExpression 1))) = reg.order at h
    rw [hreg] at h
    exact h
  have hleadOrder :
      compare (leadingNode 0 : WithTop (Fin m)) (leadingNode 1 : WithTop (Fin m)) =
        unbalancedMixedOrder dominant := by
    simpa [hleadIndex 0, hleadIndex 1] using horder

  let c₀ : ℕ → ℝ := fun q =>
    (PrimitiveCertificate.mixed S C).clock 0 (A.arguments (D.reference q))
  let c₁ : ℕ → ℝ := fun q =>
    (PrimitiveCertificate.mixed S C).clock 1 (A.arguments (D.reference q))
  have hclock0 (q : ℕ) : c₀ q = (A.primary (primaryIndex 0)).eval (D.reference q) := by
    have hx : D.reference q ∈ D.domain := ⟨D.reference_ordinary q, D.reference_free q⟩
    have h := A.clock_identity (D.reference q) hx 0
    rw [hprimary 0] at h
    simpa [c₀, ClockExpression.eval] using h
  have hclock1 (q : ℕ) : c₁ q = (A.primary (primaryIndex 1)).eval (D.reference q) := by
    have hx : D.reference q ∈ D.domain := ⟨D.reference_ordinary q, D.reference_free q⟩
    have h := A.clock_identity (D.reference q) hx 1
    rw [hprimary 1] at h
    simpa [c₁, ClockExpression.eval] using h

  let s₀ : ℕ → ℝ := fun q => D.scale (D.reference q) (leadingNode 0)
  let s₁ : ℕ → ℝ := fun q => D.scale (D.reference q) (leadingNode 1)
  have hspos (q : ℕ) (j : Fin m) : 0 < D.scale (D.reference q) j := by
    rw [← congrFun (D.reference_scale q) j]
    exact D.flag.positive q j
  have hnorm0 : Tendsto (fun q => c₀ q / s₀ q) atTop
      (𝓝 ((A.primary (primaryIndex 0)).coefficient (leadingNode 0))) := by
    have h := primaryCombination_leading_limit (A.primary (primaryIndex 0))
      (leadingNode 0) (hleadingPos 0) (hleadingBefore 0)
    exact h.congr' (Filter.Eventually.of_forall fun q => by
      rw [← hclock0 q])
  have hnorm1 : Tendsto (fun q => c₁ q / s₁ q) atTop
      (𝓝 ((A.primary (primaryIndex 1)).coefficient (leadingNode 1))) := by
    have h := primaryCombination_leading_limit (A.primary (primaryIndex 1))
      (leadingNode 1) (hleadingPos 1) (hleadingBefore 1)
    exact h.congr' (Filter.Eventually.of_forall fun q => by
      rw [← hclock1 q])
  have hfactor : Tendsto (fun q => (c₁ q / s₁ q) / (c₀ q / s₀ q)) atTop
      (𝓝 (((A.primary (primaryIndex 1)).coefficient (leadingNode 1)) /
        ((A.primary (primaryIndex 0)).coefficient (leadingNode 0)))) :=
    hnorm1.div hnorm0 (ne_of_gt (hleadingPos 0))
  have hfactor_pos : 0 <
      (A.primary (primaryIndex 1)).coefficient (leadingNode 1) /
        (A.primary (primaryIndex 0)).coefficient (leadingNode 0) :=
    div_pos (hleadingPos 1) (hleadingPos 0)
  have hnorm0_eventually_pos : ∀ᶠ q in atTop, 0 < c₀ q / s₀ q :=
    hnorm0.eventually (Ioi_mem_nhds (hleadingPos 0))
  have hratio_factor : (fun q => c₁ q / c₀ q) =ᶠ[atTop]
      (fun q => ((c₁ q / s₁ q) / (c₀ q / s₀ q)) * (s₁ q / s₀ q)) := by
    filter_upwards [hnorm0_eventually_pos] with q hq
    have hs₀ : 0 < s₀ q := hspos q (leadingNode 0)
    have hs₁ : 0 < s₁ q := hspos q (leadingNode 1)
    have hc₀ : 0 < c₀ q := (div_pos_iff_of_pos_right hs₀).mp hq
    field_simp [ne_of_gt hs₀, ne_of_gt hs₁, ne_of_gt hc₀]

  have hratio_alt : Tendsto (fun q => c₁ q / c₀ q) atTop (𝓝 0) ∨
      Tendsto (fun q => c₁ q / c₀ q) atTop atTop := by
    fin_cases dominant
    · left
      have hnode : leadingNode 0 < leadingNode 1 := by
        exact WithTop.coe_lt_coe.mp
          (compare_lt_iff_lt.mp (by simpa [unbalancedMixedOrder] using hleadOrder))
      have hscale : Tendsto (fun q => s₁ q / s₀ q) atTop (𝓝 0) := by
        have h := D.flag.hierarchy (leadingNode 0) (leadingNode 1) hnode
        have heq : (fun q => s₁ q / s₀ q) =
            fun q => D.flag.scale q (leadingNode 1) / D.flag.scale q (leadingNode 0) := by
          funext q
          dsimp [s₀, s₁]
          rw [← congrFun (D.reference_scale q) (leadingNode 1),
            ← congrFun (D.reference_scale q) (leadingNode 0)]
        rw [heq]
        exact h
      simpa [mul_zero] using (hfactor.mul hscale).congr' hratio_factor.symm
    · right
      have hnode : leadingNode 1 < leadingNode 0 := by
        exact WithTop.coe_lt_coe.mp
          (compare_gt_iff_gt.mp (by simpa [unbalancedMixedOrder] using hleadOrder))
      have hscale_small : Tendsto (fun q => s₀ q / s₁ q) atTop (𝓝 0) := by
        have h := D.flag.hierarchy (leadingNode 1) (leadingNode 0) hnode
        have heq : (fun q => s₀ q / s₁ q) =
            fun q => D.flag.scale q (leadingNode 0) / D.flag.scale q (leadingNode 1) := by
          funext q
          dsimp [s₀, s₁]
          rw [← congrFun (D.reference_scale q) (leadingNode 0),
            ← congrFun (D.reference_scale q) (leadingNode 1)]
        rw [heq]
        exact h
      have hscale : Tendsto (fun q => s₁ q / s₀ q) atTop atTop := by
        have hsmall_pos : ∀ᶠ q in atTop, 0 < s₀ q / s₁ q :=
          Filter.Eventually.of_forall fun q => div_pos
            (hspos q (leadingNode 0)) (hspos q (leadingNode 1))
        have hsmall_within : Tendsto (fun q => s₀ q / s₁ q) atTop (𝓝[>] (0 : ℝ)) :=
          tendsto_nhdsWithin_iff.mpr ⟨hscale_small, hsmall_pos⟩
        have h := tendsto_inv_nhdsGT_zero.comp hsmall_within
        have heq : (fun q => (s₀ q / s₁ q)⁻¹) = fun q => s₁ q / s₀ q := by
          funext q
          field_simp [ne_of_gt (hspos q (leadingNode 0)),
            ne_of_gt (hspos q (leadingNode 1))]
        exact h.congr' (Filter.Eventually.of_forall fun q => congrFun heq q)
      exact (hfactor.pos_mul_atTop hfactor_pos hscale).congr' hratio_factor.symm

  rcases A.large_clock_regime with ⟨_, _, _, _, _, haux⟩
  obtain ⟨ratioIndex, hratioReference⟩ := haux hratio_alt
  refine ⟨{
    primaryIndex := primaryIndex
    primary_eq := hprimary
    leadingNode := leadingNode
    leading_pos := hleadingPos
    leading_before := hleadingBefore
    leading_dependent := ?_
    dominant_earlier := ?_
    ratioIndex := ratioIndex
    ratio_evidence := hratioReference
  }⟩
  · intro j
    exact (A.primary (primaryIndex j)).primary_logs (leadingNode j)
      (ne_of_gt (hleadingPos j))
  · fin_cases dominant
    · simpa [otherMixedClock, unbalancedMixedOrder] using
        (WithTop.coe_lt_coe.mp
          (compare_lt_iff_lt.mp (by simpa [unbalancedMixedOrder] using hleadOrder)))
    · simpa [otherMixedClock, unbalancedMixedOrder] using
        (WithTop.coe_lt_coe.mp
          (compare_gt_iff_gt.mp (by simpa [unbalancedMixedOrder] using hleadOrder)))

end Hilbert16.MixedLayers
