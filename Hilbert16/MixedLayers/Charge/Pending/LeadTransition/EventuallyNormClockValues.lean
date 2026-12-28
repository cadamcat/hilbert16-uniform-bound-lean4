import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.ChartBounds
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.ClockDecomposition
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.DetuningClock
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FamilyFringeScale
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FamilyScaleBounds
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.NormClockAlgebra
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # Uniform complex clock ratios under bounded motion -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- At any prescribed positive detuning radius, the full complex clocks have uniformly
small detuning and a common exponential modulus bound after one family threshold. -/
theorem eventually_norm_clock_values (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R).working ι)
    (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (t : TransitionRequest m) (hj : t.band = mixedLeadNode A) (rL rH δ : ℝ) (hδ : 0 < δ) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        H.Ready (T.test i).path z.re → ∀ x : ComplexSpace (n + k),
        ‖(X.data.point x).1.1 - (X.data.point ((T.test i).input z)).1.1‖ ≤ rL →
        ‖((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1) -
          ((X.data.point ((T.test i).input z)).1.2 -
            (c₀ : ℂ) * (X.data.point ((T.test i).input z)).1.1)‖ ≤ rH →
        mixedLeadCoeff A / 2 *
            ‖((T.test i).geometry.determination t.sign t.band).scale t.band z‖ ≤
          ‖(X.data.point x).1.1‖ ∧
        ‖(X.data.point x).1.1‖ ≤ K₀ * Real.exp ((T.test i).path.referenceLog t.band z.re + 1) ∧
        ‖(X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1‖ ≤
          δ / 2 * ‖(X.data.point x).1.1‖ ∧
        ‖(X.data.point x).1.2 / (X.data.point x).1.1 - (c₀ : ℂ)‖ < δ := by
  classical
  let α := mixedLeadCoeff A
  let cL := clockCoefficients (A.clockExpression 0)
  let cH := fun l => clockCoefficients (A.clockExpression 1) l - c₀ * cL l
  have hα : 0 < α := mixedLeadCoeff_pos A
  have hlead : cL (mixedLeadNode A) = α := by
    dsimp only [cL]
    rw [(mixed_first_clock_primary A).choose_spec]
    rfl
  obtain ⟨M₀, hM₀⟩ := X.exists_clock_bound
  let M := max 0 M₀
  let BL := rL + M
  let BH := rH + (1 + |c₀|) * M
  obtain ⟨gL, _, hgL⟩ := exists_clock_modulus_gap (∑ l, |cL l|) (α / 8) (by positivity)
  obtain ⟨gH, _, hgH⟩ := exists_clock_modulus_gap (∑ l, |cH l|) (δ * α / 8) (by positivity)
  let gap := max gL gH
  have hgapL : Real.exp (2 - gap) * (∑ l, |cL l|) ≤ α / 8 :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by dsimp [gap]; linarith [le_max_left gL gH]))
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _))).trans hgL
  have hgapH : Real.exp (2 - gap) * (∑ l, |cH l|) ≤ δ * α / 8 :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by dsimp [gap]; linarith [le_max_right gL gH]))
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _))).trans hgH
  obtain ⟨Hs, hHsc, hHs⟩ := eventually_family_scale_bounds T X.nodes_pos gap
  obtain ⟨Hb, hHbc, hHb⟩ := eventually_fringe_scale_ge T
    (max 1 (max (8 * BL / α) (8 * BH / (δ * α))))
  let H : RateThreshold m := ⟨Hs.comparisons ++ Hb.comparisons⟩
  refine ⟨max 1 (5 * α / 4), le_max_left _ _, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHsc e he
    · exact hHbc e he
  intro i z hz hready x hmotionL hmotionH
  have hs := hHs i t.sign t.band z hz.1
    (fun e he => hready e (List.mem_append_left _ he))
  have hb := hHb i t.sign t.band z hz
    (fun e he => hready e (List.mem_append_right _ he))
  let Z := fun l => ((T.test i).geometry.determination t.sign t.band).scale l z
  have hre : (Z (mixedLeadNode A)).re ≤ ‖Z (mixedLeadNode A)‖ := Complex.re_le_norm _
  have hnorm : max 1 (max (8 * BL / α) (8 * BH / (δ * α))) ≤ ‖Z (mixedLeadNode A)‖ := by
    have hb' : max 1 (max (8 * BL / α) (8 * BH / (δ * α))) ≤ (Z (mixedLeadNode A)).re := by
      simpa only [Z, hj] using hb
    exact hb'.trans hre
  have hZ : 0 < ‖Z (mixedLeadNode A)‖ :=
    zero_lt_one.trans_le ((le_max_left _ _).trans hnorm)
  have hBL : BL ≤ α / 8 * ‖Z (mixedLeadNode A)‖ := by
    have hcut := (le_max_left _ _).trans ((le_max_right _ _).trans hnorm)
    have hpay := (div_le_iff₀ hα).mp hcut
    nlinarith
  have hBH : BH ≤ δ * α / 8 * ‖Z (mixedLeadNode A)‖ := by
    have hcut := (le_max_right _ _).trans ((le_max_right _ _).trans hnorm)
    have hpay := (div_le_iff₀ (mul_pos hδ hα)).mp hcut
    nlinarith
  have hbox := original_room_ordinary_mem_box X array R (T.test i) hz.1
  have hball : (T.test i).ordinary.value z ∈ Metric.ball (fun l => (b l : ℂ)) (3 / 2 * X.radius) :=
    (Metric.ball_subset_ball (by linarith [X.radius_pos])) (X.boxRoom_sub hbox).1.2
  have hord (q : Fin 2) : ‖(X.baseData.clock q).value ((T.test i).ordinary.value z)‖ ≤ M :=
    (hM₀ _ hball q).trans (le_max_right _ _)
  have hordH : ‖(X.baseData.clock 1).value ((T.test i).ordinary.value z) -
      (c₀ : ℂ) * (X.baseData.clock 0).value ((T.test i).ordinary.value z)‖ ≤ (1 + |c₀|) * M := by
    calc
      _ ≤ ‖(X.baseData.clock 1).value ((T.test i).ordinary.value z)‖ +
          ‖(c₀ : ℂ) * (X.baseData.clock 0).value ((T.test i).ordinary.value z)‖ := norm_sub_le _ _
      _ ≤ M + |c₀| * M := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add (hord 1) (mul_le_mul_of_nonneg_left (hord 0) (abs_nonneg _))
      _ = _ := by ring
  have hremL : ‖(X.data.point x).1.1 - ∑ l, (cL l : ℂ) * Z l‖ ≤ BL :=
    (effective_remainder_norm_le (evaluated_clock_eq X array (T.test i) (Ev i) hz.1 0) hmotionL).trans
      (add_le_add le_rfl (hord 0))
  have hremH : ‖((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1) -
      ∑ l, (cH l : ℂ) * Z l‖ ≤ BH :=
    (effective_remainder_norm_le (evaluated_detuning_eq X array (T.test i) (Ev i) hz.1) hmotionH).trans
      (add_le_add le_rfl hordH)
  have hlater (l : Fin m) (hl : mixedLeadNode A < l) :
      ‖Z l‖ ≤ Real.exp (2 - gap) * ‖Z (mixedLeadNode A)‖ := by
    simpa only [Z, hj] using hs.2.2.2 l (by simpa only [hj] using hl)
  have herrL : ‖(X.data.point x).1.1 - (α : ℂ) * Z (mixedLeadNode A)‖ ≤
      α / 4 * ‖Z (mixedLeadNode A)‖ := by
    have h := affine_clock_norm_error (mixedLeadNode A) cL Z (X.data.point x).1.1
      (Real.exp (2 - gap)) BL (Real.exp_pos _).le (X.clock_lead 0) hlater hremL
    rw [hlead] at h
    have hpay := mul_le_mul_of_nonneg_right hgapL (norm_nonneg (Z (mixedLeadNode A)))
    linarith
  have herrH : ‖(X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1‖ ≤
      δ * α / 4 * ‖Z (mixedLeadNode A)‖ := by
    have h := affine_clock_norm_error (mixedLeadNode A) cH Z
      ((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1)
      (Real.exp (2 - gap)) BH (Real.exp_pos _).le
      (fun l hl => detuning_coeff_zero X l hl.le) hlater hremH
    have hzero : cH (mixedLeadNode A) = 0 := detuning_coeff_zero X _ le_rfl
    simp only [hzero, Complex.ofReal_zero, zero_mul, sub_zero] at h
    have hpay := mul_le_mul_of_nonneg_right hgapH (norm_nonneg (Z (mixedLeadNode A)))
    linarith
  obtain ⟨hlow, hupp, hdet, hratio⟩ := clock_ratio_of_norm_errors hα hδ hZ herrL herrH
  have hupp' : ‖(X.data.point x).1.1‖ ≤ max 1 (5 * α / 4) *
      Real.exp ((T.test i).path.referenceLog t.band z.re + 1) := by
    apply hupp.trans
    exact mul_le_mul (le_max_right _ _) (by simpa only [Z, hj] using hs.2.1 t.band le_rfl)
      (norm_nonneg _) (by positivity)
  simpa only [Z, hj] using And.intro hlow (And.intro hupp' (And.intro hdet hratio))

end Hilbert16.MixedLayers.ChargeLeadTransition
