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
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FringeScaleBounds
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.RealClockValues
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # Uniform real expansion estimates under bounded full clock motion -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- All real expansion estimates persist on any points reached by fixed full clock motion,
with one threshold for the original controlled family. -/
theorem eventually_real_clock_values (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R).working ι)
    (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R).working.transitions)
    (hj : t.band = mixedLeadNode A) (rL rH L₀ : ℝ) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        H.Ready (T.test i).path z.re → ∀ x : ComplexSpace (n + k),
        ‖(X.data.point x).1.1 - (X.data.point ((T.test i).input z)).1.1‖ ≤ rL →
        ‖((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1) -
          ((X.data.point ((T.test i).input z)).1.2 -
            (c₀ : ℂ) * (X.data.point ((T.test i).input z)).1.1)‖ ≤ rH →
        L₀ ≤ ((X.data.point x).1.1).re ∧
        mixedLeadCoeff A / 2 * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re ≤
          ((X.data.point x).1.1).re ∧
        |((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1).re| ≤
          X.detuningRadius t * ((X.data.point x).1.1).re ∧
        (t.budget + 1 / 2) * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re ≤
          ((max 0 t.budget + 1) / mixedLeadCoeff A - 1 / (8 * mixedLeadCoeff A)) *
            ((X.data.point x).1.1).re := by
  obtain ⟨M₀, hM₀⟩ := X.exists_clock_bound
  let M := max 0 M₀
  let BL := rL + M
  let BH := rH + (1 + |c₀|) * M
  let K := max 1 (max (8 * (1 + max 0 t.budget) * BL / mixedLeadCoeff A)
    (max (4 * BH / (mixedLeadCoeff A * X.detuningRadius t)) (2 * L₀ / mixedLeadCoeff A)))
  obtain ⟨H, hH, hscale⟩ := eventually_fringe_scale_ge T K
  refine ⟨H, hH, ?_⟩
  intro i z hz hready x hmotionL hmotionH
  let Z := fun l => ((T.test i).geometry.determination t.sign t.band).scale l z
  let s := (Z (mixedLeadNode A)).re
  have hKs : K ≤ s := by
    simpa only [s, Z, hj] using hscale i t.sign t.band z hz hready
  have hs : 0 ≤ s := (by norm_num : (0 : ℝ) ≤ 1).trans ((le_max_left _ _).trans hKs)
  have hAL := mixedLeadCoeff_pos A
  have hδ := X.detuningRadius_pos t
  have hden : 0 < 8 * (1 + max 0 t.budget) := by positivity
  have hBL : BL ≤ mixedLeadCoeff A * s / (8 * (1 + max 0 t.budget)) := by
    have hcut : 8 * (1 + max 0 t.budget) * BL / mixedLeadCoeff A ≤ s :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hKs)
    have hpay := (div_le_iff₀ hAL).mp hcut
    apply (le_div_iff₀ hden).mpr
    nlinarith
  have hBH : BH ≤ (mixedLeadCoeff A * X.detuningRadius t / 4) * s := by
    have hcut : 4 * BH / (mixedLeadCoeff A * X.detuningRadius t) ≤ s :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hKs))
    have hpay := (div_le_iff₀ (mul_pos hAL hδ)).mp hcut
    nlinarith
  have hLlarge : L₀ ≤ mixedLeadCoeff A / 2 * s := by
    have hcut : 2 * L₀ / mixedLeadCoeff A ≤ s :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hKs))
    have hpay := (div_le_iff₀ hAL).mp hcut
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
  let oL := (X.data.point x).1.1 - ∑ l, (clockCoefficients (A.clockExpression 0) l : ℂ) * Z l
  let oH := ((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1) -
    ∑ l, ((clockCoefficients (A.clockExpression 1) l -
      c₀ * clockCoefficients (A.clockExpression 0) l : ℝ) : ℂ) * Z l
  have hcentreL : (X.data.point ((T.test i).input z)).1.1 =
      (∑ l, (clockCoefficients (A.clockExpression 0) l : ℂ) * Z l) +
        (X.baseData.clock 0).value ((T.test i).ordinary.value z) :=
    evaluated_clock_eq X array (T.test i) (Ev i) hz.1 0
  have hoL : ‖oL‖ ≤ mixedLeadCoeff A * s / (8 * (1 + max 0 t.budget)) :=
    ((effective_remainder_norm_le hcentreL hmotionL).trans
      (add_le_add le_rfl (hord 0))).trans hBL
  have hoH : ‖oH‖ ≤ (mixedLeadCoeff A * X.detuningRadius t / 4) * s :=
    ((effective_remainder_norm_le (evaluated_detuning_eq X array (T.test i) (Ev i) hz.1) hmotionH).trans
      (add_le_add le_rfl hordH)).trans hBH
  have hlater : ∀ l, mixedLeadNode A < l → 0 ≤ (Z l).re := by
    intro l hl
    exact (retained_scale_re_pos (T.test i).geometry (by simpa only [hj] using hl.le) hz.1).le
  have hside : (T.test i).geometry.sideWeight *
      (∑ l ∈ Finset.univ.filter (mixedLeadNode A < ·), (Z l).re) ≤ s := by
    simpa only [s, Z, hj] using fringe_side_dominance (T.test i).geometry hz
  have hvalues := planned_real_clock_values X array R t ht Z
    (X.data.point x).1.1 ((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1) oL oH
    (T.test i).geometry.sideWeight (T.test i).side_weight_guard
    (by dsimp only [oL]; ring) (by dsimp only [oH]; ring) hlater hs hside hoL hoH
  have hresult := And.intro (hLlarge.trans hvalues.1) hvalues
  simpa only [s, Z, hj] using hresult

end Hilbert16.MixedLayers.ChargeLeadTransition
