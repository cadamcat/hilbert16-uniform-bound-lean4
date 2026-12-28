import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.WeightedCurves.WeightedCurveSweeps
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.Weighted.Growth
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.DetunedSafeColumn
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.OverlayRawBounds
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PlanControls
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PoleSlope
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PoleSlopeAux
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PoleSweeps
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.ScaleDomination
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.WholeRoomRawBounds
import Hilbert16.MixedLayers.Weighted.Pending.Sources
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.Transitions
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.RawBoundsTransport
import Hilbert16.OneRateLayers.Pending.RawBoundsPlanned
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.PlanRoom
/-! # Numerical column certificates of weighted charts read on the safe sets of the curve sweeps

The column certificate of a weighted chart on a family (`MixedWeightedChart.numericalColumnStructure`) asks a ready
column to be safe for the family pole sweeps on the frame overlay. Those sweeps are the real sweeps of the pole
lattices of the weighted labels of the working request, read at the inputs of the tests at the real part of the point
(`MixedWeightedChart.exists_overlay_poleSweeps_real`). At a real point past the cut the input of a test is the
complexified real source input, so a column is safe for the family sweeps as soon as the real source input of the
column is safe for every sweep of the weighted chart along curves (`MixedWeightedChart.curveSweeps`), and the real
source inputs on the entering window of every active exceptional band are safe for the sweeps that band owns
(`MixedWeightedChart.overlay_safeAt_of_curveSafe`). The certificate then reads on these sets
(`MixedWeightedChart.numericalColumnStructure_good`): these are the good sets of a request, fixed before the family.
Source: `08-mixed.tex:579–644,1138–1225,1285–1297`; `02-flags.tex:842–880`; `03-separation.tex:149–205`. -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers Hilbert16.CleanRoom
open scoped BigOperators Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A) (array : PairedArray m n b) (R : PacketRequest m n k b)

/-- The real sweep of a pole lattice point of a weighted label at a complex input: its multiple times the real part of
the pole ratio of the label at the point of its band. -/
def curveSweepValue (c : X.CurveSweepIndex array R) (z : ComplexSpace (n + k)) : ℝ :=
  (X.poleLattices (X.charge (curveLabelAlpha c.1.1 c.1.2.1)) c.1.2.2.2.2 c.1.1.2.val).multiple c.2 *
    ((X.poleRatio (X.charge (curveLabelAlpha c.1.1 c.1.2.1)) c.1.2.2.2.2).value
      ((X.basePres (X.charge (curveLabelAlpha c.1.1 c.1.2.1)) c.1.2.2.2.2).pointAt c.1.1.2.val z)).re

/-- The offset of a pole lattice point of a weighted label. -/
def curveSweepOffset (c : X.CurveSweepIndex array R) : ℝ :=
  (X.poleLattices (X.charge (curveLabelAlpha c.1.1 c.1.2.1)) c.1.2.2.2.2 c.1.1.2.val).offset c.2

/-- The period of a pole lattice point of a weighted label. -/
def curveSweepPeriod (c : X.CurveSweepIndex array R) : ℝ :=
  (X.poleLattices (X.charge (curveLabelAlpha c.1.1 c.1.2.1)) c.1.2.2.2.2 c.1.1.2.val).period c.2

end MixedWeightedChart

private theorem goodSweeps_mono_of_hasDeriv {G g : ℝ → ℝ} {c0 a1 b1 : ℝ}
    (hd : ∀ s, c0 < s → HasDerivAt G (g s) s) (hg : ∀ s, c0 < s → 0 ≤ g s)
    (ha : c0 < a1) (hab : a1 ≤ b1) : G a1 ≤ G b1 := by
  rcases eq_or_lt_of_le hab with rfl | h
  · exact le_rfl
  · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope G g h
      (fun x hx => (hd x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (lt_trans ha hx.1))
    have h1 : G b1 - G a1 = g ξ * (b1 - a1) := by
      rw [hξe, div_mul_cancel₀ _ (sub_pos.mpr h).ne']
    nlinarith [hg ξ (lt_trans ha hξ.1), sub_pos.mpr h]

private theorem goodSweeps_chart_cont_mono {W : PacketRequest m n k b} (T : PacketTest F n b W)
    {e : RateExpression m × ℝ} (he : ChartComparison e) :
    Continuous (e.1.eval T.path) ∧
      ∀ a1 b1 : ℝ, T.geometry.commonStart < a1 → a1 ≤ b1 →
        e.1.eval T.path a1 ≤ e.1.eval T.path b1 := by
  have hdiff : ∀ q, Differentiable ℝ (T.path.referenceLog q) := fun q =>
    (T.path.referenceLog_smooth q).differentiable (by simp)
  have hcont : ∀ q, Continuous (T.path.referenceLog q) := fun q => (hdiff q).continuous
  rcases he with ⟨q, hq⟩ | ⟨i, l, hil, hq⟩
  · rw [hq]
    refine ⟨hcont q, fun a1 b1 ha hab => goodSweeps_mono_of_hasDeriv
      (fun s _ => (hdiff q s).hasDerivAt)
      (fun s hs => (Real.exp_pos s).le.trans (poleSlope_exp_le_rate T true q hs)) ha hab⟩
  · rw [hq]
    refine ⟨(hcont i).add (continuous_const.mul (hcont l)), fun a1 b1 ha hab => ?_⟩
    refine goodSweeps_mono_of_hasDeriv
      (fun s _ => ((hdiff i s).hasDerivAt).add (((hdiff l s).hasDerivAt).const_mul (-1)))
      (fun s hs => ?_) ha hab
    have hst : (T.geometry.room true i).start < s := by
      rw [T.geometry.common_start]; exact hs
    have hord := T.geometry.real_rate_order true i i l s hst hil
    change 0 ≤ T.path.rate i s + -1 * T.path.rate l s
    linarith

private theorem goodSweeps_open_ready {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (comps : List (RateExpression m × ℝ)) (hchart : ∀ e ∈ comps, ChartComparison e)
    {a L : ℝ} (ha : T.geometry.commonStart < a) (_hL : 0 ≤ L)
    (hready1 : ∀ e ∈ comps, e.2 + 1 ≤ e.1.eval T.path a) :
    ∃ η : ℝ, 0 < η ∧ T.geometry.commonStart < a - η ∧
      ∀ v ≥ a - η, (⟨comps⟩ : RateThreshold m).Ready T.path v := by
  have hev_list : ∀ᶠ v : ℝ in nhds a, ∀ e ∈ comps, e.2 ≤ e.1.eval T.path v := by
    induction comps with
    | nil => filter_upwards with _ _ h; simp at h
    | cons e tl ih =>
      have hc := (goodSweeps_chart_cont_mono T (hchart e List.mem_cons_self)).1.continuousAt (x := a)
      have hev_e : ∀ᶠ v : ℝ in nhds a, e.2 ≤ e.1.eval T.path v :=
        hc.eventually (Ici_mem_nhds (by linarith [hready1 e List.mem_cons_self]))
      have hev_tl := ih (fun e' he' => hchart e' (List.mem_cons_of_mem e he'))
        (fun e' he' => hready1 e' (List.mem_cons_of_mem e he'))
      filter_upwards [hev_e, hev_tl] with v hv1 hv2 e' he'
      rcases List.mem_cons.mp he' with rfl | hm
      · exact hv1
      · exact hv2 e' hm
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hev_list.and (Ioi_mem_nhds ha))
  refine ⟨ε / 2, half_pos hε, ?_, ?_⟩
  · have hd : dist (a - ε / 2) a < ε := by
      rw [Real.dist_eq, show a - ε / 2 - a = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    exact (hball hd).2
  · intro v hv e he
    have hd : dist (a - ε / 2) a < ε := by
      rw [Real.dist_eq, show a - ε / 2 - a = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have ⟨h_at, h_st⟩ := hball hd
    exact (h_at e he).trans ((goodSweeps_chart_cont_mono T (hchart e he)).2 (a - ε / 2) v h_st hv)


/-- **The family pole sweeps on the frame overlay, with their values.** As
`MixedWeightedChart.exists_overlay_poleSweeps`, over the pole lattices of the weighted labels of the working request
(`MixedWeightedChart.CurveSweepIndex`), and with the sweeps named: the value of a sweep at a point is its real sweep
(`MixedWeightedChart.curveSweepValue`) at the input of the test at the real part of the point, its owner is the band
of its label, and its offset and period are those of its lattice point. -/
theorem MixedWeightedChart.exists_overlay_poleSweeps_real (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R O : PacketRequest m n k b}
    (hO : (X.plan array R).working.Refines O) {ι : Type}
    (T : ControlledPacketTests F b O ι)
    (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i)) :
    ∃ S : FamilyPoleSweeps (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl)
        (X.CurveSweepIndex array R),
      (∀ i c z, S.value i c z = ((X.curveSweepValue array R c
        (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).input ((z.re : ℝ) : ℂ)) : ℝ) : ℂ)) ∧
      (∀ c, S.owner c = c.1.1.2) ∧ (∀ c, S.offset c = X.curveSweepOffset array R c) ∧
      (∀ c, S.period c = X.curveSweepPeriod array R c) ∧
      ∀ (Cw δ : ℝ) (i : ι) (u : ℝ),
        ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.commonStart < u →
        S.SafeAt Cw δ i u →
        ∀ sign (j : Fin m) (α : Space j.val),
          (X.plan array R).working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
          X.LabelWeighted array sign j α → j ≤ X.binNode → ∀ (hν : 0 ≤ X.charge α)
            (l : Fin (X.poleLattices _ hν j.val).count) (q : ℤ),
            2 * δ ≤ |(X.poleLattices _ hν j.val).multiple l *
                ((X.poleRatio _ hν).value
                  ((X.basePres _ hν).pointAt j.val
                    (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).input (u : ℂ)))).re -
              ((X.poleLattices _ hν j.val).offset l +
                (X.poleLattices _ hν j.val).period l * q)| := by
  classical
  let P := (X.plan array R).working.frameOverlay O
  let Tf := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  let σ := X.CurveSweepIndex array R
  have hside := (X.overlay_room_controls array hO).1
  have hjet : 2 ≤ P.jetOrder := (X.plan_jetOrder array R).trans hO.2.2.2.2.2.2.2.2.1
  obtain ⟨M, pw, εm, hctrl⟩ := X.overlay_chartControlled_of_evaluation array hO T Ev
  let αof (c : σ) := MixedWeightedChart.curveLabelAlpha c.1.1 c.1.2.1
  let hνof (c : σ) : 0 ≤ X.charge (αof c) := c.1.2.2.2.2
  let owner (c : σ) : Fin m := c.1.1.2
  let hleadof (c : σ) : X.lead < owner c := c.1.2.2.1.2.2.1
  let hbinof (c : σ) : owner c ≤ X.binNode := c.1.2.2.2.1
  let lattof (c : σ) := X.poleLattices (X.charge (αof c)) (hνof c) (owner c).val
  let realVal (i : ι) (c : σ) (v : ℝ) : ℝ :=
    (lattof c).multiple c.2 *
      ((X.poleRatio (X.charge (αof c)) (hνof c)).value
        ((X.basePres (X.charge (αof c)) (hνof c)).pointAt (owner c).val
          ((Tf.test i).input (v : ℂ)))).re
  choose Cs hCs0 hsweep using fun c : σ =>
    X.pole_sweeps (X.charge (αof c)) (hνof c) (owner c) (hleadof c) (hbinof c)
      P hside hjet M pw εm Tf.commonBound
  choose Cd Hd hCd0 hHdChart hslope using fun c : σ =>
    X.pole_slope (X.charge (αof c)) (hνof c) (owner c) (hleadof c) (hbinof c) P M pw εm
  let Ctot : ℝ := ∑ c : σ, (Cs c + Cd c)
  have hCtot0 : 0 ≤ Ctot := Finset.sum_nonneg fun c _ => add_nonneg (hCs0 c) (hCd0 c)
  have hChartMem : ∀ {e : RateExpression m × ℝ}, ChartComparison e →
      ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1 := by
    rintro e (⟨q, hq⟩ | ⟨q1, q2, h12, hq⟩)
    · obtain ⟨t, ht, hte⟩ := Tf.logarithm_comparisons q; exact ⟨t, ht, hq.trans hte.symm⟩
    · obtain ⟨t, ht, hte⟩ := Tf.gap_comparisons q1 q2 h12; exact ⟨t, ht, hq.trans hte.symm⟩
  refine ⟨{
    value := fun i c z => ((realVal i c z.re : ℝ) : ℂ)
    owner := owner
    offset := fun c => (lattof c).offset c.2
    period := fun c => (lattof c).period c.2
    period_positive := fun c => (lattof c).period_positive c.2
    constant := Ctot
    constant_nonnegative := hCtot0
    shift := ⟨fun _ => 0, fun _ => le_rfl, tendsto_const_nhds⟩
    complex_shift := fun _ _ _ _ _ _ => by simp
    far := fun Xv V => by
      choose Hs hHsChart hHsBound using fun c : σ => hsweep c (max Xv 1) V
      let baseComps : List (RateExpression m × ℝ) :=
        (Finset.univ : Finset σ).toList.flatMap fun c => (Hs c).comparisons ++ (Hd c).comparisons
      have hbaseChart : ∀ e ∈ baseComps, ChartComparison e := by
        intro e he
        obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp he
        rcases List.mem_append.mp hc with h1 | h2
        · exact hHsChart c e h1
        · exact hHdChart c e h2
      let comps := baseComps.map fun e => (e.1, e.2 + 1)
      have hcompsExpr : ∀ e ∈ comps, ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1 := by
        intro e he
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
        exact hChartMem (hbaseChart e₀ he₀)
      refine ⟨⟨comps⟩, hcompsExpr, ?_, ?_⟩
      · intro i e he
        obtain ⟨t, ht, het⟩ := hcompsExpr e he
        simpa [het] using Tf.comparisons_diverge i t ht
      · intro i a L ha hready c
        by_cases hL : 0 ≤ L
        · have ha_mem : a ∈ Icc a (a + L) := ⟨le_rfl, by linarith⟩
          have hready1 : ∀ e ∈ baseComps, e.2 + 1 ≤ e.1.eval (Tf.test i).path a := fun e he =>
            hready a ha_mem (e.1, e.2 + 1) (List.mem_map.mpr ⟨e, he, rfl⟩)
          obtain ⟨η, hη, haη, hallReady⟩ := goodSweeps_open_ready (Tf.test i) baseComps
            hbaseChart ha hL hready1
          have hcMemHs : ∀ e ∈ (Hs c).comparisons, e ∈ baseComps := fun e he =>
            List.mem_flatMap.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c),
              List.mem_append_left _ he⟩
          have hcMemHd : ∀ e ∈ (Hd c).comparisons, e ∈ baseComps := fun e he =>
            List.mem_flatMap.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c),
              List.mem_append_right _ he⟩
          obtain ⟨x, hx1, hx2, hxB⟩ := hHsBound c (Tf.test i) (hctrl i)
            (fun q a' _ ha₂ u hu hdom => Tf.ordinary_jet_bound i q a' (ha₂.trans hjet) u hdom
              ((Tf.test i).cut_lt_of_commonStart_lt hu).le)
            c.2 (a - η) (L + 2 * η) haη
            (fun v hv => fun e he => hallReady v hv.1 e (hcMemHs e he))
          refine ⟨x, hx1, hx2, fun u hu => ?_⟩
          have hu_ext : u ∈ Icc (a - η) ((a - η) + (L + 2 * η)) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
          obtain ⟨hxeq, hxXv, hxV, hxCurv⟩ := hxB u hu_ext
          have hev_eq : x =ᶠ[nhds u] realVal i c := by
            filter_upwards [Ioo_mem_nhds (by linarith [hu.1] : a - η < u)
              (by linarith [hu.2] : u < (a - η) + (L + 2 * η))] with v hv
            exact (hxB v ⟨hv.1.le, hv.2.le⟩).1
          have hder_eq : deriv x u = deriv (realVal i c) u := hev_eq.deriv_eq
          have hC_le : Cs c + Cd c ≤ Ctot := Finset.single_le_sum (f := fun c' => Cs c' + Cd c')
            (fun c' _ => add_nonneg (hCs0 c') (hCd0 c')) (Finset.mem_univ c)
          have hxpos : 0 < x u := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right Xv 1)) hxXv
          have hslope_u := (hslope c (Tf.test i) (hctrl i) c.2 u (lt_of_lt_of_le ha hu.1)
            (fun e he => hallReady u (by linarith [hu.1]) e (hcMemHd e he))).2
          have hsc0 : 0 ≤ (Tf.test i).path.scale (owner c) u := (Real.exp_pos _).le
          have hrt0 : 0 ≤ (Tf.test i).path.rate (owner c) u :=
            (Real.exp_pos u).le.trans (poleSlope_exp_le_rate (Tf.test i) true (owner c) (lt_of_lt_of_le ha hu.1))
          refine ⟨by simpa using hxeq, (le_max_left Xv 1).trans hxXv, hxV, ?_, ?_⟩
          · exact hxCurv.trans (div_le_div_of_nonneg_right (by linarith [hCd0 c]) hxpos.le)
          · rw [hder_eq]
            exact (le_abs_self _).trans (hslope_u.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith [hCs0 c]) hsc0) hrt0))
        · refine ⟨fun _ => 0, differentiable_const 0, by simp [differentiable_const], ?_⟩
          intro u hu; exfalso; linarith [hu.1, hu.2] }, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, ?_⟩
  intro Cw δ i u hu hSafe sign j α hl hw hjb hν l q
  let base : X.CurveBaseLabel array R := ⟨(sign, ⟨j.castSucc, α⟩), mem_requestedMainLabels.mpr hl⟩
  let lbl : X.CurveLabel array R := ⟨(base, j), ⟨rfl, ⟨hw, hjb, hν⟩⟩⟩
  let c : σ := ⟨lbl, l⟩
  have h1 := hSafe.1 hu c q
  dsimp only at h1
  rw [Complex.ofReal_re, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
  simpa [realVal, lattof, αof, hνof, owner, MixedWeightedChart.curveLabelAlpha, c, lbl, base] using h1

/-- **The safe sets of the curve sweeps give safe columns of the family sweeps.** For pole sweeps on a family whose
values are the real sweeps of the weighted labels at the inputs of the tests at the real part of the point, with the
owners, offsets and periods of the lattice points, a column `u` after the common start is `δ`-safe for them when the
real source input of the test at `u` is `2δ`-safe for every sweep of the weighted chart along curves, and for every
active exceptional band `j` the real source inputs after the common start on its entering window about `u` are
`2δ`-safe for the sweeps owned by `j`.
Source: `02-flags.tex:852–877`; `03-separation.tex:149–172`; `08-mixed.tex:579–644`. -/
theorem MixedWeightedChart.overlay_safeAt_of_curveSafe (X : MixedWeightedChart word A) (columns : X.ColumnSweeps)
    (array : PairedArray m n b) (R : PacketRequest m n k b) {P : PacketRequest m n k b} {ι : Type}
    (Tf : ControlledPacketTests F b P ι) (Sw : FamilyPoleSweeps Tf (X.CurveSweepIndex array R))
    (hvalue : ∀ i c z, Sw.value i c z =
      ((X.curveSweepValue array R c ((Tf.test i).input ((z.re : ℝ) : ℂ)) : ℝ) : ℂ))
    (howner : ∀ c, Sw.owner c = c.1.1.2) (hoffset : ∀ c, Sw.offset c = X.curveSweepOffset array R c)
    (hperiod : ∀ c, Sw.period c = X.curveSweepPeriod array R c)
    (Cw δ : ℝ) (hδ : 0 ≤ δ) (i : ι) (u : ℝ) (hu : (Tf.test i).geometry.commonStart < u)
    (column : packetRealSourcePath (Tf.test i) u ∈ (X.curveSweeps columns array R).SafeFor (fun _ => True) δ)
    (window : ∀ (j : Fin m) (hj : 0 < j.val),
      (Tf.test i).path.scale j u / Real.rpow ((Tf.test i).path.referenceLog j u)
          ((Tf.test i).geometry.sidePower + 3) < (Tf.test i).path.enteringExceptional j →
      ∀ v : ℝ, (Tf.test i).geometry.commonStart < v →
        |(Tf.test i).path.referenceLog ⟨j.val - 1, by omega⟩ v -
            (Tf.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
          Cw * Real.log (2 + (Tf.test i).path.enteringExceptional j) →
        packetRealSourcePath (Tf.test i) v ∈
          (X.curveSweeps columns array R).SafeFor (fun c => (X.curveSweeps columns array R).owner c = j) δ) :
    Sw.SafeAt Cw δ i u := by
  have norm_eq : ∀ c (z : ℂ), (Tf.test i).geometry.commonStart < z.re → ∀ q : ℤ,
      ‖Sw.value i c z - ((Sw.offset c + Sw.period c * q : ℝ) : ℂ)‖ =
        |(X.curveSweeps columns array R).value c (packetRealSourcePath (Tf.test i) z.re) -
          ((X.curveSweeps columns array R).offset c + (X.curveSweeps columns array R).period c * q)| := by
    intro c z hz q
    rw [hvalue, hoffset, hperiod, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      MixedWeightedChart.curveSweeps_value_realSource X columns array R (Tf.test i)
        ((Tf.test i).cut_lt_of_commonStart_lt hz) c]
    rfl
  simp only [CurveSweeps.SafeFor, Set.mem_ofPred_eq] at column window
  refine ⟨fun _ c q => ?_, fun c sign z _ hre q => ?_, fun c h hact sign z _ _ hz hwin q => ?_⟩
  · have hnorm := norm_eq c (u : ℂ) (by simpa using hu) q
    simp only [Complex.ofReal_re] at hnorm
    rw [hnorm]
    exact column c trivial q
  · have hz : (Tf.test i).geometry.commonStart < z.re := hre ▸ hu
    rw [norm_eq c z hz q, hre]
    exact le_trans (by linarith : δ ≤ 2 * δ) (column c trivial q)
  · rw [norm_eq c z hz q]
    exact le_trans (by linarith : δ ≤ 2 * δ) (window (Sw.owner c) h hact z.re hz hwin c (howner c).symm q)

/-- **Detuned differentiated bounds on the frame overlay of a weighted chart plan, with their truncations.** As
`MixedWeightedChart.exists_overlay_differentiatedBounds`, and the transitions of the bounds are truncated at their
source prefixes and the background transitions at the source prefixes of the background atlas: the raw bounds take
the truncations of the plan (`exists_rawPacketBounds_planned`), keep them through the unweakening
(`rawPacketBounds_unweaken_truncation`) and the differentiated bounds read from them keep them
(`exists_chartBounds_of_rawBounds_provenance`); the plan truncates at the source prefixes.
Source: `08-mixed.tex:1138–1225,1279–1306`; `03-separation.tex:91–112,149–205`; `04-calculus.tex:90–158`. -/
theorem MixedWeightedChart.exists_overlay_differentiatedBounds_truncated (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (harray : array = X.array)
    {R O : PacketRequest m n k b} (hO : (X.plan array R).working.Refines O) {ι : Type}
    (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (X.plan array R).comparisons)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed)
    (Sw : FamilyPoleSweeps (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl)
      (WeightedSweepIndex X array R))
    (hSdet : ∀ (Cw δ : ℝ) (i : ι) (u : ℝ),
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.commonStart < u →
      Sw.SafeAt Cw δ i u →
      ∀ sign (j : Fin m) (α : Space j.val),
        (X.plan array R).working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        X.LabelWeighted array sign j α → j ≤ X.binNode → ∀ (hν : 0 ≤ X.charge α)
          (l : Fin (X.poleLattices _ hν j.val).count) (q : ℤ),
          2 * δ ≤ |(X.poleLattices _ hν j.val).multiple l *
              ((X.poleRatio _ hν).value
                ((X.basePres _ hν).pointAt j.val
                  (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).input (u : ℂ)))).re -
            ((X.poleLattices _ hν j.val).offset l +
              (X.poleLattices _ hν j.val).period l * q)|)
    (Hextra : RateThreshold m)
    (hHextra : ∀ e ∈ Hextra.comparisons,
      ∃ t ∈ (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).threshold.comparisons,
        e.1 = t.1)
    (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ D : DifferentiatedPacketBounds
        (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      (∀ e ∈ Hextra.comparisons, e ∈ D.threshold.comparisons) ∧
      (∀ src : PacketSourceIndex D.toUniformPacketBounds,
        src.term.mechanism.joinIndex = none) ∧
      (∀ i u, ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.commonStart < u →
        D.threshold.Ready ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).path u →
        Sw.SafeAt ((X.plan array R).working.frameOverlay O).collarWindowConstant δ i u →
        SafeColumn (E' i) D.threshold D.constant u) ∧
      (∀ t ht, (D.transition t ht).truncation =
        sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation (((X.jet array).toCore X.nodes_pos).backgroundAtlas l).tree sign j 0 t.budget := by
  let P := (X.plan array R).working.frameOverlay O
  let Tf := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  let R₀ := weightedColumnRequest R O
  have hQP : (X.plan array R₀).working.Refines P := X.plan_columnControls_refines array hO
  have htaylor : (X.plan array R₀).working.taylorOrder = P.taylorOrder := by
    rw [X.plan_columnControls_working]; rfl
  have hlabels : (X.plan array R₀).working.labels = P.labels := by
    rw [X.plan_columnControls_working]; rfl
  have hwords : (X.plan array R₀).working.derivatives = P.derivatives := by
    rw [X.plan_columnControls_working]; rfl
  have htrans : (X.plan array R₀).working.transitions = P.transitions := by
    rw [X.plan_columnControls_working]; rfl
  have hnorms : (X.plan array R₀).working.normalizations = P.normalizations := by
    rw [X.plan_columnControls_working]; rfl
  have hinter : (X.plan array R₀).working.safeIntervalLength = P.safeIntervalLength := by
    rw [X.plan_columnControls_working]; rfl
  have hcollar : (X.plan array R₀).working.collarWindowConstant = P.collarWindowConstant := by
    rw [X.plan_columnControls_working]; rfl
  have hback : (X.plan array R₀).working.backstep = P.backstep := by
    rw [X.plan_columnControls_working]; rfl
  let Tq := Tf.weaken hQP htaylor
  let seedQ := fun i => (seed i).weaken hQP
  let EQ := fun i => (E' i).weaken hQP
  have windowQ : PacketFamilyCoverage Tq seedQ := by
    obtain ⟨H, expr, ready⟩ := window
    exact ⟨H, expr, ready⟩
  have hEQ : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (Tq.test i) (seedQ i) (EQ i) :=
    fun i => ⟨(hE i).lift, (hE i).domain, (hE i).raw_jet, (hE i).background_jet,
      (hE i).backgroundRaw_domain, (hE i).backgroundRaw_jet, (hE i).cutoff_domain,
      (hE i).cutoff_jet, (hE i).cutoff_overlap⟩
  have hcovQ : Tq.Covers (X.plan array R₀).comparisons := by
    rw [X.plan_columnControls_comparisons]
    exact hT
  have hDetQ := X.eventually_detuned_rawSafeColumn array hO T hrooms seed E' hE Sw hSdet δ hδ hδ2
  have hExtraQ : EventuallyInThreshold Tq (fun _ H => ∀ e ∈ Hextra.comparisons, e ∈ H.comparisons) :=
    ⟨0, Hextra, hHextra, fun _ _ _ hkeep => hkeep⟩
  have hCombQ := eventuallyInThreshold_and Tq hDetQ hExtraQ
  have hroomsQ : ∀ i, ChartTestRooms X.extension (Tq.test i) := by
    intro i
    have hback : (X.plan array R₀).working.backstep = O.backstep := by
      rw [X.plan_columnControls_working]
    have rooms (sign : Bool) (j : Fin m) :
        (Tq.test i).geometry.room sign j = (T.test i).geometry.room sign j :=
      (T.test i).weaken_room_of_backstep
        (hQP.trans (PacketRequest.frameOverlay_refines_right hO)) hback sign j
    unfold ChartTestRooms
    simp only [rooms]
    exact hrooms i
  obtain ⟨Bq, hBqtr, ⟨ hQsafe, hQextra⟩, hreadySeed⟩ := exists_rawPacketBounds_planned Tq EQ
    (fun i sign r _ => chartNormalization (EQ i) sign r)
    (X.plan array R₀).truncation (eventually_scale_large Tq)
    (X.eventualGrowth array R₀ Tq seedQ EQ hEQ hroomsQ)
    (X.eventualTransitions_of_cases array R₀ Tq seedQ EQ harray hcovQ hroomsQ hEQ windowQ)
    (X.eventualSources_of_defect array harray R₀ Tq hcovQ hroomsQ seedQ EQ hEQ windowQ
      (X.defectBound array R₀ Tq hcovQ hroomsQ seedQ EQ hEQ))
    _ (eventuallyInThreshold_and Tq hCombQ windowQ.event)
  obtain ⟨Bf, hBfK, hBfH, _, hBftr⟩ := rawPacketBounds_unweaken_truncation hQP htaylor hlabels hwords htrans
    hnorms hinter hcollar hback rfl Tf E' Bq
  have hroom : P.ordinary.larger ⊆ X.extension.domain := (X.overlay_room_controls array hO).2.2.2
  obtain ⟨Mbg, hMbg⟩ := X.overlay_background_bounded array hO
  let bt := fun l sign j t (_ : t ∈ P.transitions) (_ : t.Matches sign j 0) =>
    sourcePrefixTruncation (((X.jet array).toCore X.nodes_pos).backgroundAtlas l).tree
      sign j 0 t.budget
  obtain ⟨D₀, hD₀tr, hD₀bt, _, hD₀H, _, hD₀cut⟩ := exists_chartBounds_of_rawBounds_provenance
    (X.jet array) X.nodes_pos Tf seed E' hE hroom ⟨Mbg, hMbg⟩ Bf
    (fun i z time => hreadySeed i z
      (show (Tf.test i).InWindow Bq.threshold z.re from hBfH ▸ time)) bt
    (fun l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)
    (fun l sign j t ht hm a ha => ((bt l sign j t ht hm).exact_terms a).mp ha |>.2)
  let K' : ℝ := max D₀.constant (Bf.constant + max 1 (Real.log (max 1 (max 0 Mbg))))
  let D := differentiatedPacketBounds_raiseConstant D₀ K' (le_max_left _ _)
    (fun i sign j z hz hr =>
      zero_le_one.trans (Bf.scale_large i sign j z hz (hD₀H ▸ hr)))
    (fun i sign j hj z hcol hdom hr =>
      zero_le_one.trans (Bf.scale_large_entering i sign j hj z hcol hdom (hD₀H ▸ hr)))
  have hDH : D.threshold = Bq.threshold := hD₀H.trans hBfH
  refine ⟨D, ?_, ?_, ?_, fun t ht => (hD₀tr t ht).trans ((hBftr t ht).trans (hBqtr t _)),
    fun l sign j t ht matchAt => hD₀bt l sign j t ht matchAt⟩
  · intro e he
    rw [hDH]
    exact hQextra e he
  · intro src
    exact hD₀cut ⟨src.member, src.sign, src.band, src.atom, src.requested, src.word,
      src.word_requested, src.direction, src.index⟩
  · intro i u hu hready hsafe
    have hreadyQ : Bq.threshold.Ready (Tq.test i).path u := hDH ▸ hready
    have huQ : (Tq.test i).geometry.commonStart < u := by
      change ((Tf.test i).weaken hQP).geometry.commonStart < u
      rw [(Tf.test i).weaken_commonStart_of_backstep hQP hback]
      exact hu
    have hrawQ := hQsafe i u huQ hreadyQ hsafe
    have hrawF : RawSafeColumn (E' i) Bf.threshold Bf.constant u := by
      rw [hBfH, hBfK]
      exact detuned_rawSafeColumn_unweaken hQP hlabels rfl hwords hcollar hback hrawQ
    have hsafeF : SafeColumn (E' i) Bf.threshold K' u :=
      X.overlay_safeColumn_of_raw array hE hroom hMbg Bf
        (fun i z hz => D₀.coverage i z (by rw [hD₀H]; exact hz))
        (le_max_right D₀.constant _) hrawF
    change SafeColumn (E' i) D₀.threshold K' u
    rwa [hD₀H]

/-- **Numerical column certificates of a weighted chart read on the safe sets of its curve sweeps.** As the sweep
branch of `MixedWeightedChart.numericalColumnStructure`: for every `δ ∈ (0, 1/2]` re-evaluations with the old lifts and
the backgrounds of the chart, and differentiated bounds with their numerical cross control and only cutoff sources,
with the source truncations on the transitions and the background transitions, whose safe columns include every
ready column after the common start at which the real source input is `2δ`-safe for
every sweep of the weighted chart along curves, and the real source inputs on the entering window of every active
exceptional band, with the collar window constant of the frame overlay, are `2δ`-safe for the sweeps that band owns.
Source: `08-mixed.tex:579–644,1138–1225,1285–1297`; `03-separation.tex:149–205`. -/
theorem MixedWeightedChart.numericalColumnStructure_good (X : MixedWeightedChart word A) (columns : X.ColumnSweeps)
    (array : PairedArray m n b) (harray : array = X.array) :
    ∀ (R O : PacketRequest m n k b) (hO : (X.plan array R).working.Refines O) (ι : Type)
      (T : ControlledPacketTests F b O ι),
      T.Covers (X.plan array R).comparisons →
      (∀ i, ChartTestRooms X.extension (T.test i)) →
      ∀ Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
        ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i),
      (∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (Ev i)) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ Ev' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
          ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i),
        (∀ i, (Ev' i).lift = (Ev i).lift) ∧
        (∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (Ev' i)) ∧
        ∃ Db : DifferentiatedPacketBounds (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) Ev',
          NumericalChartFrameCrossControl (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) Db ∧
          (∀ src : PacketSourceIndex Db.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
          (∀ t ht, (Db.transition t ht).truncation =
            sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree t.sign t.band t.prefixValues t.budget) ∧
          (∀ l sign j t ht matchAt, (Db.background_transition l sign j t ht matchAt).truncation =
            sourcePrefixTruncation (((X.jet array).toCore X.nodes_pos).backgroundAtlas l).tree sign j 0 t.budget) ∧
          ∀ i u, ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.commonStart < u →
            Db.threshold.Ready ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).path u →
            packetRealSourcePath ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) u ∈
              (X.curveSweeps columns array R).SafeFor (fun _ => True) δ →
            (∀ (j : Fin m) (hj : 0 < j.val),
              ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).path.scale j u /
                  Real.rpow (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).path.referenceLog
                    j u) (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.sidePower + 3) <
                ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).path.enteringExceptional j →
              ∀ v : ℝ, ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.commonStart < v →
                |((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).path.referenceLog
                      ⟨j.val - 1, by omega⟩ v -
                    ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).path.referenceLog
                      ⟨j.val - 1, by omega⟩ u| ≤
                  ((X.plan array R).working.frameOverlay O).collarWindowConstant *
                    Real.log (2 + ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).path.enteringExceptional j) →
                packetRealSourcePath ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) v ∈
                  (X.curveSweeps columns array R).SafeFor
                    (fun c => (X.curveSweeps columns array R).owner c = j) δ) →
            SafeColumn (Ev' i) Db.threshold Db.constant u := by
  intro R O hO ι T hT hrooms Ev hEv δ hδ hδ2
  obtain ⟨Sw, hvalue, howner, hoffset, hperiod, hSdet⟩ := X.exists_overlay_poleSweeps_real array hO T Ev
  obtain ⟨seed, E', hE, window, hlift, hbgEv, hdom⟩ := X.exists_overlay_reevaluation array hO T hrooms Ev hEv
  obtain ⟨Kr, H_dom, hKr, hHdom, hraw⟩ :=
    X.overlay_nonterminal_rawBounds array hO T hrooms seed E' hE
  obtain ⟨Db, hDH, hcut, hsafe, htr, hbt⟩ := X.exists_overlay_differentiatedBounds_truncated array harray hO T hT
    hrooms seed E' hE window Sw hSdet H_dom hHdom δ hδ hδ2
  exact ⟨E', hlift, hbgEv, Db,
    X.overlay_crossControl array harray hO T seed E' hE hdom Kr H_dom hKr hraw Db hDH hcut, hcut, htr, hbt,
    fun i u hu hready column windows => hsafe i u hu hready
      (X.overlay_safeAt_of_curveSafe columns array R _ Sw hvalue howner hoffset hperiod _ δ hδ.le i u hu
        column windows)⟩

#print axioms MixedWeightedChart.exists_overlay_poleSweeps_real
#print axioms MixedWeightedChart.overlay_safeAt_of_curveSafe
#print axioms MixedWeightedChart.exists_overlay_differentiatedBounds_truncated
#print axioms MixedWeightedChart.numericalColumnStructure_good

end Hilbert16.MixedLayers
