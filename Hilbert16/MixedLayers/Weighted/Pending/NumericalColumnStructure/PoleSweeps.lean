import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PlanControls
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PoleSlope
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PoleSlopeAux
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.PlanRoom
/-!
# Finite family pole sweeps on the frame overlay of a weighted chart plan
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private def sweepBaseLabel (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R : PacketRequest m n k b) : Type :=
  {l : Bool × PacketLabel m // l ∈ requestedMainLabels (X.plan array R).working}

private instance (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R : PacketRequest m n k b) : Fintype (sweepBaseLabel X array R) := by
  unfold sweepBaseLabel; infer_instance

private def sweepLabelAlpha {X : MixedWeightedChart word A} {array : PairedArray m n b}
    {R : PacketRequest m n k b} (p : sweepBaseLabel X array R × Fin m)
    (h : p.1.val.2.1 = p.2.castSucc) : Space p.2.val :=
  cast (congrArg Space (by simpa using congrArg Fin.val h)) p.1.val.2.2

private def sweepLabelIndex (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R : PacketRequest m n k b) : Type :=
  Σ p : sweepBaseLabel X array R × Fin m,
    {h : p.1.val.2.1 = p.2.castSucc //
      X.LabelWeighted array p.1.val.1 p.2 (sweepLabelAlpha p h) ∧
        p.2 ≤ X.binNode ∧ 0 ≤ X.charge (sweepLabelAlpha p h)}

private instance (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R : PacketRequest m n k b) : Fintype (sweepLabelIndex X array R) :=
  Fintype.ofInjective (fun l : sweepLabelIndex X array R => l.1) (by
    intro x y hxy
    rcases x with ⟨px, xrest⟩
    rcases y with ⟨py, yrest⟩
    dsimp at hxy
    subst hxy
    rw [Subsingleton.elim xrest yrest])

/-- Finite index of all positive-multiple pole lattices of requested weighted labels up to the bin node. -/
def WeightedSweepIndex (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R : PacketRequest m n k b) : Type :=
  Σ l : sweepLabelIndex X array R,
    Fin ((X.poleLattices (X.charge (sweepLabelAlpha l.1 l.2.1)) l.2.2.2.2 l.1.2.val).count)

instance (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R : PacketRequest m n k b) : Fintype (WeightedSweepIndex X array R) := by
  unfold WeightedSweepIndex; infer_instance

instance (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R : PacketRequest m n k b) : Finite (WeightedSweepIndex X array R) :=
  Finite.of_fintype _

private theorem poleSweeps_mono_of_hasDeriv {G g : ℝ → ℝ} {c0 a1 b1 : ℝ}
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

private theorem poleSweeps_chart_cont_mono {W : PacketRequest m n k b} (T : PacketTest F n b W)
    {e : RateExpression m × ℝ} (he : ChartComparison e) :
    Continuous (e.1.eval T.path) ∧
      ∀ a1 b1 : ℝ, T.geometry.commonStart < a1 → a1 ≤ b1 →
        e.1.eval T.path a1 ≤ e.1.eval T.path b1 := by
  have hdiff : ∀ q, Differentiable ℝ (T.path.referenceLog q) := fun q =>
    (T.path.referenceLog_smooth q).differentiable (by simp)
  have hcont : ∀ q, Continuous (T.path.referenceLog q) := fun q => (hdiff q).continuous
  rcases he with ⟨q, hq⟩ | ⟨i, l, hil, hq⟩
  · rw [hq]
    refine ⟨hcont q, fun a1 b1 ha hab => poleSweeps_mono_of_hasDeriv
      (fun s _ => (hdiff q s).hasDerivAt)
      (fun s hs => (Real.exp_pos s).le.trans (poleSlope_exp_le_rate T true q hs)) ha hab⟩
  · rw [hq]
    refine ⟨(hcont i).add (continuous_const.mul (hcont l)), fun a1 b1 ha hab => ?_⟩
    refine poleSweeps_mono_of_hasDeriv
      (fun s _ => ((hdiff i s).hasDerivAt).add (((hdiff l s).hasDerivAt).const_mul (-1)))
      (fun s hs => ?_) ha hab
    have hst : (T.geometry.room true i).start < s := by
      rw [T.geometry.common_start]; exact hs
    have hord := T.geometry.real_rate_order true i i l s hst hil
    change 0 ≤ T.path.rate i s + -1 * T.path.rate l s
    linarith

private theorem poleSweeps_open_ready {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (comps : List (RateExpression m × ℝ)) (hchart : ∀ e ∈ comps, ChartComparison e)
    {a L : ℝ} (ha : T.geometry.commonStart < a) (_hL : 0 ≤ L)
    (hready1 : ∀ e ∈ comps, e.2 + 1 ≤ e.1.eval T.path a) :
    ∃ η : ℝ, 0 < η ∧ T.geometry.commonStart < a - η ∧
      ∀ v ≥ a - η, (⟨comps⟩ : RateThreshold m).Ready T.path v := by
  have hev_list : ∀ᶠ v : ℝ in nhds a, ∀ e ∈ comps, e.2 ≤ e.1.eval T.path v := by
    induction comps with
    | nil => filter_upwards with _ _ h; simp at h
    | cons e tl ih =>
      have hc := (poleSweeps_chart_cont_mono T (hchart e List.mem_cons_self)).1.continuousAt (x := a)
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
    exact (h_at e he).trans ((poleSweeps_chart_cont_mono T (hchart e he)).2 (a - ε / 2) v h_st hv)

/-- Construct the `δ`-independent `FamilyPoleSweeps` on the frame overlay, together with the
real-detuning projection from `FamilyPoleSweeps.SafeAt` to every weighted requested label. -/
theorem MixedWeightedChart.exists_overlay_poleSweeps (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R O : PacketRequest m n k b}
    (hO : (X.plan array R).working.Refines O) {ι : Type}
    (T : ControlledPacketTests F b O ι)
    (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i)) :
    ∃ S : FamilyPoleSweeps (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl)
        (WeightedSweepIndex X array R),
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
  let σ := WeightedSweepIndex X array R
  have hside := (X.overlay_room_controls array hO).1
  have hjet : 2 ≤ P.jetOrder := (X.plan_jetOrder array R).trans hO.2.2.2.2.2.2.2.2.1
  obtain ⟨M, pw, εm, hctrl⟩ := X.overlay_chartControlled_of_evaluation array hO T Ev
  let αof (c : σ) := sweepLabelAlpha c.1.1 c.1.2.1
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
          obtain ⟨η, hη, haη, hallReady⟩ := poleSweeps_open_ready (Tf.test i) baseComps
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
          intro u hu; exfalso; linarith [hu.1, hu.2] }, ?_⟩
  intro Cw δ i u hu hSafe sign j α hl hw hjb hν l q
  let base : sweepBaseLabel X array R :=
    ⟨(sign, ⟨j.castSucc, α⟩), mem_requestedMainLabels.mpr hl⟩
  let lbl : sweepLabelIndex X array R := ⟨(base, j), ⟨rfl, ⟨by simpa [sweepLabelAlpha] using hw,
    hjb, by simpa [sweepLabelAlpha] using hν⟩⟩⟩
  let c : σ := ⟨lbl, l⟩
  have h1 := hSafe.1 hu c q
  dsimp only at h1
  rw [Complex.ofReal_re, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
  simpa [realVal, lattof, αof, hνof, owner, sweepLabelAlpha, c, lbl, base] using h1

#print axioms MixedWeightedChart.exists_overlay_poleSweeps

end Hilbert16.MixedLayers
