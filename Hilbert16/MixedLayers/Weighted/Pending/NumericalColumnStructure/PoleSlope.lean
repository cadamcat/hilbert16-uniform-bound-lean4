import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.ChartRealColumn
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PoleSlopeAux
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PoleSlopeFinish
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PoleSlopeShift
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-!
# Real-ray slope upper bound for the pole sweeps of a weighted chart
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Along the real column after the common start, each positive-multiple sweep of the retained
ratio is differentiable and its derivative is at most a chart-determined constant times the owner
band's scale and rate, beyond a chart comparison threshold.
Source: `02-flags.tex:866–868,900–916`; `08-mixed.tex:611–644`. -/
theorem MixedWeightedChart.pole_slope (X : MixedWeightedChart word A)
    (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m) (_hjl : X.lead < j) (hjb : j ≤ X.binNode)
    (W : PacketRequest m n k b) (M : ℝ) (pw : ℕ) (εm : VanishingModulus) :
    ∃ (Cd : ℝ) (H : RateThreshold m), 0 ≤ Cd ∧ (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ (T : PacketTest F n b W),
        ChartControlledTest X.extension X.boxRoom M pw εm T →
        ∀ (i : Fin (X.poleLattices ν hν j.val).count) (u : ℝ),
          T.geometry.commonStart < u → H.Ready T.path u →
          DifferentiableAt ℝ (fun v : ℝ => (X.poleLattices ν hν j.val).multiple i *
            ((X.poleRatio ν hν).value
              ((X.basePres ν hν).pointAt j.val (T.input (v : ℂ)))).re) u ∧
          |deriv (fun v : ℝ => (X.poleLattices ν hν j.val).multiple i *
            ((X.poleRatio ν hν).value
              ((X.basePres ν hν).pointAt j.val (T.input (v : ℂ)))).re) u| ≤
            Cd * T.path.scale j u * T.path.rate j u := by
  classical
  let P := X.basePres ν hν
  let Q := X.poleRatio ν hν
  let Latt := X.poleLattices ν hν j.val
  have hclosed : Metric.closedBall (complexify b) (2 * X.radius) ⊆ X.baseData.ordinaryDomain :=
    (Metric.closedBall_subset_ball (by linarith [X.radius_pos])).trans X.ball_inside
  have hclosedP : Metric.closedBall (complexify b) (2 * X.radius) ⊆ P.ordinaryDomain := by
    rwa [X.basePres_ordinary ν hν]
  obtain ⟨Ku, Lu, hKu0, hLu0, hKub, hLub⟩ :=
    poleSlope_analytic_ball_bounds (X.pole_coefficients ν hν).1 X.radius_pos hclosed
  choose Knt Lnt hKnt0 hLnt0 hKntb hLntb using fun t : Fin P.count =>
    poleSlope_analytic_ball_bounds ((X.pole_coefficients ν hν).2.1 t) X.radius_pos hclosed
  choose Kdt Ldt hKdt0 hLdt0 hKdtb hLdtb using fun t : Fin P.count =>
    poleSlope_analytic_ball_bounds ((X.pole_coefficients ν hν).2.2 t) X.radius_pos hclosed
  choose Kft Lft hKft0 hLft0 hKftb hLftb using fun t : Fin P.count =>
    poleSlope_analytic_ball_bounds (P.factor_analytic t) X.radius_pos hclosedP
  let Knum : ℝ := ∑ t, Knt t
  let Lnum : ℝ := ∑ t, Lnt t
  let Kden : ℝ := ∑ t, Kdt t
  let Lden : ℝ := ∑ t, Ldt t
  let Kfac : ℝ := ∑ t, Kft t
  let Lfac : ℝ := ∑ t, Lft t
  have hKnum0 : 0 ≤ Knum := Finset.sum_nonneg fun t _ => hKnt0 t
  have hLnum0 : 0 ≤ Lnum := Finset.sum_nonneg fun t _ => hLnt0 t
  have hKden0 : 0 ≤ Kden := Finset.sum_nonneg fun t _ => hKdt0 t
  have hLden0 : 0 ≤ Lden := Finset.sum_nonneg fun t _ => hLdt0 t
  have hKfac0 : 0 ≤ Kfac := Finset.sum_nonneg fun t _ => hKft0 t
  have hLfac0 : 0 ≤ Lfac := Finset.sum_nonneg fun t _ => hLft0 t
  let fidx : Fin P.count → Fin m := fun t =>
    ⟨flagFirstIndex (P.exponent t), poleSlope_firstIndex_lt_of_pos (P.exponent_positive t)⟩
  have hg : ∀ t, 0 < P.exponent t (fidx t) := fun t =>
    poleSlope_firstIndex_pos (P.exponent_positive t)
  let μ : ℝ := 1 / (1 + ∑ t, 1 / P.exponent t (fidx t))
  have hμ0 : 0 < μ := by
    have : 0 ≤ ∑ t, 1 / P.exponent t (fidx t) :=
      Finset.sum_nonneg fun t _ => (one_div_pos.mpr (hg t)).le
    exact div_pos one_pos (by linarith)
  have hμle : ∀ t, μ ≤ P.exponent t (fidx t) := by
    intro t
    have hsum0 : 0 ≤ ∑ s, 1 / P.exponent s (fidx s) :=
      Finset.sum_nonneg fun s _ => (one_div_pos.mpr (hg s)).le
    dsimp [μ]
    rw [div_le_iff₀ (by linarith)]
    have h1 : 1 / P.exponent t (fidx t) ≤ ∑ s, 1 / P.exponent s (fidx s) :=
      Finset.single_le_sum (f := fun s => 1 / P.exponent s (fidx s))
        (fun s _ => (one_div_pos.mpr (hg s)).le) (Finset.mem_univ t)
    have h2 := mul_le_mul_of_nonneg_left h1 (hg t).le
    rw [mul_one_div_cancel (hg t).ne'] at h2
    linarith [hg t]
  let A' : ℝ := ∑ t, ∑ x : Fin m, |P.exponent t x|
  have hA0 : 0 ≤ A' := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA'bd : ∀ t x, |P.exponent t x| ≤ A' := fun t x =>
    (Finset.single_le_sum (f := fun y => |P.exponent t y|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ x)).trans
      (Finset.single_le_sum (f := fun s => ∑ y, |P.exponent s y|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ t))
  let c'' : ℝ := max 0 (Real.log (2 * ((m : ℝ) + 1) * (A' + 1) / μ))
  have hc''0 : 0 ≤ c'' := le_max_left _ _
  have hsmall : (m : ℝ) * A' * Real.exp (-c'') ≤ μ / 2 := by
    have hXpos : 0 < 2 * ((m : ℝ) + 1) * (A' + 1) / μ :=
      div_pos (mul_pos (mul_pos two_pos (by positivity)) (by linarith)) hμ0
    have hexp : Real.exp (-c'') ≤ (2 * ((m : ℝ) + 1) * (A' + 1) / μ)⁻¹ := by
      calc Real.exp (-c'') ≤ Real.exp (-Real.log (2 * ((m : ℝ) + 1) * (A' + 1) / μ)) :=
            Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))
        _ = (2 * ((m : ℝ) + 1) * (A' + 1) / μ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hXpos]
    have hmA : (m : ℝ) * A' ≤ ((m : ℝ) + 1) * (A' + 1) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    calc (m : ℝ) * A' * Real.exp (-c'')
        ≤ (m : ℝ) * A' * (2 * ((m : ℝ) + 1) * (A' + 1) / μ)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (Nat.cast_nonneg m) hA0)
      _ = (m : ℝ) * A' * μ / (2 * ((m : ℝ) + 1) * (A' + 1)) := by rw [inv_div]; ring
      _ ≤ μ / 2 := by
        rw [div_le_iff₀ (mul_pos (mul_pos two_pos (by positivity)) (by linarith))]
        nlinarith [mul_le_mul_of_nonneg_left hmA hμ0.le]
  let δ : ℝ := 1 / (2 * ((P.count : ℝ) * (Knum + Kden) + 1))
  have hδ0 : 0 < δ := one_div_pos.mpr (by positivity)
  let Zmin : ℝ := 2 * (Kfac + 1) / (μ * δ)
  have hZmin0 : 0 < Zmin := div_pos (by linarith) (mul_pos hμ0 hδ0)
  let Cl : ℝ := max 1 (Real.log Zmin)
  let Cy : ℝ := (|M| + 1) * Lfac + Kfac * ((m : ℝ) * A' * (2 / μ))
  let Cnd : ℝ := (P.count : ℝ) * ((|M| + 1) * Lnum * δ + Knum * Cy)
  let Cdd : ℝ := (P.count : ℝ) * ((|M| + 1) * Lden * δ + Kden * Cy)
  let WD : ℝ := 4 * (((|M| + 1) * Lu * (3 / 2) + Ku * Cnd) * (3 / 2) + Ku * (3 / 2) * Cdd)
  let Cd : ℝ := (∑ i : Fin Latt.count, Latt.multiple i) * (3 * Ku + WD)
  have hCy0 : 0 ≤ Cy := by positivity
  have hCd0 : 0 ≤ Cd := mul_nonneg (Finset.sum_nonneg fun i _ => (Latt.multiple_positive i).le)
    (by dsimp [WD, Cnd, Cdd]; positivity)
  let comps : List (RateExpression m × ℝ) :=
    (List.finRange m).map (fun l => (RateExpression.logarithm l, Cl)) ++
      ((List.product (List.finRange m) (List.finRange m)).filter (fun p => decide (p.1 < p.2))).map
        (fun p => (RateExpression.add (RateExpression.logarithm p.1)
          (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.logarithm p.2)), c''))
  have hchart : ∀ e ∈ comps, ChartComparison e := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp h1; exact Or.inl ⟨l, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
      exact Or.inr ⟨p.1, p.2, by simpa using (List.mem_filter.mp hp).2, rfl⟩
  refine ⟨Cd, ⟨comps⟩, hCd0, hchart, ?_⟩
  intro T hT i u hu0 hready
  have hmemL : ∀ l : Fin m, Cl ≤ T.path.referenceLog l u := fun l =>
    hready _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩))
  have hgapR : ∀ x y : Fin m, x < y → T.path.referenceLog y u + c'' ≤ T.path.referenceLog x u := by
    intro x y hxy
    have h : c'' ≤ T.path.referenceLog x u + (-1) * T.path.referenceLog y u :=
      hready _ (List.mem_append_right _ (List.mem_map.mpr ⟨(x, y), List.mem_filter.mpr
        ⟨List.mem_product.mpr ⟨List.mem_finRange x, List.mem_finRange y⟩, by simpa using hxy⟩, rfl⟩))
    linarith
  have hstart : T.path.start < u := lt_of_le_of_lt T.geometry.path_start hu0
  obtain ⟨hu_dom, hbox, hbg0⟩ := hT.real_column X.nodes_pos hu0
  have hpu : T.ordinary.value (u : ℂ) ∈ Metric.ball (complexify b) X.radius :=
    (X.boxRoom_sub hbox).2
  have hε1 : ∀ q, ‖realJet 1 (fun v => (T.ordinary.real_reference v q : ℂ)) u‖ ≤ |M| := fun q =>
    (hT.2.2.2.1 q 1 zero_lt_one (by norm_num) u hu0 hu_dom).trans (le_abs_self M)
  have hΛpos : ∀ x : Fin m, 0 ≤ T.path.rate x u := by
    intro x
    have hroom : (T.geometry.room true ⟨0, X.nodes_pos⟩).start < u := by
      rw [T.geometry.common_start]; exact hu0
    have hb := (T.geometry.real_rate_bounds true ⟨0, X.nodes_pos⟩ x u hroom).1
    have hL1 := T.geometry.reference_positive true ⟨0, X.nodes_pos⟩ x u hroom
    exact le_trans (div_nonneg (by linarith) T.geometry.constant_positive.le) hb
  have hΛj1 : 1 ≤ T.path.rate j u := poleSlope_one_le_rate T true j hu0
    ((le_max_left 1 _).trans (hmemL T.path.smallestNode))
  have hcolE : ∀ᶠ v : ℝ in nhds u, T.path.start < v ∧
      T.ordinary.value (v : ℂ) ∈ X.baseData.ordinaryDomain ∧
      ∀ l, X.baseExtension.background (T.ordinary.value (v : ℂ)) l =
        (T.path.referenceBackground v l : ℂ) := by
    filter_upwards [lt_mem_nhds hu0] with v hv
    obtain ⟨_, hboxv, hbgv⟩ := hT.real_column X.nodes_pos hv
    exact ⟨lt_of_le_of_lt T.geometry.path_start hv,
      X.ball_inside (Metric.ball_subset_ball (by linarith [X.radius_pos]) (X.boxRoom_sub hboxv).2),
      hbgv⟩
  obtain ⟨Du, hdU, hUb, hDUb⟩ := poleSlope_ordinary_curve_deriv T hu_dom hε1
    (X.pole_coefficients ν hν).1 X.radius_pos hKu0 hLu0 hclosed hKub hLub hpu
  have hord_in : ∀ z : ℂ, complexOrdinaryPart (T.input z) = T.ordinary.value z := fun z => by
    funext q; simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
  have hy_all : ∀ t : Fin P.count,
      ‖(P.pointAt j.val (T.input (u : ℂ))).1 t‖ ≤ δ ∧
      ∃ dy : ℂ, HasDerivAt (fun v : ℝ => (P.pointAt j.val (T.input (v : ℂ))).1 t) dy u ∧
        ‖dy‖ ≤ Cy * T.path.rate j u := by
    intro t
    by_cases hE : P.Early j.val t
    · refine ⟨by simp [FlagPresentation.pointAt, hE, hδ0.le], 0, ?_,
        by simpa only [norm_zero] using mul_nonneg hCy0 (hΛpos j)⟩
      simpa [FlagPresentation.pointAt, hE] using hasDerivAt_const u (0 : ℂ)
    · have hjf : j ≤ fidx t := Fin.le_def.mpr (not_lt.mp hE)
      have hKft_le : Kft t ≤ Kfac := Finset.single_le_sum (f := Kft) (fun _ _ => hKft0 _) (Finset.mem_univ t)
      have hLft_le : Lft t ≤ Lfac := Finset.single_le_sum (f := Lft) (fun _ _ => hLft0 _) (Finset.mem_univ t)
      obtain ⟨Df, hdF, hFb, hDFb⟩ := poleSlope_ordinary_curve_deriv T hu_dom hε1
        (P.factor_analytic t) X.radius_pos (hKft0 t) (hLft0 t) hclosedP (hKftb t) (hLftb t) hpu
      have hlow : ∀ x : Fin m, x < fidx t → P.exponent t x = 0 := fun x hx =>
        poleSlope_firstIndex_zero_of_lt x.isLt hx
      have hsmall_t : (m : ℝ) * A' * Real.exp (-c'') ≤ P.exponent t (fidx t) / 2 := by
        linarith [hμle t]
      have hpt_eq : ∀ z : ℂ, (P.pointAt j.val (T.input z)).1 t =
          flagShiftFrom X.baseExtension 0 (P.exponent t) (T.input z) *
            P.factor t (T.ordinary.value z) := fun z => by
        simp [FlagPresentation.pointAt, hE, FlagPresentation.argument, hord_in]
      have hnorm_t : ‖(P.pointAt j.val (T.input (u : ℂ))).1 t‖ ≤ δ := by
        rw [hpt_eq (u : ℂ)]
        have hb1 := poleSlope_shift_norm_le T X.baseExtension hstart hbg0 (P.exponent t)
          Kfac hKfac0 _ (hFb.trans hKft_le) (fidx t) (hg t) hlow A' c'' hA0
          (fun x _ => hA'bd t x) (fun x hx => hgapR (fidx t) x hx) hsmall_t
        have hcmp : Real.exp (-(P.exponent t (fidx t) / 2 * Real.exp (T.path.referenceLog (fidx t) u))) ≤
            Real.exp (-(μ / 2 * Real.exp (T.path.referenceLog (fidx t) u))) :=
          Real.exp_le_exp.mpr (by nlinarith [hμle t, Real.exp_pos (T.path.referenceLog (fidx t) u)])
        refine (hb1.trans (mul_le_mul_of_nonneg_left hcmp hKfac0)).trans ?_
        apply poleSlope_small_exp Kfac δ μ _ hKfac0 hδ0 hμ0
        have hlog : Real.log Zmin ≤ T.path.referenceLog (fidx t) u :=
          (le_max_right _ _).trans (hmemL (fidx t))
        calc Zmin = Real.exp (Real.log Zmin) := (Real.exp_log hZmin0).symm
          _ ≤ Real.exp (T.path.referenceLog (fidx t) u) := Real.exp_le_exp.mpr hlog
      have hLder : ∀ l : Fin m, HasDerivAt (T.path.referenceLog l) (T.path.rate l u) u := fun l =>
        ((T.path.referenceLog_smooth l).differentiable (by simp)).differentiableAt.hasDerivAt
      have hd_shift := poleSlope_hasDerivAt_shift_mul (P.exponent t) T.path.referenceLog
        (fun l => T.path.rate l u) u hLder (fun v => P.factor t (T.ordinary.value (v : ℂ))) Df hdF
      have hev_t : (fun v : ℝ => (P.pointAt j.val (T.input (v : ℂ))).1 t) =ᶠ[nhds u]
          fun v : ℝ => Complex.exp (-∑ l, (P.exponent t l : ℂ) * (Real.exp (T.path.referenceLog l v) : ℂ)) *
            P.factor t (T.ordinary.value (v : ℂ)) := by
        filter_upwards [hcolE] with v hv
        have hfl := poleSlope_flagScales_real T X.baseExtension hv.1 hv.2.2
        rw [hpt_eq (v : ℂ)]
        unfold flagShiftFrom
        simp only [hfl, Nat.zero_le, ite_true]
      refine ⟨hnorm_t, _, hd_shift.congr_of_eventuallyEq hev_t, ?_⟩
      have hdb := poleSlope_shift_deriv_bound (P.exponent t) T.path.referenceLog
        (fun l => T.path.rate l u) u (fidx t) j (hg t) hlow A' c'' (hA'bd t)
        (fun l hl => hgapR (fidx t) l hl) hsmall_t hΛpos
        (fun l hfl => poleSlope_rate_le_of_le T true hu0 (hjf.trans hfl)) hΛj1
        (fun l => Real.exp_pos _) (fun v => P.factor t (T.ordinary.value (v : ℂ))) Df
        Kfac ((|M| + 1) * Lfac) (hFb.trans hKft_le) (hDFb.trans (mul_le_mul_of_nonneg_left hLft_le (by positivity)))
      have h2μ : 2 / P.exponent t (fidx t) ≤ 2 / μ :=
        div_le_div_of_nonneg_left (by norm_num) hμ0 (hμle t)
      refine hdb.trans (mul_le_mul_of_nonneg_right ?_ (hΛpos j))
      dsimp [Cy]
      nlinarith [mul_nonneg hKfac0 (mul_nonneg (Nat.cast_nonneg m) hA0), h2μ]
  exact poleSlope_finish X ν hν j hjb T i u hu0 hpu hclosed hcolE
    Ku Lu Knum Lnum Kden Lden δ Cy hKu0 hLu0 hKnum0 hLnum0 hKden0 hLden0 hδ0 hCy0 rfl
    Knt Lnt hKnt0 hLnt0 hKntb hLntb Kdt Ldt hKdt0 hLdt0 hKdtb hLdtb rfl rfl rfl rfl
    hu_dom hε1 hc''0 hgapR hΛpos hΛj1 Du hdU hUb hDUb hy_all

end Hilbert16.MixedLayers
