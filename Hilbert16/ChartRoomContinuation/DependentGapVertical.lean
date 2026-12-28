import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AffineChartVertical
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ChartBackgroundVertical
import Hilbert16.ChartRoomContinuation.ChartLogarithmAxis
import Hilbert16.ChartRoomContinuation.DependentDifferenceLimits
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxAffine
/-! # Vertical jets of a gap between dependent chart logarithms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- On a vertical slice the gap between two dependent logarithms uses the
first coefficient in which their triangular relations differ. Jets of
later logarithms control the gap even when the two logarithms have the
same leading term. Source: `02-flags.tex:419–424,493–501,510–547`. -/
theorem interpolatedPath_dependent_gap_vertical
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (I : InterpolatedMember E t) (rules : FollowsFreeRules t.path) {N : ℕ}
    {d e : Fin m} (hd : d ∉ range F.freeNode) (he : e ∉ range F.freeNode) (hde : d < e)
    (K : ℝ) (p : ℕ) (Knonneg : 0 ≤ K) :
    let P := t.path
    let D := chartDetermination E P I.formula.test.value
      I.formula.test.domain I.formula.test.domain_open I.formula.test.holomorphic
    let U (j : Fin m) (u : ℝ) := Ioo (-(4 / P.rate j u)) (4 / P.rate j u)
    let g (l : Fin m) (u v : ℝ) := D.logarithm l ((u : ℂ) + Complex.I * v)
    (∀ᶠ u in atTop, ∀ j ≤ d, ∀ l, d < l →
        VJ N (K * P.referenceLog l u * plog p (P.referenceLog l u)) (g l u) (U j u) ∧
        ∀ v ∈ U j u, (g l u v).re ≤ P.referenceLog l u + 1) →
    ∃ B q, 0 ≤ B ∧ ∀ᶠ u in atTop, ∀ j ≤ d,
      VJ N (B * (P.referenceLog d u - P.referenceLog e u) *
          plog q (P.referenceLog d u - P.referenceLog e u))
        (fun v => g d u v - g e u v) (U j u) := by
  intro P D U g later
  obtain ⟨lead, before, leadPositive, _, limit, _⟩ :=
    interpolatedPath_dependent_difference_limits E t I rules hd he hde
  have leadLater : d < lead := by
    by_contra! h
    rw [F.triangular d lead h, F.triangular e lead (h.trans hde.le), sub_zero] at leadPositive
    exact (lt_irrefl 0) leadPositive
  let c (l : Fin m) := F.coefficient d l - F.coefficient e l
  let lam : ℝ := min (c lead / 2) 1
  have lampos : 0 < lam := lt_min (by change 0 < c lead / 2; exact half_pos leadPositive) one_pos
  have lamle : lam ≤ 1 := min_le_right _ _
  let G := t.geometry
  let gap (u : ℝ) := P.referenceLog d u - P.referenceLog e u
  have lower : ∀ᶠ u in atTop, lam * P.scale lead u ≤ gap u := by
    filter_upwards [(tendsto_order.mp limit).1 (c lead / 2) (by linarith)] with u h
    have low := ((lt_div_iff₀ (Real.exp_pos (P.referenceLog lead u))).mp h).le
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.exp_pos (P.referenceLog lead u)).le).trans low
  have positive : ∀ᶠ u in atTop, ∀ l, 1 ≤ P.referenceLog l u :=
    eventually_all.mpr fun l => (G.reference_diverges l).eventually_ge_atTop 1
  have ordered : ∀ᶠ u in atTop, ∀ l, lead ≤ l → P.referenceLog l u ≤ P.referenceLog lead u := by
    refine eventually_all.mpr fun l => ?_
    by_cases h : lead < l
    · filter_upwards [(G.gap_diverges lead l h).eventually_ge_atTop 0] with u hu _
      exact sub_nonneg.mp hu
    · exact Eventually.of_forall fun u h' => by rw [le_antisymm h' (le_of_not_gt h)]
  have thin : ∀ᶠ u in atTop, ∀ j, 4 / P.rate j u < 1 / 2 := by
    refine eventually_all.mpr fun j => ?_
    exact (tendsto_order.mp (tendsto_const_nhds.div_atTop (G.rate_diverges j))).2 _ (by norm_num)
  obtain ⟨B, Bnonneg, background⟩ := interpolatedPath_background_vertical E I N
  obtain ⟨Ddomain, _, _⟩ := interpolatedPath_logarithm_axis E I
  let L : ℝ := Real.exp 1 * ((N.factorial : ℝ) * 4 ^ N * (1 + K) ^ N)
  let q := (p + 1) * N
  let C₀ := coeffMass c * L + (B + B)
  have C₀nonneg : 0 ≤ C₀ := by
    dsimp [C₀, L]
    have := coeffMass_nonneg c
    positivity
  refine ⟨C₀ * (2 ^ q / lam), q, by positivity, ?_⟩
  filter_upwards [later, lower, positive, ordered, thin,
    (G.gap_diverges d e hde).eventually_ge_atTop (1 / lam)] with u hl hlow hpos hord hthin hlarge
  intro j hj
  let line (v : ℝ) := (u : ℂ) + Complex.I * v
  let βl (l : Fin m) (v : ℝ) := E.background (I.formula.test.value (line v)) l
  let β (v : ℝ) := βl d v - βl e v
  have inHalf {v : ℝ} (hv : v ∈ U j u) : v ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) :=
    abs_lt.mp ((abs_lt.mpr hv).trans (hthin j))
  have inD {v : ℝ} (hv : v ∈ U j u) : line v ∈ D.domain := by
    have hz : line v ∈ interpolationStrip 1 := by
      change |(line v).im| < 1
      simpa [line] using ((abs_lt.mpr (inHalf hv)).trans (by norm_num : (1 / 2 : ℝ) < 1))
    have same : D.domain = interpolationStrip 1 := Ddomain
    exact same.symm ▸ hz
  have openU : IsOpen (U j u) := isOpen_Ioo
  have smooth (l : Fin m) : VSm (g l u) (U j u) := fun r => by
    have hdiff : ContDiffOn ℝ r (D.logarithm l) D.domain :=
      (D.logarithm_smooth l).of_le (by exact_mod_cast le_top)
    have hline : ContDiff ℝ r line :=
      contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
    exact hdiff.comp hline.contDiffOn fun v hv => inD hv
  have βsmooth (l : Fin m) : VSm (βl l) (U j u) := fun r =>
    ((background l u).1 r).mono fun _ hv => inHalf hv
  have βjets (l : Fin m) : VJ N B (βl l) (U j u) :=
    fun v hv r h₁ h₂ => (background l u).2 v (inHalf hv) r h₁ h₂
  have affine := affineChart_vertical_jets openU Knonneg (add_nonneg Bnonneg Bnonneg)
    c lead (fun l h => sub_eq_zero.mpr (before l h)) (fun l => P.referenceLog l u)
    (fun l => g l u) β smooth ((βsmooth d).sub (βsmooth e))
    ((βjets d).sub openU (βjets e) (βsmooth d) (βsmooth e))
    (fun l _ => hpos l) hord (fun l h => (hl j hj l (leadLater.trans_le h)).1)
    (fun l h => (hl j hj l (leadLater.trans_le h)).2)
  have formula : EqOn (fun v => g d u v - g e u v)
      (fun v => ∑ l, (c l : ℂ) * Complex.exp (g l u v) + β v) (U j u) := by
    intro v hv
    change D.logarithm d (line v) - D.logarithm e (line v) = _
    rw [D.dependency_identity _ (inD hv) d hd, D.dependency_identity _ (inD hv) e he]
    change (∑ l, (F.coefficient d l : ℂ) * Complex.exp (g l u v)) + βl d v -
      ((∑ l, (F.coefficient e l : ℂ) * Complex.exp (g l u v)) + βl e v) = _
    simp only [c, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, β]
    ring
  have bound := Hilbert16.OneRateLayers.PathSupply.OnPath.plog_scale (P := q)
    lampos lamle hlow (Real.one_le_exp (zero_le_one.trans (hpos lead))) hlarge
  apply (affine.congr openU formula).mono
  change C₀ * P.scale lead u * plog q (P.scale lead u) ≤ C₀ * (2 ^ q / lam) * gap u * plog q (gap u)
  calc
    _ = C₀ * (P.scale lead u * plog q (P.scale lead u)) := by ring
    _ ≤ C₀ * (2 ^ q / lam * (gap u * plog q (gap u))) := mul_le_mul_of_nonneg_left bound C₀nonneg
    _ = _ := by ring

#print axioms interpolatedPath_dependent_gap_vertical

end Hilbert16.FramePolynomial.ChartRoomAssembly
