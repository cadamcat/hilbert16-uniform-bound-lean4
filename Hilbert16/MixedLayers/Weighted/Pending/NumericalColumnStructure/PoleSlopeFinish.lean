import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PoleSlopeAux
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PoleSlopeShift
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
/-!
# Quotient assembly along the real column for weighted pole sweeps
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

theorem poleSlope_value_real (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : Fin m) (hjb : j ≤ X.binNode) {W : PacketRequest m n k b} (T : PacketTest F n b W)
    {v : ℝ} (hstart : T.path.start < v)
    (hordDom : T.ordinary.value (v : ℂ) ∈ X.baseData.ordinaryDomain)
    (hbg : ∀ l, X.baseExtension.background (T.ordinary.value (v : ℂ)) l =
      (T.path.referenceBackground v l : ℂ))
    (hden : 1 + ∑ t, (X.poleRatio ν hν).denominator t (T.ordinary.value (v : ℂ)) *
        ((X.basePres ν hν).pointAt j.val (T.input (v : ℂ))).1 t ≠ 0) :
    (X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val (T.input (v : ℂ))) =
      (Real.exp (T.path.referenceLog X.binNode v) : ℂ) *
        ((X.poleRatio ν hν).unit (T.ordinary.value (v : ℂ)) *
          (1 + ∑ t, (X.poleRatio ν hν).numerator t (T.ordinary.value (v : ℂ)) *
            ((X.basePres ν hν).pointAt j.val (T.input (v : ℂ))).1 t) /
          (1 + ∑ t, (X.poleRatio ν hν).denominator t (T.ordinary.value (v : ℂ)) *
            ((X.basePres ν hν).pointAt j.val (T.input (v : ℂ))).1 t)) := by
  let P := X.basePres ν hν
  let Q := X.poleRatio ν hν
  let x : ComplexSpace (n + k) := T.input (v : ℂ)
  have hord : complexOrdinaryPart x = T.ordinary.value (v : ℂ) := by
    funext q; simp [x, complexOrdinaryPart, PacketTest.input]
  have hF1 := poleSlope_flagScales_real T X.baseExtension hstart hbg
  have hZ : flagScales X.baseExtension x X.binNode =
      (Real.exp (T.path.referenceLog X.binNode v) : ℂ) := congrFun hF1 X.binNode
  have hnotEarly : ¬ P.Early j.val Q.inverseSlot := by
    unfold FlagPresentation.Early
    exact not_lt_of_ge (le_trans (Fin.le_def.mp hjb) (X.pole_inverse_late ν hν).le)
  have hslot : (P.pointAt j.val x).1 Q.inverseSlot = P.argument Q.inverseSlot x := by
    simp [FlagPresentation.pointAt, hnotEarly]
  have hfreeNe : ∀ s : Fin k, complexFreePart x s ≠ 0 := by
    intro s
    simp [x, complexFreePart, PacketTest.input, Complex.exp_ne_zero]
  have harg := X.pole_inverse_value ν hν x (by rwa [hord]) hfreeNe
  have hZne : (Real.exp (T.path.referenceLog X.binNode v) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hpt2 : (P.pointAt j.val x).2 = T.ordinary.value (v : ℂ) := hord
  unfold RationalPoleRatio.value
  change Q.unit (P.pointAt j.val x).2 *
      (1 + ∑ t, Q.numerator t (P.pointAt j.val x).2 * (P.pointAt j.val x).1 t) /
      ((P.pointAt j.val x).1 Q.inverseSlot *
        (1 + ∑ t, Q.denominator t (P.pointAt j.val x).2 * (P.pointAt j.val x).1 t)) = _
  rw [hslot, harg, hZ, hpt2]
  dsimp only [P, Q, x] at *
  field_simp [hZne, hden]

private theorem poleSlope_corr_sum_deriv {cnt : ℕ} {W : PacketRequest m n k b} {j : Fin m}
    (T : PacketTest F n b W) {u : ℝ} (hu_dom : (u : ℂ) ∈ T.ordinary.domain)
    {M : ℝ} (hε1 : ∀ q, ‖realJet 1 (fun v => (T.ordinary.real_reference v q : ℂ)) u‖ ≤ |M|)
    {U : Set (ComplexSpace n)} (κ : Fin cnt → ComplexSpace n → ℂ)
    (hκ_an : ∀ t, AnalyticOnNhd ℂ (κ t) U)
    {R : ℝ} (hR : 0 < R) (hclosed : Metric.closedBall (complexify b) (2 * R) ⊆ U)
    (hpu : T.ordinary.value (u : ℂ) ∈ Metric.ball (complexify b) R)
    (Kt Lt : Fin cnt → ℝ) (Ksum Lsum δ Cy : ℝ)
    (hKt0 : ∀ t, 0 ≤ Kt t) (hLt0 : ∀ t, 0 ≤ Lt t)
    (hKtb : ∀ t w, w ∈ Metric.closedBall (complexify b) (2 * R) → ‖κ t w‖ ≤ Kt t)
    (hLtb : ∀ t w, w ∈ Metric.closedBall (complexify b) (2 * R) →
      ∀ w' ∈ Metric.closedBall (complexify b) (2 * R), ‖κ t w - κ t w'‖ ≤ Lt t * ‖w - w'‖)
    (hKsum : Ksum = ∑ t, Kt t) (hLsum : Lsum = ∑ t, Lt t)
    (hδ0 : 0 ≤ δ) (_hCy0 : 0 ≤ Cy) (hΛj1 : 1 ≤ T.path.rate j u)
    (y : Fin cnt → ℝ → ℂ)
    (hy : ∀ t, ‖y t u‖ ≤ δ ∧ ∃ dy : ℂ, HasDerivAt (y t) dy u ∧ ‖dy‖ ≤ Cy * T.path.rate j u) :
    (∀ t, ‖κ t (T.ordinary.value (u : ℂ))‖ ≤ Ksum) ∧
      ∃ dS : ℂ, HasDerivAt (fun v : ℝ => 1 + ∑ t, κ t (T.ordinary.value (v : ℂ)) * y t v) dS u ∧
        ‖dS‖ ≤ (cnt : ℝ) * ((|M| + 1) * Lsum * δ + Ksum * Cy) * T.path.rate j u := by
  have hKsum0 : 0 ≤ Ksum := by rw [hKsum]; exact Finset.sum_nonneg fun t _ => hKt0 t
  have hLsum0 : 0 ≤ Lsum := by rw [hLsum]; exact Finset.sum_nonneg fun t _ => hLt0 t
  have hΛj0 : 0 ≤ T.path.rate j u := by linarith
  have hκ_le : ∀ t, Kt t ≤ Ksum := fun t => by
    rw [hKsum]; exact Finset.single_le_sum (f := Kt) (fun _ _ => hKt0 _) (Finset.mem_univ t)
  have hL_le : ∀ t, Lt t ≤ Lsum := fun t => by
    rw [hLsum]; exact Finset.single_le_sum (f := Lt) (fun _ _ => hLt0 _) (Finset.mem_univ t)
  have hterm : ∀ t : Fin cnt, ‖κ t (T.ordinary.value (u : ℂ))‖ ≤ Ksum ∧
      ∃ dt : ℂ, HasDerivAt (fun v : ℝ => κ t (T.ordinary.value (v : ℂ)) * y t v) dt u ∧
        ‖dt‖ ≤ ((|M| + 1) * Lsum * δ + Ksum * Cy) * T.path.rate j u := by
    intro t
    obtain ⟨Dκ, hdκ, hκb, hDκb⟩ := poleSlope_ordinary_curve_deriv T hu_dom hε1
      (hκ_an t) hR (hKt0 t) (hLt0 t) hclosed (hKtb t) (hLtb t) hpu
    obtain ⟨hyt, dy, hdy, hdyb⟩ := hy t
    refine ⟨hκb.trans (hκ_le t), _, hdκ.mul hdy, ?_⟩
    have h1 : ‖Dκ * y t u‖ ≤ (|M| + 1) * Lsum * δ := by
      rw [norm_mul]
      exact mul_le_mul (hDκb.trans (mul_le_mul_of_nonneg_left (hL_le t) (by positivity))) hyt (norm_nonneg _) (by positivity)
    have h2 : ‖κ t (T.ordinary.value (u : ℂ)) * dy‖ ≤ Ksum * (Cy * T.path.rate j u) := by
      rw [norm_mul]
      exact mul_le_mul (hκb.trans (hκ_le t)) hdyb (norm_nonneg _) hKsum0
    have h1' : (|M| + 1) * Lsum * δ ≤ (|M| + 1) * Lsum * δ * T.path.rate j u :=
      le_mul_of_one_le_right (by positivity) hΛj1
    calc ‖Dκ * y t u + κ t (T.ordinary.value (u : ℂ)) * dy‖
        ≤ ‖Dκ * y t u‖ + ‖κ t (T.ordinary.value (u : ℂ)) * dy‖ := norm_add_le _ _
      _ ≤ (|M| + 1) * Lsum * δ + Ksum * (Cy * T.path.rate j u) := add_le_add h1 h2
      _ ≤ ((|M| + 1) * Lsum * δ + Ksum * Cy) * T.path.rate j u := by linarith
  choose hκ_ub dt hdt hdtb using hterm
  refine ⟨hκ_ub, ∑ t, dt t, ?_, ?_⟩
  · have hs : HasDerivAt (fun v : ℝ => ∑ t, κ t (T.ordinary.value (v : ℂ)) * y t v) (∑ t, dt t) u := by
      convert HasDerivAt.sum (fun t (_ : t ∈ Finset.univ) => hdt t) using 1
      funext v; simp [Finset.sum_apply]
    exact hs.const_add 1
  · calc ‖∑ t, dt t‖ ≤ ∑ t, ‖dt t‖ := norm_sum_le _ _
      _ ≤ ∑ _t : Fin cnt, ((|M| + 1) * Lsum * δ + Ksum * Cy) * T.path.rate j u :=
        Finset.sum_le_sum fun t _ => hdtb t
      _ = (cnt : ℝ) * ((|M| + 1) * Lsum * δ + Ksum * Cy) * T.path.rate j u := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem poleSlope_finish (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : Fin m) (hjb : j ≤ X.binNode) {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (i : Fin (X.poleLattices ν hν j.val).count) (u : ℝ) (hu0 : T.geometry.commonStart < u)
    (hpu : T.ordinary.value (u : ℂ) ∈ Metric.ball (complexify b) X.radius)
    (hclosed : Metric.closedBall (complexify b) (2 * X.radius) ⊆ X.baseData.ordinaryDomain)
    (hcolE : ∀ᶠ v : ℝ in nhds u, T.path.start < v ∧
      T.ordinary.value (v : ℂ) ∈ X.baseData.ordinaryDomain ∧
      ∀ l, X.baseExtension.background (T.ordinary.value (v : ℂ)) l =
        (T.path.referenceBackground v l : ℂ))
    (Ku Lu Knum Lnum Kden Lden δ Cy : ℝ)
    (hKu0 : 0 ≤ Ku) (hLu0 : 0 ≤ Lu) (hKnum0 : 0 ≤ Knum) (hLnum0 : 0 ≤ Lnum)
    (hKden0 : 0 ≤ Kden) (hLden0 : 0 ≤ Lden) (hδ0 : 0 < δ) (hCy0 : 0 ≤ Cy)
    (hδ : δ = 1 / (2 * (((X.basePres ν hν).count : ℝ) * (Knum + Kden) + 1)))
    (Knt Lnt : Fin (X.basePres ν hν).count → ℝ)
    (hKnt0 : ∀ t, 0 ≤ Knt t) (hLnt0 : ∀ t, 0 ≤ Lnt t)
    (hKntb : ∀ t w, w ∈ Metric.closedBall (complexify b) (2 * X.radius) →
      ‖(X.poleRatio ν hν).numerator t w‖ ≤ Knt t)
    (hLntb : ∀ t w, w ∈ Metric.closedBall (complexify b) (2 * X.radius) →
      ∀ w' ∈ Metric.closedBall (complexify b) (2 * X.radius),
        ‖(X.poleRatio ν hν).numerator t w - (X.poleRatio ν hν).numerator t w'‖ ≤ Lnt t * ‖w - w'‖)
    (Kdt Ldt : Fin (X.basePres ν hν).count → ℝ)
    (hKdt0 : ∀ t, 0 ≤ Kdt t) (hLdt0 : ∀ t, 0 ≤ Ldt t)
    (hKdtb : ∀ t w, w ∈ Metric.closedBall (complexify b) (2 * X.radius) →
      ‖(X.poleRatio ν hν).denominator t w‖ ≤ Kdt t)
    (hLdtb : ∀ t w, w ∈ Metric.closedBall (complexify b) (2 * X.radius) →
      ∀ w' ∈ Metric.closedBall (complexify b) (2 * X.radius),
        ‖(X.poleRatio ν hν).denominator t w - (X.poleRatio ν hν).denominator t w'‖ ≤ Ldt t * ‖w - w'‖)
    (hKnum : Knum = ∑ t, Knt t) (hLnum : Lnum = ∑ t, Lnt t)
    (hKden : Kden = ∑ t, Kdt t) (hLden : Lden = ∑ t, Ldt t)
    (hu_dom : (u : ℂ) ∈ T.ordinary.domain)
    {M : ℝ} (hε1 : ∀ q, ‖realJet 1 (fun v => (T.ordinary.real_reference v q : ℂ)) u‖ ≤ |M|)
    {c'' : ℝ} (hc''0 : 0 ≤ c'')
    (hgapR : ∀ x y : Fin m, x < y → T.path.referenceLog y u + c'' ≤ T.path.referenceLog x u)
    (hΛpos : ∀ x : Fin m, 0 ≤ T.path.rate x u) (hΛj1 : 1 ≤ T.path.rate j u)
    (Du : ℂ)
    (hdU : HasDerivAt (fun v : ℝ => (X.poleRatio ν hν).unit (T.ordinary.value (v : ℂ))) Du u)
    (hUb : ‖(X.poleRatio ν hν).unit (T.ordinary.value (u : ℂ))‖ ≤ Ku)
    (hDUb : ‖Du‖ ≤ (|M| + 1) * Lu)
    (hy_all : ∀ t : Fin (X.basePres ν hν).count,
      ‖((X.basePres ν hν).pointAt j.val (T.input (u : ℂ))).1 t‖ ≤ δ ∧
      ∃ dy : ℂ, HasDerivAt (fun v : ℝ => ((X.basePres ν hν).pointAt j.val (T.input (v : ℂ))).1 t) dy u ∧
        ‖dy‖ ≤ Cy * T.path.rate j u) :
    let P := X.basePres ν hν
    let Latt := X.poleLattices ν hν j.val
    let Cnd := (P.count : ℝ) * ((|M| + 1) * Lnum * δ + Knum * Cy)
    let Cdd := (P.count : ℝ) * ((|M| + 1) * Lden * δ + Kden * Cy)
    let WD := 4 * (((|M| + 1) * Lu * (3 / 2) + Ku * Cnd) * (3 / 2) + Ku * (3 / 2) * Cdd)
    let Cd := (∑ i' : Fin Latt.count, Latt.multiple i') * (3 * Ku + WD)
    DifferentiableAt ℝ (fun v : ℝ => Latt.multiple i *
      ((X.poleRatio ν hν).value (P.pointAt j.val (T.input (v : ℂ)))).re) u ∧
    |deriv (fun v : ℝ => Latt.multiple i *
      ((X.poleRatio ν hν).value (P.pointAt j.val (T.input (v : ℂ)))).re) u| ≤
      Cd * T.path.scale j u * T.path.rate j u := by
  dsimp only
  let P := X.basePres ν hν
  let Q := X.poleRatio ν hν
  let Latt := X.poleLattices ν hν j.val
  let y : Fin P.count → ℝ → ℂ := fun t v => (P.pointAt j.val (T.input (v : ℂ))).1 t
  obtain ⟨hnum_ub, dN, hdN, hdNb⟩ := poleSlope_corr_sum_deriv (j := j) T hu_dom hε1
    Q.numerator (X.pole_coefficients ν hν).2.1 X.radius_pos hclosed hpu
    Knt Lnt Knum Lnum δ Cy hKnt0 hLnt0 hKntb hLntb hKnum hLnum hδ0.le hCy0 hΛj1 y hy_all
  obtain ⟨hden_ub, dD, hdD, hdDb⟩ := poleSlope_corr_sum_deriv (j := j) T hu_dom hε1
    Q.denominator (X.pole_coefficients ν hν).2.2 X.radius_pos hclosed hpu
    Kdt Ldt Kden Lden δ Cy hKdt0 hLdt0 hKdtb hLdtb hKden hLden hδ0.le hCy0 hΛj1 y hy_all
  have hpos_den : 0 < 2 * ((P.count : ℝ) * (Knum + Kden) + 1) := by positivity
  have hprodN : (P.count : ℝ) * Knum * δ ≤ 1 / 2 := by
    rw [hδ, mul_one_div, div_le_iff₀ hpos_den]
    nlinarith [Nat.cast_nonneg (α := ℝ) P.count, hKden0]
  have hprodD : (P.count : ℝ) * Kden * δ ≤ 1 / 2 := by
    rw [hδ, mul_one_div, div_le_iff₀ hpos_den]
    nlinarith [Nat.cast_nonneg (α := ℝ) P.count, hKnum0]
  obtain ⟨_, hNhi⟩ := poleSlope_one_add_sum_bounds
    (fun t => Q.numerator t (T.ordinary.value (u : ℂ))) (fun t => y t u) Knum δ
    hnum_ub (fun t => (hy_all t).1) hKnum0 hprodN
  obtain ⟨hDlo, hDhi⟩ := poleSlope_one_add_sum_bounds
    (fun t => Q.denominator t (T.ordinary.value (u : ℂ))) (fun t => y t u) Kden δ
    hden_ub (fun t => (hy_all t).1) hKden0 hprodD
  have hD0 : 1 + ∑ t, Q.denominator t (T.ordinary.value (u : ℂ)) * y t u ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hDlo; norm_num at hDlo
  have hZ : HasDerivAt (fun v : ℝ => (Real.exp (T.path.referenceLog X.binNode v) : ℂ))
      ((Real.exp (T.path.referenceLog X.binNode u) * T.path.rate X.binNode u : ℝ) : ℂ) u :=
    (((T.path.referenceLog_smooth X.binNode).differentiable (by simp)).differentiableAt.hasDerivAt.exp).ofReal_comp
  have heq : (fun v : ℝ => Latt.multiple i * (Q.value (P.pointAt j.val (T.input (v : ℂ)))).re) =ᶠ[nhds u]
      fun v => Latt.multiple i * ((Real.exp (T.path.referenceLog X.binNode v) : ℂ) *
        (Q.unit (T.ordinary.value (v : ℂ)) *
          (1 + ∑ t, Q.numerator t (T.ordinary.value (v : ℂ)) * y t v) /
          (1 + ∑ t, Q.denominator t (T.ordinary.value (v : ℂ)) * y t v))).re := by
    filter_upwards [hcolE, hdD.continuousAt.eventually_ne hD0] with v hv hDv
    rw [poleSlope_value_real X ν hν j hjb T hv.1 hv.2.1 hv.2.2 hDv]
  have hX := (poleSlope_assemble_hasDerivAt (Latt.multiple i)
    (fun v => (Real.exp (T.path.referenceLog X.binNode v) : ℂ))
    (fun v => Q.unit (T.ordinary.value (v : ℂ)))
    (fun v => 1 + ∑ t, Q.numerator t (T.ordinary.value (v : ℂ)) * y t v)
    (fun v => 1 + ∑ t, Q.denominator t (T.ordinary.value (v : ℂ)) * y t v)
    _ Du dN dD u hZ hdU hdN hdD hD0).congr_of_eventuallyEq heq
  refine ⟨hX.differentiableAt, ?_⟩
  rw [hX.deriv]
  let Cnd := (P.count : ℝ) * ((|M| + 1) * Lnum * δ + Knum * Cy)
  let Cdd := (P.count : ℝ) * ((|M| + 1) * Lden * δ + Kden * Cy)
  let WD := 4 * (((|M| + 1) * Lu * (3 / 2) + Ku * Cnd) * (3 / 2) + Ku * (3 / 2) * Cdd)
  have hΛj0 : 0 ≤ T.path.rate j u := hΛpos j
  have hDUb' : ‖Du‖ ≤ (|M| + 1) * Lu * T.path.rate j u :=
    hDUb.trans (le_mul_of_one_le_right (by positivity) hΛj1)
  obtain ⟨hWb, hW'b⟩ := poleSlope_quot_norm_bound
    (Q.unit (T.ordinary.value (u : ℂ))) Du _ dN _ dD
    Ku ((|M| + 1) * Lu * T.path.rate j u) (3 / 2) (Cnd * T.path.rate j u) (3 / 2) (Cdd * T.path.rate j u)
    hUb hDUb' hNhi hdNb hDlo hDhi hdDb
    (by norm_num) hKu0 (by positivity) (by positivity) (by positivity) (by norm_num)
  have hWD_eq : 4 * ((((|M| + 1) * Lu * T.path.rate j u) * (3 / 2) + Ku * (Cnd * T.path.rate j u)) * (3 / 2) +
      Ku * (3 / 2) * (Cdd * T.path.rate j u)) = WD * T.path.rate j u := by dsimp [WD]; ring
  rw [hWD_eq] at hW'b
  have hZkle : Real.exp (T.path.referenceLog X.binNode u) ≤ T.path.scale j u := by
    show Real.exp (T.path.referenceLog X.binNode u) ≤ Real.exp (T.path.referenceLog j u)
    rcases eq_or_lt_of_le hjb with rfl | hlt
    · exact le_rfl
    · exact Real.exp_le_exp.mpr (by linarith [hgapR j X.binNode hlt])
  have hΛkle : T.path.rate X.binNode u ≤ T.path.rate j u := poleSlope_rate_le_of_le T true hu0 hjb
  have hZ'n : ‖((Real.exp (T.path.referenceLog X.binNode u) * T.path.rate X.binNode u : ℝ) : ℂ)‖ =
      Real.exp (T.path.referenceLog X.binNode u) * T.path.rate X.binNode u := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hΛpos X.binNode))]
  have hZun : ‖(Real.exp (T.path.referenceLog X.binNode u) : ℂ)‖ =
      Real.exp (T.path.referenceLog X.binNode u) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hWb3 : ‖Q.unit (T.ordinary.value (u : ℂ)) * (1 + ∑ t, Q.numerator t (T.ordinary.value (u : ℂ)) * y t u) /
      (1 + ∑ t, Q.denominator t (T.ordinary.value (u : ℂ)) * y t u)‖ ≤ 3 * Ku := by linarith [hWb]
  have hfin := poleSlope_final_bound (Latt.multiple i)
    (Real.exp (T.path.referenceLog X.binNode u)) (T.path.scale j u)
    (T.path.rate X.binNode u) (T.path.rate j u) Ku WD _ _ _ _
    (Latt.multiple_positive i).le hZ'n hZun hWb3 hW'b hZkle hΛkle
    (Real.exp_pos _).le (hΛpos X.binNode) hΛj0 hKu0 (by dsimp [WD, Cnd, Cdd]; positivity)
  have hmle : Latt.multiple i ≤ ∑ i' : Fin Latt.count, Latt.multiple i' :=
    Finset.single_le_sum (f := fun i' => Latt.multiple i')
      (fun i' _ => (Latt.multiple_positive i').le) (Finset.mem_univ i)
  refine hfin.trans ?_
  apply mul_le_mul_of_nonneg_right _ hΛj0
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right hmle (by dsimp [WD, Cnd, Cdd]; positivity)

end Hilbert16.MixedLayers
