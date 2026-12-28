import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAArguments
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
open Filter Finset
open scoped Topology

private theorem hasSum_exp (x : ℂ) :
    HasSum (fun n => x ^ n / (n.factorial : ℂ)) (Complex.exp x) := by
  have hsum : Summable (fun n => ‖x ^ n / (n.factorial : ℂ)‖) := by
    have heq : (fun n => ‖x ^ n / (n.factorial : ℂ)‖) = (fun n => ‖x‖ ^ n / (n.factorial : ℝ)) := by
      ext n
      simp only [norm_div, norm_pow, norm_natCast]
    rw [heq]
    exact Real.summable_pow_div_factorial ‖x‖
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound_lim : Tendsto (fun n : ℕ => ‖x‖ ^ n / (n.factorial : ℝ) * 2) atTop (𝓝 0) := by
    have h0 := (Real.summable_pow_div_factorial ‖x‖).tendsto_atTop_zero
    have h2 : (0 : ℝ) = 0 * 2 := by ring
    rw [h2]
    exact Tendsto.mul_const 2 h0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * ‖x‖ ≤ (N : ℝ) := exists_nat_ge (2 * ‖x‖)
  have hevt : ∀ᶠ n : ℕ in atTop, ‖(∑ i ∈ range n, x ^ i / (i.factorial : ℂ)) - Complex.exp x‖ ≤
      ‖x‖ ^ n / (n.factorial : ℝ) * 2 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [norm_sub_rev]
    have hle : ‖x‖ / (n.succ : ℝ) ≤ 1 / 2 := by
      have hn_pos : 0 < (n.succ : ℝ) := Nat.cast_pos.mpr n.succ_pos
      rw [div_le_iff₀ hn_pos]
      have h1 : 2 * ‖x‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      have h2 : (n : ℝ) < (n.succ : ℝ) := by simp
      linarith
    exact Complex.exp_bound' hle
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hevt hbound_lim

private theorem analyticAt_cexp_zero : AnalyticAt ℂ Complex.exp 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ => ((n.factorial : ℂ)⁻¹))
  have hp_rad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℂ _ ?_ ?_
    · filter_upwards with n
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    · have hdiv : (fun n : ℕ => ‖((n.succ.factorial : ℂ)⁻¹)‖ / ‖((n.factorial : ℂ)⁻¹)‖) =
          fun n : ℕ => (n.succ : ℝ)⁻¹ := by
        ext n
        simp only [norm_inv, norm_natCast, Nat.factorial_succ, Nat.cast_mul, norm_mul]
        rw [inv_div_inv]
        have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        rw [mul_comm (n.succ : ℝ), div_mul_cancel_left₀ hfn]
      rw [hdiv]
      exact tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hball : HasFPowerSeriesOnBall Complex.exp p 0 ⊤ := {
    r_le := hp_rad.symm ▸ le_refl _
    r_pos := WithTop.top_pos
    hasSum := by
      intro y _
      have h1 : (fun n : ℕ => p n fun _ : Fin n => y) = fun n : ℕ => y ^ n / (n.factorial : ℂ) := by
        ext n
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_eq_inv_mul]
      rw [h1, zero_add]
      exact hasSum_exp y
  }
  exact hball.analyticAt

private theorem analyticAt_cexp (z : ℂ) : AnalyticAt ℂ Complex.exp z := by
  have hcomp : AnalyticAt ℂ (fun w : ℂ => Complex.exp (w - z)) z := by
    have h := analyticAt_cexp_zero.comp_sub z
    rwa [zero_add] at h
  have hmul : AnalyticAt ℂ (fun w : ℂ => Complex.exp z * Complex.exp (w - z)) z :=
    analyticAt_const.mul hcomp
  have heq : (fun w : ℂ => Complex.exp z * Complex.exp (w - z)) =ᶠ[𝓝 z] Complex.exp := by
    filter_upwards with w
    rw [← Complex.exp_add, add_sub_cancel]
  exact hmul.congr heq

private theorem analyticOnNhd_cexp (s : Set ℂ) : AnalyticOnNhd ℂ Complex.exp s :=
  fun z _ => analyticAt_cexp z

/-! # The lateral entries are analytic on the lateral parameter domain -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma innerRoom_subset_domain (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) :
    G.innerRoom upper q R ⊆ G.domain upper q R := by
  intro z hz
  exact Or.inl (Or.inl hz.1)

private def lateralCoordProj {S : AdditiveASpec} (k : Fin (S.slow.count + 1 + S.ordinaryDimension)) :
    AdditiveLateralPoint S →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) k).comp
    ((ContinuousLinearMap.snd ℂ ℂ (ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))))

private def lateralSecondProj {S : AdditiveASpec} : AdditiveLateralPoint S →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))).comp
    (ContinuousLinearMap.snd ℂ ℂ (ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)))

private def lateralFirstProj {S : AdditiveASpec} : AdditiveLateralPoint S →L[ℂ] ℂ :=
  ContinuousLinearMap.fst ℂ ℂ (ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))

private lemma lateralSlowProfiles_analyticAt {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) (upper : Bool) (q R : ℝ)
    (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    (x : AdditiveLateralPoint S)
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    (k : Fin (S.slow.count + 1)) :
    AnalyticAt ℂ (fun y => lateralSlowProfiles L.geometry S.slow upper q R y k) x := by
  have hcoord : AnalyticAt ℂ (fun y : AdditiveLateralPoint S => y.2.2 (Fin.castAdd S.ordinaryDimension k)) x :=
    (lateralCoordProj (Fin.castAdd S.ordinaryDimension k)).analyticAt x
  have hlog21 : AnalyticAt ℂ (fun y : AdditiveLateralPoint S => L.geometry.logarithm upper q R (lateralSecondProj y)) x :=
    AnalyticAt.comp (f := (lateralSecondProj : AdditiveLateralPoint S → ℂ))
      (L.geometry.analytic upper q R hq hR (lateralSecondProj x) hx.2.1)
      (lateralSecondProj.analyticAt x)
  have hx1 : lateralFirstProj x ∈ L.geometry.domain upper q R := innerRoom_subset_domain L.geometry upper q R hx.1
  have hlog1 : AnalyticAt ℂ (fun y : AdditiveLateralPoint S => L.geometry.logarithm upper q R (lateralFirstProj y)) x :=
    AnalyticAt.comp (f := (lateralFirstProj : AdditiveLateralPoint S → ℂ))
      (L.geometry.analytic upper q R hq hR (lateralFirstProj x) hx1)
      (lateralFirstProj.analyticAt x)
  have hif : AnalyticAt ℂ (fun y : AdditiveLateralPoint S =>
      if 0 < additiveSlowWeight S.slow k then L.geometry.logarithm upper q R y.2.1
      else L.geometry.logarithm upper q R y.2.1 - L.geometry.logarithm upper q R y.1) x := by
    split_ifs with hw
    · exact hlog21
    · exact hlog21.sub hlog1
  have harg : AnalyticAt ℂ (fun y : AdditiveLateralPoint S =>
      (additiveSlowWeight S.slow k : ℂ) * (if 0 < additiveSlowWeight S.slow k then L.geometry.logarithm upper q R y.2.1
      else L.geometry.logarithm upper q R y.2.1 - L.geometry.logarithm upper q R y.1)) x :=
    analyticAt_const.mul hif
  have hexp : AnalyticAt ℂ (fun y : AdditiveLateralPoint S =>
      Complex.exp ((additiveSlowWeight S.slow k : ℂ) * (if 0 < additiveSlowWeight S.slow k then L.geometry.logarithm upper q R y.2.1
      else L.geometry.logarithm upper q R y.2.1 - L.geometry.logarithm upper q R y.1))) x :=
    (analyticAt_cexp _).comp harg
  exact hcoord.mul hexp

private def lateralArgProj {S : AdditiveASpec} (k : Fin (S.slow.count + 1 + S.ordinaryDimension)) :
    AdditiveLateralPoint S × ℂ →L[ℂ] ℂ :=
  (lateralCoordProj k).comp (ContinuousLinearMap.fst ℂ (AdditiveLateralPoint S) ℂ)

private lemma additiveAArguments_analyticAt {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) (upper : Bool) (q R : ℝ)
    (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    (x : AdditiveLateralPoint S)
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    (v : ℂ) :
    AnalyticAt ℂ (fun p : AdditiveLateralPoint S × ℂ =>
      additiveAArguments L.geometry S upper q R p.1 p.2) (x, v) := by
  refine AnalyticAt.pi ?_
  intro j
  induction j using Fin.addCases with
  | left j1 =>
    induction j1 using Fin.addCases with
    | left i =>
      simp only [additiveAArguments, Fin.append_left]
      have h1 := lateralSlowProfiles_analyticAt L upper q R hq hR x hx (Fin.castAdd 1 i)
      exact AnalyticAt.comp (f := (ContinuousLinearMap.fst ℂ (AdditiveLateralPoint S) ℂ :
        AdditiveLateralPoint S × ℂ → AdditiveLateralPoint S)) h1
        ((ContinuousLinearMap.fst ℂ (AdditiveLateralPoint S) ℂ).analyticAt (x, v))
    | right i =>
      simp only [additiveAArguments, Fin.append_left, Fin.append_right]
      exact (ContinuousLinearMap.snd ℂ (AdditiveLateralPoint S) ℂ).analyticAt (x, v)
  | right r =>
    simp only [additiveAArguments, Fin.append_right]
    exact (lateralArgProj (Fin.natAdd (S.slow.count + 1) r)).analyticAt (x, v)

private lemma additiveAFieldValue_analyticAt {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) (upper : Bool) (q R : ℝ)
    (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    (x : AdditiveLateralPoint S)
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    (v : ℂ) (hv : ‖v‖ < S.stateRadius) :
    AnalyticAt ℂ (fun p : AdditiveLateralPoint S × ℂ =>
      additiveAFieldValue L.geometry S upper q R p.1 p.2) (x, v) := by
  have hroom : additiveAArguments L.geometry S upper q R x v ∈ S.field.domain :=
    L.field_room upper q R x v hq hR hx hv
  have hfield : AnalyticAt ℂ S.field.value (additiveAArguments L.geometry S upper q R x v) :=
    S.field.analytic _ hroom
  have hargs : AnalyticAt ℂ (fun p : AdditiveLateralPoint S × ℂ =>
      additiveAArguments L.geometry S upper q R p.1 p.2) (x, v) :=
    additiveAArguments_analyticAt L upper q R hq hR x hx v
  exact AnalyticAt.comp (f := (fun p : AdditiveLateralPoint S × ℂ =>
    additiveAArguments L.geometry S upper q R p.1 p.2)) hfield hargs

private lemma deriv_eq_fderiv_apply {S : AdditiveASpec}
    (Φ : AdditiveLateralPoint S × ℂ → ℂ) (x : AdditiveLateralPoint S) (v : ℂ)
    (hΦ : AnalyticAt ℂ Φ (x, v)) :
    deriv (fun w => Φ (x, w)) v = (fderiv ℂ Φ (x, v)) (0, 1) := by
  have hdiff : DifferentiableAt ℂ Φ (x, v) := hΦ.differentiableAt
  have hg : HasFDerivAt (fun w : ℂ => (x, w)) (ContinuousLinearMap.inr ℂ (AdditiveLateralPoint S) ℂ) v :=
    hasFDerivAt_prodMk_right x v
  have hcomp : HasFDerivAt (fun w : ℂ => Φ (x, w))
      ((fderiv ℂ Φ (x, v)).comp (ContinuousLinearMap.inr ℂ (AdditiveLateralPoint S) ℂ)) v :=
    hdiff.hasFDerivAt.comp v hg
  have hderiv : deriv (fun w : ℂ => Φ (x, w)) v =
      ((fderiv ℂ Φ (x, v)).comp (ContinuousLinearMap.inr ℂ (AdditiveLateralPoint S) ℂ)) 1 :=
    hcomp.hasDerivAt.deriv
  rw [hderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

/- Proof sketch. Graph and fiber entries: `L.graph_analytic`,
`L.coefficient_analytic`. Slope entry: the map
`Φ (x, v) = S.field.value (additiveAArguments L.geometry S upper q R x v)` is
analytic on the open set `{y | y.1 ∈ domain ∧ ‖y.2‖ < S.stateRadius}`
(`lateralSlowProfiles` is built from `Complex.exp` and `L.geometry.logarithm`,
analytic at `x.2.1 ∈ G.domain` and at `x.1 ∈ innerRoom ⊆ G.domain` by
`L.geometry.analytic`; the field is analytic on its domain, which contains the
arguments by `L.field_room`). Its partial derivative in `v` is analytic
(`AnalyticOnNhd.fderiv`, then apply to `(0, 1)`); compose with
`x ↦ (x, L.graph upper q R x)`, analytic with `‖graph‖ ≤ L.stateRadius / 16 <
S.stateRadius`. -/
/-- Every lateral entry is analytic on the lateral parameter domain.
Source: `06-additive.tex:230–245`. -/
theorem entry_analytic {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (e : AdditiveASlowEntry) (upper : Bool) (q R : ℝ)
    (hq : L.geometry.threshold < q) (hR : 4 * q < R) :
    AnalyticOnNhd ℂ (L.entry e upper q R)
      (additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R) := by
  cases e with
  | graph =>
      exact L.graph_analytic upper q R hq hR
  | fiber m _ =>
      exact L.coefficient_analytic upper q R m hq hR
  | slope =>
      intro x hx
      let Φ : AdditiveLateralPoint S × ℂ → ℂ :=
        fun p => additiveAFieldValue L.geometry S upper q R p.1 p.2
      have hgraph_bd : ‖L.graph upper q R x‖ < S.stateRadius := by
        have h1 := L.graph_small upper q R x hq hR hx
        have hpos := L.stateRadius_positive
        have hsmall := L.stateRadius_small
        linarith
      have hΦ : AnalyticAt ℂ Φ (x, L.graph upper q R x) :=
        additiveAFieldValue_analyticAt L upper q R hq hR x hx (L.graph upper q R x) hgraph_bd
      let ev : (AdditiveLateralPoint S × ℂ →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ ((0 : AdditiveLateralPoint S), (1 : ℂ))
      have hev_an : AnalyticAt ℂ ev (fderiv ℂ Φ (x, L.graph upper q R x)) :=
        ev.analyticAt _
      have hF : AnalyticAt ℂ (fun p : AdditiveLateralPoint S × ℂ => (fderiv ℂ Φ p) (0, 1)) (x, L.graph upper q R x) :=
        AnalyticAt.comp (f := fderiv ℂ Φ) hev_an hΦ.fderiv
      have hG : AnalyticAt ℂ (fun y : AdditiveLateralPoint S => (y, L.graph upper q R y)) x :=
        analyticAt_id.prod (L.graph_analytic upper q R hq hR x hx)
      have hcomp : AnalyticAt ℂ (fun y : AdditiveLateralPoint S =>
          (fderiv ℂ Φ (y, L.graph upper q R y)) (0, 1)) x :=
        AnalyticAt.comp (f := fun y : AdditiveLateralPoint S => (y, L.graph upper q R y)) hF hG
      have hopen : IsOpen {p : AdditiveLateralPoint S × ℂ | AnalyticAt ℂ Φ p} :=
        isOpen_analyticAt ℂ Φ
      have hcont : ContinuousAt (fun y : AdditiveLateralPoint S => (y, L.graph upper q R y)) x :=
        hG.continuousAt
      have hevt : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ Φ (y, L.graph upper q R y) :=
        hcont.eventually (hopen.mem_nhds hΦ)
      have heq : (fun y : AdditiveLateralPoint S => (fderiv ℂ Φ (y, L.graph upper q R y)) (0, 1)) =ᶠ[𝓝 x]
          L.entry .slope upper q R := by
        filter_upwards [hevt] with y hy
        dsimp [AdditiveALateralLinearization.entry, additiveAStateSlope, Φ]
        rw [deriv_eq_fderiv_apply Φ y (L.graph upper q R y) hy]
      exact hcomp.congr heq

end Hilbert16.AdditiveA

