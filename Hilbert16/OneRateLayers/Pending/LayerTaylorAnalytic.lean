import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFieldTaylor
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.FormalBasics
import Hilbert16.OneRateLayers.Pending.OneRateBoxOpen
/-!
# Analytic dependence of the rectified field's Taylor coefficients
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

private theorem layerFormalRoom_isOpen {S : LayerSpec} (R : LayerRectification S) :
    IsOpen (layerFormalRoom R) := by
  let T : Set ℂ := {z | ∃ t ∈ Icc (0 : ℝ) 1,
    ‖z - (t : ℂ)‖ < R.timeRadius / 2}
  have hT : T = ⋃ t : ℝ, ⋃ _ : t ∈ Icc (0 : ℝ) 1,
      Metric.ball (t : ℂ) (R.timeRadius / 2) := by
    ext z
    simp [T, Metric.mem_ball, dist_eq_norm]
  have hTopen : IsOpen T := by
    rw [hT]
    exact isOpen_iUnion fun t => isOpen_iUnion fun _ => Metric.isOpen_ball
  change IsOpen {x : OneRatePoint S.ordinaryDimension |
    (∃ t ∈ Icc (0 : ℝ) 1, ‖x.1 - (t : ℂ)‖ < R.timeRadius / 2) ∧
      ‖x.2.1 - (S.base.stateCenter : ℂ)‖ < R.stateRadius / 2 ∧
      ‖x.2.2 - complexify S.base.parameterCenter‖ < R.parameterRadius / 2}
  have hstate : IsOpen {z : ℂ | ‖z - (S.base.stateCenter : ℂ)‖ < R.stateRadius / 2} :=
    isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  have hparam : IsOpen {η : ComplexSpace S.ordinaryDimension |
      ‖η - complexify S.base.parameterCenter‖ < R.parameterRadius / 2} :=
    isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  exact hTopen.preimage continuous_fst |>.inter
    (hstate.preimage (continuous_fst.comp continuous_snd) |>.inter
      (hparam.preimage (continuous_snd.comp continuous_snd)))

private def layerTaylorInputLinearMap {p n : ℕ} :
    (OneRatePoint p × ComplexSpace (n + 1)) →L[ℂ]
      (OneRatePoint p × ComplexSpace n) := by
  let Fst : (OneRatePoint p × ComplexSpace (n + 1)) →L[ℂ] OneRatePoint p :=
    ContinuousLinearMap.fst ℂ _ _
  let Snd : (OneRatePoint p × ComplexSpace (n + 1)) →L[ℂ] ComplexSpace (n + 1) :=
    ContinuousLinearMap.snd ℂ _ _
  let Time : (OneRatePoint p × ComplexSpace (n + 1)) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × ComplexSpace p)).comp Fst
  let State : (OneRatePoint p × ComplexSpace (n + 1)) →L[ℂ] ℂ :=
    ((ContinuousLinearMap.fst ℂ ℂ (ComplexSpace p)).comp
      ((ContinuousLinearMap.snd ℂ ℂ (ℂ × ComplexSpace p)).comp Fst)) +
    (ContinuousLinearMap.proj (i := Fin.last n) :
      ComplexSpace (n + 1) →L[ℂ] ℂ).comp Snd
  let Param : (OneRatePoint p × ComplexSpace (n + 1)) →L[ℂ] ComplexSpace p :=
    (ContinuousLinearMap.snd ℂ ℂ (ComplexSpace p)).comp
      ((ContinuousLinearMap.snd ℂ ℂ (ℂ × ComplexSpace p)).comp Fst)
  let Fast : (OneRatePoint p × ComplexSpace (n + 1)) →L[ℂ] ComplexSpace n :=
    ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.proj (i := Fin.castAdd 1 i) :
        ComplexSpace (n + 1) →L[ℂ] ℂ).comp Snd
  exact (ContinuousLinearMap.prod Time (ContinuousLinearMap.prod State Param)).prod Fast

private theorem layerTaylorInputLinearMap_apply {p n : ℕ}
    (z : OneRatePoint p × ComplexSpace (n + 1)) :
    layerTaylorInputLinearMap (p := p) (n := n) z =
      ((z.1.1, z.1.2.1 + z.2 (Fin.last n), z.1.2.2),
        fun i => z.2 (Fin.castAdd 1 i)) := by
  simp [layerTaylorInputLinearMap, ContinuousLinearMap.comp_apply]

private def layerJointJet {p n : ℕ} (word : List (Fin (n + 1)))
    (f : OneRatePoint p × ComplexSpace (n + 1) → ℂ) :
    OneRatePoint p × ComplexSpace (n + 1) → ℂ :=
  match word with
  | [] => f
  | i :: rest => fun z => fderiv ℂ (layerJointJet rest f) z (0, Pi.single i 1)

private theorem layerJointJet_analytic {p n : ℕ} {U : Set (OneRatePoint p × ComplexSpace (n + 1))}
    (hU : IsOpen U) {f : OneRatePoint p × ComplexSpace (n + 1) → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (word : List (Fin (n + 1))) :
    AnalyticOnNhd ℂ (layerJointJet word f) U := by
  induction word with
  | nil => exact hf
  | cons i rest ih =>
      exact (ContinuousLinearMap.apply ℂ ℂ (0, Pi.single i 1)).comp_analyticOnNhd
        (ih.fderiv_of_isOpen hU)

private theorem layerProfileJet_eq_joint {p n : ℕ}
    {U : Set (OneRatePoint p × ComplexSpace (n + 1))} (hU : IsOpen U)
    {f : OneRatePoint p × ComplexSpace (n + 1) → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (word : List (Fin (n + 1))) :
    ∀ x y, (x, y) ∈ U →
      complexProfileJet word (fun Y => f (x, Y)) y = layerJointJet word f (x, y) := by
  induction word with
  | nil => intro x y hy; rfl
  | cons i rest ih =>
      intro x y hy
      let V : Set (ComplexSpace (n + 1)) := {Y | (x, Y) ∈ U}
      have hV : IsOpen V := by
        apply hU.preimage
        exact continuous_const.prodMk continuous_id
      have hyV : y ∈ V := hy
      have hfun : EqOn
          (fun Y => complexProfileJet rest (fun Y' => f (x, Y')) Y)
          (fun Y => layerJointJet rest f (x, Y)) V := by
        intro Y hY
        exact ih x Y hY
      have hderivEq :
          fderiv ℂ (fun Y => complexProfileJet rest (fun Y' => f (x, Y')) Y) y =
            fderiv ℂ (fun Y => layerJointJet rest f (x, Y)) y := by
        calc
          _ = fderivWithin ℂ (fun Y => complexProfileJet rest (fun Y' => f (x, Y')) Y) V y :=
            (fderivWithin_of_isOpen hV hyV).symm
          _ = fderivWithin ℂ (fun Y => layerJointJet rest f (x, Y)) V y :=
            fderivWithin_congr hfun (ih x y hy)
          _ = _ := fderivWithin_of_isOpen hV hyV
      have hjointAnalytic := layerJointJet_analytic hU hf rest
      have hjointDiff : DifferentiableAt ℂ (layerJointJet rest f) (x, y) :=
        (hjointAnalytic (x, y) hy).differentiableAt
      have hmapDiff : DifferentiableAt ℂ (fun Y : ComplexSpace (n + 1) => (x, Y)) y :=
        (hasFDerivAt_prodMk_right x y).differentiableAt
      have hmapFDeriv : fderiv ℂ (fun Y : ComplexSpace (n + 1) => (x, Y)) y =
          ContinuousLinearMap.inr ℂ (OneRatePoint p) (ComplexSpace (n + 1)) :=
        (hasFDerivAt_prodMk_right x y).fderiv
      calc
        _ = fderiv ℂ (fun Y => layerJointJet rest f (x, Y)) y (Pi.single i 1) :=
          congrArg (fun D => D (Pi.single i 1)) hderivEq
        _ = fderiv ℂ (layerJointJet rest f) (x, y) (0, Pi.single i 1) := by
          change fderiv ℂ (layerJointJet rest f ∘
            (fun Y : ComplexSpace (n + 1) => (x, Y))) y (Pi.single i 1) = _
          rw [fderiv_comp y hjointDiff hmapDiff]
          rw [hmapFDeriv]
          simp [ContinuousLinearMap.comp_apply]

private theorem layerTaylor_joint_analytic {S : LayerSpec} (R : LayerRectification S) :
    let n := layerFastDimension S
    let U : Set (OneRatePoint S.ordinaryDimension × ComplexSpace (n + 1)) :=
      layerFormalRoom R ×ˢ {y | ‖y‖ < min (R.fastRadius / 2) (R.stateRadius / 2)}
    AnalyticOnNhd ℂ (fun z => R.field (layerTaylorInputLinearMap z)) U := by
  dsimp
  let n := layerFastDimension S
  let U : Set (OneRatePoint S.ordinaryDimension × ComplexSpace (n + 1)) :=
    layerFormalRoom R ×ˢ {y | ‖y‖ < min (R.fastRadius / 2) (R.stateRadius / 2)}
  let L : (OneRatePoint S.ordinaryDimension × ComplexSpace (n + 1)) →L[ℂ]
      (OneRatePoint S.ordinaryDimension × ComplexSpace n) := layerTaylorInputLinearMap
  have hU : IsOpen U :=
    layerFormalRoom_isOpen R |>.prod (isOpen_lt continuous_norm continuous_const)
  have hL : AnalyticOnNhd ℂ (fun z => L z) U := by
    intro z hz
    exact L.analyticAt z
  have hmap : MapsTo L U
      {q | q.1 ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
        R.timeRadius R.stateRadius R.parameterRadius ∧ ‖q.2‖ < R.fastRadius} := by
    intro z hz
    rcases hz with ⟨hzx, hzy⟩
    change z.1 ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (R.timeRadius / 2) (R.stateRadius / 2) (R.parameterRadius / 2) at hzx
    change (L z).1 ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      R.timeRadius R.stateRadius R.parameterRadius ∧ ‖(L z).2‖ < R.fastRadius
    rw [layerTaylorInputLinearMap_apply]
    change (((∃ t ∈ Icc (0 : ℝ) 1,
        ‖z.1.1 - (t : ℂ)‖ < R.timeRadius) ∧
          ‖z.1.2.1 + z.2 (Fin.last n) - (S.base.stateCenter : ℂ)‖ < R.stateRadius ∧
          ‖z.1.2.2 - complexify S.base.parameterCenter‖ < R.parameterRadius) ∧
        ‖(fun i : Fin n => z.2 (Fin.castAdd 1 i))‖ < R.fastRadius)
    rcases hzx with ⟨htime, hstate, hparam⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rcases htime with ⟨t, ht, hdist⟩
      exact ⟨t, ht, lt_trans hdist (by linarith [R.time_positive])⟩
    · have hy : ‖z.2 (Fin.last n)‖ < R.stateRadius / 2 := by
        calc
          ‖z.2 (Fin.last n)‖ ≤ ‖z.2‖ := norm_le_pi_norm _ _
          _ < min (R.fastRadius / 2) (R.stateRadius / 2) := hzy
          _ ≤ R.stateRadius / 2 := min_le_right _ _
      calc
        ‖z.1.2.1 + z.2 (Fin.last n) - (S.base.stateCenter : ℂ)‖
            ≤ ‖z.1.2.1 - (S.base.stateCenter : ℂ)‖ + ‖z.2 (Fin.last n)‖ := by
              rw [show z.1.2.1 + z.2 (Fin.last n) - (S.base.stateCenter : ℂ) =
                (z.1.2.1 - (S.base.stateCenter : ℂ)) + z.2 (Fin.last n) by abel]
              exact norm_add_le _ _
        _ < R.stateRadius / 2 + R.stateRadius / 2 := add_lt_add hstate hy
        _ = R.stateRadius := by ring
    · exact lt_trans hparam (by linarith [R.parameter_positive])
    · have hfast : ‖(fun i : Fin n => z.2 (Fin.castAdd 1 i))‖ ≤ ‖z.2‖ := by
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg z.2)).2
        intro i
        exact norm_le_pi_norm _ _
      calc
        ‖(fun i : Fin n => z.2 (Fin.castAdd 1 i))‖ ≤ ‖z.2‖ := hfast
        _ < min (R.fastRadius / 2) (R.stateRadius / 2) := hzy
        _ ≤ R.fastRadius / 2 := min_le_left _ _
        _ < R.fastRadius := by linarith [R.fast_positive]
  change AnalyticOnNhd ℂ (fun z => R.field (L z)) U
  exact R.field_analytic.comp hL hmap

/- Proof sketch. Let `F (x, X) := R.field ((x.1, x.2.1 + X last, x.2.2), fast X)`,
analytic on the open set `{(x, X) | (x.1, x.2.1 + X last, x.2.2) ∈ box R ∧
‖fast X‖ < R.fastRadius}` (`R.field_analytic`, `oneRateBox_isOpen`), which contains
`(x, 0)` for `x` in the half box. By induction along the Taylor word, the iterated
`X`-directional derivative `J_k (x, X)` equals `fderiv ℂ J_{k-1} (x, X) (0, e_i)`
on this open set (chain rule through `X ↦ (x, X)`), hence is jointly analytic
(`AnalyticOnNhd.fderiv`, `ContinuousLinearMap` application). Evaluate at `X = 0`
and divide by the factorial constant. -/
/-- The Taylor coefficients of the rectified field at zero fast variables are
analytic functions of the base point on the half box. -/
theorem layerFieldTaylor_analytic {S : LayerSpec} (R : LayerRectification S)
    (ν : Fin (layerFastDimension S + 1) → ℕ) :
    AnalyticOnNhd ℂ (fun x => layerFieldTaylor R x ν) (layerFormalRoom R) := by
  let n := layerFastDimension S
  let U : Set (OneRatePoint S.ordinaryDimension × ComplexSpace (n + 1)) :=
    layerFormalRoom R ×ˢ {y | ‖y‖ < min (R.fastRadius / 2) (R.stateRadius / 2)}
  have hU : IsOpen U :=
    layerFormalRoom_isOpen R |>.prod (isOpen_lt continuous_norm continuous_const)
  let K : OneRatePoint S.ordinaryDimension × ComplexSpace (n + 1) → ℂ :=
    fun z => R.field ((z.1.1, z.1.2.1 + z.2 (Fin.last n), z.1.2.2),
      fun i => z.2 (Fin.castAdd 1 i))
  have hF : AnalyticOnNhd ℂ K U := by
    simpa only [K, layerTaylorInputLinearMap_apply] using layerTaylor_joint_analytic R
  let w := (List.finRange (n + 1)).flatMap (fun i => List.replicate (ν i) i)
  have hJ : AnalyticOnNhd ℂ (layerJointJet w K) U :=
    layerJointJet_analytic hU hF w
  intro x hx
  have hzero : ((x, (0 : ComplexSpace (n + 1))) :
      OneRatePoint S.ordinaryDimension × ComplexSpace (n + 1)) ∈ U := by
    refine ⟨hx, ?_⟩
    have hfast : 0 < R.fastRadius / 2 :=
      div_pos R.fast_positive (by norm_num : (0 : ℝ) < 2)
    have hstate : 0 < R.stateRadius / 2 :=
      div_pos R.state_positive (by norm_num : (0 : ℝ) < 2)
    simpa using lt_min hfast hstate
  have hnumEq :
      (fun x' => complexProfileJet w
        (fun Y => R.field ((x'.1, x'.2.1 + Y (Fin.last n), x'.2.2),
          fun i => Y (Fin.castAdd 1 i))) 0) =ᶠ[𝓝 x]
      (fun x' => layerJointJet w K (x', 0)) := by
    filter_upwards [layerFormalRoom_isOpen R |>.mem_nhds hx] with x' hx'
    have hz : ((x', (0 : ComplexSpace (n + 1))) :
        OneRatePoint S.ordinaryDimension × ComplexSpace (n + 1)) ∈ U := by
      refine ⟨hx', ?_⟩
      have hfast : 0 < R.fastRadius / 2 :=
        div_pos R.fast_positive (by norm_num : (0 : ℝ) < 2)
      have hstate : 0 < R.stateRadius / 2 :=
        div_pos R.state_positive (by norm_num : (0 : ℝ) < 2)
      simpa using lt_min hfast hstate
    simpa only [K] using layerProfileJet_eq_joint hU hF w x' 0 hz
  have hnumAnalytic : AnalyticAt ℂ (fun x' => layerJointJet w K (x', 0)) x := by
    have hpair : AnalyticAt ℂ
        (fun x' : OneRatePoint S.ordinaryDimension =>
          (x', (0 : ComplexSpace (n + 1)))) x := by
      change AnalyticAt ℂ (fun x' =>
        (ContinuousLinearMap.inl ℂ (OneRatePoint S.ordinaryDimension)
          (ComplexSpace (n + 1))) x') x
      exact (ContinuousLinearMap.inl ℂ (OneRatePoint S.ordinaryDimension)
        (ComplexSpace (n + 1))).analyticAt x
    exact AnalyticAt.comp (g := layerJointJet w K)
      (f := fun x' : OneRatePoint S.ordinaryDimension => (x', 0))
      (x := x) (hJ (x, 0) hzero) hpair
  let c : ℂ := ∏ i : Fin (n + 1), ((ν i).factorial : ℂ)
  have hcoefDef : (fun x' => layerFieldTaylor R x' ν) =
      (fun x' => (complexProfileJet w
        (fun Y => R.field ((x'.1, x'.2.1 + Y (Fin.last n), x'.2.2),
          fun i => Y (Fin.castAdd 1 i))) 0 / c)) := by
    funext x'
    simp [layerFieldTaylor, profileTaylorCoefficient, w, c, n, Fin.append_right_nil]
  have hcoefEq : (fun x' => layerFieldTaylor R x' ν) =ᶠ[𝓝 x]
      (fun x' => layerJointJet w K (x', 0) / c) := by
    rw [hcoefDef]
    filter_upwards [hnumEq] with x' heq
    rw [heq]
  change AnalyticAt ℂ (fun x' => layerFieldTaylor R x' ν) x
  exact (hnumAnalytic.div_const (c := c)).congr hcoefEq.symm

end Hilbert16.OneRateLayers
