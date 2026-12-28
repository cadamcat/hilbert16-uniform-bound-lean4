import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.BoxKernels.DampedMixed.StateDeriv
import Hilbert16.BoxKernels.Pending.LiteralChartRegular
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixActual
import Hilbert16.BoxKernels.SimpleZero.MixLetter
import Hilbert16.BoxKernels.SimpleZero.MixRaw
import Hilbert16.BoxKernels.SimpleZero.MixSubarc
import Hilbert16.BoxKernels.SimpleZero.MixTerminal
import Hilbert16.BoxKernels.SimpleZero.MixedPath
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.GenericSubarc
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Actual subarcs represented by damped mixed letters: the representation

Source: 10-terminal.tex:220–252, 764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

namespace MixData

variable {Fm : SimpleZeroForm N} (G : MixData Fm)
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
variable (lib : RetestablePrimitiveLibrary (.mixed (simpleZeroSpec Fm G.κ G.ω0 G.hω0)
    (G.M.certificate rfl)))

/-- A nonzero partial derivative in the chart state gives a nonzero
derivative of the mismatch in the right endpoint. -/
theorem fderiv_ne_of_partial {F : ℝ × ℝ → ℝ} {Θ Υ : Plane → ℝ} {z₀ : Plane}
    {dΘ dΥ : Plane →L[ℝ] ℝ} (hΘ : HasFDerivAt Θ dΘ z₀) (hΥ : HasFDerivAt Υ dΥ z₀)
    {w : Plane} (hw0 : dΘ w = 0) (hwne : dΥ w ≠ 0) (hF : AnalyticAt ℝ F (Θ z₀, Υ z₀))
    {dT : ℝ} (hdT : HasDerivAt (fun u => F (Θ z₀, u)) dT (Υ z₀)) (hdT0 : dT ≠ 0) :
    fderiv ℝ (fun z => F (Θ z, Υ z)) z₀ ≠ 0 := by
  have hDF := hF.differentiableAt.hasFDerivAt
  set DF := fderiv ℝ F (Θ z₀, Υ z₀) with hDFdef
  have hline : HasDerivAt (fun u => F (Θ z₀, u)) (DF ((0 : ℝ), (1 : ℝ))) (Υ z₀) := by
    have hl : HasDerivAt (fun u : ℝ => (Θ z₀, u)) ((0 : ℝ), (1 : ℝ)) (Υ z₀) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact hDF.comp_hasDerivAt (Υ z₀) hl
  have hDF01 : DF ((0 : ℝ), (1 : ℝ)) = dT := hline.unique hdT
  have hcomp : HasFDerivAt (fun z => F (Θ z, Υ z)) (DF.comp (dΘ.prod dΥ)) z₀ :=
    HasFDerivAt.comp (g := F) (f := fun z => (Θ z, Υ z)) z₀ hDF (hΘ.prodMk hΥ)
  rw [hcomp.fderiv]
  intro h0
  have hval := congrArg (fun Lm : Plane →L[ℝ] ℝ => Lm w) h0
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hw0,
    ContinuousLinearMap.zero_apply] at hval
  have hsm : ((0 : ℝ), dΥ w) = dΥ w • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hsm, map_smul, hDF01, smul_eq_mul] at hval
  exact mul_ne_zero hwne hdT0 hval

/-- An actual subarc with admitted ends is represented by the damped mixed
letter. -/
theorem terminal_subarc (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (start finish : ℝ) (h : ScalarSubarc P V curve start finish)
    (hb : Fin.append (letterParam L0 N V) (endpointPair (curve start) (curve finish)) ∈
      G.base L0 i j) :
    Nonempty (TerminalSubarc (G.letter L0 i j lib) V curve start finish) := by
  refine terminal_subarc_of_vanishing P _ V curve start finish h hb ?_ ?_
  · intro γ α β hαβ hγ hreg hb'
    exact G.mismatch_path L0 i j V hV γ α β hαβ hγ hreg hb'
  set eL := curve start with heL
  set z₀ := curve finish with hz₀
  have hfin : Fin.append (A.parameter V) (planeCoordinates z₀) ∈ P.region :=
    h.admissible finish (right_mem_Icc.mpr h.ordered.le)
  have hch := (chartSet_letter_iff L0 N V i j eL z₀).mp hb.1.1.1
  obtain ⟨dΘ, dΥ, hΘ, hΥ, w, hw0, hwne⟩ := literal_chart_regular L0 V hV j z₀ hfin hch.2
  set Θ : Plane → ℝ := fun z => L0.slot j (L0.clockSlot j)
    (Fin.append (L0.param V) (planeCoordinates z)) with hΘdef
  set Υ : Plane → ℝ := fun z => L0.slot j (L0.stateSlot j)
    (Fin.append (L0.param V) (planeCoordinates z)) with hΥdef
  set xl := Fin.append (letterParam L0 N V) (endpointPair eL z₀) with hxl
  set Bv := rdB L0 N.profiles.count N.factor.ordinaryCount xl with hBv
  set Cv := rdC L0 N.profiles.count N.factor.ordinaryCount xl with hCv
  set Ov := rdO L0 N.profiles.count N.factor.ordinaryCount xl with hOv
  set lgL := Real.log (rdClockL L0 N.profiles.count N.factor.ordinaryCount i xl) with hlgL
  set zL := rdStateL L0 N.profiles.count N.factor.ordinaryCount i xl with hzL
  have hconst : ∀ z : Plane,
      rdB L0 N.profiles.count N.factor.ordinaryCount
        (Fin.append (letterParam L0 N V) (endpointPair eL z)) = Bv ∧
      rdC L0 N.profiles.count N.factor.ordinaryCount
        (Fin.append (letterParam L0 N V) (endpointPair eL z)) = Cv ∧
      rdO L0 N.profiles.count N.factor.ordinaryCount
        (Fin.append (letterParam L0 N V) (endpointPair eL z)) = Ov ∧
      rdClockL L0 N.profiles.count N.factor.ordinaryCount i
        (Fin.append (letterParam L0 N V) (endpointPair eL z)) =
          rdClockL L0 N.profiles.count N.factor.ordinaryCount i xl ∧
      rdStateL L0 N.profiles.count N.factor.ordinaryCount i
        (Fin.append (letterParam L0 N V) (endpointPair eL z)) = zL ∧
      rdClockR L0 N.profiles.count N.factor.ordinaryCount j
        (Fin.append (letterParam L0 N V) (endpointPair eL z)) = Θ z ∧
      rdStateR L0 N.profiles.count N.factor.ordinaryCount j
        (Fin.append (letterParam L0 N V) (endpointPair eL z)) = Υ z := by
    intro z
    refine ⟨by simp [hBv, hxl], by simp [hCv, hxl], by simp [hOv, hxl], ?_, ?_, ?_, ?_⟩
    · simp only [rdClockL, tgBI, hxl, chL_letter]
    · simp only [hzL, rdStateL, tgBI, hxl, chL_letter]
    · simp only [rdClockR, tgBJ, chR_letter, hΘdef]; rfl
    · simp only [rdStateR, tgBJ, chR_letter, hΥdef]; rfl
  have hτR : 0 < Θ z₀ := by
    have := hb.1.1.2.2
    rw [(hconst z₀).2.2.2.2.2.1] at this
    exact this
  have hdomL : zArgLg N Cv Ov lgL zL ∈ Fm.dom := by
    have h1 := G.argL_dom L0 i j hb.1
    unfold mixArgL at h1
    rw [zArgAt_eq_lg] at h1
    exact h1
  have hdomR : zArgLg N Cv Ov (Real.log (Θ z₀)) (Υ z₀) ∈ Fm.dom := by
    have h1 := G.argR_dom L0 i j hb.1
    unfold mixArgR at h1
    rw [zArgAt_eq_lg, (hconst z₀).2.2.2.2.2.1, (hconst z₀).2.2.2.2.2.2] at h1
    exact h1
  have hlog : AnalyticAt ℝ (fun v : ℝ × ℝ => Real.log v.1) (Θ z₀, Υ z₀) :=
    AnalyticAt.comp (g := Real.log) (f := fun v : ℝ × ℝ => v.1) (analyticAt_log hτR) analyticAt_fst
  have hkd : G.kargs L0 i j xl ∈ G.M.domain := hb.2
  rw [G.kargs_eq_raw L0 i j] at hkd
  cases hf : G.fwd
  · -- input at the right endpoint
    set F : ℝ × ℝ → ℝ := fun v => Fm.lin (zArgLg N Cv Ov lgL zL) -
      G.M.kernel.transfer (G.kargRaw Bv Cv Ov (Real.log v.1) v.2 lgL zL) with hF
    have hfun : (fun z => (G.letter L0 i j lib).presentation.physicalMismatch
        (Fin.append ((G.letter L0 i j lib).parameter V) (endpointPair eL z))) =
        fun z => F (Θ z, Υ z) := by
      funext z
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hconst z
      show G.mismatch L0 i j (Fin.append (letterParam L0 N V) (endpointPair eL z)) = _
      unfold mismatch
      rw [G.kargs_eq_raw L0 i j, G.output_eq_raw L0 i j]
      unfold tauIn tauOut stateIn stateOut
      simp only [hf, Bool.false_eq_true, ite_false, hF]
      rw [h1, h2, h3, h4, h5, h6, h7]
    rw [hfun]
    unfold tauIn tauOut stateIn stateOut at hkd
    simp only [hf, Bool.false_eq_true, ite_false] at hkd
    rw [(hconst z₀).2.2.2.2.2.1, (hconst z₀).2.2.2.2.2.2] at hkd
    have hFan : AnalyticAt ℝ F (Θ z₀, Υ z₀) := by
      have hk := G.kargRaw_analytic Bv Cv Ov hlog analyticAt_snd analyticAt_const analyticAt_const
        hdomR hdomL
      exact analyticAt_const.sub (AnalyticAt.comp (g := G.M.kernel.transfer)
        (f := fun v : ℝ × ℝ => G.kargRaw Bv Cv Ov (Real.log v.1) v.2 lgL zL)
        (G.M.kernel.transfer_analytic _ hkd) hk)
    -- the state derivative
    set X0 := G.kargRaw Bv Cv Ov (Real.log (Θ z₀)) (Υ z₀) lgL zL with hX0
    obtain ⟨hlind, hlin0⟩ := lin_state_deriv Fm Cv Ov (Real.log (Θ z₀)) (Υ z₀) hdomR
    have hinX : mixedInput _ _ _ X0 = Fm.lin (zArgLg N Cv Ov (Real.log (Θ z₀)) (Υ z₀)) := by
      rw [hX0]; unfold kargRaw; exact zeroMixedPoint_input _ _ _ _ _ _ _ _
    have hTd := G.M.transfer_input_deriv_ne X0 hkd
    rw [hinX] at hTd
    have hTan : AnalyticAt ℝ (fun y => G.M.solution (withInput (S := simpleZeroSpec Fm G.κ G.ω0 G.hω0) X0 y) 1)
        (Fm.lin (zArgLg N Cv Ov (Real.log (Θ z₀)) (Υ z₀))) := by
      have hmem : withInput (S := simpleZeroSpec Fm G.κ G.ω0 G.hω0) X0 (Fm.lin (zArgLg N Cv Ov (Real.log (Θ z₀)) (Υ z₀))) ∈ G.M.domain := by
        rw [← hinX, withInput_self (S := simpleZeroSpec Fm G.κ G.ω0 G.hω0)]; exact hkd
      exact AnalyticAt.comp (g := fun x => G.M.solution x 1) (f := withInput (S := simpleZeroSpec Fm G.κ G.ω0 G.hω0) X0)
        (G.M.transfer_analytic _ hmem) (withInput_analytic (S := simpleZeroSpec Fm G.κ G.ω0 G.hω0) X0 _)
    have hchain := hTan.differentiableAt.hasDerivAt.comp (Υ z₀) hlind
    have hFu : (fun u => F (Θ z₀, u)) = fun u => Fm.lin (zArgLg N Cv Ov lgL zL) -
        G.M.solution (withInput (S := simpleZeroSpec Fm G.κ G.ω0 G.hω0) X0 (Fm.lin (zArgLg N Cv Ov (Real.log (Θ z₀)) u))) 1 := by
      funext u
      simp only [hF, DampedRoom.kernel_transfer]
      rw [G.kargRaw_in Bv Cv Ov (Real.log (Θ z₀)) (Υ z₀) u lgL zL]
    refine fderiv_ne_of_partial hΘ hΥ hw0 hwne hFan (dT := -(deriv (fun y =>
      G.M.solution (withInput (S := simpleZeroSpec Fm G.κ G.ω0 G.hω0) X0 y) 1) (Fm.lin (zArgLg N Cv Ov (Real.log (Θ z₀)) (Υ z₀))) *
      deriv (fun ζ => Fm.lin (Function.update (zArgLg N Cv Ov (Real.log (Θ z₀)) (Υ z₀))
        (Fin.last _) ζ)) (Υ z₀))) ?_ ?_
    · rw [hFu]
      exact (hchain.const_sub _)
    · exact neg_ne_zero.mpr (mul_ne_zero hTd hlin0)
  · -- input at the left endpoint
    set F : ℝ × ℝ → ℝ := fun v => Fm.lin (zArgLg N Cv Ov (Real.log v.1) v.2) -
      G.M.kernel.transfer (G.kargRaw Bv Cv Ov lgL zL (Real.log v.1) v.2) with hF
    have hfun : (fun z => (G.letter L0 i j lib).presentation.physicalMismatch
        (Fin.append ((G.letter L0 i j lib).parameter V) (endpointPair eL z))) =
        fun z => F (Θ z, Υ z) := by
      funext z
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hconst z
      show G.mismatch L0 i j (Fin.append (letterParam L0 N V) (endpointPair eL z)) = _
      unfold mismatch
      rw [G.kargs_eq_raw L0 i j, G.output_eq_raw L0 i j]
      unfold tauIn tauOut stateIn stateOut
      simp only [hf, ite_true, hF]
      rw [h1, h2, h3, h4, h5, h6, h7]
    rw [hfun]
    unfold tauIn tauOut stateIn stateOut at hkd
    simp only [hf, ite_true] at hkd
    rw [(hconst z₀).2.2.2.2.2.1, (hconst z₀).2.2.2.2.2.2] at hkd
    have hFan : AnalyticAt ℝ F (Θ z₀, Υ z₀) := by
      have hk := G.kargRaw_analytic Bv Cv Ov analyticAt_const analyticAt_const hlog analyticAt_snd
        hdomL hdomR
      have hl : AnalyticAt ℝ (fun v : ℝ × ℝ => Fm.lin (zArgLg N Cv Ov (Real.log v.1) v.2))
          (Θ z₀, Υ z₀) :=
        AnalyticAt.comp (g := Fm.lin) (f := fun v : ℝ × ℝ => zArgLg N Cv Ov (Real.log v.1) v.2)
          (Fm.lin_analytic _ hdomR) (zArgLg_analytic hlog analyticAt_snd)
      exact hl.sub (AnalyticAt.comp (g := G.M.kernel.transfer)
        (f := fun v : ℝ × ℝ => G.kargRaw Bv Cv Ov lgL zL (Real.log v.1) v.2)
        (G.M.kernel.transfer_analytic _ hkd) hk)
    obtain ⟨hlind, hlin0⟩ := lin_state_deriv Fm Cv Ov (Real.log (Θ z₀)) (Υ z₀) hdomR
    have hFu : (fun u => F (Θ z₀, u)) = fun u => Fm.lin (zArgLg N Cv Ov (Real.log (Θ z₀)) u) -
        G.M.kernel.transfer (G.kargRaw Bv Cv Ov lgL zL (Real.log (Θ z₀)) (Υ z₀)) := by
      funext u
      simp only [hF]
      rw [G.kargRaw_out Bv Cv Ov lgL zL (Real.log (Θ z₀)) u (Υ z₀)]
    refine fderiv_ne_of_partial hΘ hΥ hw0 hwne hFan ?_ hlin0
    rw [hFu]
    exact hlind.sub_const _

end MixData

end Hilbert16.BoxKernels
