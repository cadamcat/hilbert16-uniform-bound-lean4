import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Field
import Hilbert16.BoxKernels.AdditiveKernel.Kernel
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.Pending.LiteralChartRegular
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Actual
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Letter
import Hilbert16.BoxKernels.SimpleNonzero.Additive.LetterDef
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Spec
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleZero.MixRaw
import Hilbert16.BoxKernels.SimpleZero.MixRep
import Hilbert16.BoxKernels.SimpleZero.MixSubarc
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.GenericSubarc
/-!
# Actual subarcs represented by damped additive letters

The action, the invariant, the profiles and the logarithm of the shift do not
read the chart state, so the kernel arguments depend on the state of an
endpoint only through the input state. Moving the right endpoint along the
chart direction that fixes its clock changes the mismatch at the rate `ψ_z`
(input at the left) or `-T'(v) ψ_z` (input at the right), nonzero in both
cases.
Source: 10-terminal.tex:281–330, 764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

section Raw

variable (Fm : SimpleNonzeroForm N) (σ : ℝ) (B : ℝ) (C : Space N.profiles.count)
  (O : Space N.factor.ordinaryCount)

theorem nz_reads_state (lg z z' : ℝ) :
    Fm.base (zArgLg N C O lg z) = Fm.base (zArgLg N C O lg z') ∧
      Fm.shift (zArgLg N C O lg z) = Fm.shift (zArgLg N C O lg z') ∧
      Fm.rest (zArgLg N C O lg z) = Fm.rest (zArgLg N C O lg z') :=
  ⟨Fm.base_ord _ _ (zArgLg_ord C O lg z z'),
    Fm.shift_ord_prof _ _ (zArgLg_ord C O lg z z') (zArgLg_prof C O lg z z'),
    Fm.rest_ord_prof _ _ (zArgLg_ord C O lg z z') (zArgLg_prof C O lg z z')⟩

/-- The kernel arguments do not read the chart states of the inner and outer ends. -/
theorem nzKargs_out (lgl zl lgh zh lgi zi zl' zh' : ℝ) :
    nzKargs Fm σ B C O lgl zl lgh zh lgi zi = nzKargs Fm σ B C O lgl zl' lgh zh' lgi zi := by
  obtain ⟨b1, s1, r1⟩ := nz_reads_state Fm C O lgl zl zl'
  obtain ⟨b2, s2, r2⟩ := nz_reads_state Fm C O lgh zh zh'
  unfold nzKargs nzAmp nzOuter nzAct nzGam nzY nzLogSh
  simp only [b1, s1, r1, b2, s2, r2]

/-- The kernel arguments read the input chart state only through the input. -/
theorem nzKargs_in (lgl zl lgh zh lgi zi zi' : ℝ) :
    nzKargs Fm σ B C O lgl zl lgh zh lgi zi' =
      addWithInput (nzKargs Fm σ B C O lgl zl lgh zh lgi zi) (Fm.lin (zArgLg N C O lgi zi')) := by
  rw [addWithInput_eq]
  unfold nzKargs
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := addPoint_blocks (nzAct Fm σ B C O lgl zl)
    (nzOuter Fm σ B C O lgl zl lgh zh) (nzGam Fm σ B C O lgl zl / nzAct Fm σ B C O lgl zl)
    (nzAmp Fm σ B C O lgl zl lgh zh) (Fm.lin (zArgLg N C O lgi zi)) O
  rw [h1, h2, h3, h4, h6]

/-- The linear state has nonzero state derivative at a reading point. -/
theorem lin_state_deriv' (lg z : ℝ) (hz : zArgLg N C O lg z ∈ Fm.dom) :
    HasDerivAt (fun ζ => Fm.lin (zArgLg N C O lg ζ))
      (deriv (fun ζ => Fm.lin (Function.update (zArgLg N C O lg z) (Fin.last _) ζ)) z) z ∧
      deriv (fun ζ => Fm.lin (Function.update (zArgLg N C O lg z) (Fin.last _) ζ)) z ≠ 0 := by
  have hne := Fm.lin_regular _ hz
  rw [zArgLg_last] at hne
  have hfun : (fun ζ => Fm.lin (zArgLg N C O lg ζ)) =
      fun ζ => Fm.lin (Function.update (zArgLg N C O lg z) (Fin.last _) ζ) := by
    funext ζ; rw [zArgLg_update C O lg z ζ]
  have han : AnalyticAt ℝ (fun ζ => Fm.lin (Function.update (zArgLg N C O lg z) (Fin.last _) ζ)) z := by
    have hup : AnalyticAt ℝ (fun ζ : ℝ => Function.update (zArgLg N C O lg z) (Fin.last _) ζ) z := by
      refine AnalyticAt.pi fun idx => ?_
      by_cases h : idx = Fin.last _
      · subst h; simp only [Function.update_self]; exact analyticAt_id
      · simp only [Function.update_of_ne h]; exact analyticAt_const
    have hmem : Function.update (zArgLg N C O lg z) (Fin.last _) z ∈ Fm.dom := by
      rw [← zArgLg_update]; exact hz
    exact (Fm.lin_analytic _ hmem).comp hup
  rw [hfun]
  exact ⟨han.differentiableAt.hasDerivAt, hne⟩

end Raw

namespace NzAddData

variable {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0} (G : NzAddData Fm hlam)
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
variable (lib : RetestablePrimitiveLibrary (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0)
      G.M.certificate))

/-- An actual subarc with admitted ends is represented by the damped additive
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
  have hpre : Fin.append (letterParam L0 N V) (endpointPair eL z₀) ∈ G.pre L0 i j := hb.1.1
  have hch := (chartSet_letter_iff L0 N V i j eL z₀).mp hpre.1.1
  obtain ⟨dΘ, dΥ, hΘ, hΥ, w, hw0, hwne⟩ := literal_chart_regular L0 V hV j z₀ hfin hch.2
  set Θ : Plane → ℝ := fun z => L0.slot j (L0.clockSlot j)
    (Fin.append (L0.param V) (planeCoordinates z)) with hΘdef
  set Υ : Plane → ℝ := fun z => L0.slot j (L0.stateSlot j)
    (Fin.append (L0.param V) (planeCoordinates z)) with hΥdef
  set xl := Fin.append (letterParam L0 N V) (endpointPair eL z₀) with hxl
  set Bv := rdB L0 N.profiles.count N.factor.ordinaryCount xl with hBv
  set Cv := rdC L0 N.profiles.count N.factor.ordinaryCount xl with hCv
  set Ov := rdO L0 N.profiles.count N.factor.ordinaryCount xl with hOv
  set lg0 := lgL L0 i xl with hlg0
  set zl0 := zL L0 i xl with hzl0
  have hconst : ∀ z : Plane,
      rdB L0 N.profiles.count N.factor.ordinaryCount
        (Fin.append (letterParam L0 N V) (endpointPair eL z)) = Bv ∧
      rdC L0 N.profiles.count N.factor.ordinaryCount
        (Fin.append (letterParam L0 N V) (endpointPair eL z)) = Cv ∧
      rdO L0 N.profiles.count N.factor.ordinaryCount
        (Fin.append (letterParam L0 N V) (endpointPair eL z)) = Ov ∧
      lgL L0 i (Fin.append (letterParam L0 N V) (endpointPair eL z)) = lg0 ∧
      zL L0 i (Fin.append (letterParam L0 N V) (endpointPair eL z)) = zl0 ∧
      lgR L0 j (Fin.append (letterParam L0 N V) (endpointPair eL z)) = Real.log (Θ z) ∧
      zR L0 j (Fin.append (letterParam L0 N V) (endpointPair eL z)) = Υ z := by
    intro z
    refine ⟨by simp [hBv, hxl], by simp [hCv, hxl], by simp [hOv, hxl], ?_, ?_, ?_, ?_⟩
    · simp only [hlg0, lgL, rdClockL, tgBI, hxl, chL_letter]
    · simp only [hzl0, zL, rdStateL, tgBI, hxl, chL_letter]
    · simp only [lgR, rdClockR, tgBJ, chR_letter, hΘdef]; rfl
    · simp only [zR, rdStateR, tgBJ, chR_letter, hΥdef]; rfl
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hconst z₀
  have hτR : 0 < Θ z₀ := by
    have := hpre.1.2.2
    change 0 < rdClockR L0 N.profiles.count N.factor.ordinaryCount j xl at this
    have e : rdClockR L0 N.profiles.count N.factor.ordinaryCount j xl = Θ z₀ := by
      simp only [rdClockR, tgBJ, chR_letter, hΘdef, hxl]; rfl
    rwa [e] at this
  -- the kernel arguments and the output as functions of the right clock and state
  set K : ℝ × ℝ → APoint (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) := fun v =>
    nzKargs Fm G.σ Bv Cv Ov
      (if G.lowLeft then lg0 else Real.log v.1) (if G.lowLeft then zl0 else v.2)
      (if G.lowLeft then Real.log v.1 else lg0) (if G.lowLeft then v.2 else zl0)
      (if G.fwd then lg0 else Real.log v.1) (if G.fwd then zl0 else v.2) with hK
  set F : ℝ × ℝ → ℝ := fun v =>
    Fm.lin (if G.fwd then zArgLg N Cv Ov (Real.log v.1) v.2 else zArgLg N Cv Ov lg0 zl0) -
      G.M.kernel.transfer (K v) with hF
  have hfun : (fun z => (G.letter L0 i j lib).presentation.physicalMismatch
      (Fin.append ((G.letter L0 i j lib).parameter V) (endpointPair eL z))) =
      fun z => F (Θ z, Υ z) := by
    funext z
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hconst z
    show G.mismatch L0 i j (Fin.append (letterParam L0 N V) (endpointPair eL z)) = _
    unfold mismatch kargs output argL argR
    simp only [hF, hK]
    rw [h1, h2, h3, h4, h5, h6, h7]
  rw [hfun]
  have hkx : G.kargs L0 i j xl = K (Θ z₀, Υ z₀) := by
    unfold kargs; simp only [hK]; rw [c6, c7]
  have hkd : K (Θ z₀, Υ z₀) ∈ G.M.domain := by rw [← hkx]; exact hb.2
  -- domains of the endpoint arguments
  have hdL : zArgLg N Cv Ov lg0 zl0 ∈ Fm.dom := G.argL_dom L0 i j hpre
  have hdR : zArgLg N Cv Ov (Real.log (Θ z₀)) (Υ z₀) ∈ Fm.dom := by
    have := G.argR_dom L0 i j hpre
    unfold argR at this; rwa [c6, c7] at this
  have hsel : ∀ b : Bool, zArgLg N Cv Ov (if b then lg0 else Real.log (Θ z₀))
      (if b then zl0 else Υ z₀) ∈ Fm.dom := by
    intro b; cases b
    · exact hdR
    · exact hdL
  have hsel' : ∀ b : Bool, zArgLg N Cv Ov (if b then Real.log (Θ z₀) else lg0)
      (if b then Υ z₀ else zl0) ∈ Fm.dom := by
    intro b; cases b
    · exact hdL
    · exact hdR
  have hlog : AnalyticAt ℝ (fun v : ℝ × ℝ => Real.log v.1) (Θ z₀, Υ z₀) :=
    AnalyticAt.comp (g := Real.log) (f := fun v : ℝ × ℝ => v.1) (analyticAt_log hτR) analyticAt_fst
  have han : ∀ b : Bool, AnalyticAt ℝ (fun v : ℝ × ℝ => if b then lg0 else Real.log v.1)
      (Θ z₀, Υ z₀) ∧ AnalyticAt ℝ (fun v : ℝ × ℝ => if b then zl0 else v.2) (Θ z₀, Υ z₀) ∧
      AnalyticAt ℝ (fun v : ℝ × ℝ => if b then Real.log v.1 else lg0) (Θ z₀, Υ z₀) ∧
      AnalyticAt ℝ (fun v : ℝ × ℝ => if b then v.2 else zl0) (Θ z₀, Υ z₀) := by
    intro b; cases b
    · exact ⟨hlog, analyticAt_snd, analyticAt_const, analyticAt_const⟩
    · exact ⟨analyticAt_const, analyticAt_const, hlog, analyticAt_snd⟩
  have hlo : G.actLo L0 i j xl ≠ 0 := (G.actLo_pos L0 i j hpre).ne'
  have hhi : G.actHi L0 i j xl ≠ 0 := (G.actHi_pos L0 i j hpre).ne'
  have hrat : 0 < G.outerVal L0 i j xl / G.actHi L0 i j xl := by
    have : |G.outerVal L0 i j xl / G.actHi L0 i j xl - 1| < 1 / 2 := hb.1.2
    rw [abs_lt] at this; linarith [this.1]
  unfold actLo at hlo
  unfold actHi at hhi hrat
  unfold outerVal at hrat
  rw [c6, c7] at hlo hhi hrat
  have hKan : AnalyticAt ℝ K (Θ z₀, Υ z₀) := by
    obtain ⟨a1, a2, a3, a4⟩ := han G.lowLeft
    obtain ⟨a5, a6, -, -⟩ := han G.fwd
    exact nzKargs_analytic Fm G.σ (B := fun _ => Bv) (C := fun _ => Cv) (O := fun _ => Ov)
      analyticAt_const (fun _ => analyticAt_const) (fun _ => analyticAt_const) a1 a2 a3 a4 a5 a6
      (hsel G.lowLeft) (hsel' G.lowLeft) (hsel G.fwd) hlo hhi hrat
  have hTK : AnalyticAt ℝ (fun v => G.M.kernel.transfer (K v)) (Θ z₀, Υ z₀) :=
    AnalyticAt.comp (g := G.M.kernel.transfer) (f := K) (G.M.kernel.transfer_analytic _ hkd) hKan
  obtain ⟨hlind, hlin0⟩ := lin_state_deriv' Fm Cv Ov (Real.log (Θ z₀)) (Υ z₀) hdR
  cases hf : G.fwd
  · -- input at the right endpoint
    have hFan : AnalyticAt ℝ F (Θ z₀, Υ z₀) := by
      simp only [hF, hf, Bool.false_eq_true, ite_false]
      exact analyticAt_const.sub hTK
    set X0 := K (Θ z₀, Υ z₀) with hX0
    have hinX : addInput (s := (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0).slow.count)
        (p := N.factor.ordinaryCount) X0 = Fm.lin (zArgLg N Cv Ov (Real.log (Θ z₀)) (Υ z₀)) := by
      rw [hX0, hK]
      simp only [hf, Bool.false_eq_true, ite_false]
      unfold nzKargs
      exact (addPoint_blocks _ _ _ _ _ _).2.2.2.2.1
    have hTd := G.M.transfer_input_deriv_ne hkd
    rw [hinX] at hTd
    have hTan : AnalyticAt ℝ (fun y => G.M.solution (addWithInput X0 y) 1)
        (Fm.lin (zArgLg N Cv Ov (Real.log (Θ z₀)) (Υ z₀))) := by
      have hmem : addWithInput X0 (Fm.lin (zArgLg N Cv Ov (Real.log (Θ z₀)) (Υ z₀))) ∈
          G.M.domain := by
        rw [← hinX, addWithInput_self]; exact hkd
      exact AnalyticAt.comp (g := fun x => G.M.solution x 1) (f := addWithInput X0)
        (G.M.transfer_analytic _ hmem) (addWithInput_analytic X0 _)
    have hchain := hTan.differentiableAt.hasDerivAt.comp (Υ z₀) hlind
    have hFu : (fun u => F (Θ z₀, u)) = fun u => Fm.lin (zArgLg N Cv Ov lg0 zl0) -
        G.M.solution (addWithInput X0 (Fm.lin (zArgLg N Cv Ov (Real.log (Θ z₀)) u))) 1 := by
      funext u
      simp only [hF, hf, Bool.false_eq_true, ite_false]
      congr 1
      show G.M.solution _ 1 = G.M.solution _ 1
      congr 1
      rw [hX0, hK]
      simp only [hf, Bool.false_eq_true, ite_false]
      rw [nzKargs_in Fm G.σ Bv Cv Ov _ _ _ _ (Real.log (Θ z₀)) (Υ z₀) u]
      congr 1
      cases G.lowLeft
      · simp only [Bool.false_eq_true, ite_false]
        exact nzKargs_out Fm G.σ Bv Cv Ov _ _ _ _ _ _ _ _
      · simp only [ite_true]
        exact nzKargs_out Fm G.σ Bv Cv Ov _ _ _ _ _ _ _ _
    refine MixData.fderiv_ne_of_partial hΘ hΥ hw0 hwne hFan (dT := -(deriv (fun y =>
      G.M.solution (addWithInput X0 y) 1) (Fm.lin (zArgLg N Cv Ov (Real.log (Θ z₀)) (Υ z₀))) *
      deriv (fun ζ => Fm.lin (Function.update (zArgLg N Cv Ov (Real.log (Θ z₀)) (Υ z₀))
        (Fin.last _) ζ)) (Υ z₀))) ?_ ?_
    · rw [hFu]
      exact hchain.const_sub _
    · exact neg_ne_zero.mpr (mul_ne_zero hTd hlin0)
  · -- input at the left endpoint
    have hFan : AnalyticAt ℝ F (Θ z₀, Υ z₀) := by
      simp only [hF, hf, ite_true]
      have hl : AnalyticAt ℝ (fun v : ℝ × ℝ => Fm.lin (zArgLg N Cv Ov (Real.log v.1) v.2))
          (Θ z₀, Υ z₀) :=
        AnalyticAt.comp (g := Fm.lin) (f := fun v : ℝ × ℝ => zArgLg N Cv Ov (Real.log v.1) v.2)
          (Fm.lin_analytic _ hdR) (zArgLg_analytic hlog analyticAt_snd)
      exact hl.sub hTK
    have hFu : (fun u => F (Θ z₀, u)) = fun u => Fm.lin (zArgLg N Cv Ov (Real.log (Θ z₀)) u) -
        G.M.kernel.transfer (K (Θ z₀, Υ z₀)) := by
      funext u
      simp only [hF, hf, ite_true]
      congr 2
      rw [hK]
      simp only [hf, ite_true]
      cases G.lowLeft
      · simp only [Bool.false_eq_true, ite_false]
        exact nzKargs_out Fm G.σ Bv Cv Ov _ _ _ _ _ _ _ _
      · simp only [ite_true]
        exact nzKargs_out Fm G.σ Bv Cv Ov _ _ _ _ _ _ _ _
    refine MixData.fderiv_ne_of_partial hΘ hΥ hw0 hwne hFan ?_ hlin0
    rw [hFu]
    exact hlind.sub_const _

end NzAddData

end Hilbert16.BoxKernels
