import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.Pending.LiteralChartRegular
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.PowerNozero.ShortSubarc
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.BoxKernels.ZeroNozero.LogFlow
import Hilbert16.BoxKernels.ZeroNozero.LogPath
import Hilbert16.BoxKernels.ZeroNozero.ZShortPres
import Hilbert16.BoxKernels.ZeroNozero.ZShortSys
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.GenericSubarc
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Actual subarcs represented by short logarithmic-clock letters

Along every actual path with admitted ends, the short logarithmic-clock
passage transfers the actual left state to the actual right state, so the
mismatch vanishes. The mismatch depends on the proposed right endpoint only
through the right state and the right clock; on the chart direction fixing
the clock its derivative is the nonzero state derivative.
Source: 10-terminal.tex:159-178, 764-844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

/-- Short arguments at actual chart values are the logarithmic-clock passage
parameter and the left state. -/
theorem logArgsT_actual {ε : ℝ} (N : TerminalBoxForm P ε) (p : Space a)
    {τ₁ τ₂ z₁ : ℝ} (h₁ : 0 < τ₁) :
    logArgsT N.profiles.clockPower (N.amplitude p)
      (fun j => N.profiles.coefficient j p) (N.factor.ordinary p) (Real.log τ₁) z₁ (Real.log τ₂) =
      Fin.append (clockPar (N.amplitude p * (Real.log τ₂ - Real.log τ₁))
        (Real.log τ₂ - Real.log τ₁)
        (N.profiles.value p τ₁ 1) (N.factor.ordinary p)) (fun _ : Fin 1 => z₁) := by
  have hX : (fun j => N.profiles.coefficient j p *
      Real.exp ((N.profiles.clockPower j : ℝ) * Real.log τ₁)) = N.profiles.value p τ₁ 1 := by
    funext j
    rw [profiles_rpow_form]
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_def_of_pos h₁, mul_comm (Real.log τ₁)]
  simp only [logArgsT]
  rw [hX]

variable {ε : ℝ} (N : TerminalBoxForm P ε) (hlam : N.clockPower = 0)
  (C : LogFlowData N.profiles.count N.factor.ordinaryCount)
  (hCf : C.field = N.factor.field) (hCρ : ∀ j, C.ρ j = (N.profiles.clockPower j : ℝ))
  (op : BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1))
  (hop : op.value = C.transferM)

include hlam hCf hCρ hop in
/-- The short mismatch vanishes along actual paths with admitted ends. -/
theorem zshort_mismatch_path (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (γ : ℝ → Plane) (α β : ℝ) (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hb : Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β)) ∈
      zShortBase L0 i j N.profiles.clockPower C op) :
    zShortMismatch L0 i j N.profiles.clockPower op
      (Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β))) = 0 := by
  set p := A.parameter V with hp
  have hα : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβ : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  have hch := (chartSet_letter_iff L0 N V i j (γ α) (γ β)).mp hb.1.1
  have hR := rdStateR_letter L0 N V j (γ α) (γ β) hV (hreg β hβ) hch.2
  have hτL := rdClockL_letter L0 N V i (γ α) (γ β) hV (hreg α hα) hch.1
  have hzL := rdStateL_letter L0 N V i (γ α) (γ β) hV (hreg α hα) hch.1
  have hτR := rdClockR_letter L0 N V j (γ α) (γ β) hV (hreg β hβ) hch.2
  have hτpos : 0 < (chartAlong P V γ α).1 := P.positive_clock _ (hreg α hα)
  have hargs : zShortArgs L0 i j N.profiles.clockPower
      (Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β))) =
      Fin.append (logAt N V γ α β) (fun _ : Fin 1 => (chartAlong P V γ α).2) := by
    simp only [zShortArgs, rdB_letter, rdC_letter, rdO_letter]
    rw [hτL, hzL, hτR]
    exact logArgsT_actual N p hτpos
  have hin : (logAt N V γ α β, (chartAlong P V γ α).2) ∈ C.flow.inputs := by
    have h := hb.2.2
    simp only [LogFlowData.inputsM, mem_setOf_eq] at h
    rw [hargs, blk1_append, blk2_append] at h
    exact h
  have htr := box_log_transfer N hlam C hCf hCρ V hV γ α β hγ hreg hα hβ hαβ.ne hin
  simp only [zShortMismatch]
  rw [hargs, hop, hR]
  simp only [LogFlowData.transferM, blk1_append, blk2_append]
  rw [htr]
  exact sub_self _

include hlam hCf hCρ hop in
/-- An actual subarc with admitted ends is represented by the short letter. -/
theorem zshort_terminal_subarc (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (start finish : ℝ) (h : ScalarSubarc P V curve start finish)
    (hb : Fin.append (letterParam L0 N V) (endpointPair (curve start) (curve finish)) ∈
      zShortBase L0 i j N.profiles.clockPower C op) :
    Nonempty (TerminalSubarc (zShortLetter L0 i j N C op) V curve start finish) := by
  refine terminal_subarc_of_vanishing P _ V curve start finish h hb ?_ ?_
  · intro γ α β hαβ hγ hreg hb'
    exact zshort_mismatch_path L0 i j N hlam C hCf hCρ op hop V hV γ α β hαβ hγ hreg hb'
  · -- transverse regularity in the proposed right endpoint
    set eL := curve start with heL
    set z₀ := curve finish with hz₀
    have hfin : Fin.append (A.parameter V) (planeCoordinates z₀) ∈ P.region :=
      h.admissible finish (right_mem_Icc.mpr h.ordered.le)
    have hch := (chartSet_letter_iff L0 N V i j eL z₀).mp hb.1.1
    obtain ⟨dΘ, dΥ, hΘ, hΥ, w, hw0, hwne⟩ :=
      literal_chart_regular L0 V hV j z₀ hfin hch.2
    set Θ : Plane → ℝ := fun z => L0.slot j (L0.clockSlot j)
      (Fin.append (L0.param V) (planeCoordinates z)) with hΘdef
    set Υ : Plane → ℝ := fun z => L0.slot j (L0.stateSlot j)
      (Fin.append (L0.param V) (planeCoordinates z)) with hΥdef
    set xl := Fin.append (letterParam L0 N V) (endpointPair eL z₀) with hxl
    set g : ℝ → ℝ := fun t => op.value (logArgsT N.profiles.clockPower
      (rdB L0 _ _ xl) (rdC L0 _ _ xl) (rdO L0 _ _ xl) (Real.log (rdClockL L0 _ _ i xl))
      (rdStateL L0 _ _ i xl) (Real.log t)) with hg
    have hconstL : ∀ z : Plane,
        rdClockL L0 N.profiles.count N.factor.ordinaryCount i
          (Fin.append (letterParam L0 N V) (endpointPair eL z)) = rdClockL L0 _ _ i xl ∧
        rdStateL L0 N.profiles.count N.factor.ordinaryCount i
          (Fin.append (letterParam L0 N V) (endpointPair eL z)) = rdStateL L0 _ _ i xl := by
      intro z
      constructor <;> simp only [rdClockL, rdStateL, tgBI, hxl, chL_letter]
    have hR : ∀ z : Plane,
        rdClockR L0 N.profiles.count N.factor.ordinaryCount j
          (Fin.append (letterParam L0 N V) (endpointPair eL z)) = Θ z ∧
        rdStateR L0 N.profiles.count N.factor.ordinaryCount j
          (Fin.append (letterParam L0 N V) (endpointPair eL z)) = Υ z := by
      intro z
      constructor <;> simp only [rdClockR, rdStateR, tgBJ, chR_letter, hΘdef, hΥdef] <;> rfl
    have hfun : (fun z => (zShortLetter L0 i j N C op).presentation.physicalMismatch
        (Fin.append ((zShortLetter L0 i j N C op).parameter V) (endpointPair eL z))) =
        fun z => Υ z - g (Θ z) := by
      funext z
      show zShortMismatch L0 i j N.profiles.clockPower op
        (Fin.append (letterParam L0 N V) (endpointPair eL z)) = _
      simp only [zShortMismatch, zShortArgs]
      rw [(hR z).1, (hR z).2, (hconstL z).1, (hconstL z).2]
      have e1 : rdB L0 N.profiles.count N.factor.ordinaryCount
          (Fin.append (letterParam L0 N V) (endpointPair eL z)) = rdB L0 _ _ xl := by
        simp [hxl]
      have e2 : rdC L0 N.profiles.count N.factor.ordinaryCount
          (Fin.append (letterParam L0 N V) (endpointPair eL z)) = rdC L0 _ _ xl := by
        simp [hxl]
      have e3 : rdO L0 N.profiles.count N.factor.ordinaryCount
          (Fin.append (letterParam L0 N V) (endpointPair eL z)) = rdO L0 _ _ xl := by
        simp [hxl]
      rw [e1, e2, e3]
    have hτR : 0 < Θ z₀ := by
      have := hb.1.2.2
      rw [(hR z₀).1] at this
      exact this
    have hg_d : DifferentiableAt ℝ g (Θ z₀) := by
      have hball : zShortArgs L0 i j N.profiles.clockPower xl ∈
          ball op.center (2 * op.radius) :=
        ball_subset_ball (by linarith [op.radius_positive]) hb.2.1
      have hargs_eq : zShortArgs L0 i j N.profiles.clockPower xl =
          logArgsT N.profiles.clockPower (rdB L0 _ _ xl) (rdC L0 _ _ xl)
            (rdO L0 _ _ xl) (Real.log (rdClockL L0 _ _ i xl)) (rdStateL L0 _ _ i xl)
            (Real.log (Θ z₀)) := by
        simp only [zShortArgs]
        rw [(hR z₀).1]
      rw [hargs_eq] at hball
      have han := logArgsT_analytic (X := ℝ) N.profiles.clockPower
        (B := fun _ => rdB L0 _ _ xl) (Cf := fun _ => rdC L0 _ _ xl) (O := fun _ => rdO L0 _ _ xl)
        (ℓL := fun _ => Real.log (rdClockL L0 _ _ i xl)) (zL := fun _ => rdStateL L0 _ _ i xl)
        (ℓR := fun t => Real.log t) (x := Θ z₀) analyticAt_const (fun _ => analyticAt_const)
        (fun _ => analyticAt_const) analyticAt_const analyticAt_const
        (log_analyticAt_of_pos analyticAt_id hτR)
      exact (AnalyticAt.comp (g := op.value) (f := fun t => logArgsT N.profiles.clockPower
        (rdB L0 _ _ xl) (rdC L0 _ _ xl) (rdO L0 _ _ xl) (Real.log (rdClockL L0 _ _ i xl))
        (rdStateL L0 _ _ i xl) (Real.log t)) (op.analytic _ hball) han).differentiableAt
    have hd : HasFDerivAt (fun z => Υ z - g (Θ z)) (dΥ - deriv g (Θ z₀) • dΘ) z₀ :=
      hΥ.sub (hg_d.hasDerivAt.comp_hasFDerivAt z₀ hΘ)
    rw [hfun, hd.fderiv]
    intro h0
    have hval := congrArg (fun Lm : Plane →L[ℝ] ℝ => Lm w) h0
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, hw0, smul_zero,
      sub_zero, ContinuousLinearMap.zero_apply] at hval
    exact hwne hval

#print axioms zshort_terminal_subarc

end Hilbert16.BoxKernels
