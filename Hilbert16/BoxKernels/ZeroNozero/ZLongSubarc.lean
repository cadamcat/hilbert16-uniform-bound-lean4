import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.BaseLayer.BaseKernel
import Hilbert16.BoxKernels.BaseLayer.BaseRoom
import Hilbert16.BoxKernels.Pending.LiteralChartRegular
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.LongSubarc
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.BoxKernels.ZeroNozero.LogFlow
import Hilbert16.BoxKernels.ZeroNozero.LogPath
import Hilbert16.BoxKernels.ZeroNozero.ZLayerSpec
import Hilbert16.BoxKernels.ZeroNozero.ZLongPres
import Hilbert16.BoxKernels.ZeroNozero.ZLongSys
import Hilbert16.BoxKernels.ZeroNozero.ZMainPath
import Hilbert16.BoxKernels.ZeroNozero.ZShortPres
import Hilbert16.BoxKernels.ZeroNozero.ZShortSubarc
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.GenericSubarc
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Actual subarcs represented by long trimmed letters with zero time exponent

Along every actual path with admitted ends, the oriented logarithmic clock
increases by more than two trim lengths; the times at which it has moved one
trim length from either end split the path into a forward trim, a one-rate
main passage with small base and a backward trim, each transferring the
actual state, so the mismatch vanishes. On the chart direction fixing the
right clock the mismatch moves only through the backward trim, whose
transfer has nonzero derivative in its input state.
Source: 10-terminal.tex:159-178, 764-844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

/-- Trim arguments at actual chart values are the logarithmic-clock passage
parameter over the trim. -/
theorem ztrimRaw_actual {ε : ℝ} (N : TerminalBoxForm P ε)
    (G : ZLongData N.profiles.count N.factor.ordinaryCount)
    (hGρ : G.ρ = N.profiles.clockPower) (p : Space a)
    {τ₁ τ₂ z c : ℝ} (h₁ : 0 < τ₁) (h₂ : Real.log τ₂ = Real.log τ₁ + c) :
    G.trimRaw (N.amplitude p) (fun j => N.profiles.coefficient j p) (N.factor.ordinary p)
      (Real.log τ₁) z c =
      Fin.append (clockPar (N.amplitude p * (Real.log τ₂ - Real.log τ₁))
        (Real.log τ₂ - Real.log τ₁)
        (N.profiles.value p τ₁ 1) (N.factor.ordinary p)) (fun _ : Fin 1 => z) := by
  have hX : (fun j => N.profiles.coefficient j p * Real.exp ((N.profiles.clockPower j : ℝ) *
      Real.log τ₁)) = N.profiles.value p τ₁ 1 := by
    funext j
    rw [profiles_rpow_form]
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_def_of_pos h₁, mul_comm (Real.log τ₁)]
  have hc : Real.log τ₂ - Real.log τ₁ = c := by rw [h₂]; ring
  simp only [ZLongData.trimRaw, hGρ]
  rw [hX, hc]

/-- Kernel arguments at actual chart values are the one-rate layer point of the
main passage between the trimmed clocks. -/
theorem zkargRaw_actual {ε : ℝ} (N : TerminalBoxForm P ε)
    (G : ZLongData N.profiles.count N.factor.ordinaryCount)
    (hGρ : G.ρ = N.profiles.clockPower) (hσ : G.σ * G.σ = 1)
    (p : Space a) (lα lβ zin : ℝ) :
    G.kargRaw (N.amplitude p) (fun j => N.profiles.coefficient j p) (N.factor.ordinary p) lα lβ zin =
      zMainPoint N G.L G.D G.σ p (Real.exp (lα + G.σ * G.Δ)) zin (Real.exp (lβ - G.σ * G.Δ)) := by
  have hrp : ∀ y q : ℝ, Real.rpow (Real.exp y) q = Real.exp (q * y) := by
    intro y q
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp, mul_comm]
  unfold ZLongData.kargRaw zMainPoint
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_)))
  · simp only [Real.log_exp]
    congr 1
    linear_combination (2 * G.Δ) * hσ
  · funext m
    simp only [leftAmp0, hGρ, profiles_rpow_form, hrp]
  · funext m
    simp only [rightAmp0, hGρ, profiles_rpow_form, hrp]
  · simp only [zPar, Real.log_exp]

/-- Compatibility of long letter data with a nozero box with zero time
exponent. -/
structure ZLongFit {ε : ℝ} (N : TerminalBoxForm P ε)
    (G : ZLongData N.profiles.count N.factor.ordinaryCount) : Prop where
  rho : G.ρ = N.profiles.clockPower
  sigma : G.σ * G.σ = 1
  D_pos : 0 < G.D
  Δ_pos : 0 < G.Δ
  Cf : G.C.field = N.factor.field
  Cρ : ∀ j, G.C.ρ j = (N.profiles.clockPower j : ℝ)
  opF : G.opF.value = G.C.transferM
  opB : G.opB.value = G.C.transferM
  Lf : G.L.factor = N.factor.field
  Lκ : G.L.κ = G.D
  Lw : ∀ j, (G.L.weight j : ℝ) = G.D * |(N.profiles.clockPower j : ℝ)|
  rate : ∀ j, (N.profiles.clockPower j : ℝ) ≠ 0

theorem zkargRaw_rate {ε : ℝ} (N : TerminalBoxForm P ε)
    (G : ZLongData N.profiles.count N.factor.ordinaryCount) (B : ℝ) (Cf : Space N.profiles.count)
    (O : Space N.factor.ordinaryCount) (lL lR zin : ℝ) :
    layerRate _ _ _ (G.kargRaw B Cf O lL lR zin) = (G.σ * (lR - lL) - 2 * G.Δ) / G.D := by
  have h := (layerEquiv N.profiles.count N.profiles.count
    (N.factor.ordinaryCount + 2)).apply_symm_apply
    ((G.σ * (lR - lL) - 2 * G.Δ) / G.D,
     fun m => if G.σ * (G.ρ m : ℝ) < 0 then
        Cf m * Real.exp ((G.ρ m : ℝ) * (lL + G.σ * G.Δ)) else 0,
     fun m => if G.σ * (G.ρ m : ℝ) < 0 then 0 else
        Cf m * Real.exp ((G.ρ m : ℝ) * (lR - G.σ * G.Δ)),
     zin, extPar O (B * ((lR - G.σ * G.Δ) - (lL + G.σ * G.Δ))) (G.σ * B))
  exact congrArg (fun w => w.1) h

variable {ε : ℝ} (N : TerminalBoxForm P ε) (hlam : N.clockPower = 0)
  (G : ZLongData N.profiles.count N.factor.ordinaryCount) (hf : ZLongFit N G)

include hlam hf in
/-- The long mismatch vanishes along actual paths with admitted ends. -/
theorem zlong_mismatch_path (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (γ : ℝ → Plane) (α β : ℝ) (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hb : Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β)) ∈ G.longBase L0 i j) :
    G.longMismatch L0 i j (Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β))) = 0 := by
  set p := A.parameter V with hp
  set x := Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β)) with hx
  have hα : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβ : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  have hch := (chartSet_letter_iff L0 N V i j (γ α) (γ β)).mp hb.1.1.1.1
  have hτL := rdClockL_letter L0 N V i (γ α) (γ β) hV (hreg α hα) hch.1
  have hzL := rdStateL_letter L0 N V i (γ α) (γ β) hV (hreg α hα) hch.1
  have hτR := rdClockR_letter L0 N V j (γ α) (γ β) hV (hreg β hβ) hch.2
  have hzR := rdStateR_letter L0 N V j (γ α) (γ β) hV (hreg β hβ) hch.2
  have hBpos : 0 < N.amplitude p := by
    have := N.amplitude_positive _ (hreg α hα)
    rwa [append_castAdd_param] at this
  have hσ0 : G.σ ≠ 0 := by intro h; have := hf.sigma; rw [h] at this; simp at this
  set τf : ℝ → ℝ := fun s => (chartAlong P V γ s).1 with hτf
  set zf : ℝ → ℝ := fun s => (chartAlong P V γ s).2 with hzf
  have hτpos : ∀ s ∈ Icc α β, 0 < τf s := fun s hs => P.positive_clock _ (hreg s hs)
  -- orientation from the kernel admission
  have hgap : G.σ * Real.log (τf α) + 2 * G.Δ < G.σ * Real.log (τf β) := by
    have h1 : G.M.thr < layerRate _ _ _ (G.kargs L0 i j x) := hb.1.2.1
    have h2 : layerRate _ _ _ (G.kargs L0 i j x) =
        (G.σ * (Real.log (τf β) - Real.log (τf α)) - 2 * G.Δ) / G.D := by
      simp only [ZLongData.kargs]
      rw [zkargRaw_rate N G, hτL, hτR]
      rfl
    have h3 := G.M.thr_nonneg
    rw [h2] at h1
    have h4 : 0 < (G.σ * (Real.log (τf β) - Real.log (τf α)) - 2 * G.Δ) / G.D := by linarith
    have h5 := (div_pos_iff_of_pos_right hf.D_pos).mp h4
    linarith
  obtain ⟨hcθ, hmono⟩ := path_log_clock N G.σ hσ0 V hV γ α β hαβ hγ hreg
  obtain ⟨t₁, t₂, ht₁, ht₂, hθ₁, hθ₂, hne₁, hne₁₂, hne₂⟩ :=
    exists_trim_times hαβ hcθ hmono hgap hf.Δ_pos
  -- the trimmed clocks
  have hl₁ : Real.log (τf t₁) = Real.log (τf α) + G.σ * G.Δ := by
    have h' : G.σ * Real.log (τf t₁) = G.σ * Real.log (τf α) + G.Δ := hθ₁
    linear_combination G.σ * h' - (Real.log (τf t₁) - Real.log (τf α)) * hf.sigma
  have hl₂ : Real.log (τf t₂) = Real.log (τf β) + -(G.σ * G.Δ) := by
    have h' : G.σ * Real.log (τf t₂) = G.σ * Real.log (τf β) - G.Δ := hθ₂
    linear_combination G.σ * h' - (Real.log (τf t₂) - Real.log (τf β)) * hf.sigma
  have hτ₁ : τf t₁ = Real.exp (Real.log (τf α) + G.σ * G.Δ) := by
    rw [← hl₁, Real.exp_log (hτpos t₁ ht₁)]
  have hτ₂ : τf t₂ = Real.exp (Real.log (τf β) - G.σ * G.Δ) := by
    rw [← sub_eq_add_neg] at hl₂
    rw [← hl₂, Real.exp_log (hτpos t₂ ht₂)]
  -- forward trim
  have hargsF : G.argsF L0 i x = Fin.append (logAt N V γ α t₁) (fun _ : Fin 1 => zf α) := by
    simp only [hx, ZLongData.argsF, rdB_letter, rdC_letter, rdO_letter]
    rw [hτL, hzL]
    exact ztrimRaw_actual N G hf.rho p (hτpos α hα) hl₁
  have hinF : (logAt N V γ α t₁, zf α) ∈ G.C.flow.inputs := by
    have h := hb.1.1.2.1.2
    simp only [LogFlowData.inputsM, mem_setOf_eq] at h
    rw [hargsF, blk1_append, blk2_append] at h
    exact h
  have htrF := box_log_transfer N hlam G.C hf.Cf hf.Cρ V hV γ α β hγ hreg hα ht₁ hne₁ hinF
  have hzin : G.opF.value (G.argsF L0 i x) = zf t₁ := by
    rw [hf.opF, hargsF]
    simp only [LogFlowData.transferM, blk1_append, blk2_append]
    exact htrF
  -- backward trim
  have hargsB : G.argsB L0 j x = Fin.append (logAt N V γ β t₂) (fun _ : Fin 1 => zf β) := by
    simp only [hx, ZLongData.argsB, rdB_letter, rdC_letter, rdO_letter]
    rw [hτR, hzR]
    exact ztrimRaw_actual N G hf.rho p (hτpos β hβ) hl₂
  have hinB : (logAt N V γ β t₂, zf β) ∈ G.C.flow.inputs := by
    have h := hb.1.1.2.2.2
    simp only [LogFlowData.inputsM, mem_setOf_eq] at h
    rw [hargsB, blk1_append, blk2_append] at h
    exact h
  have htrB := box_log_transfer N hlam G.C hf.Cf hf.Cρ V hV γ α β hγ hreg hβ ht₂ hne₂ hinB
  have hout : G.longOutput L0 j x = zf t₂ := by
    simp only [ZLongData.longOutput]
    rw [hf.opB, hargsB]
    simp only [LogFlowData.transferM, blk1_append, blk2_append]
    exact htrB
  -- main passage
  have hkargs : G.kargs L0 i j x = zMainPoint N G.L G.D G.σ p (τf t₁) (zf t₁) (τf t₂) := by
    simp only [hx, ZLongData.kargs, rdB_letter, rdC_letter, rdO_letter]
    rw [hzin, hτL, hτR, hτ₁, hτ₂]
    exact zkargRaw_actual N G hf.rho hf.sigma p _ _ _
  have hdom : zMainPoint N G.L G.D G.σ p (τf t₁) (zf t₁) (τf t₂) ∈ G.M.domain := by
    rw [← hkargs]; exact hb.1.2
  have hmain := box_zmain_transfer N hlam G.L G.D G.σ hf.D_pos hf.sigma hf.Lf hf.Lκ hf.Lw hf.rate
    G.M V hV γ α β hγ hreg ht₁ ht₂ hne₁₂ hdom
  simp only [ZLongData.longMismatch]
  rw [hout, hkargs, BaseRoom.kernel_transfer, hmain]
  exact sub_self _

include hlam hf in
/-- An actual subarc with admitted ends is represented by the long letter. -/
theorem zlong_terminal_subarc (hthr : 0 < G.M.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.L.spec (G.M.certificate hthr)))
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (start finish : ℝ) (h : ScalarSubarc P V curve start finish)
    (hb : Fin.append (letterParam L0 N V) (endpointPair (curve start) (curve finish)) ∈
      G.longBase L0 i j) :
    Nonempty (TerminalSubarc (zLongLetter L0 i j N G hthr lib) V curve start finish) := by
  refine terminal_subarc_of_vanishing P _ V curve start finish h hb ?_ ?_
  · intro γ α β hαβ hγ hreg hb'
    exact zlong_mismatch_path L0 i j N hlam G hf V hV γ α β hαβ hγ hreg hb'
  · set eL := curve start with heL
    set z₀ := curve finish with hz₀
    have hfin : Fin.append (A.parameter V) (planeCoordinates z₀) ∈ P.region :=
      h.admissible finish (right_mem_Icc.mpr h.ordered.le)
    have hch := (chartSet_letter_iff L0 N V i j eL z₀).mp hb.1.1.1.1
    obtain ⟨dΘ, dΥ, hΘ, hΥ, w, hw0, hwne⟩ := literal_chart_regular L0 V hV j z₀ hfin hch.2
    set Θ : Plane → ℝ := fun z => L0.slot j (L0.clockSlot j)
      (Fin.append (L0.param V) (planeCoordinates z)) with hΘdef
    set Υ : Plane → ℝ := fun z => L0.slot j (L0.stateSlot j)
      (Fin.append (L0.param V) (planeCoordinates z)) with hΥdef
    set xl := Fin.append (letterParam L0 N V) (endpointPair eL z₀) with hxl
    set Bv := rdB L0 N.profiles.count N.factor.ordinaryCount xl with hBv
    set Cv := rdC L0 N.profiles.count N.factor.ordinaryCount xl with hCv
    set Ov := rdO L0 N.profiles.count N.factor.ordinaryCount xl with hOv
    set lL := Real.log (rdClockL L0 N.profiles.count N.factor.ordinaryCount i xl) with hlL
    set zin := G.opF.value (G.argsF L0 i xl) with hzin
    set F : ℝ × ℝ → ℝ := fun v => G.opB.value (G.trimRaw Bv Cv Ov (Real.log v.1) v.2 G.cB) -
      G.M.kernel.transfer (G.kargRaw Bv Cv Ov lL (Real.log v.1) zin) with hF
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
          (Fin.append (letterParam L0 N V) (endpointPair eL z)) =
            rdStateL L0 N.profiles.count N.factor.ordinaryCount i xl ∧
        rdClockR L0 N.profiles.count N.factor.ordinaryCount j
          (Fin.append (letterParam L0 N V) (endpointPair eL z)) = Θ z ∧
        rdStateR L0 N.profiles.count N.factor.ordinaryCount j
          (Fin.append (letterParam L0 N V) (endpointPair eL z)) = Υ z := by
      intro z
      refine ⟨by simp [hBv, hxl], by simp [hCv, hxl], by simp [hOv, hxl], ?_, ?_, ?_, ?_⟩
      · simp only [rdClockL, tgBI, hxl, chL_letter]
      · simp only [rdStateL, tgBI, hxl, chL_letter]
      · simp only [rdClockR, tgBJ, chR_letter, hΘdef]; rfl
      · simp only [rdStateR, tgBJ, chR_letter, hΥdef]; rfl
    have hfun : (fun z => (zLongLetter L0 i j N G hthr lib).presentation.physicalMismatch
        (Fin.append ((zLongLetter L0 i j N G hthr lib).parameter V) (endpointPair eL z))) =
        fun z => F (Θ z, Υ z) := by
      funext z
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hconst z
      show G.longMismatch L0 i j (Fin.append (letterParam L0 N V) (endpointPair eL z)) = _
      have hzF : G.argsF L0 i (Fin.append (letterParam L0 N V) (endpointPair eL z)) =
          G.argsF L0 i xl := by
        simp only [ZLongData.argsF, h1, h2, h3, h4, h5]
        rfl
      simp only [ZLongData.longMismatch, ZLongData.longOutput, ZLongData.argsB, ZLongData.kargs,
        hF, h1, h2, h3, h6, h7, hzF]
      rw [h4]
    -- analyticity of `F` at the actual right values
    have hτR : 0 < Θ z₀ := by
      have := hb.1.1.1.2.2
      rw [(hconst z₀).2.2.2.2.2.1] at this
      exact this
    have hargsB_eq : G.argsB L0 j xl = G.trimRaw Bv Cv Ov (Real.log (Θ z₀)) (Υ z₀) G.cB := by
      simp only [ZLongData.argsB]
      rw [(hconst z₀).2.2.2.2.2.1, (hconst z₀).2.2.2.2.2.2]
    have hkargs_eq : G.kargs L0 i j xl = G.kargRaw Bv Cv Ov lL (Real.log (Θ z₀)) zin := by
      simp only [ZLongData.kargs]
      rw [(hconst z₀).2.2.2.2.2.1]
    have hpair : AnalyticAt ℝ (fun v : ℝ × ℝ => G.trimRaw Bv Cv Ov (Real.log v.1) v.2 G.cB)
        (Θ z₀, Υ z₀) :=
      G.trimRaw_analytic (l := fun v : ℝ × ℝ => Real.log v.1) (z := fun v : ℝ × ℝ => v.2) G.cB
        analyticAt_const (fun _ => analyticAt_const) (fun _ => analyticAt_const)
        (AnalyticAt.comp (g := Real.log) (f := fun v : ℝ × ℝ => v.1) (analyticAt_log hτR)
          analyticAt_fst) analyticAt_snd
    have hkpair : AnalyticAt ℝ (fun v : ℝ × ℝ => G.kargRaw Bv Cv Ov lL (Real.log v.1) zin)
        (Θ z₀, Υ z₀) :=
      G.kargRaw_analytic (lR := fun v : ℝ × ℝ => Real.log v.1) analyticAt_const
        (fun _ => analyticAt_const) (fun _ => analyticAt_const) analyticAt_const
        (AnalyticAt.comp (g := Real.log) (f := fun v : ℝ × ℝ => v.1) (analyticAt_log hτR)
          analyticAt_fst) analyticAt_const
    have hballB : G.trimRaw Bv Cv Ov (Real.log (Θ z₀)) (Υ z₀) G.cB ∈
        ball G.opB.center (2 * G.opB.radius) := by
      rw [← hargsB_eq]
      exact ball_subset_ball (by linarith [G.opB.radius_positive]) hb.1.1.2.2.1
    have hdomK : G.kargRaw Bv Cv Ov lL (Real.log (Θ z₀)) zin ∈ G.M.domain := by
      rw [← hkargs_eq]; exact hb.1.2
    have hBin := hb.1.1.2.2.2
    have hBrev := hb.2
    rw [hargsB_eq] at hBin
    simp only [ZLongData.revB, mem_setOf_eq] at hBrev
    rw [hargsB_eq, hf.opB] at hBrev
    clear_value F zin lL Ov Cv Bv
    have hballB' : (fun v : ℝ × ℝ => G.trimRaw Bv Cv Ov (Real.log v.1) v.2 G.cB) (Θ z₀, Υ z₀) ∈
        ball G.opB.center (2 * G.opB.radius) := by
      simp only
      exact hballB
    have hdomK' : (fun v : ℝ × ℝ => G.kargRaw Bv Cv Ov lL (Real.log v.1) zin) (Θ z₀, Υ z₀) ∈
        G.M.kernel.domain := by
      simp only [BaseRoom.kernel_domain]
      exact hdomK
    have hFan : AnalyticAt ℝ F (Θ z₀, Υ z₀) := by
      have h1 := AnalyticAt.comp (g := G.opB.value)
        (f := fun v : ℝ × ℝ => G.trimRaw Bv Cv Ov (Real.log v.1) v.2 G.cB)
        (G.opB.analytic _ hballB') hpair
      have h2 := AnalyticAt.comp (g := G.M.kernel.transfer)
        (f := fun v : ℝ × ℝ => G.kargRaw Bv Cv Ov lL (Real.log v.1) zin)
        (G.M.kernel.transfer_analytic _ hdomK') hkpair
      rw [hF]
      exact h1.sub h2
    -- the state derivative of `F` is the backward trim derivative
    set p₀ : ClockPar N.profiles.count N.factor.ordinaryCount :=
      blk1 _ 1 (G.trimRaw Bv Cv Ov (Real.log (Θ z₀)) (Υ z₀) G.cB) with hp₀
    have hp₀u : ∀ u : ℝ, blk1 _ 1 (G.trimRaw Bv Cv Ov (Real.log (Θ z₀)) u G.cB) = p₀ := by
      intro u; simp only [hp₀, ZLongData.trimRaw, blk1_append]
    have hFu : (fun u => F (Θ z₀, u)) = fun u => G.C.transfer p₀ u -
        G.M.kernel.transfer (G.kargRaw Bv Cv Ov lL (Real.log (Θ z₀)) zin) := by
      funext u
      simp only [hF, hf.opB, LogFlowData.transferM]
      rw [hp₀u u]
      simp [ZLongData.trimRaw]
    have hin : (p₀, Υ z₀) ∈ G.C.flow.inputs := by
      have h := hBin
      simp only [LogFlowData.inputsM, mem_setOf_eq] at h
      convert h using 2
      simp [ZLongData.trimRaw]
    have hrevin : (G.C.rev p₀, G.C.transfer p₀ (Υ z₀)) ∈ G.C.flow.inputs := by
      have h := hBrev
      simp only [LogFlowData.transferM] at h
      have e : blk2 _ 1 (G.trimRaw Bv Cv Ov (Real.log (Θ z₀)) (Υ z₀) G.cB) 0 = Υ z₀ := by
        simp [ZLongData.trimRaw]
      rw [e] at h
      exact h
    obtain ⟨dT, hdT, hdT0⟩ := G.C.transfer_hasDerivAt_ne hin hrevin
    have hDF := hFan.differentiableAt.hasFDerivAt
    set DF := fderiv ℝ F (Θ z₀, Υ z₀) with hDFdef
    have hline : HasDerivAt (fun u => F (Θ z₀, u)) (DF ((0 : ℝ), (1 : ℝ))) (Υ z₀) := by
      have hl : HasDerivAt (fun u : ℝ => (Θ z₀, u)) ((0 : ℝ), (1 : ℝ)) (Υ z₀) :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      exact hDF.comp_hasDerivAt (Υ z₀) hl
    have hline' : HasDerivAt (fun u => F (Θ z₀, u)) dT (Υ z₀) := by
      rw [hFu]; exact hdT.sub_const _
    have hDF01 : DF ((0 : ℝ), (1 : ℝ)) = dT := hline.unique hline'
    have hcomp : HasFDerivAt (fun z => F (Θ z, Υ z)) (DF.comp (dΘ.prod dΥ)) z₀ :=
      HasFDerivAt.comp (g := F) (f := fun z => (Θ z, Υ z)) z₀ hDF (hΘ.prodMk hΥ)
    rw [hfun, hcomp.fderiv]
    intro h0
    have hval := congrArg (fun Lm : Plane →L[ℝ] ℝ => Lm w) h0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hw0,
      ContinuousLinearMap.zero_apply] at hval
    have hsm : ((0 : ℝ), dΥ w) = dΥ w • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [hsm, map_smul, hDF01, smul_eq_mul] at hval
    exact mul_ne_zero hwne hdT0 hval

#print axioms zlong_terminal_subarc

end Hilbert16.BoxKernels
