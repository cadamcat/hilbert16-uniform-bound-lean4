import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.Pending.LiteralChartRegular
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.ClockPath
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.LongPres
import Hilbert16.BoxKernels.PowerNozero.LongSys
import Hilbert16.BoxKernels.PowerNozero.MainPath
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.PowerNozero.ShortSubarc
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.GenericSubarc
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# Actual subarcs represented by long trimmed one-rate letters

Along every actual path with admitted ends, the oriented logarithmic clock
increases by more than two trim lengths; the times at which it has moved one
trim length from either end split the path into a forward trim, a one-rate
main passage and a backward trim, each transferring the actual state, so the
mismatch vanishes. On the chart direction fixing the right clock the
mismatch moves only through the backward trim, whose transfer has nonzero
derivative in its input state.
Source: 10-terminal.tex:179-194, 764-844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

/-- Trim arguments at actual chart values are the power-clock passage
parameter over the trim. -/
theorem trimRaw_actual {ε : ℝ} (N : TerminalBoxForm P ε)
    (G : LongData N.profiles.count N.factor.ordinaryCount)
    (hGl : G.lam = N.clockPower) (hGρ : G.ρ = N.profiles.clockPower) (p : Space a)
    (hB : 0 < N.amplitude p) {τ₁ τ₂ z s : ℝ} (h₁ : 0 < τ₁) (h₂ : Real.log τ₂ = Real.log τ₁ + s) (h₂pos : 0 < τ₂) :
    G.trimRaw (N.amplitude p) (fun j => N.profiles.coefficient j p) (N.factor.ordinary p)
      (Real.log τ₁) z (Real.exp ((N.clockPower : ℝ) * s)) =
      Fin.append (clockPar (N.amplitude p * Real.rpow τ₂ (N.clockPower : ℝ) -
          N.amplitude p * Real.rpow τ₁ (N.clockPower : ℝ))
        (N.amplitude p * Real.rpow τ₂ (N.clockPower : ℝ) /
          (N.amplitude p * Real.rpow τ₁ (N.clockPower : ℝ)))
        (N.profiles.value p τ₁ 1) (N.factor.ordinary p)) (fun _ : Fin 1 => z) := by
  have hp : ∀ x : ℝ, 0 < x → ∀ q : ℝ, Real.rpow x q = Real.exp (q * Real.log x) := by
    intro x hx q
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hx, mul_comm]
  have hX : (fun j => N.profiles.coefficient j p * Real.exp ((N.profiles.clockPower j : ℝ) *
      Real.log τ₁)) = N.profiles.value p τ₁ 1 := by
    funext j
    simp only [ScalarProfiles.value]
    rw [hp τ₁ h₁, Real.rpow_eq_pow, Real.one_rpow, mul_one]
  simp only [LongData.trimRaw, hGl, hGρ]
  rw [hX, hp τ₂ h₂pos, hp τ₁ h₁, h₂]
  congr 2
  · rw [mul_add, Real.exp_add]; ring
  · rw [mul_add, Real.exp_add]
    have : Real.exp ((N.clockPower : ℝ) * Real.log τ₁) ≠ 0 := (Real.exp_pos _).ne'
    have hB0 : N.amplitude p ≠ 0 := hB.ne'
    field_simp

/-- Kernel arguments at actual chart values are the one-rate layer point of the
main passage between the trimmed clocks. -/
theorem kargRaw_actual {ε : ℝ} (N : TerminalBoxForm P ε)
    (G : LongData N.profiles.count N.factor.ordinaryCount)
    (hGl : G.lam = N.clockPower) (hGρ : G.ρ = N.profiles.clockPower) (hσ : G.σ * G.σ = 1)
    (p : Space a) (lα lβ zin : ℝ) :
    G.kargRaw (N.amplitude p) (fun j => N.profiles.coefficient j p) (N.factor.ordinary p) lα lβ zin =
      mainPoint N G.L G.D G.σ p (Real.exp (lα + G.σ * G.Δ)) zin (Real.exp (lβ - G.σ * G.Δ)) := by
  have hrp : ∀ y q : ℝ, Real.rpow (Real.exp y) q = Real.exp (q * y) := by
    intro y q
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp, mul_comm]
  unfold LongData.kargRaw mainPoint
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl)))
  · simp only [Real.log_exp]
    congr 1
    linear_combination (2 * G.Δ) * hσ
  · funext m
    simp only [leftAmp, monoAt, monoCoef]
    rw [hrp, ← monoRateQ_cast N m, hGl, hGρ]
  · funext m
    simp only [rightAmp, monoAt, monoCoef]
    rw [hrp, ← monoRateQ_cast N m, hGl, hGρ]

/-- Times at which a strictly monotone clock has moved one trim length from
either end. -/
theorem exists_trim_times {θ : ℝ → ℝ} {α β Δ : ℝ} (hαβ : α < β)
    (hc : ContinuousOn θ (Icc α β)) (hmono : StrictMonoOn θ (Icc α β) ∨ StrictAntiOn θ (Icc α β))
    (hgap : θ α + 2 * Δ < θ β) (hΔ : 0 < Δ) :
    ∃ t₁ t₂, t₁ ∈ Icc α β ∧ t₂ ∈ Icc α β ∧ θ t₁ = θ α + Δ ∧ θ t₂ = θ β - Δ ∧
      α ≠ t₁ ∧ t₁ ≠ t₂ ∧ β ≠ t₂ := by
  have hivt := intermediate_value_Icc hαβ.le hc
  obtain ⟨t₁, ht₁, h₁⟩ := hivt (show θ α + Δ ∈ Icc (θ α) (θ β) from ⟨by linarith, by linarith⟩)
  obtain ⟨t₂, ht₂, h₂⟩ := hivt (show θ β - Δ ∈ Icc (θ α) (θ β) from ⟨by linarith, by linarith⟩)
  refine ⟨t₁, t₂, ht₁, ht₂, h₁, h₂, ?_, ?_, ?_⟩
  · rintro rfl; linarith
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- The oriented logarithmic clock of an actual path is strictly monotone and
continuous. -/
theorem path_log_clock {ε : ℝ} (N : TerminalBoxForm P ε) (σ : ℝ) (hσ : σ ≠ 0)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (γ : ℝ → Plane) (α β : ℝ) (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region) :
    ContinuousOn (fun s => σ * Real.log (chartAlong P V γ s).1) (Icc α β) ∧
    (StrictMonoOn (fun s => σ * Real.log (chartAlong P V γ s).1) (Icc α β) ∨
      StrictAntiOn (fun s => σ * Real.log (chartAlong P V γ s).1) (Icc α β)) := by
  have hd : ∀ s ∈ Icc α β, HasDerivAt (fun s => σ * Real.log (chartAlong P V γ s).1)
      (σ * (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (γ s))) /
        (chartAlong P V γ s).1)) s ∧
      σ * (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (γ s))) /
        (chartAlong P V γ s).1) ≠ 0 := by
    intro s hs
    obtain ⟨hτd, hcv, -⟩ := box_chart_dynamics N V hV γ s (hγ s hs) (hreg s hs)
    have hτ : 0 < (chartAlong P V γ s).1 := P.positive_clock _ (hreg s hs)
    exact ⟨(hτd.log hτ.ne').const_mul σ, mul_ne_zero hσ (div_ne_zero hcv hτ.ne')⟩
  refine ⟨fun s hs => (hd s hs).1.continuousAt.continuousWithinAt, ?_⟩
  obtain ⟨_, hmono, _, _⟩ := clock_reparam_Icc (v := fun _ => (0 : ℝ)) (G := fun _ => 0) hαβ
    (fun s hs => (hd s hs).1) (fun s hs => (hd s hs).2)
    (fun s _ => by simpa using hasDerivAt_const s (0 : ℝ))
  exact hmono

/-- Compatibility of long letter data with a nozero box. -/
structure LongFit {ε : ℝ} (N : TerminalBoxForm P ε)
    (G : LongData N.profiles.count N.factor.ordinaryCount) : Prop where
  lam : G.lam = N.clockPower
  rho : G.ρ = N.profiles.clockPower
  sigma : G.σ * G.σ = 1
  D_pos : 0 < G.D
  Δ_pos : 0 < G.Δ
  Cf : G.C.field = N.factor.field
  Cl : G.C.lam = N.clockPower
  Cμ : ∀ j, G.C.μ j = (N.profiles.clockPower j : ℝ) / N.clockPower
  opF : G.opF.value = G.C.transferM
  opB : G.opB.value = G.C.transferM
  Lf : G.L.factor = N.factor.field
  Lκ : G.L.κ = G.D * G.σ
  Lw : ∀ i, (G.L.weight i : ℝ) = G.D * |monoRate N i|
  rate : ∀ i, monoRate N i ≠ 0

theorem cF_eq {ε : ℝ} {N : TerminalBoxForm P ε}
    {G : LongData N.profiles.count N.factor.ordinaryCount} (hf : LongFit N G) :
    G.cF = Real.exp ((N.clockPower : ℝ) * (G.σ * G.Δ)) := by
  simp only [LongData.cF, hf.lam]; ring_nf

theorem cB_eq {ε : ℝ} {N : TerminalBoxForm P ε}
    {G : LongData N.profiles.count N.factor.ordinaryCount} (hf : LongFit N G) :
    G.cB = Real.exp ((N.clockPower : ℝ) * (-(G.σ * G.Δ))) := by
  simp only [LongData.cB, hf.lam]; ring_nf

theorem kargRaw_rate {ε : ℝ} (N : TerminalBoxForm P ε)
    (G : LongData N.profiles.count N.factor.ordinaryCount) (B : ℝ) (Cf : Space N.profiles.count)
    (O : Space N.factor.ordinaryCount) (lL lR zin : ℝ) :
    layerRate _ _ _ (G.kargRaw B Cf O lL lR zin) = (G.σ * (lR - lL) - 2 * G.Δ) / G.D := by
  have h := (layerEquiv (N.profiles.count + 1) (N.profiles.count + 1)
    N.factor.ordinaryCount).apply_symm_apply
    ((G.σ * (lR - lL) - 2 * G.Δ) / G.D,
     fun m => if G.σ * (monoRateQ G.lam G.ρ m : ℝ) < 0 then
        (Fin.cons B Cf : Space (N.profiles.count + 1)) m *
          Real.exp ((monoRateQ G.lam G.ρ m : ℝ) * (lL + G.σ * G.Δ)) else 0,
     fun m => if G.σ * (monoRateQ G.lam G.ρ m : ℝ) < 0 then 0 else
        (Fin.cons B Cf : Space (N.profiles.count + 1)) m *
          Real.exp ((monoRateQ G.lam G.ρ m : ℝ) * (lR - G.σ * G.Δ)),
     zin, O)
  exact congrArg (fun w => w.1) h

variable {ε : ℝ} (N : TerminalBoxForm P ε) (hlam : N.clockPower ≠ 0)
  (G : LongData N.profiles.count N.factor.ordinaryCount) (hf : LongFit N G)

include hlam hf in
/-- The long mismatch vanishes along actual paths with admitted ends. -/
theorem long_mismatch_path (V : PolynomialVectorField) (hV : V.DegreeLE d)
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
      simp only [LongData.kargs]
      rw [kargRaw_rate N G, hτL, hτR]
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
  have hargsF : G.argsF L0 i x = Fin.append (clockAt N V γ α t₁) (fun _ : Fin 1 => zf α) := by
    simp only [hx, LongData.argsF, rdB_letter, rdC_letter, rdO_letter]
    rw [hτL, hzL, cF_eq hf]
    exact trimRaw_actual N G hf.lam hf.rho p hBpos (hτpos α hα) hl₁ (hτpos t₁ ht₁)
  have hinF : (clockAt N V γ α t₁, zf α) ∈ G.C.flow.inputs := by
    have h := hb.1.1.2.1.2
    simp only [ClockFlowData.inputsM, mem_setOf_eq] at h
    rw [hargsF, blk1_append, blk2_append] at h
    exact h
  have htrF := box_clock_transfer N hlam G.C hf.Cf hf.Cl hf.Cμ V hV γ α β hγ hreg hα ht₁ hne₁ hinF
  have hzin : G.opF.value (G.argsF L0 i x) = zf t₁ := by
    rw [hf.opF, hargsF]
    simp only [ClockFlowData.transferM, blk1_append, blk2_append]
    exact htrF
  -- backward trim
  have hargsB : G.argsB L0 j x = Fin.append (clockAt N V γ β t₂) (fun _ : Fin 1 => zf β) := by
    simp only [hx, LongData.argsB, rdB_letter, rdC_letter, rdO_letter]
    rw [hτR, hzR, cB_eq hf]
    exact trimRaw_actual N G hf.lam hf.rho p hBpos (hτpos β hβ) hl₂ (hτpos t₂ ht₂)
  have hinB : (clockAt N V γ β t₂, zf β) ∈ G.C.flow.inputs := by
    have h := hb.1.1.2.2.2
    simp only [ClockFlowData.inputsM, mem_setOf_eq] at h
    rw [hargsB, blk1_append, blk2_append] at h
    exact h
  have htrB := box_clock_transfer N hlam G.C hf.Cf hf.Cl hf.Cμ V hV γ α β hγ hreg hβ ht₂ hne₂ hinB
  have hout : G.longOutput L0 j x = zf t₂ := by
    simp only [LongData.longOutput]
    rw [hf.opB, hargsB]
    simp only [ClockFlowData.transferM, blk1_append, blk2_append]
    exact htrB
  -- main passage
  have hkargs : G.kargs L0 i j x = mainPoint N G.L G.D G.σ p (τf t₁) (zf t₁) (τf t₂) := by
    simp only [hx, LongData.kargs, rdB_letter, rdC_letter, rdO_letter]
    rw [hzin, hτL, hτR, hτ₁, hτ₂]
    exact kargRaw_actual N G hf.lam hf.rho hf.sigma p _ _ _
  have hdom : mainPoint N G.L G.D G.σ p (τf t₁) (zf t₁) (τf t₂) ∈ G.M.domain := by
    rw [← hkargs]; exact hb.1.2
  have hmain := box_main_transfer N hlam G.L G.D G.σ hf.D_pos hf.sigma hf.Lf hf.Lκ hf.Lw hf.rate
    G.M V hV γ α β hγ hreg ht₁ ht₂ hne₁₂ hdom
  simp only [LongData.longMismatch]
  rw [hout, hkargs, LayerRoom.kernel_transfer, hmain]
  exact sub_self _

include hlam hf in
/-- An actual subarc with admitted ends is represented by the long letter. -/
theorem long_terminal_subarc (hthr : 0 < G.M.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.L.spec (G.M.certificate hthr)))
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (start finish : ℝ) (h : ScalarSubarc P V curve start finish)
    (hb : Fin.append (letterParam L0 N V) (endpointPair (curve start) (curve finish)) ∈
      G.longBase L0 i j) :
    Nonempty (TerminalSubarc (longLetter L0 i j N G hthr lib) V curve start finish) := by
  refine terminal_subarc_of_vanishing P _ V curve start finish h hb ?_ ?_
  · intro γ α β hαβ hγ hreg hb'
    exact long_mismatch_path L0 i j N hlam G hf V hV γ α β hαβ hγ hreg hb'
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
    have hfun : (fun z => (longLetter L0 i j N G hthr lib).presentation.physicalMismatch
        (Fin.append ((longLetter L0 i j N G hthr lib).parameter V) (endpointPair eL z))) =
        fun z => F (Θ z, Υ z) := by
      funext z
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hconst z
      show G.longMismatch L0 i j (Fin.append (letterParam L0 N V) (endpointPair eL z)) = _
      have hzF : G.argsF L0 i (Fin.append (letterParam L0 N V) (endpointPair eL z)) =
          G.argsF L0 i xl := by
        simp only [LongData.argsF, h1, h2, h3, h4, h5]
        rfl
      simp only [LongData.longMismatch, LongData.longOutput, LongData.argsB, LongData.kargs,
        hF, h1, h2, h3, h6, h7, hzF]
      rw [h4]
    -- analyticity of `F` at the actual right values
    have hτR : 0 < Θ z₀ := by
      have := hb.1.1.1.2.2
      rw [(hconst z₀).2.2.2.2.2.1] at this
      exact this
    have hargsB_eq : G.argsB L0 j xl = G.trimRaw Bv Cv Ov (Real.log (Θ z₀)) (Υ z₀) G.cB := by
      simp only [LongData.argsB]
      rw [(hconst z₀).2.2.2.2.2.1, (hconst z₀).2.2.2.2.2.2]
    have hkargs_eq : G.kargs L0 i j xl = G.kargRaw Bv Cv Ov lL (Real.log (Θ z₀)) zin := by
      simp only [LongData.kargs]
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
    simp only [LongData.revB, mem_setOf_eq] at hBrev
    rw [hargsB_eq, hf.opB] at hBrev
    clear_value F zin lL Ov Cv Bv
    have hballB' : (fun v : ℝ × ℝ => G.trimRaw Bv Cv Ov (Real.log v.1) v.2 G.cB) (Θ z₀, Υ z₀) ∈
        ball G.opB.center (2 * G.opB.radius) := by
      simp only
      exact hballB
    have hdomK' : (fun v : ℝ × ℝ => G.kargRaw Bv Cv Ov lL (Real.log v.1) zin) (Θ z₀, Υ z₀) ∈
        G.M.kernel.domain := by
      simp only [LayerRoom.kernel_domain]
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
      intro u; simp only [hp₀, LongData.trimRaw, blk1_append]
    have hFu : (fun u => F (Θ z₀, u)) = fun u => G.C.transfer p₀ u -
        G.M.kernel.transfer (G.kargRaw Bv Cv Ov lL (Real.log (Θ z₀)) zin) := by
      funext u
      simp only [hF, hf.opB, ClockFlowData.transferM]
      rw [hp₀u u]
      simp [LongData.trimRaw]
    have hin : (p₀, Υ z₀) ∈ G.C.flow.inputs := by
      have h := hBin
      simp only [ClockFlowData.inputsM, mem_setOf_eq] at h
      convert h using 2
      simp [LongData.trimRaw]
    have hrevin : (G.C.rev p₀, G.C.transfer p₀ (Υ z₀)) ∈ G.C.flow.inputs := by
      have h := hBrev
      simp only [ClockFlowData.transferM] at h
      have e : blk2 _ 1 (G.trimRaw Bv Cv Ov (Real.log (Θ z₀)) (Υ z₀) G.cB) 0 = Υ z₀ := by
        simp [LongData.trimRaw]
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

#print axioms long_terminal_subarc

end Hilbert16.BoxKernels
