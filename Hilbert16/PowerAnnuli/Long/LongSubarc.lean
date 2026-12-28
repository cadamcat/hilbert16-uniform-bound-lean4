import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.LongSubarc
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Long.LongActual
import Hilbert16.PowerAnnuli.Long.LongLayer
import Hilbert16.PowerAnnuli.Long.LongMain
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.PowerAnnuli.Long.StepRev
import Hilbert16.PowerAnnuli.Long.TrimInverse
import Hilbert16.PowerAnnuli.Pending.UnitClockDynamics
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.ShortCompact
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.PowerAnnuli.Short.StepChain
import Hilbert16.PowerAnnuli.Short.StepFlow
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# Actual subarcs represented by long annular letters

Along every actual path with admitted ends, the oriented logarithmic clock
increases by more than two trim lengths; the times at which it has moved one
trim length from either end split the path into a forward trim, a one-rate
main passage and a backward trim, each transferring the actual logarithmic
state, so the mismatch vanishes. On the chart direction fixing the right
clock the mismatch moves only through the logarithm of the right state and
the backward trim; their sum is the backward trim map of the logarithmic
state, which has nonzero derivative because the reversed chain inverts it.
Source: 10-terminal.tex:160-194, 764-844.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

theorem pointStep_neg (N : AnnulusData P ε) (V : PolynomialVectorField) (ℓ : ℝ) (z : Plane) :
    pointStep N V (-ℓ) z = flipPar (pointStep N V ℓ z) := by
  apply clockPar_ext <;> simp [pointStep]

theorem pointStep_params_of_abs (N : AnnulusData P ε) (V : PolynomialVectorField) {ℓ ℓ' : ℝ}
    (h : ℓ' = ℓ ∨ ℓ' = -ℓ) (z : Plane) (hz : pointStep N V ℓ z ∈ (stepDataOf N).params) :
    pointStep N V ℓ' z ∈ (stepDataOf N).params := by
  rcases h with rfl | rfl
  · exact hz
  · rw [pointStep_neg]; exact (stepDataOf N).flipPar_mem_params hz

theorem sigma_cases {σ : ℝ} (hσ : σ * σ = 1) : σ = 1 ∨ σ = -1 := mul_self_eq_one_iff.mp hσ

namespace LongLetterData

/-- Trim arguments are the trim parameters of the step data of the annulus
data. -/
theorem trimRaw_eq (N : AnnulusData P ε) (G : LongLetterData N.profiles.count N.factor.ordinaryCount)
    (hW : LongFit N G.W) (B : ℝ) (χ : Space N.profiles.count) (O : Space N.factor.ordinaryCount)
    (l v c : ℝ) : G.trimRaw B χ O l v c = (stepDataOf N).trimPar B χ O l v c := by
  simp only [trimRaw, StepData.trimPar, hW.e, hW.aq, hW.β]
  rfl

variable {N : AnnulusData P ε} (hc : N.clockPower = 1)
  (G : LongLetterData N.profiles.count N.factor.ordinaryCount) (hW : LongFit N G.W)
  (hσ : G.σ * G.σ = 1) (hΔ : 0 < G.Δ) {n : ℕ} (hn : 0 < n)
  (hopF : ∀ w ∈ ball G.opF.center G.opF.radius, w ∈ (stepDataOf N).opDom n ∧
    G.opF.value w = (stepDataOf N).total n (StepData.startStep n w))
  (hopB : ∀ w ∈ ball G.opB.center G.opB.radius, w ∈ (stepDataOf N).opDom n ∧
    G.opB.value w = (stepDataOf N).total n (StepData.startStep n w))

local notation "XP" V:max eL:max eR:max => Fin.append (annLetterParam L0 N V) (endpointPair eL eR)

include hc hW hσ hΔ hn hopF hopB in
/-- The split of an actual path with admitted ends into the two trims and the
main passage. -/
theorem long_split (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (γ : ℝ → Plane) (α β : ℝ) (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hb : XP V (γ α) (γ β) ∈ G.longBase L0 i j) :
    ∃ t₁ t₂, t₁ ∈ Icc α β ∧ t₂ ∈ Icc α β ∧ α < t₁ ∧ t₁ ≠ t₂ ∧ t₂ < β ∧
      Real.log (clockAt P V (γ t₁)) = Real.log (clockAt P V (γ α)) + G.σ * G.Δ ∧
      Real.log (clockAt P V (γ t₂)) = Real.log (clockAt P V (γ β)) - G.σ * G.Δ ∧
      G.opF.value (G.argsF L0 i (XP V (γ α) (γ β))) =
        Real.log (stateAt P V (γ t₁)) - Real.log (stateAt P V (γ α)) ∧
      G.opB.value (G.argsB L0 j (XP V (γ α) (γ β))) =
        Real.log (stateAt P V (γ t₂)) - Real.log (stateAt P V (γ β)) ∧
      (∀ m ≤ n, ∃ t ∈ Icc t₂ β, (stepDataOf N).seq
        (StepData.startStep n (G.argsB L0 j (XP V (γ α) (γ β)))) m =
          pointStep N V (-(G.σ * G.Δ) / n) (γ t)) := by
  set p := A.parameter V with hp
  set x := XP V (γ α) (γ β) with hx
  have hα : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβ : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  have hch := (chartSet_ann_iff L0 N V i j (γ α) (γ β)).mp hb.1.1.1
  have hTL := rdClockL_ann L0 N V hV i (γ α) (γ β) (hreg α hα) hch.1
  have hUL := rdStateL_ann L0 N V hV i (γ α) (γ β) (hreg α hα) hch.1
  have hTR := rdClockR_ann L0 N V hV j (γ α) (γ β) (hreg β hβ) hch.2
  have hUR := rdStateR_ann L0 N V hV j (γ α) (γ β) (hreg β hβ) hch.2
  have hσ0 : G.σ ≠ 0 := by intro h; rw [h] at hσ; simp at hσ
  set τf : ℝ → ℝ := fun s => clockAt P V (γ s) with hτf
  have hτpos : ∀ s ∈ Icc α β, 0 < τf s := fun s hs => P.positive_clock _ (hreg s hs)
  have hDpos : (0 : ℝ) < lmDen G.W.aq := by exact_mod_cast lmDen_pos G.W.aq
  -- orientation from the kernel admission
  have hgap : G.σ * Real.log (τf α) + 2 * G.Δ < G.σ * Real.log (τf β) := by
    have h1 : G.M.thr < layerRate _ _ _ (G.kargs L0 i j x) := hb.2.1
    have h2 : layerRate _ _ _ (G.kargs L0 i j x) =
        (G.σ * ((Real.log (τf β) - G.σ * G.Δ) - (Real.log (τf α) + G.σ * G.Δ))) /
          lmDen G.W.aq := by
      simp only [kargs, kargRaw, longPoint_rate, lgL, lgR]
      rw [hTL, hTR]
    have h3 := G.M.thr_nonneg
    rw [h2] at h1
    have h4 := (div_pos_iff_of_pos_right hDpos).mp (lt_of_le_of_lt h3 h1)
    nlinarith
  -- strict monotonicity of the oriented logarithmic clock
  have hd : ∀ s ∈ Icc α β, HasDerivAt (fun s => G.σ * Real.log (τf s))
      (G.σ * (P.clockVelocity (Fin.append p (planeCoordinates (γ s))) / τf s)) s ∧
      G.σ * (P.clockVelocity (Fin.append p (planeCoordinates (γ s))) / τf s) ≠ 0 := by
    intro s hs
    obtain ⟨hτd, hcv, -⟩ := unit_clock_dynamics N hc V hV γ s (hγ s hs) (hreg s hs)
    exact ⟨hτd.const_mul G.σ, mul_ne_zero hσ0 hcv⟩
  have hcθ : ContinuousOn (fun s => G.σ * Real.log (τf s)) (Icc α β) := fun s hs =>
    (hd s hs).1.continuousAt.continuousWithinAt
  obtain ⟨_, hmono, _, _⟩ := clock_reparam_Icc (v := fun _ => (0 : ℝ)) (G := fun _ => 0) hαβ
    (fun s hs => (hd s hs).1) (fun s hs => (hd s hs).2)
    (fun s _ => by simpa using hasDerivAt_const s (0 : ℝ))
  obtain ⟨t₁, t₂, ht₁, ht₂, hθ₁, hθ₂, hne₁, hne₁₂, hne₂⟩ :=
    exists_trim_times hαβ hcθ hmono hgap hΔ
  have hl₁ : Real.log (τf t₁) = Real.log (τf α) + G.σ * G.Δ := by
    have h' : G.σ * Real.log (τf t₁) = G.σ * Real.log (τf α) + G.Δ := hθ₁
    linear_combination G.σ * h' - (Real.log (τf t₁) - Real.log (τf α)) * hσ
  have hl₂ : Real.log (τf t₂) = Real.log (τf β) - G.σ * G.Δ := by
    have h' : G.σ * Real.log (τf t₂) = G.σ * Real.log (τf β) - G.Δ := hθ₂
    linear_combination G.σ * h' - (Real.log (τf t₂) - Real.log (τf β)) * hσ
  have hαt₁ : α < t₁ := lt_of_le_of_ne ht₁.1 hne₁
  have ht₂β : t₂ < β := lt_of_le_of_ne ht₂.2 (Ne.symm hne₂)
  have hsub₁ : Icc α t₁ ⊆ Icc α β := Icc_subset_Icc le_rfl ht₁.2
  have hsub₂ : Icc t₂ β ⊆ Icc α β := Icc_subset_Icc ht₂.1 le_rfl
  -- forward trim
  have hargsF : G.argsF L0 i x = clockPar (coefAt N V (γ α)) G.cF (profAt N V (γ α))
      (N.factor.ordinary p) := by
    simp only [hx, argsF, lgL, lvL, rdB_ann, rdC_ann, rdO_ann]
    rw [hTL, hUL]
    exact trimRaw_actual N G hW V (γ α) (hreg α hα) G.cF
  have hstF : StepData.startStep n (G.argsF L0 i x) = pointStep N V
      ((Real.log (clockAt P V (γ t₁)) - Real.log (clockAt P V (γ α))) / n) (γ α) := by
    rw [hargsF, startStep_clockPar]
    have : Real.log G.cF = Real.log (clockAt P V (γ t₁)) - Real.log (clockAt P V (γ α)) := by
      simp only [cF, Real.log_exp]
      have := hl₁; simp only [hτf] at this; linarith
    rw [this]
    rfl
  obtain ⟨hdomF, hvalF⟩ := hopF _ hb.1.2.1
  have hchF : pointStep N V ((Real.log (clockAt P V (γ t₁)) - Real.log (clockAt P V (γ α))) / n)
      (γ α) ∈ (stepDataOf N).chainDom n := by rw [← hstF]; exact hdomF.2
  have htotF := path_log_total N hc V hV γ α t₁ hαt₁ (fun s hs => hγ s (hsub₁ hs))
    (fun s hs => hreg s (hsub₁ hs)) n hn hchF
  -- backward trim
  have hargsB : G.argsB L0 j x = clockPar (coefAt N V (γ β)) G.cB (profAt N V (γ β))
      (N.factor.ordinary p) := by
    simp only [hx, argsB, lgR, lvR, rdB_ann, rdC_ann, rdO_ann]
    rw [hTR, hUR]
    exact trimRaw_actual N G hW V (γ β) (hreg β hβ) G.cB
  have hlogB : Real.log G.cB = Real.log (clockAt P V (γ t₂)) - Real.log (clockAt P V (γ β)) := by
    simp only [cB, Real.log_exp]
    have := hl₂; simp only [hτf] at this; linarith
  have hstB : StepData.startStep n (G.argsB L0 j x) = pointStep N V
      ((Real.log (clockAt P V (γ t₂)) - Real.log (clockAt P V (γ β))) / n) (γ β) := by
    rw [hargsB, startStep_clockPar, hlogB]
    rfl
  obtain ⟨hdomB, hvalB⟩ := hopB _ hb.1.2.2
  have hchB : pointStep N V ((Real.log (clockAt P V (γ t₂)) - Real.log (clockAt P V (γ β))) / n)
      (γ β) ∈ (stepDataOf N).chainDom n := by rw [← hstB]; exact hdomB.2
  obtain ⟨htotB, hseqB⟩ := path_log_total_end N hc V hV γ t₂ β ht₂β (fun s hs => hγ s (hsub₂ hs))
    (fun s hs => hreg s (hsub₂ hs)) n hn hchB
  have hratB : (Real.log (clockAt P V (γ t₂)) - Real.log (clockAt P V (γ β))) / n =
      -(G.σ * G.Δ) / n := by
    have := hl₂; simp only [hτf] at this; rw [this]; ring_nf
  refine ⟨t₁, t₂, ht₁, ht₂, hαt₁, hne₁₂, ht₂β, hl₁, hl₂, ?_, ?_, ?_⟩
  · rw [hvalF, hstF, htotF]
  · rw [hvalB, hstB, htotB]
  · intro m hm
    obtain ⟨t, ht, heq⟩ := hseqB m hm
    refine ⟨t, ht, ?_⟩
    rw [hstB, heq, hratB]

include hc hW hσ hΔ hn hopF hopB in
/-- The long mismatch vanishes along actual paths with admitted ends. -/
theorem long_mismatch_path (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (γ : ℝ → Plane) (α β : ℝ) (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hb : XP V (γ α) (γ β) ∈ G.longBase L0 i j) :
    G.longMismatch L0 i j (XP V (γ α) (γ β)) = 0 := by
  set p := A.parameter V with hp
  set x := XP V (γ α) (γ β) with hx
  have hα : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβ : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  have hch := (chartSet_ann_iff L0 N V i j (γ α) (γ β)).mp hb.1.1.1
  have hTL := rdClockL_ann L0 N V hV i (γ α) (γ β) (hreg α hα) hch.1
  have hUL := rdStateL_ann L0 N V hV i (γ α) (γ β) (hreg α hα) hch.1
  have hTR := rdClockR_ann L0 N V hV j (γ α) (γ β) (hreg β hβ) hch.2
  have hUR := rdStateR_ann L0 N V hV j (γ α) (γ β) (hreg β hβ) hch.2
  obtain ⟨t₁, t₂, ht₁, ht₂, -, hne₁₂, -, hl₁, hl₂, hF, hB, -⟩ :=
    long_split L0 i j hc G hW hσ hΔ hn hopF hopB V hV γ α β hαβ hγ hreg hb
  have hkargs : G.kargs L0 i j x = longPoint (G.W.layerAt G.σ G.cc G.hcc) G.W.aq G.W.e G.W.β
      (lmDen G.W.aq) G.σ (N.amplitude p) (fun j => N.profiles.coefficient j p)
      (N.factor.ordinary p) (Real.log (clockAt P V (γ t₁))) (Real.log (clockAt P V (γ t₂)))
      (Real.log (stateAt P V (γ α))) (Real.log (stateAt P V (γ t₁)) - Real.log (stateAt P V (γ α))) := by
    have hF' := hF
    simp only [kargs, kargRaw]
    rw [hF', hl₁, hl₂]
    simp only [hx, lgL, lvL, lgR, rdB_ann, rdC_ann, rdO_ann]
    rw [hTL, hUL, hTR]
  have hdom : G.kargs L0 i j x ∈ G.M.domain := hb.2
  rw [hkargs] at hdom
  have hmain := long_main_transfer N hc G.W hW G.σ hσ G.cc G.hcc G.M V hV γ α β hγ hreg ht₁ ht₂
    hne₁₂ (Real.log (stateAt P V (γ α))) hdom
  simp only [longMismatch, longOutput]
  rw [hkargs, LayerRoom.kernel_transfer, hmain, hB]
  simp only [hx, lvR, lvL]
  rw [hUR, hUL]
  ring

end LongLetterData

#print axioms LongLetterData.long_mismatch_path

end Hilbert16.PowerAnnuli
