import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.Letter
import Hilbert16.PowerAnnuli.Additive.LetterRaw
import Hilbert16.PowerAnnuli.Additive.LetterRead
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.Additive.SubarcPath
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Large.LargeActual
import Hilbert16.PowerAnnuli.Large.LargeCompact
import Hilbert16.PowerAnnuli.Large.ProdStep
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.PowerAnnuli.LayerLarge.LetterData
import Hilbert16.PowerAnnuli.LayerLarge.LetterDef
import Hilbert16.PowerAnnuli.LayerLarge.LetterPath
import Hilbert16.PowerAnnuli.LayerLarge.Pending.ArgsActual
import Hilbert16.PowerAnnuli.LayerLarge.Pending.IncActual
import Hilbert16.PowerAnnuli.LayerLarge.Pending.IncSign
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LetterActual
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LetterRegular
import Hilbert16.PowerAnnuli.LayerLarge.Pending.PathTrimBackward
import Hilbert16.PowerAnnuli.LayerLarge.Pending.PathTrimForward
import Hilbert16.PowerAnnuli.LayerLarge.Point
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.PowerAnnuli.LayerLarge.Spec
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.GenericSubarc
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-!
# Residual layer letters

A residual layer letter of annulus data with time power one and state power
one reads the four chart slots, the amplitude, the profile coefficients and
the ordinary block. With `κ` the sign of the amplitude and `σ` the
orientation, its trim times are `T₁ = T_L + σ Δ / |A|` and
`T₂ = T_R - σ Δ / |A|` (weight increments `Δ`); the forward trim transfers the
left state to `T₁` by one bounded analytic operation of the product-step chain
of the left data, the backward trim transfers the right state to `T₂` by one
of the right data. The kernel row calls the library of a residual layer room
once, at the residual layer point between the trim times (residual from the
left state); its input is the forward-trimmed residual and the output
coordinate is the backward-trimmed residual.
Source: 10-terminal.tex:519-530; 11-counting.tex:315-434.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (sgnB rdB rdC rdO rdClockL rdStateL rdClockR rdStateR)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- Residual layer letters represent every actual subarc whose trims are
admitted by the two operations and whose residual layer point is admitted by
the room. Source: 10-terminal.tex:519-530. -/
theorem ly_letter (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    {N : AnnulusData P ε} (hc : N.clockPower = 1) (hm : N.statePower = 1) {K : LyConst}
    {D : ℕ} (hD0 : 0 < D) (hD : ∀ j, ((D : ℚ) * N.profiles.statePower j).den = 1)
    {ω₀ : Space N.factor.ordinaryCount}
    (W : LyRoom N.factor.field.value N.profiles.clockPower N.profiles.statePower ω₀ K)
    (κ σ : Bool) (c : ℝ × Space (lyDim N.factor.ordinaryCount N.profiles.count))
    (hcW : c ∈ W.centerSet) (R : LayerRoom (W.spec (sgnB κ * sgnB σ) σ D c hcW))
    (hthr : 0 < R.thr) (lib : RetestablePrimitiveLibrary (.layer _ (R.certificate hthr)))
    {n : ℕ} (hn : 0 < n) {Δ : ℝ} (hΔ : 0 < Δ)
    (opF opB : BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount))
    (hopF : ∀ w ∈ ball opF.center opF.radius, w ∈ (stepDataOf N).popDom n ∧
      opF.value w = (stepDataOf N).ptotal n (StepData.pstartStep n w))
    (hopB : ∀ w ∈ ball opB.center opB.radius, w ∈ (stepDataOf N).popDom n ∧
      opB.value w = (stepDataOf N).ptotal n (StepData.pstartStep n w))
    (hε : 0 < ε) (hεs : ε ≤ min K.ρ₁ (min K.ρ₃ (1 / 2) / K.Cr) / 2) {pS : ℝ} (hpS : pS ≤ K.ρO)
    (Cw : ℝ) (hΔCw : 2 * Δ ≤ Cw)
    (hdrift : ∀ (V : PolynomialVectorField) (curve : ℝ → Plane) (α β : ℝ),
      ResidualPath W.Rd V curve α β → (∀ s ∈ Icc α β, Cw ≤ weightAt N V (curve s)) →
      ∀ s₀ ∈ Icc α β, ∀ s ∈ Icc α β, |W.Rd.zAt V curve s₀ s| < residStateR K.ρ₁ K.ρ₃) :
    ∃ L : TerminalLetter, ∀ (V : PolynomialVectorField) (curve : ℝ → Plane)
      (start finish t₁ t₂ : ℝ),
      ScalarSubarc P V curve start finish →
      Fin.append (L0.param V) (planeCoordinates (curve start)) ∈ (L0.chart i).graph.base →
      Fin.append (L0.param V) (planeCoordinates (curve finish)) ∈ (L0.chart j).graph.base →
      ‖N.factor.ordinary (A.parameter V) - ω₀‖ < pS → ampSign N V = sgnB κ →
      2 * Δ < sgnB σ * (weightAt N V (curve finish) - weightAt N V (curve start)) →
      Cw < weightAt N V (curve start) → Cw < weightAt N V (curve finish) →
      start < t₁ → t₁ < t₂ → t₂ < finish →
      clockAt P V (curve t₁) =
        clockAt P V (curve start) + sgnB σ * Δ / |N.amplitude (A.parameter V)| →
      clockAt P V (curve t₂) =
        clockAt P V (curve finish) - sgnB σ * Δ / |N.amplitude (A.parameter V)| →
      largeArg N V (curve start) (curve t₁) ∈ ball opF.center opF.radius →
      largeArg N V (curve finish) (curve t₂) ∈ ball opB.center opB.radius →
      (∀ m ≤ n, (stepDataOf N).pseq (StepData.pstartStep n
        (largeArg N V (curve finish) (curve t₂))) m ∈ (stepDataOf N).pparams) →
      W.physPoint (sgnB κ * sgnB σ) σ D c hcW V curve start t₁ t₂ ∈ R.domain →
      Nonempty (TerminalSubarc L V curve start finish) := by
  set G : LyLetterData N := ⟨K, ω₀, W, κ, σ, D, Δ, c, hcW, R, opF, opB, Cw, hΔ, hΔCw⟩ with hG
  refine ⟨G.letter L0 i j hthr lib, ?_⟩
  intro V curve start finish t₁ t₂ h hi hj hω hκ hgap hwS hwF hs₁ h₁₂ h₂f hT₁ hT₂ hbF hbB hseq
    hdom
  have hV := h.degree
  have hsI : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfI : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have ht₁I : t₁ ∈ Icc start finish := ⟨hs₁.le, (h₁₂.trans h₂f).le⟩
  have ht₂I : t₂ ∈ Icc start finish := ⟨(hs₁.trans h₁₂).le, h₂f.le⟩
  have hL := h.admissible start hsI
  have hR := h.admissible finish hfI
  have hreg₁ := h.admissible t₁ ht₁I
  have hreg₂ := h.admissible t₂ ht₂I
  set B := N.amplitude (A.parameter V) with hBdef
  set Cf : Space N.profiles.count := fun j => N.profiles.coefficient j (A.parameter V) with hCf
  set O := N.factor.ordinary (A.parameter V) with hOdef
  set TL := clockAt P V (curve start) with hTL
  set TR := clockAt P V (curve finish) with hTR
  have hA : B ≠ 0 := by
    have := N.amplitude_nonzero _ hL
    rwa [append_castAdd_param] at this
  have hκB : 0 < sgnB κ * B := by
    rw [← hκ]; unfold ampSign
    split_ifs with h0
    · linarith
    · have : B < 0 := lt_of_le_of_ne (not_lt.mp h0) hA
      linarith
  have habs : sgnB κ * B = |B| := sgnB_mul_eq_abs hκB
  have hT₁' : clockAt P V (curve t₁) = G.T₁ B TL := by
    rw [hT₁]; show _ = TL + sgnB σ * Δ / (sgnB κ * B); rw [habs]
  have hT₂' : clockAt P V (curve t₂) = G.T₂ B TR := by
    rw [hT₂]; show _ = TR - sgnB σ * Δ / (sgnB κ * B); rw [habs]
  have hord : 2 * Δ < sgnB σ * (sgnB κ * B) * (TR - TL) := by
    have e : sgnB σ * (weightAt N V (curve finish) - weightAt N V (curve start)) =
        sgnB σ * (sgnB κ * B) * (TR - TL) := by
      rw [weightAt_eq, weightAt_eq, habs]; ring
    rw [← e]; exact hgap
  obtain ⟨-, hTσ0, -⟩ := trim_clock_order (TL := TL) (TR := TR) hΔ hκB hord
  have hTσ : 0 < sgnB σ * (clockAt P V (curve t₂) - clockAt P V (curve t₁)) := by
    rw [hT₁', hT₂']; exact hTσ0
  -- the trim values
  have hsol : ∀ s, HasDerivAt curve (V.toFun (curve s)) s := h.solution
  obtain ⟨eF, eB⟩ := G.lyArgs_actual L0 i j hV (curve start) (curve finish) (curve t₁) (curve t₂)
    hL hR hi hj hT₁' hT₂'
  have hyF : G.opF.value (G.argsF L0 i (Fin.append (annLetterParam L0 N V)
      (endpointPair (curve start) (curve finish)))) =
      Real.log (stateAt P V (curve t₁)) - Real.log (stateAt P V (curve start)) := by
    obtain ⟨hd, hval⟩ := hopF _ hbF
    rw [eF, hval]
    exact path_trim_forward N hc hm hV hs₁ (fun s _ => hsol s)
      (fun s hs => h.admissible s ⟨hs.1, hs.2.trans ht₁I.2⟩) hn hd
  have hyB : G.opB.value (G.argsB L0 j (Fin.append (annLetterParam L0 N V)
      (endpointPair (curve start) (curve finish)))) =
      Real.log (stateAt P V (curve t₂)) - Real.log (stateAt P V (curve finish)) := by
    obtain ⟨hd, hval⟩ := hopB _ hbB
    rw [eB, hval]
    exact path_trim_backward N hc hm hV h₂f (fun s _ => hsol s)
      (fun s hs => h.admissible s ⟨ht₂I.1.trans hs.1, hs.2⟩) hn hd
  -- the action length
  have hρO : K.ρO ≤ K.ρ₁ / 2 := by have := K.hO2; linarith
  have hω₁ : ‖O - ω₀‖ < K.ρ₁ := lt_of_lt_of_le hω (hpS.trans (hρO.trans (by linarith [K.ρ₁_pos])))
  have hRP : ResidualPath W.Rd V curve start finish := residualPath_of_subarc W.Rd h hω₁ hε hεs
  obtain ⟨hi₁, hi₂⟩ := G.lyInc_actual L0 i j hV hL hreg₁ hreg₂ hR hi hj hκ hT₁' hT₂'
  have hsign := W.Rd.ly_inc_sign hc hm hRP ht₁I ht₂I σ hTσ
  have hlen : 0 < G.lenE B Cf O TL TR := by
    show 0 < sgnB σ * (G.inc₂ B Cf O TL TR - G.inc₁ B Cf O TL)
    rw [hi₁, hi₂]; exact hsign
  obtain ⟨hk, -⟩ := G.lyLetter_actual L0 i j hV hL hreg₁ hreg₂ hR hi hj hκ hT₁' hT₂' hlen hyF hyB
  -- the readings
  have eB0 := rdB_ann L0 N V (curve start) (curve finish)
  have eC0 := rdC_ann L0 N V (curve start) (curve finish)
  have eO0 := rdO_ann L0 N V (curve start) (curve finish)
  have eTL := rdClockL_ann L0 N V hV i (curve start) (curve finish) hL hi
  have eUL := rdStateL_ann L0 N V hV i (curve start) (curve finish) hL hi
  have eTR := rdClockR_ann L0 N V hV j (curve start) (curve finish) hR hj
  have eUR := rdStateR_ann L0 N V hV j (curve start) (curve finish) hR hj
  have hρε : ε ≤ K.ρ₁ / 2 := hεs.trans (by
    have := min_le_left K.ρ₁ (min K.ρ₃ (1 / 2) / K.Cr); linarith)
  have hball : ∀ z : Plane, Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region →
      readIn N O Cf (Real.log (clockAt P V z)) ∈ ball (readCenter ω₀) (K.ρ₁ / 2) := fun z hz =>
    readIn_mem_ball (hω.trans_le (hpS.trans hρO)) fun j => (pureY_actual_lt hε hz j).trans_le hρε
  have hb : Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish)) ∈
      G.base L0 i j := by
    refine ⟨⟨⟨(chartSet_ann_iff L0 N V i j _ _).mpr ⟨hi, hj⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩, ?_⟩
    · show 0 < rdClockL L0 _ _ i _ ∧ 0 < rdStateL L0 _ _ i _ ∧ 0 < rdClockR L0 _ _ j _ ∧
        0 < rdStateR L0 _ _ j _
      rw [eTL, eUL, eTR, eUR]
      exact ⟨P.positive_clock _ hL, N.positive_state _ hL, P.positive_clock _ hR,
        N.positive_state _ hR⟩
    · show 0 < sgnB κ * rdB L0 _ _ _
      rw [eB0]; exact hκB
    · show Cw < sgnB κ * rdB L0 _ _ _ * rdClockL L0 _ _ i _
      rw [eB0, eTL, habs, ← weightAt_eq]; exact hwS
    · show Cw < sgnB κ * rdB L0 _ _ _ * rdClockR L0 _ _ j _
      rw [eB0, eTR, habs, ← weightAt_eq]; exact hwF
    · show 2 * Δ < sgnB σ * (sgnB κ * rdB L0 _ _ _) * (rdClockR L0 _ _ j _ - rdClockL L0 _ _ i _)
      rw [eB0, eTL, eTR]; exact hord
    · show readIn N (rdO L0 _ _ _) (rdC L0 _ _ _) (Real.log (rdClockL L0 _ _ i _)) ∈ _
      rw [eO0, eC0, eTL]; exact hball _ hL
    · show readIn N (rdO L0 _ _ _) (rdC L0 _ _ _) (Real.log (rdClockR L0 _ _ j _)) ∈ _
      rw [eO0, eC0, eTR]; exact hball _ hR
    · show readIn N (rdO L0 _ _ _) (rdC L0 _ _ _)
        (Real.log (G.T₁ (rdB L0 _ _ _) (rdClockL L0 _ _ i _))) ∈ _
      rw [eO0, eC0, eTL, eB0, ← hT₁']; exact hball _ hreg₁
    · show readIn N (rdO L0 _ _ _) (rdC L0 _ _ _)
        (Real.log (G.T₂ (rdB L0 _ _ _) (rdClockR L0 _ _ j _))) ∈ _
      rw [eO0, eC0, eTR, eB0, ← hT₂']; exact hball _ hreg₂
    · rw [eF]; exact hbF
    · rw [eB]; exact hbB
    · show 0 < G.lenE (rdB L0 _ _ _) (rdC L0 _ _ _) (rdO L0 _ _ _) (rdClockL L0 _ _ i _)
        (rdClockR L0 _ _ j _)
      rw [eB0, eC0, eO0, eTL, eTR]; exact hlen
    · show G.kargs L0 i j _ ∈ G.R.domain
      rw [hk]; exact hdom
  refine terminal_subarc_of_vanishing P _ V curve start finish h hb ?_ ?_
  · intro γ α β hαβ hγ hreg' hb'
    exact G.lyMismatch_path L0 i j hc hm hD0 hD hΔ hε hεs hn hopF hopB hdrift hV γ α β hαβ hγ
      hreg' hb'
  · refine G.lyMismatch_regular L0 i j hc hm hn hopB h hb ?_
    rw [eB]; exact hseq

end Hilbert16.PowerAnnuli
