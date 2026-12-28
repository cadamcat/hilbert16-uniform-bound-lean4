import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.LetterPath
import Hilbert16.PowerAnnuli.Additive.LetterRaw
import Hilbert16.PowerAnnuli.Additive.LetterRead
import Hilbert16.PowerAnnuli.Additive.Pending.PathWeightBetween
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Large.LargeActual
import Hilbert16.PowerAnnuli.Large.LargeCompact
import Hilbert16.PowerAnnuli.Large.ProdStep
import Hilbert16.PowerAnnuli.LayerLarge.LetterData
import Hilbert16.PowerAnnuli.LayerLarge.LetterDef
import Hilbert16.PowerAnnuli.LayerLarge.Pending.ArgsActual
import Hilbert16.PowerAnnuli.LayerLarge.Pending.IncActual
import Hilbert16.PowerAnnuli.LayerLarge.Pending.IncSign
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LetterActual
import Hilbert16.PowerAnnuli.LayerLarge.Pending.PathSolution
import Hilbert16.PowerAnnuli.LayerLarge.Pending.PathTrimBackward
import Hilbert16.PowerAnnuli.LayerLarge.Pending.PathTrimForward
import Hilbert16.PowerAnnuli.LayerLarge.Pending.PathTrimTimes
import Hilbert16.PowerAnnuli.LayerLarge.Point
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.PowerAnnuli.LayerLarge.Spec
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-!
# Residual layer letters vanish along actual paths

Along an actual path in the piece whose base point is admitted by a residual
layer letter, the trim clocks are taken at interior times `t₁ < t₂`; the two
trim operations compute the logarithmic state displacements of the trims;
the path is a residual path whose weights clear the cut, so the residual
from the left end stays in the state disk; the kernel arguments are the
residual layer point of the passage from `t₁` to `t₂` and the output is the
residual at `t₂`. The normalized residual solves the residual layer equation,
so by uniqueness the kernel transfers the input to the output: the mismatch
vanishes.
Source: 10-terminal.tex:519-530, 764-844.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (sgnB rdB rdC rdO rdClockL rdStateL rdClockR rdStateR)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε}

/-- `κ B` is the absolute value of `B` when it is positive for a sign `κ`. -/
theorem sgnB_mul_eq_abs {κ : Bool} {B : ℝ} (h : 0 < sgnB κ * B) : sgnB κ * B = |B| := by
  cases κ
  · simp only [sgnB, Bool.false_eq_true, ite_false, neg_mul, one_mul] at h ⊢
    rw [abs_of_neg (by linarith)]
  · simp only [sgnB, ite_true, one_mul] at h ⊢
    rw [abs_of_pos h]

/-- The trim clocks lie strictly between the end clocks in the orientation. -/
theorem trim_clock_order {κ σ : Bool} {Δ B TL TR : ℝ} (hΔ : 0 < Δ) (hκB : 0 < sgnB κ * B)
    (hord : 2 * Δ < sgnB σ * (sgnB κ * B) * (TR - TL)) :
    0 < sgnB σ * ((TL + sgnB σ * Δ / (sgnB κ * B)) - TL) ∧
      0 < sgnB σ * ((TR - sgnB σ * Δ / (sgnB κ * B)) - (TL + sgnB σ * Δ / (sgnB κ * B))) ∧
      0 < sgnB σ * (TR - (TR - sgnB σ * Δ / (sgnB κ * B))) := by
  have hσ : sgnB σ * sgnB σ = 1 := by cases σ <;> simp [sgnB]
  have hne : sgnB κ * B ≠ 0 := hκB.ne'
  have hX : sgnB σ * (sgnB σ * Δ / (sgnB κ * B)) = Δ / (sgnB κ * B) := by
    rw [← mul_div_assoc, ← mul_assoc, hσ, one_mul]
  have h1 : sgnB σ * ((TL + sgnB σ * Δ / (sgnB κ * B)) - TL) = Δ / (sgnB κ * B) := by
    rw [add_sub_cancel_left, hX]
  have h3 : sgnB σ * (TR - (TR - sgnB σ * Δ / (sgnB κ * B))) = Δ / (sgnB κ * B) := by
    rw [sub_sub_cancel, hX]
  have hXm : Δ / (sgnB κ * B) * (sgnB κ * B) = Δ := div_mul_cancel₀ _ hne
  have h2 : sgnB σ * ((TR - sgnB σ * Δ / (sgnB κ * B)) - (TL + sgnB σ * Δ / (sgnB κ * B))) =
      (sgnB σ * (sgnB κ * B) * (TR - TL) - 2 * Δ) / (sgnB κ * B) := by
    rw [eq_div_iff hne]
    have e : sgnB σ * ((TR - sgnB σ * Δ / (sgnB κ * B)) - (TL + sgnB σ * Δ / (sgnB κ * B))) =
        sgnB σ * (TR - TL) - 2 * (sgnB σ * (sgnB σ * Δ / (sgnB κ * B))) := by ring
    rw [e, hX]
    linear_combination (-2) * hXm
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; positivity
  · rw [h2]; exact div_pos (by linarith) hκB
  · rw [h3]; positivity

namespace LyLetterData

variable (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
  (i j : Fin L0.count)

local notation "XP" V:max eL:max eR:max => Fin.append (annLetterParam L0 N V) (endpointPair eL eR)

set_option maxHeartbeats 1000000 in
/-- The mismatch of a residual layer letter vanishes at the ends of every
actual path in the piece with admitted base point. -/
theorem lyMismatch_path (hc : N.clockPower = 1) (hm : N.statePower = 1) (hD0 : 0 < G.D)
    (hD : ∀ j, ((G.D : ℚ) * N.profiles.statePower j).den = 1) (hΔ : 0 < G.Δ)
    (hε : 0 < ε) (hεs : ε ≤ min G.K.ρ₁ (min G.K.ρ₃ (1 / 2) / G.K.Cr) / 2) {n : ℕ} (hn : 0 < n)
    (hopF : ∀ w ∈ ball G.opF.center G.opF.radius, w ∈ (stepDataOf N).popDom n ∧
      G.opF.value w = (stepDataOf N).ptotal n (StepData.pstartStep n w))
    (hopB : ∀ w ∈ ball G.opB.center G.opB.radius, w ∈ (stepDataOf N).popDom n ∧
      G.opB.value w = (stepDataOf N).ptotal n (StepData.pstartStep n w))
    (hdrift : ∀ (V : PolynomialVectorField) (curve : ℝ → Plane) (α β : ℝ),
      ResidualPath G.W.Rd V curve α β → (∀ s ∈ Icc α β, G.Cw ≤ weightAt N V (curve s)) →
      ∀ s₀ ∈ Icc α β, ∀ s ∈ Icc α β, |G.W.Rd.zAt V curve s₀ s| < residStateR G.K.ρ₁ G.K.ρ₃)
    {V : PolynomialVectorField} (hV : V.DegreeLE d) (γ : ℝ → Plane) (α β : ℝ) (hαβ : α < β)
    (hsol : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hb : XP V (γ α) (γ β) ∈ G.base L0 i j) :
    G.mismatch L0 i j (XP V (γ α) (γ β)) = 0 := by
  have hαI : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβI : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  have hL := hreg α hαI
  have hR := hreg β hβI
  obtain ⟨hpre, hdomK⟩ := hb
  obtain ⟨hpos, hκB, hCL, hCR, hord, hbL, -, -, -, hbF, hbB, hlen⟩ := hpre
  obtain ⟨hdL, hdR⟩ := (chartSet_ann_iff L0 N V i j (γ α) (γ β)).mp hpos.1
  set B := N.amplitude (A.parameter V) with hBdef
  set Cf : Space N.profiles.count := fun j => N.profiles.coefficient j (A.parameter V) with hCf
  set O := N.factor.ordinary (A.parameter V) with hO
  set TL := clockAt P V (γ α) with hTL
  set TR := clockAt P V (γ β) with hTR
  have eTL : rdClockL L0 N.profiles.count N.factor.ordinaryCount i (XP V (γ α) (γ β)) = TL :=
    rdClockL_ann L0 N V hV i (γ α) (γ β) hL hdL
  have eTR : rdClockR L0 N.profiles.count N.factor.ordinaryCount j (XP V (γ α) (γ β)) = TR :=
    rdClockR_ann L0 N V hV j (γ α) (γ β) hR hdR
  rw [rdB_ann] at hκB hCL hCR hord
  rw [rdB_ann, rdC_ann, rdO_ann, eTL, eTR] at hlen
  rw [rdC_ann, rdO_ann, eTL] at hbL
  rw [eTL] at hCL hord
  rw [eTR] at hCR hord
  have hκ : ampSign N V = sgnB G.κ := ampSign_of_pos G.κ V hκB
  have habs : sgnB G.κ * B = |B| := sgnB_mul_eq_abs hκB
  -- the residual path
  have hω : ‖O - G.ω₀‖ < G.K.ρ₁ :=
    lt_of_le_of_lt (norm_ord_le_readIn _ _ _) (lt_of_lt_of_le (mem_ball_iff_norm.mp hbL)
      (by linarith [G.K.ρ₁_pos]))
  have hRP : ResidualPath G.W.Rd V γ α β := residualPath_of_path G.W.Rd hV hsol hreg hω hε hεs
  -- the trim times
  obtain ⟨h1, h2, h3⟩ := trim_clock_order (TL := TL) (TR := TR) hΔ hκB hord
  obtain ⟨t₁, t₂, hαt₁, ht₁₂, ht₂β, hT₁, hT₂⟩ :=
    path_trim_times N hc hV hαβ hsol hreg G.σ h1 h2 h3
  have ht₁I : t₁ ∈ Icc α β := ⟨hαt₁.le, (ht₁₂.trans ht₂β).le⟩
  have ht₂I : t₂ ∈ Icc α β := ⟨(hαt₁.trans ht₁₂).le, ht₂β.le⟩
  have hreg₁ := hreg t₁ ht₁I
  have hreg₂ := hreg t₂ ht₂I
  -- the trim values
  obtain ⟨eF, eB⟩ := G.lyArgs_actual L0 i j hV (γ α) (γ β) (γ t₁) (γ t₂) hL hR hdL hdR hT₁ hT₂
  have hyF : G.opF.value (G.argsF L0 i (XP V (γ α) (γ β))) =
      Real.log (stateAt P V (γ t₁)) - Real.log (stateAt P V (γ α)) := by
    obtain ⟨hdom, hval⟩ := hopF _ hbF
    rw [hval, eF]
    rw [eF] at hdom
    exact path_trim_forward N hc hm hV hαt₁ (fun s hs => hsol s ⟨hs.1, hs.2.trans ht₁I.2⟩)
      (fun s hs => hreg s ⟨hs.1, hs.2.trans ht₁I.2⟩) hn hdom
  have hyB : G.opB.value (G.argsB L0 j (XP V (γ α) (γ β))) =
      Real.log (stateAt P V (γ t₂)) - Real.log (stateAt P V (γ β)) := by
    obtain ⟨hdom, hval⟩ := hopB _ hbB
    rw [hval, eB]
    rw [eB] at hdom
    exact path_trim_backward N hc hm hV ht₂β (fun s hs => hsol s ⟨ht₂I.1.trans hs.1, hs.2⟩)
      (fun s hs => hreg s ⟨ht₂I.1.trans hs.1, hs.2⟩) hn hdom
  -- the actual arguments
  obtain ⟨hi₁, hi₂⟩ := G.lyInc_actual L0 i j hV hL hreg₁ hreg₂ hR hdL hdR hκ hT₁ hT₂
  obtain ⟨hk, hout⟩ := G.lyLetter_actual L0 i j hV hL hreg₁ hreg₂ hR hdL hdR hκ hT₁ hT₂ hlen hyF hyB
  have hsign : 0 < sgnB G.σ * (G.W.Rd.actInc V γ α t₂ - G.W.Rd.actInc V γ α t₁) := by
    have : G.lenE B Cf O TL TR = sgnB G.σ * (G.W.Rd.actInc V γ α t₂ - G.W.Rd.actInc V γ α t₁) := by
      rw [lenE, hi₁, hi₂]
    rw [← this]; exact hlen
  -- the weights clear the cut along the path
  have hwL : G.Cw < weightAt N V (γ α) := by rw [weightAt_eq, ← habs]; exact hCL
  have hwR : G.Cw < weightAt N V (γ β) := by rw [weightAt_eq, ← habs]; exact hCR
  have hws : ∀ s ∈ Icc α β, G.Cw ≤ weightAt N V (γ s) := fun s hs =>
    (lt_min hwL hwR).le.trans (path_weight_between N hV hαβ.le hsol hreg hs)
  have hz : ∀ s ∈ Icc t₁ t₂, |G.W.Rd.zAt V γ α s| < residStateR G.K.ρ₁ G.K.ρ₃ := fun s hs =>
    hdrift V γ α β hRP hws α hαI s ⟨ht₁I.1.trans hs.1, hs.2.trans ht₂I.2⟩
  -- the layer passage
  have hx : G.W.physPoint (sgnB G.κ * sgnB G.σ) G.σ G.D G.c G.hc V γ α t₁ t₂ ∈ G.R.domain := by
    rw [← hk]; exact hdomK
  obtain ⟨y, hy0, hy1, hyd⟩ := G.W.ly_path_solution hc hm hD0 hD hRP ht₁I ht₂I ht₁₂ G.κ G.σ hκ
    hsign G.c G.hc G.R hx hz
  have hin : layerInput _ _ _ (G.W.physPoint (sgnB G.κ * sgnB G.σ) G.σ G.D G.c G.hc V γ α t₁ t₂) =
      G.W.Rd.zAt V γ α t₁ := lyPoint_input _ _ _ _ _ _
  have hu := G.R.actual_unique _ hx y (by rw [hin]; exact hy0) hyd
  have h1' := hu (right_mem_Icc.mpr zero_le_one)
  show G.output L0 i j _ - G.R.kernel.transfer (G.kargs L0 i j _) = 0
  rw [hout, hk, LayerRoom.kernel_transfer, ← h1', hy1, sub_self]

end LyLetterData

end Hilbert16.PowerAnnuli
