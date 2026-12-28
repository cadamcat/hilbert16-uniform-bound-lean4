import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.MainPath
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLetter
/-!
# Long trimmed one-rate letters of nozero boxes: presentations

A long letter of a nozero box with nonzero time exponent trims a fixed
logarithmic clock length `Δ` at both ends by power-clock passages (one
bounded analytic operation each: forward from the left endpoint, backward
from the right endpoint) and runs the one-rate library kernel of a box layer
spec between them. The kernel arguments are the trimmed rate, the decaying
monomials at the trimmed ends, the forward-trimmed state and the ordinary
block; the output is the backward-trimmed right state.
Source: 10-terminal.tex:179-194.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {r k : ℕ}

/-- The rates of the monomials of a letter: the time exponent, then the
profile clock powers. -/
def monoRateQ (lam : ℚ) (ρ : Fin r → ℚ) : Fin (r + 1) → ℚ := Fin.cons lam ρ

theorem monoRateQ_cast {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {ε : ℝ} (N : TerminalBoxForm P ε) (m : Fin (N.profiles.count + 1)) :
    (monoRateQ N.clockPower N.profiles.clockPower m : ℝ) = monoRate N m := by
  refine Fin.cases ?_ (fun jj => ?_) m
  · simp [monoRateQ, monoRate]
  · simp [monoRateQ, monoRate]

/-- The data of a long letter: exponents, orientation, trim length, rate
denominator, the power-clock family with its two trim operations, and a box
layer spec with a room. -/
structure LongData (r k : ℕ) where
  lam : ℚ
  ρ : Fin r → ℚ
  σ : ℝ
  Δ : ℝ
  D : ℝ
  C : ClockFlowData r k
  opF : BoundedAnalyticOperation (1 + 1 + r + k + 1)
  opB : BoundedAnalyticOperation (1 + 1 + r + k + 1)
  L : BoxLayerData r k
  M : LayerRoom L.spec

namespace LongData

variable (G : LongData r k)

/-- Packed trim arguments from the field block, a logarithmic clock, a state
and a clock ratio. -/
def trimRaw (B : ℝ) (Cf : Space r) (O : Space k) (l z c : ℝ) : Space (1 + 1 + r + k + 1) :=
  Fin.append (clockPar (B * Real.exp ((G.lam : ℝ) * l) * (c - 1)) c
      (fun j => Cf j * Real.exp ((G.ρ j : ℝ) * l)) O)
    (fun _ : Fin 1 => z)

/-- The forward and backward clock ratios of a trim. -/
def cF : ℝ := Real.exp (G.σ * (G.lam : ℝ) * G.Δ)
def cB : ℝ := Real.exp (-(G.σ * (G.lam : ℝ) * G.Δ))

/-- Kernel arguments from the field block, both logarithmic clocks and the
trimmed input state. -/
def kargRaw (B : ℝ) (Cf : Space r) (O : Space k) (lL lR zin : ℝ) : LayerPoint G.L.spec :=
  (layerEquiv (r + 1) (r + 1) k).symm
    ((G.σ * (lR - lL) - 2 * G.Δ) / G.D,
     fun m => if G.σ * (monoRateQ G.lam G.ρ m : ℝ) < 0 then
        (Fin.cons B Cf : Space (r + 1)) m *
          Real.exp ((monoRateQ G.lam G.ρ m : ℝ) * (lL + G.σ * G.Δ)) else 0,
     fun m => if G.σ * (monoRateQ G.lam G.ρ m : ℝ) < 0 then 0 else
        (Fin.cons B Cf : Space (r + 1)) m *
          Real.exp ((monoRateQ G.lam G.ρ m : ℝ) * (lR - G.σ * G.Δ)),
     zin, O)

theorem trimRaw_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B l z : X → ℝ} {Cf : X → Space r} {O : X → Space k} {x : X} (c : ℝ)
    (hB : AnalyticAt ℝ B x) (hC : ∀ j, AnalyticAt ℝ (fun x => Cf x j) x)
    (hO : ∀ l, AnalyticAt ℝ (fun x => O x l) x) (hl : AnalyticAt ℝ l x)
    (hz : AnalyticAt ℝ z x) :
    AnalyticAt ℝ (fun x => G.trimRaw (B x) (Cf x) (O x) (l x) (z x) c) x := by
  have he : ∀ q : ℝ, AnalyticAt ℝ (fun x => Real.exp (q * l x)) x := fun q =>
    analyticAt_rexp.comp (analyticAt_const.mul hl)
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
  · refine Fin.addCases (fun m => ?_) (fun l' => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun j => ?_) m
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp only [trimRaw, clockPar, Fin.append_left]
          exact (hB.mul (he _)).mul analyticAt_const
        · simp only [trimRaw, clockPar, Fin.append_left, Fin.append_right]
          exact analyticAt_const
      · simp only [trimRaw, clockPar, Fin.append_left, Fin.append_right]
        exact (hC j).mul (he _)
    · simp only [trimRaw, clockPar, Fin.append_left, Fin.append_right]
      exact hO l'
  · simp only [trimRaw, Fin.append_right]
    exact hz

theorem kargRaw_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B lL lR zin : X → ℝ} {Cf : X → Space r} {O : X → Space k} {x : X}
    (hB : AnalyticAt ℝ B x) (hC : ∀ j, AnalyticAt ℝ (fun x => Cf x j) x)
    (hO : ∀ l, AnalyticAt ℝ (fun x => O x l) x) (hlL : AnalyticAt ℝ lL x)
    (hlR : AnalyticAt ℝ lR x) (hz : AnalyticAt ℝ zin x) :
    AnalyticAt ℝ (fun x => G.kargRaw (B x) (Cf x) (O x) (lL x) (lR x) (zin x)) x := by
  have hcf : ∀ m, AnalyticAt ℝ (fun x => (Fin.cons (B x) (Cf x) : Space (r + 1)) m) x := by
    intro m
    refine Fin.cases ?_ (fun j => ?_) m
    · simpa using hB
    · simpa using hC j
  refine ((layerEquiv (r + 1) (r + 1) k).symm.toContinuousLinearMap.analyticAt _).comp ?_
  refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ (AnalyticAt.prod ?_ (AnalyticAt.prod hz ?_)))
  · by_cases hD : G.D = 0
    · simp only [hD, div_zero]; exact analyticAt_const
    · exact ((analyticAt_const.mul (hlR.sub hlL)).sub analyticAt_const).div analyticAt_const hD
  · refine AnalyticAt.pi fun m => ?_
    split_ifs
    · exact (hcf m).mul (analyticAt_rexp.comp (analyticAt_const.mul (hlL.add analyticAt_const)))
    · exact analyticAt_const
  · refine AnalyticAt.pi fun m => ?_
    split_ifs
    · exact analyticAt_const
    · exact (hcf m).mul (analyticAt_rexp.comp (analyticAt_const.mul (hlR.sub analyticAt_const)))
  · exact AnalyticAt.pi fun l => hO l

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

/-- Forward trim arguments at a letter base point. -/
def argsF (x : Space (lpDim L0 r k + 4)) : Space (1 + 1 + r + k + 1) :=
  G.trimRaw (rdB L0 r k x) (rdC L0 r k x) (rdO L0 r k x) (Real.log (rdClockL L0 r k i x))
    (rdStateL L0 r k i x) G.cF

/-- Backward trim arguments at a letter base point. -/
def argsB (x : Space (lpDim L0 r k + 4)) : Space (1 + 1 + r + k + 1) :=
  G.trimRaw (rdB L0 r k x) (rdC L0 r k x) (rdO L0 r k x) (Real.log (rdClockR L0 r k j x))
    (rdStateR L0 r k j x) G.cB

/-- Kernel arguments at a letter base point. -/
def kargs (x : Space (lpDim L0 r k + 4)) : LayerPoint G.L.spec :=
  G.kargRaw (rdB L0 r k x) (rdC L0 r k x) (rdO L0 r k x) (Real.log (rdClockL L0 r k i x))
    (Real.log (rdClockR L0 r k j x)) (G.opF.value (G.argsF L0 i x))

theorem argsF_analytic {x : Space (lpDim L0 r k + 4)} (hx : x ∈ posChartSet L0 i j) :
    AnalyticAt ℝ (G.argsF L0 i) x :=
  G.trimRaw_analytic G.cF (rdB_analytic L0 r k x) (fun j' => rdC_analytic L0 r k j' x)
    (fun l => rdO_analytic L0 r k l x)
    ((analyticAt_log hx.2.1).comp (rdClockL_analytic L0 r k i j hx.1))
    (rdStateL_analytic L0 r k i j hx.1)

theorem argsB_analytic {x : Space (lpDim L0 r k + 4)} (hx : x ∈ posChartSet L0 i j) :
    AnalyticAt ℝ (G.argsB L0 j) x :=
  G.trimRaw_analytic G.cB (rdB_analytic L0 r k x) (fun j' => rdC_analytic L0 r k j' x)
    (fun l => rdO_analytic L0 r k l x)
    ((analyticAt_log hx.2.2).comp (rdClockR_analytic L0 r k i j hx.1))
    (rdStateR_analytic L0 r k i j hx.1)

/-- Letter base points whose trim arguments lie in the operation balls and the
admitted inputs. -/
def trimSet : Set (Space (lpDim L0 r k + 4)) :=
  posChartSet L0 i j ∩ ({x | G.argsF L0 i x ∈ ball G.opF.center G.opF.radius ∩ G.C.inputsM} ∩
    {x | G.argsB L0 j x ∈ ball G.opB.center G.opB.radius ∩ G.C.inputsM})

theorem trimSet_open : IsOpen (G.trimSet L0 i j) := by
  have hF : ContinuousOn (G.argsF L0 i) (posChartSet L0 (r := r) (k := k) i j) := fun x hx =>
    (G.argsF_analytic L0 i j hx).continuousAt.continuousWithinAt
  have hB : ContinuousOn (G.argsB L0 j) (posChartSet L0 (r := r) (k := k) i j) := fun x hx =>
    (G.argsB_analytic L0 i j hx).continuousAt.continuousWithinAt
  have h1 := hF.isOpen_inter_preimage (posChartSet_open L0 i j)
    ((isOpen_ball (x := G.opF.center) (ε := G.opF.radius)).inter G.C.inputsM_open)
  have h2 := hB.isOpen_inter_preimage (posChartSet_open L0 i j)
    ((isOpen_ball (x := G.opB.center) (ε := G.opB.radius)).inter G.C.inputsM_open)
  convert h1.inter h2 using 1
  ext x
  simp only [trimSet, mem_inter_iff, mem_setOf_eq, mem_preimage]
  tauto

theorem kargs_analytic {x : Space (lpDim L0 r k + 4)} (hx : x ∈ G.trimSet L0 i j) :
    AnalyticAt ℝ (G.kargs L0 i j) x := by
  have hb : G.argsF L0 i x ∈ ball G.opF.center (2 * G.opF.radius) :=
    ball_subset_ball (by linarith [G.opF.radius_positive]) hx.2.1.1
  exact G.kargRaw_analytic (rdB_analytic L0 r k x) (fun j' => rdC_analytic L0 r k j' x)
    (fun l => rdO_analytic L0 r k l x)
    ((analyticAt_log hx.1.2.1).comp (rdClockL_analytic L0 r k i j hx.1.1))
    ((analyticAt_log hx.1.2.2).comp (rdClockR_analytic L0 r k i j hx.1.1))
    (AnalyticAt.comp (g := G.opF.value) (G.opF.analytic _ hb) (G.argsF_analytic L0 i j hx.1))

/-- Trim and kernel admission. -/
def coreBase : Set (Space (lpDim L0 r k + 4)) :=
  G.trimSet L0 i j ∩ {x | G.kargs L0 i j x ∈ G.M.domain}

theorem coreBase_open : IsOpen (G.coreBase L0 i j) := by
  have hc : ContinuousOn (G.kargs L0 i j) (G.trimSet L0 i j) := fun x hx =>
    (G.kargs_analytic L0 i j hx).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (G.trimSet_open L0 i j) G.M.domain_open

/-- The reversed backward trim at its transfer. -/
def revB (x : Space (lpDim L0 r k + 4)) : ClockPar r k × ℝ :=
  (G.C.rev (blk1 _ 1 (G.argsB L0 j x)), G.opB.value (G.argsB L0 j x))

theorem revB_contOn : ContinuousOn (G.revB L0 j) (G.trimSet L0 i j) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hb : G.argsB L0 j x ∈ ball G.opB.center (2 * G.opB.radius) :=
    ball_subset_ball (by linarith [G.opB.radius_positive]) hx.2.2.1
  have hv : ContinuousAt (fun x => G.opB.value (G.argsB L0 j x)) x :=
    (AnalyticAt.comp (g := G.opB.value) (G.opB.analytic _ hb)
      (G.argsB_analytic L0 i j hx.1)).continuousAt
  have hA : ContinuousAt (G.argsB L0 j) x := (G.argsB_analytic L0 i j hx.1).continuousAt
  have h1 : ContinuousAt (fun x => blk1 _ 1 (G.argsB L0 j x)) x :=
    (blk1 _ 1).continuous.continuousAt.comp hA
  have hrev : (fun x => G.C.rev (blk1 _ 1 (G.argsB L0 j x))) = fun x =>
      clockPar (-cpInc (blk1 _ 1 (G.argsB L0 j x))) G.cB⁻¹
        (fun jj => cpStart (blk1 _ 1 (G.argsB L0 j x)) jj * Real.rpow G.cB (G.C.μ jj))
        (cpOrd (blk1 _ 1 (G.argsB L0 j x))) := by
    funext x
    simp only [ClockFlowData.rev, argsB, trimRaw, blk1_append, cpRatio_clockPar]
  have hcont : Continuous (fun y : ClockPar r k => clockPar (-cpInc y) G.cB⁻¹
      (fun jj => cpStart y jj * Real.rpow G.cB (G.C.μ jj)) (cpOrd y)) := by
    apply continuous_pi
    intro idx
    refine Fin.addCases (fun m => ?_) (fun l => ?_) idx
    · refine Fin.addCases (fun m => ?_) (fun jj => ?_) m
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp only [clockPar, Fin.append_left]
          exact (continuous_apply _).neg
        · simp only [clockPar, Fin.append_left, Fin.append_right]
          exact continuous_const
      · simp only [clockPar, Fin.append_left, Fin.append_right]
        exact (continuous_apply _).mul continuous_const
    · simp only [clockPar, Fin.append_right]
      exact continuous_apply _
  have hfst : ContinuousAt (fun x => G.C.rev (blk1 _ 1 (G.argsB L0 j x))) x := by
    rw [hrev]; exact hcont.continuousAt.comp h1
  exact hfst.prodMk hv

/-- The admitted base of a long letter. -/
def longBase : Set (Space (lpDim L0 r k + 4)) :=
  G.coreBase L0 i j ∩ {x | G.revB L0 j x ∈ G.C.flow.inputs}

theorem longBase_open : IsOpen (G.longBase L0 i j) := by
  have hc : ContinuousOn (G.revB L0 j) (G.coreBase L0 i j) :=
    (G.revB_contOn L0 i j).mono fun x hx => hx.1
  exact hc.isOpen_inter_preimage (G.coreBase_open L0 i j) G.C.flow.inputs_open

/-- The output of a long letter: the backward-trimmed right state. -/
def longOutput (x : Space (lpDim L0 r k + 4)) : ℝ := G.opB.value (G.argsB L0 j x)

theorem longOutput_analytic : AnalyticOnNhd ℝ (G.longOutput L0 j) (G.longBase L0 i j) := by
  intro x hx
  have hb : G.argsB L0 j x ∈ ball G.opB.center (2 * G.opB.radius) :=
    ball_subset_ball (by linarith [G.opB.radius_positive]) hx.1.1.2.2.1
  exact AnalyticAt.comp (g := G.opB.value) (G.opB.analytic _ hb) (G.argsB_analytic L0 i j hx.1.1.1)

/-- The mismatch of a long letter. -/
def longMismatch (x : Space (lpDim L0 r k + 4)) : ℝ :=
  G.longOutput L0 j x - G.M.kernel.transfer (G.kargs L0 i j x)

/-- The presentation of a long letter. -/
def longPresentation : TerminalPresentation (lpDim L0 r k + 4)
    (1 + ((r + 1) + ((r + 1) + (1 + k)))) where
  kernel := G.M.kernel
  arguments := explicitGraph (G.longBase L0 i j) (G.longBase_open L0 i j) (G.kargs L0 i j)
    (fun _ hx => G.kargs_analytic L0 i j hx.1.1)
  argument_admissible := fun _ hx => hx.1.2
  outputCoordinate := G.longOutput L0 j
  output_analytic := G.longOutput_analytic L0 i j
  physicalMismatch := G.longMismatch L0 i j
  mismatch_analytic := fun x hx =>
    (G.longOutput_analytic L0 i j x hx).sub
      ((G.M.transfer_analytic _ hx.1.2).comp (G.kargs_analytic L0 i j hx.1.1))
  tied_identity := fun _ _ => rfl

end LongData

#print axioms LongData.longPresentation

end Hilbert16.BoxKernels
