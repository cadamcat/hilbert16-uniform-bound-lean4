import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.PowerAnnuli.Long.LongLayer
import Hilbert16.PowerAnnuli.Long.LongMain
import Hilbert16.PowerAnnuli.Long.StepRev
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogLetter
/-!
# Long annular letters: presentations

A long letter of annulus data with time power one reads the logarithms of the
four chart slots. It trims a fixed logarithmic clock length `Δ` at both ends
by short passages (one bounded analytic operation each, computing the
logarithmic state displacement: forward from the left endpoint, backward from
the right endpoint) and runs the one-rate library kernel of a long layer spec
between them, normalized at the left state. The kernel arguments are the
trimmed rate, the decaying monomials at the trimmed ends, the forward-trimmed
normalized state and the ordinary block with the profile constants; the
output is the normalized backward-trimmed right state.
Source: 10-terminal.tex:160-194, 430-468.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {r k : ℕ}

/-- The data of a long annular letter: room data, orientation, trim length,
the two trim operations and a layer room of the spec at a center. -/
structure LongLetterData (r k : ℕ) where
  W : LongRoom r k
  σ : ℝ
  Δ : ℝ
  opF : BoundedAnalyticOperation (1 + 1 + r + k)
  opB : BoundedAnalyticOperation (1 + 1 + r + k)
  cc : ℝ × Space k × Space r
  hcc : cc ∈ W.centerSet
  M : LayerRoom (W.layerAt σ cc hcc).spec

namespace LongLetterData

variable (G : LongLetterData r k)

/-- The layer spec of the letter. -/
abbrev spec : LayerSpec := (G.W.layerAt G.σ G.cc G.hcc).spec

/-- Packed trim arguments from the field block, a logarithmic clock `l`, a
logarithmic state `v` and a clock ratio `c`. -/
def trimRaw (B : ℝ) (χ : Space r) (O : Space k) (l v c : ℝ) : ClockPar r k :=
  clockPar (B * Real.exp (l + G.W.e * v)) c
    (fun j => χ j * Real.exp ((G.W.aq j : ℝ) * l + G.W.β j * v)) O

/-- The forward and backward clock ratios of the trims. -/
def cF : ℝ := Real.exp (G.σ * G.Δ)
def cB : ℝ := Real.exp (-(G.σ * G.Δ))

/-- Kernel arguments from the field block, the left logarithmic clock and
state, the right logarithmic clock and the trimmed input state. -/
def kargRaw (B : ℝ) (χ : Space r) (O : Space k) (lL vL lR yin : ℝ) : LayerPoint G.spec :=
  longPoint (G.W.layerAt G.σ G.cc G.hcc) G.W.aq G.W.e G.W.β (lmDen G.W.aq) G.σ B χ O
    (lL + G.σ * G.Δ) (lR - G.σ * G.Δ) vL yin

theorem trimRaw_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B l v : X → ℝ} {χ : X → Space r} {O : X → Space k} {x : X} (c : ℝ)
    (hB : AnalyticAt ℝ B x) (hC : ∀ j, AnalyticAt ℝ (fun x => χ x j) x)
    (hO : ∀ l, AnalyticAt ℝ (fun x => O x l) x) (hl : AnalyticAt ℝ l x)
    (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun x => G.trimRaw (B x) (χ x) (O x) (l x) (v x) c) x := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun m => ?_) (fun l' => ?_) idx
  · refine Fin.addCases (fun m => ?_) (fun j => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · simp only [trimRaw, clockPar, Fin.append_left]
        exact hB.mul (analyticAt_rexp.comp (hl.add (analyticAt_const.mul hv)))
      · simp only [trimRaw, clockPar, Fin.append_left, Fin.append_right]
        exact analyticAt_const
    · simp only [trimRaw, clockPar, Fin.append_left, Fin.append_right]
      exact (hC j).mul (analyticAt_rexp.comp ((analyticAt_const.mul hl).add
        (analyticAt_const.mul hv)))
  · simp only [trimRaw, clockPar, Fin.append_right]
    exact hO l'

theorem lmVal_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (aq : Fin r → ℚ) (e : ℝ) (β : Fin r → ℝ) {B l v : X → ℝ} {χ : X → Space r} {x : X}
    (hB : AnalyticAt ℝ B x) (hC : ∀ j, AnalyticAt ℝ (fun x => χ x j) x)
    (hl : AnalyticAt ℝ l x) (hv : AnalyticAt ℝ v x) (i : Fin (r + 1)) :
    AnalyticAt ℝ (fun x => lmVal aq e β (B x) (χ x) (l x) (v x) i) x := by
  have hE : AnalyticAt ℝ (fun x => Real.exp ((lmRate aq i : ℝ) * l x + lmSexp e β i * v x)) x :=
    analyticAt_rexp.comp ((analyticAt_const.mul hl).add (analyticAt_const.mul hv))
  refine AnalyticAt.mul ?_ hE
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [lmCoef] using hB
  · simp only [lmCoef, Fin.cons_succ]
    split_ifs
    · exact analyticAt_const
    · exact hC j

theorem kargRaw_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B lL vL lR yin : X → ℝ} {χ : X → Space r} {O : X → Space k} {x : X}
    (hB : AnalyticAt ℝ B x) (hC : ∀ j, AnalyticAt ℝ (fun x => χ x j) x)
    (hO : ∀ l, AnalyticAt ℝ (fun x => O x l) x) (hlL : AnalyticAt ℝ lL x)
    (hvL : AnalyticAt ℝ vL x) (hlR : AnalyticAt ℝ lR x) (hy : AnalyticAt ℝ yin x) :
    AnalyticAt ℝ (fun x => G.kargRaw (B x) (χ x) (O x) (lL x) (vL x) (lR x) (yin x)) x := by
  refine ((layerEquiv (r + 1) (r + 1) (k + r)).symm.toContinuousLinearMap.analyticAt _).comp ?_
  have h1 : AnalyticAt ℝ (fun x => lL x + G.σ * G.Δ) x := hlL.add analyticAt_const
  have h2 : AnalyticAt ℝ (fun x => lR x - G.σ * G.Δ) x := hlR.sub analyticAt_const
  refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ (AnalyticAt.prod ?_ (AnalyticAt.prod hy ?_)))
  · exact ((analyticAt_const.mul (h2.sub h1)).div analyticAt_const
      (by exact_mod_cast (lmDen_pos G.W.aq).ne'))
  · refine AnalyticAt.pi fun i => ?_
    split_ifs
    · exact lmVal_analytic G.W.aq G.W.e G.W.β hB hC h1 hvL i
    · exact analyticAt_const
  · refine AnalyticAt.pi fun i => ?_
    split_ifs
    · exact analyticAt_const
    · exact lmVal_analytic G.W.aq G.W.e G.W.β hB hC h2 hvL i
  · refine AnalyticAt.pi fun idx => ?_
    refine Fin.addCases (fun l => ?_) (fun j => ?_) idx
    · simp only [Fin.append_left]; exact hO l
    · simp only [Fin.append_right, lmConst]
      split_ifs
      · exact (hC j).mul (analyticAt_rexp.comp (analyticAt_const.mul hvL))
      · exact analyticAt_const

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

/-- Letter base points over both charts with positive chart slots. -/
def posSet : Set (Space (lpDim L0 r k + 4)) :=
  chartSet L0 r k i j ∩ {x | 0 < rdClockL L0 r k i x ∧ 0 < rdStateL L0 r k i x ∧
    0 < rdClockR L0 r k j x ∧ 0 < rdStateR L0 r k j x}

theorem posSet_open : IsOpen (posSet L0 (r := r) (k := k) i j) := by
  have hc : ∀ f : Space (lpDim L0 r k + 4) → ℝ, ContinuousOn f (chartSet L0 r k i j) →
      IsOpen (chartSet L0 r k i j ∩ f ⁻¹' Ioi 0) := fun f hf =>
    hf.isOpen_inter_preimage (chartSet_open L0 r k i j) isOpen_Ioi
  have h1 := hc _ fun x hx => (rdClockL_analytic L0 r k i j hx).continuousAt.continuousWithinAt
  have h2 := hc _ fun x hx => (rdStateL_analytic L0 r k i j hx).continuousAt.continuousWithinAt
  have h3 := hc _ fun x hx => (rdClockR_analytic L0 r k i j hx).continuousAt.continuousWithinAt
  have h4 := hc _ fun x hx => (rdStateR_analytic L0 r k i j hx).continuousAt.continuousWithinAt
  convert ((h1.inter h2).inter h3).inter h4 using 1
  ext x
  simp only [posSet, mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Ioi]
  tauto

/-- The four logarithmic chart readings. -/
def lgL (x : Space (lpDim L0 r k + 4)) : ℝ := Real.log (rdClockL L0 r k i x)
def lvL (x : Space (lpDim L0 r k + 4)) : ℝ := Real.log (rdStateL L0 r k i x)
def lgR (x : Space (lpDim L0 r k + 4)) : ℝ := Real.log (rdClockR L0 r k j x)
def lvR (x : Space (lpDim L0 r k + 4)) : ℝ := Real.log (rdStateR L0 r k j x)

theorem lg_analytic {x : Space (lpDim L0 r k + 4)} (hx : x ∈ posSet L0 i j) :
    AnalyticAt ℝ (lgL L0 (r := r) (k := k) i) x ∧ AnalyticAt ℝ (lvL L0 (r := r) (k := k) i) x ∧
      AnalyticAt ℝ (lgR L0 (r := r) (k := k) j) x ∧ AnalyticAt ℝ (lvR L0 (r := r) (k := k) j) x :=
  ⟨(analyticAt_log hx.2.1).comp (rdClockL_analytic L0 r k i j hx.1),
    (analyticAt_log hx.2.2.1).comp (rdStateL_analytic L0 r k i j hx.1),
    (analyticAt_log hx.2.2.2.1).comp (rdClockR_analytic L0 r k i j hx.1),
    (analyticAt_log hx.2.2.2.2).comp (rdStateR_analytic L0 r k i j hx.1)⟩

/-- Forward trim arguments at a letter base point. -/
def argsF (x : Space (lpDim L0 r k + 4)) : ClockPar r k :=
  G.trimRaw (rdB L0 r k x) (rdC L0 r k x) (rdO L0 r k x) (lgL L0 i x) (lvL L0 i x) G.cF

/-- Backward trim arguments at a letter base point. -/
def argsB (x : Space (lpDim L0 r k + 4)) : ClockPar r k :=
  G.trimRaw (rdB L0 r k x) (rdC L0 r k x) (rdO L0 r k x) (lgR L0 j x) (lvR L0 j x) G.cB

/-- Kernel arguments at a letter base point. -/
def kargs (x : Space (lpDim L0 r k + 4)) : LayerPoint G.spec :=
  G.kargRaw (rdB L0 r k x) (rdC L0 r k x) (rdO L0 r k x) (lgL L0 i x) (lvL L0 i x)
    (lgR L0 j x) (G.opF.value (G.argsF L0 i x))

theorem argsF_analytic {x : Space (lpDim L0 r k + 4)} (hx : x ∈ posSet L0 i j) :
    AnalyticAt ℝ (G.argsF L0 i) x := by
  obtain ⟨h1, h2, -, -⟩ := lg_analytic L0 i j hx
  exact G.trimRaw_analytic G.cF (rdB_analytic L0 r k x) (fun j' => rdC_analytic L0 r k j' x)
    (fun l => rdO_analytic L0 r k l x) h1 h2

theorem argsB_analytic {x : Space (lpDim L0 r k + 4)} (hx : x ∈ posSet L0 i j) :
    AnalyticAt ℝ (G.argsB L0 j) x := by
  obtain ⟨-, -, h3, h4⟩ := lg_analytic L0 i j hx
  exact G.trimRaw_analytic G.cB (rdB_analytic L0 r k x) (fun j' => rdC_analytic L0 r k j' x)
    (fun l => rdO_analytic L0 r k l x) h3 h4

/-- Letter base points whose trim arguments lie in the operation balls. -/
def trimSet : Set (Space (lpDim L0 r k + 4)) :=
  posSet L0 i j ∩ ({x | G.argsF L0 i x ∈ ball G.opF.center G.opF.radius} ∩
    {x | G.argsB L0 j x ∈ ball G.opB.center G.opB.radius})

theorem trimSet_open : IsOpen (G.trimSet L0 i j) := by
  have hF : ContinuousOn (G.argsF L0 i) (posSet L0 (r := r) (k := k) i j) := fun x hx =>
    (G.argsF_analytic L0 i j hx).continuousAt.continuousWithinAt
  have hB : ContinuousOn (G.argsB L0 j) (posSet L0 (r := r) (k := k) i j) := fun x hx =>
    (G.argsB_analytic L0 i j hx).continuousAt.continuousWithinAt
  have h1 := hF.isOpen_inter_preimage (posSet_open L0 i j) (isOpen_ball (x := G.opF.center) (ε := G.opF.radius))
  have h2 := hB.isOpen_inter_preimage (posSet_open L0 i j) (isOpen_ball (x := G.opB.center) (ε := G.opB.radius))
  convert h1.inter h2 using 1
  ext x
  simp only [trimSet, mem_inter_iff, mem_setOf_eq, mem_preimage]
  tauto

theorem opF_analytic {x : Space (lpDim L0 r k + 4)} (hx : x ∈ G.trimSet L0 i j) :
    AnalyticAt ℝ (fun x => G.opF.value (G.argsF L0 i x)) x := by
  have hb : G.argsF L0 i x ∈ ball G.opF.center (2 * G.opF.radius) :=
    ball_subset_ball (by linarith [G.opF.radius_positive]) hx.2.1
  exact AnalyticAt.comp (g := G.opF.value) (G.opF.analytic _ hb) (G.argsF_analytic L0 i j hx.1)

theorem opB_analytic {x : Space (lpDim L0 r k + 4)} (hx : x ∈ G.trimSet L0 i j) :
    AnalyticAt ℝ (fun x => G.opB.value (G.argsB L0 j x)) x := by
  have hb : G.argsB L0 j x ∈ ball G.opB.center (2 * G.opB.radius) :=
    ball_subset_ball (by linarith [G.opB.radius_positive]) hx.2.2
  exact AnalyticAt.comp (g := G.opB.value) (G.opB.analytic _ hb) (G.argsB_analytic L0 i j hx.1)

theorem kargs_analytic {x : Space (lpDim L0 r k + 4)} (hx : x ∈ G.trimSet L0 i j) :
    AnalyticAt ℝ (G.kargs L0 i j) x := by
  obtain ⟨h1, h2, h3, -⟩ := lg_analytic L0 i j hx.1
  exact G.kargRaw_analytic (rdB_analytic L0 r k x) (fun j' => rdC_analytic L0 r k j' x)
    (fun l => rdO_analytic L0 r k l x) h1 h2 h3 (G.opF_analytic L0 i j hx)

/-- The admitted base of a long letter. -/
def longBase : Set (Space (lpDim L0 r k + 4)) :=
  G.trimSet L0 i j ∩ {x | G.kargs L0 i j x ∈ G.M.domain}

theorem longBase_open : IsOpen (G.longBase L0 i j) := by
  have hc : ContinuousOn (G.kargs L0 i j) (G.trimSet L0 i j) := fun x hx =>
    (G.kargs_analytic L0 i j hx).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (G.trimSet_open L0 i j) G.M.domain_open

/-- The output of a long letter: the backward-trimmed right state, normalized
at the left state. -/
def longOutput (x : Space (lpDim L0 r k + 4)) : ℝ :=
  lvR L0 j x - lvL L0 i x + G.opB.value (G.argsB L0 j x)

theorem longOutput_analytic : AnalyticOnNhd ℝ (G.longOutput L0 i j) (G.longBase L0 i j) := by
  intro x hx
  obtain ⟨-, h2, -, h4⟩ := lg_analytic L0 i j hx.1.1
  exact (h4.sub h2).add (G.opB_analytic L0 i j hx.1)

/-- The mismatch of a long letter. -/
def longMismatch (x : Space (lpDim L0 r k + 4)) : ℝ :=
  G.longOutput L0 i j x - G.M.kernel.transfer (G.kargs L0 i j x)

/-- The presentation of a long letter. -/
def longPresentation : TerminalPresentation (lpDim L0 r k + 4)
    (1 + ((r + 1) + ((r + 1) + (1 + (k + r))))) where
  kernel := G.M.kernel
  arguments := explicitGraph (G.longBase L0 i j) (G.longBase_open L0 i j) (G.kargs L0 i j)
    (fun _ hx => G.kargs_analytic L0 i j hx.1)
  argument_admissible := fun _ hx => hx.2
  outputCoordinate := G.longOutput L0 i j
  output_analytic := G.longOutput_analytic L0 i j
  physicalMismatch := G.longMismatch L0 i j
  mismatch_analytic := fun x hx =>
    (G.longOutput_analytic L0 i j x hx).sub
      ((G.M.transfer_analytic _ hx.2).comp (G.kargs_analytic L0 i j hx.1))
  tied_identity := fun _ _ => rfl

end LongLetterData

#print axioms LongLetterData.longPresentation

end Hilbert16.PowerAnnuli
