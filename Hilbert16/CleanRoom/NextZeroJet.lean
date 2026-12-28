import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LetterTerminal
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SampleLetter
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TerminalBox
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.Retest.FormalArray
/-! # Identification of the next zero-prefix jet, including the last band -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

open Hilbert16.CleanRoom.Refinement Hilbert16.ExponentialMonomial Hilbert16.AnalyticOperations

variable {R : PacketRequest M N K c} {t : PacketTest G N c R}
  (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)

theorem zero_child_eq (j : Fin M) :
    PacketLabel.child j 0 0 = (⟨j.succ,0⟩ : PacketLabel M) := by
  refine congrArg (fun y : Space (j.val+1) => (⟨j.succ,y⟩ : PacketLabel M)) ?_
  funext i
  induction i using Fin.lastCases <;> simp

/-- At the last band the actual paid coefficient agrees
with the ordinary limiting function, for either lateral sign.
The derivative is taken in the independent variables.
Source: `04-calculus.tex:95–109,128–134,540–586`. -/
theorem next_zero_jet (sign : Bool) (j : Fin M) {z : ℂ}
    (paid : Paid t sign ⟨j.succ,0⟩ z)
    (cover : ∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z)
    (room : j.val + 1 = M → t.ordinary.value z ∈ H.terminalBox ok)
    (i : Fin s) (w : List (ComplexDerivativeSlot (N+K))) :
    ((args i).raw sign (PacketLabel.child j 0 0)).jet w z =
      nextZeroPrefixJet (args i) ((H.argument ok i).core.coefficient true 0).value sign j w z := by
  rw [zero_child_eq,nextZeroPrefixJet]
  split
  · rfl
  · rename_i last
    have eq : j.val + 1 = M := by omega
    have e : j.succ = Fin.last M := Fin.ext eq
    rw [e] at paid ⊢
    change Paid t sign (PacketLabel.leaf M 0) z at paid
    have member := room eq
    have onRoom := paid.terminal_letter (args i) (cover i) (interior_subset member i sign).1
    have same := H.terminalBox_eq ok i sign member
    have cont : Tendsto (ordinaryProjection (k := K)) (𝓝 (t.input z)) (𝓝 (t.ordinary.value z)) := by
      rw [← projection_input t z]
      exact (ordinaryProjectionCLM N K).continuous.continuousAt
    apply (paid.letter_jet (args i) (cover i) w).symm.trans
    exact (complexIndependentJet_eventuallyEq
      (onRoom.trans (same.comp_tendsto cont)) w).self_of_nhds

#print axioms next_zero_jet

end Hilbert16.CleanRoom.RawStack
