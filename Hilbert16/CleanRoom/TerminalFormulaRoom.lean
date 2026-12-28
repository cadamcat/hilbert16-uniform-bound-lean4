import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticAdmission
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticEvaluate
import Hilbert16.CleanRoom.AnalyticMargin
import Hilbert16.CleanRoom.AnalyticRepresentatives
import Hilbert16.CleanRoom.AnalyticSampleJets
import Hilbert16.CleanRoom.AnalyticSource
import Hilbert16.CleanRoom.AnalyticTerminal
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageArray
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TerminalGerm
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
/-! # The finite holomorphic formula at each paid terminal sample -/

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

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  {R : PacketRequest M N K c}
  {t : PacketTest G N c (H.inputPlan ok adm laws R).working}
  (E : PacketEvaluation (H.analyticContext ok adm) t)
  (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)
  (fit : H.fitsTerminal ok adm R)
  (same : ∀ i, (args i).lift = E.lift)
  (valid : H.admitsInputs ok adm laws args)

theorem terminal_projection (sign : Bool) (ν : Space M) {z : ℂ}
    (paid : Paid (t.weaken (H.inputPlan ok adm laws R).refines) sign (PacketLabel.leaf M ν) z)
    (fit : H.fitsTerminal ok adm R) :
    ∀ᶠ x in 𝓝 (t.input z), ordinaryProjection x ∈ (H.terminalCoefficient ok adm sign ν).domain := by
  have cont : Continuous (ordinaryProjection (k := K) (n := N)) :=
    continuous_pi fun i => continuous_apply (Fin.castAdd K i)
  have eq : ordinaryProjection (t.input z) = t.ordinary.value z :=
    funext fun i => Fin.append_left (t.ordinary.value z)
      (fun j => Complex.exp (t.path.freeLog z j)) i
  exact cont.continuousAt.eventually ((H.terminalCoefficient ok adm sign ν).domain_open.mem_nhds
    (eq.symm ▸ H.terminal_room ok adm fit ν paid))

/-- The selected ordinary room pays for the actual holomorphic
formula at the full derivative word, even if the corresponding
coefficient vanished by cancellation.
Source: `04-calculus.tex:95–109,128–134,623–652`. -/
theorem analyticEvaluation_leaf_formula (sign : Bool) (ν : Space M) {z : ℂ}
    (paid : Paid (t.weaken (H.inputPlan ok adm laws R).refines) sign (PacketLabel.leaf M ν) z)
    (word : List (ComplexDerivativeSlot (N+K))) :
    ((H.analyticEvaluation ok adm laws E args fit same valid).raw sign
      (PacketLabel.leaf M ν)).jet word z =
    complexIndependentJet word
      (Calculation.holomorphicCoefficient (fun i => (H.argument ok i).core)
        f sign (exponentOfCoordinates M ν) ∘ ordinaryProjection) (t.input z) := by
  rw [H.analyticEvaluation_leaf_jet ok adm laws E args fit same valid sign ν paid]
  refine (complexIndependentJet_eventuallyEq ?_ word).self_of_nhds
  filter_upwards [H.terminal_projection ok adm laws sign ν paid fit] with x hx
  exact H.terminal_formula ok adm sign ν hx

theorem analyticEvaluation_leaf_zero (sign : Bool) {z : ℂ}
    (paid : Paid (t.weaken (H.inputPlan ok adm laws R).refines) sign (PacketLabel.leaf M 0) z)
    (word : List (ComplexDerivativeSlot (N+K))) :
    ((H.analyticEvaluation ok adm laws E args fit same valid).raw sign
      (PacketLabel.leaf M 0)).jet word z =
    complexIndependentJet word (f ∘ H.limitTuple ok ∘ ordinaryProjection) (t.input z) := by
  rw [H.analyticEvaluation_leaf_jet ok adm laws E args fit same valid sign 0 paid]
  refine (complexIndependentJet_eventuallyEq ?_ word).self_of_nhds
  filter_upwards [H.terminal_projection ok adm laws sign 0 paid fit] with x hx
  exact H.terminal_zero_formula ok adm sign hx

#print axioms analyticEvaluation_leaf_formula
#print axioms analyticEvaluation_leaf_zero

end Hilbert16.CleanRoom.RawStack
