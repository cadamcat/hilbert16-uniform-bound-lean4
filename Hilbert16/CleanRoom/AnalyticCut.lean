import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticInput
import Hilbert16.CleanRoom.AnalyticProduct
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageArray
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TargetProduct
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
/-! # The common chart selected for the analytic tuple -/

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

def argument (i : Fin s) := (H.packet (fs i)).get (ok i)

def ordinaryRoom (adm : Stage.wellFormed Y B (.analytic s f U fs)) : Set (Space N) :=
  ball c (H.analytic_input_room ok adm).choose

def freeRoom (adm : Stage.wellFormed Y B (.analytic s f U fs)) : Set (Space K) :=
  (H.analytic_input_room ok adm).choose_spec.choose

theorem context_inside : Inside (Y 0).core (H.ordinaryRoom ok adm) (H.freeRoom ok adm) :=
  (H.analytic_input_room ok adm).choose_spec.choose_spec.2.2.2.1

theorem arguments_inside (i : Fin s) :
    Inside (H.argument ok i).core (H.ordinaryRoom ok adm) (H.freeRoom ok adm) :=
  (H.analytic_input_room ok adm).choose_spec.choose_spec.2.2.2.2.1 i

def analyticContext (adm : Stage.wellFormed Y B (.analytic s f U fs)) :=
  recut (Y 0).core _ _ (H.context_inside ok adm)

def cutArgument (adm : Stage.wellFormed Y B (.analytic s f U fs)) (i : Fin s) :=
  recut (H.argument ok i).core _ _ (H.arguments_inside ok adm i)

theorem context_restriction : PacketRestriction (Y 0).core (H.analyticContext ok adm) :=
  Target.FreeTails.restriction (C := (Y 0).core) (W := H.freeRoom ok adm)
    (H.analytic_input_room ok adm).choose_spec.choose_spec.2.1 (H.context_inside ok adm)

theorem argument_restriction (i : Fin s) :
    PacketRestriction (H.argument ok i).core (H.cutArgument ok adm i) :=
  Target.FreeTails.restriction (C := (H.argument ok i).core) (W := H.freeRoom ok adm)
    ((H.analytic_input_room ok adm).choose_spec.choose_spec.2.2.1 i) (H.arguments_inside ok adm i)

/-- The only extra data needed for this tuple are the restriction
laws of the actual arguments on their calculated product. All
lifts, including their values off this product, are the original
ones. Source: `04-calculus.tex:95–109,223–241,623–652`. -/
def analyticTuple (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i)) :
    PacketTuple (H.analyticContext ok adm) s :=
  tuple (Y 0).core _ _ (fun i => (H.argument ok i).core)
    (H.analytic_inputs fs ok f U adm).1 (H.arguments_inside ok adm)
    (H.context_inside ok adm) laws

theorem analytic_values (x : Space (N+K)) (hx : x ∈ (H.analyticContext ok adm).realDomain) :
    let values := fun i => (H.argument ok i).core.realFunction x
    values ∈ U ∧ (H.value (.analytic s f U fs) x : ℂ) = f values :=
  (H.analytic_input_room ok adm).choose_spec.choose_spec.2.2.2.2.2 x hx

theorem analytic_open (adm : Stage.wellFormed Y B (.analytic s f U fs)) : IsOpen U := by
  unfold Stage.wellFormed at adm
  rw [PacketFormula.Admissible] at adm
  exact adm.1

theorem analytic_function (adm : Stage.wellFormed Y B (.analytic s f U fs)) :
    AnalyticOnNhd ℂ f U := by
  unfold Stage.wellFormed at adm
  rw [PacketFormula.Admissible] at adm
  exact adm.2.1

#print axioms analyticTuple
#print axioms analytic_values
#print axioms context_restriction
#print axioms argument_restriction

end Hilbert16.CleanRoom.RawStack
