import Hilbert16.AnalyticOperations.LiftedComposition
import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticInput
import Hilbert16.CleanRoom.AnalyticLifts
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
/-! # The real determination of an analytic expression on its selected product -/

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

open Hilbert16.AnalyticOperations

variable (x : Space (N+K)) (hx : x ∈ (H.analyticContext ok adm).realDomain)

def argumentCentral (hx : x ∈ (H.analyticContext ok adm).realDomain) (i : Fin s) :
    RepresentativeAt (H.argument ok i).core.central ((Y 0).core.realLift x)
      (fun j => (x j : ℂ)) :=
  let v := (H.argument ok i).core.realCentral x ((H.arguments_inside ok adm i).2.2.2 hx)
  let eq := congrFun ((H.analytic_inputs fs ok f U adm).1 i).lift x
  ⟨v.representative,v.contains,v.same_lift.trans eq⟩

theorem argumentCentral_value (i : Fin s) :
    (H.argumentCentral ok adm x hx i).value = (H.argument ok i).core.realFunction x :=
  (H.argument ok i).core.realFunction_identity x ((H.arguments_inside ok adm i).2.2.2 hx)

theorem argumentCentral_inside :
    (fun i => (H.argumentCentral ok adm x hx i).value) ∈ U := by
  simp only [argumentCentral_value]
  exact (H.analytic_values ok adm x hx).1

def centralAtReal (hx : x ∈ (H.analyticContext ok adm).realDomain) :
    RepresentativeAt (H.analyticCentral ok adm) ((Y 0).core.realLift x)
      (fun j => (x j : ℂ)) :=
  analyticLiftedAt _ _ (analytic_open adm) _ (analytic_function adm) _ _
    (H.argumentCentral ok adm x hx) (H.argumentCentral_inside ok adm x hx)

def analyticReal (x : Space (N+K)) : ℂ :=
  f (fun i => (H.argument ok i).core.realFunction x)

theorem centralAtReal_value :
    (H.centralAtReal ok adm x hx).value = H.analyticReal (f := f) ok x :=
  congrArg f (funext (H.argumentCentral_value ok adm x hx))

theorem analyticReal_analytic :
    AnalyticOnNhd ℝ (H.analyticReal (f := f) ok) (H.analyticContext ok adm).realDomain := by
  intro y hy
  let values := fun z i => (H.argument ok i).core.realFunction z
  have inside : values y ∈ U := (H.analytic_values ok adm y hy).1
  have inner : AnalyticAt ℝ values y :=
    AnalyticAt.pi fun i => (H.argument ok i).core.realFunction_analytic y
      ((H.arguments_inside ok adm i).2.2.2 hy)
  have outer : AnalyticAt ℝ f (values y) := ((analytic_function adm) _ inside).restrictScalars
  exact outer.comp inner

include hx in
/-- Each real representative has the actual contextual mark.
The two raw roots therefore evaluate on the very same argument
tuple as the central representative. Source: `04-calculus.tex:95–109,
197–209,623–652`. -/
theorem analyticRoot_real (sign : Bool) :
    Nonempty (RepresentativeAt (H.zeroRaw ok adm sign (PacketLabel.root M))
      ((Y 0).core.realLift x) (fun j => (x j : ℂ))) := by
  let Z := fun i => (H.argument ok i).core
  have covered (i : Fin s) : Nonempty (RepresentativeAt ((Z i).raw sign (PacketLabel.root M))
      ((Y 0).core.realLift x) (fun j => (x j : ℂ))) := by
    obtain ⟨v⟩ := (Z i).realRawRoot sign x ((H.arguments_inside ok adm i).2.2.2 hx)
    have eq := congrFun ((H.analytic_inputs fs ok f U adm).1 i).lift x
    exact ⟨⟨v.representative,v.contains,v.same_lift.trans eq⟩⟩
  let r := fun i => Classical.choice (covered i)
  have eq : (fun i => (r i).value) = fun i => (H.argumentCentral ok adm x hx i).value :=
    funext fun i => (Z i).root_identity sign _ _ (r i) (H.argumentCentral ok adm x hx i)
  have domain : (fun i => (r i).value) ∈ U := eq.symm ▸ H.argumentCentral_inside ok adm x hx
  exact ⟨analyticLiftedAt _ _ (analytic_open adm) _ (analytic_function adm) _ _ r domain⟩

#print axioms centralAtReal_value
#print axioms analyticReal_analytic
#print axioms analyticRoot_real

end Hilbert16.CleanRoom.RawStack
