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
import Hilbert16.CleanRoom.AnalyticDemand
import Hilbert16.CleanRoom.AnalyticInput
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputChildren
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.FormalArray
/-! # One current scale on a joint analytic evaluation -/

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

open Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {R : PacketRequest M N K c} {t : PacketTest G N c R}
  (E : PacketEvaluation (H.analyticContext ok adm) t)
  (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)
  (same : ∀ i, (args i).lift = E.lift)

include same in
/-- Each child uses the owning logarithm of the context
at every independent derivative order.
Source: `04-calculus.tex:95–109,141–173,280–313`. -/
theorem argument_weight (sign : Bool) (j : Fin M) (i : Fin s) (a : ℝ)
    {z : ℂ} (hz : z ∈ (t.geometry.room sign j).domain)
    (w : List (ComplexDerivativeSlot (N+K))) :
    transitionWeightJet (args i) sign j a w z = transitionWeightJet E sign j a w z := by
  apply transitionWeightJet_congr_logarithm
  intro v
  have eq : (H.cutArgument ok adm i).logarithm sign j j =
      (H.analyticContext ok adm).logarithm sign j j :=
    congrFun (congrFun (congrFun ((H.analytic_inputs fs ok f U adm).1 i).logarithm sign) j) j
  have tag : ((args i).logarithm sign j j).lift = (E.logarithm sign j j).lift := by
    rw [(args i).logarithm_lift,E.logarithm_lift,same i]
  exact liftedEvaluation_jet_agree_fun eq _ _ tag rfl z hz hz v

/-- Select the actual band representative before reading any
factor of the finite sum. Its value uses the current scale.
Source: `04-calculus.tex:141–173,280–313`. -/
def owningRoom (E : PacketEvaluation (H.analyticContext ok adm) t)
    (sign : Bool) (j : Fin M) {z : ℂ} (hz : z ∈ (t.geometry.room sign j).domain) :=
  (exists_band_room E sign j hz).choose

theorem owningRoom_member (sign : Bool) (j : Fin M) {z : ℂ}
    (hz : z ∈ (t.geometry.room sign j).domain) :
    t.input z ∈ (H.owningRoom ok adm E sign j hz).domain :=
  (exists_band_room E sign j hz).choose_spec.1

theorem owning_weight (sign : Bool) (j : Fin M) {z : ℂ}
    (hz : z ∈ (t.geometry.room sign j).domain) (a : ℝ) (w : List (ComplexDerivativeSlot (N+K))) :
    complexIndependentJet w
      (fun x => Complex.exp (-(a : ℂ) * (H.owningRoom ok adm E sign j hz).scaleValue j x))
      (t.input z) = transitionWeightJet E sign j a w z :=
  transitionWeightJet_eq_complexIndependentJet E sign j a w hz _
    (H.owningRoom_member ok adm E sign j hz) (exists_band_room E sign j hz).choose_spec.2.1

#print axioms argument_weight
#print axioms owningRoom_member
#print axioms owning_weight

end Hilbert16.CleanRoom.RawStack
