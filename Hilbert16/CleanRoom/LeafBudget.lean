import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectionRequest
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.LowerTransfer
import Hilbert16.CleanRoom.OrdinaryJetsValue
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PowerDivisor
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The common accuracy required before a formula

A fixed lower power for the charged monomials determines a
single loss for their reciprocals. The lower map comparison
with that loss paid also supplies the ordinary value estimates
at each of the smaller requests.
Source: `05-elimination.tex:264–281,283–317,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw o a B : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {p : CommonInputs U E R.mode.fresh} {old : J.Earlier U} {proj : CommonInputs J I 1}
  {time : ℕ → ℕ} {h : I.Earlier E}

theorem ordinaryInputJets.weaken (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time)
    (prior : R.ordinaryInputJets h old p proj pw o a)
    (ho : order ≤ o) (ha : accuracy ≤ a) :
    R.ordinaryInputJets h old p proj pw order accuracy := by
  intro Z tail fixed j
  exact (prior Z tail fixed j).of_le ho ha (equation.current_units calculus tail)

def leafAccuracy (B o a : ℕ) := a + reciprocalLoss (B + 5) o

theorem leafAccuracy.covers (large : pw < a) :
    divisorAccuracy pw B o a ≤ leafAccuracy B o a := by
  have move : (B + 4 + 1) * (o + 1) ≤ (B + 5 + 1) * (o + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  unfold divisorAccuracy leafAccuracy reciprocalLoss
  omega

theorem leafAccuracy.lower (B o a : ℕ) :
    B + 2 + (B + 2 + a) + 1 + 1 + 1 ≤ leafAccuracy B o a := by
  have step : B + 5 + 1 ≤ (B + 5 + 1) * (o + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos o)
  unfold leafAccuracy reciprocalLoss
  omega

theorem leafAccuracy.ge (B o a : ℕ) : a ≤ leafAccuracy B o a := Nat.le_add_right _ _

theorem ordinaryInputJets.charged (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time)
    (prior : R.ordinaryInputJets h old p proj pw (o + 1) (leafAccuracy B o a)) :
    R.ordinaryInputs h old p proj (B + 2 + (B + 2 + a) + 1 + 1) :=
  (prior.weaken calculus equation le_rfl (leafAccuracy.lower B o a)).inputs calculus equation

#print axioms ordinaryInputJets.weaken
#print axioms leafAccuracy.covers
#print axioms leafAccuracy.lower
#print axioms ordinaryInputJets.charged

end Hilbert16.CleanRoom.LiftRequest
