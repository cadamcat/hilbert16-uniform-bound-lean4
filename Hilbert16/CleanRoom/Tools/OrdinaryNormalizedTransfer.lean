import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedDomain
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.Tools.OrdinaryBoundPullback
import Hilbert16.CleanRoom.Tools.PhysicalTaylorNormalization
/-! # The tested normalized scalar through the final correction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E H Q : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {V : Segment X I E}

namespace LiftRequest

/-- The normalized directional scalar is still an actual stored
slot before the final correction. Division by the prescribed pure
width is an actual packet formula on this chart. Once the ordinary
bound has been tested there, all later readings of the same real
function have the bound. -/
theorem normalized_bound_after_correction (R : LiftRequest X I L)
    (calculus : Packages.FormulaPacketClosure source)
    (pure : R.width.unit = .const 1) (p : ℕ)
    (prior : H.Earlier X)
    (W : Segment X I Q) (tail : Q.Earlier E)
    (reads : W.InitialReadings) (ret : W.retention=R.retention) (retV : V.retention=R.retention)
    (bound : PacketFormula.BoundedNear Q.anchors.point Q.b (fun x =>
      (H.slots (Fin.last H.d)).value (H.inputAt X prior (W.input x)) /
        R.width.current I (W.atStart x)^p))
    (f : E.Expression)
    (read : ∀ x ∈ E.field.core.realDomain, E.history.value f x =
      (H.slots (Fin.last H.d)).value (H.inputAt X prior (V.input x)) /
        R.width.current I (V.atStart x)^p) :
    PacketFormula.BoundedNear E.anchors.point E.b (E.history.value f) := by
  let j : Fin (X.d+1) := Fin.castLE (Nat.succ_le_succ prior.d_le) (Fin.last H.d)
  have slots := W.retention.d_le.trans W.earlier.d_le
  let j' := W.outputSlot j slots
  let ν := R.width.exponent ∘ Fin.cast W.sameFlag.symm
  let g : Q.Expression := .mul (.base j') (.monomial (-(p • ν)))
  have readG (x) (hx : x ∈ Q.field.core.realDomain) :
      Q.history.value g x = (H.slots (Fin.last H.d)).value (H.inputAt X prior (W.input x)) /
        R.width.current I (W.atStart x)^p := by
    have readSlot : (Q.slots j').value x = (H.slots (Fin.last H.d)).value (H.inputAt X prior (W.input x)) :=
      (W.earlier.slot (W.retention.slot j) j' rfl _ hx).trans
        (((reads _ hx).2.2 j).trans (prior.slot (Fin.last H.d) j rfl _ ((reads _ hx).1)))
    have gamma : monomialValue Q.field ν x = R.width.current I (W.atStart x) := by
      rw [Width.current_of_pure pure]
      exact W.earlier.monomial_back W.sameFlag.symm _ _ hx
    have power : monomialValue Q.field (p • ν) x = monomialValue Q.field ν x ^ p := by
      unfold monomialValue
      simp only [Pi.smul_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,mul_assoc]
      rw [← Finset.mul_sum,← Real.exp_nat_mul]
      congr 1
      ring
    change Q.history.value (.mul (.base j') (.monomial (-(p • ν)))) x = _
    rw [Q.chosen_division_value,readSlot,power,gamma]
  have bounded : PacketFormula.BoundedNear Q.anchors.point Q.b (Q.history.value g) :=
    PacketFormula.BoundedNear.of_domain_eq (P := Q.field) (A := Q.anchors)
      bound (fun _ hx => (readG _ hx).symm)
  obtain ⟨ok,result,pay⟩ := (calculus.1 Q).1 g ⟨trivial,trivial⟩
  have pos := result.2.2.2 bounded
  apply tail.bounded_near_of_read g ok pos
  intro x hx
  rw [readG _ (tail.inside _ hx),read _ hx]
  have expr : W.atStart (Q.inputAt E tail x) = V.atStart x :=
    (congrFun (Endpoint.inputAt_trans W.earlier tail) x).symm
  have physical : W.input (Q.inputAt E tail x) = V.input x := by
    rw [Segment.input,Segment.input,ret,retV,expr]
  rw [physical,expr]

#print axioms normalized_bound_after_correction

end LiftRequest
end Hilbert16.CleanRoom
