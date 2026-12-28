import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredReverse
/-! # Values at the assigned reverse slots

Both a base reading and a positive monomial reading are the
Taylor sums before substitution pulled back to the current
domain of the computation.
Source: `05-elimination.tex:264–281,305–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r size depth : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {ν : Fin size → Space J.m}

theorem storedReverse.monomial_value (stored : R.storedReverse h depth ν)
    (same : J.m = I.m) (i : Fin size) :
    ∃ j : Fin (E.d + 1), j.val = I.d + (I.d + 1) + 1 + i.val ∧
      ∀ x ∈ E.field.core.realDomain, (E.slots j).value x =
        reverseTaylor R.augmented.transverseIndex depth (monomialValue I.field (ν i ∘ Fin.cast same.symm))
          (I.inputAt E h x) := by
  obtain ⟨_, w, hw, reads⟩ := stored
  have hw' : w = Fin.cast R.augmented.1.symm (Fin.last J.n) := Fin.ext hw
  subst w
  obtain ⟨j, count, value⟩ := reads.2.1 i
  refine ⟨j, count, fun x hx => ?_⟩
  rw [value x hx, I.history.reverse_value]
  rfl

theorem storedReverse.base_value (stored : R.storedReverse h depth ν) (i : Fin (I.d + 1)) :
    ∃ j : Fin (E.d + 1), j.val = I.d + 1 + i.val ∧
      ∀ x ∈ E.field.core.realDomain, (E.slots j).value x =
        reverseTaylor R.augmented.transverseIndex depth (I.slots i).value (I.inputAt E h x) := by
  obtain ⟨_, w, hw, reads⟩ := stored
  have hw' : w = Fin.cast R.augmented.1.symm (Fin.last J.n) := Fin.ext hw
  subst w
  obtain ⟨j, count, value⟩ := reads.1 i
  refine ⟨j, count, fun x hx => ?_⟩
  rw [value x hx, I.history.reverse_value]
  rfl

#print axioms storedReverse.monomial_value
#print axioms storedReverse.base_value

end Hilbert16.CleanRoom.LiftRequest
