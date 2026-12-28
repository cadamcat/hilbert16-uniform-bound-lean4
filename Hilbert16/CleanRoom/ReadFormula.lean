import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SlotValues
/-! # The value of an earlier formula at later independent inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {D E : Endpoint source}
  {p : Position source (E.n + E.k)}

theorem before_instruction (hp : p ∈ E.path) :
    E.instructions[p.before.instructions.length]? = some p.instruction := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
  simp only [instructions, List.length_map, List.getElem?_map, E.ordered i p hi, hi,
    Option.map_some]

theorem Earlier.inside (h : D.Earlier E) (x : Space (E.n + E.k))
    (hx : x ∈ E.field.core.realDomain) :
    D.inputAt E h x ∈ D.field.core.realDomain := by
  rcases h with rfl | ⟨p,hp,rfl⟩
  · simpa [inputAt] using hx
  · rw [inputAt_before hp]
    exact (E.history.chain.reads x hx p hp).1

theorem Earlier.slot (h : D.Earlier E)
    (i : Fin (D.d + 1)) (j : Fin (E.d + 1)) (same : j.val = i.val)
    (x : Space (E.n + E.k)) (hx : x ∈ E.field.core.realDomain) :
    (E.slots j).value x = (D.slots i).value (D.inputAt E h x) := by
  rcases h with rfl | ⟨p,hp,rfl⟩
  · have eq := Fin.ext same
    subst j
    simp [inputAt]
  · obtain ⟨l,hl,value⟩ := (E.history.chain.reads x hx p hp).2.1 i
    rw [inputAt_before hp, show j = l from Fin.ext (same.trans hl.symm)]
    exact value

/-- At the index of a stored formula the value on the final chart
is the earlier calculation applied to the computed suffix.
Source: `05-elimination.tex:48–58,254–269,710–743`. -/
theorem Earlier.stored (h : D.Earlier E)
    (f : PacketFormula (D.d + 1) D.n D.m D.k)
    (atStep : E.instructions[D.instructions.length]? = some (.absorb f))
    (j : Fin (E.d + 1)) (index : j.val = D.d + 1)
    (x : Space (E.n + E.k)) (hx : x ∈ E.field.core.realDomain) :
    (E.slots j).value x = D.history.value f (D.inputAt E h x) := by
  rcases h with rfl | ⟨p,hp,rfl⟩
  · simp at atStep
  · have eq := Option.some.inj ((before_instruction hp).symm.trans atStep)
    obtain ⟨l,hl,value⟩ := (E.history.chain.reads x hx p hp).2.2 f eq
    rw [inputAt_before hp, show j = l from Fin.ext (index.trans hl.symm)]
    exact value

/-- The selected center slot is the even sum of all the
derivatives of the normalized ambient scalar, evaluated at the
actual zero-section inputs. Source: `05-elimination.tex:733–743`. -/
theorem DerivativeCenter.value {U J : Endpoint source} {i : Fin (J.d + 1)} {l parent : ℕ}
    (h : U.DerivativeCenter J parent i l) :
    Reached source fun Y =>
      ∃ (prior : Y.Earlier J) (p : ℕ) (z : Fin Y.n),
        1 < p ∧ 0 < l ∧ (∀ j, 1 ≤ j → j ≤ p → j ∣ l) ∧
        Y.NormalizedDirection parent z p ∧
        ∀ x ∈ J.field.core.realDomain,
          (J.slots i).value x = Y.history.value
            ((PacketFormula.base (Fin.last Y.d)).centerSum z p l (p - 1))
            (Y.inputAt J prior x) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,H,_,_,_,_,_,_,_,_,_,K,p,a,z,b,axis,
    hp,hl,multiple,_,_,normalized,first,second,_,_,idx,steps,cut,_⟩ := h
  let Y := H.endpoint
  let f : PacketFormula (Y.d + 1) Y.n Y.m Y.k :=
    (PacketFormula.base (Fin.last Y.d)).centerSum z p l (p - 1)
  have read : J.instructions[Y.instructions.length]? = some (.absorb f) := by
    rw [cut,steps]
    simp only [Y,f,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self,
      List.cons_append,List.nil_append,List.getElem?_cons_zero]
  have prior : Y.Earlier J := first.trans second
  apply Y.reached
  exact ⟨prior,p,z,hp,hl,multiple,normalized,prior.stored f read i idx⟩

#print axioms Earlier.slot
#print axioms Earlier.stored
#print axioms DerivativeCenter.value

end Hilbert16.CleanRoom.Endpoint
