import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterTerms
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Direction
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CommittedDerivativeBoundary
/-! # The normalized scalar at the actual regular section

The regular chart retains the normalized scalar as a calculated
slot. The center sum contains its even power. Consequently the
lower field tolerance bounds the normalized scalar at the zero
section, while its ordinary derivatives on the regular chart are
bounded. Source: `05-elimination.tex:733–748,870–898`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W J : Endpoint source} {i : Fin (J.d+1)} {parent l : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- Read the calculated normalized scalar and its power in the
center sum at the actual section of this regular chart. -/
theorem DerivativeCenter.regular_slot_bound (h : W.DerivativeCenter J parent i l) (sec : SectionOf W J) :
    ∃ (f : Fin (W.d+1)) (p : ℕ), 1 < p ∧ 0 < l ∧
      (∀ q : ℕ, 1 ≤ q → q ≤ p → q ∣ l) ∧
      Reached source fun Y => ∃ (z : Fin Y.n) (start : Y.Earlier W),
        Y.NormalizedDirection parent z p ∧ f.val = Y.d ∧
        (∀ x ∈ W.field.core.realDomain, (W.slots f).value x =
          (Y.slots (Fin.last Y.d)).value (Y.inputAt W start x)) ∧
        ∀ x ∈ J.field.core.realDomain, ∀ (ρ : ℝ) (M : ℕ),
          0 ≤ ρ → (J.slots i).value x ≤ ρ ^ (M*(2*l)) →
          |(W.slots f).value (W.inputAt J sec.2.2.2.1 x)| ≤ ρ ^ (M*p) := by
  obtain ⟨Tag,M,K,N,d,G,c,Y,A,H,p,a,z,b,u,start,hp,hl,multiple,dim,last,normal,dimJ,slot,steps,read⟩ := h.at_section sec
  let V := H.endpoint
  let f := Fin.castLE (Nat.succ_le_succ start.d_le) (Fin.last V.d)
  let sum := (PacketFormula.base (Fin.last V.d) : PacketFormula (V.d+1) V.n V.m V.k).centerSum z p l (p-1)
  have sumRead : J.instructions[V.instructions.length]? = some (.absorb sum) := by
    rw [sec.2.2.2.2,steps]
    simp only [V,sum,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self,List.cons_append,List.nil_append,List.getElem?_cons_zero]
  refine ⟨f,p,hp,hl,multiple,V.reached _ ⟨z,start,normal,rfl,?_,?_⟩⟩
  · intro x hx
    exact start.slot _ _ rfl x hx
  · intro x hx ρ M nonneg bound
    let prior := start.trans sec.2.2.2.1
    have center := prior.stored sum sumRead i slot x hx
    rw [center] at bound
    have estimate := PacketFormula.derivative_le_of_coarse (.base (Fin.last V.d)) z multiple hl 0 (by omega)
      (V.inputAt J prior x) nonneg M bound
    have map := congrFun (Endpoint.inputAt_trans start sec.2.2.2.1) x
    simp only [Function.comp_apply] at map
    rw [start.slot _ f rfl _ (sec.2.2.2.1.inside _ hx),← map]
    simpa only [List.replicate_zero,ambientJet,PacketFormula.eval,Nat.sub_zero] using estimate

#print axioms DerivativeCenter.regular_slot_bound

end Hilbert16.CleanRoom.Endpoint
