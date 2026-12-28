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
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PromotionOriginalLimit
import Hilbert16.CleanRoom.Tools.RecursionCenter
/-! # The uniform lower derivatives on a measured center member

The even sum in the actual projected-center history controls every
lower ordinary derivative on the entire real regime of a measured
member. Read the stored sum through the member's exact retained
scalar map, before requesting a more accurate physical replay.
Source: `05-elimination.tex:733–743,836–865`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Z I E : Endpoint source} {i : Fin (X.d+1)} {j : Fin (Z.d+1)} {r l : ℕ}
  {s : ℕ → ℕ} {w : ℕ → ℝ}

/-- The selected center sum of the actual original normalized field
has the uniform lower-derivative estimate at every member input. -/
theorem projected_member_lower_bounds (h : projected X i r Z j l s w)
    (C : Segment Z I E) (hits : C.Hits) (ρ : Space (E.n+E.k) → ℝ) (M : ℕ)
    (bound : ∀ x ∈ E.field.core.realDomain, 0 < ρ x ∧
      |(E.slots (C.outputSlot j hits.slots)).value x| ≤ ρ x ^ (M*(2*l))) :
    Reached source fun Y => ∃ (z : Fin Y.n) (earlier : Y.Earlier Z),
      axis X i r Y z ∧ ∀ x ∈ E.field.core.realDomain, ∀ q < r-1,
        |ambientJet (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
          (Y.inputAt Z earlier (C.input x))| ≤ ρ x ^ (M*(r-q)) := by
  obtain ⟨_,_,_,lpos,multiple,_,raw⟩ := h
  apply Reached.elim raw
  intro Y hY
  apply Reached.elim hY
  intro W hW
  apply Reached.elim hW
  intro J hJ
  obtain ⟨z,j₀,a,b,u,start,step,pick,axis,center,dim,ambient,slot,slot',stored,sectionEq,⟨tail,tailEq,only⟩,read⟩ := hJ
  let earlier := (start.trans step).trans pick
  have sumRead : Z.instructions[Y.instructions.length]? = some (.absorb
      ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))) := by
    rw [tailEq,sectionEq,stored]
    simp only [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self,List.singleton_append]
    rfl
  apply Y.reached
  refine ⟨z,earlier,axis,fun x hx q hq => ?_⟩
  have exactValue := hits.values j x hx
  have centerValue := earlier.stored ((PacketFormula.base (Fin.last Y.d)).centerSum z r l (r-1))
    sumRead j (slot'.trans slot) (C.input x) (hits.inside hx)
  have comparison := (le_abs_self _).trans (bound x hx).2
  rw [exactValue,centerValue] at comparison
  exact PacketFormula.derivative_le_of_coarse (.base (Fin.last Y.d)) z multiple lpos q hq
    (Y.inputAt Z earlier (C.input x)) (bound x hx).1.le M comparison

#print axioms projected_member_lower_bounds

end Hilbert16.CleanRoom.InductionCases
