import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ProjectedAxisData
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.UnchangedSuffixInputs
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The common ordinary arguments of the two zero sections

The selected physical ambient chart has the same calculated fields
as the original regular chart. Its section has the same fields as
the old selected projected section. In both cases the ordinary
input map inserts the literal zero at the last coordinate.
Source: `05-elimination.tex:233–245,710–748,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W J Z : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- The selected old zero-section input map and the section of the
physical copy are the same map at every independent input. -/
theorem physical_section_input_read
    {BW : PacketRegimeWitness W.field.core} (HW : StageHistory source W.slots BW)
    {BZ : PacketRegimeWitness Z.field.core} (HZ : StageHistory source Z.slots BZ)
    (sect : SectionOf W J) (sect' : SectionOf HW.endpoint HZ.endpoint)
    (pick : J.Earlier Z) (tail : List Instruction) (steps : Z.instructions = J.instructions ++ tail)
    (only : ∀ c ∈ tail, c = .select) :
    W.inputAt Z (sect.2.2.2.1.trans pick) = HW.endpoint.inputAt HZ.endpoint sect'.2.2.2.1 := by
  obtain ⟨_,dim,same⟩ := pick.sameInputs_of_unchanged tail steps (fun i hi => by rw [only i hi]; trivial)
  obtain ⟨ow,oj,ofree,read,zero⟩ := Endpoint.restrict_inputAt sect.2.2.2.1 sect.2.2.2.2
  obtain ⟨nw,nj,nfree,read',zero'⟩ := Endpoint.restrict_inputAt sect'.2.2.2.1 sect'.2.2.2.2
  have nn : W.n = Z.n+1 := nw
  have kk : W.k = Z.k := nfree
  have sameN : J.n = Z.n := by omega
  have sameK : J.k = Z.k := ofree.symm.trans kk
  funext x i
  rw [Endpoint.inputAt_trans sect.2.2.2.1 pick,Function.comp_apply]
  by_cases eq : i.val = J.n
  · rw [zero _ i eq,zero' _ i (by change i.val = Z.n; omega)]
  · rcases lt_or_gt_of_ne eq with small | large
    · let j : Fin (J.n+J.k) := ⟨i.val,by omega⟩
      have h := read (J.inputAt Z pick x) i j (Or.inl ⟨small,rfl⟩)
      rw [same] at h
      rw [h]
      symm
      apply read'
      left
      change i.val < Z.n ∧ (Fin.cast dim j).val = i.val
      exact ⟨by omega,rfl⟩
    · let j : Fin (J.n+J.k) := ⟨i.val-1,by omega⟩
      have hj : j.val+1 = i.val := by dsimp [j]; omega
      have h := read (J.inputAt Z pick x) i j (Or.inr ⟨large,hj⟩)
      rw [same] at h
      rw [h]
      symm
      apply read'
      right
      change Z.n < i.val ∧ (Fin.cast dim j).val+1 = i.val
      exact ⟨by omega,hj⟩

namespace InductionCases

variable {X Y J' E : Endpoint source} {i : Fin (X.d+1)} {j : Fin (Z.d+1)} {r l : ℕ} {z : Fin Y.n}

/-- Every measured input of the selected lower copy reads the same
original lower coefficient. No comparison of unrelated anchors is
needed. -/
theorem projected_axis_lower_on_selected_fields
    {BW : PacketRegimeWitness W.field.core} (HW : StageHistory source W.slots BW)
    {BZ : PacketRegimeWitness Z.field.core} (HZ : StageHistory source Z.slots BZ)
    (C : Segment HZ.endpoint J' E) (hits : C.Hits)
    (sect : SectionOf W J) (sect' : SectionOf HW.endpoint HZ.endpoint)
    (pick : J.Earlier Z) (tail : List Instruction) (tailSteps : Z.instructions = J.instructions ++ tail)
    (only : ∀ c ∈ tail, c = .select)
    (axisH : axis X i r Y z) (hr : 0 < r)
    (b : Space J.n) (u : Space 1) (dim : Y.n = J.n+1) (slot : j.val = Y.d+1)
    (start : Y.Earlier W)
    (stored : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last J.n))^[r-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (J.n+1) Y.m Y.k)))
    (lpos : 0 < l) (multiple : ∀ t, 1 ≤ t → t ≤ r → t ∣ l)
    (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) (ρ : ℝ) (positive : 0 < ρ) (M : ℕ)
    (bound : |(E.slots (C.outputSlot j hits.slots)).value x| ≤ ρ ^ (M*(2*l))) :
    ∀ q < r,
      |ambientJet (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.inputAt W start (HW.endpoint.inputAt HZ.endpoint sect'.2.2.2.1 (C.input x)))| ≤ ρ ^ (M*(r-q)) := by
  rw [hits.values j x hx] at bound
  have read := physical_section_input_read HW HZ sect sect' pick tail tailSteps only
  have value := projected_axis_lower_at_point axisH hr b u dim slot start sect.2.2.2.1 pick sect stored tail tailSteps
    lpos multiple (C.input x) (hits.inside hx) ρ positive M bound
  intro q hq
  have first := value q hq
  have eq : Y.inputAt Z ((start.trans sect.2.2.2.1).trans pick) (C.input x) =
      Y.inputAt W start (HW.endpoint.inputAt HZ.endpoint sect'.2.2.2.1 (C.input x)) := by
    calc
      _ = Y.inputAt W start (W.inputAt Z (sect.2.2.2.1.trans pick) (C.input x)) :=
        congrFun (Endpoint.inputAt_trans start (sect.2.2.2.1.trans pick)) (C.input x)
      _ = _ := congrArg (Y.inputAt W start) (congrFun read (C.input x))
  exact (congrArg (fun y => |ambientJet (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value y|) eq) ▸ first

end InductionCases

#print axioms physical_section_input_read
#print axioms InductionCases.projected_axis_lower_on_selected_fields

end Hilbert16.CleanRoom
