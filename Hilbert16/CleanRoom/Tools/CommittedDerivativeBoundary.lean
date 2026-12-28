import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AmbientDerivativeRead
import Hilbert16.CleanRoom.Tools.ThicknessCaseAssembly
import Hilbert16.CleanRoom.Tools.UnboundedSection
/-! # The exact derivative-center boundary of a committed block

The active layout identifies the actual projected section of its
completed ambient chart. The derivative-center receipt has that
same final restriction, so the two ambient endpoints coincide.
All stored derivatives and the fresh coordinate can therefore be
read at the committed boundary itself.
Source: `05-elimination.tex:636–659,731–748,870–898`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e count : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V Y J D : Endpoint source} {B : Segment X I V} {C : Segment Y J D}
  {L : Layout B e count}

/-- The active layout already carries the exact section of its
completed chart, including the entire stored scalar tuple. -/
theorem Layout.centerRecords.section (h : L.centerRecords C) : SectionOf V J := by
  obtain ⟨a,prior,dim,dimJ,instr,_,_,_⟩ := h
  exact SectionOf.of_restrict prior instr

namespace Endpoint

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At the actual committed section, the derivative-center ambient
chart is the completed ambient boundary. There is no intervening
store or selection after its regular derivative replacement. -/
theorem DerivativeCenter.at_section {parent l : ℕ} {i : Fin (J.d+1)}
    (h : V.DerivativeCenter J parent i l) (sectionPath : SectionOf V J) :
    Reached source fun Y => ∃ (r a : ℕ) (z : Fin Y.n) (c : Space a) (u : Space 1)
      (before : Y.Earlier V),
      1 < r ∧ 0 < l ∧ (∀ j, 1 ≤ j → j ≤ r → j ∣ l) ∧
      Y.n = a+1 ∧ z.val = a ∧ Y.NormalizedDirection parent z r ∧ J.n = a ∧ i.val = Y.d+1 ∧
      V.instructions = Y.instructions ++
        [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
        Replacement.regular c u 0 ((PacketFormula.deriv (Fin.last a))^[r-1]
          (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)) ∧
      ∀ x ∈ V.field.core.realDomain,
        ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
          (Y.inputAt V before x) = (InputPlace.ordinary a).read (n := V.n) (k := V.k) x := by
  apply Reached.elim h
  intro Y hY
  apply Reached.elim hY
  intro W hW
  obtain ⟨r,a,z,c,u,high,positive,multiple,dim,last,normal,prior,step,ambient,dimJ,slot,stores,sectionEq,_⟩ := hW
  have length : W.path.length = V.path.length := by
    have eq := congrArg List.length (sectionEq.symm.trans sectionPath.2.2.2.2)
    simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] at eq
    omega
  have same : W = V := by
    have read := ambient.atStep_length
    rw [length,V.atStep_length] at read
    exact read.symm
  subst W
  apply Y.reached
  exact ⟨r,a,z,c,u,prior,high,positive,multiple,dim,last,normal,dimJ,slot,stores,
    ambient_derivative_reading c u prior dim last stores⟩

end Endpoint

namespace InductionCases

/-- Every nonempty committed center has the same actual scalar
count and final restriction as the completed ambient block. -/
theorem ThicknessCommitment.section {Z : Endpoint source} {i : Fin (X.d+1)} {j : Fin (Z.d+1)}
    {l : ℕ} {θ : NumericalWidth} {refs : Fin count ↪ Fin (I.n+I.k)} {plan : List (PendingStep I.m I.k)}
    {head : ActiveCenter source} {rest : List (ActiveCenter source)}
    (h : ThicknessCommitment i j l θ B refs plan head rest) : SectionOf V head.augmented := by
  obtain ⟨e,r,layout,_,_,center,_,_,_⟩ := h.1
  exact center.section

#print axioms Layout.centerRecords.section
#print axioms Endpoint.DerivativeCenter.at_section
#print axioms ThicknessCommitment.section

end InductionCases
end Hilbert16.CleanRoom
