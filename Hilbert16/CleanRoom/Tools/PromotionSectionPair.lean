import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SingleChange
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StableStep
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PromotionSelectedSectionComparison
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Transport
/-! # The matched selected zero sections of actual physical parents

The existing lower section fixes the old calculation. Its refined
counterpart can be formed on one common selected physical clock,
with the same primitive insertion and chronological comparison.
Source: `05-elimination.tex:233–269,383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source} (p : Retention E D) {s : ℕ → ℕ}

/-- The immediate lower charts on the cofinal clock of the new
physical test, keeping the previous lower section literally on its
selected clock and the full chronological matched calculation. -/
def SelectedSectionPair (chron : p.chronological s) (J : Endpoint source) : Prop :=
  ∃ (t : ℕ → ℕ) (ht : StrictMono t),
    let u := s ∘ t
    let hu : StrictMono u := chron.1.1.comp ht
    let E' := E.selectAnchors u hu
    let D' := D.selectAnchors t ht
    ∃ (J' K : Endpoint source) (old : SectionOf E' J') (new : SectionOf D' K)
      (q : Retention J' K) (g : Retention E' D'),
      q.Starts id ∧ q.chronological id ∧ p.sameInsertion q ∧ p.sameInsertion g ∧ g.Starts id ∧
      J.SelectedFields J' u ∧
      (∀ i : Fin J'.n, (g.ordinary (Fin.cast old.1.symm i.castSucc)).val = (q.ordinary i).val) ∧
      (g.ordinary (Fin.cast old.1.symm (Fin.last J'.n))).val = K.n

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
private theorem actual_selected_sections {instr : Instruction} (actual : ActualStep E J instr)
    {a : ℕ} (kind : instr = .restrict a) (chron : p.chronological s)
    (primitive : ∃ (g : Retention E.first D.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (calculus : Packages.FormulaPacketClosure source) : p.SelectedSectionPair chron J := by
  cases actual <;> try cases kind
  case move =>
    rename_i l c M ok points
    rcases E with ⟨TE,ME,KE,NE,dE,FE,bE,YE,BE,HE⟩
    cases M <;> try cases kind
    case «section» =>
      have zero : D.b = 0 := by
        funext i
        by_cases kept : i ∈ range p.ordinary
        · obtain ⟨j,rfl⟩ := kept
          exact p.base j
        · exact chron.2.1.2 i kept
      have dim : a+1 ≤ D.n := by
        simpa only [Fintype.card_fin,Nat.add_zero] using Fintype.card_le_of_embedding p.ordinary
      rcases D with ⟨TD,MD,KD,ND,dD,FD,bD,YD,BD,HD⟩
      change bD = 0 at zero
      subst bD
      have positive : 0 < ND := by change a+1 ≤ ND at dim; omega
      obtain ⟨l',eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
      subst ND
      exact selected_section_comparison HE HD p ok points chron primitive calculus

/-- Construct the pair from the actual old immediate restriction and
the given physical refined parent's chronological retest. -/
theorem matched_selected_sections (old : SectionOf E J) (chron : p.chronological s)
    (primitive : ∃ (g : Retention E.first D.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (calculus : Packages.FormulaPacketClosure source) : p.SelectedSectionPair chron J := by
  obtain ⟨read,prior⟩ := Segment.last_instruction old.2.2.2.1 old.2.2.2.2
  have actual := J.each_actual _ _ read
  rw [prior,show J.path.length-1+1 = J.path.length by
    have := Endpoint.one_step_length old.2.2.2.2
    omega,J.atStep_length] at actual
  exact p.actual_selected_sections actual rfl chron primitive calculus

#print axioms matched_selected_sections

end Hilbert16.CleanRoom.Retention
