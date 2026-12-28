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
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.CompletedComparedSection
import Hilbert16.CleanRoom.Tools.CompletedPairedSection
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Transport
/-! # Matched direct sections read from actual endpoint histories -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W U J K : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- The two direct restrictions of a genuinely matched parent pair
remain a genuine matched pair of lower histories. -/
theorem Retention.paired_section_endpoints (p : Retention W U)
    {sub : ℕ → ℕ} (chron : p.chronological sub)
    (prim : ∃ (g : Retention W.first U.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (old : SectionOf W J) (new : SectionOf U K) :
    ∃ (q : Retention J K), q.LiteralStart sub ∧ q.chronological sub ∧ p.sameInsertion q := by
  obtain ⟨g,u,primitive,insertion⟩ := prim
  let i := Instruction.restrict J.n
  let j := Instruction.restrict K.n
  have left : ActualStep W J i := old.2.2.2.1.actual_single old.2.2.2.2
  have right : ActualStep U K j := new.2.2.2.1.actual_single new.2.2.2.2
  have aux {W U J K : Endpoint source} {i j : Instruction}
      (left : ActualStep W J i) (right : ActualStep U K j)
      (p : Retention W U) (chron : p.chronological sub)
      (prim : ∃ (g : Retention W.first U.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
      (old : i = .restrict J.n) (new : j = .restrict K.n) :
      ∃ (q : Retention J K), q.LiteralStart sub ∧ q.chronological sub ∧ p.sameInsertion q := by
    cases left <;> cases right
    all_goals try (cases old)
    all_goals try (cases new)
    case move.move =>
      rename_i l c M ok points l' c' N ok' points'
      rcases W with ⟨T,M₀,K₀,n₀,d,G,b,Y,B,H⟩
      rcases U with ⟨T',M₁,K₁,n₁,d',G',b',Y',B',H'⟩
      cases M <;> cases N
      all_goals try (cases old)
      all_goals try (cases new)
      case section.section =>
        obtain ⟨g,u,primitive,insertion⟩ := prim
        obtain ⟨q,start,cont,ins,_,_,_⟩ := p.paired_section_start H H' ok ok' points points'
          chron primitive insertion
        exact ⟨q,start,cont,ins⟩
  exact aux left right p chron ⟨g,u,primitive,insertion⟩ rfl rfl

#print axioms Retention.paired_section_endpoints

end Hilbert16.CleanRoom
