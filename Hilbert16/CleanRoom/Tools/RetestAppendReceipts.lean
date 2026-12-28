import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
/-! # Appending a pair of instructions to the matched position receipts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D E' D' : Endpoint source} {p : Retention E D} {out : Retention E' D'} {skip : ℕ}

/-- The receipt list depends only on the predecessor fields and the
instruction, so the two actual appended input maps and clocks may have
arbitrary types compatible with their own reached endpoints. -/
theorem StageReceipts.append_pair (receipts : p.StageReceipts skip)
    (bound : skip ≤ 1) (selected : skip = 1 → D.instructions[0]? = some .select)
    (ins : p.sameInsertion out) (oldPassive : p.Passive)
    (sub : ℕ → ℕ) (stage : p.SameStage sub)
    (i j : Instruction) (step : p.step i j)
    (f : Space (E'.n+E'.k) → Space (E.n+E.k)) (g : Space (D'.n+D'.k) → Space (D.n+D.k))
    (s t : ℕ → ℕ)
    (oldPath : E'.path = Position.append E E.path i f s)
    (newPath : D'.path = Position.append D D.path j g t) : out.StageReceipts skip := by
  have drop := Position.drop_leading_selection_append (E := D) (instruction := j) (f := g) (clock := t) bound selected
  unfold StageReceipts
  rw [oldPath,newPath,drop]
  let past := fun x : Position source (E.n+E.k) =>
    (⟨x.before,x.instruction,x.input ∘ f,x.index ∘ s⟩ : Position source (E'.n+E'.k))
  let future := fun x : Position source (D.n+D.k) =>
    (⟨x.before,x.instruction,x.input ∘ g,x.index ∘ t⟩ : Position source (D'.n+D'.k))
  change List.Forall₂ _ (E.path.map past ++ [⟨E,i,f,s⟩])
    ((D.path.drop skip).map future ++ [⟨D,j,g,t⟩])
  apply List.rel_append
  · apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    apply receipts.imp
    rintro old new ⟨r,h,matched,keep,action⟩
    exact ⟨r,h,matched,⟨keep.1.trans ins.1.symm,keep.2.1.trans ins.2.1.symm,keep.2.2.1,
      keep.2.2.2.trans ins.2.2.2.symm⟩,action⟩
  · apply List.Forall₂.cons _ (List.Forall₂.nil)
    exact ⟨p,sub,stage,⟨ins.1.symm,ins.2.1.symm,oldPassive,ins.2.2.2.symm⟩,step⟩

#print axioms StageReceipts.append_pair

end Hilbert16.CleanRoom.Retention
