import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
import Hilbert16.CleanRoom.Tools.RetestAppendReceipts
import Hilbert16.CleanRoom.Tools.RetestCorrectionBox
import Hilbert16.CleanRoom.Tools.RetestCorrectionChronology
/-! # Extending a matched chronology by one pair of instructions

The comparison of two reached positions is rebuilt after one further
matched instruction from the fields at the four positions alone. The
instruction itself enters only through the last entry of the two paths. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D E' D' : Endpoint source} {p : Retention E D} {out : Retention E' D'}

/-- A comparison along admitted regimes, equal samples and equal clocks
give the comparison at one stage. -/
theorem MatchesAlongFree.sameStage {tail : ℕ → ℕ} (cmp : out.MatchesAlongFree)
    (regularTail : StrictMono tail)
    (hit : ∀ a, out.project (D'.anchors.point a) = E'.anchors.point (tail a))
    (clocks : ∀ᶠ a in atTop, D'.index a = E'.index (tail a))
    (arrays : ∀ i, out.arrays i) : out.SameStage tail := by
  have admitted : ∀ᶠ a in atTop, out.FreeAdmitted (D'.anchors.point a) := Eventually.of_forall fun a => by
    unfold FreeAdmitted
    rw [hit a]
    exact ((E'.field.core.real_domain_product _).mp (E'.anchors.admissible _)).2
  exact ⟨regularTail,Eventually.of_forall hit,clocks,cmp.boxAt D'.anchors admitted,arrays⟩

/-- One further matched instruction extends the whole chronological
comparison. The two new positions keep their first position, and their
paths and clocks are those of the appended instruction.
Source: `05-elimination.tex:48–58,256–269`. -/
theorem chronological.append_pair {sub tail : ℕ → ℕ} (chron : p.chronological sub)
    {g : Retention E.first D.first} {u : ℕ → ℕ} (prim : g.Primitive u) (ins : p.sameInsertion g)
    (insertion : p.sameInsertion out) (cmp : out.MatchesAlongFree) (arrays : ∀ i, out.arrays i)
    (regularTail : StrictMono tail)
    (hit : ∀ a, out.project (D'.anchors.point a) = E'.anchors.point (tail a))
    {i j : Instruction} (action : p.step i j)
    (f : Space (E'.n+E'.k) → Space (E.n+E.k)) (h : Space (D'.n+D'.k) → Space (D.n+D.k))
    {s t : ℕ → ℕ} (strict : StrictMono t) (clock : ∀ a, sub (t a) = s (tail a))
    (oldPath : E'.path = Position.append E E.path i f s)
    (newPath : D'.path = Position.append D D.path j h t)
    (oldIndex : E'.index = E.index ∘ s) (newIndex : D'.index = D.index ∘ t)
    (oldFirst : E.first = E'.first) (newFirst : D.first = D'.first) : out.chronological tail := by
  have stage : out.SameStage tail := by
    refine cmp.sameStage regularTail hit ?_ arrays
    filter_upwards [strict.tendsto_atTop.eventually chron.1.2.2.1] with a e
    rw [oldIndex,newIndex,Function.comp_apply,Function.comp_apply,← clock a]
    exact e
  obtain ⟨skip,bound,selected,receipts⟩ := chron.stageReceipts
  have receipts' : out.StageReceipts skip :=
    receipts.append_pair bound selected insertion chron.2.1 sub chron.1 _ _ action f h s t oldPath newPath
  have selected' : skip = 1 → D'.instructions[0]? = some .select := by
    intro one
    unfold Endpoint.instructions
    rw [newPath]
    exact Position.append_preserves_leading_selection (selected one)
  have primitive' : ∃ g' : Retention E'.first D'.first, g'.Primitive u ∧ out.sameInsertion g' := by
    rw [← oldFirst,← newFirst]
    exact ⟨g,prim,⟨ins.1.trans insertion.1.symm,ins.2.1.trans insertion.2.1.symm,
      ins.2.2.1,ins.2.2.2.trans insertion.2.2.2.symm⟩⟩
  obtain ⟨g',prim',ins'⟩ := primitive'
  exact receipts'.chronological_of_primitive stage insertion.2.2.1 bound selected' prim' ins'

#print axioms MatchesAlongFree.sameStage
#print axioms chronological.append_pair

end Hilbert16.CleanRoom.Retention
