import Hilbert16.CleanRoom.Calculus.ScheduledTrialLater
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEntry
/-! # The measured continuation at the retained joins

The old request preserves the items of the held domains, including
the entering prefixes of the children. Before selecting the old
working answer, take one minimum over the finite range of orders
and one ordinary neighbourhood for that range.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,223–241,795–869,943–996,1011–1087`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {weight : ℝ} {K : PacketCore Tag F (n + q) (Fin.append b u)}
  {cut : PacketRestriction S.context K} {old : Fin v → FrameAtom K}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P}
  {Gx : SheetGraph Xw L weight} {D : PreparedListAnswerData (V.restrict cut) old g}
  {C' : PacketCore Gx.graph.Lift F n b} {V' : ServedChart C'} {X : SolvedMembers Gx.graph old C'}
  {growth : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}

local notation "Answer" => ScheduledFittedSelection D X V' growth kept
local notation "data" => scheduledSolvedAnswerData D X V' growth kept
local notation "atoms" => SolvedMembers.atom (X.withOperandRoot true) (solvedLists (X.withOperandRoot true) kept)

theorem heldTrialInput (a : Answer) {part : Set (Fin v)} (on : part ⊆ a.2.part)
    (preserve : a.2.working.controls.retainedJoins ≠ ∅ → kept.PreservesEntry k b)
    {R₀ R : ListRequest m n k v b} (same : ∀ e ∈ part, R.items e = R₀.items e)
    (itemGuard : ∀ e ∈ part, HeldItemsCovered (a.2.working.member e) (R.member e))
    (entries : ∀ e ∈ part, HeldEntryPrefixes (a.2.working.member e) (R.member e))
    {need : Fin v → PacketRequest m (n + q) k (Fin.append b u)}
    (holds : ∀ x, kept.Holds (fun e => closeChildren (atoms e).core (R₀.items e)) part x (need x)) :
    ∀ x, let old := (D.working a.2.old).member x
         let next := kept.laterItems (D.working a.2.old) (fun e => closeChildren (atoms e).core (R₀.items e)) part need x
         HeldItemsCovered old next ∧ HeldEntryPrefixes old next := by
  have heldInput (e) (he : e ∈ part) : HeldItemsCovered (a.2.working.member e) (R₀.items e) := by
    rw [← same e he]
    have h := itemGuard e he
    exact ⟨h.labels, h.uses, h.normalizations, h.transitions, h.earlierTransitions⟩
  have prefixInput (e) (he : e ∈ part) : HeldEntryPrefixes (a.2.working.member e) (R₀.items e) := by
    rw [← same e he]
    exact entries e he
  intro x old next
  by_cases free : a.2.working.controls.retainedJoins = ∅
  · exact ⟨HeldItemsCovered.of_joinless (a.2.joins.trans free), HeldEntryPrefixes.of_joinless (a.2.joins.trans free)⟩
  · exact a.2.toRootSolvedAnswerPlanFor.heldRequest (preserve free) on heldInput prefixInput holds x

end Hilbert16.CleanRoom.Series
