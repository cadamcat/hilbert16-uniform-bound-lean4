import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionData
/-! # Held demands of the selected operands

An old member can occur several times in a finite calculation. Its
later request is the union of the demands of every occurrence and the
original request. Coverage at held joins passes to this union.
Source: `03-separation.tex:115–147,191–205`;
`04-calculus.tex:34–77,223–241,291–313,505–537`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n} {R Q W U : PacketRequest m n k b}

theorem _root_.Hilbert16.Blueprint.HeldItemsCovered.joinInputs (left : HeldItemsCovered R Q) (right : HeldItemsCovered R W) :
    HeldItemsCovered R (joinDemands Q W) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j held l member owner
    exact (Finset.mem_union.mp member).elim (fun h => right.labels j held l h owner)
      (fun h => left.labels j held l h owner)
  · intro j held u member owner
    exact (List.mem_append.mp member).elim (fun h => right.uses j held u h owner)
      (fun h => left.uses j held u h owner)
  · intro j held r member
    exact (Finset.mem_union.mp member).elim (right.normalizations j held r) (left.normalizations j held r)
  · intro j held t member band fresh
    exact (List.mem_append.mp member).elim (fun h => right.transitions j held t h band fresh)
      (fun h => left.transitions j held t h band fresh)
  · intro j held t member band
    exact (List.mem_append.mp member).elim (fun h => right.earlierTransitions j held t h band)
      (fun h => left.earlierTransitions j held t h band)

theorem _root_.Hilbert16.Blueprint.HeldItemsCovered.ofEarlier (held : HeldItemsCovered R Q)
    (paid : R.Refines W) (joins : W.retainedJoins = R.retainedJoins) : HeldItemsCovered W Q := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j present l label owner
    exact paid.1 (held.labels j (joins ▸ present) l label owner)
  · intro j present u use owner
    exact paid.2.2.2.1 u (held.uses j (joins ▸ present) u use owner)
  · intro j present r norm
    exact (held.normalizations j (joins ▸ present) r norm).imp_left fun h => paid.2.2.2.2.2.2.2.1 h
  · intro j present t used band fresh
    exact paid.1 (held.transitions j (joins ▸ present) t used band
      (fun h => fresh (paid.2.2.2.2.2.2.1 t h)))
  · intro j present t used band
    exact paid.2.2.2.2.2.2.1 t (held.earlierTransitions j (joins ▸ present) t used band)

theorem _root_.Hilbert16.Blueprint.HeldEntryPrefixes.ofEarlier (h : HeldEntryPrefixes R Q) (paid : R.Refines W)
    (joins : W.retainedJoins = R.retainedJoins) : HeldEntryPrefixes W Q := by
  intro j hj
  obtain ⟨labels, uses, transitions⟩ := h j (joins ▸ hj)
  have old := (refines_iff.mp paid).2
  exact ⟨fun x mem fresh deep => old.labels (labels x mem (fun hx => fresh (old.labels hx)) deep),
    fun u mem fresh owned later =>
      (uses u mem (fun hu => fresh (old.uses u hu)) owned later).imp_right (fun h => old.labels h),
    fun t mem fresh deep => old.labels (transitions t mem (fun ht => fresh (old.transitions t ht)) deep)⟩

theorem _root_.Hilbert16.Blueprint.HeldEntryPrefixes.joinInputs (h : HeldEntryPrefixes R Q) (g : HeldEntryPrefixes R W) :
    HeldEntryPrefixes R (joinDemands Q W) := by
  intro j hj
  obtain ⟨l, u, t⟩ := h j hj
  obtain ⟨l', u', t'⟩ := g j hj
  refine ⟨fun x mem => ?_, fun x mem => ?_, fun x mem => ?_⟩
  · exact (Finset.mem_union.mp mem).elim (l' x) (l x)
  · exact (List.mem_append.mp mem).elim (u' x) (u x)
  · exact (List.mem_append.mp mem).elim (t' x) (t x)

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint ReserveDraft

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}
  (rule : ListRule V Y G Z g)

/-- The local question at a new scalar is whether its closed demands
keep the already paid part of the operand request. -/
def KeepsHeld : Prop :=
  ∀ (o : rule.Slot) (O R Q : PacketRequest m n k b),
    (rule.Closed R ∧ R.retainedJoins = O.retainedJoins ∧ ListsFixedZeros Z.core R) →
    LaterRequestExtension (O.withItems R) Q → HeldDemandsKept (O.withItems R) Q →
    HeldDemandsKept (O.withItems (rule.need (rule.operand o) R)) (rule.need (rule.operand o) (rule.next Q))

end Hilbert16.CleanRoom.JointGrowth.ListRule
