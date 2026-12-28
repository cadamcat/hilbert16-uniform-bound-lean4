import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledFactorCoverage
import Hilbert16.CleanRoom.Calculus.ScheduledMemberEntry
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionParents
import Hilbert16.CleanRoom.Calculus.ScheduledZeroEntries
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
/-! # The finite union of old requests at the entering band

Each active member can use all of its own fixed factors and the
announcements at its earlier labels. Old requests are already paid.
A fresh transition lies at or beyond the entering band, and every
transition which it requires is on the very same band.
Source: `03-separation.tex:132–147,191–205,1207–1255`,
`04-calculus.tex:95–109,141–158,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k v N : ℕ} {b : Space n} {c : Space N}
  {W items : Fin v → PacketRequest m n k b} {x e : Fin v}
  {Q : PacketRequest m N k c} {r : ℕ} {K : Fin v → MemberKept m v} {part : Set (Fin v)}

def entryItems (W : PacketRequest m n k b) : ItemSet m where
  labels := W.labels
  uses := W.domainUses
  transitions := W.transitions

theorem KeptItems.reservedAt (before : ∀ I, (KeptItems.ofMembers K).Asked W part x I → I.In Q)
    (he : e ∈ part) : (K e).ReservedAt x (W e) Q := by
  classical
  have base := before _ .base
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun y hy => before _ (.label he hy)⟩
  · intro l hl
    exact base.labels (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hl⟩)
  · intro w hw
    exact base.uses w (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hw⟩)
  · intro t ht
    exact base.transitions t (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, ht⟩)
  · intro ρ hρ
    exact base.radii ρ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hρ⟩)

theorem KeptItems.selectedEntry (before : ∀ I, (KeptItems.ofMembers K).Asked W part x I → I.In Q)
    (pay : ∀ e ∈ part, (K e).ReservedAt x (W e) Q → (K e).AtEntry x (withZeroLabels (W e)) Q r)
    (enter : ∀ e ∈ part, (entryItems (items e)).AtEntry (W e) r)
    (prior : ∀ e ∈ part, ∀ t ∈ (items e).transitions, t.band.val < r → t ∈ (W e).transitions)
    {I : ItemSet m} (asked : (KeptItems.ofMembers K).Asked items part x I) :
    I.AtEntry Q r ∧ ∀ t ∈ I.transitions, t.band.val < r → t ∈ Q.transitions := by
  have old {I : ItemSet m} (h : (KeptItems.ofMembers K).Asked W part x I) :
      I.AtEntry Q r ∧ ∀ t ∈ I.transitions, t.band.val < r → t ∈ Q.transitions :=
    ⟨(before _ h).atEntry, fun t ht _ => (before _ h).transitions t ht⟩
  have member (e) (he : e ∈ part) := pay e he (reservedAt before he)
  cases asked with
  | base => exact old .base
  | @label e he y mem =>
    by_cases earlier : y ∈ (W e).labels
    · exact old (.label he earlier)
    have deep : r < y.2.1.val :=
      lt_of_not_ge fun le => earlier ((enter e he).labels y mem (Or.inl le))
    refine ⟨(member e he).label y deep ((enter e he).laterLabels y mem earlier deep).zeroed, ?_⟩
    simp only [KeptItems.ofMembers, (K e).label_free, List.not_mem_nil, false_implies, implies_true]
  | @use e he w mem =>
    by_cases earlier : w ∈ (W e).domainUses
    · exact old (.use he earlier)
    have deep : r ≤ w.owner.val :=
      le_of_not_gt fun lt => earlier ((enter e he).uses w mem (Or.inl lt))
    refine ⟨(member e he).use w (use_prefix_or_zero ((enter e he).laterUses _ mem earlier deep)), ?_⟩
    simp only [KeptItems.ofMembers, (K e).use_free, List.not_mem_nil, false_implies, implies_true]
  | @transition e he t mem =>
    by_cases earlier : t ∈ (W e).transitions
    · exact old (.transition he earlier)
    have deep : r ≤ t.band.val := le_of_not_gt fun lt => earlier (prior e he t mem lt)
    refine ⟨(member e he).transition t deep ((enter e he).transitions t mem earlier deep).zeroed, ?_⟩
    intro t' ht' lt
    rw [(KeptItems.ofMembers K).band e x t t' ht'] at lt
    exact (not_lt_of_ge deep lt).elim

#print axioms KeptItems.reservedAt
#print axioms KeptItems.selectedEntry

end Hilbert16.CleanRoom.Series
