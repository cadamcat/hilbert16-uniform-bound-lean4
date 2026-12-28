import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledFactorCoverage
import Hilbert16.CleanRoom.Calculus.ScheduledMemberEntry
import Hilbert16.CleanRoom.Calculus.ScheduledProjectedParents
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedEntry
import Hilbert16.CleanRoom.Calculus.ScheduledZeroEntries
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
/-! # Adding the context reservations of a solved member

Only labels and uses at the context member are added. The same
working orders and the same finite demands still serve all the
members, and the transition lists are unchanged.
Source: `03-separation.tex:132–147,191–205`,
`04-calculus.tex:95–109,356–402,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint

variable {m n k v N : ℕ} {b : Space n} {c : Space N} {W : PacketRequest m n k b}
  {Q : PacketRequest m N k c} {r : ℕ} {I J : ItemSet m} {K : MemberKept m v} {x ctx : Fin v}
  {base : ItemSet m} {more : Bool × PacketLabel m → ItemSet m}

open Classical in
def ItemSet.reserveContext (I J : ItemSet m) (x ctx : Fin v) : ItemSet m :=
  { I with
    labels := I.labels ∪ if x = ctx then J.labels else ∅
    uses := I.uses ++ if x = ctx then J.uses else [] }

theorem ItemSet.In.original (h : (I.reserveContext J x ctx).In Q) : I.In Q :=
  ⟨Finset.subset_union_left.trans h.labels, fun _ mem => h.uses _ (List.mem_append_left _ mem),
    h.transitions, h.radii⟩

theorem ItemSet.In.reservation (h : (I.reserveContext J x ctx).In Q) (eq : x = ctx)
    (free : J.transitions = []) (empty : J.radii = []) : J.In Q := by
  refine ⟨fun _ mem => h.labels (Finset.mem_union_right _ ?_),
    fun _ mem => h.uses _ (List.mem_append_right _ ?_), ?_, ?_⟩
  · rwa [ite_eq_left eq]
  · rwa [ite_eq_left eq]
  · simp [free]
  · simp [empty]

theorem ItemSet.AtEntry.reserveContext (orig : I.AtEntry Q r)
    (extra : x = ctx → J.AtEntry Q r) : (I.reserveContext J x ctx).AtEntry Q r := by
  classical
  by_cases eq : x = ctx
  · refine ⟨?_, ?_, ?_, ?_, orig.transitions⟩
    · intro y mem
      rcases Finset.mem_union.mp mem with old | new
      · exact orig.labels _ old
      · exact (extra eq).labels _ (by rwa [ite_eq_left eq] at new)
    · intro w mem
      rcases List.mem_append.mp mem with old | new
      · exact orig.uses _ old
      · exact (extra eq).uses _ (by rwa [ite_eq_left eq] at new)
    · intro y mem
      rcases Finset.mem_union.mp mem with old | new
      · exact orig.laterLabels _ old
      · exact (extra eq).laterLabels _ (by rwa [ite_eq_left eq] at new)
    · intro w mem
      rcases List.mem_append.mp mem with old | new
      · exact orig.laterUses _ old
      · exact (extra eq).laterUses _ (by rwa [ite_eq_left eq] at new)
  · simpa [ItemSet.reserveContext, eq] using orig

def MemberKept.reserveContext (K : MemberKept m v) (ctx : Fin v) (base : ItemSet m)
    (more : Bool × PacketLabel m → ItemSet m) : MemberKept m v :=
  { K with
    base x := (K.base x).reserveContext base x ctx
    label x y := (K.label x y).reserveContext (more y) x ctx }

theorem MemberKept.Holds.reserveContext (h : K.Holds W x Q)
    (ctx : Fin v) (base : ItemSet m) (more : Bool × PacketLabel m → ItemSet m) :
    (K.reserveContext ctx base more).Holds W x Q := by
  refine ⟨?_, ?_, h.transitions, h.normalizations, h.requirements⟩
  · intro l mem
    rcases h.labels l mem with fixed | tr | ⟨y, hy, seen⟩ | use
    · exact Or.inl (Finset.mem_union_left _ fixed)
    · exact Or.inr (Or.inl tr)
    · exact Or.inr (Or.inr (Or.inl ⟨y, hy, Finset.mem_union_left _ seen⟩))
    · exact Or.inr (Or.inr (Or.inr use))
  · intro w mem
    rcases h.uses w mem with fixed | tr | ⟨y, hy, seen⟩ | use
    · exact Or.inl (List.mem_append_left _ fixed)
    · exact Or.inr (Or.inl tr)
    · exact Or.inr (Or.inr (Or.inl ⟨y, hy, List.mem_append_left _ seen⟩))
    · exact Or.inr (Or.inr (Or.inr use))

theorem MemberKept.ReservedAt.original (paid : (K.reserveContext ctx base more).ReservedAt x W Q) :
    K.ReservedAt x W Q :=
  ⟨ItemSet.In.original (I := K.base x) (J := base) (x := x) (ctx := ctx) paid.base,
    fun y hy => ItemSet.In.original (I := K.label x y) (J := more y) (x := x) (ctx := ctx) (paid.label y hy)⟩

theorem MemberKept.AtEntry.reserveContext (h : K.AtEntry x W Q r)
    (extra : x = ctx → ∀ y : Bool × PacketLabel m, r < y.2.1.val →
      ListedPrefix W r y → (more y).AtEntry Q r) :
    (K.reserveContext ctx base more).AtEntry x W Q r :=
  ⟨fun y deep earlier => (h.label y deep earlier).reserveContext fun eq => extra eq y deep earlier,
    h.use, h.transition⟩

#print axioms MemberKept.Holds.reserveContext
#print axioms MemberKept.ReservedAt.original
#print axioms MemberKept.AtEntry.reserveContext

end Hilbert16.CleanRoom.Series
