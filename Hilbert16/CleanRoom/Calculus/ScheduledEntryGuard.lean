import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledFactorCoverage
import Hilbert16.CleanRoom.Calculus.ScheduledHeldItems
import Hilbert16.CleanRoom.Calculus.ScheduledListReservations
import Hilbert16.CleanRoom.Calculus.ScheduledNestedCuts
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledProjectedParents
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedEntry
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionParents
import Hilbert16.CleanRoom.Calculus.ScheduledZeroEntries
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.Retest.PrefixSupport
/-! # The use, label and transition conditions at a retained join

An owned use may occur on a later band or on its parent's fringe.
The prefix at the entering depth is either zero or already listed.
A new transition at that depth has its own parent listed.
Source: `03-separation.tex:132–147,191–205,1207–1255`,
`04-calculus.tex:95–109,141–158,280–304`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {m n k : ℕ} {b : Space n} {R Q : PacketRequest m n k b}

abbrev labelAtDepth (α : PacketLabel m) (d : ℕ) (bound : d ≤ α.1.val) : PacketLabel m :=
  α.atDepth d bound

abbrev enteringPrefix (j : Fin m) (l : PacketLabel m) (deeper : j.val + 1 < l.1.val) :
    PacketLabel m := l.enteringPrefix j deeper

theorem labelAtDepth_ext (y : Bool × PacketLabel m) {d : ℕ} (le : d ≤ y.2.1.val) :
    LabelExtension (y.1, labelAtDepth y.2 d le) y := by
  let p : Fin (m + 1) := ⟨d, le.trans_lt y.2.1.isLt⟩
  have eq : (labelAtDepth y.2 d le).2 = prefixOf p (ofPrefix y.2.1 y.2.2) := by
    change (fun l : Fin p.val => y.2.2 ⟨l.val, l.isLt.trans_le le⟩) = _
    funext l
    rw [prefixOf, ofPrefix_coordinates, dite_eq_left (l.isLt.trans_le le)]
  refine ⟨rfl, le, ?_⟩
  change cut d (ofPrefix y.2.1 y.2.2) = ofPrefix p (labelAtDepth y.2 d le).2
  rw [eq, ofPrefix_prefixOf]

theorem listedPrefix_iff {d : ℕ} {y : Bool × PacketLabel m} (le : d ≤ y.2.1.val) :
    ListedPrefix R d y ↔ (y.1, labelAtDepth y.2 d le) ∈ R.labels := by
  constructor
  · rintro ⟨z, mem, depth, ext⟩
    have eq := (labelAtDepth_ext y le).2.2
    change cut d (ofPrefix y.2.1 y.2.2) = ofPrefix (labelAtDepth y.2 d le).1 (labelAtDepth y.2 d le).2 at eq
    refine ListedPrefix.same (r := d) ⟨z, mem, depth, ext.1, depth.le, ?_⟩ rfl
    change cut z.2.1.val (ofPrefix (labelAtDepth y.2 d le).1 (labelAtDepth y.2 d le).2) = _
    rw [← eq, cut_of_later depth.le, ext.2.2]
  · exact fun mem => ⟨_, mem, rfl, labelAtDepth_ext y le⟩

theorem _root_.Hilbert16.Blueprint.HeldEntryPrefixes.atEntry (h : HeldEntryPrefixes R Q) (held : HeldItemsCovered R Q)
    (j : Fin m) (hj : j ∈ R.retainedJoins) : (entryItems Q).AtEntry R (j.val + 1) := by
  obtain ⟨label, use, step⟩ := h j hj
  refine ⟨held.labels j hj, ?_, ?_, ?_, ?_⟩
  · intro w hw early
    exact held.uses j hj w hw (early.imp_left Nat.le_of_lt_succ)
  · intro y mem fresh deep
    exact (listedPrefix_iff deep.le).mpr (label y mem fresh deep)
  · intro w mem fresh later owned
    refine (listedPrefix_iff (R := withZeroLabels R) (y := (w.sign, w.label)) (min_le_left _ (j.val + 1))).mpr (mem_withZeroLabels.mpr ?_)
    exact (use w mem fresh owned later).symm
  · intro t mem fresh le
    rcases le.eq_or_lt with same | deep
    · exact ⟨signedParent t, held.transitions j hj _ mem same.ge fresh, same.symm,
        rfl, le_rfl, ofPrefix_cut (signedParent t).2.1 (signedParent t).2.2⟩
    · exact (listedPrefix_iff (y := signedParent t) le).mpr (step _ mem fresh deep)

#print axioms listedPrefix_iff
#print axioms HeldEntryPrefixes.atEntry

end Hilbert16.CleanRoom.Series
