import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticGuard
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledCloseChildren
import Hilbert16.CleanRoom.Calculus.ScheduledEntryGuard
import Hilbert16.CleanRoom.Calculus.ScheduledMemberPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledProjectedParents
import Hilbert16.CleanRoom.Calculus.ScheduledRequestTransfer
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionParents
import Hilbert16.Retest.PrefixSupport
/-! # The finite transitions read by a regular analytic operation

Each factor transition stays on the output band, even though its
budget grows. The projected parent is a Taylor factor of the
announced prefix. A new child reads only the fringe of this same
transition and has the same entering prefix.
Source: `03-separation.tex:132–147,191–205`,
`04-calculus.tex:245–306,417–429,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.Series
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {R Q : PacketRequest m n k b}
  {t T : TransitionRequest m} {u : PacketDomainUse m}

theorem memberTransition_band (mem : T ∈ memberTransitions A t) : T.band = t.band := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  rfl

theorem memberTransition_atEntry (mem : T ∈ memberTransitions A t)
    {r : ℕ} (listed : ListedPrefix R r (signedParent t)) :
    ListedPrefix (sourceRequest A R) r (signedParent T) := by
  classical
  obtain ⟨β, letter, rfl⟩ := List.mem_map.mp mem
  have le : r ≤ t.band.val := by
    obtain ⟨z, _, depth, _, before, _⟩ := listed
    exact depth ▸ before
  have label := (listedPrefix_iff (y := signedParent t) le).mp listed
  refine (listedPrefix_iff (R := sourceRequest A R)
    (y := (t.sign, (⟨t.band.castSucc, β⟩ : PacketLabel m))) le).mpr (Finset.mem_union_right _ ?_)
  exact sourceLabels_atDepth (Finset.mem_toList.mp letter) le label

theorem memberChildUses_origin (asked : u ∈ memberChildUses A t) :
    ∃ T ∈ memberTransitions A t, ∃ a : ℝ,
      u = ⟨T.sign, PacketLabel.child T.band T.prefixValues a, none, T.band, .fringe⟩ := by
  obtain ⟨T, mem, term⟩ := List.mem_flatMap.mp asked
  obtain ⟨i, _, used⟩ := List.mem_flatMap.mp term
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp used
  exact ⟨T, mem, a, rfl⟩

theorem memberChildUses_entry (asked : u ∈ memberChildUses A t)
    {r : ℕ} (listed : ListedPrefix R r (signedParent t)) :
    ListedPrefix (sourceRequest A R) r (u.sign, u.label) := by
  obtain ⟨T, mem, a, rfl⟩ := memberChildUses_origin asked
  exact (memberTransition_atEntry mem listed).next (.child _ _ _ a)

theorem memberChildUses_earlier (asked : u ∈ memberChildUses A t)
    {j : Fin m} (early : u.owner ≤ j ∨ u.owner.val = j.val + 1 ∧ u.region = .band) :
    t.band ≤ j := by
  obtain ⟨T, mem, a, rfl⟩ := memberChildUses_origin asked
  rcases early with before | ⟨_, eq⟩
  · exact (memberTransition_band mem).symm.le.trans before
  · cases eq

theorem memberChildUses_depth (asked : u ∈ memberChildUses A t) :
    u.owner = t.band ∧ u.label.1.val = t.band.val + 1 := by
  obtain ⟨T, mem, a, rfl⟩ := memberChildUses_origin asked
  exact ⟨memberTransition_band mem, congrArg (fun j : Fin m => j.val + 1) (memberTransition_band mem)⟩

#print axioms memberTransition_atEntry
#print axioms memberChildUses_entry
#print axioms memberChildUses_earlier
#print axioms memberChildUses_depth

end Hilbert16.CleanRoom.PositiveAnalytic
