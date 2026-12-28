import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Anchors
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.Differentiated
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.LabelGrowth
import Hilbert16.OrdinaryPacketPackages.Affine.Plans
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Targets
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-!
# Path states and availability under an affine ordinary change

Every selected path state is carried to the transported core along the same
paths; a later request on a carried state is realized by the old later request
joining the old words with the expansions of the new ones.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n)

/-- The differentiated bounds of the carried family. -/
def pullBounds {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (DB : DifferentiatedPacketBounds A E) :
    DifferentiatedPacketBounds (pullControlled b c L A) (fun i => pullEvaluation b c L (E i)) :=
  pullDifferentiatedBounds b c L DB

/-- A path state carried to the transported core. -/
def pullState {C : PacketCore Tag F n b} (S : PacketPathState C) :
    PacketPathState (affineCore b c L C) where
  request := pullRequest b c L S.request
  family := pullControlled b c L S.family
  evaluation u := pullEvaluation b c L (S.evaluation u)
  bounds := pullBounds b c L S.bounds

theorem samePacketPath_pull {R R' : PacketRequest m n k b} {T : PacketTest F n b R}
    {U : PacketTest F n b R'} (h : SamePacketPath T U) :
    SamePacketPath (pullPacketTest b c L T) (pullPacketTest b c L U) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  change (fun z => complexAffineOrdinary c b L.symm (T.ordinary.value z)) =
    fun z => complexAffineOrdinary c b L.symm (U.ordinary.value z)
  rw [h6]

/-- The plans of the transported core. -/
def pullPlans {C : PacketCore Tag F n b}
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R) :
    ∀ R : PacketRequest m n k c, PlannedPacketRequest (affineCore b c L C) R :=
  fun R => pullPlan b c L (plan (pushRequest b c L R))

/-- Pulling a derivative demand admits only words whose affine expansions
already belong to the native working request. -/
theorem joinRequest_wordsKept {R : PacketRequest m n k b} {R' : PacketRequest m n k c}
    (words : WordsKept (pullRequest b c L R) R') : WordsKept R (joinRequest b c L R R') := by
  intro held
  exact Finset.union_subset Finset.Subset.rfl
    ((pushWords_mono L (words held)).trans (pushWords_pullWords_subset L R.derivatives))

/-- Affine transport preserves the held finite items and expands only the requested words. -/
theorem joinRequest_heldDemandsKept {R : PacketRequest m n k b} {R' : PacketRequest m n k c}
    (kept : HeldDemandsKept (pullRequest b c L R) R') : HeldDemandsKept R (joinRequest b c L R R') :=
  ⟨joinRequest_wordsKept b c L kept.words, ⟨kept.items.labels, kept.items.uses,
    kept.items.normalizations, kept.items.transitions, kept.items.earlierTransitions⟩, kept.entries⟩

#print axioms joinRequest_heldDemandsKept

/-- Availability carried to the transported core. -/
def pullDatumAvailability (P : AffineDatumSource Tag F n b)
    (V : PacketAvailability P.core P.data.plan) :
    PacketAvailability (affineCore b c L P.core) (pullPlans b c L P.data.plan) where
  History := V.History
  state h := pullState b c L (V.state h)
  free_rules h := V.free_rules h
  next h R' hr words := V.next h (joinRequest b c L (V.state h).request R')
    (laterExtension_joinRequest b c L hr) (joinRequest_heldDemandsKept b c L words)
  requested h R' hr words := refines_trans (refines_pull_joinRequest b c L _ R')
    (pullRequest_refines (V.requested h _ _ _))
  compatible h R' hr words := laterExtension_pull b c L (V.compatible h _ _ _)
  initial_joins R := V.initial_joins (pushRequest b c L R)
  extension_joins h R' hr words := V.extension_joins h _ _ _
  clock_expression h := V.clock_expression h
  gap_expressions h := V.gap_expressions h
  same_path h R' hr words := samePacketPath_pull b c L (V.same_path h _ _ _)
  anchor h R' hr words := V.anchor h _ _ _
  lifts h R' hr words := V.lifts h _ _ _
  joins h R' hr words := V.joins h _ _ _
  join_collars h R' hr words := V.join_collars h _ _ _
  collar_window h R' hr words := V.collar_window h (joinRequest b c L (V.state h).request R')
    (laterExtension_joinRequest b c L hr) (joinRequest_heldDemandsKept b c L words)
  through_anchors R T := by
    obtain ⟨I, history, hh⟩ := V.through_anchors (pushRequest b c L R)
      (affineTargets c L P (pull_smaller_affine b c L) T)
    exact ⟨pullAnchorTests b c L P I, history, fun q =>
      ⟨congrArg (pullRequest b c L) (hh q).1, heq_pullPacketTest b c L (hh q).1 (hh q).2.1,
        (hh q).2.2⟩⟩

/-- Specialize the carried availability to a real packet field. -/
def pullAvailability (P : RealPacketField Tag F n b)
    (V : PacketAvailability P.core P.data.plan) :=
  pullDatumAvailability b c L (AffineDatumSource.ofReal P) V


#print axioms pullDatumAvailability

end Hilbert16.OrdinaryPacketPackages
