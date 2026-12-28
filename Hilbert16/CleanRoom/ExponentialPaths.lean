import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.ExponentialDatum
import Hilbert16.CleanRoom.ExponentialRooms
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedHistoryHeldCuts
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedNextItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The source histories for continuation of a displayed exponential -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Exponential

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.ExponentialMonomial Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (source : SourceDatum C) (γ : Space m)
  {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (source.data.plan Q).working ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}
  {items : List (PacketAtom C)} {points : ι → ℂ} {cost : ComplexPathLiftControl}
  (L : ComplexPacketLiftFamily (D := source.data) (R := Q) A E items points cost)

local notation "Source" => displayedSourceRequest F C γ (coeff C) (rep C)
local notation "Merge" => displayedMergeRequest F C γ (coeff C) (rep C)
local notation "Growth" => source.data.uniform_forward_anchors.growthBound

/-- A continued history records one source path with the finite
monomial demand and its side weight already paid.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:223–241,288–354`. -/
def paths :=
  {z : PacketRequest m n k b × L.supply.History //
     (Source z.1).Refines (L.supply.state z.2).request ∧
     displayedSideNeed F C γ (coeff C) z.1 (Growth (Source z.1)) ≤
       (L.supply.state z.2).request.minimumSideWeight}

variable (z : paths C source γ L)

def work := Merge z.val.1 (L.supply.state z.val.2).request

def state (held : LiftedPrefix L) : PacketPathState (currentCore C γ) :=
  let old := L.supply.state z.val.2
  { request := work C source γ L z
    family := old.family.weaken (displayedMergeRequest_refines_right F C γ (coeff C) (rep C)
      z.val.1 old.request z.property.1) rfl
    evaluation := fun q => displayedEvaluationOfBase F C γ (coeff C) (rep C) z.property.1
      (old.evaluation q)
    bounds := (displayedDifferentiatedBounds_exists C γ (coeff C) (rep C) z.property.1
      Unit old.family old.evaluation old.bounds _ (held.growth z.val.2 _ z.property.1)
      z.property.2).choose }

def advance (R : PacketRequest m n k b) :=
  displayedNextRequest C source.data γ (coeff C) (rep C) (L.supply.state z.val.2).request R

/-- Every deeper budget and every factor transition is determined by
the parent transition. At an earlier join that parent already belongs
to the old list, so its entire finite preparation is retained.
Source: 03-separation.tex:106–112,132–147,1107–1115 and
04-calculus.tex:141–158,223–241,288–354. -/
theorem later (R : PacketRequest m n k b) (ext : LaterRequestExtension (work C source γ L z) R) :
    LaterRequestExtension (L.supply.state z.val.2).request (advance C source γ L z R) := by
  let base := (L.supply.state z.val.2).request
  have preserve : ∀ t ∈ (Source R).transitions, t.band ∈ base.retainedJoins →
      t ∈ (Source z.val.1).transitions := by
    intro t ht hj
    have old := ext.2.2.2.2.2.2
    rcases List.mem_append.mp ht with plain | factors
    · apply List.mem_append_left
      rcases List.mem_append.mp plain with original | deep
      · exact List.mem_append_left _ (old t original hj)
      obtain ⟨parent, hp, rfl⟩ := List.mem_map.mp deep
      exact List.mem_append_right _ (List.mem_map.mpr ⟨parent, old parent hp hj, rfl⟩)
    obtain ⟨parent, hp, generated⟩ := List.mem_flatMap.mp factors
    have same : t.band = parent.band := by
      unfold displayedFactorTransitions at generated
      rcases List.mem_cons.mp generated with rfl | term
      · rfl
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp term
      rfl
    have earlier : parent ∈ z.val.1.transitions :=
      old parent hp (same ▸ hj)
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨parent, earlier, generated⟩)
  refine ⟨?_, ext.2.1, ext.2.2.1, ext.2.2.2.1, ext.2.2.2.2.1, ext.2.2.2.2.2.1, ?_⟩
  · have prep := displayedSourceRequest_refines F C γ (coeff C) (rep C) R
    obtain ⟨_, joins, _, _, side, precision, _, normal, jet, taylor, powers,
      small, large, _⟩ := ext.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, shrink, outer, _⟩ := prep
    exact ⟨Finset.subset_union_left, joins, Finset.subset_union_left,
      fun _ hu => List.mem_append_left _ hu, side.trans (le_max_left _ _), precision,
      fun _ ht => List.mem_append_left _ ht, normal, jet, taylor, powers,
      shrink.trans small, outer.trans large, fun _ hu => List.mem_append_left _ hu⟩
  · intro t ht hj
    exact (List.mem_append.mp ht).elim id fun extra =>
      z.property.1.2.2.2.2.2.2.1 t (preserve t extra hj)

theorem nextPath_heldDemandsKept (R : PacketRequest m n k b)
    (kept : HeldDemandsKept (work C source γ L z) R) :
    HeldDemandsKept (L.supply.state z.val.2).request (advance C source γ L z R) :=
  displayedNextBaseRequest_held
    (displayedSourceRequest_heldInNative C γ (coeff C) (rep C) z.property.1 kept) _

def nextPath (R : PacketRequest m n k b) (ext : LaterRequestExtension (work C source γ L z) R)
    (words : HeldDemandsKept (work C source γ L z) R) :
    paths C source γ L :=
  let laterStep := later C source γ L z R ext
  let nativeHeld := nextPath_heldDemandsKept C source γ L z R words
  let reached := L.supply.requested z.val.2 (advance C source γ L z R) laterStep nativeHeld
  ⟨(R,L.supply.next z.val.2 _ laterStep nativeHeld),
    (displayedSource_growthExtension_next C source.data γ (coeff C) (rep C)
      (L.supply.state z.val.2).request R).refines.trans reached,
    (le_max_right _ _).trans reached.2.2.2.2.1⟩

#print axioms state
#print axioms later
#print axioms nextPath

end Hilbert16.CleanRoom.Calculation.Exponential
