import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MatchingPrefixCuts
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPrivateOrders
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledZeroEntries
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # The common ordinary room and retained angles of gap estimates

Select the gap transitions at every band before increasing the words.
All subsequent estimates use the same larger ordinary domain. The
member can be read at any smaller ceiling, with its own earlier
reference and the actual cuts of the selected answer.
Source: `03-separation.tex:91–147,191–205`,
`04-calculus.tex:34–77,223–231,494–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} {D : PreparedListAnswerData V Y g}

open Hilbert16.CleanRoom.Series

def gapLinks (m : ℕ) : List (PacketDomainUse m) :=
  (Finset.univ : Finset (Bool × Fin m)).toList.map fun p =>
    ⟨p.1, PacketLabel.child p.2 0 0, none, p.2, .fringe⟩

/-- Request the zero labels on the bands, and every possible child
on its owning fringe, before the first selection of the angles. -/
def gapInventory (K : PacketCore Tag F n b) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { closeChildren K { withZeroLabels R with domainUses := R.domainUses ++ gapLinks m } with
    safeIntervalLength := 1
    safeIntervalLength_positive := one_pos
    collarWindowConstant := 4
    collarWindowConstant_positive := four_pos }

open Classical in
/-- Add the selected child on its own band before choosing any
angles. Its original fringe use is kept in the gap inventory.
Source: `03-separation.tex:115–147`, `04-calculus.tex:101–109,494–537`. -/
def extendedInventory (K : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (extra : Finset (Bool × PacketLabel m)) : PacketRequest m n k b :=
  { gapInventory K R with labels := (gapInventory K R).labels ∪ extra }

set_option maxHeartbeats 1500000 in
theorem UniformFloors.gapOrders (full : D.UniformFloors) (e : Fin v)
    (extra : Finset (Bool × PacketLabel m)) :
    ∃ (U : Set (ComplexSpace n)) (cap : Fin m → ℝ), IsOpen U ∧ Blueprint.complexify b ∈ U ∧
      (∀ j, 0 < cap j) ∧ ∀ N J : ℕ, ∃ (B : ℕ) (r : ℝ) (pos : 0 < r),
        ∀ back side : ℝ, ∃ x : D.Answer, let W := (D.working x).member e
          D.On x univ ∧ D.FullFloor x univ r pos ∧
          W.jetOrder ≤ B ∧ W.taylorOrder ≤ B ∧ D.reserve x ≤ B ∧ side ≤ W.minimumSideWeight ∧
          W.ordinary.larger = U ∧ W.maximumJoinEpsilon = cap ∧ W.safeIntervalLength ≤ 1 ∧
          4 ≤ W.collarWindowConstant ∧ extra ⊆ W.labels ∧
          ∀ {angles : Fin m → ℝ} (low : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
            let Z := W.lowerAngles angles low
            (gapInventory (Y e).core (windowWordRequest m k b N J back Finset.univ low)).Refines Z ∧
            Z.maximumJoinEpsilon = angles := by
  classical
  let one : Fin m → ℝ := fun _ => 1
  let R := extendedInventory (Y e).core (windowWordRequest m k b 0 0 0 Finset.univ (angles := one) (fun _ => one_pos)) extra
  obtain ⟨cls, _, _, _⟩ := full.initial R
  let Q := extendedInventory (Y e).core (windowWordRequest m k b 0 0 0 Finset.univ cls.ceiling_positive) extra
  have shape : R.SameBeforeCeiling Q :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨a, W, on, same, advance, joins, _⟩ := cls.select Q shape (fun _ _ => le_rfl)
  let A := (D.working a).controls
  have all : A.retainedJoins = Finset.univ :=
    (congrArg PacketRequest.retainedJoins (same e)).trans joins
  have first : Q.Refines ((D.working a).member e) := (same e).symm ▸ advance.1
  refine ⟨A.ordinary.larger, A.maximumJoinEpsilon, A.ordinary.larger_open,
    A.ordinary.closure_inside (subset_closure A.ordinary.contains_germ),
    A.maximumJoinEpsilon_positive, fun N J => ?_⟩
  obtain ⟨B, r, pos, pick⟩ := full.privateOrders a univ ⟨e, mem_univ _⟩ on N J
  refine ⟨B, r, pos, fun back side => ?_⟩
  obtain ⟨x, active, floor, later, words, room, _, angles, jet, taylor, j, t, credit, clock, weight⟩ :=
    pick (max 1 (back + 1)) side
  have fixed : ((D.working x).member e).maximumJoinEpsilon = A.maximumJoinEpsilon :=
    funext fun l => angles l (all.symm ▸ Finset.mem_univ _)
  have pay := (first.trans (later e (mem_univ _)).1)
  obtain ⟨controls, items⟩ := refines_iff.mp pay
  have safe : ((D.working a).member e).safeIntervalLength ≤ 1 := by
    rw [same e]
    exact advance.2.2.2.1
  have wide : 4 ≤ ((D.working a).member e).collarWindowConstant := by
    rw [same e]
    exact advance.2.2.2.2.1
  refine ⟨x, active, floor, j, t, credit, weight, room, fixed,
    (later e (mem_univ _)).2.2.2.1.trans safe, wide.trans (later e (mem_univ _)).2.2.2.2.1,
    Finset.subset_union_right.trans items.labels, fun {a'} low below => ?_⟩
  have exactAngle : (((D.working x).member e).lowerAngles a' low).maximumJoinEpsilon = a' := by
    funext l
    exact min_eq_right ((below l).trans_eq (congrFun fixed l).symm)
  exact ⟨⟨Finset.subset_union_left.trans items.labels, controls.joins, words e (mem_univ _), items.uses, controls.side,
    fun l => (congrFun exactAngle l).le, items.transitions, items.normalizations, jet, taylor, clock,
    controls.smaller, controls.larger, items.named⟩, exactAngle⟩

#print axioms UniformFloors.gapOrders

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
