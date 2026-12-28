import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DerivItemLists
import Hilbert16.IndependentDerivatives.Pending.DerivOutputFit
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.Retest.FormalArray
/-! # The independent derivative of a member of a list

The independent derivative of a member in one slot keeps the frame of the member: its background atlas, backgrounds,
logarithms, real lift and free domain. Its core lists, with each transition and each use, the base domains of the items
which its source plan generates from them, so the closure of its demands under the children of their transitions reads
only domains which the demands already list. The growth of its columns at one point, where the owning symbols of the
slot keep it too, is a premise of its own (`DerivativeColumnGrowthWithSymbols`).
Source: `03-separation.tex:91–98,1108–1116,1146–1162`; `04-calculus.tex:34–77,95–127,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.OwningSymbols Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The derivative of a member in one slot, on the frame of the member.
Source: `04-calculus.tex:95–109,356–402`. -/
def derivativeAtom (P : FrameAtom C) (law : Hilbert16.LocalElimination.ComplexDatumLaw P.core)
    (slot : ComplexDerivativeSlot (n + k)) : FrameAtom C :=
  let K := Calculation.derivativeConstruction P.core law slot
  ⟨K.core, K.restriction.backgroundAtlas.trans P.backgroundAtlas_frame,
    K.restriction.background.trans P.background_frame, K.restriction.logarithm.trans P.logarithm_frame,
    K.restriction.lift.trans P.realLift_frame, K.free_domain.trans P.freeDomain_frame⟩

/-- The later demand of a scalar, closed under the uses of its children, in the ordinary room of the caller. -/
def sourceNext (K : PacketCore Tag F n b) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  (fittedSourcePlan K R 1 one_pos).working.withRoom R.ordinary

variable {Q : PacketCore Tag F n b} {S : OwningDerivativeSymbols Q} {slot : ComplexDerivativeSlot (n + k)}

/-- The generated uses of a derivative read domains which its later demands already list.
Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:46–77,95–127`. -/
theorem sourceNext_fits (K : DerivativeConstruction Q S slot) {R L : PacketRequest m n k b} {room : OrdinaryRoom n b}
    (closed : ClosedDemands K.core R) (fit : OrdinaryRoomFits K.core (R.withRoom room) L) :
    OrdinaryRoomFits K.core (R.withRoom room) (sourceNext K.core L) := by
  obtain ⟨X, ht, hl, hu⟩ := K.itemLists
  exact sourcePlan_outputRoomFits Q K.core X K.restriction.backgroundAtlas ht hl hu (R.withRoom room) L _
    closed.labels closed.uses fit rfl rfl rfl fun U hU fresh => fit.2.1 U hU fresh

/-- The closure of the demands on a derivative: the children of its transitions and the parents.
Source: `03-separation.tex:91–98,132–147,1146–1162`; `04-calculus.tex:46–77,95–127`. -/
def derivativeClosure (K : DerivativeConstruction Q S slot) : DemandClosure K.core where
  next := sourceNext K.core
  Closed := ClosedDemands K.core
  next_pays R := by
    obtain ⟨c, d⟩ := refines_iff.mp (fittedSourcePlan K.core R 1 one_pos).refines
    exact ⟨refines_iff.mpr ⟨⟨c.joins, c.side, c.angle, c.jet, c.taylor, c.backstep, subset_rfl, subset_rfl⟩,
      ⟨d.labels, d.words, d.uses, d.transitions, d.normalizations, d.named⟩⟩, fun _ h => h, le_rfl, le_rfl⟩
  next_transitions _ := rfl
  next_normalizations _ := rfl
  next_ordinary _ := rfl
  next_joins _ := rfl
  next_ceilings _ := rfl
  next_keeps _ := ⟨Finset.Subset.rfl, le_rfl, le_rfl⟩
  next_words h := h
  next_items {R R'} h := by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, transitions, normalizations, room, named⟩ := h
    dsimp only at labels joins uses transitions normalizations room named
    subst labels joins uses transitions normalizations room named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  next_listItems {R R'} h := by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, transitions, normalizations, named⟩ := h
    dsimp only at labels joins uses transitions normalizations named
    subst labels joins uses transitions normalizations named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  next_before {R R'} h := by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, words, transitions, normalizations, jet, taylor, buffers, safe, collar, room, named⟩ := h
    dsimp only at labels joins uses words transitions normalizations jet taylor buffers safe collar room named
    subst labels joins uses words transitions normalizations jet taylor buffers safe collar room named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  next_closed R room := closedDemands_plan K.core R room
  children closed := closed.children
  next_fits closed fit := sourceNext_fits K closed fit

#print axioms derivativeAtom
#print axioms sourceNext_fits
#print axioms derivativeClosure

end Hilbert16.CleanRoom.JointGrowth
