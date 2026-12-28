import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawCoordinateAllPlanCoherence
import Hilbert16.CleanRoom.Tools.JointLawCoordinateBoundsTransport
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMarkGerms
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Evaluate
import Hilbert16.OrdinaryPacketPackages.Coordinate.Map
import Hilbert16.OrdinaryPacketPackages.Coordinate.Overlay
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateGrowth
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePreplanNewUse
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePreplanRefines
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateRawJets
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateRoomFit
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.Retest.FormalArray
/-! # The law of a list with an ordinary coordinate

An ordinary coordinate has the frame and the cutoffs of its operand. Its raw functions are the coordinate or zero, so
they are bounded and have no sources. It is computed from the scalar of the frame, which must be a member of the list.
Source: `03-separation.tex:91–112,132–205,1107–1115`; `04-calculus.tex:34–77,95–158,185–285,407–452`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The coordinate keeps all of the current frame. -/
def coordinateAtom (P : RealPacketField Tag F n b) (j : Fin n) : FrameAtom P.core :=
  ⟨coordinateCore P j, rfl, rfl, rfl, rfl, rfl⟩

section Demands

variable {K : PacketCore Tag F n b} {R S O : PacketRequest m n k b}

/-- A room which fits new demands fits them together with old ones.
Source: `03-separation.tex:91–98`; `04-calculus.tex:46–77`. -/
theorem fits_joined (fit : OrdinaryRoomFits K O S) (old : DemandsIn R O) : OrdinaryRoomFits K O (joinDemands R S) := by
  classical
  have label {x : Bool × PacketLabel m} (h : x ∈ (joinDemands R S).labels) (fresh : x ∉ O.labels) : x ∈ S.labels :=
    (Finset.mem_union.mp h).elim id fun h => (fresh (old.labels h)).elim
  have use {u : PacketDomainUse m} (h : u ∈ (joinDemands R S).domainUses) (fresh : u ∉ O.domainUses) :
      u ∈ S.domainUses := (List.mem_append.mp h).elim id fun h => (fresh (old.uses u h)).elim
  have transition {t : TransitionRequest m} (h : t ∈ (joinDemands R S).transitions) (fresh : t ∉ O.transitions) :
      t ∈ S.transitions := (List.mem_append.mp h).elim id fun h => (fresh (old.transitions t h)).elim
  refine ⟨fun sign α last new => fit.1 sign α last ?_, fun A h fresh => fit.2.1 A
    ((List.mem_append.mp h).elim id fun h => (fresh (old.named A h)).elim) fresh, fun A new => fit.2.2 A ?_⟩
  · rcases new with ⟨h, fresh⟩ | ⟨u, h, fresh, rest⟩ | ⟨t, h, fresh, rest⟩
    · exact Or.inl ⟨label h fresh, fresh⟩
    · exact Or.inr (Or.inl ⟨u, use h fresh, fresh, rest⟩)
    · exact Or.inr (Or.inr ⟨t, transition h fresh, fresh, rest⟩)
  · rcases new with ⟨t, h, fresh, rest⟩ | ⟨x, h, fresh, rest⟩ | ⟨u, h, fresh, rest⟩
    · exact Or.inl ⟨t, transition h fresh, fresh, rest⟩
    · exact Or.inr (Or.inl ⟨x, label h fresh, fresh, rest⟩)
    · exact Or.inr (Or.inr ⟨u, use h fresh, fresh, rest⟩)

end Demands

section Closure

variable (P : RealPacketField Tag F n b) (j : Fin n)

/-- The uses which the coordinate generates read domains which its demands already list.
Source: `03-separation.tex:91–98,106–112,1146–1162`; `04-calculus.tex:46–77,101–158`. -/
theorem coordinatePlan_fits {R J O : PacketRequest m n k b}
    (old : DemandsIn (coordinatePreplan P j R).working O) (fit : OrdinaryRoomFits (coordinateCore P j) O J)
    (items : ∀ U, PacketRequest.NewItemDomain (coordinateCore P j) R J U → closure O.ordinary.larger ⊆ U) :
    OrdinaryRoomFits (coordinateCore P j) O (coordinatePreplan P j J).working := by
  refine ⟨fun sign α h _ => subset_univ _, fit.2.1, ?_⟩
  intro U new
  have own := (refines_iff.mp (coordinatePreplan P j R).refines).2
  rcases new with ⟨t, ht, fresh, hU⟩ | ⟨x, hx, fresh, hU⟩ | ⟨u, hu, fresh, hU⟩
  · exact items U (Or.inl ⟨t, ht, fun h => fresh (old.transitions t (own.transitions t h)), hU⟩)
  · exact coordinatePreplan_newLabel_fits P j items hx (fun h => fresh (old.labels h)) U hU
  · exact coordinatePreplan_newUse_fits P j items hu (fun h => fresh (old.uses u h)) U hU

/-- The later demand of the coordinate, closed under the uses of its children, in the ordinary room of the caller.
Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:46–57,101–158`. -/
def coordinateNext (R : PacketRequest m n k b) : PacketRequest m n k b :=
  (fittedSourcePlan (coordinateCore P j) R 1 one_pos).working.withRoom R.ordinary

theorem coordinateNext_fits {R S : PacketRequest m n k b} {room : OrdinaryRoom n b}
    (closed : ClosedDemands (coordinateCore P j) R) (fit : OrdinaryRoomFits (coordinateCore P j) (R.withRoom room) S) :
    OrdinaryRoomFits (coordinateCore P j) (R.withRoom room) (coordinateNext P j S) := by
  let J := R.withItems (joinDemands R S)
  let J' := S.withItems (joinDemands R S)
  have joined : OrdinaryRoomFits (coordinateCore P j) (R.withRoom room) (joinDemands R S) :=
    fits_joined fit ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩
  have left := demands_join_left R S
  have right := demands_join_right R S
  have grows : R.Refines J := refines_iff.mpr ⟨⟨subset_rfl, le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl, subset_rfl,
    subset_rfl⟩, ⟨left.labels, left.words, left.uses, left.transitions, left.normalizations, left.named⟩⟩
  have grows' : S.Refines J' := refines_iff.mpr ⟨⟨subset_rfl, le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl, subset_rfl,
    subset_rfl⟩, ⟨right.labels, right.words, right.uses, right.transitions, right.normalizations, right.named⟩⟩
  have full : OrdinaryRoomFits (coordinateCore P j) (R.withRoom room) (coordinatePreplan P j J).working :=
    coordinatePlan_fits P j
      ⟨closed.labels, subset_rfl, closed.uses, fun _ h => h, subset_rfl, fun _ h => h⟩ joined joined.2.2
  have small := (refines_iff.mp (coordinatePreplan_refines_mono P j grows')).2
  exact fits_demands full ⟨small.labels, small.words, small.uses, small.transitions, small.normalizations, small.named⟩

/-- The closure of the demands on a coordinate: the children of its transitions and the parents.
Source: `03-separation.tex:91–98,132–147,1146–1162`; `04-calculus.tex:46–77,101–158`. -/
def coordinateClosure : DemandClosure (coordinateAtom P j).core where
  next := coordinateNext P j
  Closed := ClosedDemands (coordinateCore P j)
  next_pays R := by
    obtain ⟨c, d⟩ := refines_iff.mp (fittedSourcePlan (coordinateCore P j) R 1 one_pos).refines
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
  next_closed R room := closedDemands_plan (coordinateCore P j) R room
  children closed := closed.children
  next_fits closed fit := coordinateNext_fits P j closed fit

end Closure

section Column

variable (P : RealPacketField Tag F n b) (j : Fin n) {R Q : PacketRequest m n k b}
  (paid : (coordinatePrepare R).Refines Q) {ι : Type} (A : ControlledPacketTests F b Q ι)
  (E : ∀ i, PacketEvaluation P.core (A.test i))

/-- The raw functions of the coordinate have no exceptional growth, and its background raw functions are those of its
operand. Source: `03-separation.tex:149–172`; `04-calculus.tex:95–109,185–196`. -/
theorem coordinate_columnGrowth (c : ℝ) : ∃ c' : ℝ, ∀ i z,
    (displayedGrowthThreshold A).Ready (A.test i).path z.re → ColumnGrowth Q (E i) c z →
      ColumnGrowth (R.overlay Q) (coordinateOverlayEvaluation P j paid (E i)) c' z := by
  have small : (R.overlay Q).Refines Q := PacketRequest.overlay_refines_right ((coordinateRefines R).trans paid)
  have positive : 0 ≤ coordinateGrowthConst b j := Real.log_nonneg (by linarith [abs_nonneg (b j)])
  refine ⟨max c (coordinateGrowthConst b j), fun i z late grows =>
    ⟨fun sign l α word _ here _ _ => ?_, fun sign l α node asked word hw here demand inside => ?_⟩⟩
  · change z ∈ (((A.test i).weaken small).geometry.room sign l).belowSide at here
    rw [(A.test i).weaken_room_of_backstep small rfl] at here
    have one := (displayedGrowth_point A i here late).1
    have bound := coordinateRawJet_norm_le P j paid (E i) sign ⟨l.castSucc, α⟩ word sign l z here.1
    have log : logPlusNorm (((coordinateOverlayEvaluation P j paid (E i)).raw sign ⟨l.castSucc, α⟩).jet word z) ≤
        coordinateGrowthConst b j :=
      Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
        (max_le (by linarith [abs_nonneg (b j)]) (by linarith))
    refine log.trans ?_
    change _ ≤ max c (coordinateGrowthConst b j) * (((A.test i).geometry.determination sign l).scale l z).re
    calc coordinateGrowthConst b j = coordinateGrowthConst b j * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) one zero_le_one (positive.trans (le_max_right _ _))
  · change z ∈ (((A.test i).weaken small).geometry.room sign l).belowSide at here
    rw [(A.test i).weaken_room_of_backstep small rfl] at here
    obtain ⟨use, hu, hs, hb, hl⟩ := asked
    obtain ⟨use', hu', hs', hb', hl', ho', region⟩ := demand
    have h := grows.background sign l α node ⟨use, small.2.2.2.1 use hu, hs, hb, hl⟩ word (small.2.2.1 hw) here
      ⟨use', small.2.2.2.1 use' hu', hs', hb', hl', ho',
        (A.test i).ownerRegion_weaken_subset small _ _ _ region⟩ inside
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      ((A.test i).geometry.scale_re_positive le_rfl here.1).le)

end Column

set_option maxHeartbeats 800000 in
/-- An ordinary coordinate is computed from the scalar of the frame.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:95–158,185–285,407–452`. -/
def coordinateOperandMap (P : RealPacketField Tag F n b) (j : Fin n) :
    OperandMap (FrameAtom.context P.core) (coordinateAtom P j) where
  toDemandClosure := coordinateClosure P j
  map := (coordinateMap P j).toLoose
  prepare_items {R R'} h := by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, transitions, normalizations, room, named⟩ := h
    dsimp only at labels joins uses transitions normalizations room named
    subst labels joins uses transitions normalizations room named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  prepare_listItems {R R'} h words := ⟨by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, transitions, normalizations, named⟩ := h
    dsimp only at labels joins uses transitions normalizations named
    subst labels joins uses transitions normalizations named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, words⟩
  prepare_before {R R'} h := by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, words, transitions, normalizations, jet, taylor, buffers, safe, collar, room, named⟩ := h
    dsimp only at labels joins uses words transitions normalizations jet taylor buffers safe collar room named
    subst labels joins uses words transitions normalizations jet taylor buffers safe collar room named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  prepare_orders _ := ⟨le_rfl, le_rfl⟩
  cutoffs := Equiv.refl _
  cutoff_same _ := rfl
  ordinary := subset_rfl
  estimates {ι} R O paid A E size B grows side := by
    obtain ⟨B', output, _, _, _, _, _, _, _, cross, cuts, background⟩ :=
      coordinate_boundsOfBase_transport P j ι R O paid A E B
    refine ⟨fun i => coordinateOverlayEvaluation P j paid (E i), B', {
      lift := fun _ => rfl
      safe := output.safe_columns
      sources := output.sources
      joins := output.joins
      cross := cross
      transition := cuts
      background := background },
      fun i c => ⟨subset_rfl, fun _ _ _ => rfl⟩,
      fun Q K extension grown => coordinate_growthOfBase P j ι R O paid A E Q K extension grown⟩

/-- A member with the core of the frame is the scalar of the frame. -/
theorem atom_eq_context {C : PacketCore Tag F n b} (Y : FrameAtom C) (own : Y.core = C) : Y = FrameAtom.context C := by
  obtain ⟨core, _, _, _, _, _⟩ := Y
  change core = C at own
  subst own
  rfl

/-- The law of a finite list over a frame passes to an ordinary coordinate, when the scalar of the frame is a member.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,185–285,407–432`. -/
theorem FiniteListLaw.coordinate (P : RealPacketField Tag F n b) {V : ServedChart P.core}
    {near : Set (ComplexSpace n)} {order : ℕ} {Y : Fin v → FrameAtom P.core}
    (law : FiniteListLaw V near order Y) (x : Fin v) (own : (Y x).core = P.core) (j : Fin n) :
    FiniteListLaw V near order (Fin.snoc (α := fun _ => FrameAtom P.core) Y (coordinateAtom P j)) := by
  have marks : TerminalMarksFree P.core.toPacketAtlas := by
    have h := law.marks x
    rwa [own] at h
  refine law.append (coordinateAtom P j) (fun sign ν r t => ?_)
    (fun sign l t t' y _ h => coordinate_sameGerms P j (own ▸ h x)) (fun plan => ?_) (fun G shape => ?_) ?_
    (zeroPrefixPruned_of_branches fun _ _ => Set.mem_singleton 0)
  · obtain ⟨r', mark, domain, _⟩ := marks sign ν r t
    exact ⟨r', mark, domain, rfl⟩
  · have old := law.coherent x
    rw [own] at old
    exact coordinateCoherence_of_allPlans P j order old plan
  · have f : OperandMap (Y x) (coordinateAtom P j) := (atom_eq_context (Y x) own).symm ▸ coordinateOperandMap P j
    exact ⟨_, f.growth_sameShape (shape x), ⟨f.rule G (shape x)⟩⟩
  · exact subset_rfl

#print axioms coordinateNext_fits
#print axioms coordinate_columnGrowth
#print axioms coordinateOperandMap
#print axioms FiniteListLaw.coordinate

end Hilbert16.CleanRoom.JointGrowth
