import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticBounds
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticCore
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticGrowth
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticMap
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawComparisonOnlyPlan
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.IndependentDerivatives.Pending.DerivOutputFit
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.Retest.FormalArray
/-! # The law of a list with an analytic function of the ordinary coordinates

An analytic function of the ordinary coordinates has the frame and the cutoffs of its operand, the scalar of the frame.
Its raw functions are the function of the ordinary part or zero, so they are bounded on the ball of the function and
have no sources. Its demands close under the children of their transitions as those of a derivative do, since its lists
are those of the source plan of its tree. It is computed from the scalar of the frame, which must be a member of the
list (`OrdinaryAnalytic.Datum.finiteListLaw`).
Source: `03-separation.tex:91–112,132–205,1107–1115`; `04-calculus.tex:34–77,95–158,185–285,407–452`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.OrdinaryAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.IndependentDerivatives Hilbert16.CleanRoom.JointGrowth Hilbert16.ExponentialMonomial
open scoped Topology

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}

namespace Datum

variable (L : Datum n b) (K : PacketCore Tag F n b)
  (inside : ∀ x ∈ K.realDomain, (fun i => (x (Fin.castAdd k i) : ℂ)) ∈ L.domain)

/-- The function keeps all of the frame of `K`. -/
def atom : FrameAtom K :=
  ⟨L.core K inside, rfl, rfl, rfl, rfl, rfl⟩

/-- The later demand of the function, closed under the uses of its children, in the ordinary room of the caller. -/
def next (R : PacketRequest m n k b) : PacketRequest m n k b :=
  (fittedSourcePlan (L.core K inside) R 1 one_pos).working.withRoom R.ordinary

/-- The generated uses of the function read domains which its later demands already list.
Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:46–77,101–158`. -/
theorem next_fits {R S : PacketRequest m n k b} {room : OrdinaryRoom n b}
    (closed : ClosedDemands (L.core K inside) R) (fit : OrdinaryRoomFits (L.core K inside) (R.withRoom room) S) :
    OrdinaryRoomFits (L.core K inside) (R.withRoom room) (L.next K inside S) :=
  sourcePlan_outputRoomFits K (L.core K inside) ItemDomainLists.empty rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (R.withRoom room) S _ closed.labels closed.uses fit rfl rfl rfl fun U hU fresh => fit.2.1 U hU fresh

/-- The closure of the demands on the function: the children of their transitions and the parents.
Source: `03-separation.tex:91–98,132–147,1146–1162`; `04-calculus.tex:46–77,101–158`. -/
def closure : DemandClosure (L.atom K inside).core where
  next := L.next K inside
  Closed := ClosedDemands (L.core K inside)
  next_pays R := by
    obtain ⟨c, d⟩ := refines_iff.mp (fittedSourcePlan (L.core K inside) R 1 one_pos).refines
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
  next_closed R room := closedDemands_plan (L.core K inside) R room
  children closed := closed.children
  next_fits closed fit := L.next_fits K inside closed fit

/-- The raw functions of the function grow at most at the growth constant of the words of the request, and its
background raw functions are those of its operand. Source: `03-separation.tex:149–172`; `04-calculus.tex:95–109,185–196`. -/
theorem columnGrowth {R Q : PacketRequest m n k b} (paid : (L.prepare R).Refines Q) {ι : Type}
    (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation K (A.test i)) (c : ℝ) :
    ∃ c' : ℝ, ∀ i z, (displayedGrowthThreshold A).Ready (A.test i).path z.re → ColumnGrowth Q (E i) c z →
      ColumnGrowth (R.overlay Q) (L.overlayEvaluation K inside paid (E i)) c' z := by
  have small : (R.overlay Q).Refines Q := PacketRequest.overlay_refines_right ((L.prepare_refines R).trans paid)
  have positive := L.growthConst_nonneg R.derivatives
  refine ⟨max c (L.growthConst R.derivatives), fun i z late grows =>
    ⟨fun sign l α word hw here _ _ => ?_, fun sign l α node asked word hw here demand inside => ?_⟩⟩
  · change z ∈ (((A.test i).weaken small).geometry.room sign l).belowSide at here
    rw [(A.test i).weaken_room_of_backstep small rfl] at here
    have one := (displayedGrowth_point A i here late).1
    have log := L.raw_logPlusNorm_le K inside paid (E i) sign ⟨l.castSucc, α⟩ (D := R.derivatives) hw here.1
    refine log.trans ?_
    change _ ≤ max c (L.growthConst R.derivatives) * (((A.test i).geometry.determination sign l).scale l z).re
    calc L.growthConst R.derivatives = L.growthConst R.derivatives * 1 := (mul_one _).symm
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

set_option maxHeartbeats 800000 in
/-- The function is computed from the scalar of the frame.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:95–158,185–285,407–452`. -/
def operandMap : OperandMap (FrameAtom.context K) (L.atom K inside) where
  toDemandClosure := L.closure K inside
  map := (L.map K inside).toLoose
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
      L.boundsOfBase_transport K inside ι R O paid A E B
    refine ⟨fun i => L.overlayEvaluation K inside paid (E i), B', {
      lift := fun _ => rfl
      safe := output.safe_columns
      sources := output.sources
      joins := output.joins
      cross := cross
      transition := cuts
      background := background },
      fun i c => ⟨subset_rfl, fun _ _ _ => rfl⟩,
      fun Q G extension grown => L.growthOfBase K inside ι R O paid A E Q G extension grown⟩

/-- The flags of the function keep every atom of the frame. -/
def flagAtoms {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagAtomEvaluation (L.core K inside) T) : PacketFlagAtomEvaluation K T :=
  { E with }

/-- The function inherits the uniform identifying order of the frame across arbitrary finite plans: its raw functions
do not depend on their representatives, and the other atoms are those of the frame.
Source: `04-calculus.tex:95–109,185–196,223–241,662–673,927–939`. -/
theorem coherence_of_allPlans (order : ℕ)
    (coherent : ∀ plan : ∀ R, PlannedPacketRequest K R, PacketCoherence K order plan)
    (plan : ∀ R, PlannedPacketRequest (L.core K inside) R) :
    PacketCoherence (L.core K inside) order plan := by
  have flag : PacketFlagCoherence (L.core K inside) order plan := by
    intro R Q ι κ tests later E G _ _
    obtain ⟨H, H', left, right, compare⟩ := coreFlagGerms_of_coherence_onAllPlans order coherent tests later
      (fun i => L.flagAtoms K inside (E i)) (fun l => L.flagAtoms K inside (G l))
    refine ⟨H, H', left, right, ?_⟩
    intro i l z atom orderA orderB realA realB jets marks here there readyA readyB r t
    cases atom with
    | backgroundRaw node sign label =>
      exact compare i l z (.backgroundRaw node sign label) orderA orderB realA realB jets marks here there readyA readyB
        r ⟨t.representative, t.contains, t.same_lift⟩
    | background sign band node =>
      exact compare i l z (.background sign band node) orderA orderB realA realB jets marks here there readyA readyB
        r ⟨t.representative, t.contains, t.same_lift⟩
    | logarithm sign band node =>
      exact compare i l z (.logarithm sign band node) orderA orderB realA realB jets marks here there readyA readyB
        r ⟨t.representative, t.contains, t.same_lift⟩
    | cutoff c =>
      exact compare i l z (.cutoff c) orderA orderB realA realB jets marks here there readyA readyB
        r ⟨t.representative, t.contains, t.same_lift⟩
  refine ⟨?_, flag⟩
  intro R Q ι κ tests later E G covers names
  obtain ⟨H, H', left, right, compare⟩ := flag R Q ι κ tests later
    (fun i => (E i).flagAtoms) (fun l => (G l).flagAtoms) covers names
  refine ⟨H, H', left, right, ?_⟩
  intro i l z atom orderA orderB realA realB jets marks here there readyA readyB r t
  cases atom with
  | raw _ _ => exact EventuallyEq.rfl
  | backgroundRaw node sign label =>
    exact compare i l z (.backgroundRaw node sign label) orderA orderB realA realB jets marks here there readyA readyB r t
  | background sign band node =>
    exact compare i l z (.background sign band node) orderA orderB realA realB jets marks here there readyA readyB r t
  | logarithm sign band node =>
    exact compare i l z (.logarithm sign band node) orderA orderB realA realB jets marks here there readyA readyB r t
  | cutoff c =>
    exact compare i l z (.cutoff c) orderA orderB realA realB jets marks here there readyA readyB r t

/-- The function has the frame of its operand and representatives cut from those of its operand.
Source: `04-calculus.tex:90–109,185–196`. -/
theorem sameGerms {sign : Bool} {j : Fin m} {t t' : Tag} {y : ComplexSpace (n + k)} (h : SameGerms K sign j t t' y) :
    SameGerms (L.core K inside) sign j t t' y := by
  refine ⟨fun α at_j r => ?_, h.backgroundRaw, h.background, h.logarithm⟩
  obtain ⟨r', _⟩ := h.raw α at_j ⟨r.representative, r.contains.1, r.same_lift⟩
  exact ⟨⟨r'.representative, ⟨r'.contains, r.contains.2⟩, r'.same_lift⟩, EventuallyEq.rfl⟩

/-- The terminal raws of the function keep the marks of those of the frame. -/
theorem marksFree (marks : TerminalMarksFree K.toPacketAtlas) : TerminalMarksFree (L.core K inside).toPacketAtlas := by
  intro sign ν r t
  obtain ⟨r', mark, domain, _⟩ := marks sign ν r t
  exact ⟨r', mark, congrArg (· ∩ L.cut k) domain, rfl⟩

end Datum

/-- The law of a finite list over a frame passes to an analytic function of the ordinary coordinates, when the scalar
of the frame is a member and its real room has its ordinary part in the domain of the function.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,185–285,407–432`. -/
theorem Datum.finiteListLaw {K : PacketCore Tag F n b} {V : ServedChart K} {near : Set (ComplexSpace n)} {order : ℕ}
    {Y : Fin v → FrameAtom K} (law : FiniteListLaw V near order Y) (x : Fin v) (own : (Y x).core = K)
    (L : Datum n b) (inside : ∀ x ∈ K.realDomain, (fun i => (x (Fin.castAdd k i) : ℂ)) ∈ L.domain) :
    FiniteListLaw V near order (Fin.snoc (α := fun _ => FrameAtom K) Y (L.atom K inside)) := by
  have marks : TerminalMarksFree K.toPacketAtlas := by
    have h := law.marks x
    rwa [own] at h
  refine law.append (L.atom K inside) (L.marksFree K inside marks)
    (fun sign l t t' y _ h => L.sameGerms K inside (own ▸ h x)) (fun plan => ?_) (fun G shape => ?_) subset_rfl
    (zeroPrefixPruned_of_branches fun _ _ => Set.mem_singleton 0)
  · have old := law.coherent x
    rw [own] at old
    exact L.coherence_of_allPlans K inside order old plan
  · have f : OperandMap (Y x) (L.atom K inside) := (atom_eq_context (Y x) own).symm ▸ L.operandMap K inside
    exact ⟨_, f.growth_sameShape (shape x), ⟨f.rule G (shape x)⟩⟩

#print axioms Datum.next_fits
#print axioms Datum.columnGrowth
#print axioms Datum.operandMap
#print axioms Datum.coherence_of_allPlans
#print axioms Datum.finiteListLaw

end Hilbert16.CleanRoom.OrdinaryAnalytic
