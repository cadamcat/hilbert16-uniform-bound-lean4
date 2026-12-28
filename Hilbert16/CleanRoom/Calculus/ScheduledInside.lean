import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedSource
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveFreeJoint
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveJointCases
import Hilbert16.CleanRoom.Calculus.PositiveJointFixed
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveJointWiring
import Hilbert16.CleanRoom.Calculus.PositiveLimitJoint
import Hilbert16.CleanRoom.Calculus.PositiveReadFixed
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PositiveWordRepresentatives
import Hilbert16.CleanRoom.Calculus.PositiveZeroCoefficients
import Hilbert16.CleanRoom.Calculus.PreparedBoundedJointReads
import Hilbert16.CleanRoom.Calculus.PreparedBoundedJointSource
import Hilbert16.CleanRoom.Calculus.PreparedLeafFamilies
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledEquationReads
import Hilbert16.CleanRoom.Calculus.ScheduledJointPlacements
import Hilbert16.CleanRoom.Calculus.ScheduledLeafRead
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledStoredGraph
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The inside estimates on a finite prepared calculation

The ordinary rooms and orders of the symbol reads are chosen along
with those of the representatives and the terminal leaves. The same
working request pays their union. The recorded data of the leaves
can depend on this calculation while the word packets and symbols
stay fixed.
Source: `03-separation.tex:91–112,142–172,1335–1354`,
`04-calculus.tex:34–77,223–241,356–402,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {near : ℕ → Set (ComplexSpace n)} {order : ℕ} {Y : Fin v → FrameAtom K}
  {hm : 0 < m} {D : PacketData C} {S : RoomComplexPathSupply C D}

def SymbolGrowthOnRequests (D : PacketData C) (S : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (base : DerivativeChain C hm) : Prop :=
  ∀ L : ℕ, ∃ (G : ℝ) (asks : List (PacketRequest m n k b)) (J : ℕ)
    (area : Set (ComplexSpace n)) (side : ℝ),
    0 ≤ G ∧ IsOpen area ∧ Blueprint.complexify b ∈ area ∧
    ∀ room words (c : CoreConfiguration D S room words), c.Marked mark → c.Grown → c.Asked →
      TerminalStripMode.familyWithin .bounded c.A → c.Demands asks → wordBound c.request' ≤ L →
      J ≤ (D.plan c.Q).working.jetOrder → J ≤ (D.plan c.Q).working.taylorOrder →
      (D.plan c.Q).working.ordinary.larger ⊆ area → side ≤ (D.plan c.Q).working.minimumSideWeight →
      ∀ far, CommonFar c.A far → BandGrowthWith c base far G

theorem symbolGrowthOnRequests_of_one (one : m = 1) (base : DerivativeChain C hm)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : SymbolGrowthOnRequests D S mark base := by
  intro L
  obtain ⟨G, nonneg, read⟩ :=
    GrowthFixedByWords.of_afterFirst (growthFixedAfterFirst_of_one (D := D) (continuation := S) (Dc := base) one) L
  exact ⟨G, [], 0, univ, 0, nonneg, isOpen_univ, mem_univ _,
    fun _ _ c _ grown _ _ _ bounded _ _ _ _ far _ => GrowthFixedByWords.growthWith read c far bounded grown⟩

set_option maxHeartbeats 8500000 in
theorem ScheduledSourcedChart.inside (H : ScheduledSourcedChart V near order Y)
    (close : UsesPaidContinuations K) (operands : DerivativeRule.PreparedOperands K)
    (e : Fin v) (hm : 0 < m)
    (symbols : ∀ positive, SymbolGrowthOnRequests (H.datum e) (H.paths e) V.mark
      (retainedChain hm (Y e).core (H.datum e) positive)) :
    H.BoundedMember e := by
  classical
  intro minimum
  let C := (Y e).core
  let D := H.datum e
  let continuation := H.paths e
  refine insideCoreMark_of_sequencesWith (mode := .bounded) (minimum := some minimum) ?_
  intro _ _ positive branches request germ asked
  let Dc := retainedChain hm C D positive
  let L := asked.sum List.length
  obtain ⟨G, asks, J, area, floor, G0, openArea, centreArea, grows⟩ := symbols positive L
  obtain ⟨a, a0, below⟩ := exists_free_exponent Dc L
  let leaves (L' : ℕ) : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) :=
    ReadLeaves Dc L' {((0 : Space m), (0 : ℝ))}
      {((L' : ℝ) + 1) * G, a + ((L' : ℝ) + 1) * G, ((L' : ℝ) + 1) * G + 1} ∪ FreeLeaves Dc L' a
  let allLeaves := ⋃ L' ∈ Set.Iic L, leaves L'
  have finite : allLeaves.Finite :=
    (Set.finite_Iic L).biUnion fun L' _ =>
      (finite_readLeaves Dc L' (Set.finite_singleton _) (Set.toFinite _)).union (finite_freeLeaves Dc L' a)
  have length x (hx : x ∈ allLeaves) : x.1.length ≤ L := by
    obtain ⟨L', hL', hx'⟩ := Set.mem_iUnion₂.mp hx
    exact (hx'.elim (fun h => h.1) (fun h => h.1)).trans hL'
  have zero x (hx : x ∈ allLeaves) (p : Fin m) (t : ℝ) (ht : t < x.2.1 p) :
      ZeroSubtree (retainedWordPacket hm C D x.1).1.tree
        (PacketLabel.child p (prefixCoefficients x.2.1 p) t) := by
    obtain ⟨L', hL', hx'⟩ := Set.mem_iUnion₂.mp hx
    exact (readOrFreeLeaf_zero Dc (retainedChain_freeZeroSubtrees hm C D positive) L' a0
      (fun w hw => below w (hw.trans hL')) hx').2.2 p t ht
  obtain ⟨data, U, jets, side, θ, lead, Lc, opened, centre, θ0, serves⟩ :=
    H.jointLeafRead close operands e hm positive L allLeaves finite zero
  let chain : DerivativeChain C hm := { Dc with data := data }
  obtain ⟨angle, angle0, angleLe⟩ := exists_pos_le_on (Set.finite_univ (α := Fin m)) θ (fun j _ => θ0 j)
  obtain ⟨Z, openZ, zeroZ, coeffs⟩ := retainedChain_zeroCoefficientJetsOn hm C D positive L
  obtain ⟨E, Jr, N, openN, centreN, reps⟩ := retainedChain_repsFixedByWords hm C D continuation positive L
  let outer : InteriorLead (some minimum) := ⟨max 0 (max minimum lead), (le_max_left _ _).trans (le_max_right _ _)⟩
  have earlier : lead ≤ InteriorLead.value (some minimum) outer := (le_max_right _ _).trans (le_max_right _ _)
  let A := U ∩ Z ∩ N ∩ area
  refine ⟨max (max jets Jr) J, E ++ asks, A, outer, ((opened.inter openZ).inter openN).inter openArea,
    ⟨⟨⟨centre, zeroZ⟩, centreN⟩, centreArea⟩, fun words keeps inside jet taylor =>
      ⟨max side floor, fun bound => ⟨θ, angle, θ0, angle0, ?_⟩⟩⟩
  intro c _ marked grown askedC within demands hside hret hnon gaps
  have hL : wordBound c.request' ≤ L := c.wordBound_le_asked inside
  have jet' : max (max jets Jr) J ≤ c.request'.jetOrder := by rw [c.before.jetOrder]; exact jet
  have taylor' : max (max jets Jr) J ≤ c.request'.taylorOrder := by rw [c.before.taylorOrder]; exact taylor
  have angles j : (D.plan c.Q).working.maximumJoinEpsilon j ≤ θ j := by
    by_cases hj : j ∈ c.request'.retainedJoins
    · exact (c.working.2.2.2.2.2.1 j).trans (hret j hj)
    · exact (hnon j hj).trans (angleLe j (Set.mem_univ _))
  have sub : A ⊆ U ∩ Z ∩ N := inter_subset_left
  have cert := (serves _ words c (sub.trans (inter_subset_left.trans inter_subset_left)) marked within hL
    (le_of_max_le_left (le_of_max_le_left jet')) (le_of_max_le_left (le_of_max_le_left taylor'))
    (le_of_max_le_left hside) angles).later earlier
  let valid (i : c.ι) (z : ℂ) : Prop := InteriorLead.value (some minimum) outer ≤ familyLead c.A i z
  have gapsAt : ZeroPrefixGapsOn c.request' c.O valid := by
    have nonneg : 0 ≤ InteriorLead.value (some minimum) outer := le_max_left _ _
    simpa only [Option.isSome_some, if_true, id_eq, max_eq_right nonneg, valid] using gaps
  obtain ⟨far, common, ready⟩ := c.atTargets
  obtain ⟨far', common', _, cover⟩ := exists_response_cover c.O common ready
  have jetW := jet'.trans c.working.2.2.2.2.2.2.2.2.1
  have taylorW := taylor'.trans c.working.2.2.2.2.2.2.2.2.2.1
  have repsC : BandRepReads c chain far' := reps _ words c far' hL
    (fun q mem => demands q (List.mem_append_left _ mem))
    (le_of_max_le_right (le_of_max_le_left jetW)) (le_of_max_le_right (le_of_max_le_left taylorW))
    (subset_closure.trans (c.closed.trans (sub.trans inter_subset_right))) common' cover
  have growthWith : BandGrowthWith c chain far' G := grows _ words c marked grown askedC within
    (fun q mem => demands q (List.mem_append_right _ mem)) hL
    (le_of_max_le_right jetW) (le_of_max_le_right taylorW)
    (subset_closure.trans (c.closed.trans inter_subset_right)) (le_of_max_le_right hside) far' common'
  have includes : leaves (wordBound c.request') ⊆ allLeaves :=
    fun x hx => Set.mem_iUnion₂.mpr ⟨wordBound c.request', hL, hx⟩
  have bounds := c.insideBoundSequences_preparedBoundedOn chain branches common' cover gapsAt (fun _ _ h => h) repsC G0 growthWith
    (cert.mono fun _ hx => includes (Or.inl (readLeaves_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hx)))
  have free := c.insideFreeSequences_preparedBoundedOn chain branches common' cover gapsAt (fun _ _ h => h) repsC G0 growthWith a0
    (cert.mono fun _ hx => includes (by
      rcases hx with h | h
      · exact Or.inl (readLeaves_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) h)
      · exact Or.inr h))
  have limits := c.insideLimitSequences_preparedBoundedOn chain branches common' cover gapsAt (fun _ _ h => h) repsC G0 growthWith
    coeffs hL (sub.trans (inter_subset_left.trans inter_subset_right))
    (cert.mono fun _ hx => includes (Or.inl (readLeaves_mono (Set.singleton_subset_iff.mpr
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) hx)))
  exact ⟨bounds, limits, free⟩

theorem ScheduledSourcedChart.inside_one (H : ScheduledSourcedChart V near order Y)
    (close : UsesPaidContinuations K) (operands : DerivativeRule.PreparedOperands K)
    (one : m = 1) (e : Fin v) : H.BoundedMember e :=
  H.inside close operands e (by omega) fun _ => symbolGrowthOnRequests_of_one one _ _

#print axioms symbolGrowthOnRequests_of_one
#print axioms ScheduledSourcedChart.inside
#print axioms ScheduledSourcedChart.inside_one

end Hilbert16.CleanRoom.Route
