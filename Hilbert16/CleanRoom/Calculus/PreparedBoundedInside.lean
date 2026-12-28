import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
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
import Hilbert16.CleanRoom.Calculus.PositiveRetainedWiring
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
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The angular inside estimates from the chosen scalar answers

The finite leaf set is determined by the words, the symbol growth
exponent, and the free exponent. Its prepared comparisons are performed
on the selected lifts of those words, at a single lead fixed before the
families.
Source: `03-separation.tex:91–112,142–172,1211–1299,1335–1427`; `04-calculus.tex:494–605`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
  Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

set_option maxHeartbeats 8500000 in
/-- The selected word answers prove the inside estimates once symbol
growth has its request-level exponent. -/
theorem insideCoreMark_of_preparedBoundedWith {minimum : Option ℝ} (hm : 0 < m)
    (symbols : ∀ positive, GrowthFixedByWords D continuation (retainedChain hm C D positive))
    (prepared : ∀ positive (L : ℕ)
      (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)), leaves.Finite →
      (∀ x ∈ leaves, x.1.length ≤ L) →
      (∀ x ∈ leaves, ∀ (p : Fin m) (t : ℝ), t < x.2.1 p →
        ZeroSubtree (retainedWordPacket hm C D x.1).1.tree
          (PacketLabel.child p (prefixCoefficients x.2.1 p) t)) →
      ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (lead Lc : ℝ),
        IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < θ j) ∧
        ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) (c : CoreConfiguration D continuation room words),
          room ⊆ U → c.Marked mark → TerminalStripMode.familyWithin .bounded c.A → wordBound c.request' ≤ L →
          jets ≤ c.request'.jetOrder → jets ≤ c.request'.taylorOrder → side ≤ (D.plan c.Q).working.minimumSideWeight →
          (∀ j, (D.plan c.Q).working.maximumJoinEpsilon j ≤ θ j) →
          PreparedBoundedJointAlong c (retainedChain hm C D positive) leaves lead Lc) :
    InsideCoreMarkWith .bounded minimum D continuation mark := by
  classical
  refine insideCoreMark_of_sequencesWith (mode := .bounded) (minimum := minimum) ?_
  intro _ _ positive branches request germ asked
  let Dc := retainedChain hm C D positive
  let L := asked.sum List.length
  obtain ⟨G, G0, grows⟩ := symbols positive L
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
  obtain ⟨U, jets, side, θ, lead, Lc, opened, centre, θ0, serves⟩ :=
    prepared positive L
      allLeaves finite length zero
  obtain ⟨angle, angle0, angleLe⟩ := exists_pos_le_on (Set.finite_univ (α := Fin m)) θ (fun j _ => θ0 j)
  obtain ⟨Z, openZ, zeroZ, coeffs⟩ := retainedChain_zeroCoefficientJetsOn hm C D positive L
  obtain ⟨E, Jr, N, openN, centreN, reps⟩ := retainedChain_repsFixedByWords hm C D continuation positive L
  let outer : InteriorLead minimum := match minimum with
    | none => lead
    | some L => ⟨max 0 (max L lead), (le_max_left _ _).trans (le_max_right _ _)⟩
  have earlier : lead ≤ InteriorLead.value minimum outer := by
    cases minimum with
    | none => exact le_rfl
    | some L => exact (le_max_right L lead).trans (le_max_right 0 _)
  refine ⟨max jets Jr, E, U ∩ Z ∩ N, outer, (opened.inter openZ).inter openN, ⟨⟨centre, zeroZ⟩, centreN⟩,
    fun words keeps inside jet taylor => ⟨side, fun bound =>
      ⟨θ, angle, θ0, angle0, fun c _ marked grown _asked within demands hside hret hnon gaps => ?_⟩⟩⟩
  have hL : wordBound c.request' ≤ L := c.wordBound_le_asked inside
  have jet' : jets ≤ c.request'.jetOrder := by rw [c.before.jetOrder]; exact (le_max_left _ _).trans jet
  have taylor' : jets ≤ c.request'.taylorOrder := by rw [c.before.taylorOrder]; exact (le_max_left _ _).trans taylor
  have jetsR : Jr ≤ c.request'.jetOrder := by rw [c.before.jetOrder]; exact (le_max_right _ _).trans jet
  have taylorsR : Jr ≤ c.request'.taylorOrder := by rw [c.before.taylorOrder]; exact (le_max_right _ _).trans taylor
  have angles j : (D.plan c.Q).working.maximumJoinEpsilon j ≤ θ j := by
    by_cases hj : j ∈ c.request'.retainedJoins
    · exact (c.working.2.2.2.2.2.1 j).trans (hret j hj)
    · exact (hnon j hj).trans (angleLe j (Set.mem_univ _))
  have cert := (serves _ words c (inter_subset_left.trans inter_subset_left) marked within hL jet' taylor'
    hside angles).later earlier
  let valid (i : c.ι) (z : ℂ) : Prop := InteriorLead.value minimum outer ≤ familyLead c.A i z
  have gapsAt : ZeroPrefixGapsOn c.request' c.O valid := by
    cases minimum with
    | none => exact ZeroPrefixGaps.on gaps valid
    | some L =>
      have nonneg : 0 ≤ InteriorLead.value (some L) outer := le_max_left _ _
      simpa only [Option.isSome_some, if_true, id_eq, max_eq_right nonneg, valid] using gaps
  obtain ⟨far, common, ready⟩ := c.atTargets
  obtain ⟨far', common', _, cover⟩ := exists_response_cover c.O common ready
  have repsC : BandRepReads c Dc far' := reps _ words c far' hL demands
    (jetsR.trans c.working.2.2.2.2.2.2.2.2.1) (taylorsR.trans c.working.2.2.2.2.2.2.2.2.2.1)
    (subset_closure.trans (c.closed.trans inter_subset_right)) common' cover
  have growthWith : BandGrowthWith c Dc far' G := GrowthFixedByWords.growthWith grows c far' hL grown
  have includes : leaves (wordBound c.request') ⊆ allLeaves :=
    fun x hx => Set.mem_iUnion₂.mpr ⟨wordBound c.request', hL, hx⟩
  have bounds := c.insideBoundSequences_preparedBoundedOn Dc branches common' cover gapsAt (fun _ _ h => h) repsC G0 growthWith
    (cert.mono fun _ hx => includes (Or.inl (readLeaves_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hx)))
  have free := c.insideFreeSequences_preparedBoundedOn Dc branches common' cover gapsAt (fun _ _ h => h) repsC G0 growthWith a0
    (cert.mono fun _ hx => includes (by
      rcases hx with h | h
      · exact Or.inl (readLeaves_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) h)
      · exact Or.inr h))
  have limits := c.insideLimitSequences_preparedBoundedOn Dc branches common' cover gapsAt (fun _ _ h => h) repsC G0 growthWith
    coeffs hL (inter_subset_left.trans inter_subset_right)
    (cert.mono fun _ hx => includes (Or.inl (readLeaves_mono (Set.singleton_subset_iff.mpr
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) hx)))
  exact ⟨bounds, limits, free⟩

theorem insideCoreMark_of_preparedBounded (hm : 0 < m)
    (symbols : ∀ positive, GrowthFixedByWords D continuation (retainedChain hm C D positive))
    (prepared : ∀ positive (L : ℕ)
      (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)), leaves.Finite →
      (∀ x ∈ leaves, x.1.length ≤ L) →
      (∀ x ∈ leaves, ∀ (p : Fin m) (t : ℝ), t < x.2.1 p →
        ZeroSubtree (retainedWordPacket hm C D x.1).1.tree
          (PacketLabel.child p (prefixCoefficients x.2.1 p) t)) →
      ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (lead Lc : ℝ),
        IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < θ j) ∧
        ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) (c : CoreConfiguration D continuation room words),
          room ⊆ U → c.Marked mark → TerminalStripMode.familyWithin .bounded c.A → wordBound c.request' ≤ L →
          jets ≤ c.request'.jetOrder → jets ≤ c.request'.taylorOrder → side ≤ (D.plan c.Q).working.minimumSideWeight →
          (∀ j, (D.plan c.Q).working.maximumJoinEpsilon j ≤ θ j) →
          PreparedBoundedJointAlong c (retainedChain hm C D positive) leaves lead Lc) :
    InsideCoreMarkUsing .bounded D continuation mark :=
  insideCoreMark_of_preparedBoundedWith (minimum := none) hm symbols prepared


#print axioms insideCoreMark_of_preparedBounded

end Hilbert16.CleanRoom.JointGrowth
