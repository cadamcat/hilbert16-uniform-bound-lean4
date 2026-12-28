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
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFixedSeedInside
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedSource
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveFreeInterior
import Hilbert16.CleanRoom.Calculus.PositiveFreeJoint
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveJetsInterior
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
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # Inside angular estimates at a prescribed ceiling -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
  Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- The inside estimates for a finite set of words at a prescribed
retained ceiling and a lead at least the one used for cleanup.
The room, orders, and free angle are fixed before the carried family.
Source: `03-separation.tex:91–147,1335–1427` and `04-calculus.tex:494–605`. -/
abbrev BoundedInsideEstimatesAt (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (asked : Finset (List (ComplexDerivativeSlot (n + k)))) (cap : Fin m → ℝ) (minimum : ℝ) : Prop :=
  ∃ (J : ℕ) (E : List (PacketRequest m n k b)) (room : Set (ComplexSpace n)) (lead lower angle : ℝ),
    IsOpen room ∧ complexify b ∈ room ∧ 0 ≤ lead ∧ minimum ≤ lead ∧ 0 < angle ∧
    ∀ words : PacketRequest m n k b, words.derivatives ⊆ asked → J ≤ words.jetOrder → J ≤ words.taylorOrder →
      ∀ c : CoreConfiguration D continuation room words, c.Marked mark → c.Grown →
        TerminalStripMode.familyWithin .bounded c.A → c.Demands E →
        lower ≤ (D.plan c.Q).working.minimumSideWeight →
        (∀ j ∈ c.request'.retainedJoins, c.request'.maximumJoinEpsilon j ≤ cap j) →
        (∀ j, j ∉ c.request'.retainedJoins → (D.plan c.Q).working.maximumJoinEpsilon j ≤ angle) →
        ZeroPrefixGapsOn c.request' c.O (fun i z => lead ≤ familyLead c.A i z) →
        ZeroPrefixJetBoundsInside c.request' c.O lead ∧
          ZeroPrefixJetLimitsInside c.request' c.O (some lead) ∧ ZeroPrefixFreeDecayInside c.request' c.O (some lead)

set_option maxHeartbeats 8500000 in
private theorem boundedInsideEstimatesAt_of_selectedPreparation (hm : 0 < m)
    (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C)
    (asked : Finset (List (ComplexDerivativeSlot (n + k)))) (allowed : (Fin m → ℝ) → Prop)
    (symbols : GrowthFixedByWords D continuation (retainedChain hm C D positive))
    (prepared : ∀ (L : ℕ) (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)), leaves.Finite →
      (∀ x ∈ leaves, x.1.length ≤ L) →
      (∀ x ∈ leaves, ∀ (p : Fin m) (t : ℝ), t < x.2.1 p →
        ZeroSubtree (retainedWordPacket hm C D x.1).1.tree
          (PacketLabel.child p (prefixCoefficients x.2.1 p) t)) →
      ∃ cap : Fin m → ℝ, allowed cap ∧ (∀ j, 0 < cap j) ∧
        PreparedBoundedJointAtCeiling continuation mark (retainedChain hm C D positive) L leaves cap) :
    ∃ cap : Fin m → ℝ, allowed cap ∧ (∀ j, 0 < cap j) ∧
      ∀ minimum, BoundedInsideEstimatesAt D continuation mark asked cap minimum := by
  classical
  let Dc := retainedChain hm C D positive
  let L := asked.sum List.length
  obtain ⟨G, G0, grows⟩ := symbols L
  obtain ⟨a, a0, below⟩ := exists_free_exponent Dc L
  let leaves (d : ℕ) : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) :=
    ReadLeaves Dc d {((0 : Space m), (0 : ℝ))}
      {((d : ℝ) + 1) * G, a + ((d : ℝ) + 1) * G, ((d : ℝ) + 1) * G + 1} ∪ FreeLeaves Dc d a
  let allLeaves := ⋃ d ∈ Set.Iic L, leaves d
  have finite : allLeaves.Finite :=
    (Set.finite_Iic L).biUnion fun d _ =>
      (finite_readLeaves Dc d (Set.finite_singleton _) (Set.toFinite _)).union (finite_freeLeaves Dc d a)
  have length x (hx : x ∈ allLeaves) : x.1.length ≤ L := by
    obtain ⟨d, hd, hx'⟩ := Set.mem_iUnion₂.mp hx
    exact (hx'.elim (fun h => h.1) (fun h => h.1)).trans hd
  have zero x (hx : x ∈ allLeaves) (p : Fin m) (t : ℝ) (ht : t < x.2.1 p) :
      ZeroSubtree (retainedWordPacket hm C D x.1).1.tree
        (PacketLabel.child p (prefixCoefficients x.2.1 p) t) := by
    obtain ⟨d, hd, hx'⟩ := Set.mem_iUnion₂.mp hx
    exact (readOrFreeLeaf_zero Dc (retainedChain_freeZeroSubtrees hm C D positive) d a0
      (fun w hw => below w (hw.trans hd)) hx').2.2 p t ht
  obtain ⟨cap, allowedCap, capPositive, U, jets, side, rootLead, lag, opened, centre, serves⟩ :=
    prepared L allLeaves finite length zero
  obtain ⟨angle, angle0, angleLe⟩ := exists_pos_le_on (Set.finite_univ (α := Fin m)) cap (fun j _ => capPositive j)
  obtain ⟨Z, openZ, zeroZ, coeffs⟩ := retainedChain_zeroCoefficientJetsOn hm C D positive L
  obtain ⟨E, Jr, N, openN, centreN, reps⟩ := retainedChain_repsFixedByWords hm C D continuation positive L
  refine ⟨cap, allowedCap, capPositive, ?_⟩
  intro minimum
  let lead := max 0 (max minimum rootLead)
  have earlier : rootLead ≤ lead := (le_max_right minimum rootLead).trans (le_max_right 0 _)
  refine ⟨max jets Jr, E, U ∩ Z ∩ N, lead, side, angle, (opened.inter openZ).inter openN, ⟨⟨centre, zeroZ⟩, centreN⟩,
    le_max_left 0 _, (le_max_left minimum rootLead).trans (le_max_right 0 _), angle0, ?_⟩
  intro words inside jet taylor c marked grown within demands hside hret hnon gaps
  have hL : wordBound c.request' ≤ L := c.wordBound_le_asked inside
  have jets' : jets ≤ c.request'.jetOrder := by rw [c.before.jetOrder]; exact (le_max_left _ _).trans jet
  have taylors' : jets ≤ c.request'.taylorOrder := by rw [c.before.taylorOrder]; exact (le_max_left _ _).trans taylor
  have jetsR : Jr ≤ c.request'.jetOrder := by rw [c.before.jetOrder]; exact (le_max_right _ _).trans jet
  have taylorsR : Jr ≤ c.request'.taylorOrder := by rw [c.before.taylorOrder]; exact (le_max_right _ _).trans taylor
  have angles j : (D.plan c.Q).working.maximumJoinEpsilon j ≤ cap j := by
    by_cases hj : j ∈ c.request'.retainedJoins
    · exact (c.working.2.2.2.2.2.1 j).trans (hret j hj)
    · exact (hnon j hj).trans (angleLe j (Set.mem_univ _))
  have cert := (serves _ words c (inter_subset_left.trans inter_subset_left) marked within hL jets' taylors'
    hside angles).later earlier
  obtain ⟨far, common, ready⟩ := c.atTargets
  obtain ⟨far', common', _, cover⟩ := exists_response_cover c.O common ready
  have repsC : BandRepReads c Dc far' := reps _ words c far' hL demands
    (jetsR.trans c.working.2.2.2.2.2.2.2.2.1) (taylorsR.trans c.working.2.2.2.2.2.2.2.2.2.1)
    (subset_closure.trans (c.closed.trans inter_subset_right)) common' cover
  have growthWith : BandGrowthWith c Dc far' G := GrowthFixedByWords.growthWith grows c far' hL grown
  have includes : leaves (wordBound c.request') ⊆ allLeaves :=
    fun x hx => Set.mem_iUnion₂.mpr ⟨wordBound c.request', hL, hx⟩
  have bounds := c.insideBoundSequences_preparedBoundedOn Dc pruned common' cover gaps (fun _ _ h => h) repsC G0 growthWith
    (cert.mono fun _ hx => includes (Or.inl (readLeaves_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hx)))
  have free := c.insideFreeSequences_preparedBoundedOn Dc pruned common' cover gaps (fun _ _ h => h) repsC G0 growthWith a0
    (cert.mono fun _ hx => includes (by
      rcases hx with h | h
      · exact Or.inl (readLeaves_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) h)
      · exact Or.inr h))
  have limits := c.insideLimitSequences_preparedBoundedOn Dc pruned common' cover gaps (fun _ _ h => h) repsC G0 growthWith
    coeffs hL (inter_subset_left.trans inter_subset_right)
    (cert.mono fun _ hx => includes (Or.inl (readLeaves_mono (Set.singleton_subset_iff.mpr
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) hx)))
  exact ⟨zeroPrefixJetBoundsInside_of_sequences bounds, zeroPrefixJetLimitsInside_of_sequencesUsing true limits,
    zeroPrefixFreeDecayInside_of_sequencesUsing true free⟩

set_option maxHeartbeats 8500000 in
/-- The selected word placements give the inside bounds, ordinary
limits and free decay at their prescribed input ceiling.
Source: `03-separation.tex:1335–1427` and `04-calculus.tex:541–605`. -/
theorem boundedInsideEstimatesAt_of_prepared (hm : 0 < m)
    (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C)
    (asked : Finset (List (ComplexDerivativeSlot (n + k)))) (cap : Fin m → ℝ) (capPositive : ∀ j, 0 < cap j)
    (minimum : ℝ) (symbols : GrowthFixedByWords D continuation (retainedChain hm C D positive))
    (prepared : ∀ (L : ℕ) (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)), leaves.Finite →
      (∀ x ∈ leaves, x.1.length ≤ L) →
      (∀ x ∈ leaves, ∀ (p : Fin m) (t : ℝ), t < x.2.1 p →
        ZeroSubtree (retainedWordPacket hm C D x.1).1.tree
          (PacketLabel.child p (prefixCoefficients x.2.1 p) t)) →
      ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side lead lag : ℝ), IsOpen U ∧ complexify b ∈ U ∧
        ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) (c : CoreConfiguration D continuation room words),
          room ⊆ U → c.Marked mark → TerminalStripMode.familyWithin .bounded c.A → wordBound c.request' ≤ L →
          jets ≤ c.request'.jetOrder → jets ≤ c.request'.taylorOrder → side ≤ (D.plan c.Q).working.minimumSideWeight →
          (∀ j, (D.plan c.Q).working.maximumJoinEpsilon j ≤ cap j) →
          PreparedBoundedJointAlong c (retainedChain hm C D positive) leaves lead lag) :
    BoundedInsideEstimatesAt D continuation mark asked cap minimum := by
  obtain ⟨selected, eq, _, read⟩ := boundedInsideEstimatesAt_of_selectedPreparation hm positive pruned asked
    (fun selected => selected = cap) symbols fun L leaves finite length zero =>
      ⟨cap, rfl, capPositive, prepared L leaves finite length zero⟩
  exact eq ▸ read minimum

namespace OwnAnswers

variable {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "WindowHistories" => (P.windowTrackedHistories service regime within)

/-- The native finite terminal calculation fixes one inside ceiling
for every minimum lead. The same ceiling serves the ordinary bounds,
limits and free decay.
Source: `03-separation.tex:91–147,1335–1427` and `04-calculus.tex:494–605`. -/
theorem exists_boundedInsideEstimatesAt_of_nativeWindow (hm : 0 < m)
    (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C)
    (later : (WindowHistories).LaterFamilies) (targets : (WindowHistories).TargetFamilies)
    (probes : (WindowHistories).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (continuation : RoomComplexPathSupply C ((WindowHistories).datum regime later targets probes order coherence))
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (orders : ∀ B, 10 ≤ (P.plan B).working.taylorOrder)
    (asked : Finset (List (ComplexDerivativeSlot (n + k))))
    (symbols : let D := (WindowHistories).datum regime later targets probes order coherence
      GrowthFixedByWords D continuation (retainedChain hm C D positive)) :
    let D := (WindowHistories).datum regime later targets probes order coherence
    ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧
      ∀ minimum, BoundedInsideEstimatesAt D continuation V.mark asked cap minimum := by
  intro D
  obtain ⟨cap, _, capPositive, read⟩ :=
    boundedInsideEstimatesAt_of_selectedPreparation hm positive pruned asked (fun _ => True) symbols
      (fun L leaves finite length zero => by
        obtain ⟨cap, capPositive, ready⟩ := exists_preparedBoundedJointAt_of_nativeWindow hm positive later targets
          probes order coherence continuation window backgrounds orders L leaves finite length zero
        exact ⟨cap, trivial, capPositive, ready⟩)
  exact ⟨cap, capPositive, read⟩

#print axioms exists_boundedInsideEstimatesAt_of_nativeWindow

end OwnAnswers

#print axioms boundedInsideEstimatesAt_of_prepared

end Hilbert16.CleanRoom.JointGrowth
