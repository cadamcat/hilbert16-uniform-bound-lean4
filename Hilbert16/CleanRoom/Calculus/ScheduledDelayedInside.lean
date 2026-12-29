import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.PositiveJointWiring
import Hilbert16.CleanRoom.Calculus.ScheduledPointComparison
/-! # The uniform estimates for all interior columns on the scheduled chart

One inventory pays the symbol, representative and terminal reads.
The gap is needed on the interval preceding the target so the
interior estimates use a later start. The difference is fixed
before the control family or the desired tolerance is known.
Source: `03-separation.tex:91–112,142–172,435–499,1335–1374`,
`04-calculus.tex:34–77,223–241,356–402,494–537,540–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {near : ℕ → Set (ComplexSpace n)} {order : ℕ} {Y : Fin v → FrameAtom K}
  {hm : 0 < m} {D : PacketData C} {S : RoomComplexPathSupply C D}

def ScheduledSourcedChart.DelayedMember (H : ScheduledSourcedChart V near order Y) (e : Fin v) : Prop :=
  ∀ minimum, InsideCoreMarkWithStart (fun t => t - bandDelay) .bounded (some (minimum + bandDelay))
    (H.datum e) (H.paths e) V.mark

set_option maxHeartbeats 8500000 in
theorem ScheduledSourcedChart.delayedMember (H : ScheduledSourcedChart V near order Y)
    (close : UsesPaidContinuations K) (operands : DerivativeRule.PreparedOperands K)
    (e : Fin v) : H.DelayedMember e := by
  classical
  have hm : 0 < m := (Nat.zero_le _).trans_lt K.firstBand.isLt
  intro minimum
  let C := (Y e).core
  let D := H.datum e
  let continuation := H.paths e
  apply insideCoreMark_of_sequencesWithStart
  intro _ _ positive branches request germ asked
  let Dc := retainedChain hm C D positive
  let L := asked.sum List.length
  obtain ⟨G, asks, J, area, floor, G0, openArea, centreArea, grows⟩ :=
    scheduledPaidBandGrowth D continuation hm positive L
  obtain ⟨a, a0, below⟩ := exists_free_exponent Dc L
  let leaves (L' : ℕ) : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) :=
    ReadLeaves Dc L' {((0 : Space m), (0 : ℝ))}
      {a + ((L' : ℝ) + 1) * G, ((L' : ℝ) + 1) * G + 1} ∪ FreeLeaves Dc L' a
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
  let initial := max 0 (max minimum lead)
  have initial0 : 0 ≤ initial := le_max_left _ _
  let outer : InteriorLead (some (minimum + bandDelay)) :=
    ⟨initial + bandDelay, add_le_add_left ((le_max_left _ _).trans (le_max_right _ _)) _⟩
  have earlier : lead ≤ initial := (le_max_right _ _).trans (le_max_right _ _)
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
  have gapsAt : ZeroPrefixGapsOn c.request' c.O (fun i z => initial ≤ familyLead c.A i z) := by
    change ZeroPrefixGapsOn c.request' c.O
      (fun i z => max 0 (initial + bandDelay - bandDelay) ≤ familyLead c.A i z) at gaps
    simpa only [add_sub_cancel_right, max_eq_right initial0] using gaps
  obtain ⟨far, common, ready⟩ := c.atTargets
  obtain ⟨far', common', _, cover⟩ := exists_response_cover c.O common ready
  have jetW := jet'.trans c.working.2.2.2.2.2.2.2.2.1
  have taylorW := taylor'.trans c.working.2.2.2.2.2.2.2.2.2.1
  have repsC : BandRepReads c chain far' := reps _ words c far' hL
    (fun q mem => demands q (List.mem_append_left _ mem))
    (le_of_max_le_right (le_of_max_le_left jetW)) (le_of_max_le_right (le_of_max_le_left taylorW))
    (subset_closure.trans (c.closed.trans (sub.trans inter_subset_right))) common' cover
  have growthWith : PaidBandGrowth c chain far' G := grows _ words c askedC
    (fun q mem => demands q (List.mem_append_right _ mem)) hL
    (le_of_max_le_right jetW) (le_of_max_le_right taylorW)
    (subset_closure.trans (c.closed.trans inter_subset_right)) (le_of_max_le_right hside) far'
  have includes : leaves (wordBound c.request') ⊆ allLeaves :=
    fun x hx => Set.mem_iUnion₂.mpr ⟨wordBound c.request', hL, hx⟩
  have comp : PointComparison c chain far' G initial := ⟨branches, cover, gapsAt, repsC, G0, growthWith⟩
  by_cases used : c.request'.derivatives.Nonempty
  · obtain ⟨w, hw⟩ := used
    have empty := c.working.2.2.1 (c.request'.derivatives_sublist w hw [] (List.nil_sublist w))
    exact comp.complete common' within (H.width e c.Q) empty initial0 coeffs hL
      (sub.trans (inter_subset_left.trans inter_subset_right))
      (cert.mono fun _ hx => includes (Or.inl (readLeaves_mono (Set.singleton_subset_iff.mpr
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hx))) a0
      (cert.mono fun _ hx => includes (by
        rcases hx with h | h
        · exact Or.inl (readLeaves_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) h)
        · exact Or.inr h))
  · exact ⟨⟨far, common, fun word hw => (used ⟨word, hw⟩).elim⟩,
      ⟨far, common, fun word hw => (used ⟨word, hw⟩).elim⟩,
      ⟨far, common, fun word hw => (used ⟨word, hw⟩).elim⟩⟩

end Hilbert16.CleanRoom.Route
