import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ExactZeroPrefix
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedInputs
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveInsideFree
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveNegativeJetsParts
import Hilbert16.CleanRoom.Calculus.PositiveNegativeReduction
import Hilbert16.CleanRoom.Calculus.PositiveNegativeWordBounds
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveSideParts
import Hilbert16.CleanRoom.Calculus.PreparedNegativeRate
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowWorkingWordValueReads
import Hilbert16.CleanRoom.Calculus.ZeroLeafPreparedWordTests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # Negative word values at configured cleanup points

At a forward target the response and its seed have the same rates and
gaps. The contours and side power place the sufficiently far points
inside the region used for the selected word values. The physical lead
is measured at the seed's cut.
Source: 03-separation.tex:91–112,1236–1264,1335–1392;
04-calculus.tex:46–77,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {room : Set (ComplexSpace n)} {words : PacketRequest m n k b}

private theorem eventually_of_eventually_add {p : ℕ → Prop} {N : ℕ}
    (h : ∀ᶠ q in atTop, p (q + N)) : ∀ᶠ q in atTop, p q := by
  obtain ⟨M, ready⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨M + N, fun q after => ?_⟩
  simpa only [Nat.sub_add_cancel (by omega : N ≤ q)] using ready (q - N) (by omega)

set_option maxHeartbeats 5500000 in
/-- The selected word reader gives the values used in the induction on
subwords, with one common physical lead past the seed's cut. -/
theorem CoreConfiguration.negativeValuesAtOn_of_workingWords {hm : 0 < m}
    (c : CoreConfiguration D S room words) (Dc : DerivativeChain C hm)
    {lead angle weight power decay : ℝ} (power4 : power ≤ 4)
    (angles : ∀ i j, 2 * (c.O.family.test i).geometry.epsilon j ≤ angle)
    (weights : ∀ i, weight ≤ (c.O.family.test i).geometry.sideWeight)
    (powers : ∀ i, (c.O.family.test i).geometry.sidePower ≤ power)
    (read : ∀ (sign : Bool) (j : Fin m) (hp : j.val + 1 < m) (i : ℕ → c.ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ (c.O.family.test (i q)).admittedRegion (leafThreshold c.O.bounds.threshold q) sign j .fringe ∧
        (c.A.test (i q)).workingAnchor - (D.plan c.Q).working.backstep + lead ≤ (z q).re ∧
        InnerVerticalAt (c.O.family.test (i q)) angle weight power sign j (z q)) →
      WordValuesAlong Dc c.O.family c.O.evaluation (OwningSymbols.wordBound c.request') sign j hp decay i z) :
    c.NegativeValuesAtOn Dc decay (c.PastLead lead) := by
  intro p sign j hp band after targets _
  let i q := (p q).i
  let z q := (p q).z
  have levels (q : ℕ) : (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re := (targets q).2.2
  have fringe (q : ℕ) : z q ∈ ((c.O.family.test (i q)).geometry.room sign j).fringe := by
    rw [← (band q).1, ← (band q).2]
    exact (p q).hz
  have err := c.eventually_side_parts one_pos i (fun q => (z q).re) levels
  have threshold : CommonFar c.A c.O.bounds.threshold := by
    intro e he
    obtain ⟨t, ht, eq⟩ := c.O.bounds.threshold_expressions e he
    obtain ⟨s, hs, same⟩ := c.O.family_threshold_expressions t ht
    rw [eq, same]
    exact c.rateGap s hs
  have ready := eventually_ready_of_levels (P := fun q => (c.A.test (i q)).path) (u := fun q => (z q).re)
    levels c.O.bounds.threshold threshold
  have late : ∀ᶠ q : ℕ in atTop,
      c.O.bounds.threshold.Ready (c.O.family.test (i q)).path (z q).re ∧
        InnerVerticalAt (c.O.family.test (i q)) angle weight power sign j (z q) := by
    filter_upwards [err, ready, eventually_ge_atTop 11] with q error hB q11
    have start := (c.O.family.test (i q)).geometry.commonStart_lt_of_mem_room (fringe q).1
    have rdy := (c.O.ready_iff (i q) (rateGapLevelThreshold m q) (z q).re).mpr (levels q)
    have log11 := (show (11 : ℝ) ≤ q by exact_mod_cast q11).trans (rateGapLevelThreshold_log_ge rdy j)
    exact ⟨(c.O.ready_iff (i q) c.O.bounds.threshold (z q).re).mpr hB,
      innerVerticalAt_of_mem_fringe _ (fringe q) (error start).1 log11
        (angles (i q) j) (weights (i q)) (powers (i q)) power4⟩
  obtain ⟨N, lateN⟩ := eventually_atTop.mp late
  have points (q : ℕ) :
      z (q + N) ∈ (c.O.family.test (i (q + N))).admittedRegion (leafThreshold c.O.bounds.threshold q) sign j .fringe ∧
        (c.A.test (i (q + N))).workingAnchor - (D.plan c.Q).working.backstep + lead ≤ (z (q + N)).re ∧
        InnerVerticalAt (c.O.family.test (i (q + N))) angle weight power sign j (z (q + N)) := by
    have place := lateN (q + N) (Nat.le_add_left _ _)
    have cut := (c.O.family.test (i (q + N))).cut_lt_of_commonStart_lt
      ((c.O.family.test (i (q + N))).geometry.commonStart_lt_of_mem_room (fringe (q + N)).1)
    have level := rateGapLevelThreshold_ready_mono (q := (q : ℝ)) (by exact_mod_cast Nat.le_add_right q N)
      ((c.O.ready_iff _ _ _).mpr (levels (q + N)))
    refine ⟨⟨fringe (q + N), cut.le, fun e he => ?_⟩, after (q + N), place.2⟩
    exact (List.mem_append.mp he).elim (place.1 e) (level e)
  obtain ⟨reps, values⟩ := read sign j hp (fun q => i (q + N)) (fun q => z (q + N)) points
  refine ⟨fun w slot α hw negative label reachable => ?_, fun w α hw reachable negative label => ?_⟩
  · exact eventually_of_eventually_add (reps w slot α hw negative label reachable)
  · obtain ⟨M, estimate⟩ := values w α hw reachable negative label
    refine ⟨M, eventually_of_eventually_add (N := N) ?_⟩
    filter_upwards [estimate] with q h
    have eq := (band (q + N)).2
    simpa only [CoreConfiguration.joinAt, eq, i, z] using h

#print axioms CoreConfiguration.negativeValuesAtOn_of_workingWords

end Hilbert16.CleanRoom
