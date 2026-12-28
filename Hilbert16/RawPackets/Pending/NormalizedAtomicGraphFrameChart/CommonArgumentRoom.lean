import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FlagSequences.Extensions
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.Source.NormalizedGraphChamber
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearRealChart
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.NormalizedChambers
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.OrdinaryAtomRooms
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.OrdinaryLimits
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.RealChartRestriction
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # One independent room for all normalized arguments and chambers -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences Hilbert16.LocalElimination
open scoped Topology

/-- The same ordinary call factor survives restriction of the actual chart
and its ordinary domain. -/
theorem CallOrdinaryArguments.restrict {d : ℕ} {input : ℕ → Space d}
    {D : LinearFlagReduction input} {E : RetainingExtension D.flag}
    {C C' : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit}
    {P : PrimitiveCall d} {R : TerminalCallSequenceRegime P input}
    {O : Set (Space E.ordinaryCount)} (h : CallOrdinaryArguments D E C R O)
    (hscale : C'.scale = C.scale) (hsub : C'.ordinaryDomain ⊆ O) :
    CallOrdinaryArguments D E C' R C'.ordinaryDomain := by
  obtain ⟨args, hidentity, hroom⟩ := h
  refine ⟨args, ?_, fun t ht => hroom t (hsub ht)⟩
  intro x
  simpa only [retainedAffineMap, hscale] using hidentity x

/-- The same ordinary atom factor survives restriction of the actual chart
and its ordinary domain. -/
theorem AtomOrdinaryArguments.restrict {d calls : ℕ} {P : Fin calls → PrimitiveCall d}
    {input : ℕ → Space d} {D : LinearFlagReduction input} {E : RetainingExtension D.flag}
    {C C' : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit}
    {A : RawPacketCovers.TerminalAtom P} {O : Set (Space E.ordinaryCount)}
    (h : AtomOrdinaryArguments D E C A O) (hscale : C'.scale = C.scale)
    (hsub : C'.ordinaryDomain ⊆ O) :
    AtomOrdinaryArguments D E C' A C'.ordinaryDomain := by
  cases A with
  | ordinaryAnalytic arity op slot =>
    obtain ⟨args, hidentity, hroom⟩ := h
    refine ⟨args, ?_, fun t ht => hroom t (hsub ht)⟩
    intro x
    simpa only [retainedAffineMap, hscale] using hidentity x
  | _ => trivial

private theorem commonArgumentRoomWith
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (N : NormalizedTerminalAtomicGraph G sequence)
    (D : LinearFlagReduction (terminalGraphSequence N.graph)) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hhit : ∀ q, retainedAffineMap D E C (C.reference q) =
      terminalGraphSequence N.graph (D.subsequence (E.subsequence q)))
    (RoomLaw : Set (Space E.freeCount) → Prop)
    (select : ∀ O : Set (Space E.ordinaryCount), IsOpen O → E.flag.ordinaryLimit ∈ O →
      ∃ r : ℝ, 0 < r ∧
        Metric.closedBall E.flag.ordinaryLimit r ⊆ C.ordinaryDomain ∩ O ∧
        ∃ U : Set (Space E.freeCount), IsOpen U ∧ U ⊆ C.freeDomain ∧
          (∀ᶠ q in atTop,
            (fun j => C.reference q (Fin.castAdd E.freeCount j)) ∈
              Metric.ball E.flag.ordinaryLimit r ∧
            (fun j => C.reference q (Fin.natAdd E.ordinaryCount j)) ∈ U) ∧
          (∀ t ∈ Metric.closedBall E.flag.ordinaryLimit r, ∀ s ∈ U, ∀ j,
            ∀ i : Fin (callChamberCount (N.calls j)),
              callChamberLower (N.calls j) i <
                callChamberLinear (N.calls j) i (retainedAffineMap D E C (Fin.append t s))) ∧
          RoomLaw U) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ),
      ∃ C' : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit,
        C'.domain ⊆ C.domain ∧ C'.scale = C.scale ∧ C'.background = C.background ∧
        C'.flag = C.flag.reindex σ hσ ∧
        (∀ q, C'.reference q = C.reference (σ q)) ∧
        (∀ q, retainedAffineMap D E C' (C'.reference q) =
          terminalGraphSequence N.graph (D.subsequence (E.subsequence (σ q)))) ∧
        (∀ j, CallOrdinaryArguments D E C' (N.calls j) C'.ordinaryDomain) ∧
        (∀ i, AtomOrdinaryArguments D E C' (N.presentation.atom i) C'.ordinaryDomain) ∧
        (∀ x ∈ C'.domain, ∀ j, ∀ i : Fin (callChamberCount (N.calls j)),
            callChamberLower (N.calls j) i <
              callChamberLinear (N.calls j) i (retainedAffineMap D E C' x)) ∧
        RoomLaw C'.freeDomain := by
  obtain ⟨O, hopen, hb, hcalls, hatoms⟩ := normalized_graph_ordinary_room N D E C hhit
  obtain ⟨radius, hpositive, hinside, U, hUopen, hUsub, hcovered, hchambers, hlaw⟩ :=
    select O hopen hb
  have hOsub : Metric.ball E.flag.ordinaryLimit radius ⊆ C.ordinaryDomain :=
    fun t ht => (hinside (Metric.ball_subset_closedBall ht)).1
  obtain ⟨σ, hσ, C', hO, hU, hdomain, hscale, hbg, hflag, href⟩ :=
    restrictedRealFlagChart_exists C (Metric.ball E.flag.ordinaryLimit radius) U
      Metric.isOpen_ball (Metric.mem_ball_self hpositive) hOsub hUopen hUsub hcovered
  have hmap : retainedAffineMap D E C' = retainedAffineMap D E C := by
    funext x
    simp only [retainedAffineMap, hscale]
  have hsmall : C'.ordinaryDomain ⊆ O := by
    intro t ht
    exact (hinside (Metric.ball_subset_closedBall (hO ▸ ht))).2
  refine ⟨σ, hσ, C', hdomain, hscale, hbg, hflag, href, ?_,
    fun j => (hcalls j).restrict hscale hsmall,
    fun i => (hatoms i).restrict hscale hsmall, ?_, hU.symm ▸ hlaw⟩
  · intro q
    rw [hmap, href q, hhit (σ q)]
  · intro x hx j i
    let t : Space E.ordinaryCount := fun l => x (Fin.castAdd E.freeCount l)
    let s : Space E.freeCount := fun l => x (Fin.natAdd E.ordinaryCount l)
    have ht : t ∈ Metric.closedBall E.flag.ordinaryLimit radius :=
      Metric.ball_subset_closedBall (by simpa only [hO] using hx.1)
    have hs : s ∈ U := by simpa only [hU] using hx.2
    have hsplit : Fin.append t s = x := by
      ext l
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [t, s]
    rw [hmap]
    simpa only [hsplit] using hchambers t ht s hs j i

/-- Select the saturated free room for the normalized chamber and retain
its forward law on the same restricted chart.
Source: 02-flags.tex:197–259,288–337; 11-counting.tex:838–871. -/
theorem normalized_graph_common_argument_room_with_forwardFreeSet
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (N : NormalizedTerminalAtomicGraph G sequence)
    (D : LinearFlagReduction (terminalGraphSequence N.graph)) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hdependent : ∀ i, E.oldNode i ∉ range E.signature.freeNode)
    (hlogs : ∀ i j, E.signature.coefficient (E.oldNode i) j ≠ 0 →
      j ∉ range E.signature.freeNode)
    (full : C.freeDomain = positiveFreeDomain E.freeCount)
    (hhit : ∀ q, retainedAffineMap D E C (C.reference q) =
      terminalGraphSequence N.graph (D.subsequence (E.subsequence q))) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ),
      ∃ C' : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit,
        C'.domain ⊆ C.domain ∧ C'.scale = C.scale ∧ C'.background = C.background ∧
        C'.flag = C.flag.reindex σ hσ ∧
        (∀ q, C'.reference q = C.reference (σ q)) ∧
        (∀ q, retainedAffineMap D E C' (C'.reference q) =
          terminalGraphSequence N.graph (D.subsequence (E.subsequence (σ q)))) ∧
        (∀ j, CallOrdinaryArguments D E C' (N.calls j) C'.ordinaryDomain) ∧
        (∀ i, AtomOrdinaryArguments D E C' (N.presentation.atom i) C'.ordinaryDomain) ∧
        (∀ x ∈ C'.domain, ∀ j, ∀ i : Fin (callChamberCount (N.calls j)),
            callChamberLower (N.calls j) i <
              callChamberLinear (N.calls j) i (retainedAffineMap D E C' x)) ∧
        ForwardFreeSet E.signature E.flag.ordinaryLimit C'.freeDomain :=
  commonArgumentRoomWith N D E C hhit
    (ForwardFreeSet E.signature E.flag.ordinaryLimit)
    (normalizedGraph_maximalChamber_with_forwardFreeSet N D E C full hdependent hlogs hhit)

/-- Read the restricted chart's selected room law on a core. -/
theorem normalized_graph_common_argument_room_with_forward
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (N : NormalizedTerminalAtomicGraph G sequence)
    (D : LinearFlagReduction (terminalGraphSequence N.graph)) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hdependent : ∀ i, E.oldNode i ∉ range E.signature.freeNode)
    (hlogs : ∀ i j, E.signature.coefficient (E.oldNode i) j ≠ 0 →
      j ∉ range E.signature.freeNode)
    (full : C.freeDomain = positiveFreeDomain E.freeCount)
    (hhit : ∀ q, retainedAffineMap D E C (C.reference q) =
      terminalGraphSequence N.graph (D.subsequence (E.subsequence q))) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ),
      ∃ C' : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit,
        C'.domain ⊆ C.domain ∧ C'.scale = C.scale ∧ C'.background = C.background ∧
        C'.flag = C.flag.reindex σ hσ ∧
        (∀ q, C'.reference q = C.reference (σ q)) ∧
        (∀ q, retainedAffineMap D E C' (C'.reference q) =
          terminalGraphSequence N.graph (D.subsequence (E.subsequence (σ q)))) ∧
        (∀ j, CallOrdinaryArguments D E C' (N.calls j) C'.ordinaryDomain) ∧
        (∀ i, AtomOrdinaryArguments D E C' (N.presentation.atom i) C'.ordinaryDomain) ∧
        (∀ x ∈ C'.domain, ∀ j, ∀ i : Fin (callChamberCount (N.calls j)),
            callChamberLower (N.calls j) i <
              callChamberLinear (N.calls j) i (retainedAffineMap D E C' x)) ∧
        ∀ {Tag : Type} (K : PacketCore Tag E.signature E.ordinaryCount E.flag.ordinaryLimit),
          K.freeDomain = C'.freeDomain → RootForwardFreeRoom K := by
  obtain ⟨σ, hσ, C', domain, scale, background, flag, reference, hit, calls, atoms, chambers, forward⟩ :=
    normalized_graph_common_argument_room_with_forwardFreeSet N D E C hdependent hlogs full hhit
  refine ⟨σ, hσ, C', domain, scale, background, flag, reference, hit, calls, atoms, chambers, ?_⟩
  intro Tag K room
  change ForwardFreeSet _ _ K.freeDomain
  rwa [room]

/-- A tail restriction of the same saturated chart admits all actual finite
argument balls and clock chambers throughout its independent product domain.
The scale and background functions, argument factors and reference hits are
retained together. Source: 02-flags.tex:197–259; 11-counting.tex:838–871. -/
theorem normalized_graph_common_argument_room
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (N : NormalizedTerminalAtomicGraph G sequence)
    (D : LinearFlagReduction (terminalGraphSequence N.graph)) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hdependent : ∀ i, E.oldNode i ∉ range E.signature.freeNode)
    (hlogs : ∀ i j, E.signature.coefficient (E.oldNode i) j ≠ 0 →
      j ∉ range E.signature.freeNode)
    (hhit : ∀ q, retainedAffineMap D E C (C.reference q) =
      terminalGraphSequence N.graph (D.subsequence (E.subsequence q))) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ),
      ∃ C' : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit,
        C'.domain ⊆ C.domain ∧ C'.scale = C.scale ∧ C'.background = C.background ∧
        C'.flag = C.flag.reindex σ hσ ∧
        (∀ q, C'.reference q = C.reference (σ q)) ∧
        (∀ q, retainedAffineMap D E C' (C'.reference q) =
          terminalGraphSequence N.graph (D.subsequence (E.subsequence (σ q)))) ∧
        (∀ j, CallOrdinaryArguments D E C' (N.calls j) C'.ordinaryDomain) ∧
        (∀ i, AtomOrdinaryArguments D E C' (N.presentation.atom i) C'.ordinaryDomain) ∧
        ∀ x ∈ C'.domain, ∀ j, ∀ i : Fin (callChamberCount (N.calls j)),
          callChamberLower (N.calls j) i <
            callChamberLinear (N.calls j) i (retainedAffineMap D E C' x) := by
  obtain ⟨σ, hσ, C', hdomain, hscale, hbg, hflag, href, hhit', hcalls, hatoms, hchambers, _⟩ :=
    commonArgumentRoomWith N D E C hhit (fun _ => True) fun O hopen hb => by
      obtain ⟨r, hpos, hinside, U, hUopen, hUsub, hcovered, hchambers⟩ :=
        normalized_graph_clock_chamber_room N D E C hdependent hlogs hhit O hopen hb
      exact ⟨r, hpos, hinside, U, hUopen, hUsub, hcovered, hchambers, trivial⟩
  exact ⟨σ, hσ, C', hdomain, hscale, hbg, hflag, href, hhit', hcalls, hatoms, hchambers⟩

#print axioms normalized_graph_common_argument_room_with_forwardFreeSet

end Hilbert16.RawPackets
