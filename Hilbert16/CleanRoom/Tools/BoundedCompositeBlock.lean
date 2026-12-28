import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.BoundedCompositeRooms
import Hilbert16.CleanRoom.Tools.BoundedCompositeStartRoom
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.FrontCompositeCore
import Hilbert16.CleanRoom.Tools.LateAddedAlong
import Hilbert16.CleanRoom.Tools.LateBefore
import Hilbert16.CleanRoom.Tools.PaddedChain
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.ZeroAfterAnchors
/-! # The block of the bounded composite

The block of a coarse family, without its references and members: a passive
closed start without quiet stores, which holds the inputs it adds along the
clock at their values at every earlier stage after which every correction is
late, ends with a restriction whenever its old chart does, runs its clock
through the end of the block, reads the anchors of the end along it, and has
its power room and its start room along the clock on the floor of the active
chart.

The composite of the plain prefix, the lift whose start is corrected in front,
and the block of the smaller family has this block along the clock of the
smaller family read through the composite start.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:84–98,233–262,598–605,645–656,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The block clauses of a coarse family along its clock, on the floor `δ`, with its power room on
the slice of the original free inputs. -/
def Segment.CoarseBlock {X I V : Endpoint source} (B : Segment X I V) (δ : NumericalWidth)
    (clock : ℕ → ℕ) : Prop :=
  B.retention.Passive ∧ B.retention.Closed B.clock ∧ B.retention.NoQuietStores ∧
    B.retention.LateAddedAlong clock ∧ B.retention.LastKind ∧
    (∃ v : ℕ → ℕ, StrictMono v ∧ clock = I.indexAt V B.earlier ∘ v ∧ I.AnchorsKeptAlong V B.earlier v) ∧
    (∃ pw : ℕ, 1 ≤ pw ∧ RoomIn (I.anchors.point ∘ clock) (δ.value ∘ B.clock ∘ clock) pw
      (frozenSlice I.oldFree (I.anchors.point ∘ clock)) I.field.core.realDomain) ∧
    B.retention.StartRoomAlong clock (δ.value ∘ B.clock ∘ clock)

set_option maxHeartbeats 4000000 in
/-- The composite of the plain prefix `C`, the closed lift `VV` whose start
opens with a selection and a correction and leaves its records after it, and
the closed block `B` of the smaller family has the block of a coarse family
along the clock of the smaller family read through the composite start, on the
floor of the active chart, when the prefix opens with an operation which does
not open and holds one correction after a late operation, the lift keeps its
room in a hit scale visible against the inherited floor, and the smaller block
holds its added inputs, the anchors of its end and its start room along its
clock. -/
theorem bounded_composite_block (solved : SolvedRoomCofinal source)
    {X W' U D : Endpoint source} {i : Fin (X.d+1)} {r : ℕ}
    (C : Segment X X W') (plain : C.Plain) (hits : C.Hits)
    (receipt : InductionCases.RegularPrefixReceipt C i r) (cuts : X.history.chain.cutsKeepSlices)
    (oneAdjust : (W'.path.drop X.path.length).countP (fun x => x.instruction.isAdjust) ≤ 1)
    (lateC : Instruction.LateBefore False (W'.instructions.drop X.path.length))
    (lateMem : ∃ i ∈ W'.instructions.drop X.path.length, i.Late)
    (headC : ∃ i, W'.instructions[X.path.length]? = some i ∧ ¬ i.Opens)
    (VV : Segment W' U D) (closedV : VV.retention.Closed VV.clock) (quietV : VV.retention.NoQuietStores)
    (alignedV : VV.ReferenceAligned) (hitsV : VV.Hits) {ρ : ℕ → ℝ} (roomV : VV.KeepsRoom ρ)
    (hpos : ∀ a, 0 < VV.hitScale ρ a)
    (sel : U.instructions[0]? = some .select) (front : U.instructions[1]? = some .adjust)
    (laterAdj : 1 ≤ (U.path.drop 2).countP (fun y => y.instruction.isAdjust))
    {S : InputPlace → Prop} (still : U.StillAfter 2 S)
    (ord : ∀ l < U.n - W'.n, S (.ordinary l)) (fr : ∀ j ∈ VV.retention.freshFree, S (.free j))
    {I' V' : Endpoint source} (B : Segment D I' V') (closedB : B.retention.Closed B.clock)
    (quietB : B.retention.NoQuietStores) {vB : ℕ → ℕ} (hvB : StrictMono vB)
    (lateB : B.retention.LateAddedAlong (I'.indexAt V' B.earlier ∘ vB))
    (alignedB : I'.AnchorsKeptAlong V' B.earlier vB)
    (δ : NumericalWidth) (hτ : StrictMono (C.index ∘ VV.index))
    (visible : Visible (alongFloor δ (C.index ∘ VV.index) hτ) (VV.hitScale ρ))
    (lower : B.retention.StartRoomAlong (I'.indexAt V' B.earlier ∘ vB)
      ((alongFloor δ (C.index ∘ VV.index) hτ).value ∘ B.clock ∘ (I'.indexAt V' B.earlier ∘ vB))) :
    ∃ (X' : Endpoint source) (q₁ : Retention X X') (t₁ : ℕ → ℕ) (R₁ : Segment X X' U)
      (J : Endpoint source) (q₂ : Retention X' J) (t₂ : ℕ → ℕ) (R₂ : Segment X J I'),
      q₁.Closed t₁ ∧ VV.retention.sameInsertion q₁ ∧ VV.retention.SlotsAlong q₁ ∧
      R₁.retention = C.retention.compose q₁ ∧ R₁.clock = C.clock ∘ t₁ ∧
      VV.retention.ReplayedBy VV.clock q₁ C R₁ ∧
      q₂.Closed t₂ ∧ B.retention.sameInsertion q₂ ∧ B.retention.SlotsAlong q₂ ∧
      R₂.retention = (R₁.extend VV.suffix).retention.compose q₂ ∧
      R₂.clock = (R₁.extend VV.suffix).clock ∘ t₂ ∧
      B.retention.ReplayedBy B.clock q₂ (R₁.extend VV.suffix) R₂ ∧
      (∀ᶠ a in atTop, (R₂.extend B.suffix).index a = C.index (VV.index (B.index a))) ∧
      R₁.ReferenceAligned ∧ J.AnchorsKeptAlong I' R₂.earlier (I'.indexAt V' B.earlier ∘ vB) ∧
      VV.retention.AlongFree (fun z => q₁.project (X'.inputAt U R₁.earlier z) =
        X.inputAt W' C.earlier (VV.retention.project z)) ∧
      B.retention.AlongFree (fun z => q₂.project (J.inputAt I' R₂.earlier z) =
        X'.inputAt D (R₁.extend VV.suffix).earlier (B.retention.project z)) ∧
      (∀ᶠ a in atTop, t₁ (X'.indexAt U R₁.earlier a) = X.indexAt W' C.earlier (VV.clock a)) ∧
      (∀ᶠ a in atTop, t₂ (J.indexAt I' R₂.earlier a) = X'.indexAt D (R₁.extend VV.suffix).earlier (B.clock a)) ∧
      q₂.NoQuietStores ∧ J.KeepsFirstInputs I' R₂.earlier (J.n - X'.n) ∧ q₂.freshFree = B.retention.freshFree ∧
      (∃ i, I'.instructions[J.path.length]? = some i ∧ ¬ i.Opens) ∧
      (R₂.extend B.suffix).CoarseBlock δ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) := by
  have hσB : Tendsto (I'.indexAt V' B.earlier ∘ vB) atTop atTop :=
    ((Endpoint.indexAt_strictMono B.earlier).comp hvB).tendsto_atTop
  obtain ⟨X', q₁, t₁, R₁, J, q₂, t₂, R₂, closed₁, ins₁, slots₁, ret₁, rclock₁, rep₁, closed₂, ins₂, slots₂,
    ret₂, rclock₂, rep₂, closedX, quietX, passX, index, aligned₁, aligned₂, lateX, maps₁, maps₂, clock₁, clock₂,
    quiet₂, inputs₂, freshEq₂, headX, lastX⟩ :=
    front_composite_aligned solved C plain hits oneAdjust VV closedV quietV alignedV sel front laterAdj still
      ord fr B closedB quietB lateB hσB lateC lateMem headC
  -- the free inputs of the composite start along the clock of the smaller block
  have freeAnchors : ∀ᶠ a in atTop, ∀ (j : Fin J.k) (j' : Fin I'.k), j'.val = j.val →
      J.anchors.point (J.indexAt I' R₂.earlier (I'.indexAt V' B.earlier (vB a))) (Fin.natAdd J.n j) =
        I'.anchors.point (I'.indexAt V' B.earlier (vB a)) (Fin.natAdd I'.n j') := by
    filter_upwards [aligned₂] with a ha
    intro j j' hj
    have e := congrFun ha (Fin.natAdd J.n j)
    simp only [Function.comp_apply] at e
    rw [← e]
    exact Endpoint.inputAt_free_at R₂.earlier _ j j' hj
  obtain ⟨start, room⟩ := bounded_composite_rooms C receipt cuts VV hitsV roomV hpos B R₁ ret₁ ins₁ ins₂ R₂ ret₂
    freeAnchors index δ hτ visible hvB lower
  -- the composite start reads the anchors of the end along the clock of the smaller block
  have alignedX : J.AnchorsKeptAlong V' (R₂.extend B.suffix).earlier vB := by
    filter_upwards [alignedB, aligned₂] with a hB h₂
    change J.inputAt V' (R₂.earlier.trans B.earlier) (V'.anchors.point (vB a)) =
      J.anchors.point (J.indexAt V' (R₂.earlier.trans B.earlier) (vB a))
    rw [Endpoint.inputAt_trans R₂.earlier B.earlier, Endpoint.indexAt_trans R₂.earlier B.earlier]
    simp only [Function.comp_apply]
    rw [hB]
    exact h₂
  refine ⟨X', q₁, t₁, R₁, J, q₂, t₂, R₂, closed₁, ins₁, slots₁, ret₁, rclock₁, rep₁, closed₂, ins₂, slots₂,
    ret₂, rclock₂, rep₂, index, aligned₁, aligned₂, maps₁, maps₂, clock₁, clock₂, quiet₂, inputs₂, freshEq₂,
    headX, passX, closedX, quietX, ?_, lastX,
    ⟨vB, hvB, rfl, alignedX⟩, room, start⟩
  rw [bounded_composite_clock B R₂ vB]
  exact lateX

#print axioms bounded_composite_block

end Hilbert16.CleanRoom
