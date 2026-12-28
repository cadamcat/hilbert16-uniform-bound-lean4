import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ComparableScale
import Hilbert16.CleanRoom.Tools.CompositeBlockCharges
import Hilbert16.CleanRoom.Tools.ModerateScale
import Hilbert16.CleanRoom.Tools.RaisedRetestedAdmission
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.WidthScale
/-! # The charges of the replayed composite start in the width of its realization

The plain prefix pays its charges in its leading size and the lift in its hit
scale. Both are visible against the inherited floor along the clock of the
lift, so their minimum lies above a power of the floor there, and so along
the composite clock, which reads the clock of the lift through the clock of the
smaller block. The width of a realization admitted on the composite clock has
a logarithm comparable with that of the floor, so the minimum lies above a
power of the width. The replay of the composite start on the realization then
pays its charges at its own hits in that width.
Source: `05-elimination.tex:69–83,118–131,233–289,598–605,636–673,750–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 1000000 in
/-- The staged replay of the composite start on a realization admitted along
the composite clock pays its charges at its hits in the width of the
realization, when the leading size of the prefix and the hit scale of the lift
are visible against the inherited floor along the clock of the lift. -/
theorem Segment.composite_replay_width_charges {X W' U D X' J I' V' J₁ K : Endpoint source}
    {i : Fin (X.d+1)} (C : Segment X X W') (VV : Segment W' U D) (B : Segment D I' V')
    (R₁ : Segment X X' U) (R₂ : Segment X J I') {q₁ : Retention X X'} {q₂ : Retention X' J}
    {t₁ t₂ : ℕ → ℕ} (closed₁ : q₁.Closed t₁) (ins₁ : VV.retention.sameInsertion q₁)
    (rep₁ : VV.retention.ReplayedBy VV.clock q₁ C R₁)
    (closed₂ : q₂.Closed t₂) (ins₂ : B.retention.sameInsertion q₂)
    (rep₂ : B.retention.ReplayedBy B.clock q₂ (R₁.extend VV.suffix) R₂)
    (quietV : VV.retention.NoQuietStores) (quietB : B.retention.NoQuietStores)
    (keptC : X.AnchorsKept W' C.earlier) (aligned₁ : R₁.ReferenceAligned) (alignedV : VV.ReferenceAligned)
    {vB : ℕ → ℕ} (hvB : StrictMono vB) (alignedX : J.AnchorsKeptAlong V' (R₂.extend B.suffix).earlier vB)
    (clock₁ : ∀ᶠ a in atTop, t₁ (X'.indexAt U R₁.earlier a) = X.indexAt W' C.earlier (VV.clock a))
    (clock₂ : ∀ᶠ a in atTop,
      t₂ (J.indexAt I' R₂.earlier a) = X'.indexAt D (R₁.extend VV.suffix).earlier (B.clock a))
    (index : ∀ᶠ a in atTop, (R₂.extend B.suffix).index a = C.index (VV.index (B.index a)))
    (δ : NumericalWidth) (hτ : StrictMono (C.index ∘ VV.index))
    (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (vis : Visible (alongFloor δ (C.index ∘ VV.index) hτ) (X.leadingSize i nz ∘ (C.index ∘ VV.index)))
    {ρ : ℕ → ℝ} (visV : Visible (alongFloor δ (C.index ∘ VV.index) hτ) (VV.hitScale ρ))
    (hpos : ∀ a, 0 < VV.hitScale ρ a)
    (chargedC : C.chargesAtHits (fun a => min 1 (X.leadingSize i nz (C.clock a))))
    (chargedV : VV.chargesAtHits ρ)
    {flag : Retention.StoreFlag} (G : Segment X J₁ K) {p : Retention J J₁} {out : Retention I' K} {js : List Instruction} {e d : ℕ}
    {v : ℕ → ℕ} (hv : StrictMono v)
    (trace : p.StagedTrace (fun strict => p.ClosedThrough (J.indexAt I' R₂.earlier ∘
      ((I'.indexAt V' B.earlier ∘ vB) ∘ v)) strict) out (I'.instructions.drop J.path.length) js)
    (instr : G.changes.flatMap Change.instructions = js) (passive : out.Passive) (noR : R₂.noRestriction)
    (same : out.sameInsertion p)
    (closedP : p.ClosedThroughFront ((J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v) false)
    (first : p.FirstCompared)
    (pairs : List.Forall₂ (RaisedReplay source e d p.free) R₂.changes G.changes)
    {w' : ℕ → ℕ} (hw' : StrictMono w') (time : J₁.indexAt K G.earlier = w')
    (anchors : ∀ᶠ a in atTop, J₁.inputAt K G.earlier (K.anchors.point a) = J₁.anchors.point (w' a))
    (w : StageWidth J₁) (regular : w.Regular J₁)
    (comp : ComparableLogs (w.current J₁ ∘ J₁.anchors.point)
      (δ.value ∘ (R₂.extend B.suffix).clock ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v)) :
    G.chargesAtHits (w.current J₁ ∘ J₁.anchors.point) := by
  have hθpos : ∀ a, 0 < C.hitScale (fun a => min 1 (X.leadingSize i nz (C.clock a))) a :=
    fun a => lt_min one_pos (Real.exp_pos _)
  have hθ : ∀ a, 0 ≤ C.hitScale (fun a => min 1 (X.leadingSize i nz (C.clock a))) a := fun a => (hθpos a).le
  have hη : ∀ a, 0 ≤ VV.hitScale ρ a := fun a => (hpos a).le
  have blockC := C.composite_block_charges VV B R₁ R₂ closed₁ ins₁ rep₁ closed₂ ins₂ rep₂ quietV quietB keptC
    aligned₁ alignedV hvB alignedX clock₁ clock₂ hθ hη chargedC chargedV
  have kept : ∀ᶠ a in atTop, G.atStart (K.anchors.point a) = J₁.anchors.point (w' a) := anchors
  have replay := R₂.composite_replay_charges B G hv trace instr passive noR same closedP first pairs alignedX G
    hw'.tendsto_atTop kept blockC
  -- the scale of the chain lies above a power of the floor along the composite clock
  have hπ : Tendsto (fun x => B.clock (I'.indexAt V' B.earlier (vB (v x)))) atTop atTop :=
    (B.clock_strict.comp ((Endpoint.indexAt_strictMono B.earlier).comp (hvB.comp hv))).tendsto_atTop
  have hvBv : Tendsto (fun x => vB (v x)) atTop atTop := (hvB.comp hv).tendsto_atTop
  obtain ⟨N, hN, hvis⟩ := vis
  obtain ⟨N', hN', hvisV⟩ := visV
  have floorLower : ∃ K : ℕ, 0 < K ∧ ∀ᶠ x in atTop,
      (δ.value ∘ (R₂.extend B.suffix).clock ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v) x ^ K ≤
        |(fun x => min (C.hitScale (fun a => min 1 (X.leadingSize i nz (C.clock a)))
          (VV.index (B.clock (I'.indexAt V' B.earlier (vB (v x))))))
          (VV.hitScale ρ (B.clock (I'.indexAt V' B.earlier (vB (v x)))))) x| := by
    refine ⟨N + N', by omega, ?_⟩
    filter_upwards [hπ.eventually hvis, hπ.eventually hvisV, hvBv.eventually index] with x h1 h2 h3
    have eφ : (δ.value ∘ (R₂.extend B.suffix).clock ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v) x =
        δ.value (C.index (VV.index (B.clock (I'.indexAt V' B.earlier (vB (v x)))))) := by
      change δ.value ((R₂.extend B.suffix).index (vB (v x))) = _
      rw [h3]
      rfl
    rw [eφ]
    set y := δ.value (C.index (VV.index (B.clock (I'.indexAt V' B.earlier (vB (v x)))))) with hy
    have y0 : 0 ≤ y := (δ.positive _).le
    have y1 : y ≤ 1 := δ.small _
    change y ^ N ≤ |X.leadingSize i nz (C.index (VV.index (B.clock (I'.indexAt V' B.earlier (vB (v x))))))| at h1
    change y ^ N' ≤ |VV.hitScale ρ (B.clock (I'.indexAt V' B.earlier (vB (v x))))| at h2
    have hL : 0 < X.leadingSize i nz (C.index (VV.index (B.clock (I'.indexAt V' B.earlier (vB (v x)))))) :=
      Real.exp_pos _
    rw [abs_of_pos hL] at h1
    rw [abs_of_pos (hpos _)] at h2
    have le1 : y ^ (N + N') ≤ y ^ N := pow_le_pow_of_le_one y0 y1 (Nat.le_add_right N N')
    have le2 : y ^ (N + N') ≤ y ^ N' := pow_le_pow_of_le_one y0 y1 (Nat.le_add_left N' N)
    have le0 : y ^ (N + N') ≤ 1 := pow_le_one₀ y0 y1
    change y ^ (N + N') ≤ |min (min 1 (X.leadingSize i nz (C.index (VV.index
      (B.clock (I'.indexAt V' B.earlier (vB (v x))))))))
      (VV.hitScale ρ (B.clock (I'.indexAt V' B.earlier (vB (v x)))))|
    rw [abs_of_pos (lt_min (lt_min one_pos hL) (hpos _))]
    exact le_min (le_min le0 (le1.trans h1)) (le2.trans h2)
  -- so it lies above a power of the width
  obtain ⟨wpos, wlim⟩ := regular.vanishes
  have unitw : ∀ᶠ x in atTop, 0 < (w.current J₁ ∘ J₁.anchors.point) x ∧ (w.current J₁ ∘ J₁.anchors.point) x ≤ 1 :=
    wpos.and (wlim.eventually (ge_mem_nhds zero_lt_one))
  have unitφ : ∀ᶠ x in atTop,
      0 < (δ.value ∘ (R₂.extend B.suffix).clock ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v) x ∧
      (δ.value ∘ (R₂.extend B.suffix).clock ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v) x ≤ 1 :=
    Eventually.of_forall fun x => ⟨δ.positive _, δ.small _⟩
  have posZ : ∀ᶠ x in atTop, 0 < (fun x => min (C.hitScale (fun a => min 1 (X.leadingSize i nz (C.clock a)))
      (VV.index (B.clock (I'.indexAt V' B.earlier (vB (v x))))))
      (VV.hitScale ρ (B.clock (I'.indexAt V' B.earlier (vB (v x)))))) x :=
    Eventually.of_forall fun x => lt_min (hθpos _) (hpos _)
  obtain ⟨s, hs⟩ := visible_scale_change floorLower comp unitw unitφ posZ
  intro γ hγ
  have h := replay γ hγ
  change Factors.moderate γ (fun a => J₁.field.scale (G.atStart (K.anchors.point a)))
    ((w.current J₁ ∘ J₁.anchors.point) ∘ J₁.indexAt K G.earlier)
  rw [time]
  refine h.of_scale one_pos (s := s) ?_ (wlim.comp hw'.tendsto_atTop) ?_
  · filter_upwards [hw'.tendsto_atTop.eventually hs] with a ha
    exact ha
  · exact Eventually.of_forall fun a => (min_le_left _ _).trans (min_le_left _ _)

#print axioms Segment.composite_replay_width_charges

end Hilbert16.CleanRoom
