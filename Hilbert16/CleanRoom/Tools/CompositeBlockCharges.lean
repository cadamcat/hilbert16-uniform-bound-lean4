import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedTables
import Hilbert16.CleanRoom.Tools.CompositePrefixModerate
import Hilbert16.CleanRoom.Tools.ExtendInventoryModerate
import Hilbert16.CleanRoom.Tools.FrontStoreAllow
import Hilbert16.CleanRoom.Tools.RaisedRetestedAdmission
import Hilbert16.CleanRoom.Tools.ReplayedAlongTransport
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
/-! # The factors of the composite start and of its replay at the hits of a member

The start of the composite block replays the plain prefix and the lift in front
of the smaller block: the start of the prefix replay replays the prefix in front
of the lift, and the composite start replays the prefix replay extended by the
lift in front of the smaller block. The factors of the prefix are moderate at its
hits and those of the lift at its own. So the factors of the composite start are
moderate at the hits of the composite block along the clock of the smaller
block, in the smaller of the two scales read along the lift. A realization of
the composite start which replays it in stages carries them further to the hits
of any later member which reads the anchors of the realization.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:69–83,118–131,233–289,636–673,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A factor moderate in one scale is moderate in any eventually smaller
nonnegative scale. -/
theorem Factors.moderate.of_le_nonneg {m : ℕ} {ν : Space m} {a : ℕ → Space m} {s w : ℕ → ℝ}
    (paid : Factors.moderate ν a w) (units : ∀ᶠ i in atTop, 0 ≤ s i ∧ s i ≤ w i) :
    Factors.moderate ν a s := by
  obtain ⟨N, bound⟩ := paid
  refine ⟨N, ?_⟩
  filter_upwards [bound, units] with i hi hu
  have le := pow_le_pow_left₀ hu.1 hu.2 N
  exact ⟨le.trans hi.1, le.trans hi.2⟩

/-- The factors of the composite start are moderate at the hits of the
composite block along the clock of the smaller block, in the smaller of the
scale of the prefix read along the lift and the scale of the lift. -/
theorem Segment.composite_block_charges {X W' U D X' J I' V' : Endpoint source}
    (C : Segment X X W') (VV : Segment W' U D) (B : Segment D I' V')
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
    {θ η : ℕ → ℝ} (hθ : ∀ a, 0 ≤ θ a) (hη : ∀ a, 0 ≤ η a)
    (chargedC : ∀ ν ∈ Factors.inventory X.F X.instructions C.changes,
      Factors.moderate ν (fun a => X.field.scale (C.atStart (W'.anchors.point a))) θ)
    (chargedV : ∀ γ ∈ Factors.inventory U.F U.instructions VV.changes,
      Factors.moderate γ (fun a => U.field.scale (VV.atStart (D.anchors.point a))) η) :
    ∀ γ ∈ Factors.inventory J.F J.instructions R₂.changes,
      Factors.moderate γ (fun a => J.field.scale ((R₂.extend B.suffix).atStart (V'.anchors.point (vB a))))
        ((fun d => min (θ (VV.index d)) (η d)) ∘ (B.clock ∘ I'.indexAt V' B.earlier ∘ vB)) := by
  obtain ⟨σ₁, rep₁⟩ := rep₁
  obtain ⟨σ₂, rep₂⟩ := rep₂
  have keptD : X'.AnchorsKept D (R₁.extend VV.suffix).earlier :=
    Endpoint.AnchorsKept.trans (h := R₁.earlier) (g := VV.earlier) aligned₁ alignedV
  have level₁ := C.replayedAlong_moderate_along R₁ VV rep₁ ins₁ quietV.quietStoresFree closed₁.starts keptC
    strictMono_id (Endpoint.AnchorsKept.along keptD tendsto_id) clock₁ chargedC
  have whole : ∀ γ ∈ Factors.inventory X'.F X'.instructions (R₁.extend VV.suffix).changes,
      Factors.moderate γ (fun a => X'.field.scale ((R₁.extend VV.suffix).atStart (D.anchors.point a)))
        (fun d => min (θ (VV.index d)) (η d)) := by
    refine Segment.extend_inventory_moderate R₁ VV (θ := fun d => min (θ (VV.index d)) (η d))
      (fun γ hγ => ?_) (fun γ hγ => ?_)
    · exact (level₁ γ hγ).of_le_nonneg
        (Eventually.of_forall fun d => ⟨le_min (hθ _) (hη _), min_le_left _ _⟩)
    · exact (chargedV γ hγ).of_le_nonneg
        (Eventually.of_forall fun d => ⟨le_min (hθ _) (hη _), min_le_right _ _⟩)
  exact (R₁.extend VV.suffix).replayedAlong_moderate_along R₂ B rep₂ ins₂ quietB.quietStoresFree
    closed₂.starts keptD hvB alignedX clock₂ whole

/-- The factors of the staged replay of the composite start on a realization
admitted along the clock of the smaller block are moderate at the hits of a
later member which reads the anchors of the realization, in the scale of the
composite start along the clock of the realization. -/
theorem Segment.composite_replay_charges {flag : Retention.StoreFlag} {X J I' D V' J₁ K Z : Endpoint source} (R₂ : Segment X J I')
    (B : Segment D I' V') (G : Segment X J₁ K) {p : Retention J J₁} {out : Retention I' K}
    {js : List Instruction} {e d : ℕ} {vB v : ℕ → ℕ} (hv : StrictMono v)
    (trace : p.StagedTrace (fun strict => p.ClosedThrough (J.indexAt I' R₂.earlier ∘
      ((I'.indexAt V' B.earlier ∘ vB) ∘ v)) strict) out (I'.instructions.drop J.path.length) js)
    (instr : G.changes.flatMap Change.instructions = js) (passive : out.Passive) (noR : R₂.noRestriction)
    (same : out.sameInsertion p)
    (closedP : p.ClosedThroughFront ((J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v) false)
    (first : p.FirstCompared)
    (pairs : List.Forall₂ (RaisedReplay source e d p.free) R₂.changes G.changes)
    (alignedX : J.AnchorsKeptAlong V' (R₂.extend B.suffix).earlier vB)
    (Q : Segment X J₁ Z) {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop)
    (kept : ∀ᶠ a in atTop, Q.atStart (Z.anchors.point a) = J₁.anchors.point (κ a))
    {θ : ℕ → ℝ}
    (paid : ∀ γ ∈ Factors.inventory J.F J.instructions R₂.changes,
      Factors.moderate γ (fun a => J.field.scale ((R₂.extend B.suffix).atStart (V'.anchors.point (vB a)))) θ) :
    ∀ γ ∈ Factors.inventory J₁.F J₁.instructions G.changes,
      Factors.moderate γ (fun a => J₁.field.scale (Q.atStart (Z.anchors.point a))) (θ ∘ (v ∘ κ)) := by
  have clockEq : J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB =
      J.indexAt I' R₂.earlier ∘ (I'.indexAt V' B.earlier ∘ vB) := by
    rw [show (R₂.extend B.suffix).earlier = R₂.earlier.trans B.earlier from rfl, Endpoint.indexAt_trans]
    rfl
  have closedT : p.ClosedThrough (J.indexAt I' R₂.earlier ∘ ((I'.indexAt V' B.earlier ∘ vB) ∘ v)) false := by
    have h := closedP.closedThrough
    rw [clockEq] at h
    exact h
  have hσ : Tendsto (v ∘ κ) atTop atTop := hv.tendsto_atTop.comp hκ
  refine R₂.staged_replay_moderate_from G trace instr passive noR same ⟨false, closedT⟩
    (Retention.Closed.starts_of_firstCompared closedP.closedThrough.closed first) pairs Q hκ hσ kept paid ?_
  filter_upwards [hσ.eventually alignedX] with a ha
  change J.inputAt V' (R₂.extend B.suffix).earlier (V'.anchors.point (vB (v (κ a)))) =
    J.anchors.point (J.indexAt V' (R₂.extend B.suffix).earlier (vB (v (κ a)))) at ha
  change J.field.scale (J.anchors.point (J.indexAt V' (R₂.extend B.suffix).earlier (vB (v (κ a))))) =
    J.field.scale (J.inputAt V' (R₂.extend B.suffix).earlier (V'.anchors.point (vB (v (κ a)))))
  rw [ha]

#print axioms Factors.moderate.of_le_nonneg
#print axioms Segment.composite_block_charges
#print axioms Segment.composite_replay_charges

end Hilbert16.CleanRoom
