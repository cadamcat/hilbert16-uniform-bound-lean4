import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.ArmedCorrections
import Hilbert16.CleanRoom.Tools.BlockReferences
import Hilbert16.CleanRoom.Tools.BoundedCompositeAdded
import Hilbert16.CleanRoom.Tools.BoundedCompositeArmed
import Hilbert16.CleanRoom.Tools.BoundedCompositeBlock
import Hilbert16.CleanRoom.Tools.BoundedCompositeCounts
import Hilbert16.CleanRoom.Tools.BoundedCompositeReplay
import Hilbert16.CleanRoom.Tools.BoundedCompositeValid
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedReaders
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.CompositeMembersAcross
import Hilbert16.CleanRoom.Tools.CompositeMembersAcrossCases
import Hilbert16.CleanRoom.Tools.CutPairedReplay
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.FrontStoreAllow
import Hilbert16.CleanRoom.Tools.FrontStoreAnchor
import Hilbert16.CleanRoom.Tools.LateAddedAlong
import Hilbert16.CleanRoom.Tools.LateBefore
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.PaddedChain
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.ZeroAfterAnchors
/-! # The composed family of the bounded case

A coarse family with the room and the inverse records across the added free
scales of its members: the block clauses along its clock, the references of
its block, and for every admitted weak closed realization of its start with a
regular width the members across the added scales. The composition of a
structural prefix, a closed lift and such a family at the end of the lift is
such a family at the active chart: its block is the replayed continuation
followed by the smaller block, and its members are the replays on the
realizations followed by the members of the smaller family. The realizations
are weak closed starts in pairing form with quiet cuts in front whose new charts
may hold stores while the old charts are front runs, each anchored by one which
holds none; a realization whose width has no name as unit stores the unit first.
Source: `05-elimination.tex:598–605,636–673,750–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A coarse family whose members carry the room and the inverse records across
the added free scales at a power fixed before the accuracy. Its block room and
the room asked of its realizations hold with only the original free inputs fixed. -/
def CoarseFamilyAcross (X : Endpoint source) (i : Fin (X.d+1)) (δ : NumericalWidth) : Prop :=
  Reached source fun I => Reached source fun V =>
    ∃ (B : Segment X I V) (r : ℕ) (refs : Fin r ↪ Fin (I.n+I.k)) (plan : List (PendingStep I.m I.k))
      (clock : ℕ → ℕ),
      B.CoarseBlock δ clock ∧ References B refs ∧
      ∀ (J : Endpoint source) (p : Retention I J) (v : ℕ → ℕ), StrictMono v → p.Admitted (clock ∘ v) →
        p.ClosedThroughFront (flag := .allow) (clock ∘ v) false → p.Anchored →
        ∀ w : StageWidth J, w.Regular J → w.moderateUnit J →
          ComparableLogs (w.current J ∘ J.anchors.point) (δ.value ∘ B.clock ∘ clock ∘ v) →
          StageWidth.hasRoom w J.oldFree →
          CoarseMembersAcross i B refs plan clock p v w

/-- A prefix whose instructions after the active chart are a list without
corrections opening with an operation which does not open, then a selection
and a correction, holds one correction, after a late operation, and opens with
a late operation which does not open. -/
theorem bounded_prefix_shape {X W' : Endpoint source} {A : List Instruction} (noAdj : ∀ q ∈ A, q ≠ .adjust)
    (head : ∃ q ∈ A.head?, ¬ q.Opens) (hA : W'.instructions.drop X.path.length = A ++ [.select, .adjust]) :
    (W'.path.drop X.path.length).countP (fun x => x.instruction.isAdjust) ≤ 1 ∧
      Instruction.LateBefore False (W'.instructions.drop X.path.length) ∧
      (∃ i ∈ W'.instructions.drop X.path.length, i.Late) ∧
      (∃ i, W'.instructions[X.path.length]? = some i ∧ ¬ i.Opens) := by
  obtain ⟨q, hq, nq⟩ := head
  cases A with
  | nil => simp at hq
  | cons a A' =>
    have ha : a = q := by simpa using hq
    subst ha
    have late : a.Late := by
      refine ⟨fun h => ?_, fun h => nq (h ▸ trivial)⟩
      cases a <;> simp_all [Instruction.Front, Instruction.Opens]
    have count : (W'.path.drop X.path.length).countP (fun x => x.instruction.isAdjust) =
        (W'.instructions.drop X.path.length).countP Instruction.isAdjust := by
      rw [Endpoint.instructions, ← List.map_drop, List.countP_map]
      rfl
    have zero : (a :: A').countP Instruction.isAdjust = 0 := by
      refine List.countP_eq_zero.mpr fun x hx => ?_
      have := noAdj x hx
      cases x <;> simp_all [Instruction.isAdjust]
    refine ⟨?_, ?_, ⟨a, by rw [hA]; simp, late⟩, ⟨a, ?_, nq⟩⟩
    · rw [count, hA, List.countP_append, zero]
      simp [Instruction.isAdjust]
    · rw [hA, List.cons_append]
      exact Instruction.LateBefore.cons_iff.mpr
        ⟨fun e => noAdj a (List.mem_cons_self ..) e, fun _ _ => Or.inl (Or.inr late)⟩
    · rw [show W'.instructions[X.path.length]? = (W'.instructions.drop X.path.length)[0]? by simp, hA]
      rfl

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The composition of a structural prefix, a closed lift and the family at the
end of the lift is a family at the active chart. -/
theorem bounded_composite_family (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {X W' U D : Endpoint source} {i : Fin (X.d+1)} {r : ℕ}
    (C : Segment X X W') (receipt : InductionCases.RegularPrefixReceipt C i r)
    (cuts : X.history.chain.cutsKeepSlices)
    (structural : ∀ c ∈ C.changes, c.Structural) (noPromC : C.promotionCount = 0)
    (shape : ∃ A : List Instruction, (∀ q ∈ A, q ≠ .adjust) ∧ (∃ q ∈ A.head?, ¬ q.Opens) ∧
      W'.instructions.drop X.path.length = A ++ [.select, .adjust])
    (nz : ¬ (X.slots i).core.tree.array.IsZero) (keptC : X.AnchorsKept W' C.earlier)
    (VV : Segment W' U D) (closedV : VV.retention.Closed VV.clock) (quietV : VV.retention.NoQuietStores)
    (alignedV : VV.ReferenceAligned) (hitsV : VV.Hits) {ρ : ℕ → ℝ} (roomV : VV.KeepsRoom ρ)
    (hpos : ∀ a, 0 < VV.hitScale ρ a) {q : ℕ} (M : Layout VV 0 q) (okM : M.Regular) {ℓ : ℕ}
    (jacM : M.JacobianBound id M.anchor (VV.hitScale ρ) ℓ) (chargedV : VV.chargesAtHits ρ)
    (storesV : VV.StoresRecords) (armedV : ∀ a, Instruction.ArmedCorrections a (D.instructions.drop U.path.length))
    (sel : U.instructions[0]? = some .select) (frontU : U.instructions[1]? = some .adjust)
    (laterAdj : 1 ≤ (U.path.drop 2).countP (fun y => y.instruction.isAdjust))
    (still : U.StillAfter 2 (fun q : InputPlace => (∃ l < U.n - W'.n, q = .ordinary l) ∨
      (∃ j ∈ VV.retention.freshFree, q = .free j)))
    (δ : NumericalWidth) (hτ : StrictMono (C.index ∘ VV.index))
    (visible : Visible (alongFloor δ (C.index ∘ VV.index) hτ) (VV.hitScale ρ))
    (visX : Visible (alongFloor δ (C.index ∘ VV.index) hτ) (X.leadingSize i nz ∘ (C.index ∘ VV.index)))
    (chargedC : C.chargesAtHits (fun a => min 1 (X.leadingSize i nz (C.clock a))))
    (smaller : CoarseFamilyAcross D (VV.outputSlot (C.outputSlot i receipt.hits.slots) hitsV.slots)
      (alongFloor δ (C.index ∘ VV.index) hτ)) :
    CoarseFamilyAcross X i δ := by
  obtain ⟨A, noAdj, head, hA⟩ := shape
  obtain ⟨oneAdjust, lateC, lateMem, headC⟩ := bounded_prefix_shape noAdj head hA
  have passV : VV.retention.Passive := closedV.passive
  have plainC : C.retention = Retention.identity X := receipt.plain.1
  have storesC : C.StoresRecords := by
    intro j hj
    exfalso
    apply hj
    rw [plainC]
    exact ⟨Fin.castAdd X.k j, by simp [Retention.position, Retention.identity]⟩
  apply Reached.elim smaller
  intro I' hI'
  apply Reached.elim hI'
  rintro V' ⟨B, r', refsD, planD, clockD, ⟨passiveB, closedB, quietB, lateB, _, ⟨vB, hvB, rfl, alignedB⟩,
    ⟨pwB, oneB, roomB⟩, lowerB⟩, refsB, membersD⟩
  obtain ⟨X', q₁, t₁, R₁, J, q₂, t₂, R₂, closed₁, ins₁, slots₁, ret₁, _, rep₁, closed₂, ins₂, slots₂, ret₂, _,
    rep₂, index, aligned₁, alignedR, maps₁, maps₂, clock₁, clock₂, _, inputs₂, freshEq, headI, blockX⟩ :=
    bounded_composite_block solved C receipt.plain receipt.hits receipt cuts oneAdjust lateC lateMem headC VV closedV
      quietV alignedV hitsV roomV hpos sel frontU laterAdj still (fun l hl => Or.inl ⟨l, hl, rfl⟩)
      (fun j hj => Or.inr ⟨j, hj, rfl⟩) B closedB quietB hvB lateB alignedB δ hτ visible lowerB
  obtain ⟨_, _, _, _, _, ⟨w₀, _, hvX, alignedX⟩, _, _⟩ := id blockX
  have hw : w₀ = vB := funext fun a =>
    ((Endpoint.indexAt_strictMono (R₂.extend B.suffix).earlier).injective (congrFun hvX a)).symm
  rw [hw] at alignedX
  obtain ⟨r, refs, hrefs⟩ := (R₂.extend B.suffix).exists_references
  have count := bounded_composite_count noPromC M okM ins₁ rep₁ ins₂ rep₂ refs hrefs refsD refsB
  have activeR₂ := bounded_composite_active receipt.active rep₁ rep₂
  have addedR := bounded_composite_added passiveB ins₂ ret₂ rep₂
  have noR₂ := bounded_composite_noRestriction receipt.full okM.2.1 rep₁ quietV rep₂ quietB
  have validR₂ := bounded_composite_valid solved calculus C structural receipt.active VV passV quietV okM.2.2.1
    R₁ ins₁ ret₁ rep₁ B R₂ ins₂ ret₂ rep₂
  have paired := bounded_composite_upToCuts ⟨A, noAdj, hA⟩ armedV rep₁ quietV rep₂ quietB
  obtain ⟨σ₁, along₁⟩ := id rep₁
  have storesW := composed_storesRecords_along C R₁ VV q₁ along₁ passV ins₁ ret₁ storesC storesV
  have closedR : R₂.retention.Closed R₂.clock := blockX.2.1
  refine Endpoint.reached J _ (Endpoint.reached V' _ ⟨R₂.extend B.suffix, r, refs,
    planD.map (cast (congrArg₂ PendingStep R₂.sameFlag.symm R₂.sameFree.symm)),
    J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB, blockX, hrefs, ?_⟩)
  intro J₁ p v hv adm closedP anchor w regular paid comp room
  exact Layout.composite_members_across_cases solved calculus arrays C receipt.plain receipt.hits
    receipt.dimension plainC VV hitsV M receipt.jacobian jacM hτ δ visible hpos nz visX chargedC chargedV quietV
    keptC alignedV R₁ closed₁ ins₁ slots₁ ret₁ rep₁ maps₁ clock₁ aligned₁ R₂ B closed₂ ins₂ slots₂ ret₂ rep₂
    maps₂ clock₂ index closedB quietB ins₂.2.2.1 passiveB ins₂.2.2.2 R₂.sameFree freshEq inputs₂ storesW
    closedR noR₂ validR₂ activeR₂ paired addedR hvB alignedR alignedX oneB roomB refs hrefs refsB count membersD
    hv adm closedP anchor headI w regular paid comp room

#print axioms bounded_prefix_shape
#print axioms bounded_composite_family

end Hilbert16.CleanRoom
