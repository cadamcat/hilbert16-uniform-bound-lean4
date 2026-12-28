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
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompositeMembersAcross
import Hilbert16.CleanRoom.Tools.CompositeMembersAcrossStored
import Hilbert16.CleanRoom.Tools.CutPairedReplay
import Hilbert16.CleanRoom.Tools.FrontStoreAllow
import Hilbert16.CleanRoom.Tools.FrontStoreAnchor
import Hilbert16.CleanRoom.Tools.LateAddedAlong
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.PlainTerminalProfile
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The members of the composed family at a realization of its block

At a realization of the composed block whose width has a name as unit, the
replay calls the smaller family with the width of the same name; when the unit
is not a name and the stored realization is again a weak closed start, a
member first stores the unit on the realization. Either way the members of the
smaller family give the members of the composed family.
Source: `05-elimination.tex:598–605,636–673,750–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Layout

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The members of the composed family at a realization of its block whose
width has a name as unit, or on which the store of the unit keeps a weak
closed start. -/
theorem composite_members_across_cases (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {X W' U D X' J I' V' : Endpoint source}
    -- the fixed prefix and the lift
    (C : Segment X X W') (plain : C.Plain) (hitsC : C.Hits) (dim : W'.n = X.n)
    (plainC : C.retention = Retention.identity X)
    (VV : Segment W' U D) (hitsV : VV.Hits) {q : ℕ} (Mℓ : Layout VV 0 q) {ρ : ℕ → ℝ} {ℓ : ℕ}
    (jacC : (C.plain_layout plain dim).JacobianBound id (C.plain_layout plain dim).anchor (fun _ => 1) 0)
    (jacM : Mℓ.JacobianBound id Mℓ.anchor (VV.hitScale ρ) ℓ)
    (hτ : StrictMono (C.index ∘ VV.index)) (δ : NumericalWidth)
    (visV : Visible (alongFloor δ (C.index ∘ VV.index) hτ) (VV.hitScale ρ)) (hpos : ∀ a, 0 < VV.hitScale ρ a)
    {i : Fin (X.d+1)} (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (visX : Visible (alongFloor δ (C.index ∘ VV.index) hτ) (X.leadingSize i nz ∘ (C.index ∘ VV.index)))
    (chargedC : C.chargesAtHits (fun a => min 1 (X.leadingSize i nz (C.clock a))))
    (chargedV : VV.chargesAtHits ρ) (quietV : VV.retention.NoQuietStores)
    (keptC : X.AnchorsKept W' C.earlier) (alignedV : VV.ReferenceAligned)
    -- the replays of the lift and of the smaller block
    {q₁ : Retention X X'} {t₁ : ℕ → ℕ} (R₁ : Segment X X' U) (closed₁ : q₁.Closed t₁)
    (ins₁ : VV.retention.sameInsertion q₁) (slots₁ : VV.retention.SlotsAlong q₁)
    (ret₁ : R₁.retention = C.retention.compose q₁) (rep₁ : VV.retention.ReplayedBy VV.clock q₁ C R₁)
    (maps₁ : VV.retention.AlongFree fun z =>
      q₁.project (X'.inputAt U R₁.earlier z) = X.inputAt W' C.earlier (VV.retention.project z))
    (clock₁ : ∀ᶠ a in atTop, t₁ (X'.indexAt U R₁.earlier a) = X.indexAt W' C.earlier (VV.clock a))
    (aligned₁ : R₁.ReferenceAligned)
    {q₂ : Retention X' J} {t₂ : ℕ → ℕ} (R₂ : Segment X J I') (B : Segment D I' V') (closed₂ : q₂.Closed t₂)
    (ins₂ : B.retention.sameInsertion q₂) (slots₂ : B.retention.SlotsAlong q₂)
    (ret₂ : R₂.retention = (R₁.extend VV.suffix).retention.compose q₂)
    (rep₂ : B.retention.ReplayedBy B.clock q₂ (R₁.extend VV.suffix) R₂)
    (maps₂ : B.retention.AlongFree fun z => q₂.project (J.inputAt I' R₂.earlier z) =
      X'.inputAt D (R₁.extend VV.suffix).earlier (B.retention.project z))
    (clock₂ : ∀ᶠ a in atTop, t₂ (J.indexAt I' R₂.earlier a) = X'.indexAt D (R₁.extend VV.suffix).earlier (B.clock a))
    (index : ∀ᶠ a in atTop, (R₂.extend B.suffix).index a = C.index (VV.index (B.index a)))
    (closedB : B.retention.Closed B.clock) (quietB : B.retention.NoQuietStores)
    (passive₂ : q₂.Passive) (passiveB : B.retention.Passive) (cnt₂ : J.n - X'.n = I'.n - D.n)
    (hk : J.k = I'.k) (freshEq : q₂.freshFree = B.retention.freshFree)
    (inputs₂ : J.KeepsFirstInputs I' R₂.earlier (J.n - X'.n))
    (storesW : (R₁.extend VV.suffix).StoresRecords)
    (closedR : R₂.retention.Closed R₂.clock) (noR₂ : R₂.noRestriction)
    (validR₂ : ∀ j c, R₂.changes[j]? = some c → R₂.validChange j c) (activeR₂ : 0 < R₂.shape.length)
    (paired : Instruction.SelectsBeforeCorrectionsUpToCuts (I'.instructions.drop J.path.length))
    (addedR : ∀ i ∉ range B.retention.position, ∃ l ∉ range R₂.retention.position,
      Change.preserves R₂.changes (InputPlace.ofIndex l) (InputPlace.ofIndex i))
    -- the clock of the smaller block and of the composed block
    {vB : ℕ → ℕ} (hvB : StrictMono vB)
    (alignedR : J.AnchorsKeptAlong I' R₂.earlier (I'.indexAt V' B.earlier ∘ vB))
    (alignedX : J.AnchorsKeptAlong V' (R₂.extend B.suffix).earlier vB)
    {pwB : ℕ} (oneB : 1 ≤ pwB)
    (roomB : RoomIn (I'.anchors.point ∘ (I'.indexAt V' B.earlier ∘ vB))
      ((alongFloor δ (C.index ∘ VV.index) hτ).value ∘ B.clock ∘ (I'.indexAt V' B.earlier ∘ vB)) pwB
      (frozenSlice I'.oldFree (I'.anchors.point ∘ (I'.indexAt V' B.earlier ∘ vB))) I'.field.core.realDomain)
    -- the references
    {r r' : ℕ} (refs : Fin r ↪ Fin (J.n + J.k))
    (hrefs : ∀ j, j ∈ range refs ↔ j ∉ range R₂.retention.position)
    {refsD : Fin r' ↪ Fin (I'.n + I'.k)} (refsB : ∀ c, c ∈ range refsD ↔ c ∉ range B.retention.position)
    (count : r = (R₂.changes.filter Change.isPromotion).length + r')
    -- the smaller family
    {planD : List (PendingStep I'.m I'.k)}
    (smaller : ∀ (K : Endpoint source) (out : Retention I' K) (v' : ℕ → ℕ), StrictMono v' →
      out.Admitted ((I'.indexAt V' B.earlier ∘ vB) ∘ v') →
      out.ClosedThroughFront (flag := .allow) ((I'.indexAt V' B.earlier ∘ vB) ∘ v') false → out.Anchored →
      ∀ u : StageWidth K, u.Regular K → u.moderateUnit K →
        ComparableLogs (u.current K ∘ K.anchors.point)
          ((alongFloor δ (C.index ∘ VV.index) hτ).value ∘ B.clock ∘ (I'.indexAt V' B.earlier ∘ vB) ∘ v') →
        StageWidth.hasRoom u K.oldFree →
        CoarseMembersAcross (VV.outputSlot (C.outputSlot i hitsC.slots) hitsV.slots) B refsD planD
          (I'.indexAt V' B.earlier ∘ vB) out v' u)
    -- the realization of the composed block
    {J₁ : Endpoint source} {p : Retention J J₁} {v : ℕ → ℕ} (hv : StrictMono v)
    (adm : p.Admitted ((J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v))
    (closedP : p.ClosedThroughFront (flag := .allow) ((J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v) false)
    (anchor : p.Anchored) (headI : ∃ i, I'.instructions[J.path.length]? = some i ∧ ¬ i.Opens)
    (w : StageWidth J₁) (regular : w.Regular J₁) (paid : w.moderateUnit J₁)
    (comp : ComparableLogs (w.current J₁ ∘ J₁.anchors.point)
      (δ.value ∘ (R₂.extend B.suffix).clock ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v))
    (room : StageWidth.hasRoom w J₁.oldFree) :
    CoarseMembersAcross i (R₂.extend B.suffix) refs
      (planD.map (cast (congrArg₂ PendingStep R₂.sameFlag.symm R₂.sameFree.symm)))
      (J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) p v w := by
  by_cases hn : ∃ i₀, w.unit = .base i₀
  · obtain ⟨i₀, named⟩ := hn
    exact
      composite_members_across solved calculus arrays C plain hitsC dim plainC VV hitsV Mℓ jacC jacM hτ δ visV
      hpos nz visX chargedC chargedV quietV keptC alignedV R₁ closed₁ ins₁ slots₁ ret₁ rep₁ maps₁ clock₁
      aligned₁ R₂ B closed₂ ins₂ slots₂ ret₂ rep₂ maps₂ clock₂ index closedB quietB passive₂ passiveB cnt₂ hk
      freshEq inputs₂ storesW closedR noR₂ validR₂ activeR₂ paired addedR hvB alignedR alignedX oneB roomB
      refs hrefs refsB count smaller hv adm closedP anchor headI w regular named comp room
  · exact
      composite_members_across_stored solved calculus arrays C plain hitsC dim plainC VV hitsV Mℓ jacC jacM hτ
      δ visV hpos nz visX chargedC chargedV quietV keptC alignedV R₁ closed₁ ins₁ slots₁ ret₁ rep₁ maps₁
      clock₁ aligned₁ R₂ B closed₂ ins₂ slots₂ ret₂ rep₂ maps₂ clock₂ index closedB quietB passive₂ passiveB
      cnt₂ hk freshEq inputs₂ storesW closedR noR₂ validR₂ activeR₂ paired addedR hvB alignedR alignedX oneB
      roomB refs hrefs refsB count smaller hv adm closedP anchor headI w regular paid (fun i e => hn ⟨i, e⟩)
      comp room

end Layout

#print axioms Layout.composite_members_across_cases

end Hilbert16.CleanRoom
