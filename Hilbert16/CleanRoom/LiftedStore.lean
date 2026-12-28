import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.ComparisonStore
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSkeleton
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StableStep
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
/-! # Extending the ordered lift by a stored expression

An ordinary store adds no structural position. Its tail selection
reindexes the common inputs and all prior comparisons. The new
entry is computed by the comparison of the defining formula at
the previous pair of histories.
Source: `05-elimination.tex:48–58,254–269,283–317,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r order accuracy pw cnt t : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D O : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {ρ : ℕ → ℝ} {time : ℕ → ℕ} {dim : I.k = O.k}

theorem liftedThrough.store (prevTime : ℕ → ℕ)
    {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
    {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}
    (H : StageHistory source YW BW) {V : Segment X I H.endpoint}
    (prev : R.liftedThrough V dim prevTime ρ pw order accuracy t)
    (pos : ∀ᶠ i in atTop, 0 < V.hitScale ρ i)
    (f : PacketFormula (dW + 1) NW MW KW) (adm : Stage.wellFormed YW BW f)
    (ok : (H.packet f).isSome) (positive : ((H.packet f).get ok).Positive)
    (can : Stage.canStore YW BW f ok) :
    let S := H.storeSegment f adm ok positive can
    R.liftedThrough (V.extend S) dim
      (prevTime ∘ H.endpoint.indexAt (H.absorb f adm ok positive can).endpoint S.earlier)
      ρ pw order accuracy t := by
  let S := H.storeSegment f adm ok positive can
  refine prev.extend_empty S rfl ?_ (H.absorb_anchorsKept f adm ok positive can S.earlier)
    (Endpoint.one_step_length (H.absorb_instructions f adm ok positive can)).le pos ?_ ?_
  · intro j c hc
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hc)
    trivial
  · intro _ j _
    refine ⟨j, rfl, fun x => ?_⟩
    rw [Segment.atStart, H.absorb_inputAt f adm ok positive can S.earlier]
    rfl
  · exact S.uncut_of_changes fun c hc => by
      obtain rfl := List.mem_singleton.mp hc
      exact fun h => h

set_option maxHeartbeats 2000000 in
theorem lifted_store (calculus : Packages.FormulaPacketClosure source)
    (shape : Skeleton) (small : ℕ) : ∃ budget : ℕ, small ≤ budget ∧
    ∀ {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU} {cU : Space NU}
      {YU : Fin (dU + 1) → RealPacketField TU GU NU cU} {BU : PacketRegimeWitness (YU 0).core}
      {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
      {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}
      (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
      (f : PacketFormula (dU + 1) NU MU KU)
      (adm : Stage.wellFormed YU BU f) (ok : (HU.packet f).isSome)
      (pos : ((HU.packet f).get ok).Positive) (can : Stage.canStore YU BU f ok)
      {old : J.Earlier HU.endpoint} {after : (HU.absorb f adm ok pos can).endpoint.Earlier D}
      {V : Segment X I HW.endpoint} {dim : I.k = O.k}
      {p : CommonInputs HU.endpoint HW.endpoint R.mode.fresh} {c : Change J.m J.k}
      {proj : CommonInputs J I 1} {ρ : ℕ → ℝ} {time : ℕ → ℕ} {pw cnt t order accuracy : ℕ}
      {γ : Fin cnt → Space MU},
      C.changes[t]? = some c → c.shape = none →
      1 ≤ pw → f.skeleton = shape → f.Monomials ⊆ Set.range γ →
      R.liftedThrough V dim time ρ pw order accuracy t →
      R.compared V old ((HU.storeSegment f adm ok pos can).earlier.trans after)
        p proj time ρ pw budget γ →
      ∃ (g : PacketFormula (dW + 1) NW MW KW) (admW : Stage.wellFormed YW BW g)
        (okW : (HW.packet g).isSome) (posW : ((HW.packet g).get okW).Positive)
        (canW : Stage.canStore YW BW g okW),
        let S := HW.storeSegment g admW okW posW canW
        let τ := time ∘ HW.endpoint.indexAt (HW.absorb g admW okW posW canW).endpoint S.earlier
        R.liftedThrough (V.extend S) dim τ ρ pw order accuracy (t + 1) ∧
        R.compared (V.extend S) (old.trans (HU.storeSegment f adm ok pos can).earlier) after
          ⟨p.ordinary, p.count, p.base, p.free⟩ proj τ ρ pw small γ := by
  obtain ⟨budget, le, step⟩ := comparedAt.store (R := R) calculus shape small
  refine ⟨budget, le, ?_⟩
  intro TU MU NU KU dU GU cU YU BU TW MW NW KW dW GW cW YW BW HU HW f adm ok pos can
    old after V dim p c proj ρ time pw cnt t order accuracy γ hc inactive one sk list prior row
  obtain ⟨g, admW, okW, posW, canW, result⟩ :=
    step HU HW f adm ok pos can one sk list row.interior
  have positive := row.2.2.2.2.2.2.2.2.1.mono fun _ h => h.1
  refine ⟨g, admW, okW, posW, canW, ?_, ?_⟩
  · exact liftedThrough.store time HW (prior.skip hc inactive) positive g admW okW posW canW
  · exact comparedAt.boundary result row.1 row.2.1

#print axioms liftedThrough.store
#print axioms lifted_store

end Hilbert16.CleanRoom.LiftRequest
