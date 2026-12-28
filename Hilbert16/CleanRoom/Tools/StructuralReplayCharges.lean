import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.CompletedChargeComposition
import Hilbert16.CleanRoom.Tools.CompletedStageChainTransfer
import Hilbert16.CleanRoom.Tools.RegularPrefixNoCharge
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedHistoryCosts
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.FlagSequences.ExponentTransport
/-! # The charges of the retested structural prefix on the exact hit -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J E : Endpoint source}

namespace Segment

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The scan of a retested structural prefix reads the same charged
exponents and triangular rows as the original calculation. -/
theorem structural_replay_inventory (B : Segment X X Y) (V : Segment X I J)
    (p : Retention Y J) (same : p.sameInsertion V.retention)
    (old : ∀ c ∈ B.changes, c.Structural) (new : ∀ c ∈ V.changes, c.Structural)
    {skip : ℕ} (receipt : p.StageReceipts skip) (bound : skip ≤ 1)
    (selected : skip = 1 → J.instructions[0]? = some .select)
    (length : I.path.length=X.path.length+skip) :
    ∀ γ ∈ Factors.inventory I.F I.instructions V.changes,
      ∃ μ ∈ Factors.inventory X.F X.instructions B.changes,
        γ = extendScaleCoefficient V.retention.node μ := by
  obtain ⟨TX,MX,KX,NX,dX,FX,bX,YX,BX,HX⟩ := X
  obtain ⟨TY,MY,KY,NY,dY,FY,bY,YY,BY,HY⟩ := Y
  obtain ⟨TI,MI,KI,NI,dI,FI,bI,YI,BI,HI⟩ := I
  obtain ⟨TJ,MJ,KJ,NJ,dJ,FJ,bJ,YJ,BJ,HJ⟩ := J
  have one := B.earlier.frame
  have two := V.earlier.frame
  change (⟨MX,KX,FX⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨MY,KY,FY⟩ at one
  change (⟨MI,KI,FI⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨MJ,KJ,FJ⟩ at two
  cases one
  cases two
  have a : HX.endpoint.instructions.length = HX.endpoint.path.length := List.length_map _
  have i : HI.endpoint.instructions.length = HI.endpoint.path.length := List.length_map _
  have oldExpand : HX.endpoint.instructions ++ B.changes.flatMap Change.instructions = HY.endpoint.instructions := B.expands
  have newExpand : HI.endpoint.instructions ++ V.changes.flatMap Change.instructions = HJ.endpoint.instructions := V.expands
  have n : HI.endpoint.path.length = HX.endpoint.path.length+skip := length
  have valid : HX.endpoint.instructions.length ≤ HY.endpoint.instructions.length := by
    rw [← oldExpand,List.length_append]
    omega
  have first := receipt.scan_suffix bound selected HX.endpoint.instructions.length valid
  change ∀ γ ∈ Factors.scan FI (HJ.endpoint.instructions.take (HX.endpoint.instructions.length+skip))
      (HJ.endpoint.instructions.drop (HX.endpoint.instructions.length+skip)),
    ∃ μ ∈ Factors.scan FX (HY.endpoint.instructions.take HX.endpoint.instructions.length)
      (HY.endpoint.instructions.drop HX.endpoint.instructions.length),
      γ = extendScaleCoefficient p.node μ at first
  rw [show HX.endpoint.instructions.length+skip=HI.endpoint.instructions.length by omega,
    ← oldExpand,← newExpand,List.take_left,List.drop_left,List.take_left,List.drop_left] at first
  rw [← Factors.inventory_structural _ _ _ old,← Factors.inventory_structural _ _ _ new] at first
  rw [← eq_of_heq same.1] at first
  exact first

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The charges of a replayed structural prefix and its actual
lower suffix are moderate on the common selected original hits.
The numerical comparisons all use the same physical sample scale
on the final clock. -/
theorem charges_prepend_retested (B : Segment X X Y) (V : Segment X I J) (S : Segment Y J E)
    (plain : B.Plain) (Bhits : B.Hits) (Shits : S.Hits)
    (hits : (V.extend S.suffix).Hits)
    (clock : (V.extend S.suffix).index = B.index ∘ S.index)
    (ρ η τ : ℕ → ℝ)
    (old : B.chargesAtHits ρ) (lower : S.chargesAtHits τ)
    (inventory : ∀ γ ∈ Factors.inventory I.F I.instructions V.changes,
      ∃ μ ∈ Factors.inventory X.F X.instructions B.changes,
        γ = extendScaleCoefficient V.retention.node μ)
    (upperWidth : ∀ a, B.hitScale ρ (S.index a) = (V.extend S.suffix).hitScale η a)
    (lowerWidth : ∀ a, S.hitScale τ a = (V.extend S.suffix).hitScale η a) :
    (V.extend S.suffix).chargesAtHits η := by
  obtain ⟨TI,MI,KI,NI,dI,FI,bI,YI,BI,HI⟩ := I
  obtain ⟨TJ,MJ,KJ,NJ,dJ,FJ,bJ,YJ,BJ,HJ⟩ := J
  have frame := V.earlier.frame
  change (⟨MI,KI,FI⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨MJ,KJ,FJ⟩ at frame
  cases frame
  let C := V.extend S.suffix
  have castEq : Change.cast V.sameFlag.symm V.sameFree.symm = id := funext fun _ => rfl
  have changes := V.extend_changes S.suffix
  rw [castEq,List.map_id] at changes
  intro γ member
  rw [changes,Factors.inventory_append_CompletedChargeComposition,V.expands] at member
  rcases List.mem_append.mp member with mem | mem
  · obtain ⟨μ,hm,rfl⟩ := inventory γ mem
    obtain ⟨N,test⟩ := old μ hm
    refine ⟨N,?_⟩
    filter_upwards [Shits.strict.tendsto_atTop.eventually test] with a ha
    have oldInput : B.atStart (Y.anchors.point (S.index a)) = X.anchors.point (B.index (S.index a)) := by
      rw [← plain.input,Bhits.exact_hit]
    have scale : (∑ j, extendScaleCoefficient V.retention.node μ j *
        HI.endpoint.field.scale (C.atStart (E.anchors.point a)) j) =
        ∑ j, μ j * X.field.scale (X.anchors.point (B.index (S.index a))) j := by
      rw [extendScaleCoefficient_sum]
      apply Finset.sum_congr rfl
      intro j _
      have h := hits.current (E.anchors.point a) (E.anchors.admissible a) j
      obtain ⟨hm,read⟩ := C.earlier.current
      rw [hits.exact_hit,clock,Function.comp_apply] at h
      have actual := read (E.anchors.point a) (E.anchors.admissible a) (C.oldNode j)
      have pos : Fin.cast hm (C.oldNode j)=V.retention.node j := Fin.ext rfl
      rw [pos] at actual
      exact congrArg (fun z : ℝ => μ j * z) (actual.trans h)
    change B.hitScale ρ (S.index a)^N ≤
      Real.exp (-(∑ j, μ j * X.field.scale (B.atStart (Y.anchors.point (S.index a))) j)) ∧
      B.hitScale ρ (S.index a)^N ≤
      (Real.exp (-(∑ j, μ j * X.field.scale (B.atStart (Y.anchors.point (S.index a))) j)))⁻¹ at ha
    rw [oldInput,upperWidth] at ha
    change C.hitScale η a^N ≤
      Real.exp (-(∑ j, extendScaleCoefficient V.retention.node μ j *
        HI.endpoint.field.scale (C.atStart (E.anchors.point a)) j)) ∧
      C.hitScale η a^N ≤ (Real.exp (-(∑ j, extendScaleCoefficient V.retention.node μ j *
        HI.endpoint.field.scale (C.atStart (E.anchors.point a)) j)))⁻¹
    rw [scale]
    exact ha
  · have same := C.scale_at_suffix S.earlier V.sameFlag
    have eq : (fun a => HJ.endpoint.field.scale (S.atStart (E.anchors.point a))) =
        (fun a => HI.endpoint.field.scale (C.atStart (E.anchors.point a))) := by
      funext a j
      exact congrFun (congrFun same a) j
    have paid := lower γ mem
    change Factors.moderate γ (fun a => HJ.endpoint.field.scale (S.atStart (E.anchors.point a))) (S.hitScale τ) at paid
    rw [eq,funext lowerWidth] at paid
    exact paid

end Segment

#print axioms Segment.structural_replay_inventory
#print axioms Segment.charges_prepend_retested

end Hilbert16.CleanRoom
