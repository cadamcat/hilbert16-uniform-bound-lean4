import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScanPositions
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.CalibratedChargeTransport
import Hilbert16.CleanRoom.Tools.CompletedChargeComposition
import Hilbert16.CleanRoom.Tools.DirectFactorInventory
import Hilbert16.CleanRoom.Tools.MixedRecordChargeScale
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetestCollectedStores
import Hilbert16.FlagSequences.ExponentTransport
/-! # The named factors of the mixed record replay

Every divisor is collected at its actual earlier store. Its
retained factor is paid at the original selected reference;
the new flag supplies the triangular row factors. The final
product restriction adds no arithmetic charges.
Source: `05-elimination.tex:264–289,383–401,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E J K D : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- The stores inherit every collected charge at the matching
terminal hit. The principal width of each replacement is read
separately at its grouped boundary. -/
theorem mixed_record_collected_charges (B : Segment X I E) (C : Segment X J K)
    (S : Segment E K D) (q : Retention I J) (ins : S.retention.sameInsertion q) (hits : S.Hits)
    {skip : ℕ} (receipt : S.retention.StageReceipts skip)
    (first : J.path.length = I.path.length + skip)
    (bound : skip ≤ 1) (selected : skip = 1 → K.instructions[0]? = some .select)
    {ρ : ℕ → ℝ} (paid : B.chargesAtHits ρ)
    (width : ∀ c ∈ C.changes, ∀ γ ∈ Factors.widthCosts J.F c,
      Factors.moderate γ (fun a => J.field.scale ((C.extend S.suffix).atStart (D.anchors.point a)))
        (B.hitScale ρ ∘ S.index)) :
    ∀ γ ∈ Factors.inventory J.F J.instructions C.changes,
      Factors.moderate γ (fun a => J.field.scale ((C.extend S.suffix).atStart (D.anchors.point a)))
        (B.hitScale ρ ∘ S.index) := by
  intro γ member
  rcases Factors.inventory_width_or_store _ _ member with wd | store
  · obtain ⟨c,mem,matchWidth⟩ := List.mem_flatMap.mp wd
    exact width c mem γ matchWidth
  obtain ⟨j,u,lower,get,factor⟩ := Factors.scan_position store
  rw [C.expands] at get factor
  have jBound := (List.getElem?_eq_some_iff.mp get).choose
  rw [Endpoint.instructions,List.length_map] at jBound lower
  let a := j-skip
  have len := receipt.length_eq
  rw [List.length_drop] at len
  have ha : a < E.path.length := by dsimp [a]; omega
  have eq : a+skip = j := by dsimp [a]; omega
  have before : I.instructions.length ≤ a := by
    simp only [Endpoint.instructions,List.length_map]
    dsimp [a]
    omega
  obtain ⟨i,read,collected⟩ := receipt.collected_at B.earlier C.earlier ins bound selected ha (eq.symm ▸ get)
  rw [eq] at collected
  have sourcePaid (ν : Space I.m) (used : ν ∈ Factors.charge I.F (E.instructions.take a) i) :
      Factors.moderate (extendScaleCoefficient q.node ν)
        (fun a => J.field.scale ((C.extend S.suffix).atStart (D.anchors.point a))) (B.hitScale ρ ∘ S.index) := by
    apply B.mixed_record_charge_at_hits C S q ins hits
    rw [← B.expands] at read used
    exact paid ν (Factors.scan_inventory _ _ (Factors.charge_at _ _ _ before read used))
  obtain ⟨hm, scales⟩ := (C.extend S.suffix).earlier.scale_positions
  exact Factors.charge_of_collected_retest q.node _ _ i u collected D.anchors.flag hm _ _ scales sourcePaid γ factor

private theorem mixed_cut_inventory {m k M K n : ℕ} (F : FlagSignature m k) (hm : M = m) (hk : K = k)
    (O : Set (Space n)) (W : Set (Space K)) (ps : List Instruction) :
    Factors.inventory F ps ([.select,.narrow O W].map (Change.cast hm hk)) = [] := by
  subst M K
  rfl

/-- The same charges suffice after selecting and restricting the
terminal product on its exact width clock. -/
theorem mixed_record_charges_on_cut (C : Segment X J K) (S : Segment E K D)
    {U : Set (Space K.n)} {V : Set (Space K.k)}
    (steps : S.changes = [.select,.narrow U V])
    (ρ σ : ℕ → ℝ) (same : (C.extend S.suffix).hitScale ρ =ᶠ[atTop] σ)
    (paid : ∀ γ ∈ Factors.inventory J.F J.instructions C.changes,
      Factors.moderate γ (fun a => J.field.scale ((C.extend S.suffix).atStart (D.anchors.point a))) σ) :
    (C.extend S.suffix).chargesAtHits ρ := by
  intro γ mem
  change γ ∈ Factors.inventory J.F J.instructions (C.extend S.suffix).changes at mem
  rw [Segment.extend_changes, Factors.inventory_append_CompletedChargeComposition] at mem
  change γ ∈ Factors.inventory J.F J.instructions C.changes ++
    Factors.inventory J.F _ (S.changes.map _) at mem
  rw [steps,mixed_cut_inventory,List.append_nil] at mem
  obtain ⟨N,moderate⟩ := paid γ mem
  refine ⟨N,?_⟩
  filter_upwards [same,moderate] with i clock h
  simpa only [clock] using h

#print axioms mixed_record_collected_charges
#print axioms mixed_record_charges_on_cut

end Hilbert16.CleanRoom.Segment
