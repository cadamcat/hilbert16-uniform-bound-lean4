import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeRows
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScanPositions
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.DirectFactorInventory
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RetestChargesAtHits
import Hilbert16.CleanRoom.Tools.RetestCollectedStores
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The calibrated inventory on the exact retained clock

Store charges are read at their actual earlier prefixes. The
retained flag pays their old divisors at the selected physical hits.
Source: `05-elimination.tex:264–289,383–401,792–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

namespace Factors

variable {m M k K L H : ℕ} {F : FlagSignature m k} {G : FlagSignature M K} {G' : FlagSignature L H}

/-- Read the charges from exact arithmetic collection of the two
actual stores. Each new triangular row is paid by its principal. -/
theorem charge_of_collected_retest (q : Fin m ↪o Fin M) (old new : List Instruction) (i j : Instruction)
    (compare : collectedStore M new j = (collectedStore m old i).map (extendScaleCoefficient q))
    (A : FlagSequence G') (dim : M = L) (a : ℕ → Space M) (ρ : ℕ → ℝ)
    (read : ∀ l t, a l t = A.scale l (Fin.cast dim t))
    (paid : ∀ γ ∈ charge F old i, moderate (extendScaleCoefficient q γ) a ρ) :
    ∀ γ ∈ charge G new j, moderate γ a ρ := by
  intro γ member
  rw [charge_eq_collectedStore G,compare] at member
  obtain ⟨ν', mem, γmem⟩ := List.mem_flatMap.mp member
  obtain ⟨ν, seen, rfl⟩ := List.mem_map.mp mem
  by_cases neg : exponentOfCoordinates M (extendScaleCoefficient q ν) < 0
  · have order : raiseExponentAdd q (exponentOfCoordinates m ν) =
        exponentOfCoordinates M (extendScaleCoefficient q ν) := by
      change raiseExponent q _ = _
      rw [raiseExponent,exponentCoordinates_ofCoordinates]
    have oldNeg : exponentOfCoordinates m ν < 0 := by
      rw [← order,← map_zero (raiseExponentAdd q)] at neg
      exact (raiseExponent_strictMono q).lt_iff_lt.mp neg
    have original : -ν ∈ charge F old i := by
      rw [charge_eq_collectedStore F]
      apply List.mem_flatMap.mpr
      exact ⟨ν,seen,by simp [costs,oldNeg]⟩
    have extendNeg : extendScaleCoefficient q (-ν) = -extendScaleCoefficient q ν := by
      funext a
      by_cases retained : a ∈ Set.range q
      · obtain ⟨i,rfl⟩ := retained
        simp
      · simp [extendScaleCoefficient_new _ _ _ retained]
    have principal := paid (-ν) original
    rw [extendNeg] at principal
    rw [costs, ite_eq_left neg] at γmem
    rcases List.mem_cons.mp γmem with rfl | row
    · exact principal
    · have positive : moderate (extendScaleCoefficient q ν) a ρ := by
        simpa only [neg_neg] using principal.neg
      exact positive.rows A dim read row
  · simp [costs,neg] at γmem

end Factors

namespace Segment

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I K D : Endpoint source}

/-- A calibrated replay has all its store charges paid on the later
exact-hit chart. The width generators are accounted for separately
at the matched width boundaries. -/
theorem charges_of_calibrated_replay (B : Segment X X Y) (C : Segment X I K) (V : Segment X I D)
    (plain : B.Plain) (hB : B.Hits) (hV : V.Hits) (ret : V.retention = C.retention)
    {p : Retention Y K} {skip : ℕ} (receipt : p.StageReceipts skip)
    (ins : p.sameInsertion C.retention) (first : I.path.length = X.path.length + skip)
    (skipBound : skip ≤ 1) (select : skip = 1 → K.instructions[0]? = some .select)
    {t : ℕ → ℕ} (ht : StrictMono t) (clock : ∀ a, V.index a = B.index (t a)) {ρ σ : ℕ → ℝ} (power : ℕ)
    (width : ∀ᶠ a in atTop, 0 ≤ V.hitScale σ a ∧ (V.hitScale σ a)^power ≤ B.hitScale ρ (t a))
    (paid : B.chargesAtHits ρ)
    (widthPaid : ∀ c ∈ C.changes, ∀ γ ∈ Factors.widthCosts I.F c,
      Factors.moderate γ (fun a => I.field.scale (V.atStart (D.anchors.point a))) (V.hitScale σ)) :
    ∀ γ ∈ Factors.inventory I.F I.instructions C.changes,
      Factors.moderate γ (fun a => I.field.scale (V.atStart (D.anchors.point a))) (V.hitScale σ) := by
  intro γ member
  rcases Factors.inventory_width_or_store _ _ member with wd | store
  · obtain ⟨c,mem,matchWidth⟩ := List.mem_flatMap.mp wd
    exact widthPaid c mem γ matchWidth
  obtain ⟨j,u,lower,get,factor⟩ := Factors.scan_position store
  rw [C.expands] at get factor
  have jBound := (List.getElem?_eq_some_iff.mp get).choose
  rw [Endpoint.instructions,List.length_map] at jBound lower
  let a := j-skip
  have len := receipt.length_eq
  rw [List.length_drop] at len
  have ha : a < Y.path.length := by dsimp [a]; omega
  have eq : a+skip = j := by dsimp [a]; omega
  have before : X.instructions.length ≤ a := by
    simp only [Endpoint.instructions,List.length_map]
    dsimp [a]
    omega
  obtain ⟨i,read,collected⟩ := receipt.collected_at B.earlier C.earlier ins skipBound select ha (eq.symm ▸ get)
  rw [eq] at collected
  have sourcePaid (ν : Space X.m) (used : ν ∈ Factors.charge X.F (Y.instructions.take a) i) :
      Factors.moderate (extendScaleCoefficient C.retention.node ν)
        (fun a => I.field.scale (V.atStart (D.anchors.point a))) (V.hitScale σ) := by
    rw [← ret]
    apply B.moderate_retested_at_hits V plain hB hV ht clock power width
    rw [← B.expands] at read used
    exact paid ν (Factors.scan_inventory _ _ (Factors.charge_at _ _ _ before read used))
  obtain ⟨hm, scales⟩ := V.earlier.scale_positions
  exact Factors.charge_of_collected_retest C.retention.node _ _ i u collected D.anchors.flag hm _ _ scales sourcePaid γ factor

#print axioms Factors.charge_of_collected_retest
#print axioms charges_of_calibrated_replay

end Segment
end Hilbert16.CleanRoom
