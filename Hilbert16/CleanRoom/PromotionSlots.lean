import Mathlib.Data.Fin.Tuple.Embedding
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The recorded and exogenous positions after a promotion

The designated residual is recorded after the previous records.
Removing that index from the exogenous block retains the other
entries once each and preserves their order.
Source: `05-elimination.tex:84–98,100–115,233–245,352–381`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C (e + 1) r} (R : LiftRequest X I L)
  (ξ : Fin (e + 1))

def promotionRecords : Fin (r + 1) ↪ Fin (I.n + I.k) :=
  Fin.Embedding.snoc (R.liftSlots L.records) (a := R.liftSlots L.exogenous ξ)
    (fun h => disjoint_left.mp R.liftSlots_disjoint h (mem_range_self ξ))

def promotionExtras : Fin e ↪ Fin (I.n + I.k) :=
  ξ.succAboveEmb.trans (R.liftSlots L.exogenous)

theorem promotionRecords_old (j : Fin r) :
    R.promotionRecords ξ j.castSucc = R.ambientSlot (L.records j) := by
  rw [promotionRecords, Fin.Embedding.snoc_castSucc]
  rfl

theorem promotionRecords_last :
    R.promotionRecords ξ (Fin.last r) = R.ambientSlot (L.exogenous ξ) := by
  rw [promotionRecords, Fin.Embedding.snoc_last]
  rfl

theorem promotionSlots_added (i : Fin (I.n + I.k)) :
    i ∈ range (R.promotionRecords ξ) ∨ i ∈ range (R.promotionExtras ξ) ↔
      i ∉ range R.retention.position := by
  rw [← R.liftSlots_added]
  constructor
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · induction j using Fin.lastCases with
      | last => exact .inr ⟨ξ, (R.promotionRecords_last ξ).symm⟩
      | cast j => exact .inl ⟨j, (R.promotionRecords_old ξ j).symm⟩
    · exact .inr ⟨ξ.succAbove j, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact .inl ⟨j.castSucc, R.promotionRecords_old ξ j⟩
    by_cases h : j = ξ
    · subst j
      exact .inl ⟨Fin.last r, R.promotionRecords_last ξ⟩
    · have mem : j ∈ range ξ.succAbove := by rw [Fin.range_succAbove]; exact h
      obtain ⟨l, rfl⟩ := mem
      exact .inr ⟨l, rfl⟩

theorem promotionSlots_disjoint :
    Disjoint (range (R.promotionRecords ξ)) (range (R.promotionExtras ξ)) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨j, rfl⟩ ⟨l, eq⟩
  induction j using Fin.lastCases with
  | last =>
    rw [R.promotionRecords_last] at eq
    exact ξ.succAbove_ne l ((R.liftSlots L.exogenous).injective eq)
  | cast j =>
    rw [R.promotionRecords_old] at eq
    exact disjoint_left.mp R.liftSlots_disjoint (mem_range_self j) ⟨ξ.succAbove l, eq⟩

#print axioms promotionRecords_old
#print axioms promotionRecords_last
#print axioms promotionSlots_added
#print axioms promotionSlots_disjoint

end Hilbert16.CleanRoom.LiftRequest
