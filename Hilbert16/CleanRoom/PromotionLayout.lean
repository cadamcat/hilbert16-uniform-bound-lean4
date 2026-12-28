import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveChronology
import Hilbert16.CleanRoom.PromotionPermutation
import Hilbert16.CleanRoom.PromotionSlots
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The completed layout in the promotion case

Place the consumed residual at the new active position. The
corresponding reading is appended to the records. The remaining
exogenous positions follow from the paired changes, including every
earlier promotion and every regular replacement.
Source: `05-elimination.tex:84–98,100–115,233–245,334–381`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C (e + 1) r} {R : LiftRequest X I L}
  {V : Segment X I E} {p : CommonInputs D E R.mode.fresh} {time : ℕ → ℕ}
  {d l : ℕ} {a : Space l} {q : Promotion l I.m I.k} {ξ : Fin (e + 1)}

theorem promotion_free (keep : p.retains) (zero : R.mode.fresh = 0)
    (retain : V.retention = R.retention) (ξ : Fin (e + 1)) (j : Fin X.k) :
    promotionOrder zero p ξ (Fin.natAdd (X.n + e) j) = Fin.natAdd E.n (V.oldFree j) := by
  obtain ⟨i, rfl⟩ := (finCongr R.center.2.1.symm).surjective j
  rw [finCongr_apply, promotionOrder_free p zero ξ keep, L.old, CommonInputs.position,
    Fin.addCases_right]
  apply Fin.ext
  simp only [Segment.oldFree, retain, Fin.val_natAdd, Fin.val_cast, R.free_inputs]

theorem promotion_no_fresh (mode : R.mode = .promotion d a q ξ) :
    R.mode.fresh = 0 := by rw [mode]; rfl

theorem promotion_consumed (mode : R.mode = .promotion d a q ξ) (j : Fin (e + 1)) :
    R.consumed j ↔ j = ξ := by rw [consumed, mode]

def promotionLayout (mode : R.mode = .promotion d a q ξ) (keep : p.retains)
    (stored : V.earlier.StoresOrdinary) (chron : R.Chronological V) : Layout V e (r + 1) where
  perm := promotionOrder (promotion_no_fresh mode) p ξ
  old := promotion_free keep (promotion_no_fresh mode) chron.1 ξ
  records := R.promotionRecords ξ
  exogenous := R.promotionExtras ξ
  added i := by rw [chron.1]; exact R.promotionSlots_added ξ i
  disjoint := R.promotionSlots_disjoint ξ
  passive i := by
    rw [promotionOrder_extra p (promotion_no_fresh mode) ξ keep]
    exact chron.exogenous keep (i := ξ.succAbove i)
      (fun h => ξ.succAbove_ne i ((promotion_consumed mode _).mp h))
  free_records i j eq x _ := by rw [eq]; exact V.read_added_free x j
  bounded_records i j eq := by rw [eq]; exact V.boundedOutput_of_store j (stored j)

theorem promotionLayout_keeps (mode : R.mode = .promotion d a q ξ) (keep : p.retains)
    (stored : V.earlier.StoresOrdinary) (chron : R.Chronological V) (strict : StrictMono time)
    (clock : ∀ i, I.indexAt E V.earlier i = R.referenceIndex (time i)) :
    R.keepsAt (promotionLayout mode keep stored chron) time := by
  have zero := promotion_no_fresh mode
  have promoted : R.mode.promoted = 1 := by rw [mode]; rfl
  refine ⟨by rw [promoted], by rw [promoted], Fin.castSuccEmb, ξ.succAboveEmb, strict, ?_, ?_,
    fun _ => rfl, ?_, ?_, clock⟩
  · refine ⟨p, keep, fun j => (promotionOrder_lower p zero ξ keep j).symm,
      fun j => (promotionOrder_free p zero ξ keep j).symm,
      fun j => (promotionOrder_extra p zero ξ keep j).symm, ?_⟩
    exact ⟨fun h => (Nat.zero_ne_one (zero.symm.trans h)).elim, fun i h => by
      obtain rfl := (promotion_consumed mode i).mp h
      exact (promotionOrder_parameter p zero _ keep).symm⟩
  · exact fun j => R.promotionRecords_old ξ j
  · intro j
    rw [promotion_consumed mode, Fin.coe_succAboveEmb, Fin.range_succAbove]
    rfl
  · intro j h
    obtain rfl := (promotion_consumed mode j).mp h
    refine ⟨Fin.last r, ?_, R.promotionRecords_last _⟩
    rintro ⟨l, eq⟩
    have impossible : l.val = r := congrArg Fin.val eq
    exact (Nat.ne_of_lt l.isLt) impossible

#print axioms promotionLayout
#print axioms promotionLayout_keeps

end Hilbert16.CleanRoom.LiftRequest
