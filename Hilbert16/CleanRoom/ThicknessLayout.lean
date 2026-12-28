import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreeExogenous
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveChronology
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.ThicknessPermutation
/-! # The recorded layout of a thickness lift

Use the old lists in the ambient coordinates, keeping the fresh
ordinary variable in the last physical position of the square map.
The ordinary stores witness boundedness of the record coordinates.
Every exogenous input is retained through the paired changes.
Source: `05-elimination.tex:84–98,233–245,334–352,389–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {p : CommonInputs D E R.mode.fresh} {time : ℕ → ℕ}

def keepsOrdinary (R : LiftRequest X I L) (V : Segment X I E)
    (p : CommonInputs D E R.mode.fresh) : Prop :=
  ∀ i j, L.exogenous i = Fin.castAdd J.k j → ∀ x ∈ E.field.core.realDomain,
    V.atStart x (R.ambientSlot (L.exogenous i)) =
      x (p.position (L.perm (Fin.castAdd Y.k (Fin.natAdd Y.n i))))

theorem keepsOrdinary.of_free
    (free : ∀ i, ∃ j, L.exogenous i = Fin.natAdd J.n j) : R.keepsOrdinary V p := by
  intro i j h
  obtain ⟨l, hl⟩ := free i
  have eq := congrArg Fin.val (h.symm.trans hl)
  simp only [Fin.val_castAdd, Fin.val_natAdd] at eq
  omega

theorem keepsOrdinary.all (keep : R.keepsOrdinary V p) (i : Fin e)
    (x : Space (E.n + E.k)) (hx : x ∈ E.field.core.realDomain) :
    V.atStart x (R.ambientSlot (L.exogenous i)) =
      x (p.position (L.perm (Fin.castAdd Y.k (Fin.natAdd Y.n i)))) := by
  generalize eq : L.exogenous i = l
  induction l using Fin.addCases with
  | left j => rw [← eq]; exact keep i j eq x hx
  | right j => rw [← eq]; exact exogenous_free V p eq x

theorem thickness_not_consumed (thick : R.mode.fresh = 1) (i : Fin e) : ¬ R.consumed i := by
  unfold consumed
  cases h : R.mode with
  | thickness => exact id
  | promotion => rw [h] at thick; cases thick

def thicknessLayout (thick : R.mode.fresh = 1) (retain : V.retention = R.retention)
    (keep : p.retains) (stored : V.earlier.StoresOrdinary)
    (chron : R.Chronological V) : Layout V e r where
  perm := thicknessOrder thick p
  old := thickness_free V p keep thick retain
  records := R.liftSlots L.records
  exogenous := R.liftSlots L.exogenous
  added i := by rw [retain]; exact R.liftSlots_added i
  disjoint := R.liftSlots_disjoint
  passive i := by
    rw [thicknessOrder_extra p thick keep]
    exact chron.exogenous keep (thickness_not_consumed thick i)
  free_records i j eq x _ := by rw [eq]; exact V.read_added_free x j
  bounded_records i j eq := by rw [eq]; exact V.boundedOutput_of_store j (stored j)

theorem thicknessLayout_keeps (thick : R.mode.fresh = 1) (retain : V.retention = R.retention)
    (keep : p.retains) (stored : V.earlier.StoresOrdinary)
    (chron : R.Chronological V) (strict : StrictMono time)
    (clock : ∀ i, I.indexAt E V.earlier i = R.referenceIndex (time i)) :
    R.keepsAt (thicknessLayout thick retain keep stored chron) time := by
  have zero : R.mode.promoted = 0 := by
    cases h : R.mode <;> first | rfl | rw [h] at thick; cases thick
  have none := thickness_not_consumed thick
  refine ⟨by rw [zero]; rfl, by rw [zero]; rfl, Function.Embedding.refl _, Function.Embedding.refl _,
    strict, ?_, fun _ => rfl, fun _ => rfl, ?_, fun i hi => (none i hi).elim, clock⟩
  · exact ⟨p, keep, fun j => (thicknessOrder_lower p thick keep j).symm,
      fun j => (thicknessOrder_free p thick keep j).symm,
      fun j => (thicknessOrder_extra p thick keep j).symm, fun _ => thicknessOrder_parameter p thick,
      fun j hj => (none j hj).elim⟩
  · exact fun i => ⟨fun _ => none i, fun _ => ⟨i, rfl⟩⟩

#print axioms keepsOrdinary.of_free
#print axioms keepsOrdinary.all
#print axioms thicknessLayout
#print axioms thicknessLayout_keeps

end Hilbert16.CleanRoom.LiftRequest
