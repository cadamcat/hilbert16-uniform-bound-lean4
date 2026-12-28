import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.ChargeRows
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentBound
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.Retest.PrefixSupport
/-! # The orders charged to the center calculation

An exponent can be read on any of the paired charts.
Its scale indices are unchanged. Only negative orders
require the two-sided test in scalar expressions. The
width and the rows used to differentiate it carry that
test regardless of their sign.
Source: `05-elimination.tex:69–82,156–182,264–306,452–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r M K : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {α β : Space M} {G : FlagSignature M K}

def admissibleOrder (R : LiftRequest X I L) {M : ℕ} (a : Space M) : Prop :=
  exponentOfCoordinates M a < 0 → R.centerCharge a

theorem centerCharge.order (paid : R.centerCharge α) : R.admissibleOrder α := fun _ => paid

theorem admissibleOrder.whole (pos : 0 ≤ exponentOfCoordinates M α) : R.admissibleOrder α :=
  fun neg => (neg.not_ge pos).elim

theorem admissibleOrder.zero : R.admissibleOrder (0 : Space M) :=
  whole (by rw [exponentOfCoordinates_zero])

theorem admissibleOrder.reindex {N : ℕ} (paid : R.admissibleOrder α)
    (same : N = M) : R.admissibleOrder (α ∘ Fin.cast same) := by
  subst N
  exact paid

theorem admissibleOrder.upper {γ : Space J.m} (h : R.admissibleOrder γ) :
    Factors.upper γ (fun i => J.field.scale (R.hit i)) R.referenceTransverse := by
  rcases lt_or_ge (exponentOfCoordinates J.m γ) 0 with neg | pos
  · exact (h neg rfl).upper_bound
  obtain ⟨eq, read⟩ := C.earlier.scale_positions
  exact Factors.upper.of_nonnegative D.anchors.flag eq read pos

theorem admissibleOrder.add (calculus : Packages.FormulaPacketClosure source)
    (left : R.admissibleOrder α) (right : R.admissibleOrder β) : R.admissibleOrder (α + β) := by
  intro neg same
  subst M
  obtain ⟨eq, read⟩ := C.earlier.scale_positions
  have units := (R.reference_scale calculus).1
  exact (left.upper.add right.upper (units.mono fun _ h => h.1.le)).inverted
    D.anchors.flag eq read units neg

theorem centerCharge.add (calculus : Packages.FormulaPacketClosure source)
    (left : R.centerCharge α) (right : R.centerCharge β) : R.centerCharge (α + β) :=
  fun same => (left same).add (right same) ((R.reference_scale calculus).1.mono fun _ h => h.1.le)

theorem centerCharge.row (paid : R.centerCharge α) (seen : β ∈ Factors.rows G α) :
    R.centerCharge β := by
  intro same
  subst M
  obtain ⟨eq, read⟩ := C.earlier.scale_positions
  have old : Factors.moderate α (fun i => J.field.scale (R.hit i)) R.referenceTransverse := paid rfl
  exact old.rows D.anchors.flag eq read seen

theorem centerCharge.width (paid : R.centerCharge α) (seen : β ∈ Factors.width G α) :
    R.centerCharge β := by
  rcases List.mem_cons.mp seen with rfl | row
  · exact paid
  · exact paid.row row

theorem admissibleOrder.costs (paid : R.admissibleOrder α) (seen : β ∈ Factors.costs G α) :
    R.centerCharge β := by
  rw [Factors.costs] at seen
  split at seen
  · next neg =>
    rcases List.mem_cons.mp seen with rfl | row
    · exact (paid neg).neg
    · exact (paid neg).row row
  · cases seen

#print axioms admissibleOrder.add
#print axioms centerCharge.add
#print axioms centerCharge.width
#print axioms admissibleOrder.costs

end Hilbert16.CleanRoom.LiftRequest
