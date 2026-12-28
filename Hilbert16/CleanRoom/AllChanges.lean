import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonCharge
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PairedPromotion
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.ThroughFloors
/-! # Induction through every change of the center

For a fixed member there are finitely many original monomial
charges. After choosing their common bound, work backwards
through the finite list to assign the required Taylor precision
at each stage. The initial storage can meet any finite precision.
Source: `05-elimination.tex:233–245,254–281,310–332,452–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw order accuracy t B : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {old : Powers}

theorem assignedPrefix.through_all (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate old order)
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (large : old.availableSource ≤ pw) (one : 1 ≤ pw)
    (length : t ≤ C.changes.length) (accuracy budget : ℕ) :
    R.assignedPrefix pw (B + B) order accuracy t budget := by
  induction t generalizing budget with
  | zero =>
    exact (assignedPrefix.start (B := B + B) (accuracy := accuracy) calculus moderate large one
      (le_max_left 2 budget)).weaken (le_max_right _ _)
  | succ t ih =>
    have get := List.getElem?_eq_getElem length
    have prev := ih (Nat.le_of_succ_le length)
    by_cases earlier : ∀ d l (a : Space l) p v, C.changes[t] ≠ .promotion d a p v
    · exact assignedPrefix.before_promotion calculus moderate low large one get earlier prev budget
    push Not at earlier
    obtain ⟨d, l, a, p, v, eq⟩ := earlier
    rw [eq] at get
    obtain ⟨need, _, step⟩ := assignedPrefix.promotion calculus moderate low get pw order accuracy budget
    exact step (prev need)

theorem assignedPrefix.complete (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate old order) (accuracy budget : ℕ) :
    ∃ B, R.assignedPrefix (liftRadius old) (B + B) order accuracy C.changes.length budget := by
  obtain ⟨B, low⟩ := moderate.common_charge (R.reference_scale calculus).1
  exact ⟨B, assignedPrefix.through_all calculus moderate low (le_max_left _ _)
    (by omega) le_rfl accuracy budget⟩

#print axioms assignedPrefix.through_all
#print axioms assignedPrefix.complete

end Hilbert16.CleanRoom.LiftRequest
