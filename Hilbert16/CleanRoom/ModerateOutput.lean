import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StructuralList
/-! # Monomial charges on the completed lift

Every inversion in the expanded history is charged at the same
scale inputs as its starting formula. The selected width is positive
on the common clock. The prefix generator estimates thus give both
bounds at each actual position, including the auxiliary stores.
Source: `05-elimination.tex:264–269,283–314,419–423,451–462,668–671`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {ρ : ℕ → ℝ} {profile : PrefixData I}

theorem PrefixInvariant.moderateOutput (h : PrefixInvariant V profile ρ order)
    (pos : ∀ᶠ i in atTop, 0 ≤ V.hitScale ρ i) :
    LiftRequest.moderateOutput V ρ :=
  (V.chargesAtHits_iff ρ).mp (fun γ charged => h.moderate_at_hit pos γ charged)

namespace LiftRequest

theorem keeps.moderate_transverse (kept : R.keeps M)
    (calculus : Packages.FormulaPacketClosure source)
    (inv : PrefixInvariant V profile R.ambientReferenceTransverse order) :
    moderateOutput V R.ambientReferenceTransverse := by
  obtain ⟨time, layout⟩ := kept
  apply inv.moderateOutput
  rw [Segment.hitScale, R.alignedTransverse layout]
  obtain ⟨_, _, _, _, strict, _⟩ := layout
  exact strict.tendsto_atTop.eventually ((R.reference_scale calculus).1.mono fun _ h => h.1.le)

theorem keeps.moderate_width (kept : R.keeps M)
    (calculus : Packages.FormulaPacketClosure source)
    (inv : PrefixInvariant V profile R.ambientReferenceWidth order) :
    moderateOutput V R.ambientReferenceWidth := by
  obtain ⟨time, layout⟩ := kept
  apply inv.moderateOutput
  rw [Segment.hitScale, R.alignedWidth layout]
  obtain ⟨_, _, _, _, strict, _⟩ := layout
  exact strict.tendsto_atTop.eventually ((R.selected_width_limits calculus).1.mono fun _ h => h.le)

#print axioms PrefixInvariant.moderateOutput
#print axioms keeps.moderate_transverse
#print axioms keeps.moderate_width

end LiftRequest
end Hilbert16.CleanRoom
