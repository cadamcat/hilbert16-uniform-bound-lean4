import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The correction at the measured hit uses its own clock -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {ρ : ℕ → ℝ} {old new : Powers} {p : ℕ}

/-- The error is measured at the actual corrected points with the
records of the corrected center hit at the same original time,
including the newly consumed promotion residual.
Source: `05-elimination.tex:389–400,943–950,1009–1010`. -/
theorem Corrected.records (h : R.Corrected M ρ old new p) :
    ∃ time : ℕ → ℕ, R.keepsAt M time ∧
      M.RecordError (ρ ∘ I.indexAt E V.earlier)
        (fun a j => R.ambientHit (time a) (M.records j)) p := by
  obtain ⟨hit,time,proj,K,kept,_,pos,bounds⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,clock⟩ := kept.2.2
  refine ⟨time,kept,K,pos,?_⟩
  filter_upwards [bounds 1 one_pos] with a ha
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,last⟩ := ha
  dsimp only [Layout.output] at last
  rw [M.assemble_anchor hit.1] at last
  simp only [Function.comp_apply,clock]
  exact last

/-- An unrelated exact hit outside the inverse neighborhood of
the calibrated input cannot serve as its correction. -/
theorem not_corrected_of_distant
    (far : ∀ time, R.keepsAt M time →
      ∃ᶠ a in atTop, (ρ (R.referenceIndex (time a))) ^ new.inverseSource ≤
        dist (R.approximate M time a) (M.anchor a)) :
    ¬ R.Corrected M ρ old new p := by
  rintro ⟨_,time,_,_,kept,_,_,bounds⟩
  obtain ⟨a,large,small⟩ := ((far time kept).and_eventually (bounds 1 one_pos)).exists
  have close := small.2.2.2.2.2.1
  rw [one_mul] at close
  exact large.not_gt close

#print axioms Corrected.records
#print axioms not_corrected_of_distant

end Hilbert16.CleanRoom.LiftRequest
