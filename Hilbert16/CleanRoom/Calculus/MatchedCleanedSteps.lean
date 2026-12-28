import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
/-! # Transition estimates at matched trial inputs

The read of a transition at a point uses its owning scale, the input
of the raw germs and their marks. A second trial at the same input
may supply the estimate from a different physical cut.
Source: `04-calculus.tex:42–77,95–109,494–537,839–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R W : PacketRequest m n k b} {ι κ : Type}
  {A : ControlledPacketTests F b R ι} {T : ControlledPacketTests F b W κ}
  {V : PacketAtlas Tag F n b} {log : Bool → Fin m → LiftedFunction Tag (n + k)}
  {src srcNext : κ → Bool → Fin m → Tag} {dst : ι → Bool → Fin m → Tag}
  {s : κ → ℂ} {z : ι → ℂ} {trim : Bool} {d : ℕ} {H H' : RateThreshold m} {K : ℝ}

/-- The domains and bound of the supplied step transport to the common
input with the same current and next marks. -/
theorem StepPaidAt.of_matched_point {a : κ} {i : ι} {t : TransitionRequest m}
    (paid : StepPaidAt T src srcNext log V trim d H K a t (s a))
    (input : (T.test a).input (s a) = (A.test i).input (z i))
    (mark : src a t.sign t.band = dst i t.sign t.band)
    (scale : (((T.test a).geometry.determination t.sign t.band).scale t.band (s a)).re =
      (((A.test i).geometry.determination t.sign t.band).scale t.band (z i)).re)
    (placed : ClearPoint (T.test a) t.sign t.band (s a) ∧
      ((T.test a).geometry.room t.sign t.band).good (s a).re < signedHeight t.sign (s a) ∧
      ForwardTarget T H a (s a)) :
    StepPaidAt A dst (fun _ => srcNext a) log V trim d H' K i t (z i) := by
  intro _ _ _
  obtain ⟨cut, small, step⟩ := paid placed.1 placed.2.1 placed.2.2
  rw [input, mark, scale] at step
  exact ⟨cut, small, step⟩

#print axioms StepPaidAt.of_matched_point

end Hilbert16.CleanRoom.Series
