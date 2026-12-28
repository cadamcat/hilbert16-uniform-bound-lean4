import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringRejoinReady
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.GoodPhase
/-! # Preparing rejoined trials at prescribed cuts

The geometry of a controlled family supplies one numerical preparation
for all its rejoined collars. It can be read at a column before each
chosen cut, so that the resulting family is available at later targets.
Source: `03-separation.tex:91–124,149–172`; `04-calculus.tex:46–77,101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Fix the rejoin preparation before choosing its cuts. Each cut can
then be placed anywhere strictly after the ready preparation column. -/
theorem exists_prepared_rejoined_trials (A : ControlledPacketTests F b R ι) (angular : A.InAngularRooms)
    (rates : CommonFar A A.threshold) (p : Fin m) {ε : ℝ} (ε0 : 0 < ε)
    (angleSmall : ∀ i, 4 * ε ≤ (A.test i).geometry.epsilon p) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∃ U : ℝ,
      ∀ s S : ι → ℝ, (∀ i, (A.test i).geometry.commonStart < s i ∧ U ≤ s i ∧ gate.Ready (A.test i).path (s i)) →
      (∀ i, s i < S i) → ∃ D : RejoinedTrialData A, D.family.InAngularRooms ∧
        ∀ i, (D.geometry i).commonStart = S i ∧ (D.geometry i).epsilon p = ε ∧
          ∀ sign u, S i < u →
            ((D.geometry i).room sign p).collarWidth u = ε / (4 * ((A.test i).path.rate p u) ^ 2) := by
  obtain ⟨gate, common, U, ready⟩ := controlledFamily_rejoin_ready A angular rates p ε0
  refine ⟨gate, common, U, fun s S paid cut => ?_⟩
  have payAt (i : ι) (t : ℝ) (past : s i < t) :=
    ready i (s i) (paid i).1 (paid i).2.1 (paid i).2.2 t past.le
  exact exists_rejoined_trials_at_cuts A angular p ε0 angleSmall s S (fun i => (paid i).1.le) cut
    (fun i u hu => (payAt i u hu).1) (fun i u hu => (payAt i u hu).2.1)
    (fun i sign u hu => (payAt i u hu).2.2.1 sign) (fun i sign u hu => (payAt i u hu).2.2.2 sign)

#print axioms exists_prepared_rejoined_trials

end Hilbert16.CleanRoom
