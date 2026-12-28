import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.EnteringFrameTrial
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TrialPlaces
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # The real and complex inputs of a rejoined graph trial

Matching the ordinary value at the real column matches the whole
real graph input, including its free coordinates. This pays the old
list's sweeps without changing the exact complex input of the sheet.
Source: `03-separation.tex:149–172`;
`04-calculus.tex:101–127,795–855,1077–1086`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {C : PacketCore Tag F (n + q) (Fin.append b u)} {R : PacketRequest m n k b}
  {W : PacketRequest m (n + q) k (Fin.append b u)}
  {ι : Type} {A : ControlledPacketTests F b R ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace (n + q))}
  {order : ℕ} {X : FrameTrials C near order A}

theorem FrameServing.rejoined_real_input (S : FrameServing C mark power W X) (D : RejoinedTrialData S.actual)
    {branch : Space (n + k) → Space q} (i : ι) (t : ℝ)
    (matched : X.tests.reference i t = compositeOldReference (A.test i) branch t) :
    packetRealSourcePath (D.family.test i) t =
      realOrdinaryGraphInput (packetRealSourcePath (A.test i) t) (branch (packetRealSourcePath (A.test i) t)) := by
  have eq : packetRealSourcePath (D.family.test i) t = freePathInput (A.test i).path (X.tests.reference i) t := by
    change Fin.append ((S.actual.test i).ordinary.real_reference t)
      (fun j => (Complex.exp ((S.actual.test i).path.freeLog t j)).re) =
        Fin.append (X.tests.reference i t) (fun j => (Complex.exp ((A.test i).path.freeLog t j)).re)
    rw [S.free_log, S.ordinary, X.tests.test_reference]
  rw [eq]
  change Fin.append (X.tests.reference i t) _ = _
  rw [matched]
  exact freePathInput_composite (A.test i) branch t

theorem FrameServing.rejoined_background_at_column
    (S : FrameServing C mark power W X) (D : RejoinedTrialData S.actual) {branch : Space (n + k) → Space q} (i : ι) (t : ℝ)
    (past : (D.geometry i).commonStart < t)
    (matched : X.tests.reference i t = compositeOldReference (A.test i) branch t)
    (reference : (A.test i).path.referenceBackground t = C.realBackgroundFunction
      (realOrdinaryGraphInput (packetRealSourcePath (A.test i) t) (branch (packetRealSourcePath (A.test i) t)))) :
    (S.actual.test i).path.referenceBackground t = (A.test i).path.referenceBackground t := by
  have cut : (S.actual.test i).workingAnchor - W.backstep < t :=
    (sub_le_sub_right (D.later i) W.backstep).trans_lt ((D.start i).symm.trans_lt past)
  have old := (S.references i t cut).2
  change _ = C.realBackgroundFunction (packetRealSourcePath (D.family.test i) t) at old
  rw [S.rejoined_real_input D i t matched] at old
  exact old.trans reference.symm

theorem FrameServing.rejoined_input_point (S : FrameServing C mark power W X) (D : RejoinedTrialData S.actual) (i : ι) :
    (D.family.test i).input (X.point i) = X.input i := S.input_point i

#print axioms FrameServing.rejoined_real_input
#print axioms FrameServing.rejoined_background_at_column
#print axioms FrameServing.rejoined_input_point

end Hilbert16.CleanRoom
