import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.CalibratedError
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftOpeningTracking
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
/-! # The transverse equation during chronological replay

The first ordinary coordinate is the independent thickness parameter.
Transport the actual equation on the full real domain through each
substitution that leaves this coordinate unchanged, keeping its
selected values on the same clock.
Source: `05-elimination.tex:254–262,319–332,345–352,389–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D W Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier W} {time : ℕ → ℕ} {j : Fin W.n} {u : ℝ}

def ThicknessEquation (R : LiftRequest X I L) (h : I.Earlier W) (u : ℝ)
    (time : ℕ → ℕ) (j : Fin W.n) : Prop :=
  j.val = 0 ∧
  (∀ᶠ i in atTop, W.anchors.point i (Fin.castAdd W.k j) = R.openingParameter u (time i)) ∧
  ∀ x ∈ W.field.core.realDomain,
    I.inputAt W h x (Fin.castAdd I.k (Fin.cast R.augmented.1.symm (Fin.last J.n))) =
      R.width.current I (I.inputAt W h x) ^ R.mode.power * x (Fin.castAdd W.k j)

theorem ThicknessEquation.extend (eq : R.ThicknessEquation h u time j) (tail : W.Earlier Z)
    {l : Fin Z.n} (same : j.val = l.val)
    (read : ∀ x, W.inputAt Z tail x (Fin.castAdd W.k j) = x (Fin.castAdd Z.k l))
    (sample : ∀ᶠ i in atTop, Z.anchors.point i (Fin.castAdd Z.k l) =
      W.anchors.point (W.indexAt Z tail i) (Fin.castAdd W.k j)) :
    R.ThicknessEquation (h.trans tail) u (time ∘ W.indexAt Z tail) l := by
  refine ⟨same.symm.trans eq.1, ?_, ?_⟩
  · filter_upwards [sample, (Endpoint.indexAt_strictMono tail).tendsto_atTop.eventually eq.2.1]
      with i hi hp
    exact hi.trans hp
  · intro x hx
    rw [Endpoint.inputAt_trans h tail, Function.comp_apply, eq.2.2 _ (tail.inside x hx), read]

theorem ThicknessEquation.extend_kept (eq : R.ThicknessEquation h u time j) (tail : W.Earlier Z)
    (kept : W.AnchorsKept Z tail) {l : Fin Z.n} (same : j.val = l.val)
    (read : ∀ x, W.inputAt Z tail x (Fin.castAdd W.k j) = x (Fin.castAdd Z.k l)) :
    R.ThicknessEquation (h.trans tail) u (time ∘ W.indexAt Z tail) l := by
  refine eq.extend tail same read ?_
  filter_upwards [kept] with i hi
  rw [← hi, read]

theorem ThicknessEquation.at_anchors (eq : R.ThicknessEquation h u time j)
    (cal : R.Calibrated) :
    ∀ᶠ i in atTop,
      I.inputAt W h (W.anchors.point i)
          (Fin.castAdd I.k (Fin.cast R.augmented.1.symm (Fin.last J.n))) =
        R.width.current I (I.inputAt W h (W.anchors.point i)) ^ R.mode.power *
          R.calibratedParameter (time i) := by
  filter_upwards [eq.2.1] with i hi
  rw [eq.2.2 _ (W.anchors.admissible i), hi, R.openingParameter_eq cal]

#print axioms ThicknessEquation.extend
#print axioms ThicknessEquation.extend_kept
#print axioms ThicknessEquation.at_anchors

end Hilbert16.CleanRoom.LiftRequest
