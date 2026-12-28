import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-!
# The independent inputs of the Taylor lift

Pass to an ambient and a center history on the same augmented flag.
Projection to the center is a literal ordinary restriction in each
history. Calibration uses the desired physical point with the records
of the corrected center hit, before any inverse correction.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}

/-- Adjoin the physical zero to the old lower inputs. -/
def SectionOf (X Y : Endpoint source) : Prop :=
  X.n = Y.n + 1 ∧ X.k = Y.k ∧ X.d = Y.d ∧ X.Earlier Y ∧
  Y.instructions = X.instructions ++ [.restrict Y.n]

/-- A specified thickness or promotion with its actual first
coordinate replacement. The unit of a thickness is calculated before
the fresh variable is inserted. Source: `05-elimination.tex:233–241,345–352`. -/
inductive Transverse (m k e : ℕ) where
  | thickness {d n : ℕ} (b : Space n) (u : Space 1) (floor : ThicknessFloor d n m k)
  | promotion {n : ℕ} (d : ℕ) (b : Space n) (p : Promotion n m k) (ξ : Fin e)

namespace Transverse

def change : Transverse m k e → Change m k
  | .thickness b u floor => .thickness b u floor
  | .promotion d b p _ => .promotion d b p none

def power : Transverse m k e → ℕ
  | .thickness _ _ floor => floor.power
  | .promotion .. => 1

def promoted : Transverse m k e → ℕ
  | .thickness .. => 0
  | .promotion .. => 1

def fresh : Transverse m k e → ℕ
  | .thickness .. => 1
  | .promotion .. => 0

def matchesWidth (I : Endpoint source) (w : StageWidth I) :
    Transverse I.m I.k e → Prop
  | .thickness (d := d) (n := n) b _ floor => d = I.d + 1 ∧ n + 1 = I.n ∧
      HEq I.b (Fin.append b (0 : Space 1)) ∧ HEq w floor.width
  | .promotion (n := n) d b p _ => d = I.d + 1 ∧ n + 1 = I.n ∧
      HEq I.b (Fin.append b (0 : Space 1)) ∧ HEq w (p.width (d := d))

end Transverse

/-- One prescribed ambient width over the actual zero section of
the augmented chart. The clock aligns the projected center and the
ambient points at which the hit is to be corrected.
Source: `05-elimination.tex:233–252,254–262,383–400`. -/
structure LiftRequest (X I : Endpoint source) {Y J D : Endpoint source}
    {C : Segment Y J D} (L : Layout C e r) where
  center : SectionOf X Y
  augmented : SectionOf I J
  retention : Retention X I
  clock : ℕ → ℕ
  starts : retention.Starts clock
  aligned : ∀ a, clock (I.indexAt J augmented.2.2.2.1 (J.indexAt D C.earlier a)) =
    X.indexAt Y center.2.2.2.1 (C.index a)
  lower_inputs : ∀ i : Fin Y.n,
    (retention.ordinary (Fin.cast center.1.symm i.castSucc)).val =
      (C.retention.ordinary i).val
  transverse_input : (retention.ordinary (Fin.cast center.1.symm (Fin.last Y.n))).val = J.n
  free_inputs : ∀ j, (retention.free (Fin.cast center.2.1.symm j)).val =
    (C.retention.free j).val
  /-- The literal sections identify the old scalar names on both charts. -/
  lower_slots : ∀ i : Fin (Y.d+1),
    (retention.slot (Fin.cast (congrArg Nat.succ center.2.2.1.symm) i)).val = (C.retention.slot i).val
  mode : Transverse I.m I.k e
  width : StageWidth I
  prescribed : mode.matchesWidth I width
  regular : width.Regular I
  unit_moderate : width.moderateUnit I
  promotion_slot : ∀ (l d : ℕ) (b : Space l) (p : Promotion l I.m I.k) (ξ : Fin e),
    mode = .promotion d b p ξ →
    HEq (L.exogenous ξ) p.residual.index
  sensitivity : ∀ (l d : ℕ) (b : Space l) (p : Promotion l I.m I.k) (ξ : Fin e),
    mode = .promotion d b p ξ →
    ∃ a z, HEq a p.directSlot ∧ HEq z (Fin.castAdd I.k (Fin.last l)) ∧
      ResidualChain p retention I width a True ∧ LogSensitivity I width a z 1

namespace LiftRequest

variable {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

def centerIndex (a : ℕ) := I.indexAt J R.augmented.2.2.2.1 a

def referenceIndex (a : ℕ) := R.centerIndex (J.indexAt D C.earlier a)

def base (a : ℕ) : ℝ := R.width.current I (I.anchors.point a)

def scale (a : ℕ) : ℝ := R.base a ^ R.mode.power

def centerScale (a : ℕ) : ℝ := R.scale (R.centerIndex a)

def physicalWidth (a : ℕ) : ℝ :=
  I.anchors.point a (Fin.castAdd I.k (Fin.cast R.augmented.1.symm (Fin.last J.n)))

/-- The corrected hit of the center, read on the start of the center
calculation: the final anchors carried back by the actual center input
map. It agrees with the start anchors in the retained coordinates and
may differ from them in the records and exogenous inputs.
Source: `05-elimination.tex:425–432,503–506,1009–1010`. -/
def hit (_R : LiftRequest X I L) (a : ℕ) : Space (J.n + J.k) :=
  J.inputAt D C.earlier (D.anchors.point a)

/-- Evaluate the reference width on the zero section of the ambient
chart with the actual records of the selected center. The transverse
power belongs to the prescribed replacement.
Source: `05-elimination.tex:178–182,233–252,389–400,508–526,1009–1012`. -/
def referenceWidth (t : ℕ) : ℝ :=
  R.width.current I (I.inputAt J R.augmented.2.2.2.1 (R.hit t))

def referenceTransverse (t : ℕ) : ℝ := referenceWidth R t ^ R.mode.power

/-- Write a reading at the indices selected by a clock. Only indices
in its image are used in estimates. -/
def onClock (clock : ℕ → ℕ) (read : ℕ → ℝ) (i : ℕ) : ℝ := by
  classical
  exact if h : ∃ t, clock t = i then read (Classical.choose h) else 0

def ambientReferenceWidth : ℕ → ℝ :=
  onClock R.referenceIndex (referenceWidth R)

def ambientReferenceTransverse : ℕ → ℝ :=
  onClock R.referenceIndex (referenceTransverse R)

def centerClockWidth : ℕ → ℝ :=
  onClock (J.indexAt D C.earlier) (referenceWidth R)

/-- The corrected hit on the ambient chart. Each center slot carries the
value of the hit, and the physical slot carries the physical coordinate
of the reference anchor. -/
def ambientHit (a : ℕ) : Space (I.n + I.k) :=
  Fin.append
    (fun j : Fin I.n => Fin.lastCases (R.physicalWidth (R.referenceIndex a))
      (fun i : Fin J.n => R.hit a (Fin.castAdd J.k i)) (Fin.cast R.augmented.1 j))
    (fun l : Fin I.k => R.hit a (Fin.natAdd J.n (Fin.cast R.augmented.2.1 l)))

/-- The prescribed width at the desired physical point with the records
of the corrected center hit, to the power of the request.
Source: `05-elimination.tex:389–393,839–841,1009–1010`. -/
def hitScale (t : ℕ) : ℝ := R.width.current I (R.ambientHit t) ^ R.mode.power

/-- The ratio and the promoted value are formed at the desired physical
point with the records of the corrected center hit, not at an
imprecisely displaced center. Source: `05-elimination.tex:389–400,839–841`. -/
def Calibrated : Prop :=
  match R.mode with
  | .thickness _ u _ =>
      Tendsto (fun t => R.physicalWidth (R.referenceIndex t) / R.hitScale t) atTop (𝓝 (u 0))
  | .promotion _ _ p _ =>
      Tendsto (fun t => R.physicalWidth (R.referenceIndex t) / R.hitScale t) atTop
        (𝓝 (lateralSign p.sign))

/-- The calibration error is measured in the width at the physical hit. A
thickness ratio is formed at the hit, so it holds exactly. A promoted
residual is chosen at the reference records of a pending center, which
reach the hit only to the requested record accuracy.
Source: `05-elimination.tex:245–251,389–400,847–861,1009–1012`. -/
def CalibratedAt (accuracy : ℕ) : Prop :=
  match R.mode with
  | .thickness .. => True
  | .promotion _ _ p _ =>
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop,
        |R.physicalWidth (R.referenceIndex t) - lateralSign p.sign * R.hitScale t| ≤
          K * R.hitScale t ^ accuracy

/-- For promotion, only the derivative along the designated residual
is required. It holds the lower physical inputs fixed. The thickness
case has no such premise. The precision indexes the chosen
member of the center family.
Source: `05-elimination.tex:245–249,334–381,847–857`. -/
def SchurAt (powers : Powers) (order precision : ℕ) : Prop :=
  match R.mode with
  | .thickness .. => True
  | .promotion _ _ _ ξ =>
      ∃ c c' K : ℝ, 0 < c ∧ 0 < c' ∧ 0 < K ∧
      ∀ᶠ a in atTop,
        let ρ := R.referenceTransverse a
        let z := L.anchor a
        let image := c' * ρ ^ powers.image
        ∃ g : PowerInverse (L.square a) z ρ (c * ρ ^ powers.inverseSource)
            image K order powers.inverseJacobian powers.inverseDerivative K,
          ∀ y ∈ Metric.ball (L.square a z) image,
            ‖L.inverseRecords a g.inverse y (Pi.single ξ 1)‖ ≤ K * ρ ^ precision

end LiftRequest

end Hilbert16.CleanRoom
