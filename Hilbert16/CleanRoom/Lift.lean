import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TubeComparison
/-!
# Taylor lift at current backgrounds and common domains

Compare each chronological position on its independent arguments.
Only a sufficiently precise calibrated comparison is used for exact
correction. The common-domain assertion fixes the powers before the
accuracy of the family member and its new Taylor comparison.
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
  {C : Segment Y J D} {L : Layout C e r}

namespace LiftRequest

variable (R : LiftRequest X I L)

/-- Reference scale at the center, with the old free coordinates
and records kept fixed. Source: `05-elimination.tex:295–308,389–399`. -/
def centerWidth (a : ℕ) : ℝ :=
  let j := Fin.castAdd I.k (Fin.cast R.augmented.1.symm (Fin.last J.n))
  R.width.current I (Function.update (I.anchors.point a) j 0)

def transverseScale (a : ℕ) : ℝ := R.centerWidth a ^ R.mode.power

def lowerScale (a : ℕ) := R.transverseScale (R.centerIndex a)

/-- A current monomial divisor of the chart and its inverse are
tested at the transported center hit. The bounds on the record map
use the transverse width at the same hit. Source: `05-elimination.tex:69–82,233–239,283–293`. -/
def Moderate (powers : Powers) (order : ℕ) : Prop :=
  L.Regular ∧
  L.Bounds R.referenceTransverse (max order 2 + 1) powers none ∧
  (∀ γ ∈ Factors.inventory J.F J.instructions C.changes,
    Factors.moderate γ (fun t => J.field.scale (R.hit t)) R.referenceTransverse)

/-- The selected promotion residual is the sole exogenous slot
that becomes a record. A thickness keeps every exogenous input.
Source: `05-elimination.tex:84–98,233–249,345–381`. -/
def consumed (j : Fin e) : Prop :=
  match R.mode with
  | .thickness .. => False
  | .promotion _ _ _ ξ => j = ξ

/-- Identify a center slot with its original ambient slot. -/
def ambientSlot (i : Fin (J.n + J.k)) : Fin (I.n + I.k) :=
  Fin.addCases
    (fun j => Fin.castAdd I.k (Fin.cast R.augmented.1.symm j.castSucc))
    (fun j => Fin.natAdd I.n (Fin.cast R.augmented.2.1.symm j)) i

/-- The correspondence of the lower records and exogenous inputs
uses their retained slots. In the promotion case the additional record
is precisely the specified replacement coordinate.
Source: `05-elimination.tex:84–98,233–249,334–381`. -/
def keepsAt {e' r' : ℕ} {V : Segment X I E} (M : Layout V e' r') (time : ℕ → ℕ) : Prop :=
  e = e' + R.mode.promoted ∧ r' = r + R.mode.promoted ∧
  ∃ (keep : Fin r ↪ Fin r') (remaining : Fin e' ↪ Fin e),
    StrictMono time ∧ R.placed M remaining R.consumed ∧
    (∀ i, M.records (keep i) = R.ambientSlot (L.records i)) ∧
    (∀ i, M.exogenous i = R.ambientSlot (L.exogenous (remaining i))) ∧
    (∀ i, i ∈ range remaining ↔ ¬ R.consumed i) ∧
    (∀ i, R.consumed i → ∃ j, j ∉ range keep ∧
      M.records j = R.ambientSlot (L.exogenous i)) ∧
    ∀ a, I.indexAt E V.earlier a = R.referenceIndex (time a)

def keeps {e' r' : ℕ} {V : Segment X I E} (M : Layout V e' r') : Prop :=
  ∃ time, R.keepsAt M time

/-- Choose the new input at the desired physical point with the
reference records of the corrected center hit. A promotion uses the
residual of the hit, and a thickness divides by the width there.
Source: `05-elimination.tex:389–400,943–950,1009–1010`. -/
def calibratedParameter (t : ℕ) : ℝ :=
  match R.mode with
  | .thickness .. => R.physicalWidth (R.referenceIndex t) / R.hitScale t
  | .promotion _ _ _ ξ => R.hit t (L.exogenous ξ)

def approximate {e' r' : ℕ} {V : Segment X I E} (M : Layout V e' r')
    (time : ℕ → ℕ) (a : ℕ) : Space (X.n + e') :=
  R.withParameter (sourceBlock (L.anchor (time a))) (R.calibratedParameter (time a))
    (fun i => R.ambientHit (time a) (M.exogenous i))

/-- The correction takes place in the preassigned inverse
neighborhoods. The center projection is read on the actual
independent coordinates of the corrected hit. All constants
in the radii can be decreased after the request, since the
accuracy can absorb a further fixed power.
Source: `05-elimination.tex:184–200,383–400,761–766,847–864,943–950`. -/
def Corrected {e' r' : ℕ} {V : Segment X I E} (M : Layout V e' r')
    (ρ : ℕ → ℝ) (old new : Powers) (precision : ℕ) : Prop :=
  M.Regular ∧
  ∃ (time : ℕ → ℕ) (p : CommonInputs D E R.mode.fresh) (K : ℝ),
    R.keepsAt M time ∧ p.retains ∧ 0 < K ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ a in atTop,
      let t := time a
      let j := R.referenceIndex t
      let w := ρ j
      let q := M.anchor a
      let q₀ := R.approximate M time a
      let projected := p.project (E.anchors.point a)
      let x : Space (Y.n + e) := fun i => projected (L.perm (Fin.castAdd Y.k i))
      let records := fun i => R.ambientHit t (M.records i)
      let err := ‖M.square a q₀ - M.square a q‖
      0 < w ∧ q₀ ∈ M.domain a ∧ x ∈ L.domain t ∧ projected = L.assemble t x ∧
      unknownBlock (a := X.n) q = unknownBlock (a := X.n) q₀ ∧
      dist q₀ q < c * w ^ new.inverseSource ∧
      err < c * w ^ new.image ∧
      dist x (L.anchor t) < c * w ^ old.inverseSource ∧
      dist (L.square t x) (L.square t (L.anchor t)) < c * w ^ old.image ∧
      err ≤ K * w ^ precision ∧
      ‖q - q₀‖ ≤ K * (w ^ new.inverseJacobian)⁻¹ * err ∧
      ‖q - q₀‖ ≤ K * w ^ precision ∧
      ‖x - L.anchor t‖ ≤ K * w ^ precision ∧
      ‖M.output a q₀ - records‖ ≤ K * w ^ precision ∧
      ‖M.output a q - M.output a q₀‖ ≤ K * w ^ precision ∧
      ‖M.output a q - records‖ ≤ K * w ^ precision

/-- Take the calibration accuracy at the hit beyond the fixed losses
of the source, image, inverse and record derivative estimates. The
records and exogenous inputs are read at the corrected center hit
itself. The lift may take its Taylor depth larger than the requested
order. Source: `05-elimination.tex:245–251,383–400,847–864,943–950,1009–1010`. -/
def correction {e' r' : ℕ} {V : Segment X I E} (M : Layout V e' r')
    (ρ : ℕ → ℝ) (old new : Powers) (threshold accuracy : ℕ) : Prop :=
  R.Calibrated →
    (R.CalibratedAt threshold → M.Regular) ∧
    ∀ k ≤ accuracy, R.CalibratedAt (threshold + k) → R.Corrected M ρ old new k

/-- At every old solve the differentiated comparison is made on
the trial tube about its old root, with the old unknown independent.
Source: `05-elimination.tex:319–332,425–435,528–573`. -/
def Tubes (V : Segment X I E) (ρ : ℕ → ℝ) (N trial : ℕ → ℕ)
    (order accuracy : ℕ) : Prop :=
  ∀ i < C.changes.length, ∀ c, C.changes[i]? = some c → c.shape.isSome →
    ∀ (l q d : ℕ) (b : Space l) (v : Space q) (idx : Fin q → Fin (d + 1)),
      D.instructions[C.boundary (i + 1) - 1]? = some (.solve b v idx) →
      let a := C.structuralIndex i
      ∃ j < V.changes.length, V.structuralIndex j + C.shape.length = a + V.shape.length ∧
        (∃ h, V.changes[j]? = some h ∧ h.shape.isSome) ∧
        ∃ (l' d' : ℕ) (b' : Space l') (idx' : Fin q → Fin (d'+1)),
          E.instructions[V.boundary (j + 1) - 1]? = some (.solve b' v idx') ∧
          R.graphTube V (D.atStep (C.boundary (i + 1) - 1)) (C.stage (i + 1))
            (E.atStep (V.boundary (j + 1) - 1)) (V.stage (j + 1))
            ρ (N (a + 1)) (trial a) order accuracy l l' idx idx'

/-- The comparison has an exact correction when calibration is
performed at the desired physical point with the records of the
corrected center hit, accurately enough. Conditioning for a promotion uses just the lower
inverse estimate in the specified residual. The output is required to
be moderate only after calibration, since its ratio is formed at the
calibrated center.
Source: `05-elimination.tex:245–252,334–400`. -/
def Lifted {centers : ℕ → Endpoint source} {blocks : ∀ a, Segment Y J (centers a)}
    {layouts : ∀ a, Layout (blocks a) e r} (family : ∀ a, LiftRequest X I (layouts a))
    (a : ℕ) (powers : Powers) (N trial : ℕ → ℕ) (order accuracy threshold : ℕ)
    (E : Endpoint source) : Prop :=
  let R := family a
  ∃ (V : Segment X I E) (e' r' : ℕ) (M : Layout V e' r'),
    R.keeps M ∧ R.Comparisons V R.ambientReferenceTransverse N trial order accuracy ∧
    R.Tubes V R.ambientReferenceTransverse N trial order accuracy ∧
    R.argumentComparisons V R.ambientReferenceTransverse N order accuracy ∧
    (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
    (R.Calibrated → moderateOutput V R.ambientReferenceTransverse) ∧
    R.lowerRecords M R.ambientReferenceTransverse
      (N (blocks a).shape.length) (trial (blocks a).shape.length) accuracy ∧
    (R.mode.fresh = 1 ∨ (threshold ≤ a ∧
      ∀ t, (family t).SchurAt powers (max order 2 + 1) t) →
      ∃ profile : PrefixData I,
        PrefixInvariant V profile R.ambientReferenceTransverse order ∧
        M.Bounds (R.ambientReferenceTransverse ∘ I.indexAt E V.earlier) order
          (profile.powers profile.shape.length) none ∧
        R.correction M R.ambientReferenceTransverse powers
          (profile.powers profile.shape.length) threshold accuracy)

end LiftRequest

namespace Packages

/-- Taylor replay of one finite center calculation. The prescription
is the first new change and every old equation is replayed with its
unknown independent. For a promotion the inverse conclusion uses the
logarithmic Schur hypothesis at arbitrary prescribed center accuracy.
The threshold for using a member is chosen before the family.
An individual center with these bounds gives the constant family.
For a thickness every member is conditioned. Calibration uses the
records of the corrected center hit before imposing the exact hit.
Source: `05-elimination.tex:233–252,254–332,334–400`. -/
def EliminationLift (origin : RootCertificate P A) : Prop :=
  let source := origin.prepared
  ∀ (order : ℕ) (powers : Powers),
    ∃ threshold : ℕ, ∀ {X I Y J : Endpoint source} {e r : ℕ}
      (D : ℕ → Endpoint source) (C : ∀ a, Segment Y J (D a))
      (L : ∀ a, Layout (C a) e r) (R : ∀ a, LiftRequest X I (L a)),
      (∀ a, (R a).mode = (R 0).mode) →
      (∀ a, (R a).width = (R 0).width) →
      (∀ a, (R a).Moderate powers order) →
      ∀ a accuracy : ℕ, ∃ N trial : ℕ → ℕ,
        Reached source (LiftRequest.Lifted R a powers N trial order accuracy threshold)

/-- Common domains for a fixed center family and one fixed
transverse thickness. All estimates use the base width at the
corrected center. The reference flag, width and order precede
the lifted structural profile. The comparison powers are chosen
before both the member and the requested comparison accuracy.
Source: `05-elimination.tex:403–435,437–493,495–588`. -/
def EliminationCommonDomain (origin : RootCertificate P A) : Prop :=
  let source := origin.prepared
  ∀ (X I Y J : Endpoint source) (e r order : ℕ)
    (centers : ℕ → Endpoint source) (C : ∀ a, Segment Y J (centers a))
    (L : ∀ a, Layout (C a) e r) (R : ∀ a, LiftRequest X I (L a))
    (fixed : PrefixData J)
    (_thickness : (R 0).mode.fresh = 1)
    (_mode : ∀ a, (R a).mode = (R 0).mode)
    (_width : ∀ a, (R a).width = (R 0).width)
    (_placement : ∀ a, (R a).retention = (R 0).retention ∧
      (R a).clock = (R 0).clock ∧ (C a).retention = (C 0).retention ∧
      (C a).clock = (C 0).clock)
    (_center : ∀ a, (L a).Regular ∧
      (L a).Controlled fixed (R a).centerClockWidth (max order 2 + 1) none),
    ∃ (profile : PrefixData I) (N trial : ℕ → ℕ) (threshold : ℕ),
      ∀ a accuracy : ℕ, Reached source fun E =>
        ∃ (V : Segment X I E) (M : Layout V e r),
          (R a).keeps M ∧
          (R a).Comparisons V (R a).ambientReferenceWidth N trial order accuracy ∧
          (R a).Tubes V (R a).ambientReferenceWidth N trial order accuracy ∧
          (R a).argumentComparisons V (R a).ambientReferenceWidth N order accuracy ∧
          (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
          ((R a).Calibrated → LiftRequest.moderateOutput V (R a).ambientReferenceWidth) ∧
          (R a).lowerRecords M (R a).ambientReferenceWidth
            (N (C a).shape.length) (trial (C a).shape.length) accuracy ∧
          PrefixInvariant V profile (R a).ambientReferenceWidth order ∧
          M.Bounds ((R a).ambientReferenceWidth ∘ I.indexAt E V.earlier) order
            (profile.powers profile.shape.length) none ∧
          (R a).correction M (R a).ambientReferenceWidth (fixed.powers fixed.shape.length)
            (profile.powers profile.shape.length) threshold accuracy

#print axioms EliminationLift
#print axioms EliminationCommonDomain

end Packages

end Hilbert16.CleanRoom
