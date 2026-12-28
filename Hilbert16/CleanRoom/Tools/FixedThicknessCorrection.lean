import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CalibrationControl
import Hilbert16.CleanRoom.Tools.FixedCenterFamily
/-! # The common corrected thickness family

For the fixed lower family and prescribed transverse change, obtain
all domain powers and the lifted profile before any record accuracy.
A thickness is calibrated exactly at each corrected reference hit;
only the chosen lower member and replay precision increase afterward.
Source: `05-elimination.tex:891–909,931–950`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}

/-- The selected thickness is calibrated at every finite accuracy. -/
theorem calibratedAt_of_fresh (R : LiftRequest X I L) (thick : R.mode.fresh = 1) (accuracy : ℕ) :
    R.CalibratedAt accuracy := by
  cases mode : R.mode with
  | thickness b u f => exact CalibrationHit.thickness_calibratedAt R b u f mode accuracy
  | promotion d b f ξ => rw [mode] at thick; cases thick

/-- The correction receipts for a prescribed thickness and one actual
lower member. The higher replay precision pays the final accuracy. -/
def FixedThicknessMember (R : LiftRequest X I L) (V : Segment X I E) (M : Layout V e r)
    (fixed : PrefixData J) (profile : PrefixData I) (N trial : ℕ → ℕ)
    (order precision accuracy : ℕ) : Prop :=
  R.keeps M ∧ R.Corrected M R.ambientReferenceWidth (fixed.powers fixed.shape.length)
    (profile.powers profile.shape.length) accuracy ∧
  moderateOutput V R.ambientReferenceWidth ∧ PrefixInvariant V profile R.ambientReferenceWidth order ∧
  M.Bounds (R.ambientReferenceWidth ∘ I.indexAt E V.earlier) order
    (profile.powers profile.shape.length) none ∧
  R.lowerRecords M R.ambientReferenceWidth (N C.shape.length) (trial C.shape.length) precision ∧
  R.Comparisons V R.ambientReferenceWidth N trial order precision ∧
  R.Tubes V R.ambientReferenceWidth N trial order precision ∧
  R.argumentComparisons V R.ambientReferenceWidth N order precision ∧
  (∀ i c, V.changes[i]? = some c → V.validChange i c)

/-- The selected thickness data used for the measured member on its final product.
The independent trial and operand comparisons govern the chronological
construction, while the final product uses the completed profile and the
last physical comparison. -/
def FixedThicknessSelection (R : LiftRequest X I L) (V : Segment X I E) (M : Layout V e r)
    (fixed : PrefixData J) (profile : PrefixData I) (N : ℕ → ℕ)
    (order precision accuracy : ℕ) : Prop :=
  R.keeps M ∧ R.Corrected M R.ambientReferenceWidth (fixed.powers fixed.shape.length)
    (profile.powers profile.shape.length) accuracy ∧
  moderateOutput V R.ambientReferenceWidth ∧ PrefixInvariant V profile R.ambientReferenceWidth order ∧
  M.Bounds (V.hitScale R.ambientReferenceWidth) order (profile.powers profile.shape.length) none ∧
  R.Chronological V ∧ R.compareAt V D E R.ambientReferenceWidth (N C.shape.length) order precision ∧
  (∀ i c, V.changes[i]? = some c → V.validChange i c)

/-- A fully compared corrected member supplies its final selection. -/
theorem FixedThicknessMember.selection {R : LiftRequest X I L} {V : Segment X I E} {M : Layout V e r}
    {fixed : PrefixData J} {profile : PrefixData I} {N trial : ℕ → ℕ} {order precision accuracy : ℕ}
    (member : FixedThicknessMember R V M fixed profile N trial order precision accuracy) :
    FixedThicknessSelection R V M fixed profile N order precision accuracy := by
  obtain ⟨keep,correct,moderate,invariant,bounds,_,compare,_,_,valid⟩ := member
  exact ⟨keep,correct,moderate,invariant,bounds,compare.1,compare.2.1,valid⟩

/-- The uniform common-domain package yields a single prescribed
profile for the corrected family. Its lower record precision and
replay precision can dominate any requested finite losses. -/
theorem fixed_thickness_correction_family (common : Packages.EliminationCommonDomain origin)
    {X I Y J : Endpoint origin.prepared}
    (D : ℕ → Endpoint origin.prepared) (C : ∀ a, Segment Y J (D a))
    (L : ∀ a, Layout (C a) e r) (R : ∀ a, LiftRequest X I (L a))
    (order : ℕ) (fixed : PrefixData J) (thick : (R 0).mode.fresh = 1)
    (mode : ∀ a, (R a).mode = (R 0).mode) (width : ∀ a, (R a).width = (R 0).width)
    (placement : ∀ a, (R a).retention = (R 0).retention ∧ (R a).clock = (R 0).clock ∧
      (C a).retention = (C 0).retention ∧ (C a).clock = (C 0).clock)
    (lower : ∀ a, (L a).Regular ∧ (L a).Controlled fixed (R a).centerClockWidth (max order 2 + 1) none)
    (calibrated : ∀ a, (R a).Calibrated) :
    ∃ (profile : PrefixData I) (N trial : ℕ → ℕ) (threshold : ℕ),
      ∀ a precision accuracy : ℕ, accuracy ≤ precision →
        Reached origin.prepared fun E => ∃ (V : Segment X I E) (M : Layout V e r),
          FixedThicknessMember (R a) V M fixed profile N trial order precision accuracy := by
  obtain ⟨profile,N,trial,threshold,produce⟩ := common X I Y J e r order D C L R fixed thick mode width placement lower
  refine ⟨profile,N,trial,threshold,fun a precision accuracy le => ?_⟩
  apply Reached.elim (produce a precision)
  intro E hE
  obtain ⟨V,M,keeps,compare,tubes,args,valid,moderate,records,invariant,bounds,correction⟩ := hE
  have fresh : (R a).mode.fresh = 1 := by rw [mode a]; exact thick
  have corrected := (correction (calibrated a)).2 accuracy le ((R a).calibratedAt_of_fresh fresh (threshold+accuracy))
  exact E.reached _ ⟨V,M,keeps,corrected,moderate (calibrated a),invariant,bounds,records,compare,tubes,args,valid⟩

#print axioms calibratedAt_of_fresh
#print axioms FixedThicknessMember.selection
#print axioms fixed_thickness_correction_family

end Hilbert16.CleanRoom.LiftRequest
