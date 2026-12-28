import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PackedTrialFreeze
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The slice of the Taylor comparisons with a chosen set of frozen inputs

The source replays the calculation on whole boxes and power balls in all
independent coordinates, the original free inputs fixed and the added free
scales among the parameters. Here the frozen set is a chosen family of the free
inputs of the base, read through the retention of the segment: the whole
family gives the slice of the present comparisons, and the original free
inputs alone give the slice of the source. The freeze at a chosen family, its
box, its frozen points and the comparison of the inputs at the selected hit are
defined with the family as a parameter.
Source: `05-elimination.tex:84–98,254–262,319–332,428–432,470–479,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

namespace Segment

variable (C : Segment X I E) {k' : ℕ} (fr : Fin k' → Fin X.k)

open Classical in
/-- Freeze the chosen free inputs of the base at the values of a point. -/
def freezeAtSel (Z : Endpoint source) (q x : Space (Z.n + Z.k)) : Space (Z.n + Z.k) :=
  fun i => if ∃ j, i.val = Z.n + (C.retention.free (fr j)).val then q i else x i

/-- A ball about a point with the chosen free inputs at its values. -/
def boxAtSel (Z : Endpoint source) (q : Space (Z.n + Z.k)) (rad : ℝ) : Set (Space (Z.n + Z.k)) :=
  {x | dist x q < rad ∧ C.freezeAtSel fr Z q x = x}

/-- The points whose chosen free inputs are those of the selected hit. -/
def hitSliceSel (Z : Endpoint source) (tail : Z.Earlier E) (a : ℕ) : Set (Space (Z.n + Z.k)) :=
  {x | C.freezeAtSel fr Z (C.hitAt Z tail a) x = x}

/-- A power room about the selected hits on the slice of the chosen inputs. -/
def HitRoomSel (Z : Endpoint source) (tail : Z.Earlier E) (ρ : ℕ → ℝ) (power : ℕ) : Prop :=
  RoomIn (C.hitAt Z tail) (C.hitScale ρ) power (C.hitSliceSel fr Z tail) Z.field.core.realDomain

open Classical in
/-- The linear part of the freeze of the chosen inputs. -/
def freezeLinearSel (Z : Endpoint source) : Space (Z.n + Z.k) →L[ℝ] Space (Z.n + Z.k) :=
  ContinuousLinearMap.pi fun i =>
    if ∃ j, i.val = Z.n + (C.retention.free (fr j)).val then 0 else ContinuousLinearMap.proj i

variable {C fr}

/-- The whole family of the free inputs gives the present freeze. -/
theorem freezeAtSel_id (Z : Endpoint source) : C.freezeAtSel id Z = C.freezeAt Z := by
  classical
  funext q x i
  simp only [freezeAtSel, freezeAt, id]

theorem boxAtSel_id (Z : Endpoint source) : C.boxAtSel id Z = C.boxAt Z := by
  funext q rad
  simp only [boxAtSel, boxAt, freezeAtSel_id]

theorem freezeAtSel_affine (Z : Endpoint source) (q x : Space (Z.n + Z.k)) :
    C.freezeAtSel fr Z q x = C.freezeAtSel fr Z q 0 + C.freezeLinearSel fr Z x := by
  classical
  funext i
  by_cases fixed : ∃ j, i.val = Z.n + (C.retention.free (fr j)).val
  · simp [freezeAtSel, freezeLinearSel, fixed]
  · simp [freezeAtSel, freezeLinearSel, fixed]

theorem freezeAtSel_center (Z : Endpoint source) (q : Space (Z.n + Z.k)) : C.freezeAtSel fr Z q q = q := by
  classical
  funext i
  by_cases fixed : ∃ j, i.val = Z.n + (C.retention.free (fr j)).val <;> simp [freezeAtSel, fixed]

theorem freezeAtSel_freezeAtSel (Z : Endpoint source) (q x : Space (Z.n + Z.k)) :
    C.freezeAtSel fr Z q (C.freezeAtSel fr Z q x) = C.freezeAtSel fr Z q x := by
  classical
  funext i
  by_cases fixed : ∃ j, i.val = Z.n + (C.retention.free (fr j)).val <;> simp [freezeAtSel, fixed]

/-- Freezing the chosen inputs after the whole family changes nothing. -/
theorem freezeAtSel_freezeAt (Z : Endpoint source) (q x : Space (Z.n + Z.k)) :
    C.freezeAtSel fr Z q (C.freezeAt Z q x) = C.freezeAt Z q x := by
  classical
  funext i
  by_cases fixed : ∃ j, i.val = Z.n + (C.retention.free (fr j)).val
  · have whole : ∃ j, i.val = Z.n + (C.retention.free j).val := ⟨fr fixed.choose, fixed.choose_spec⟩
    simp [freezeAtSel, freezeAt, fixed, whole]
  · simp [freezeAtSel, fixed]

theorem dist_freezeAtSel_le (Z : Endpoint source) (q x : Space (Z.n + Z.k)) :
    dist (C.freezeAtSel fr Z q x) q ≤ dist x q := by
  classical
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  by_cases fixed : ∃ j, i.val = Z.n + (C.retention.free (fr j)).val
  · have e : C.freezeAtSel fr Z q x i = q i := by simp [freezeAtSel, fixed]
    rw [e, dist_self]
    exact dist_nonneg
  · have e : C.freezeAtSel fr Z q x i = x i := by simp [freezeAtSel, fixed]
    rw [e]
    exact dist_le_pi_dist x q i

theorem norm_freezeLinearSel_le (Z : Endpoint source) : ‖C.freezeLinearSel fr Z‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
  by_cases fixed : ∃ j, i.val = Z.n + (C.retention.free (fr j)).val
  · have e : C.freezeLinearSel fr Z x i = 0 := by simp [freezeLinearSel, fixed]
    rw [e, norm_zero]
    exact norm_nonneg x
  · have e : C.freezeLinearSel fr Z x i = x i := by simp [freezeLinearSel, fixed]
    rw [e]
    exact norm_le_pi_norm x i

/-- The box of the whole family lies in the box of any chosen family. -/
theorem boxAt_subset_boxAtSel (Z : Endpoint source) (q : Space (Z.n + Z.k)) (rad : ℝ) :
    C.boxAt Z q rad ⊆ C.boxAtSel fr Z q rad := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  have h := C.freezeAtSel_freezeAt (fr := fr) Z q x
  rw [hx.2] at h
  exact h

/-- The slice of the chosen inputs at the selected hit is a frozen slice. -/
theorem hitSliceSel_eq (Z : Endpoint source) (tail : Z.Earlier E) (kZ : I.k = Z.k) (a : ℕ) :
    C.hitSliceSel fr Z tail a =
      frozenSlice (fun j => Fin.cast kZ (C.retention.free (fr j))) (C.hitAt Z tail) a := by
  classical
  ext x
  constructor
  · intro h j
    have e := congrFun h (Fin.natAdd Z.n (Fin.cast kZ (C.retention.free (fr j))))
    have fixed : ∃ j', (Fin.natAdd Z.n (Fin.cast kZ (C.retention.free (fr j)))).val =
        Z.n + (C.retention.free (fr j')).val := ⟨j, by simp⟩
    simp only [freezeAtSel, fixed, if_true] at e
    exact e.symm
  · intro h
    funext i
    by_cases fixed : ∃ j, i.val = Z.n + (C.retention.free (fr j)).val
    · obtain ⟨j, hj⟩ := fixed
      have eq : i = Fin.natAdd Z.n (Fin.cast kZ (C.retention.free (fr j))) := Fin.ext (by simp [hj])
      simp only [freezeAtSel, show ∃ j, i.val = Z.n + (C.retention.free (fr j)).val from ⟨j, hj⟩, if_true]
      rw [eq]
      exact (h j).symm
    · simp [freezeAtSel, fixed]

end Segment

namespace LiftRequest

variable {e' r' : ℕ} {Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e' r'} (R : LiftRequest X I L)
  {k' : ℕ}

/-- Compare the lower inputs and all records on the augmented start with the
chosen free inputs of the base frozen at the selected hit. -/
def compareAtSel (fr : Fin k' → Fin X.k) (V : Segment X I E) (U W : Endpoint source)
    (ρ : ℕ → ℝ) (power order accuracy : ℕ) : Prop :=
  ∃ (old : J.Earlier U) (new : I.Earlier W) (suffix : W.Earlier E)
    (p : CommonInputs U W R.mode.fresh) (proj : CommonInputs J I 1),
    p.retains ∧ (∀ i, (proj.ordinary i).val = i.val) ∧
    CloseOn (V.hitAt W suffix) (V.hitScale ρ) power order accuracy
      (fun a => {x | let y := V.freezeAtSel fr W (V.hitAt W suffix a) x
                     y ∈ W.field.core.realDomain ∧ p.project y ∈ U.field.core.realDomain})
      (fun a x => proj.project (I.inputAt W new (V.freezeAtSel fr W (V.hitAt W suffix a) x)))
      (fun a x => J.inputAt U old (p.project (V.freezeAtSel fr W (V.hitAt W suffix a) x)))

/-- The whole family gives the present comparison. -/
theorem compareAtSel_id (V : Segment X I E) (U W : Endpoint source) (ρ : ℕ → ℝ) (power order accuracy : ℕ) :
    R.compareAtSel id V U W ρ power order accuracy ↔ R.compareAt V U W ρ power order accuracy := by
  unfold compareAtSel compareAt
  rw [Segment.freezeAtSel_id]

end LiftRequest

#print axioms Segment.freezeAtSel_id
#print axioms Segment.boxAtSel_id
#print axioms Segment.freezeAtSel_affine
#print axioms Segment.freezeAtSel_center
#print axioms Segment.freezeAtSel_freezeAtSel
#print axioms Segment.freezeAtSel_freezeAt
#print axioms Segment.dist_freezeAtSel_le
#print axioms Segment.norm_freezeLinearSel_le
#print axioms Segment.boxAt_subset_boxAtSel
#print axioms Segment.hitSliceSel_eq
#print axioms LiftRequest.compareAtSel_id

end Hilbert16.CleanRoom
