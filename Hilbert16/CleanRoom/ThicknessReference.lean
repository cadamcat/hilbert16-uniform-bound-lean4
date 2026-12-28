import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CalibratedError
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ComparedTangent
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChronology
import Hilbert16.CleanRoom.ReferenceRoom
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.WidthDerivative
/-! # The transverse width before the physical correction

At the independent anchors the common coordinates agree with the
center up to the Taylor error. The segment between the two readings
fixes the free inputs. The small derivative of the strict width power
controls the transverse difference, including the record inputs.
Source: `05-elimination.tex:120–135,283–302,319–352,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {proj : CommonInputs J I 1}
  {p : CommonInputs D E R.mode.fresh} {time : ℕ → ℕ}

def zeroHit (R : LiftRequest X I L) (i : ℕ) :=
  I.inputAt D (R.augmented.2.2.2.1.trans C.earlier) (D.anchors.point i)

theorem zeroHit_slot (R : LiftRequest X I L) (i : ℕ) (j : Fin (J.n + J.k)) :
    R.zeroHit i (R.ambientSlot j) = R.hit i j := by
  obtain ⟨_, _, _, read, _⟩ :=
    Endpoint.restrict_inputAt R.augmented.2.2.2.1 R.augmented.2.2.2.2
  rw [zeroHit, Endpoint.inputAt_trans R.augmented.2.2.2.1 C.earlier, Function.comp_apply]
  apply read
  induction j using Fin.addCases with
  | left j =>
    rw [ambientSlot, Fin.addCases_left]
    exact .inl ⟨j.isLt, rfl⟩
  | right j =>
    have dim := R.augmented.1
    right
    simp only [ambientSlot, Fin.addCases_right, Fin.val_natAdd, Fin.val_cast]
    omega

theorem zeroHit_width (R : LiftRequest X I L) (i : ℕ) :
    R.width.current I (R.zeroHit i) ^ R.mode.power = R.referenceTransverse i := by
  rw [zeroHit, Endpoint.inputAt_trans]
  rfl

theorem zeroHit_dist (R : LiftRequest X I L)
    (lower : ∀ j, (proj.ordinary j).val = j.val) (i : ℕ) (x : Space (I.n + I.k)) :
    dist (R.zeroHit i) x ≤ max (dist (R.hit i) (proj.project x)) |x R.augmented.transverseIndex| := by
  refine (dist_pi_le_iff (dist_nonneg.trans (le_max_left _ _))).mpr fun j => ?_
  rcases R.augmented.cases_index j with rfl | ⟨l, rfl⟩
  · obtain ⟨_, _, _, _, zero⟩ :=
      Endpoint.restrict_inputAt R.augmented.2.2.2.1 R.augmented.2.2.2.2
    rw [zeroHit, Endpoint.inputAt_trans R.augmented.2.2.2.1 C.earlier, Function.comp_apply, zero _ _ rfl, Real.dist_eq,
      zero_sub, abs_neg]
    exact le_max_right _ _
  · change dist (R.zeroHit i (R.ambientSlot l)) (x (R.ambientSlot l)) ≤ _
    rw [R.zeroHit_slot, ← R.project_ambientSlot lower x l]
    exact (dist_le_pi_dist _ _ _).trans (le_max_left _ _)

theorem zeroHit_near (ht : Tendsto time atTop atTop)
    (clock : ∀ i, I.indexAt E V.earlier i = R.referenceIndex (time i))
    (aligned : ∀ᶠ i in atTop, p.project (E.anchors.point i) = D.anchors.point (time i)) :
    let x := V.atStart ∘ E.anchors.point
    let y := R.zeroHit ∘ time
    (∀ᶠ i in atTop, y i ∈ frozenSlice id x i) ∧ Tendsto (fun i => y i - x i) atTop (𝓝 0) := by
  let old := R.augmented.2.2.2.1.trans C.earlier
  constructor
  · obtain ⟨hk, _⟩ := Endpoint.inputAt_free old
    filter_upwards [aligned] with i hi j
    have eq := congrFun hi (Fin.natAdd D.n (Fin.cast hk j))
    rw [CommonInputs.project, Fin.append_right, Fin.cast_cast] at eq
    change I.inputAt D old (D.anchors.point (time i)) (Fin.natAdd I.n j) =
      I.inputAt E V.earlier (E.anchors.point i) (Fin.natAdd I.n j)
    rw [old.read_free hk, V.earlier.read_free V.sameFree]
    exact eq.symm
  · have left := (old.tracks_anchors.tendsto_sub I.anchors.ordinary_converges).comp ht
    have right := V.earlier.tracks_anchors.tendsto_sub I.anchors.ordinary_converges
    have both := left.sub right
    rw [sub_zero] at both
    refine both.congr fun i => ?_
    have idx : I.indexAt E V.earlier i = I.indexAt D old (time i) :=
      (clock i).trans (R.referenceIndex_eq _)
    simp only [Function.comp_apply, idx, sub_sub_sub_cancel_right]
    rfl

#print axioms zeroHit_slot
#print axioms zeroHit_width
#print axioms zeroHit_dist
#print axioms zeroHit_near

end Hilbert16.CleanRoom.LiftRequest
