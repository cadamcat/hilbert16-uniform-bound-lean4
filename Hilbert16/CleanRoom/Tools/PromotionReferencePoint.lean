import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ApproximateAnchor
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorPowers
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PromotionCalibration
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The desired physical point at the reference records

Insert the completed block's chosen reference values just in the
record slots of the ambient hit. The physical and exogenous inputs
are identical. The measured record error is then a bound for the
displacement of the full independent input vector.
Source: `05-elimination.tex:388–401,643–651,839–861,1009–1012`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  (R : LiftRequest X I L)

open Classical in
/-- The ambient hit with its independent record coordinates set to
the given completed reference records. -/
def referenceRecordPoint (reference : ℕ → Space r) (a : ℕ) : Space (I.n+I.k) :=
  fun j => if h : j ∈ range (R.liftSlots L.records) then reference a h.choose else R.ambientHit a j

theorem referenceRecordPoint_records (reference : ℕ → Space r) (a : ℕ) (j : Fin r) :
    R.referenceRecordPoint reference a (R.ambientSlot (L.records j)) = reference a j := by
  classical
  unfold referenceRecordPoint
  have h : R.ambientSlot (L.records j) ∈ range (R.liftSlots L.records) := ⟨j,rfl⟩
  rw [dif_pos h]
  exact congrArg (reference a) ((R.liftSlots L.records).injective h.choose_spec)

theorem referenceRecordPoint_other (reference : ℕ → Space r) (a : ℕ) (j : Fin (I.n+I.k))
    (fresh : j ∉ range (R.liftSlots L.records)) :
    R.referenceRecordPoint reference a j = R.ambientHit a j := by
  classical
  exact dif_neg fresh

/-- Calibration uses exactly the desired physical coordinate. -/
theorem referenceRecordPoint_transverse (reference : ℕ → Space r) (a : ℕ) :
    R.referenceRecordPoint reference a R.augmented.transverseIndex = R.physicalWidth (R.referenceIndex a) := by
  have fresh : R.augmented.transverseIndex ∉ range (R.liftSlots L.records) := by
    rintro ⟨j,hj⟩
    exact R.augmented.ne_transverse (L.records j) hj
  rw [R.referenceRecordPoint_other reference a _ fresh]
  unfold SectionOf.transverseIndex ambientHit physicalWidth
  rw [Fin.append_left]
  simp

/-- No old physical coordinate is replaced by a reference record. -/
theorem referenceRecordPoint_old (reference : ℕ → Space r) (a : ℕ) (j : Fin (X.n+X.k)) :
    R.referenceRecordPoint reference a (R.retention.position j) = R.ambientHit a (R.retention.position j) := by
  apply R.referenceRecordPoint_other
  intro h
  have added := (R.liftSlots_added (R.retention.position j)).mp (Or.inl h)
  exact added ⟨j,rfl⟩

/-- No exogenous coordinate is replaced by a reference record. -/
theorem referenceRecordPoint_exogenous (reference : ℕ → Space r) (a : ℕ) (j : Fin e) :
    R.referenceRecordPoint reference a (R.ambientSlot (L.exogenous j)) = R.ambientHit a (R.ambientSlot (L.exogenous j)) := by
  apply R.referenceRecordPoint_other
  intro h
  exact (disjoint_left.mp R.liftSlots_disjoint) h ⟨j,rfl⟩

/-- The measured record error controls the entire displacement from
the desired reference point to the hit, in the same supremum norm. -/
theorem referenceRecordPoint_error {ρ : ℕ → ℝ} {reference : ℕ → Space r} {accuracy : ℕ}
    (error : L.RecordError ρ reference accuracy) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
      dist (R.ambientHit a) (R.referenceRecordPoint reference a) ≤ K * ρ a ^ accuracy := by
  obtain ⟨K,hK,bound⟩ := error
  refine ⟨K,hK,?_⟩
  filter_upwards [bound] with a ha
  have le : 0 ≤ K * ρ a ^ accuracy := (norm_nonneg _).trans ha
  apply (dist_pi_le_iff le).mpr
  intro j
  by_cases h : j ∈ range (R.liftSlots L.records)
  · obtain ⟨i,rfl⟩ := h
    change dist (R.ambientHit a (R.ambientSlot (L.records i)))
      (R.referenceRecordPoint reference a (R.ambientSlot (L.records i))) ≤ _
    rw [R.ambientHit_slot,R.referenceRecordPoint_records]
    change dist (L.record (D.anchors.point a) i) (reference a i) ≤ _
    exact (dist_le_pi_dist (L.record (D.anchors.point a)) (reference a) i).trans (by rwa [dist_eq_norm])
  · rw [R.referenceRecordPoint_other reference a j h,dist_self]
    exact le

#print axioms referenceRecordPoint_records
#print axioms referenceRecordPoint_transverse
#print axioms referenceRecordPoint_old
#print axioms referenceRecordPoint_exogenous
#print axioms referenceRecordPoint_error

end Hilbert16.CleanRoom.LiftRequest

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V J D : Endpoint source} {B : Segment X I V} {C : Segment X J D} {L : Layout C e r}

/-- The measured precision can be increased before the member is
chosen to pay a fixed numerical-width power comparison. -/
theorem Layout.RecordError.repower {ρ refWidth : ℕ → ℝ} {records : ℕ → Space r} {N q : ℕ}
    (error : L.RecordError ρ records (N*q))
    (pos : ∀ᶠ a in atTop, 0 < ρ a)
    (cmp : ∀ᶠ a in atTop, ρ a ^ N ≤ refWidth a) : L.RecordError refWidth records q := by
  obtain ⟨K,hK,bound⟩ := error
  refine ⟨K,hK,?_⟩
  filter_upwards [bound,pos,cmp] with a hb hp hc
  rw [pow_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_pos hp N).le hc q) hK.le)

/-- The chosen reference realization supplies this power comparison
on every cofinal member clock, before the accuracy is selected. -/
theorem FloorPlan.Realizes.member_power {R : FloorPlan I} {δ : NumericalWidth}
    (realizes : R.Realizes B δ) {t : ℕ → ℕ} (ht : StrictMono t)
    {ρ : ℕ → ℝ} (width : ∀ᶠ a in atTop, ρ a = R.value (t a))
    (clock : C.clock = B.clock ∘ R.extension.subsequence ∘ t) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ a in atTop, C.hitScale ρ a ^ N ≤ δ.value (C.index a) := by
  obtain ⟨_,N,_,hN,powers⟩ := realizes.powers
  let s := J.indexAt D C.earlier
  have cofinal := (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop
  refine ⟨N,hN,?_⟩
  filter_upwards [cofinal.eventually width,(ht.tendsto_atTop.comp cofinal).eventually powers] with a hw hp
  change ρ (s a) ^ N ≤ δ.value (C.clock (s a))
  rw [hw,clock]
  exact hp.2

#print axioms Layout.RecordError.repower
#print axioms FloorPlan.Realizes.member_power

end Hilbert16.CleanRoom
