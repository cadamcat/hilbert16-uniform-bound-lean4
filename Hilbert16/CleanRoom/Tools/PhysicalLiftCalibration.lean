import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.ApproximateAnchor
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PromotedWidth
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceRoom
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.ThicknessReference
import Hilbert16.CleanRoom.Tools.PhysicalWidthCalibration
import Hilbert16.CleanRoom.TrackAmbientHit
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
/-! # The bounded transverse calibration on the actual physical inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  (R : LiftRequest X I L)

/-- When the completed references are kept at the beginning of the
center calculation, the desired ambient physical point is exactly
the anchor of the matched ambient start. This includes every
record and exogenous coordinate. -/
theorem ambientHit_of_kept (kept : J.AnchorsKept D C.earlier) :
    ∀ᶠ a in atTop, R.ambientHit a = I.anchors.point (R.referenceIndex a) := by
  filter_upwards [kept] with a ha
  have secRead := Endpoint.restrict_anchors R.augmented.2.2.2.1 R.augmented.2.2.2.2
    (J.indexAt D C.earlier a)
  funext j
  rcases R.augmented.cases_index j with rfl | ⟨l,rfl⟩
  · rw [SectionOf.transverseIndex,R.ambientHit_ordinary,Fin.val_cast,Fin.val_last,if_pos rfl]
  · change R.ambientHit a (R.ambientSlot l) = _
    rw [R.ambientHit_slot]
    change R.hit a = J.anchors.point (J.indexAt D C.earlier a) at ha
    rw [ha]
    apply Eq.symm
    apply secRead
    rw [R.augmented.inclusion_val]
    by_cases small : l.val < J.n
    · rw [if_pos small]
      exact Or.inl ⟨small,rfl⟩
    · rw [if_neg small]
      exact Or.inr ⟨by omega,rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The order-one thickness limit can be read initially at the
zero section. A bounded transverse displacement changes its
strict width only by a vanishing relative amount, so the very
same limiting parameter is calibrated at the physical hit. -/
theorem calibrated_thickness_from_reference
    (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {b : Space l} {u : Space 1} {floor : ThicknessFloor d l I.m I.k}
    (mode : R.mode = .thickness b u floor) (order : floor.power = 1)
    (positive : ∀ᶠ a in atTop, 0 < R.referenceTransverse a)
    (ratio : Tendsto (fun a => R.physicalWidth (R.referenceIndex a) / R.referenceTransverse a) atTop (𝓝 (u 0))) :
    R.Calibrated := by
  have power : R.mode.power = 1 := by rw [mode]; exact order
  let old := R.augmented.2.2.2.1.trans C.earlier
  have fixed : ∀ᶠ a in atTop, R.ambientHit a ∈ frozenSlice id R.zeroHit a :=
    Eventually.of_forall fun a j => R.ambientHit_free a j
  have near : Tendsto (fun a => R.ambientHit a - R.zeroHit a) atTop (𝓝 0) := by
    have left := old.tracks_anchors.tendsto_sub I.anchors.ordinary_converges
    have right := R.ambientHit_tracks.tendsto_sub I.anchors.ordinary_converges
    rw [show R.referenceIndex = I.indexAt D old from funext R.referenceIndex_eq] at right
    have both := right.sub left
    rw [sub_zero] at both
    refine both.congr fun a => ?_
    simp only [Function.comp_apply,sub_sub_sub_cancel_right]
    rfl
  have ref (a : ℕ) : R.width.current I (R.zeroHit a) = R.referenceTransverse a := by
    simpa only [power,pow_one] using R.zeroHit_width a
  let K := |u 0|+1
  have hK : 0 < K := by positivity
  have close : ∀ᶠ a in atTop, dist (R.ambientHit a) (R.zeroHit a) ≤ K * R.width.current I (R.zeroHit a) := by
    filter_upwards [ratio.abs.eventually (gt_mem_nhds (lt_add_one |u 0|)),positive] with a ha hp
    rw [abs_div,abs_of_pos hp] at ha
    rw [dist_comm,ref]
    exact (R.anchor_section_dist a).trans ((div_lt_iff₀ hp).mp ha).le
  have widthRatio := R.regular.ratio_of_bounded_displacement calculus old.tracks_anchors
    (Eventually.of_forall fun a => old.inside _ (D.anchors.admissible a)) fixed near
    (positive.mono fun a ha => by
      change 0 < R.width.current I (R.zeroHit a)
      rwa [ref]) hK close
  have eq (a : ℕ) : R.width.current I (R.ambientHit a) / R.width.current I (R.zeroHit a) =
      R.hitScale a / R.referenceTransverse a := by
    rw [ref,hitScale,power,pow_one]
  have changeRatio : Tendsto (fun a => R.hitScale a / R.referenceTransverse a) atTop (𝓝 1) :=
    widthRatio.congr eq
  have lim := ratio.div changeRatio one_ne_zero
  rw [div_one] at lim
  rw [Calibrated,mode]
  refine lim.congr' ?_
  filter_upwards [positive,changeRatio.eventually (lt_mem_nhds zero_lt_one)] with a hp hratio
  have hitpos := (div_pos_iff.mp hratio).resolve_right (fun h => (not_lt_of_ge hp.le) h.2)
  change (R.physicalWidth (R.referenceIndex a) / R.referenceTransverse a) /
    (R.hitScale a / R.referenceTransverse a) = R.physicalWidth (R.referenceIndex a) / R.hitScale a
  field_simp [hp.ne',hitpos.1.ne']

#print axioms ambientHit_of_kept
#print axioms calibrated_thickness_from_reference

end Hilbert16.CleanRoom.LiftRequest
