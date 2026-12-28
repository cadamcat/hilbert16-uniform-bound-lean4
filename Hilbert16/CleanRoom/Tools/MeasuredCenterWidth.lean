import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CenterRecordAtInitial
import Hilbert16.CleanRoom.Tools.CorrectedCenterProfile
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.EliminationNumerics.Basic
/-! # The width at the actual corrected lower reference

Reference records are compared at the aligned completed inputs,
with the exogenous values held fixed. The resulting full input
error and the logarithmic derivative bound on the common slice
control the width read by the prescribed zero-section lift.
Source: `05-elimination.tex:636–673,891–909,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics
open scoped Topology

variable {T : Type} {m n k e count : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I V J K E : Endpoint source} {i : Fin (Y.d+1)}
  {B : Segment Y I V} {refs : Fin count ↪ Fin (I.n+I.k)} {plan : List (PendingStep I.m I.k)}
  {p : Retention I J} {s : ℕ → ℕ} {u : StageWidth J}
  {C : Segment Y J E} {L : Layout C e count} {D : PrefixData J}
  {M order accuracy st : ℕ}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The measured reference error pays the logarithmic width error
on the common convex slice. The error constant may depend on the
particular lower member, since all its fixed power losses are paid
on a tail before the final correction. -/
theorem reference_width_error_of_measured_of_start (R : LiftRequest X K L) (regular : u.Regular J)
    (width : EqOn (u.current J) (R.width.current K ∘ K.inputAt J R.augmented.2.2.2.1) J.field.core.realDomain)
    (member : MeasuredMember i B plan refs p s u M order accuracy D C L st)
    (startError : L.RecordError (C.hitScale (u.current J ∘ J.anchors.point))
      (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy)
    (exogenous : L.ExogenousAnchorsKept)
    (positiveAccuracy : 0 < accuracy) (S : ℕ → Set (Space (J.n+J.k)))
    (jets : LogJetBound S (C.hitScale (u.current J ∘ J.anchors.point)) 1 (Real.log ∘ u.current J))
    (smooth : ∀ᶠ a in atTop, ∀ z ∈ S a, DifferentiableAt ℝ (Real.log ∘ u.current J) z)
    (room : ∀ᶠ a in atTop, Convex ℝ (S a) ∧
      J.anchors.point (J.indexAt E C.earlier a) ∈ S a ∧ R.hit a ∈ S a) :
    ∀ᶠ a in atTop, |Real.log (R.referenceWidth a) - Real.log (C.hitScale (u.current J ∘ J.anchors.point) a)| ≤ 1 := by
  let ρ := C.hitScale (u.current J ∘ J.anchors.point)
  have pos : ∀ᶠ a in atTop, 0 < ρ a :=
    (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually regular.vanishes.1
  have lim : Tendsto ρ atTop (𝓝 0) := regular.vanishes.2.comp (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop
  obtain ⟨H,hH,error⟩ := member.full_reference_error_of_start startError exogenous (pos.mono fun _ h => h.le)
  obtain ⟨K₀,hK₀,N,jets⟩ := jets
  have right : Tendsto ρ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨lim,pos⟩
  have loss := ((tendsto_logLoss_mul_pow_nhdsGT N accuracy (Nat.one_le_iff_ne_zero.mpr positiveAccuracy.ne')).comp right).const_mul (K₀*H)
  rw [mul_zero] at loss
  filter_upwards [jets,smooth,room,error,loss.eventually (ge_mem_nhds one_pos)] with a jet sm rm err pay
  have der (z : Space (J.n+J.k)) (hz : z ∈ S a) :
      ‖fderiv ℝ (Real.log ∘ u.current J) z‖ ≤ K₀ * (1+|Real.log (ρ a)|)^N := by
    simpa only [norm_iteratedFDeriv_one] using jet z hz 1 le_rfl le_rfl
  have step := Convex.norm_image_sub_le_of_norm_fderiv_le sm der rm.1 rm.2.1 rm.2.2
  rw [Real.norm_eq_abs,← dist_eq_norm] at step
  have hitRead : R.referenceWidth a = u.current J (R.hit a) :=
    (width (C.earlier.inside _ (E.anchors.admissible a))).symm
  rw [hitRead]
  change |(Real.log ∘ u.current J) (R.hit a) - (Real.log ∘ u.current J) (J.anchors.point (J.indexAt E C.earlier a))| ≤ 1
  calc _ ≤ K₀ * (1+|Real.log (ρ a)|)^N * dist (R.hit a) (J.anchors.point (J.indexAt E C.earlier a)) := step
    _ ≤ K₀ * (1+|Real.log (ρ a)|)^N * (H * ρ a^accuracy) := mul_le_mul_of_nonneg_left err (by positivity)
    _ = (K₀*H) * ((1+|Real.log (ρ a)|)^N * ρ a^accuracy) := by ring
    _ ≤ 1 := pay

/-- The logarithmic width error at a member of an aligned block. -/
theorem reference_width_error_of_measured (R : LiftRequest X K L) (regular : u.Regular J)
    (width : EqOn (u.current J) (R.width.current K ∘ K.inputAt J R.augmented.2.2.2.1) J.field.core.realDomain)
    (member : MeasuredMember i B plan refs p s u M order accuracy D C L st)
    (aligned : I.AnchorsKept V B.earlier) (start : p.Starts s) (exogenous : L.ExogenousAnchorsKept)
    (positiveAccuracy : 0 < accuracy) (S : ℕ → Set (Space (J.n+J.k)))
    (jets : LogJetBound S (C.hitScale (u.current J ∘ J.anchors.point)) 1 (Real.log ∘ u.current J))
    (smooth : ∀ᶠ a in atTop, ∀ z ∈ S a, DifferentiableAt ℝ (Real.log ∘ u.current J) z)
    (room : ∀ᶠ a in atTop, Convex ℝ (S a) ∧
      J.anchors.point (J.indexAt E C.earlier a) ∈ S a ∧ R.hit a ∈ S a) :
    ∀ᶠ a in atTop, |Real.log (R.referenceWidth a) - Real.log (C.hitScale (u.current J ∘ J.anchors.point) a)| ≤ 1 :=
  R.reference_width_error_of_measured_of_start regular width member (member.record_error_at_initial aligned start)
    exogenous positiveAccuracy S jets smooth room

#print axioms reference_width_error_of_measured_of_start
#print axioms reference_width_error_of_measured

end Hilbert16.CleanRoom.LiftRequest
