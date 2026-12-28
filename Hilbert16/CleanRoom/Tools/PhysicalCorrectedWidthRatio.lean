import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PhysicalAdmittedWidthRatio
import Hilbert16.CleanRoom.Tools.PhysicalCorrectedDisplacement
import Hilbert16.CleanRoom.Tools.PhysicalTransverseReference
import Hilbert16.CleanRoom.TrackAmbientHit
/-! # The width at the actual corrected point in a fixed power room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m k n r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E Y J D : Endpoint source} {C : Segment Y J D} {V : Segment X I E} {L : Layout C 0 r}
  {R : LiftRequest X I L} {M : Layout V 0 r} {old new : Powers} {accuracy order : ℕ}
  {profile : PrefixData I}

set_option maxHeartbeats 4000000 in
/-- With accuracy greater than the initial fixed source power,
the entire correcting segment lies in the actual initial field
room at the fixed original free inputs. The pure strict width at
the corrected point therefore has the same normalized limit as
its reference value. -/
theorem Corrected.width_ratio_initial (calculus : Packages.FormulaPacketClosure source)
    (correction : R.Corrected M R.ambientReferenceWidth old new accuracy)
    (chron : R.Chronological V) (kept : J.AnchorsKept D C.earlier)
    (invariant : PrefixInvariant V profile R.ambientReferenceWidth order)
    (precision : (profile.powers 0).availableSource < accuracy)
    (power : R.mode.power=1)
    (reference : Tendsto (fun a => R.hitScale a / R.referenceTransverse a) atTop (𝓝 1))
    (positive : ∀ᶠ a in atTop, 0 < V.hitScale R.ambientReferenceWidth a) :
    Tendsto (fun a => R.width.current I (V.atStart (E.anchors.point a)) /
      V.hitScale R.ambientReferenceWidth a) atTop (𝓝 1) := by
  obtain ⟨time,K,strict,hK,clock,displacement⟩ := correction.ambient_displacement chron kept positive
  let σ := V.hitScale R.ambientReferenceWidth
  let x := R.ambientHit ∘ time
  let y := V.atStart ∘ E.anchors.point
  have σeq : σ = R.referenceWidth ∘ time := funext fun a => by
    change R.ambientReferenceWidth (I.indexAt E V.earlier a) = R.referenceWidth (time a)
    rw [clock,R.ambientReferenceWidth_at]
  have decay : Tendsto σ atTop (𝓝 0) := by
    rw [σeq]
    exact (R.selected_width_limits calculus).2.comp strict.tendsto_atTop
  have paid : Tendsto (fun a => R.width.current I (x a) / σ a) atTop (𝓝 1) := by
    rw [σeq]
    refine (reference.comp strict.tendsto_atTop).congr fun a => ?_
    simp [Function.comp_apply,x,LiftRequest.hitScale,LiftRequest.referenceTransverse,power]
  have positiveWidth : ∀ᶠ a in atTop, 0 < R.width.current I (x a) := by
    filter_upwards [paid.eventually (lt_mem_nhds zero_lt_one),positive] with a ha hp
    exact (div_pos_iff.mp ha).resolve_right (fun h => (not_lt_of_ge hp.le) h.2) |>.1
  have close : ∀ᶠ a in atTop, dist (x a) (y a) ≤ K * σ a ^ accuracy := displacement.mono fun _ h => h.2.2
  have fixed : ∀ᶠ a in atTop, x a ∈ frozenSlice (fun j => V.retention.free j) y a := by
    filter_upwards [displacement] with a ha j
    have read := congrFun ha.2.1 (Fin.natAdd X.n j)
    change V.retention.project (x a) (Fin.natAdd X.n j) = V.retention.project (y a) (Fin.natAdd X.n j) at read
    simpa only [Retention.project,Fin.append_right] using read
  obtain ⟨c,hc,room⟩ := invariant.initial_ball
  have move : PowerMove y x σ (profile.powers 0).availableSource := PowerMove.of_power precision decay positive close
  have inside : ∀ᶠ a in atTop, segment ℝ (x a) (y a) ⊆ I.field.core.realDomain := by
    filter_upwards [move c hc,room,fixed,positive] with a hm hr hf hp
    have conv : Convex ℝ (region y σ (profile.powers 0).availableSource
        (frozenSlice (fun j => V.retention.free j) y) c a) :=
      (convex_ball _ _).inter (frozenSlice_convex _ _ _)
    exact (conv.segment_subset ⟨hm,hf⟩
      ⟨mem_ball_self (mul_pos hc (pow_pos hp _)),frozenSlice_anchor _ _ _⟩).trans hr
  have small : Tendsto (fun a => y a-x a) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun a => K * σ a ^ accuracy) atTop (𝓝 0) by
      simpa only [zero_pow (show accuracy ≠ 0 by omega),mul_zero] using (decay.pow accuracy).const_mul K)
    filter_upwards [close] with a ha
    rw [← dist_eq_norm,dist_comm]
    exact ha
  have bound : ∀ᶠ a in atTop, dist (y a) (x a) ≤ (2*K) * R.width.current I (x a) := by
    filter_upwards [close,paid.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),positive,
      decay.eventually (gt_mem_nhds one_pos)] with a ha hr hp hs
    rw [dist_comm]
    have compare : σ a ≤ 2 * R.width.current I (x a) := by
      have := (lt_div_iff₀ hp).mp hr
      linarith
    calc dist (x a) (y a) ≤ K * σ a ^ accuracy := ha
      _ ≤ K * σ a := mul_le_mul_of_nonneg_left (by
        simpa only [pow_one] using pow_le_pow_of_le_one hp.le hs.le (show 1 ≤ accuracy by omega)) hK.le
      _ ≤ (2*K) * R.width.current I (x a) := by nlinarith [mul_le_mul_of_nonneg_left compare hK.le]
  have relative := R.regular.ratio_on_admitted_segment calculus (R.ambientHit_tracks.selected strict)
    inside small positiveWidth (by positivity : 0 < 2*K) bound
  have total := relative.mul paid
  rw [one_mul] at total
  refine total.congr' ?_
  filter_upwards [positiveWidth,positive] with a hx hp
  change (R.width.current I (y a) / R.width.current I (x a)) * (R.width.current I (x a) / σ a) = _
  change 0 < σ a at hp
  change _ = R.width.current I (y a) / σ a
  field_simp [hx.ne',hp.ne']

#print axioms Corrected.width_ratio_initial

end Hilbert16.CleanRoom.LiftRequest
