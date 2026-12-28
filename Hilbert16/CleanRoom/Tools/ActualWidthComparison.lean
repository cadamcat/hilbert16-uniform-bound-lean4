import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitPureWidth
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CorrectedCenterProfile
import Hilbert16.CleanRoom.Tools.ExogenousReferenceAlignment
import Hilbert16.CleanRoom.Tools.MeasuredReferenceRoom
import Hilbert16.CleanRoom.Tools.SelectedWidthLogRoom
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.EliminationNumerics.Basic
/-! # The width at the actual corrected initial input

The independent input error in the record coordinates is measured
relative to the prescribed initial anchor, with the original free
inputs and all exogenous coordinates fixed. This places the actual
input in the original power room, and its width logarithm therefore
differs by a bounded amount. The argument requires no inverse
conditioning of the final layout.
Source: `05-elimination.tex:120–175,383–401,636–673,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics
open scoped Topology

variable {T : Type} {m n k e r pw accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E : Endpoint source} {C : Segment X J E} (L : Layout C e r) {w : StageWidth J}

set_option backward.isDefEq.respectTransparency false in
/-- Accuracy beyond the fixed initial room exponent implies both
power comparisons between the reference width and the actual
width pulled back from the corrected hit. -/
theorem actual_width_comparison (calculus : Packages.FormulaPacketClosure source)
    (reg : w.Regular J) (hits : C.Hits) (exo : L.ExogenousAnchorsKept)
    (power : 1 ≤ pw) (large : pw < accuracy)
    (error : L.RecordError (C.hitScale (w.current J ∘ J.anchors.point))
      (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy)
    (room : RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
      (frozenSlice C.retention.free J.anchors.point) J.field.core.realDomain) :
    let ρ := C.hitScale (w.current J ∘ J.anchors.point)
    let η := w.current J ∘ C.atStart ∘ E.anchors.point
    ∀ᶠ a in atTop, 0 < ρ a ∧ 0 < η a ∧ ρ a^2 ≤ η a ∧ η a^2 ≤ ρ a := by
  let s := J.indexAt E C.earlier
  have hs : StrictMono s := Endpoint.indexAt_strictMono C.earlier
  let q := J.anchors.point ∘ s
  let z := C.atStart ∘ E.anchors.point
  let ρ := C.hitScale (w.current J ∘ J.anchors.point)
  let η := w.current J ∘ z
  have pos : ∀ᶠ a in atTop, 0 < ρ a := hs.tendsto_atTop.eventually reg.vanishes.1
  have lim : Tendsto ρ atTop (𝓝 0) := reg.vanishes.2.comp hs.tendsto_atTop
  have fixed : ∀ᶠ a in atTop, z a ∈ frozenSlice C.retention.free q a := by
    exact (Segment.reference_in_hit_slice hits).mono fun a h j => (h j).symm
  obtain ⟨H,hH,err⟩ := L.input_error_of_exogenous_kept hits exo error (pos.mono fun _ h => h.le)
  have move : PowerMove q z ρ pw := PowerMove.of_power large lim pos err
  have freezes : ∀ j, J.oldFree j ∈ range C.retention.free :=
    fun j => ⟨X.oldFree j,C.retention.oldFree j⟩
  obtain ⟨c,hc,_,jets,smooth⟩ := reg.selected_log_room calculus hs power freezes
    (room.reindex hs.tendsto_atTop)
  let S := region q ρ pw (frozenSlice C.retention.free q) c
  have convex : ∀ᶠ a in atTop, Convex ℝ (S a) ∧ q a ∈ S a ∧ z a ∈ S a := by
    filter_upwards [pos,move c hc,fixed] with a hp hm hf
    exact ⟨(convex_ball _ _).inter (frozenSlice_convex _ _ _),
      ⟨mem_ball_self (mul_pos hc (pow_pos hp _)),frozenSlice_anchor _ _ _⟩,hm,hf⟩
  obtain ⟨K,hK,N,jets⟩ := jets
  have right : Tendsto ρ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨lim,pos⟩
  have loss := ((tendsto_logLoss_mul_pow_nhdsGT N accuracy (show 1 ≤ accuracy by omega)).comp right).const_mul (K*H)
  rw [mul_zero] at loss
  have logError : ∀ᶠ a in atTop, |Real.log (η a)-Real.log (ρ a)| ≤ 1 := by
    filter_upwards [jets,smooth,convex,err,loss.eventually (ge_mem_nhds one_pos)] with a jet sm rm he pay
    have der (x : Space (J.n+J.k)) (hx : x ∈ S a) :
        ‖fderiv ℝ (Real.log ∘ w.current J) x‖ ≤ K * (1+|Real.log (ρ a)|)^N := by
      have j := jet x hx 1 le_rfl le_rfl
      rw [norm_iteratedFDeriv_one] at j
      change ‖fderiv ℝ (Real.log ∘ w.current J) x‖ ≤ K * (1+|Real.log (ρ a)|)^N at j
      exact j
    have step := Convex.norm_image_sub_le_of_norm_fderiv_le sm der rm.1 rm.2.1 rm.2.2
    rw [Real.norm_eq_abs,← dist_eq_norm] at step
    calc |Real.log (η a)-Real.log (ρ a)| ≤ K*(1+|Real.log (ρ a)|)^N*dist (z a) (q a) := step
      _ ≤ K*(1+|Real.log (ρ a)|)^N*(H*ρ a^accuracy) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = (K*H)*((1+|Real.log (ρ a)|)^N*ρ a^accuracy) := by ring
      _ ≤ 1 := pay
  obtain ⟨d,hd,unitLim⟩ := C.earlier.unit_limit calculus reg
  have product : ∀ a, η a = J.history.value w.unit (z a) * monomialValue J.field w.exponent (z a) := by
    intro a
    change w.current J (z a) = _
    rw [Width.current_product,RealPacketField.monomial,exponentCoordinates_ofCoordinates]
    rfl
  have ηPos : ∀ᶠ a in atTop, 0 < η a := by
    filter_upwards [unitLim.eventually (lt_mem_nhds hd)] with a ha
    rw [product]
    exact mul_pos ha (Real.exp_pos _)
  have ηLim : Tendsto η atTop (𝓝 0) := by
    have tend := unitLim.mul (C.earlier.strict_decay w.strict)
    rw [mul_zero] at tend
    exact tend.congr fun a => (product a).symm
  have fwd := LiftRequest.square_le_of_log_error (pos.and ηPos) ηLim logError
  have back := LiftRequest.square_le_of_log_error (ηPos.and pos) lim
    (logError.mono fun a h => by rwa [abs_sub_comm])
  exact pos.and (ηPos.and (back.and fwd))

#print axioms actual_width_comparison

end Hilbert16.CleanRoom.Layout
