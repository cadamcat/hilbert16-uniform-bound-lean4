import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.ThicknessCaseAssembly
import Hilbert16.CleanRoom.Tools.ThicknessTaylorSelection
import Hilbert16.CleanRoom.Tools.UnboundedCenterLine
import Hilbert16.CleanRoom.Tools.UnboundedLineBounds
import Hilbert16.CleanRoom.Tools.VisibleNormalization
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # The negligible physical Taylor value on the inherited clock

The even sum on the center and the transverse derivative are read
at the two ends of the same ordinary segment. The normalized value
is negligible when both of these are negligible. Its original
leading monomial is bounded, so the original scalar has the same
negligible estimate on the selected clock.
Source: `05-elimination.tex:733–743,878–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected estimate uses the actual normalized field and its
actual physical derivative, even when that derivative vanishes. -/
theorem thickness_selected_estimate (origin : RootCertificate P A) : ThicknessSelectedEstimate origin := by
  intro given X i p mode high active Z j l s w θ call negligibleCenter negligibleWidth
  have hl := call.1.2.2.2.1
  have multiple := call.1.2.2.2.2.1
  obtain ⟨Tag,M,K,N,d,G,b,U,B,H,z,prior,nz,axisH,physical,readW,center,same,gap⟩ :=
    call.1.center_line
  let Y := H.endpoint
  let x := Y.inputAt Z prior ∘ Z.anchors.point
  let y := Y.anchors.point ∘ Y.indexAt Z prior
  let q := Fin.castAdd Y.k z
  let height (a : ℕ) := y a q - x a q
  obtain ⟨endLine,small,B',highBound⟩ := prior.physical_line_bounds z same p
  obtain ⟨_,_,L,firstBound⟩ := prior.physical_line_bounds z same 0
  obtain ⟨c,hc,top⟩ := axisH.2.2.1.top_jet_tracking prior.tracks_anchors
    (Eventually.of_forall fun a => prior.inside _ (Z.anchors.admissible a))
  have margin : 0 < |c|/2 := div_pos (abs_pos.mpr hc) (by norm_num)
  have topBound := top.abs.eventually (lt_mem_nhds (show |c| / 2 < |c| by linarith [abs_pos.mpr hc]))
  have segments : ∀ᶠ a in atTop,
      (∀ t ∈ uIcc (0 : ℝ) (height a), coordinateLine q (x a) 1 t ∈ (Y.slots (Fin.last Y.d)).core.realDomain) ∧
      (∀ t ∈ uIcc (0 : ℝ) (height a), |ambientJet (List.replicate (p+1) q) (Y.slots (Fin.last Y.d)).value
        (coordinateLine q (x a) 1 t)| ≤ B') ∧
      (∀ t ∈ uIcc (0 : ℝ) (height a), |ambientJet [q] (Y.slots (Fin.last Y.d)).value
        (coordinateLine q (x a) 1 t)| ≤ max 0 L) ∧
      ambientJet (List.replicate (p-1) q) (Y.slots (Fin.last Y.d)).value (x a) = 0 ∧
      |c|/2 ≤ |ambientJet (List.replicate p q) (Y.slots (Fin.last Y.d)).value (x a)| := by
    filter_upwards [highBound,firstBound,topBound] with a highB firstB topB
    refine ⟨fun t ht => (highB t ht).1,fun t ht => (highB t ht).2,?_,gap a,topB.le⟩
    intro t ht
    exact (firstB t ht).2.trans (le_max_right _ _)
  have centerSmall : FloorNegligible θ (fun a => Y.history.value
      ((PacketFormula.base (Fin.last Y.d)).centerSum z p l (p-1)) (x a)) := by
    intro M
    filter_upwards [negligibleCenter M] with a ha
    exact (congrArg (fun r : ℝ => ‖r‖) (center a)) ▸ ha
  have derivativeRead (a : ℕ) : ambientJet (List.replicate (p-1) q) (Y.slots (Fin.last Y.d)).value
      (coordinateLine q (x a) 1 (height a)) = w a := by
    rw [endLine,readW,derivativeValues]
    simp only [Function.comp_apply,StageHistory.value,PacketFormula.value,PacketFormula.eval_iterate_deriv,PacketFormula.eval,q,y]
    rfl
  have transverseSmall : FloorNegligible θ (fun a => ambientJet (List.replicate (p-1) q)
      (Y.slots (Fin.last Y.d)).value (coordinateLine q (x a) 1 (height a))) := by
    intro M
    filter_upwards [negligibleWidth M] with a ha
    rw [derivativeRead]
    exact ha
  have normalized := Y.coarse_taylor_negligible (Fin.last Y.d) z high multiple hl θ x height
    margin (le_max_left 0 L) small segments centerSmall transverseSmall
  have leadBound := call.1.2.1.tendsto_atTop.eventually
    (monomial_eventually_le X.field X.anchors (X.first_nonnegative i nz))
  intro M
  filter_upwards [normalized M,leadBound] with a tiny bound
  rw [endLine] at tiny
  change ‖Y.samples (Fin.last Y.d) (Y.indexAt Z prior a)‖ ≤ θ.value a ^ M at tiny
  rw [physical] at tiny
  have pos : 0 < X.leadingSize i nz (s a) := Real.exp_pos _
  have fact : X.samples i (s a) = X.leadingSize i nz (s a) *
      (X.samples i (s a) / X.leadingSize i nz (s a)) := by
    field_simp [pos.ne']
  change ‖X.samples i (s a)‖ ≤ θ.value a ^ M
  rw [fact,norm_mul]
  rw [Real.norm_eq_abs] at *
  exact (mul_le_of_le_one_left (abs_nonneg _) bound).trans tiny

#print axioms thickness_selected_estimate

end Hilbert16.CleanRoom.InductionCases
