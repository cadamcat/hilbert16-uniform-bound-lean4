import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedWeightedColumns
import Hilbert16.CleanRoom.WeightedCurves.SweptOwnPlans
/-! # A selected weighted member with its own swept plans

The weighted chart packet uses its selected plans and the pole sweeps
on the common frame. The first two Taylor orders are requested before
fitting the chart plan, and its own ordinary box fits the sweeps.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:95–127,223–241`;
`08-mixed.tex:1138–1225`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.MixedLayers Hilbert16.RawPackets
open Hilbert16.LocalElimination Hilbert16.PacketCalculus JointGrowth

variable {a m n k : ℕ} {kernel : ScalarKernel a} {spec : MixedSpec} {cert : MixedCertificate kernel spec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {input : PrimitiveFlagMap (.mixed spec cert) D} {word : List (Fin a)} {E : FlagChartExtension D}
  {V : Set (Space k)} {X : MixedWeightedChart word input} {Q : ChartFramePacket input word E V}

set_option maxHeartbeats 1300000 in
/-- The selected packet keeps its own sweeps under the plans on the
given common frame. -/
theorem selectedWeightedOwnPlans {K : PacketCore (FlagLift F) F n b} (chart : ServedChart K) (Z : FrameAtom K)
    (same : Z.core = Q.core) (trace : ChartFrameCohortPlanTrace (X.dispersal X.array rfl) Q)
    (columns : X.ColumnSweeps) : Nonempty (SweptOwnPlans chart Z Q.growthBound) := by
  cases Z with
  | mk core atlas background logarithm lift free =>
  change core = Q.core at same
  subst core
  let Z : FrameAtom K := ⟨Q.core, atlas, background, logarithm, lift, free⟩
  have plans := JointGrowth.ChartFrameCohortPlanTrace.chartPlans trace (X.weightedPlan_laws X.array)
  obtain ⟨native, plan, box⟩ := plans.exists_ownPlanRequests Z rfl
  let requests := (native.withTaylorFloor 2).withBox X.boxRoom X.boxRoom_open X.germ_mem_boxRoom
  let good (R : PacketRequest m n k b) :=
    selectedWeightedSweeps chart Z rfl trace columns (requestTaylorFloor R 2)
  have read (R : PacketRequest m n k b) :
      requests.plan R = (Q.data.plan (requestTaylorFloor R 2)).working := congrFun plan _
  have jet (R : PacketRequest m n k b) : 2 ≤ (Q.data.plan R).working.jetOrder := by
    have pay {P : PacketCore (FlagLift F) F n b} (p : ∀ R, PlannedPacketRequest P R)
        (core : P = trace.shrink.jet.toCore X.nodes_pos)
        (samePlan : HEq p ((X.dispersal X.array rfl).restrictPlan trace.shrink)) :
        2 ≤ (p R).working.jetOrder := by
      subst P
      obtain rfl := eq_of_heq samePlan
      exact X.plan_jetOrder X.array (E.fitChartRequest R)
    exact pay Q.data.plan trace.core trace.plan
  refine ⟨{ toOwnPlanRequests := requests, good := good, good_fits := ?_, good_orders := ?_, reply := ?_ }⟩
  · intro R x hx
    refine ⟨hx.2, ?_⟩
    have h : x ∈ native.box := hx.1
    rw [box] at h
    exact h.1
  · intro R
    exact ⟨(jet _).trans_eq (congrArg PacketRequest.jetOrder (read R).symm),
      (le_max_right _ _).trans (requests.plan_floor R).2⟩
  · intro R O J closed planned later _ _ u ι A angular _ _ seed lifts δ positive
    have planEq : J = (Q.data.plan (requestTaylorFloor R 2)).working.lowerAngles O.maximumJoinEpsilon
        O.maximumJoinEpsilon_positive := planned.trans (congrArg (fun r =>
          r.lowerAngles O.maximumJoinEpsilon O.maximumJoinEpsilon_positive) (read R))
    exact ChartFramePacket.replyWithin
      (selectedWeightedBoundsWithin chart Z rfl trace columns positive
        (fun R => R.safeIntervalLength / 3) (fun R => div_pos R.safeIntervalLength_positive (by norm_num)))
      (requestTaylorFloor R 2) O J planEq later A angular seed lifts

end Hilbert16.CleanRoom.Refinement
