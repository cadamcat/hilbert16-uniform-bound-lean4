import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayHeld
/-! # The physical inverse at fixed lower parameter -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift


namespace Independent.Realized

open private before_uncut from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterHit

variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
  {q N t order : ℕ} {ξ : Fin (E.n+E.k)} {S : Rows V q} {X : ScheduledParameterRows E q ξ}
  (J : U.Realized (R.parameterSquare S X) N order t)

def parameter : Fin (J.correction.result.n+J.correction.result.k) :=
  selectIndex J.replay.pair.ordinary J.replay.pair.free ξ

theorem fixed_parameter (fresh : U.parameter ∉ range U.paired.position) (v) :
    J.square.includeInputs v J.parameter = 0 :=
  (congrFun (J.independent fresh v) ξ).trans (X.parameter (v.1, 0))

set_option maxHeartbeats 1300000 in
/-- The selected physical square restricts to directions fixing
the parameter already supplied to the lower calculation.
Source: `05-elimination.tex:636–658,898–968`. -/
theorem inverse_at (formation : ScheduledPreparedFormationOn source)
    (uncut : H.endpoint.NoCut) (fresh : U.parameter ∉ range U.paired.position) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in atTop,
      ScheduledRecoversAt J.correction.result H.endpoint J.parameter
        (fderiv ℝ J.physicalMap (J.correction.result.anchors.point a)) (B * (J.value a ^ (4*N+1))⁻¹) := by
  have reg : ScheduledTransverse C.center.ambient.endpoint V.widthSlot :=
    ScheduledTransverse.of_regular C.center.ambient C.center.regular
  obtain ⟨M, hM, control⟩ := J.square.recover_at R.paired
    R.member J.fixed (J.fixed_parameter fresh) (J.reached (R.covers_parameter S X)) rfl reg R.readings
    (before_uncut (C := C) uncut) J.tends_replay J.physical_samples
  obtain ⟨K, hK, bound⟩ := J.inverse formation
  refine ⟨K*M, mul_pos hK (one_pos.trans_le hM), ?_⟩
  filter_upwards [control, bound] with a on h
  rw [mul_right_comm K M]
  exact on _ h.1 h.2


end Independent.Realized

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
