import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterThickness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCentralWidth
/-! # The fitted monomial on the whole ordinary product -/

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


namespace Independent

variable {R} {ρ : ℕ → ℝ} (U : R.Independent ρ)

theorem aligned : U.argument.clock = R.position.index ∘ (U.selected ∘ U.sub ∘ U.prepared.openInput.clock) :=
  congrArg (· ∘ (U.sub ∘ U.prepared.openInput.clock)) U.index

theorem raised_width {μ : FlagExponent R.position.before.m}
    (eq : U.width = raiseExponent U.paired.node μ) :
    U.prepared.width = raiseExponent U.argument.node μ := by
  change raiseExponent U.prepared.openInput.node U.width = _
  refine (congrArg (raiseExponent U.prepared.openInput.node) eq).trans ?_
  simp only [raiseExponent, exponentCoordinates_ofCoordinates]
  erw [extendScaleCoefficient_comp U.paired.node U.prepared.openInput.node U.argument.node
    (fun _ => rfl) (exponentCoordinates R.position.before.m μ)]
  rfl

end Independent

namespace Fit

variable {R} {ν : FlagExponent E.m} {c : ℝ} (U : R.Fit ν c) (O : U.Opening)
  (J : ScheduledCalibratedInput O.retest.result (O.retest.paired.slot (R.paired.slot V.widthSlot))
    (raiseExponent O.retest.paired.node (scheduledWidthExponent U.node ν l)) (fun x => c + x O.axis))
  (ok : E.NoCut) {order target : ℕ} (L : (U.independent O J ok).Lift order target)

/-- The factor on the lower chart is evaluated at the lower
coordinates of the variable input. No agreement between the
free records at the old and corrected hits is required.
Source: `05-elimination.tex:319–337,345–378,765–781`. -/
theorem current_ratio (formation : ScheduledPreparedFormationOn source) (depth : 1 ≤ target) :
    Tendsto (fun x => preparedCenterRoot E.field ν l (L.pair.input x) /
      monomialValue L.result.field L.pair.width x) L.result.sourceFilter (𝓝 1) := by
  let A₀ := U.independent O J ok
  have eq : A₀.width = raiseExponent A₀.paired.node (scheduledWidthExponent U.node ν l) := rfl
  have limit := L.central_ratio formation R.member R.solved R.transverse A₀.aligned
    A₀.prepared.form depth U.positive (A₀.raised_width eq)
  refine limit.congr' ?_
  filter_upwards [(L.pair.maps.tendsto_source L.pair.strict).eventually ok.source_inside] with x hx
  exact congrArg (· / monomialValue L.result.field L.pair.width x) (U.width _ hx)

end Fit

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
