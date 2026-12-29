import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessRead
/-! # The independent thickness lift from the fitted monomial -/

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

namespace Fit

variable {R} {ν : FlagExponent E.m} {c : ℝ} (U : R.Fit ν c) (O : U.Opening)
  (J : ScheduledCalibratedInput O.retest.result (O.retest.paired.slot (R.paired.slot V.widthSlot))
    (raiseExponent O.retest.paired.node (scheduledWidthExponent U.node ν l)) (fun x => c + x O.axis))

def baseWidth (E : ScheduledPreparedEndpoint source) (ν : FlagExponent E.m) (l : ℕ) (a : ℕ) :=
  preparedCenterRoot E.field ν l (E.anchors.point a)

/-- The substitution uses the monomial evaluated at the target
physical arguments. Its ratio to the lower monomial still tends to
one at the selected indices.
Source: `05-elimination.tex:345–352,387–400,750–767`. -/
def independent (uncut : E.NoCut) : R.Independent (baseWidth E ν l) where
  selected := U.selected
  strict := U.strict
  change := U.change
  index := U.index
  clock := U.rootClock
  reference := R.target
  points := U.points
  projected := R.project_target
  discrepancy := by
    refine Eventually.of_forall fun a => ?_
    have hp : 0 < baseWidth E ν l a := Real.rpow_pos_of_pos (Real.exp_pos _) _
    rw [dist_self]
    exact ⟨hp, mul_nonneg (by norm_num) hp.le⟩
  input := O.retest.result
  paired := O.retest.paired
  sub := O.retest.selected
  compare := O.retest.paired.LeadingComparison
  same := by
    have same := O.retest.history.1
    rwa [O.clock, Function.id_comp] at same
  pass := O.retest.history.2.1
  chronological := by
    have whole := O.retest.history
    rwa [O.clock, Function.id_comp] at whole
  samples := O.samples
  old := E.chain.earlier_uncut uncut R.position R.member
  refined := O.retest.history.noCut U.uncut
  width := raiseExponent O.retest.paired.node (scheduledWidthExponent U.node ν l)
  factor := fun x => c + x O.axis
  prepared := J
  parameter := Fin.castAdd O.retest.result.k O.axis
  direct := ⟨1, one_pos, O.direct J U.uncut R.transverse⟩
  limit := by
    refine (U.ratio.comp O.retest.strict.tendsto_atTop).congr fun a => ?_
    dsimp only [Function.comp_apply, baseWidth]
    rw [(O.samples.read a).monomial, O.samples.hit]

end Fit

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
