import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayReadout
/-! # The Taylor replay at a marked transverse equation -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledTransverseInput

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable {Tag : Type} {M K N d : ℕ} {G : FlagSignature M K} {free : Fin k ↪o Fin K}
  {c : Space N} {u : Space 1}
  {Y : Fin (d+1) → RealPacketField Tag G (N+1) (Fin.append c u)}
  {C : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y C}
  {w : Fin (d+1)} {idx : Fin 1 → Fin (d+1)} {reg : Stage.Regular Y idx}
  {extra : ℕ} (X : ScheduledTransverseInput H.endpoint D w extra)
  (step : ScheduledPreparedRegularStep (Stage.system Y idx H.solverReady reg) Y C)

variable {used : ∀ l : ℕ, Set (Space l)} {ν : FlagExponent D.m}
  (moderate : ∀ γ ∈ used M, exponentOfCoordinates D.m (extendScaleCoefficient X.node γ) < 0 →
    D.SourceModerate (-(extendScaleCoefficient X.node γ)) (exponentCoordinates D.m ν))

def leaves :
    ScheduledTaylorLeaves (H.implicit _ H.solverReady reg step).endpoint D ν (used M) :=
  ⟨X.slot, extendScaleCoefficient X.node, moderate⟩

variable (uncut : H.endpoint.NoCut) (positive : 0 < ν)
  {t : ℕ → ℕ} (ht : StrictMono t) (clock : X.clock = step.clock ∘ t)

def line (same : ∀ i, idx i = w) :
    ScheduledTaylorLine (X.leaves (used := used) step moderate) X.axis extra := by
  refine ScheduledCenterInputs.line step _ uncut X.uncut positive X.axis extra X.selectOrd X.free
    X.size_one (fun _ => rfl) t ht (X.sends_solved step clock) X.zeroInput X.at_zero X.smooth_zero
    ?_ ?_ ?_
  · filter_upwards [X.reads_zero] with x hx
    filter_upwards [hx] with y hy
    exact ⟨X.erase_zero y hy.1, fun j => by rw [same j]; exact hy.2.1⟩
  · intro i
    filter_upwards [X.reads_zero] with x hx
    filter_upwards [hx] with y hy
    exact hy.2.2.1 i
  · intro γ _
    filter_upwards [X.reads_zero] with x hx
    filter_upwards [hx] with y hy
    exact hy.2.2.2 γ

variable [Finite ↥(used (H.implicit _ H.solverReady reg step).endpoint.m)]

/-- Apply the finite calculation to the calibrated independent
coordinate. The inventory, the growth profile of its monomials,
and all operations of the lower map are fixed when the final
accuracy is requested.
Source: `05-elimination.tex:233–245,254–281,307–337,345–378`. -/
theorem execute (same : ∀ i, idx i = w) (laws : ScheduledPreparedRouteLaws source)
    {r : Space D.n → ℝ} (form : ScheduledRatio r)
    (calibrated : ∀ a, (D.slots (X.slot w)).value (D.anchors.point a) =
      r (packetOrdinaryInput (D.anchors.point a)) * D.field.monomial ν (D.anchors.point a))
    {old : Space (E.n+E.k) → Space (N+K)} {index s : ℕ → ℕ}
    (replay : ScheduledCanReplay (H.implicit _ H.solverReady reg step).endpoint E old index used)
    (hs : StrictMono s) (tick : t = index ∘ s) (requested : ℕ) :
    Nonempty (ScheduledTaylorExecution (used := used) (E := E)
      (X.line (used := used) step moderate uncut positive ht clock same) (X.slot w) r old s requested) := by
  have transverse := ScheduledTransverse.of_coordinate (D := D) (w := X.slot w) X.axis X.last X.center X.coordinate
  exact ScheduledTaylorLine.execute (used := used) (E := E)
    (X.line (used := used) step moderate uncut positive ht clock same)
    laws X.graph transverse form X.center X.coordinate calibrated
    replay hs tick requested

end Hilbert16.CleanRoom.Route.ScheduledTransverseInput
