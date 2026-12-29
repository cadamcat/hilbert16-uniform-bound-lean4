import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixSlot
/-! # The even sum on the physical center product -/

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

open Hilbert16.FlagSequences

def total (x : Space (n+1+k)) :=
  ∑ j ∈ Finset.range (p-1),
    ambientJet (List.replicate j (Fin.castAdd k (Fin.last n))) (Y i).value x ^
      (2 * (l / (p-j)))

theorem total_read (x : Space (n+1+k))
    (hx : x ∈ C.center.ambient.endpoint.field.core.realDomain) :
    (C.center.ambient.endpoint.slots (Fin.last (d+1)).castSucc).value x =
      total (Y := Y) (i := i) (p := p) (l := l) x := by
  have inside : x ∈ (C.sum.stored 0).core.realDomain := C.center.read.storedMap.admissible x hx
  refine (C.center.read.stored_old_value (Fin.last (d+1)) hx).trans ?_
  rw [C.sum.stored_result_value inside]
  simp only [value, eval_centerSum, eval_iterate_deriv, PacketFormula.eval, total]

def centerSum (x : Space (E.n+E.k)) :=
  total (Y := Y) (i := i) (p := p) (l := l) (R.mark.input x)

theorem center_slot (uncut : E.NoCut) :
    ∃ h : Fin (E.d+1), ∀ᶠ x in E.sourceFilter, ∀ᶠ y in 𝓝 x,
      (E.slots h).value y = R.centerSum y := by
  let j : Fin (C.center.ambient.endpoint.d+1) := (Fin.last (d+1)).castSucc
  obtain ⟨h, read⟩ := E.chain.suffix_slot R.position R.member (R.paired.slot j)
  have maps := (E.chain.suffix_balls uncut R.position R.member).tendsto_source R.position.strict
  refine ⟨h, ?_⟩
  filter_upwards [uncut.source_inside, maps.eventually R.readings] with x hx germ
  have an := (E.position_analytic R.member x hx).continuousAt
  filter_upwards [E.field.core.realDomain_open.mem_nhds hx, an.eventually germ] with y hy on
  exact (read _ hy).trans ((on.value j).trans (total_read (C := C) _ on.original))

theorem center_sum_hit (a : ℕ) :
    R.centerSum (E.anchors.point a) = scheduledSamples V.lower V.slot (R.clock a) := by
  have eq : R.mark.input (E.anchors.point a) = C.centerInput (V.selected (R.clock a)) :=
    (R.center a).trans (congrFun V.center _)
  rw [centerSum, eq]
  exact (C.read_sum _ (C.center.step.regime.admissible _)).symm

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
