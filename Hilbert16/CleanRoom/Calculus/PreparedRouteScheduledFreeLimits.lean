import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedGraphRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # Vanishing changes of the initial free inputs along a finite history -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedChain

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m k n d : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

private theorem same_free_limit (H : ScheduledPreparedChain source free Y B) {v u : ℕ → ℕ}
    (align : H.index ∘ v = H.index ∘ u) (i j : Fin k) (eq : i.val = j.val) :
    Tendsto (fun a => B.point (u a) (Fin.natAdd n j) - B.point (v a) (Fin.natAdd n i))
      atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr fun a => ?_
  rw [show v a = u a from H.strict.injective (congrFun align a), Fin.ext eq, sub_self]

/-- Every change of reference contributes an absolute increment tending
to zero. This applies also to the free inputs of previous promotions.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:84–98,138–155,387–400`. -/
theorem free_limit_at_initial (H : ScheduledPreparedChain source free Y B)
    {v u : ℕ → ℕ} (hv : StrictMono v)
    (align : H.index ∘ v = H.initial.chain.index ∘ u) (i : Fin k) :
    ∀ j : Fin H.initial.k, i.val = j.val →
      Tendsto (fun a => H.initial.anchors.point (u a) (Fin.natAdd H.initial.n j) -
        B.point (v a) (Fin.natAdd n i)) atTop (𝓝 0) := by
  induction H generalizing v with
  | start origin base recorded => exact same_free_limit (.start origin base recorded) align i
  | startRetested origin served => exact same_free_limit (.startRetested origin served) align i
  | @absorb Tag n d b Y B H f valid read positive ih =>
    intro j eq
    refine (ih (read.storedMap.strictMono.comp hv) align j eq).congr fun a => ?_
    have point : read.storedMap.anchors.point (v a) = B.point (read.storedMap.subsequence (v a)) :=
      read.storedMap.exact_hit _
    rw [point]
    rfl
  | @move Tag n l d b c Y B H M step ih =>
    intro j eq
    refine (ih (step.strict.comp hv) align j eq).congr fun a => ?_
    have point : packetFreeInput (step.regime.point (v a)) =
        packetFreeInput (B.point (step.clock (v a))) := by
      change packetFreeInput (step.along.choose.point (v a)) = _
      rw [step.along.choose_spec]
      exact funext (M.free_sample (B.point ∘ step.clock) (v a))
    exact congrArg (_ - ·) (congrFun point i).symm
  | narrow _ _ _ _ _ ih => exact ih hv align
  | @implicit Tag n d q b c Y B H idx ready reg step ih =>
    intro j eq
    refine (ih (step.strict.comp hv) align j eq).congr fun a => ?_
    have point : packetFreeInput (step.regime.point (v a)) =
        packetFreeInput (B.point (step.clock (v a))) := by
      rw [step.regime_point]
      funext l
      exact Fin.append_right (fun z : Fin n => B.point (step.clock (v a)) (Fin.castAdd k (Fin.castAdd q z)))
        (packetFreeInput (B.point (step.clock (v a)))) l
    exact congrArg (_ - ·) (congrFun point i).symm
  | @adjust Tag n d b Y B H offset small frozen ok ih =>
    intro j eq
    have delta : Tendsto (fun a => offset (v a) (Fin.natAdd n i)) atTop (𝓝 0) :=
      tendsto_pi_nhds.mp (small.comp hv.tendsto_atTop) (Fin.natAdd n i)
    have limit := (ih hv align j eq).sub delta
    rw [sub_zero] at limit
    refine limit.congr fun a => ?_
    rw [ok.choose_spec]
    exact (sub_add_eq_sub_sub _ _ _).symm
  | subsequence _ t ht ih => exact ih (ht.comp hv) align

#print axioms free_limit_at_initial

end Hilbert16.CleanRoom.ScheduledPreparedChain
