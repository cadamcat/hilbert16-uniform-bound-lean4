import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRoutePassiveRootTest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # An independent input for the bounded transverse ratio -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source}

/-- The bounded ratio is centered by its limiting constant. Insert
the remaining passive argument at the very start of the actual
calculation, including after previous corrections.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,387–400,750–767`. -/
theorem ScheduledCurrentRetest.passive_ratio (current : ScheduledCurrentRetest D)
    (u : ℕ → ℝ) (c : ℝ) (limit : Tendsto u atTop (𝓝 c)) :
    ∃ (S : FlagSaturation (packetOrdinaryFlag D.field.core D.anchors))
      (f : Fin D.k ↪o Fin S.freeCount) (W : ScheduledCurrentChart D S f)
      (j : Fin W.result.n),
      S.subsequence = id ∧ W.result.n = 1 + D.n ∧ W.result.m = D.m ∧ W.result.k = D.k ∧
      j.val = 0 ∧ W.result.b j = 0 ∧ j ∉ range W.paired.ordinary ∧
      ∀ a, c + packetOrdinaryInput (W.result.anchors.point a) j = u (W.selected a) := by
  let O := packetOrdinaryFlag D.field.core D.anchors
  let x (a : ℕ) : Space 1 := fun _ => u a - c
  have small : Tendsto x atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa only [sub_self, x, Pi.zero_apply] using limit.sub_const c
  let S := preparedLeadingPassiveSaturation O D.anchors.flag_saturated id strictMono_id x small
  let f := (OrderIso.refl (Fin D.k)).toOrderEmbedding
  obtain ⟨W⟩ := current S f
    (preparedLeadingPassiveSaturation_eligible O D.anchors.flag_saturated id strictMono_id x small)
  have size : W.result.n = 1 + D.n := W.size
  let j : Fin W.result.n := ⟨0, by omega⟩
  have new : j ∉ range W.paired.ordinary := by
    rintro ⟨i, hi⟩
    have old := W.history.2.1.1 i
    rw [hi] at old
    have zero : j.val = 0 := rfl
    omega
  have reads (a : ℕ) : packetOrdinaryInput (W.result.anchors.point a) j = u (W.selected a) - c := by
    refine (W.addedOrdinary a j (Fin.castAdd D.n (0 : Fin 1)) rfl ?_).trans ?_
    · change 0 < 1 + D.n - D.n
      omega
    · exact Fin.append_left (x (W.selected a)) (O.ordinary (W.selected a)) 0
  have tends : Tendsto (fun a => packetOrdinaryInput (W.result.anchors.point a) j) atTop (𝓝 0) :=
    ((tendsto_pi_nhds.mp small 0).comp W.strict.tendsto_atTop).congr fun a => (reads a).symm
  have base := tendsto_nhds_unique (tendsto_pi_nhds.mp W.result.anchors.ordinary_converges j) tends
  exact ⟨S, f, W, j, rfl, size, W.start.signature.1, W.start.signature.2.1, rfl, base, new,
    fun a => by rw [reads]; ring⟩

#print axioms ScheduledCurrentRetest.passive_ratio

end Hilbert16.CleanRoom.Route
