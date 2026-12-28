import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixBall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorAlignment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLeaves
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The independent product before the first graph of the lift -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {v : Fin t → Space (D.n + D.k) → ℝ}

variable {U : ScheduledPreparedEndpoint source} {used : Set (Space U.m)}

/-- At zero transverse coordinate the chart and its monomials
read the center solution at the retained ordinary and free
arguments. The clock comes from the calibrated samples of the
full lower calculation.
Source: `05-elimination.tex:233–245,254–269,307–332,387–400`. -/
structure ScheduledTaylorLine (L : ScheduledTaylorLeaves U D ν used)
    (axis : Fin D.n) (extra : ℕ) where
  ordinary : Fin U.n ↪ Fin D.n
  free : Fin U.k ↪o Fin D.k
  size : D.n = extra + U.n + 1
  shift : ∀ i, (ordinary i).val = extra + i.val
  clock : ℕ → ℕ
  strict : StrictMono clock
  maps : D.SendsBalls U (select ordinary free) clock
  center : U.NoCut
  uncut : D.NoCut
  positive : 0 < ν
  slots : ∀ i, ∀ᶠ x in D.sourceFilter,
    (D.slots (L.slot i)).value ∘ transverseCenter (Fin.castAdd D.k axis) =ᶠ[𝓝 x]
      (U.slots i).value ∘ select ordinary free
  powers : ∀ γ ∈ used, ∀ᶠ x in D.sourceFilter,
    monomialValue D.field (L.power γ) ∘ transverseCenter (Fin.castAdd D.k axis) =ᶠ[𝓝 x]
      monomialValue U.field γ ∘ select ordinary free

namespace ScheduledTaylorLine

variable {L : ScheduledTaylorLeaves U D ν used}
  {axis : Fin D.n} {extra : ℕ}
  (A₀ : ScheduledTaylorLine L axis extra)
  (S : ScheduledBatch D.chain v) (G : ScheduledRatioGraph S.history.endpoint (S.kept w) ν r)

include A₀ in
theorem size_after : G.result.n = extra + U.n := by
  have before := A₀.size
  have after : G.result.n + 1 = D.n := G.size
  omega

def ord : Fin U.n ↪ Fin G.result.n :=
  ⟨fun i => ⟨extra + i.val, by rw [A₀.size_after S G]; omega⟩,
    fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

theorem free_val (i : Fin U.k) : ((S.composite G).oldFree (A₀.free i)).val = (A₀.free i).val :=
  (G.free _).trans (congrArg Fin.val (S.frees _))

def retainedFree : Fin U.k ↪o Fin G.result.k :=
  OrderEmbedding.ofStrictMono (fun i => (S.composite G).oldFree (A₀.free i)) (by
    intro i j h
    change ((S.composite G).oldFree (A₀.free i)).val < ((S.composite G).oldFree (A₀.free j)).val
    rw [A₀.free_val S G, A₀.free_val S G]
    exact A₀.free.strictMono h)

theorem project (x : Space (G.result.n + G.result.k)) (hx : x ∈ G.result.field.core.realDomain) :
    select A₀.ordinary A₀.free ((S.composite G).map x) =
      select (A₀.ord S G) (A₀.retainedFree S G) x := by
  funext j
  induction j using Fin.addCases with
  | left i =>
    rw [select_ordinary, select_ordinary, S.composite_map]
    exact G.ordinary x (A₀.ord S G i) (A₀.ordinary i) (A₀.shift i).symm
  | right i =>
    rw [select_free, select_free]
    exact (S.composite G).free_input x hx _

theorem sends : G.result.SendsBalls U (select (A₀.ord S G) (A₀.retainedFree S G))
    (A₀.clock ∘ (S.composite G).subsequence) := by
  have good := G.uncut (S.uncut A₀.uncut)
  obtain ⟨i, mem⟩ := G.position
  have reach := G.result.chain.suffix_balls good
    ⟨_, i, G.chart.map, G.chart.subsequence, G.chart.strictMono⟩ mem
  have inputs := S.sends.comp reach G.chart.strictMono
  intro ε pos
  obtain ⟨δ, hδ, ball⟩ := A₀.maps.comp inputs (S.composite G).strictMono ε pos
  obtain ⟨r, hr, room⟩ := good.sourceBall
  refine ⟨min δ r, lt_min hδ hr, ?_⟩
  filter_upwards [room, ball] with a on test x hx
  rw [← A₀.project S G x (on (ScheduledPreparedEndpoint.sourceBall_mono (min_le_right _ _) a hx))]
  exact test (ScheduledPreparedEndpoint.sourceBall_mono (min_le_left _ _) a hx)

#print axioms size_after
#print axioms free_val
#print axioms project
#print axioms sends

end ScheduledTaylorLine
end Hilbert16.CleanRoom.Route
