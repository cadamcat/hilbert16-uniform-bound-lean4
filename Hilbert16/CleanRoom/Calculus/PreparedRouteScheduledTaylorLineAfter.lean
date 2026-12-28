import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorAlignment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLeaves
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLine
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Reading the center chart after the transverse graph -/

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

namespace ScheduledTaylorLine

variable {L : ScheduledTaylorLeaves U D ν used}
  {axis : Fin D.n} {extra : ℕ}
  (A₀ : ScheduledTaylorLine L axis extra)
  (S : ScheduledBatch D.chain v) (G : ScheduledRatioGraph S.history.endpoint (S.kept w) ν r)


theorem base (i : Fin U.n) : G.result.b (A₀.ord S G i) = U.b i := by
  let R := G.result
  have samples := (A₀.sends S G).near_samples
  have limit := samples.tendsto_source (A₀.strict.comp (S.composite G).strictMono)
  have left := tendsto_pi_nhds.mp R.anchors.ordinary_converges (A₀.ord S G i)
  have right := tendsto_pi_nhds.mp (U.source_ordinary.comp limit) i
  exact tendsto_nhds_unique left (right.congr fun a => select_ordinary _ _ _ _)

theorem read_after {f : Space (D.n+D.k) → ℝ} {g : Space (U.n+U.k) → ℝ}
    (read : ∀ᶠ x in D.sourceFilter, f =ᶠ[𝓝 x] g ∘ select A₀.ordinary A₀.free) :
    ∀ᶠ x in G.result.sourceFilter,
      f ∘ (S.composite G).map =ᶠ[𝓝 x] g ∘ select (A₀.ord S G) (A₀.retainedFree S G) := by
  have good := G.uncut (S.uncut A₀.uncut)
  filter_upwards [good.source_inside, (S.inputs G A₀.uncut).eventually read] with x hx before
  have here := before.comp_tendsto ((S.composite G).analytic x hx).continuousAt
  filter_upwards [here, G.result.field.core.realDomain_open.mem_nhds hx] with y eq hy
  exact eq.trans (congrArg g (A₀.project S G y hy))

/-- The selected input positions of the receiving chart and the
clock of the stored polynomials give the alignment needed to apply
the chronological induction.
Source: `05-elimination.tex:233–245,254–269,307–332`. -/
def alignment : ScheduledTaylorAlignment L S G axis extra where
  ordinary := A₀.ord S G
  free := A₀.retainedFree S G
  size := A₀.size_after S G
  shift := fun _ => rfl
  base := A₀.base S G
  clock := A₀.clock ∘ (S.composite G).subsequence
  strict := A₀.strict.comp (S.composite G).strictMono
  maps := A₀.sends S G
  center := A₀.center
  uncut := A₀.uncut
  positive := A₀.positive
  slots := fun i => A₀.read_after S G (g := (U.slots i).value) (A₀.slots i)
  powers := fun γ h => A₀.read_after S G (g := monomialValue U.field γ) (A₀.powers γ h)

#print axioms base
#print axioms read_after
#print axioms alignment

end ScheduledTaylorLine
end Hilbert16.CleanRoom.Route
