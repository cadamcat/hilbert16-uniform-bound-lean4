import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The ordinary germ of a stored independent coordinate -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source}

/-- Identification throughout the common real product determines
the two signed limiting germs, in particular after a permutation.
Source: `04-calculus.tex:197–205,561–586`, `05-elimination.tex:233–245,264–281`. -/
theorem ScheduledTransverse.of_coordinate {w : Fin (D.d + 1)} (axis : Fin D.n)
    (last : axis.val + 1 = D.n) (center : D.b axis = 0)
    (reads : ∀ x ∈ D.field.core.realDomain, (D.slots w).value x = x (Fin.castAdd D.k axis)) :
    ScheduledTransverse D w := by
  let L : Space D.n →L[ℝ] ℝ := ContinuousLinearMap.proj axis
  obtain ⟨M⟩ := limit_of_positive (D.slots w) (D.chain.rawReady.1.complex w)
    (D.chain.solverReady.2.1 w)
  have read : EqOn (D.slots w).value (fun x => x (Fin.castAdd D.k axis)) (D.slots w).core.realDomain :=
    fun x hx => reads x ((D.chain.rawReady.2.2.2 w).subset hx)
  obtain ⟨r, hr, estimates⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := D.anchors) M
    (D.chain.rawReady.2.2.1 w) read
  have germ : M.value =ᶠ[𝓝 D.b] ⇑L := by
    filter_upwards [ball_mem_nhds _ hr] with t near
    have lim : Tendsto (fun _ : ℕ => t axis) atTop (𝓝 (M.value t)) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [estimates ε hε] with a h
      rw [Real.dist_eq]
      simpa only [Fin.append_left] using h t near
    exact tendsto_nhds_unique lim tendsto_const_nhds
  refine ⟨L, L.analyticAt _, axis, last, ?_, center, ?_⟩
  · intro side
    rw [M.zero_coefficient]
    apply Subtype.ext
    exact Germ.coe_eq.mpr (germ.mono fun _ eq => congrArg Complex.ofReal eq)
  · rw [L.fderiv]
    change (Pi.single axis (1 : ℝ) : Space D.n) axis ≠ 0
    simp

#print axioms ScheduledTransverse.of_coordinate

end Hilbert16.CleanRoom.Route
