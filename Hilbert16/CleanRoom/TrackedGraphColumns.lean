import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BranchGraph
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphPartials
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveRegular
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedLinearSystem
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingPartials
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common ordinary limit of a graph column

At each tracking sequence evaluate the same system at its selected
graph. The partials in the unknown block tend to the invertible
ordinary Jacobian. Thus its column solve has the same limit on all
such sequences, including the independent anchors.
Source: `04-calculus.tex:197–221,356–402,675–687`, `05-elimination.tex:319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

variable {T Tag : Type} {m₀ k₀ n₀ m n k q d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {u : Space q}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  {idx : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}
  (J : Stage.Solution Y idx ready reg)

include H in
theorem solved_column (j : Fin n) :
    ∃ w : Space q, ∀ {y : ℕ → Space (n + k)} {s : ℕ → ℕ},
      Tracks B.point (Fin.append b u) (J.input ∘ y) s →
      (∀ᶠ i in atTop, y i ∈ (J.scalar 0).core.realDomain) →
      Tendsto (fun t => fderiv ℝ J.2.1.value (y t) (Pi.single (Fin.castAdd k j) 1)) atTop (𝓝 w) := by
  obtain ⟨L, hl, coeff, _, bij⟩ := show Stage.Regular Y idx from reg
  let D := fderiv ℝ (fun x => L (Fin.append b x)) u
  let c : Space q := fun i =>
    fderiv ℝ (fun x => L x i) (Fin.append b u) (Pi.single (Fin.castAdd q j) 1)
  refine ⟨D.inverse (-c), ?_⟩
  intro y s tr inside
  let e : Space (n + k) := Pi.single (Fin.castAdd k j) 1
  let M := fun t => J.equationDerivative (y t)
  have old := inside.mono fun _ hy => (J.actual 0 hy).1
  have column (i : Fin q) (l : Fin (n + q)) :
      Tendsto (fun t => M t (Pi.single (Fin.castAdd k l) 1) i) atTop
        (𝓝 (fderiv ℝ (fun x => L x i) (Fin.append b u) (Pi.single l 1))) :=
    H.tendsto_partial_tracking (idx i) l (analyticAt_pi_iff.mp hl i) (coeff i true).symm tr old
  refine tendsto_linear_solution (A := fun t => (M t).comp (graphUnknown n k q))
    (v := fun t => -(M t (graphSource n k q e))) bij ?_ ?_ ?_
  · intro i l
    simp only [ContinuousLinearMap.comp_apply, graphUnknown_ordinary, unknown_single,
      source_single, D, solved_jacobian_entry hl]
    exact column i _
  · have eq : graphSource n k q e =
        Pi.single (Fin.castAdd k (Fin.castAdd q j)) 1 := by
      unfold e
      rw [← source_single j k, graphSource_ordinary, source_single, source_single]
    simp only [eq]
    exact (tendsto_pi_nhds.mpr fun i => column i (Fin.castAdd q j)).neg
  · exact inside.mono fun _ hy => J.equation_partial hy e

include H in
theorem graph_column (j : Fin n) :
    ∃ w : Space (n + q), ∀ {y : ℕ → Space (n + k)} {s : ℕ → ℕ},
      Tracks B.point (Fin.append b u) (J.input ∘ y) s →
      (∀ᶠ i in atTop, y i ∈ (J.scalar 0).core.realDomain) →
      Tendsto (fun t => srcIncl n q (Pi.single j 1) +
        unkIncl n q (fderiv ℝ J.2.1.value (y t) (Pi.single (Fin.castAdd k j) 1))) atTop (𝓝 w) := by
  obtain ⟨w, hw⟩ := H.solved_column J j
  refine ⟨srcIncl n q (Pi.single j 1) + unkIncl n q w, fun tr inside => ?_⟩
  exact tendsto_const_nhds.add (((unkIncl n q).continuous.tendsto _).comp (hw tr inside))

#print axioms solved_column
#print axioms graph_column

end Hilbert16.CleanRoom.StageHistory
