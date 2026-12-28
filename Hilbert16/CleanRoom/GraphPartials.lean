import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BranchGraph
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedLinearSystem
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.LocalElimination.TestLaws
/-! # Differentiating the selected system at the graph

The equation indices of the actual solve determine both blocks
of the differential. Differentiating the zero identities gives
the linear system for each derivative of the selected branch.
Source: `04-calculus.tex:197–221,675–687,943–953`, `05-elimination.tex:319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

variable {n k q : ℕ}

theorem source_single (j : Fin n) (k : ℕ) :
    srcIncl n k (Pi.single j 1) = Pi.single (Fin.castAdd k j) 1 := by
  funext i
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · by_cases eq : t = j <;> simp [eq]
  · have ne : Fin.natAdd n t ≠ Fin.castAdd k j := by
      simp only [Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
      omega
    simp [ne]

theorem unknown_single (j : Fin k) (n : ℕ) :
    unkIncl n k (Pi.single j 1) = Pi.single (Fin.natAdd n j) 1 := by
  funext i
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · have ne : Fin.castAdd k t ≠ Fin.natAdd n j := by
      simp only [Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
      omega
    simp [ne]
  · by_cases eq : t = j <;> simp [eq]

theorem graphSource_ordinary (v : Space n) :
    graphSource n k q (srcIncl n k v) = srcIncl (n + q) k (srcIncl n q v) := by
  rw [graphSource_apply]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun t => ?_) (fun t => ?_) j <;>
      simp [realOrdinaryGraphInput, packetOrdinaryInput]
  · simp [realOrdinaryGraphInput, packetFreeInput]

theorem graphUnknown_ordinary (v : Space q) :
    graphUnknown n k q v = srcIncl (n + q) k (unkIncl n q v) := by
  rw [graphUnknown_apply]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun t => ?_) (fun t => ?_) j <;>
      simp [realOrdinaryGraphInput, packetOrdinaryInput]
  · simp [realOrdinaryGraphInput, packetFreeInput]

namespace Stage.Solution

variable {Tag : Type} {m d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {idx : Fin q → Fin (d + 1)} {ready : SolverReady Y} {reg : Regular Y idx}
  (J : Solution Y idx ready reg) {x : Space (n + k)}

def equationDerivative (x : Space (n + k)) : Space ((n + q) + k) →L[ℝ] Space q :=
  ContinuousLinearMap.pi fun i => fderiv ℝ (Y (idx i)).value (J.input x)

theorem input_derivative (hx : x ∈ (J.scalar 0).core.realDomain) (v : Space (n + k)) :
    fderiv ℝ J.input x v =
      graphSource n k q v + graphUnknown n k q (fderiv ℝ J.2.1.value x v) := by
  have branch := (J.2.1.analytic _ (J.source_of_scalar hx)).differentiableAt.hasFDerivAt
  have diff := (graphSource n k q).hasFDerivAt.add
    ((graphUnknown n k q).hasFDerivAt.comp x branch)
  have he : J.input = (fun y => graphSource n k q y + graphUnknown n k q (J.2.1.value y)) :=
    funext fun _ => (graphSource_add _ _).symm
  rw [he]
  exact DFunLike.congr_fun diff.fderiv v

theorem equation_partial (hx : x ∈ (J.scalar 0).core.realDomain) (v : Space (n + k)) :
    ((J.equationDerivative x).comp (graphUnknown n k q)) (fderiv ℝ J.2.1.value x v) =
      -(J.equationDerivative x (graphSource n k q v)) := by
  have vanishing : J.equationDerivative x (fderiv ℝ J.input x v) = 0 := by
    funext i
    have old : J.input x ∈ (Y (idx i)).core.realDomain :=
      (ready.2.2.2 _).symm.subset (J.actual 0 hx).1
    have h := ((Y (idx i)).analytic _ old).differentiableAt.hasFDerivAt.comp x
      (J.analytic hx).differentiableAt.hasFDerivAt
    have zero : (Y (idx i)).value ∘ J.input =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(J.scalar 0).core.realDomain_open.mem_nhds hx] with y hy
      exact J.equations_zero hy i
    have hd := zero.fderiv_eq (𝕜 := ℝ)
    rw [h.fderiv, fderiv_const_apply] at hd
    exact DFunLike.congr_fun hd v
  rw [J.input_derivative hx, map_add] at vanishing
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans vanishing)

#print axioms input_derivative
#print axioms equation_partial

end Stage.Solution
end Hilbert16.CleanRoom
