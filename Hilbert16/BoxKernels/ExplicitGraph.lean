import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
/-!
# Regular graphs of explicit analytic branches

An analytic map on an open base is already a regular graph: its equation
records the adjoined coordinates, and the derivative in those coordinates is
the identity.
Source: 11-counting.tex:315–430.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set
open scoped Topology

theorem firstBlock_append {n q : ℕ} (x : Space n) (y : Space q) :
    Hilbert16.Graphs.firstBlockCLM n q (Fin.append x y) = x := by
  funext i
  simp [Hilbert16.Graphs.firstBlockCLM]

theorem lastBlock_append {n q : ℕ} (x : Space n) (y : Space q) :
    Hilbert16.Graphs.lastBlockCLM n q (Fin.append x y) = y := by
  funext j
  simp [Hilbert16.Graphs.lastBlockCLM]

/-- The graph equation of an explicit branch: the adjoined block minus the
branch of the original block. -/
def explicitArgumentEquation {n q : ℕ} (branch : Space n → Space q) :
    Space (n + q) → Space q :=
  fun z => Hilbert16.Graphs.lastBlockCLM n q z -
    branch (Hilbert16.Graphs.firstBlockCLM n q z)

/-- An analytic branch on an open base, packaged as a regular graph. -/
def explicitArgumentGraph {n q : ℕ} (U : Set (Space n)) (hU : IsOpen U)
    (branch : Space n → Space q) (hbranch : AnalyticOnNhd ℝ branch U) :
    RegularGraph n q where
  base := U
  base_open := hU
  branch := branch
  branch_analytic := hbranch
  equation := explicitArgumentEquation branch
  ambient := {z | Hilbert16.Graphs.firstBlockCLM n q z ∈ U}
  ambient_open := hU.preimage (Hilbert16.Graphs.firstBlockCLM n q).continuous
  equation_analytic := by
    apply AnalyticOnNhd.sub
    · exact (Hilbert16.Graphs.lastBlockCLM n q).analyticOnNhd _
    · exact hbranch.comp ((Hilbert16.Graphs.firstBlockCLM n q).analyticOnNhd _)
        (fun z hz => hz)
  tied := by
    intro x hx
    refine ⟨?_, ?_⟩
    · change Hilbert16.Graphs.firstBlockCLM n q (Fin.append x (branch x)) ∈ U
      rw [firstBlock_append]
      exact hx
    · simp [explicitArgumentEquation, firstBlock_append, lastBlock_append]
  regular := by
    intro x hx
    have hrestrict : (fun y => explicitArgumentEquation branch (Fin.append x y)) =
        fun y => y - branch x := by
      funext y
      simp [explicitArgumentEquation, firstBlock_append, lastBlock_append]
    have hidderiv : fderiv ℝ (fun y : Space q => y - branch x) (branch x) =
        ContinuousLinearMap.id ℝ (Space q) :=
      (hasFDerivAt_sub_const (𝕜 := ℝ) (x := branch x) (branch x)).fderiv
    rw [hrestrict, hidderiv]
    change Function.Bijective (fun y : Space q => y)
    exact Function.bijective_id
  unique := by
    intro x hx y hy hzero
    have hval : y - branch x = 0 := by
      simpa [explicitArgumentEquation, firstBlock_append, lastBlock_append] using hzero
    exact sub_eq_zero.mp hval

/-- An analytic branch on an open base is the branch of a regular graph. -/
theorem explicit_argument_graph {n q : ℕ} (U : Set (Space n)) (hU : IsOpen U)
    (branch : Space n → Space q) (hbranch : AnalyticOnNhd ℝ branch U) :
    ∃ G : RegularGraph n q, G.base = U ∧ ∀ x ∈ U, G.branch x = branch x :=
  ⟨explicitArgumentGraph U hU branch hbranch, rfl, fun _ _ => rfl⟩

#print axioms firstBlock_append
#print axioms lastBlock_append
#print axioms explicitArgumentGraph
#print axioms explicit_argument_graph

end Hilbert16.BoxKernels
