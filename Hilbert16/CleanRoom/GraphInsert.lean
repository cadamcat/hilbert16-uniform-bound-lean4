import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.EliminationNumerics.ReplayMap
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.RegionCalculus
/-! # The solved block inserted as a linear map, and widths read far out

A solve inserts the solved block after the old ordinary coordinates and
before the free ones. Written on the source block followed by the solved
block, this insertion is a coordinate map of norm at most one, so reading
a function through it does not increase its derivatives. The common-domain
replay uses widths in `(0, 1]` at every index; a scale that is eventually
there gives one after a shift of the index.
Source: `04-calculus.tex:675–687`, `05-elimination.tex:475–571`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

section Insert

variable {n k q : ℕ}

/-- The position of each graph coordinate among the source block (ordinary,
then free) followed by the solved block. -/
def graphIndex (n k q : ℕ) : Fin ((n + q) + k) → Fin ((n + k) + q) :=
  Fin.addCases
    (Fin.addCases (fun i => Fin.castAdd q (Fin.castAdd k i)) (fun j => Fin.natAdd (n + k) j))
    (fun l => Fin.castAdd q (Fin.natAdd n l))

/-- The insertion of the solved block, on the source block followed by the
solved block. -/
def graphInsert (n k q : ℕ) : Space ((n + k) + q) →L[ℝ] Space ((n + q) + k) :=
  ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (graphIndex n k q l)

theorem graphInsert_append (x : Space (n + k)) (v : Space q) :
    graphInsert n k q (Fin.append x v) = realOrdinaryGraphInput x v := by
  funext l
  refine Fin.addCases (fun l₁ => ?_) (fun l₂ => ?_) l
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) l₁
    · simp [graphInsert, graphIndex, realOrdinaryGraphInput, packetOrdinaryInput]
    · simp [graphInsert, graphIndex, realOrdinaryGraphInput]
  · simp [graphInsert, graphIndex, realOrdinaryGraphInput, packetFreeInput]

end Insert

/-- A derivative of a map read along a linear map of norm at most one is no
larger than that of the map. -/
theorem norm_iteratedFDeriv_comp_clm_le {a b c : ℕ} (g : Space a →L[ℝ] Space b)
    (hg : ‖g‖ ≤ 1) {H : Space b → Space c} {S : Set (Space b)} (hS : IsOpen S) {o : ℕ}
    (hH : ContDiffOn ℝ o H S) {x : Space a} (hx : g x ∈ S) {j : ℕ} (hj : j ≤ o) :
    ‖iteratedFDeriv ℝ j (H ∘ g) x‖ ≤ ‖iteratedFDeriv ℝ j H (g x)‖ := by
  have hS' : IsOpen (g ⁻¹' S) := hS.preimage g.continuous
  have e := g.iteratedFDerivWithin_comp_right hH hS.uniqueDiffOn hS'.uniqueDiffOn hx
    (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_of_isOpen j hS' hx, iteratedFDerivWithin_of_isOpen j hS hx] at e
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hg

section Shift

end Shift

section Vector

variable {N q : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ}

end Vector

end Hilbert16.CleanRoom
