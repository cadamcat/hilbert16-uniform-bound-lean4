import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BranchReplay
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Segment
/-! # The solved block inserted as a linear map, and widths read far out

A solve inserts the solved block after the old ordinary coordinates and
before the free ones. Written on the source block followed by the solved
block, this insertion is a coordinate map of norm at most one, so reading
a function through it does not increase its derivatives. The common-domain
replay uses widths in `(0, 1]` at every index; a scale that is eventually
there gives one after a shift of the index.
Source: `04-calculus.tex:675–687`, `05-elimination.tex:475–571`. -/

set_option autoImplicit false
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

theorem graphInsert_apply (z : Space ((n + k) + q)) :
    graphInsert n k q z = realOrdinaryGraphInput (sourceBlock z) (unknownBlock z) := by
  funext l
  refine Fin.addCases (fun l₁ => ?_) (fun l₂ => ?_) l
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) l₁
    · simp [graphInsert, graphIndex, realOrdinaryGraphInput, packetOrdinaryInput, sourceBlock]
    · simp [graphInsert, graphIndex, realOrdinaryGraphInput, unknownBlock]
  · simp [graphInsert, graphIndex, realOrdinaryGraphInput, packetFreeInput, sourceBlock]

theorem graphInsert_append (x : Space (n + k)) (v : Space q) :
    graphInsert n k q (Fin.append x v) = realOrdinaryGraphInput x v := by
  funext l
  refine Fin.addCases (fun l₁ => ?_) (fun l₂ => ?_) l
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) l₁
    · simp [graphInsert, graphIndex, realOrdinaryGraphInput, packetOrdinaryInput]
    · simp [graphInsert, graphIndex, realOrdinaryGraphInput]
  · simp [graphInsert, graphIndex, realOrdinaryGraphInput, packetFreeInput]

theorem norm_graphInsert_le : ‖graphInsert n k q‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun l => ?_
    simp only [graphInsert, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
    exact norm_le_pi_norm z _

theorem dist_graphInsert_le (z z' : Space ((n + k) + q)) :
    dist (graphInsert n k q z) (graphInsert n k q z') ≤ dist z z' := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact ((graphInsert n k q).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) norm_graphInsert_le)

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

/-- The scale read from a far index on, where it lies in `(0, 1]`. -/
def shiftedWidth (ρ : ℕ → ℝ) (q₀ : ℕ) (unit : ∀ q, q₀ ≤ q → 0 < ρ q ∧ ρ q ≤ 1)
    (lim : Tendsto ρ atTop (𝓝 0)) : NumericalWidth where
  value q := ρ (q + q₀)
  positive q := (unit (q + q₀) (Nat.le_add_left q₀ q)).1
  small q := (unit (q + q₀) (Nat.le_add_left q₀ q)).2
  tends_zero := lim.comp (tendsto_add_atTop_nat q₀)

theorem shiftedWidth_value (ρ : ℕ → ℝ) (q₀ : ℕ) (unit : ∀ q, q₀ ≤ q → 0 < ρ q ∧ ρ q ≤ 1)
    (lim : Tendsto ρ atTop (𝓝 0)) (q : ℕ) :
    (shiftedWidth ρ q₀ unit lim).value q = ρ (q + q₀) := rfl

/-- An eventual statement at the shifted indices holds eventually. -/
theorem eventually_of_shift {P : ℕ → Prop} {q₀ : ℕ} (h : ∀ᶠ q in atTop, P (q + q₀)) :
    ∀ᶠ q in atTop, P q := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine Filter.eventually_atTop.2 ⟨N + q₀, fun q hq => ?_⟩
  have e := hN (q - q₀) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at e

/-- An eventual statement holds eventually at the shifted indices. -/
theorem eventually_shift {P : ℕ → Prop} (q₀ : ℕ) (h : ∀ᶠ q in atTop, P q) :
    ∀ᶠ q in atTop, P (q + q₀) :=
  (tendsto_add_atTop_nat q₀).eventually h

end Shift

section Vector

variable {N q : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ}

/-- Componentwise comparisons on whole balls bound the derivatives of the
difference of the vector maps on smaller whole balls. -/
theorem NearIn.vector_ball {order A : ℕ} {f g : Fin q → ℕ → Space N → ℝ}
    (h : ∀ l, NearIn a ρ power (fun _ => univ) order A (f l) (g l))
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop, ∀ z ∈ ball (a i) (c * ρ i ^ power),
      (ContDiffAt ℝ order (fun y l => f l i y) z ∧ ContDiffAt ℝ order (fun y l => g l i y) z) ∧
      ∀ j ≤ order, ‖iteratedFDeriv ℝ j (fun y => (fun l => f l i y) - fun l => g l i y) z‖ ≤
        K * ρ i ^ A := by
  obtain ⟨c, K, hc, hK, ev⟩ := NearIn.uniform h nonneg
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [ev, nonneg] with i hi hρ z hz
  have mem : z ∈ region a ρ power (fun _ => univ) c i := ⟨hz, mem_univ _⟩
  have cf : ContDiffAt ℝ order (fun y l => f l i y) z :=
    contDiffAt_pi.2 fun l => (hi z mem l).1
  have cg : ContDiffAt ℝ order (fun y l => g l i y) z :=
    contDiffAt_pi.2 fun l => (hi z mem l).2.1
  refine ⟨⟨cf, cg⟩, fun j hj => ?_⟩
  have cd : ContDiffAt ℝ j (fun y => (fun l => f l i y) - fun l => g l i y) z :=
    (cf.sub cg).of_le (by exact_mod_cast hj)
  exact norm_iteratedFDeriv_pi_le cd (mul_nonneg hK.le (pow_nonneg hρ A))
    fun l => (hi z mem l).2.2 j hj

end Vector

#print axioms graphInsert_apply
#print axioms norm_graphInsert_le
#print axioms norm_iteratedFDeriv_comp_clm_le
#print axioms shiftedWidth
#print axioms eventually_of_shift
#print axioms NearIn.vector_ball

end Hilbert16.CleanRoom
