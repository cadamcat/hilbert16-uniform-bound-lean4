import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Elimination.AbsoluteClosure
import Hilbert16.Blueprint.FiniteSelection
import Hilbert16.Blueprint.Interfaces.FiniteSelectionRotation
import Hilbert16.Blueprint.Interfaces.FiniteSelectionScaling
import Hilbert16.Blueprint.Interfaces.MatchingCount
import Hilbert16.Blueprint.Interfaces.ProjectionCount
import Hilbert16.Blueprint.Matching.Assembly.MatchingSystems
import Hilbert16.Challenge
/-! # Assembly of the uniform bound from the matching and dynamical packages -/

noncomputable section

namespace Hilbert16.Blueprint

/-- The matching systems have a degree-uniform hyperbolic count in the square.
Source: 11-counting.tex:1000–1017. -/
theorem hyperbolic_square_bound (d : ℕ) : HyperbolicSquareBound d := by
  obtain ⟨A, hzero⟩ := Packages.matching_systems d
  exact Packages.matching_count A (fun i =>
    Packages.projection_count (A.system i) (A.regular i) (hzero i))

/-- Uniform boundedness follows from bounds on arbitrary finite selections,
using spatial scaling and a common small rotation.
Source: 11-counting.tex:1019–1036. -/
theorem main : Statement := by
  classical
  intro d
  obtain ⟨B, hB⟩ := hyperbolic_square_bound d
  refine ⟨B, ?_⟩
  intro V hV
  apply encard_le_of_finset_bound (limitCycles V) B
  intro S hS
  obtain ⟨a, R, hR, hdegree, hinjective, hscaled⟩ :=
    Packages.finite_selection_scaling d V S hV hS
  let S' : Finset (Set Plane) := S.image (fun C => inverseScale a R '' C)
  have hcard : S'.card = S.card := Finset.card_image_of_injective S hinjective
  have hcycles : ∀ C ∈ S', IsLimitCycle (rescale V a R) C ∧ C ⊆ square := by
    intro C hC
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
    exact hscaled D hD
  obtain ⟨μ, T, hμ, hμsmall, hrotdegree, hcount, hT⟩ :=
    Packages.finite_selection_rotation d (rescale V a R) S' 1 hdegree hcycles zero_lt_one
  have hsub : (T : Set (Set Plane)) ⊆ hyperbolicCyclesInSquare (rotate (rescale V a R) μ) :=
    fun C hC => hT C hC
  have hbound : (T.card : ℕ∞) ≤ B := by
    calc
      (T.card : ℕ∞) = (T : Set (Set Plane)).encard :=
        (Set.encard_coe_eq_coe_finsetCard T).symm
      _ ≤ (hyperbolicCyclesInSquare (rotate (rescale V a R) μ)).encard :=
        Set.encard_le_encard hsub
      _ ≤ B := hB _ hrotdegree
  have hnat : T.card ≤ B := ENat.natCast_le_natCast.mp hbound
  rw [hcard] at hcount
  exact hcount.trans hnat

end Hilbert16.Blueprint
