import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.Statements
/-!
# Definable coordinate neighborhoods

Coordinate boxes are finite conjunctions of polynomial inequalities.
Their definability supplies the distance conditions used in formulas
for closure and fiberwise closure.
Quantification over positive radii and nearby points then gives
definability of metric closure.
Intersections of the closures of a set and its complement give
definability of frontiers.
-/

namespace Hilbert16.Preparation

open Set

/-- A box comparing two coordinate blocks with a coordinate radius is definable. -/
theorem GloballySubanalytic.coordinateBox {n m : ℕ}
    (a b : Fin n → Fin m) (r : Fin m) :
    GloballySubanalytic
      {z : Space m | ∀ j, |z (a j) - z (b j)| < z r} := by
  have hj (j : Fin n) :
      GloballySubanalytic {z : Space m | |z (a j) - z (b j)| < z r} := by
    have hl := GloballySubanalytic.polynomial_lt
      (-MvPolynomial.X r) (MvPolynomial.X (a j) - MvPolynomial.X (b j))
    have hu := GloballySubanalytic.polynomial_lt
      (MvPolynomial.X (a j) - MvPolynomial.X (b j)) (MvPolynomial.X r)
    convert hl.inter hu using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, map_neg, map_sub,
      MvPolynomial.eval_X, abs_lt]
  simpa only [Finset.mem_univ, forall_const] using
    GloballySubanalytic.forall_finset (Finset.univ : Finset (Fin n))
      (p := fun j z => |z (a j) - z (b j)| < z r) (fun j _ => hj j)

/-- The closure of a definable set is definable. -/
theorem GloballySubanalytic.closure {n : ℕ} {S : Set (Space n)}
    (hS : GloballySubanalytic S) : GloballySubanalytic (closure S) := by
  let d := (n + 1) + n
  let a : Fin n → Fin d := fun j => j.castSucc.castAdd n
  let b : Fin n → Fin d := fun j => Fin.natAdd (n + 1) j
  let r : Fin d := (Fin.last n).castAdd n
  let T : Set (Space d) := {w |
    (fun j => w (b j)) ∈ S ∧ ∀ j, |w (a j) - w (b j)| < w r}
  have hT : GloballySubanalytic T :=
    (hS.coordinatePreimage b).inter (GloballySubanalytic.coordinateBox a b r)
  have hTappend (z : Space (n + 1)) (y : Space n) :
      Fin.append z y ∈ T ↔
        y ∈ S ∧ ∀ j, |Fin.init z j - y j| < z (Fin.last n) := by
    change ((fun j => Fin.append z y (b j)) ∈ S ∧
      ∀ j, |Fin.append z y (a j) - Fin.append z y (b j)| < Fin.append z y r) ↔ _
    simp only [a, b, r, Fin.append_left, Fin.append_right, Fin.init]
  have hE : GloballySubanalytic {z : Space (n + 1) |
      ∃ y ∈ S, ∀ j, |Fin.init z j - y j| < z (Fin.last n)} := by
    convert hT.exists_block (n := n + 1) (m := n) using 1
    ext z
    exact (exists_congr fun y => hTappend z y).symm
  have hpos : GloballySubanalytic {z : Space (n + 1) | 0 < z (Fin.last n)} := by
    simpa only [MvPolynomial.eval_X] using
      GloballySubanalytic.polynomial (MvPolynomial.X (Fin.last n))
  let U : Set (Space (n + 1)) :=
    {z | 0 < z (Fin.last n)}ᶜ ∪
      {z | ∃ y ∈ S, ∀ j, |Fin.init z j - y j| < z (Fin.last n)}
  have hU : GloballySubanalytic U := hpos.compl.union hE
  convert hU.forall_block (n := n) (m := 1) using 1
  ext x
  rw [Metric.mem_closure_iff]
  simp only [U, mem_ofPred_eq, mem_union, mem_compl_iff,
    Fin.append_right_eq_snoc, Fin.init_snoc, Fin.snoc_last]
  constructor
  · intro hx v
    by_cases hv : 0 < v 0
    · right
      obtain ⟨y, hy, hxy⟩ := hx (v 0) hv
      refine ⟨y, hy, ?_⟩
      have hc := (dist_pi_lt_iff hv).mp hxy
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hc
    · exact Or.inl hv
  · intro hx ε hε
    rcases hx (fun _ : Fin 1 => ε) with hbad | ⟨y, hy, hclose⟩
    · exact False.elim (hbad hε)
    · refine ⟨y, hy, (dist_pi_lt_iff hε).mpr ?_⟩
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hclose

/-- The frontier of a definable set is definable. -/
theorem GloballySubanalytic.frontier {n : ℕ} {S : Set (Space n)}
    (hS : GloballySubanalytic S) : GloballySubanalytic (frontier S) := by
  rw [frontier_eq_closure_inter_closure]
  exact hS.closure.inter hS.compl.closure

end Hilbert16.Preparation
