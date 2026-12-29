import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Hilbert16.Preparation.DefinableCoordinates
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

end Hilbert16.Preparation
