import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.DefinableMetric
import Hilbert16.Preparation.Statements
/-!
# Definability of fiberwise closure and frontiers

The closures of the individual fibers of a definable family form a
definable family. The nearby-point formula copies the fixed parameter
coordinates and quantifies only over the moving coordinates.
Intersecting the closures of a fiber and its complement gives the
family of actual fiber frontiers.
-/

namespace Hilbert16.Preparation

open Set

/-- Fiberwise closure preserves definability uniformly in the fixed parameters. -/
theorem GloballySubanalytic.fiberClosure {k n : ℕ}
    {S : Set (Space (k + n))} (hS : GloballySubanalytic S) :
    GloballySubanalytic {z : Space (k + n) |
      (fun j : Fin n => z (Fin.natAdd k j)) ∈
        _root_.closure {y : Space n |
          Fin.append (fun i : Fin k => z (i.castAdd n)) y ∈ S}} := by
  let t := k + n
  let d := (t + 1) + n
  let a : Fin n → Fin d := fun j => (Fin.natAdd k j).castSucc.castAdd n
  let b : Fin n → Fin d := fun j => Fin.natAdd (t + 1) j
  let c : Fin k → Fin d := fun i => (i.castAdd n).castSucc.castAdd n
  let q : Fin (k + n) → Fin d := Fin.append c b
  let r : Fin d := (Fin.last t).castAdd n
  let T : Set (Space d) := {w |
    (fun j => w (q j)) ∈ S ∧ ∀ j, |w (a j) - w (b j)| < w r}
  have hT : GloballySubanalytic T :=
    (hS.coordinatePreimage q).inter (GloballySubanalytic.coordinateBox a b r)
  have hq (v : Space (t + 1)) (y : Space n) :
      (fun j => Fin.append v y (q j)) =
        Fin.append (fun i : Fin k => Fin.init v (i.castAdd n)) y := by
    ext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [q, Fin.append_left, c, Fin.init]
    · simp only [q, Fin.append_right, b]
  have hTappend (v : Space (t + 1)) (y : Space n) :
      Fin.append v y ∈ T ↔
        Fin.append (fun i : Fin k => Fin.init v (i.castAdd n)) y ∈ S ∧
          ∀ j, |Fin.init v (Fin.natAdd k j) - y j| < v (Fin.last t) := by
    change ((fun j => Fin.append v y (q j)) ∈ S ∧
      ∀ j, |Fin.append v y (a j) - Fin.append v y (b j)| < Fin.append v y r) ↔ _
    rw [hq]
    simp only [a, b, r, Fin.append_left, Fin.append_right, Fin.init]
  have hE : GloballySubanalytic {v : Space (t + 1) |
      ∃ y : Space n,
        Fin.append (fun i : Fin k => Fin.init v (i.castAdd n)) y ∈ S ∧
          ∀ j, |Fin.init v (Fin.natAdd k j) - y j| < v (Fin.last t)} := by
    convert hT.exists_block (n := t + 1) (m := n) using 1
    ext v
    exact (exists_congr fun y => hTappend v y).symm
  have hpos : GloballySubanalytic {v : Space (t + 1) | 0 < v (Fin.last t)} := by
    simpa only [MvPolynomial.eval_X] using
      GloballySubanalytic.polynomial (MvPolynomial.X (Fin.last t))
  let U : Set (Space (t + 1)) :=
    {v | 0 < v (Fin.last t)}ᶜ ∪
      {v | ∃ y : Space n,
        Fin.append (fun i : Fin k => Fin.init v (i.castAdd n)) y ∈ S ∧
          ∀ j, |Fin.init v (Fin.natAdd k j) - y j| < v (Fin.last t)}
  have hU : GloballySubanalytic U := hpos.compl.union hE
  convert hU.forall_block (n := t) (m := 1) using 1
  ext z
  change ((fun j : Fin n => z (Fin.natAdd k j)) ∈
    _root_.closure {y : Space n |
      Fin.append (fun i : Fin k => z (i.castAdd n)) y ∈ S}) ↔
        ∀ v : Space 1, Fin.append z v ∈ U
  rw [Metric.mem_closure_iff]
  change (∀ ε > 0, ∃ y : Space n,
    Fin.append (fun i : Fin k => z (i.castAdd n)) y ∈ S ∧
      dist (fun j : Fin n => z (Fin.natAdd k j)) y < ε) ↔
    ∀ v : Space 1, (¬0 < Fin.append z v (Fin.last t)) ∨
      ∃ y : Space n,
        Fin.append (fun i : Fin k => Fin.init (Fin.append z v) (i.castAdd n)) y ∈ S ∧
          ∀ j, |Fin.init (Fin.append z v) (Fin.natAdd k j) - y j| <
            Fin.append z v (Fin.last t)
  simp only [t, Fin.append_right_eq_snoc, Fin.init_snoc, Fin.snoc_last]
  constructor
  · intro hz v
    by_cases hv : 0 < v 0
    · right
      obtain ⟨y, hy, hzy⟩ := hz (v 0) hv
      refine ⟨y, hy, ?_⟩
      have hc := (dist_pi_lt_iff hv).mp hzy
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hc
    · exact Or.inl hv
  · intro hz ε hε
    rcases hz (fun _ : Fin 1 => ε) with hbad | ⟨y, hy, hclose⟩
    · exact False.elim (hbad hε)
    · refine ⟨y, hy, (dist_pi_lt_iff hε).mpr ?_⟩
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hclose

/-- Fiber frontiers form a definable family uniformly in the fixed parameters. -/
theorem GloballySubanalytic.fiberFrontier {k n : ℕ}
    {S : Set (Space (k + n))} (hS : GloballySubanalytic S) :
    GloballySubanalytic {z : Space (k + n) |
      (fun j : Fin n => z (Fin.natAdd k j)) ∈
        _root_.frontier {y : Space n |
          Fin.append (fun i : Fin k => z (i.castAdd n)) y ∈ S}} := by
  have hcl := hS.fiberClosure (k := k) (n := n)
  have hcc := hS.compl.fiberClosure (k := k) (n := n)
  convert hcl.inter hcc using 1
  ext z
  change ((fun j : Fin n => z (Fin.natAdd k j)) ∈
    _root_.frontier {y : Space n |
      Fin.append (fun i : Fin k => z (i.castAdd n)) y ∈ S}) ↔
    ((fun j : Fin n => z (Fin.natAdd k j)) ∈
      _root_.closure {y : Space n |
        Fin.append (fun i : Fin k => z (i.castAdd n)) y ∈ S}) ∧
    ((fun j : Fin n => z (Fin.natAdd k j)) ∈
      _root_.closure {y : Space n |
        Fin.append (fun i : Fin k => z (i.castAdd n)) y ∈ Sᶜ})
  rw [frontier_eq_closure_inter_closure]
  rfl

/-- The union of finitely many planar fiber frontiers is a definable family. -/
theorem GloballySubanalytic.planeFiberFrontiers {k M : ℕ}
    (S : Fin M → Set (Space (k + 2)))
    (hS : ∀ i, GloballySubanalytic (S i)) :
    GloballySubanalytic {w : Space (k + 2) | ∃ i : Fin M,
      (fun j : Fin 2 => w (Fin.natAdd k j)) ∈
        _root_.frontier
          (planeFiber (S i) (fun a : Fin k => w (a.castAdd 2)))} := by
  have hi (i : Fin M) : GloballySubanalytic {w : Space (k + 2) |
      (fun j : Fin 2 => w (Fin.natAdd k j)) ∈
        _root_.frontier
          (planeFiber (S i) (fun a : Fin k => w (a.castAdd 2)))} := by
    exact (hS i).fiberFrontier (k := k) (n := 2)
  convert GloballySubanalytic.iUnion hi using 1
  ext w
  simp only [mem_ofPred_eq, mem_iUnion]

end Hilbert16.Preparation
