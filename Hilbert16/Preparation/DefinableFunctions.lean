import Mathlib.Algebra.MvPolynomial.Rename
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.Statements
/-!
# Polynomial operations on definable functions

Coordinate substitutions and polynomial combinations of finitely many
scalar functions preserve restricted analytic definability on their domain.
-/

namespace Hilbert16.Preparation

open Set

/-- Pullback along a coordinate map preserves definability of a scalar function. -/
theorem GloballySubanalyticOn.coordinatePreimage {m n : ℕ}
    {B : Set (Space n)} {f : Space n → ℝ}
    (hf : GloballySubanalyticOn B f) (r : Fin n → Fin m) :
    GloballySubanalyticOn {x : Space m | (fun j => x (r j)) ∈ B}
      (fun x => f (fun j => x (r j))) := by
  simpa only [GloballySubanalyticOn, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last,
    Function.comp_def, Fin.init] using
    GloballySubanalytic.snocCoordinatePreimage hf
      (fun j => (r j).castSucc) (Fin.last m)

/-- Each coordinate function on a definable domain is definable. -/
theorem GloballySubanalyticOn.coordinate {n : ℕ} {B : Set (Space n)}
    (hB : GloballySubanalytic B) (i : Fin n) :
    GloballySubanalyticOn B (fun x => x i) := by
  have heq : GloballySubanalytic {z : Space (n + 1) |
      z (Fin.last n) = z i.castSucc} := by
    simpa only [MvPolynomial.eval_X] using
      GloballySubanalytic.polynomial_eq (MvPolynomial.X (Fin.last n))
        (MvPolynomial.X i.castSucc)
  exact (hB.coordinatePreimage Fin.castSucc).inter heq

/-- A polynomial combination of finitely many definable scalar functions is definable. -/
theorem GloballySubanalyticOn.polynomialCombination {n N : ℕ}
    {B : Set (Space n)} (hB : GloballySubanalytic B)
    (f : Fin N → Space n → ℝ) (hf : ∀ i, GloballySubanalyticOn B (f i))
    (p : MvPolynomial (Fin N) ℝ) :
    GloballySubanalyticOn B (fun x => MvPolynomial.eval (fun i => f i x) p) := by
  classical
  let d := n + 1 + N
  let xidx : Fin n → Fin d := fun j => j.castSucc.castAdd N
  let tidx : Fin d := (Fin.last n).castAdd N
  let yidx : Fin N → Fin d := fun i => i.natAdd (n + 1)
  have hfi (i : Fin N) : GloballySubanalytic {w : Space d |
      (w ∘ xidx) ∈ B ∧ w (yidx i) = f i (w ∘ xidx)} := by
    simpa only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using
      GloballySubanalytic.snocCoordinatePreimage (hf i) xidx (yidx i)
  have hfunctions : GloballySubanalytic {w : Space d |
      ∀ i : Fin N, (w ∘ xidx) ∈ B ∧ w (yidx i) = f i (w ∘ xidx)} := by
    simpa only [Finset.mem_univ, forall_const] using
      GloballySubanalytic.forall_finset (Finset.univ : Finset (Fin N)) (fun i _ => hfi i)
  have hvalue : GloballySubanalytic {w : Space d |
      w tidx = MvPolynomial.eval (w ∘ yidx) p} := by
    simpa only [MvPolynomial.eval_X, MvPolynomial.eval_rename] using
      GloballySubanalytic.polynomial_eq (MvPolynomial.X tidx) (MvPolynomial.rename yidx p)
  let T : Set (Space d) := {w |
    (∀ i : Fin N, (w ∘ xidx) ∈ B ∧ w (yidx i) = f i (w ∘ xidx)) ∧
      w tidx = MvPolynomial.eval (w ∘ yidx) p}
  have hT : GloballySubanalytic T := hfunctions.inter hvalue
  have hTappend (z : Space (n + 1)) (y : Space N) :
      Fin.append z y ∈ T ↔
        (∀ i : Fin N, Fin.init z ∈ B ∧ y i = f i (Fin.init z)) ∧
          z (Fin.last n) = MvPolynomial.eval y p := by
    change ((∀ i : Fin N, (Fin.append z y ∘ xidx) ∈ B ∧
      (Fin.append z y) (yidx i) = f i (Fin.append z y ∘ xidx)) ∧
      (Fin.append z y) tidx = MvPolynomial.eval (Fin.append z y ∘ yidx) p) ↔ _
    simp only [Function.comp_def, xidx, tidx, yidx, Fin.append_left, Fin.append_right]
    rfl
  have hdomain : GloballySubanalytic {z : Space (n + 1) | Fin.init z ∈ B} :=
    hB.coordinatePreimage Fin.castSucc
  have hgraph : GloballySubanalytic {z : Space (n + 1) |
      Fin.init z ∈ B ∧ ∃ y : Space N, Fin.append z y ∈ T} :=
    hdomain.inter (hT.exists_block (n := n + 1) (m := N))
  unfold GloballySubanalyticOn
  convert hgraph using 1
  ext z
  constructor
  · rintro ⟨hz, ht⟩
    refine ⟨hz, (fun i => f i (Fin.init z)), (hTappend z _).mpr ?_⟩
    exact ⟨fun _ => ⟨hz, rfl⟩, ht⟩
  · rintro ⟨hz, y, hy⟩
    obtain ⟨hfunctions, hvalue⟩ := (hTappend z y).mp hy
    have hyeq : y = fun i => f i (Fin.init z) := funext fun i => (hfunctions i).2
    exact ⟨hz, by simpa only [hyeq] using hvalue⟩

end Hilbert16.Preparation
