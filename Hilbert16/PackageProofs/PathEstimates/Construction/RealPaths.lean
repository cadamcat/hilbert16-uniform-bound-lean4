import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCap
import Hilbert16.PackageProofs.PathEstimates.Construction.Blocks
import Mathlib.Data.Real.Basic
/-!
# Real formulas of the selected paths

On the forward range after `anchor - B`, the real logarithms of a controlled
variation of the explicit paths are given by the continuation rules at free
nodes and by the triangular relations with the varied backgrounds at
dependent nodes.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

theorem complex_exp_iterate_ofReal (n : ℕ) (x : ℝ) :
    (Complex.exp^[n]) (x : ℂ) = ((Real.exp^[n]) x : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, Complex.ofReal_exp]

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} (V : ControlledPathVariations X J)

section Formulas

variable {q : ℕ} {l : Fin k} {u : ℝ}

end Formulas

/-! ### Transfer of derivatives through identities on the range -/

theorem iteratedDeriv_eq_of_eqOn {f g : ℝ → ℝ} {s : ℝ} (h : ∀ t, s < t → f t = g t) (n : ℕ)
    {u : ℝ} (hu : s < u) : iteratedDeriv n f u = iteratedDeriv n g u := by
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [Ioi_mem_nhds hu] with t ht using h t ht

end Hilbert16.PackageProofs.PathEstimates
