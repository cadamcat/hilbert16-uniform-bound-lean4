import Hilbert16.PacketCalculus.EvaluationWindow
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.DiscardedFreeJets
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.CleanRoom.Room
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.CleanRoom.AnalyticProduct
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TupleJetBounds
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningTaylorCoefficient
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalWordSupports
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.FormalChildren
import Hilbert16.CleanRoom.LabelBandDomains
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteProductJetBounds
/-! # A single scale threshold on all owning rooms -/

noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Increase the numerical cutoffs on the logarithms already
in the family. The extra polynomial power gives a bound for
the actual real parts in every retained determination.
Source: `02-flags.tex:602–630`, `04-calculus.tex:46–77,632–652`. -/
theorem room_later_scale_threshold (tests : ControlledPacketTests F b R ι) (D : ℝ) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ tests.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j l z, j ≤ l → z ∈ ((tests.test i).geometry.room sign j).domain →
        H.Ready (tests.test i).path z.re →
        D ≤ (((tests.test i).geometry.determination sign j).scale l z).re := by
  let p := tests.bufferBound + 1
  let bound := max D ((p : ℝ) + p * (p : ℝ) * ((p : ℝ) + 1))
  let H : RateThreshold m := ⟨List.ofFn (fun j => (RateExpression.logarithm j,bound))⟩
  refine ⟨H,?_,?_⟩
  · intro e he
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨t,ht,eq⟩ := tests.logarithm_comparisons j
    exact ⟨t,ht,eq.symm⟩
  intro i sign j l z jl hz ready
  let T := tests.test i
  let x := T.path.referenceLog l z.re
  have large : bound ≤ x :=
    ready (.logarithm l,bound) (List.mem_ofFn.mpr ⟨l,rfl⟩)
  have pos : 1 < x := T.geometry.reference_positive sign j l z.re hz.1
  apply le_trans _ (T.geometry.retained_buffer sign j l z jl hz)
  apply (le_div_iff₀ (pow_pos (show 0 < 1+x by linarith) _)).mpr
  calc
    D * (1+x) ^ T.geometry.bufferPower ≤ (1+x) * (1+x) ^ tests.bufferBound :=
      mul_le_mul (by linarith [(le_max_left _ _).trans large])
        (pow_le_pow_right₀ (by linarith) (tests.buffer_bound i))
        (by positivity) (by linarith)
    _ = (1+x) ^ p := (pow_succ' _ _).symm
    _ ≤ Real.exp x := one_add_pow_le_exp_of_ge p (by linarith) ((le_max_right _ _).trans large)

end Hilbert16.CleanRoom.Calculation
