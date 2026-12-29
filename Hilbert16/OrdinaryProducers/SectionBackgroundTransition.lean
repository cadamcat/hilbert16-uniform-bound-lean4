import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.OrdinaryProducers.SectionTransition
/-!
# Background transition formulas on the pulled core

Mirrors the transition-formula algebra (`SectionTransition.lean`) with the
head raw atom replaced by the background atom and child raws by zero-child
background-raw atoms. The logarithm factor is unchanged. These supply the
formula half of the uniform background transition record.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Hilbert16.Blueprint
open Set

variable {n k : ℕ}

/-- The atoms of a normalization formula are the current logarithms. -/
theorem mem_normalization_atoms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (ν : Space m) (c : PacketAtom C) :
    c ∈ (PacketFormula.normalization sign j ν).atoms ↔
      ∃ i, c = PacketAtom.logarithm sign j i := by
  unfold PacketFormula.normalization
  simp only [PacketFormula.atoms, formula_sum_atoms, List.mem_map,
    List.mem_ofFn]
  constructor
  · rintro ⟨_f, ⟨i, rfl⟩, hcf⟩
    refine ⟨i, ?_⟩
    simpa [PacketFormula.atoms] using hcf
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, by simp [PacketFormula.atoms]⟩

/-- Pointwise value of a normalization: exp of the weighted log sum. -/
theorem normalization_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (ν : Space m) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν).eval v x =
      Complex.exp (∑ i, (ν i : ℂ) *
        Complex.exp (v (PacketAtom.logarithm sign j i) x)) := by
  unfold PacketFormula.normalization
  simp only [PacketFormula.eval, formula_sum_eval, List.map_ofFn,
    List.sum_ofFn]
  congr 1

end Hilbert16.OrdinaryProducers
