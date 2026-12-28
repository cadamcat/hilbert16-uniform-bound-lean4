import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableExponentPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
/-!
# The first index of the inverse leading clock

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private theorem stableFlagFirstIndex_eq_find {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν = Nat.find h := by
  classical
  rw [flagFirstIndex, dite_eq_left h]

private theorem stableFlagFirstIndex_lt_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν < m := by
  rw [stableFlagFirstIndex_eq_find h]
  exact (Nat.find_spec h).1

private theorem stableFlagFirstIndex_ne_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    ν ⟨flagFirstIndex ν, stableFlagFirstIndex_lt_of_exists h⟩ ≠ 0 := by
  have hidx : (⟨flagFirstIndex ν, stableFlagFirstIndex_lt_of_exists h⟩ : Fin m) =
      ⟨Nat.find h, (Nat.find_spec h).1⟩ := Fin.ext (stableFlagFirstIndex_eq_find h)
  rw [hidx]
  exact (Nat.find_spec h).2

/- Proof sketch. The leading node `i` has a nonzero clock coefficient, so it is dependent
(`(stablePrimary A).primary_logs`); the signature row of a dependent node is lexicographically positive with first index
`> i` (`F.leading` / the dependent-node fields of `FlagSignature`; equivalently `stableExponent_positive A 2`, whose
exponent is `F.coefficient i`, gives a nonzero row, so `flagFirstIndex < m`), and rows of dependent nodes vanish at nodes
`≤ i` (triangularity). `flagFirstIndex` is the least index with a nonzero entry (`Nat.find`). -/
/-- The first index of the inverse leading clock lies strictly between the leading node and `m`. -/
theorem stableInverseIndex_bounds {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D) :
    (stableLeadNode A).val < stableInverseIndex A ∧ stableInverseIndex A < m := by
  have hpos : 0 < (stablePrimary A).coefficient (stableLeadNode A) := stableLeadCoeff_pos A
  have hdep : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs (stableLeadNode A) hpos.ne'
  obtain ⟨j₀, hij, hjpos, hjzero⟩ := F.leading (stableLeadNode A) hdep
  have hex : ∃ l : ℕ, ∃ hl : l < m, F.coefficient (stableLeadNode A) ⟨l, hl⟩ ≠ 0 :=
    ⟨j₀.val, j₀.isLt, by simpa using hjpos.ne'⟩
  constructor
  · dsimp only [stableInverseIndex]
    by_contra hnot
    have hle : flagFirstIndex (F.coefficient (stableLeadNode A)) ≤ (stableLeadNode A).val :=
      Nat.le_of_not_lt hnot
    have hlt : (⟨flagFirstIndex (F.coefficient (stableLeadNode A)),
        stableFlagFirstIndex_lt_of_exists hex⟩ : Fin m) < j₀ :=
      Fin.lt_def.mpr (lt_of_le_of_lt hle (Fin.lt_def.mp hij))
    exact stableFlagFirstIndex_ne_of_exists hex (hjzero _ hlt)
  · dsimp only [stableInverseIndex]
    exact stableFlagFirstIndex_lt_of_exists hex

end Hilbert16.OneRateLayers
