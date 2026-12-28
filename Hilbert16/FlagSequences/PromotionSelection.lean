import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.HeightDecisions
import Hilbert16.FlagSequences.InitialPromotion
import Hilbert16.FlagSequences.PromotionResidual
/-!
# Height selection after ordinary insertion

The actual initial promotion data survive further subsequence selection,
including the exact logarithmic recovery and dimension balance.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Select a later subsequence without losing any promotion datum.
Source: 02-flags.tex:17–23,159–188. -/
def InitialOrdinaryPromotion.reindex {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {coordinate : Fin n} (E : InitialOrdinaryPromotion A coordinate)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) : InitialOrdinaryPromotion A coordinate where
  toFlagExtension := {
    scaleCount := E.scaleCount
    freeCount := E.freeCount
    ordinaryCount := E.ordinaryCount
    signature := E.signature
    flag := restrictFlag E.flag σ hσ
    subsequence := E.subsequence ∘ σ
    strictMono := E.strictMono.comp hσ
    oldNode := E.oldNode
    old_scale := fun q i => E.old_scale (σ q) i
    old_dependent := E.old_dependent
    old_background := fun q i hi => E.old_background (σ q) i hi
    old_coefficient := E.old_coefficient
    no_new_old_terms := E.no_new_old_terms }
  old_free := E.old_free
  dependent_origin := E.dependent_origin
  dimension_balance := E.dimension_balance
  retainedOrdinary := E.retainedOrdinary
  retained_values := fun q i => E.retained_values (σ q) i
  exponent := E.exponent
  first := E.first
  first_positive := E.first_positive
  before_first := E.before_first
  residualLinear := E.residualLinear
  residualConstant := E.residualConstant
  logarithm := fun q => E.logarithm (σ q)

/-- Initial promotion supplies an actual height-selected free extension,
ready for saturation with protection of all old free scales.
Source: 02-flags.tex:159–183. -/
theorem heightSelected_initial_ordinary_promotion {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (coordinate : Fin n) (sign : Bool)
    (hzero : Tendsto (fun q => A.ordinary q coordinate) atTop (𝓝 0))
    (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate) :
    ∃ E : InitialOrdinaryPromotion A coordinate, HeightSeparated E.flag.sequence := by
  obtain ⟨E⟩ := initial_ordinary_promotion A coordinate sign hzero hsign
  obtain ⟨σ, hσ, hselected⟩ := exists_heightSeparated_subsequence E.flag.sequence
  exact ⟨E.reindex σ hσ, hselected⟩

#print axioms InitialOrdinaryPromotion.reindex
#print axioms heightSelected_initial_ordinary_promotion

end Hilbert16.FlagSequences
