import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FreeExtensionSaturation
import Hilbert16.FlagSequences.InitialPromotion
import Hilbert16.FlagSequences.PromotionSelection
/-!
# Protected saturation of actual ordinary promotion data

After inserting the logarithm and consuming the ordinary coordinate, all old
free scales survive saturation and the ordinary dimension does not increase.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- An actual initial promotion can be saturated with every old free node
protected and with no increase in ordinary dimension.
Source: 02-flags.tex:159–183. -/
theorem saturate_initial_ordinary_promotion {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {coordinate : Fin n} (hA : Saturated A.sequence)
    (E : InitialOrdinaryPromotion A coordinate) (hE : HeightSeparated E.flag.sequence) :
    ∃ D : RetainingExtension E.flag, Saturated D.flag.sequence ∧
      (∀ j, j ∈ Set.range F.freeNode →
        D.oldNode (E.oldNode j) ∈ Set.range D.signature.freeNode) ∧
      D.ordinaryCount ≤ n := by
  obtain ⟨D, hD, _, hfree, hbound⟩ := saturate_free_extension hA E.toFlagExtension hE
    E.old_free E.dependent_origin
  refine ⟨D, hD, hfree, ?_⟩
  have hbalance := E.dimension_balance
  omega

/-- Actual insertion, analytic coordinate removal, height selection and
protected saturation compose for every signed vanishing ordinary coordinate.
The retained extension still carries the exact initial recovery data.
Source: 02-flags.tex:159–188. -/
theorem saturated_ordinary_promotion_data {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (hA : Saturated A.sequence)
    (coordinate : Fin n) (sign : Bool)
    (hzero : Tendsto (fun q => A.ordinary q coordinate) atTop (𝓝 0))
    (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate) :
    ∃ (E : InitialOrdinaryPromotion A coordinate) (D : RetainingExtension E.flag),
      Saturated D.flag.sequence ∧
      (∀ j, j ∈ Set.range F.freeNode →
        D.oldNode (E.oldNode j) ∈ Set.range D.signature.freeNode) ∧
      D.ordinaryCount ≤ n := by
  obtain ⟨E, hE⟩ := heightSelected_initial_ordinary_promotion A coordinate sign hzero hsign
  obtain ⟨D, hD⟩ := saturate_initial_ordinary_promotion hA E hE
  exact ⟨E, D, hD⟩

#print axioms saturate_initial_ordinary_promotion
#print axioms saturated_ordinary_promotion_data

end Hilbert16.FlagSequences
