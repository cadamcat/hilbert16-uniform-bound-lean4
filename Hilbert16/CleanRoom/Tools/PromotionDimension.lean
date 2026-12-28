import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PromotedFloor
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.FreeExtensionSaturation
import Hilbert16.FlagSequences.InitialPromotion
import Hilbert16.FlagSequences.OrdinaryPromotion
import Hilbert16.FlagSequences.PromotionSelection
/-! Conservation of the independent degrees in the scalar
promotion, before attaching the primitive packet tests.
Source: `02-flags.tex:159–188`, `05-elimination.tex:836–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPromotion

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n) (δ : NumericalWidth)

/-- The selected promotion has exactly one more independent degree
than the original chart when the vanishing coordinate was added
as a numerical floor. The public promotion result alone gives only
an ordinary dimension inequality; use the actual initial and
protected-saturation certificates to retain the dimension equality. -/
theorem balanced_promotion (sat : Saturated A.sequence) :
    ∃ R : OrdinaryPromotion (withFloor A δ) (Fin.last n) true,
      R.ordinaryCount + R.freeCount = n + k + 1 := by
  let B := withFloor A δ
  have small : Tendsto (fun q => B.ordinary q (Fin.last n)) atTop (nhds 0) := by
    simpa only [B,withFloor,addOrdinary,Fin.snoc_last] using δ.tends_zero
  have sign : ∀ q, 0 < lateralSign true * B.ordinary q (Fin.last n) := by
    intro q
    simpa [B,withFloor,addOrdinary,lateralSign] using δ.positive q
  obtain ⟨E,he⟩ := heightSelected_initial_ordinary_promotion B (Fin.last n) true small sign
  obtain ⟨D,saturated,balance,keep,bound⟩ := saturate_free_extension (A := B) sat E.toFlagExtension he E.old_free E.dependent_origin
  have initial := E.dimension_balance
  have dim : D.ordinaryCount ≤ n + 1 := by omega
  refine ⟨ordinaryPromotionOfSaturatedExtension E D saturated keep dim true sign,?_⟩
  change D.ordinaryCount + D.freeCount = n + k + 1
  omega

#print axioms balanced_promotion

end Hilbert16.CleanRoom.FloorPromotion
