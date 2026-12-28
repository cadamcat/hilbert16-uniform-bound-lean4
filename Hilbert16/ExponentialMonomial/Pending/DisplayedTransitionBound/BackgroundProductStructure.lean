import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundIncrementValue
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundFoldCount
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundFoldOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateArgument
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductCoefficients
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Formal background products and their actual smooth representatives -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem BandExpansion.backgroundProduct_scaleProducts {d : ℕ} (K : BandChildren m d)
    (M : ℝ) (τ : TaylorTerm m d) (ls : List (Fin m)) :
    TaylorSeries.ScaleProducts F (BandExpansion.backgroundProduct K M τ ls) := by
  induction ls with
  | nil => exact TaylorSeries.ScaleProducts.one
  | cons l ls ih => exact ((BandExpansion.backgroundFactor_scaleProducts K M τ l).mul ih).truncate M

theorem BandExpansion.backgroundFactor_factorsWithin_deep {d : ℕ} (K : BandChildren m d)
    (M : ℝ) (τ : TaylorTerm m d) (l : Fin m) (parents : List (TaylorTerm m d)) :
    TaylorSeries.FactorsWithin (deepChildFactorSet K parents) (BandExpansion.backgroundFactor K M τ l) := by
  intro p hp f hf
  exact Finset.mem_union_left _ (BandExpansion.backgroundFactor_factorsWithin K M τ l p hp f hf)

theorem BandExpansion.backgroundProduct_factorsWithin_deep {d : ℕ} (K : BandChildren m d)
    (M : ℝ) (τ : TaylorTerm m d) (ls : List (Fin m)) (parents : List (TaylorTerm m d)) :
    TaylorSeries.FactorsWithin (deepChildFactorSet K parents) (BandExpansion.backgroundProduct K M τ ls) := by
  intro p hp f hf
  exact Finset.mem_union_left _ (BandExpansion.backgroundProduct_factorsWithin K M τ ls p hp f hf)

/-- Smoothness of the actual adjacent increment on the intersection. -/
theorem backgroundRoomIncrement_smooth {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m}
    (hnext : j.val + 1 < m) (l : Fin m) (s : CurrentRoom C sign j)
    (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩) :
    ContDiffOn ℝ (⊤ : ℕ∞) (backgroundRoomIncrement hnext l s S) (s.domain ∩ S.domain) :=
  ((currentRoom_background_value_smooth s l).mono inter_subset_left).sub
    ((currentRoom_background_value_smooth S l).mono inter_subset_right)

/-- The exact product of actual scalar background exponentials. -/
def backgroundRoomProduct {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m}
    (hnext : j.val + 1 < m) (τ : TaylorTerm m j.val) (s : CurrentRoom C sign j)
    (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩) (ls : List (Fin m))
    (x : ComplexSpace (n + k)) : ℂ :=
  (ls.map fun l => Complex.exp ((τ.background l : ℂ) * backgroundRoomIncrement hnext l s S x)).prod

theorem backgroundRoomProduct_smooth {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m}
    (hnext : j.val + 1 < m) (τ : TaylorTerm m j.val) (s : CurrentRoom C sign j)
    (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩) (ls : List (Fin m)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (backgroundRoomProduct hnext τ s S ls) (s.domain ∩ S.domain) := by
  apply list_prod_contDiffOn_local
  intro l _
  exact (contDiffOn_const.mul (backgroundRoomIncrement_smooth hnext l s S)).cexp

/-- The full actual background product and the rate-only multiplier
recombine into the original positive exponent. -/
theorem backgroundRoomProduct_mul_root {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m}
    (hnext : j.val + 1 < m) (τ : TaylorTerm m j.val) (s : CurrentRoom C sign j)
    (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩) (x : ComplexSpace (n + k)) :
    backgroundRoomProduct hnext τ s S (List.finRange m) x *
      Complex.exp (positiveRoomExponent hnext (BandExpansion.rateOnlyTerm τ) s S x) =
      Complex.exp (positiveRoomExponent hnext τ s S x) := by
  have hb : backgroundRoomProduct hnext τ s S (List.finRange m) x =
      Complex.exp (∑ l, (τ.background l : ℂ) * backgroundRoomIncrement hnext l s S x) := by
    rw [backgroundRoomProduct, ← Fin.prod_univ_def, ← Complex.exp_sum]
  rw [hb, ← Complex.exp_add]
  congr 1
  simp [positiveRoomExponent, BandExpansion.rateOnlyTerm, sub_eq_add_neg]

end Hilbert16.ExponentialMonomial
