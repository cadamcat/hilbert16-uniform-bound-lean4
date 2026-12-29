import Hilbert16.AdditiveA.DispersalPieces
import Hilbert16.LocalElimination.Source.MixedForwardRoom
import Hilbert16.RawPackets.WeightedCohortResponses
import Hilbert16.OneRateLayers.Stable.Pending.StableExtractedPackets
import Hilbert16.OneRateLayers.Dispersal
import Hilbert16.AdditiveA.Pending.PrefixPlanFits
import Hilbert16.AdditiveA.Pending.PrefixPlanItems
import Hilbert16.AdditiveA.Pending.PrefixPlanKeeps
import Hilbert16.RawPackets.ChargeCohortResponses
import Hilbert16.RawPackets.LayerCohortResponses
import Hilbert16.RawPackets.StableCohortResponses
/-! # Forward free rooms of chart-frame cohort sources -/

noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPackets Hilbert16.OneRateLayers Hilbert16.AdditiveA Hilbert16.MixedLayers
open Set Filter

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}

/-- The free room selected by the concrete cohort retains the forward
test tails of the parent chart. The same selection supplies the packets
on every fitting smaller frame. Source: 03-separation.tex:78–112;
04-calculus.tex:90–158; 11-counting.tex:838–871. -/
def ForwardFreeRoomCohort (A : PrimitiveFlagMap model C) (word : List (Fin a))
    (array : PairedArray m n b) : Prop :=
  ∃ (E₀ : FlagChartExtension C) (V₀ : Set (Space k)), IsOpen V₀ ∧
    (∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V₀) ∧
    (ForwardFreeSet F b C.freeDomain → ForwardFreeSet F b V₀) ∧
    ∀ E : FlagChartExtension C, E.Inside E₀ →
    ∀ V : Set (Space k), IsOpen V → V ⊆ V₀ →
      (∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) →
      ∃ Q : ChartFramePacket A word E V,
        Q.core.tree.array = array ∧
        (∀ t, Q.core.transitionDomains t = []) ∧
        (∀ x, Q.core.labelDomains x = []) ∧
        (∀ u, Q.core.useDomains u = []) ∧ ChartFrameCohortSource Q array

/-- Project the original cohort source using the same witnesses. -/
theorem ForwardFreeRoomCohort.cohortSource (h : ForwardFreeRoomCohort A word array) :
    ChartFramedWithCohortSource A word array := by
  obtain ⟨E, V, openV, reference, _, supply⟩ := h
  exact ⟨E, V, openV, reference, supply⟩

end Hilbert16.LocalElimination
