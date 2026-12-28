import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Finite growth indices of the displayed source children -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Each retained child indexes the finite growth constant. Its evaluation is
paid by its incoming fringe use. Source: 04-calculus.tex:291–313. -/
theorem displayedSourceChildRequest_child_mem
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    {a : ℝ} (ha : a ∈ (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
      t.sign t.band t.prefixValues t.budget).terms) :
    (t.sign, PacketLabel.child t.band t.prefixValues a) ∈
      (displayedSourceChildRequest F C γ scaleCoeff R).labels := by
  apply Finset.mem_union.mpr
  apply Or.inr
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  refine ⟨_, List.mem_flatMap.mpr ⟨t, ht, List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)⟩, rfl⟩

end Hilbert16.ExponentialMonomial
