import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.SourceMargins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.SourceGapMargin
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Positive margins for the displayed source truncations -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/- Source: 04-calculus.tex:299–304,315–354; 03-separation.tex:142–147.
Apply positiveSourceGapMargin_spec to the actual transitionSourceGaps list.
Insert the requested transition with List.mem_flatMap, then the truncation
child with List.mem_map and Finset.mem_toList. Positivity is the strict
budget inequality; no estimate on the number of terms is needed.
-/
/-- Every extra displayed source child retains the request's finite margin.
Source: 04-calculus.tex:299–304,315–354; 03-separation.tex:142–147. -/
theorem displayedSourceMargin_spec {Tag : Type} {m n k : ℕ}
    (F : FlagSignature m k) {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) :
    0 < displayedSourceMargin F C γ scaleCoeff R ∧
      displayedSourceMargin F C γ scaleCoeff R ≤ 1 ∧
      ∀ (t : TransitionRequest m), t ∈ R.transitions →
        ∀ a ∈ (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
          t.sign t.band t.prefixValues t.budget).terms,
          t.budget < a → displayedSourceMargin F C γ scaleCoeff R ≤ a - t.budget := by
  have h := positiveSourceGapMargin_spec
    (transitionSourceGaps (displayedPacketTree F C γ scaleCoeff) R.transitions)
  refine ⟨h.1, h.2.1, ?_⟩
  intro t ht a ha hlt
  exact h.2.2 (a - t.budget)
    (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩⟩)
    (sub_pos.mpr hlt)

end Hilbert16.ExponentialMonomial
