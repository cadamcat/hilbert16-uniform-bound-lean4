import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.SourceMargins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.SourceGapMargin
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Positive margins at all recursive polynomial source budgets -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

/- Source: 04-calculus.tex:280–304; 03-separation.tex:142–147.
Apply positiveSourceGapMargin_spec to polySourceGaps. For the last clause,
insert t and v using the two List.mem_flatMap witnesses, then insert the
singleton transition and the finite truncation child in transitionSourceGaps.
The exponent difference is measured from v.2.2, including recursive budgets.
-/
/-- The same finite positive margin applies at every recursive source budget.
Source: 04-calculus.tex:280–304; 03-separation.tex:142–147. -/
theorem polySourceMargin_spec {Tag : Type} {m n k s : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (R : PacketRequest m n k b) :
    0 < polySourceMargin A p R ∧ polySourceMargin A p R ≤ 1 ∧
      ∀ (t : TransitionRequest m), t ∈ R.transitions →
        ∀ (v : PacketPolynomial s × Space t.band.val × ℝ),
          v ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget →
          ∀ a ∈ (sourcePrefixTruncation (polyRawFamily A v.1).tree
            t.sign t.band v.2.1 v.2.2).terms,
            v.2.2 < a → polySourceMargin A p R ≤ a - v.2.2 := by
  have hmargin := positiveSourceGapMargin_spec (polySourceGaps A p R)
  rcases hmargin with ⟨hpos, hle, hbound⟩
  refine ⟨hpos, hle, ?_⟩
  intro t ht v hv a ha hlt
  apply hbound (a - v.2.2)
  · unfold polySourceGaps
    apply List.mem_flatMap.mpr
    refine ⟨t, ht, List.mem_flatMap.mpr ?_⟩
    refine ⟨v, hv, ?_⟩
    change a - v.2.2 ∈ transitionSourceGaps (polyRawFamily A v.1).tree
      [⟨t.sign, t.band, v.2.1, v.2.2⟩]
    unfold transitionSourceGaps
    apply List.mem_flatMap.mpr
    refine ⟨⟨t.sign, t.band, v.2.1, v.2.2⟩, ?_, ?_⟩
    · simp
    · exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩
  · exact sub_pos.mpr hlt

end Hilbert16.PacketCalculus
