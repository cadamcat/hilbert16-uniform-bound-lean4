import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Positive exponent margins for finite source truncations -/

noncomputable section

namespace Hilbert16.Blueprint

open Classical in
/-- The minimum of one and the positive entries of a finite list.
Source: 04-calculus.tex:299–304; 03-separation.tex:142–147. -/
def positiveSourceGapMargin (gaps : List ℝ) : ℝ :=
  (gaps.filter fun a => decide (0 < a)).foldl min 1

/-- Exponent differences from the budget in every canonical source truncation.
Source: 04-calculus.tex:292–304. -/
def transitionSourceGaps {m n : ℕ} {b : Space n} (T : PacketTree m n b)
    (transitions : List (TransitionRequest m)) : List ℝ :=
  transitions.flatMap fun t =>
    (sourcePrefixTruncation T t.sign t.band t.prefixValues t.budget).terms.toList.map
      fun a => a - t.budget

end Hilbert16.Blueprint
