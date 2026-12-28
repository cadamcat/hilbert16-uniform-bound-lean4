import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.FamilyCapControl
/-! # Common numerical thresholds for unions of controlled tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint.FamilyCapControl

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- The member condition for a common choice of thresholds on a
collection of tests. The left endpoint remains the one of this test.
Source: 02-flags.tex:305–322,470–493 and 04-calculus.tex:46–57. -/
def At (U : Fin m → Fin m → Fin m → ℝ → ℝ) (t : PacketTest F n b R) : Prop :=
  ∀ d e c : Fin m, e.val = d.val + 1 → e < c → LeadingChild F d c →
    (∀ j, e ≤ j → j ≤ c → j ∈ Set.range F.freeNode) →
    ∀ ε : ℝ, 0 < ε → ∀ u, U d e c ε ≤ u → t.workingAnchor - R.backstep ≤ u →
      t.path.referenceLog e u - t.path.referenceLog c u ≤
        ε * Real.exp (t.path.referenceLog c u) ∧
      t.path.rate e u - t.path.rate c u ≤
        ε * Real.exp (t.path.referenceLog c u) * t.path.rate c u

/-- A common set of cap thresholds is precisely the extra comparison
needed to group these tests into a single family.
Source: 02-flags.tex:305–322,470–493 and 04-calculus.tex:46–57. -/
theorem iff_common (T : ι → PacketTest F n b R) :
    FamilyCapControl T ↔ ∃ U, ∀ i, At U (T i) := by
  constructor
  · intro h
    choose! U bound using h
    exact ⟨U, fun i d e c next lt lead free ε pos => bound d e c next lt lead free ε pos i⟩
  · rintro ⟨U, bound⟩ d e c next lt lead free ε pos
    exact ⟨U d e c ε, fun i => bound i d e c next lt lead free ε pos⟩

/-- For an all-free flag every threshold works.
Source: 02-flags.tex:305–322,470–487. -/
theorem at_all_free (U : Fin m → Fin m → Fin m → ℝ → ℝ) (t : PacketTest F n b R)
    (free : ∀ j, j ∈ Set.range F.freeNode) : At U t := by
  intro d _ _ _ _ lead
  exact (lead.1 (free d)).elim

end Hilbert16.Blueprint.FamilyCapControl
