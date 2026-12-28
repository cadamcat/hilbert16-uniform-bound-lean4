import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.ExplicitFamilyCaps
/-! # The cap estimate on a selection of path variations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint.FamilyCapControl

/-- A controlled variation over the selected free paths can change the
ordinary tests and the dependent logarithms. Its prescribed backstep
is covered by the original construction.
Source: 02-flags.tex:288–322,366–406,470–493 and 04-calculus.tex:46–57. -/
theorem of_variation {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} {A : FlagSequence F}
    {B : ℝ} {X : ExplicitFlagPaths A B} {J : ℕ}
    (sat : Saturated A) (V : ControlledPathVariations X J)
    (T : ι → PacketTest F n b R) (q : ι → ℕ)
    (same : ∀ i, (T i).path.freeLog = (V.path (q i)).freeLog)
    (anchors : ∀ i, (T i).path.anchor = (V.path (q i)).anchor)
    (allowance : R.backstep ≤ B) :
    FamilyCapControl T := by
  refine of_explicit sat X T q (fun i => (same i).trans (V.same_free _)) ?_
  intro i
  apply (X.backstep (q i)).trans_le
  rw [← V.same_anchor (q i), ← anchors i]
  exact sub_le_sub (T i).working_anchor_after_tuning allowance

end Hilbert16.Blueprint.FamilyCapControl
