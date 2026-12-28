import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
/-! # Good columns inside a prescribed ready interval

The middle third of a ready interval leaves space for the two adjoining
windows of a good column. The band-window reads stay within the original
interval.
Source: `03-separation.tex:149–172`, `04-calculus.tex:101–127`. -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {n₁ : ℕ} {b₁ : Space n₁}
  {R₁ : PacketRequest m n₁ k b₁} {ι : Type}

/-- Read the good windows on the middle third of the actual ready interval.
The shorter window is the one used by the same weighted reply. -/
theorem MeetsCurves.goodColumn_in_readyInterval
    {Good : (ℂ → Fin k → ℂ) → Option (Fin m) → Set (Space (n + k))}
    {near : Set (ComplexSpace n)} {order : ℕ} {L Cw : ℝ} (nonneg : 0 ≤ L)
    (meets : MeetsCurves C Good near order (L / 3) Cw)
    (A : ControlledPacketTests F b₁ R₁ ι) (jets : order ≤ R₁.jetOrder) (taylor : order ≤ R₁.taylorOrder)
    (tuned : ∀ i, TunedFreeRules (A.test i).path)
    (box : Set (ComplexSpace n)) (compact : IsCompact box) (inside : box ⊆ near) (M : ℝ) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i (x : ℝ → Space n) (a : ℝ),
      (A.test i).geometry.commonStart < a →
      (∀ u ∈ Icc a (a + L), far.Ready (A.test i).path u ∧ RealCurveAt C (A.test i).path x box order M u) →
      ∃ u ∈ Icc a (a + L), GoodWindows (A.test i) Cw (Icc (u - L / 3) (u + L / 3))
        (freePathInput (A.test i).path x) (Good (A.test i).path.freeLog) u := by
  obtain ⟨far, common, columns⟩ := meets A jets taylor tuned box compact inside M
  refine ⟨far, common, fun i x a after ready => ?_⟩
  have start : (A.test i).geometry.commonStart < a + L / 3 - L / 3 := by linarith
  obtain ⟨u, middle, good⟩ := columns i x (a + L / 3) start fun v hv =>
    ready v ⟨by linarith [hv.1], by linarith [hv.2]⟩
  refine ⟨u, ⟨by linarith [middle.1], by linarith [middle.2]⟩, good.column, fun j hj active v hv close => ?_⟩
  exact good.window j hj active v ⟨by linarith [hv.1, middle.1], by linarith [hv.2, middle.2]⟩ close

#print axioms MeetsCurves.goodColumn_in_readyInterval

end Hilbert16.CleanRoom
