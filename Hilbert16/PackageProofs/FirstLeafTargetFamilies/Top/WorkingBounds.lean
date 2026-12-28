import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.RootFamilyUniform
import Hilbert16.RootTargets.RootThreshold
/-!
# Original packet bounds above every working anchor

A family-wide offset and its existing anchor-clock comparison let one
finite threshold pass every working anchor. Strengthening the original
packet bounds to this threshold preserves their actual evaluations and
constant, while also imposing any existing finite comparison threshold.
Source: 03-separation.tex:91–112,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The original bounds can be strengthened to one threshold which
passes all working anchors and the prescribed finite comparisons. -/
theorem leaf_bounds_above_working_anchor (B : DifferentiatedPacketBounds A E)
    (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (M : ℝ) (offset : ∀ i, (A.test i).workingAnchor ≤ (A.test i).path.anchor + M)
    (clock : ∃ t ∈ A.threshold.comparisons, t.1 = RateExpression.sinceAnchor) :
    ∃ B' : DifferentiatedPacketBounds A E, B'.constant = B.constant ∧
      ∀ i u, B'.threshold.Ready (A.test i).path u →
        B.threshold.Ready (A.test i).path u ∧ H.Ready (A.test i).path u ∧
          (A.test i).workingAnchor ≤ u := by
  obtain ⟨tc, htc, heq⟩ := clock
  let H' : RateThreshold m :=
    ⟨B.threshold.comparisons ++ (H.comparisons ++ [(RateExpression.sinceAnchor, M)])⟩
  have hbase : ∀ i u, H'.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u :=
    fun _ _ hu e he => hu e (List.mem_append_left _ he)
  have hexpr : ∀ e ∈ H'.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact B.threshold_expressions e he
    · rcases List.mem_append.mp he with he | he
      · exact hH e he
      · have he' : e = (RateExpression.sinceAnchor, M) := List.mem_singleton.mp he
        subst e
        exact ⟨tc, htc, heq.symm⟩
  let B' := Hilbert16.RootTargets.differentiatedPacketBounds_of_stronger B H' hbase hexpr
  refine ⟨B', rfl, ?_⟩
  intro i u hu
  have hclock : M ≤ u - (A.test i).path.anchor :=
    hu (RateExpression.sinceAnchor, M)
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  exact ⟨hbase i u hu,
    fun e he => hu e (List.mem_append_right _ (List.mem_append_left _ he)),
    by linarith [offset i]⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
