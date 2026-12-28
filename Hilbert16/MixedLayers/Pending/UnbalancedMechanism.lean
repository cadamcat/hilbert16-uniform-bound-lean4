import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
/-! # Admissibility of the two source mechanisms -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology BigOperators

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

/-- Both active source costs have exactly the cutoff admissibility required in their bands.
Source: `08-mixed.tex:1185–1214`. -/
theorem MixedUnbalancedGeometry.sourceMechanism_spec {A : PrimitiveFlagMap (.mixed S C) D}
    {dominant : Fin 2} (g : MixedUnbalancedGeometry A dominant) :
    ∀ (j : Fin m) node cos, g.sourceMechanism j.val = some (node, cos) →
      node < j ∧ node ∉ Set.range F.freeNode ∧ (∀ l, l < j → F.coefficient node l = 0) ∧
        ∀ l, cos = some l → j ≤ l := by
  intro j node cos hsource
  unfold MixedUnbalancedGeometry.sourceMechanism at hsource
  split at hsource
  · rename_i hprimary
    simp only [Option.some.injEq, Prod.mk.injEq] at hsource
    rcases hsource with ⟨rfl, rfl⟩
    have hjn : j.val ≤ (g.leadingNode (otherMixedClock dominant)).val := by omega
    have hjr : j.val ≤ g.ratioNode.val := by omega
    refine ⟨?_, g.leading_dependent dominant, ?_, ?_⟩
    · omega
    · intro l hl
      have hln : l < g.leadingNode (otherMixedClock dominant) := by
        omega
      have hlr : l < g.ratioNode := by
        omega
      have hrow := congrFun g.log_row_tie l
      change F.coefficient (g.leadingNode dominant) l =
        F.coefficient (g.leadingNode (otherMixedClock dominant)) l +
          F.coefficient g.ratioNode l at hrow
      rw [F.triangular _ _ (le_of_lt hln), F.triangular _ _ (le_of_lt hlr)] at hrow
      simpa using hrow
    · intro l hl
      have hq : g.leadingNode (otherMixedClock dominant) = l := Option.some.inj hl
      subst l
      exact Fin.le_iff_val_le_val.mpr hjn
  · split at hsource
    · rename_i hretired
      simp only [Option.some.injEq, Prod.mk.injEq] at hsource
      rcases hsource with ⟨rfl, rfl⟩
      have hjret : j.val ≤ g.retirementNode.val := by omega
      refine ⟨?_, g.ratio_dependent, ?_, ?_⟩
      · omega
      · intro l hl
        have hlret : l < g.retirementNode := by
          omega
        exact g.retirement_before l hlret
      · intro l hl
        simp at hl
    · simp at hsource

end Hilbert16.MixedLayers
