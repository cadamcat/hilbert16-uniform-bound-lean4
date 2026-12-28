import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Blocks
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealBlockEnd
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealBoundary
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealCapped
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealDependent
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealFree
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
/-!
# Real control of every node

Downward induction over the nodes, using the rule at each free node and the
triangular relation at each dependent node.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}
variable [FirstZero V]

theorem good_step (hA : Saturated A) (hS : 1 ≤ S) (hSJ : S ≤ J) (i : Fin m)
    (hg : ∀ j, i < j → Good V S j) : Good V S i := by
  by_cases hfree : i ∈ Set.range F.freeNode
  · obtain ⟨l, rfl⟩ := hfree
    by_cases hlast : (F.freeNode l).val + 1 = m
    · exact good_last hlast
    · have h : (F.freeNode l).val + 1 < m := by have := (F.freeNode l).isLt; omega
      by_cases hn : succNode (F.freeNode l) h ∈ Set.range F.freeNode
      · obtain ⟨next, hnext⟩ := hn
        have hnextv : (F.freeNode next).val = (F.freeNode l).val + 1 := by rw [hnext]; rfl
        have hlt : F.freeNode l < F.freeNode next := by
          rw [hnext]; exact succNode_lt _ h
        by_cases hcap : ∃ d c, CapOwner A (F.freeNode l) d c
        · obtain ⟨d, c, hc⟩ := hcap
          exact good_capped hnextv hc (hg _ hlt) (hg _ hc.2.2.1)
        · exact good_uncapped hnextv hcap (hg _ hlt)
      · exact good_boundary hS h hn hg
  · have h : i.val + 1 < m := by
      by_contra hlast
      exact hfree (last_mem_range (by have := i.isLt; omega))
    by_cases hn : succNode i h ∈ Set.range F.freeNode
    · exact dependent_free_gap hSJ hA hfree hg h hn
    · exact dependent_dependent_gap hSJ hfree hg h hn

theorem good_all (hA : Saturated A) (hS : 1 ≤ S) (hSJ : S ≤ J) : ∀ i : Fin m, Good V S i := by
  have key : ∀ d : ℕ, ∀ i : Fin m, m - 1 - i.val = d → Good V S i := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hi
      apply good_step hA hS hSJ i
      intro j hij
      exact ih (m - 1 - j.val) (by simp only [Fin.lt_def] at hij; have := j.isLt; omega) j rfl
  exact fun i => key _ i rfl

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
