import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxBoundary
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxCapped
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxDependent
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxFree
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxValues
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealFree
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealInduction
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
/-!
# Vertical control of every node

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

theorem cgood_step (hall : ∀ i, Good V S i) (hA : Saturated A) (hJ : 1 ≤ J) (hS2 : 2 ≤ S)
    (hSJ : S ≤ J) (i : Fin m) (hcg : ∀ j, i < j → CGood V S j) : CGood V S i := by
  by_cases hfree : i ∈ Set.range F.freeNode
  · obtain ⟨l, rfl⟩ := hfree
    by_cases hlast : (F.freeNode l).val + 1 = m
    · exact cgood_last hall hlast
    · have h : (F.freeNode l).val + 1 < m := by have := (F.freeNode l).isLt; omega
      by_cases hn : succNode (F.freeNode l) h ∈ Set.range F.freeNode
      · obtain ⟨next, hnext⟩ := hn
        have hnextv : (F.freeNode next).val = (F.freeNode l).val + 1 := by rw [hnext]; rfl
        have hlt : F.freeNode l < F.freeNode next := by
          rw [hnext]; exact succNode_lt _ h
        by_cases hcap : ∃ d c, CapOwner A (F.freeNode l) d c
        · obtain ⟨d, c, hc⟩ := hcap
          have hnc : F.freeNode next ≤ F.freeNode c := by
            rw [hnext]; exact succNode_le_of_lt h hc.2.2.1
          exact cgood_capped hall hJ hS2 hnextv hc (hcg _ hlt)
            (hcg _ (lt_of_lt_of_le hlt hnc))
        · exact cgood_uncapped hall hnextv hcap (hcg _ hlt)
      · exact cgood_boundary hall hS2 h hn hcg
  · exact cgood_dependent hall hA hJ hS2 hSJ hfree hcg

theorem cgood_all (hA : Saturated A) (hJ : 1 ≤ J) (hS2 : 2 ≤ S) (hSJ : S ≤ J) :
    ∀ i : Fin m, CGood V S i := by
  have hall := good_all (V := V) hA (by omega) hSJ
  exact node_induction fun i ih => cgood_step hall hA hJ hS2 hSJ i ih

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
