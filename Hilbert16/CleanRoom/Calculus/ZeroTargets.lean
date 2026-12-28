import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootSkeleton
import Hilbert16.ZeroTargets.PrelimPackage
import Hilbert16.ZeroTargets.RootValue
/-! # Exact real zero targets from the zero-subtree calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The datum's selected root target families give exact zero convergence.
Source: `03-separation.tex:222–227,1211–1287`. -/
theorem realZeroSeparation (D : PacketData C) (zero : C.tree.array.IsZero) :
    ZeroSeparation C := by
  obtain ⟨plan⟩ := Packages.separation_zero_root_target_families_proof C D
  intro R
  refine ⟨(plan.plan R).working, (plan.plan R).refines, fun T => ?_⟩
  have exactZero : Tendsto T.actualValue atTop (Filter.principal ({0} : Set ℂ)) := by
    apply Filter.tendsto_of_subseq_tendsto
    intro indices grows
    obtain ⟨W⟩ := plan.targets R T indices grows
    refine ⟨W.subsequence, Filter.tendsto_principal.mpr (.of_forall fun a => ?_)⟩
    change T.actualValue (indices (W.subsequence a)) ∈ ({0} : Set ℂ)
    rw [Set.mem_singleton_iff, W.target_value]
    have prelim := Packages.separation_zero_subtree_preliminary_proof D W.supply W.coupled
      W.selected W.control W.proxy (root_subtree_zero zero)
    exact Hilbert16.ZeroTargets.root_value_zero_of_preliminary W.control W.sources W.proxy
      W.growth W.ratios W.columns prelim C.firstBand_zero a
      (W.family.test a).workingAnchor (W.anchor_domain a) (W.after_left a) (W.beyond_height a)
  simpa only [Set.mem_singleton_iff] using Filter.tendsto_principal.mp exactZero

#print axioms realZeroSeparation

end Hilbert16.CleanRoom
