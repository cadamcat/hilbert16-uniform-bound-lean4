import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RootEnlargedBounds
import Hilbert16.Blueprint.Pending.RootSelectedOriginalFamily
import Hilbert16.Blueprint.Pending.UniformForwardAnchorRootConsumer
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootAssembly
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootEventual
import Hilbert16.RootTargets.RootFamily
import Hilbert16.RootTargets.RootJoint
import Hilbert16.RootTargets.RootPlan
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootSupply
import Hilbert16.RootTargets.RootTail
import Hilbert16.ZeroTargets.TargetSubseq
/-
Skeleton assembly for the zero root target families.

The plan half is the shrunk room plan; the subsequence extraction is the
proved `strictMono_pair_of_tendsto_atTop`. The original source chooses its
uniform anchor family, its common angular geometry, its uniform forward
thresholds and its continuing histories together; from these the anchor
supply and the joint family are chosen jointly, with the original request,
family, evaluations and index. The family bounds transport to the enlarged
backstep, and the selected coupling is stored over the original histories.
The analytic package of the enlarged family is chosen once and is good on a
final tail, where the zero-root family is assembled.
Source: 03-separation.tex:78–112,807–817,888–898,1211–1287,1335–1407.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Hilbert16.Blueprint
open Hilbert16.ZeroTargets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The original source chooses, for every finite request and target
sequence, its actual uniform anchor family with family bounds, common
angular geometry and uniform forward thresholds, together with continuing
histories through the anchors.
Source: 03-separation.tex:78–112,1211–1287,1335–1374;
02-flags.tex:366–407,581–727; 04-calculus.tex:34–77,704–794.
The packet data record this capability as `uniform_forward_anchors`. -/
theorem rootSkeleton_uniformProduction (D : PacketData C) :
    Nonempty (UniformForwardAnchorProduction C D.plan D.pathSupply) :=
  ⟨D.uniform_forward_anchors⟩

end Hilbert16.RootTargets

namespace Hilbert16.Blueprint.Packages

open Hilbert16.RootTargets
open Hilbert16.ZeroTargets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Controlled actual root functions through real targets, assembled from
the shrunk room plan, subsequence extraction, the jointly chosen anchor
supply and family, the enlarged bounds, the selected coupling over the
original histories, and the final tail on which the enlarged analytic
package is good.
Source: Hilbert16/Blueprint/FlagCalculus/ZeroTargets.lean:74;
03-separation.tex:222–227,1211–1287,1335–1407. -/
theorem separation_zero_root_target_families_proof
    (C : PacketCore Tag F n b) (D : PacketData C) :
    Nonempty (ZeroRootTargetPlan C D) := by
  refine ⟨fun R => (rootRoomPlan D R).plan, fun R T indices hind => ?_⟩
  obtain ⟨sub₀, hsub₀, hcomp⟩ := strictMono_pair_of_tendsto_atTop hind
  obtain ⟨S, J, hreq, hA, hE, hidx, -, -, hfwd⟩ :=
    root_joint_family_of_uniform_forward_anchor_production D
      (rootRetargetedTargets D R (targetsComap T hcomp))
  let En : RootEnlargedFamily J :=
    rootEnlargedOfBounds J (root_enlarged_family_bounds J)
  obtain ⟨N, hN⟩ := rootEnlarged_eventually_good En hfwd
  obtain ⟨W, Hsel⟩ := root_selected_from_original_anchor_family J hreq hA hE hidx En
  exact ⟨rootTailTargetFamily D R T indices
    { sub₀ := sub₀
      sub_strict := hsub₀
      comp_strict := hcomp
      supply := S
      joint := J
      enlarged := En
      tail := N
      good := rootTailGood En N hN
      supply' := W
      selected := rootTailSelected En N Hsel }⟩

#print axioms separation_zero_root_target_families_proof

end Hilbert16.Blueprint.Packages
