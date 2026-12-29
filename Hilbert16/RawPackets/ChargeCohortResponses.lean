import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.MixedLayers.Charge.Dispersal
import Hilbert16.RawPackets.ChartCohortResponses
noncomputable section
namespace Hilbert16.MixedLayers
open Set Filter Hilbert16.RawPackets Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedChargeChart

variable (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)


/-- The actual chart dispersal supplies a response after context and cohort
coverage have been joined on the supplied family.
Source: `08-mixed.tex:438–517,1138–1423`; `03-separation.tex:91–112`. -/
theorem cohortPlannedResponses (harray : array = X.array) :
    let Y := X.dispersal array harray
    ChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound := by
  dsimp only
  intro β member
  exact chartResponse_of_covered_family (X.jet array) X.nodes_pos member (X.plan array) _
    0 (fun _ => Nat.zero_le _) 0 (fun _ => (PacketRequest.minimumSideWeight_positive _).le)
    (X.plan_chart array) (X.background_bounded array)
    (fun R' _ T hT _ seed E' hE window => X.plannedRawBounds array harray R' T hT seed E' hE window)
    ((X.exists_familyGrowth array).choose_spec.shapeRep.growthFrom 0)
    (fun c => c.elim) (fun c => c.elim) (fun c => c.elim)
    (X.raw_domain_retag array)
    (fun R' l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)

end MixedChargeChart
end Hilbert16.MixedLayers
