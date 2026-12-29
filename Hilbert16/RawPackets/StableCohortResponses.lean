import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.RawPackets.ChartCohortResponses
noncomputable section
namespace Hilbert16.OneRateLayers
open Set Filter Hilbert16.RawPackets Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The actual chart dispersal supplies a response after context and cohort
coverage have been joined on the supplied family.
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112`. -/
theorem stable_cohortPlannedResponses (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    let Y := stableChartDispersal X C hC A word (stable_chartColumnStructure X C hC A word)
    ChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound := by
  dsimp only
  intro β member
  exact chartResponse_of_covered_family (stableJet X C hC A word) (stableMap_nodes_pos A) member
    (stableRequestPlan X C hC A word) _ 0 (fun _ => Nat.zero_le _) 0
    (fun _ => (PacketRequest.minimumSideWeight_positive _).le)
    (stableRequestPlan_chart X C hC A word)
    (stableRequestPlan_background_bounded X C hC A word)
    (fun R' _ T hT hrooms seed E' hE window =>
      (stable_plannedRawBounds X C hC A word R' T seed E' hT hrooms hE window).imp (fun _ h => h.1))
    ((exists_stableFamilyGrowth X C hC A word).choose_spec.shapeRep.growthFrom 0)
    (fun _ _ => rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)
    (stableJet_raw_domain_retag X C hC A word)
    (fun R' l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)

end Hilbert16.OneRateLayers
