import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ExponentialProfileWindow
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeExactGrowth
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeGrowthAt
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeRebase
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeSuccessors
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedSelectedFamily
import Hilbert16.OneRateLayers.PathSupply.SuppliedFamilies
import Hilbert16.PacketCalculus.ValueOffsetProfiles
/-! # Forward family clauses of the selected chart states -/

noncomputable section

namespace Hilbert16.OneRateLayers.ChartDispersal

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- Certified successor families of the selected chart states: the successor families are
exact, so their labels grow at `X.growthBound` (`suppliedFreeState_exactGrowth`), also at the
extensions of the later request they refine (`suppliedFreeState_exactGrowthAt`), and they keep the
later-order chart controls from common starts (`suppliedFreeState_successors`).
Source: 02-flags.tex:288–336,352–364; 03-separation.tex:91–105,1131–1166,1211–1299. -/
theorem suppliedFreeState_certifiedSuccessors (X : ChartDispersal A word array E)
    (V : PacketAvailability X.core X.plan) (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    (hall : ∀ s, PlannedFreeStateWithRooms X s → ∃ h, V.state h = s) :
    CertifiedSuccessorGrowthClause V 2 X.growthBound (SuppliedFreeCertified X) := by
  intro R S hS R' hext kept hord hfits background
  obtain ⟨R'', h1, h2, h3, h4, h5, σ, hσ0, hσb, hfam⟩ :=
    suppliedFreeState_successors X V hV hall R S hS.2 R' hext kept hord hfits background
  refine ⟨R'', h1, h2, h3, h4, h5, σ, hσ0, hσb, fun shift hs => ?_⟩
  obtain ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hstarts⟩ := hfam shift hs
  exact ⟨S', hex, hfl, hsucc, hkept, hclock, hphase,
    ⟨suppliedFreeState_exactGrowth X V hV S' hex, hstarts⟩,
    suppliedFreeState_exactGrowthAt X V hV S' hex R' h1⟩

#print axioms suppliedFreeState_certifiedSuccessors

/-- Certified probe families of the selected chart states along every regime sequence, inside
every affine ordinary subspace through the germ and at every prescribed request without retained
joins: the probe families of `suppliedFree_probeTestsAt` realized on exact histories
(`exists_suppliedSelectedFamily`), their windows from the exponential returns
(`exponentialProfile_window`), their growth from exactness, their later-order chart controls from
common starts from `suppliedFree_probeTestsAt_starts`.
Source: 03-separation.tex:1146–1166,1335–1374; 04-calculus.tex:704–790. -/
theorem suppliedFreeState_certifiedProbes (X : ChartDispersal A word array E)
    (V : PacketAvailability X.core X.plan) (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    (hall : ∀ s, PlannedFreeStateWithRooms X s → ∃ h, V.state h = s)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    CertifiedRequestProbeGrowthClause V 2 X.growthBound (SuppliedFreeCertified X) K := by
  intro W p M R₀ hR₀
  obtain ⟨room, deltaBound, hroom, hb, -, hprobe⟩ :=
    suppliedFree_probeTestsAt_starts X W M R₀ hR₀ K hK hKb
  refine ⟨room, hroom, hb, fun t ht htM => ?_⟩
  obtain ⟨R, I, Ev, targets, delta, lead, hR, hI, hjoins, hKroom, ht', -, hlim, -, hlead0,
    hleadlim, -, hanchor, hpoint, hinput, hlift, hvalue, hsub, hprof, hstarts, index, hindex,
    hlink⟩ := hprobe t ht htM
  obtain ⟨S, hSI, hexact, hT, -, hEv⟩ := exists_suppliedSelectedFamily X V hall R I Ev hI
  refine ⟨R, (X.plan R).working, S, targets, lead, hR, (X.plan R).refines, hjoins, hKroom, ht',
    hlead0, hleadlim, ?_, hpoint, ?_, ?_, ?_, ?_,
    ⟨suppliedFreeState_exactGrowth X V hV S hexact, by rw [hSI]; exact hstarts⟩,
    suppliedFreeState_exactGrowthAt X V hV S hexact R (X.plan R).refines,
    (by simpa only [hT] using Hilbert16.PacketCalculus.valueOffsetProfile_of_tests hT hprof),
    index, hindex, hlink⟩
  · intro q
    rw [hT q]
    exact hanchor q
  · intro q
    rw [hT q]
    exact hinput q
  · intro q
    rw [hEv q]
    exact hlift q
  · intro r ε hr hε
    exact (exponentialProfile_window b t
      (fun q => (S.family.test q).workingAnchor + lead q) delta
      (fun q => (S.family.test q).ordinary.value) hlim
      (fun q z j => by
        show (S.family.test q).ordinary.value z j = _
        rw [hT q]
        exact hvalue q z j) r ε hr hε)
  · intro q z
    rw [hT q]
    exact hsub q z

/-- Certified aimed families of the selected chart states: the aimed families of
`suppliedFree_aimedTestsSlowProfile_starts` realized on exact histories, their growth from exactness (at
the requested `R` as well, which their planned request refines), their later-order chart controls
from common starts from that sheet.
Source: 02-flags.tex:288–336,429–487; 03-separation.tex:911–919,1211–1299,1335–1392;
04-calculus.tex:704–790. -/
theorem suppliedFreeState_certifiedAimed (X : ChartDispersal A word array E)
    (V : PacketAvailability X.core X.plan) (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    (hall : ∀ s, PlannedFreeStateWithRooms X s → ∃ h, V.state h = s) :
    CertifiedAimedGrowthClause V 2 X.growthBound (SuppliedFreeCertified X) := by
  intro p M R T hTM
  obtain ⟨σ, lead, I, Ev, hI, hσ, hlead0, hleadlim, hanchor, hinput, hlift, hslow, hsub,
    hprof, hstarts⟩ := suppliedFree_aimedTestsSlowProfile_starts X M R T hTM
  obtain ⟨S, hSI, hexact, hT, -, hEv⟩ := exists_suppliedSelectedFamily X V hall R I Ev hI
  refine ⟨σ, lead, S, hσ, hlead0, hleadlim, ?_, ?_, ?_, ?_, ?_,
    ⟨suppliedFreeState_exactGrowth X V hV S hexact, by rw [hSI]; exact hstarts⟩,
    suppliedFreeState_exactGrowthAt X V hV S hexact R (X.plan R).refines,
    (by simpa only [hT] using Hilbert16.PacketCalculus.slowValueOffsetProfile_of_tests hT hprof)⟩
  · intro q
    rw [hT q]
    exact hanchor q
  · intro q
    rw [hT q]
    exact hinput q
  · intro q
    rw [hEv q]
    exact hlift q
  · intro backstep _
    obtain ⟨width, slope, hw, hs, hstrip⟩ := hslow backstep
    refine ⟨width, slope, hw, hs, fun q z hz hz' => ?_⟩
    rw [hT q] at hz ⊢
    exact hstrip q z hz hz'
  · intro q z
    rw [hT q]
    exact hsub q z

/-- Every availability whose states are exactly the selected chart states at planned
requests with explicit free-node paths has the family clauses at the rate constant `2`, along
the families of `SuppliedFreeCertified` (labels growing at `X.growthBound`, later-order chart
controls from common starts), with the growth of the selecting requests at `X.growthBound`.
Source: 03-separation.tex:91–105,1131–1166,1211–1299,1335–1374; 04-calculus.tex:704–790. -/
theorem suppliedFreeState_forwardFamilies (X : ChartDispersal A word array E) :
    ∀ V : PacketAvailability X.core X.plan, (∀ h, PlannedFreeStateWithRooms X (V.state h)) →
      (∀ s, PlannedFreeStateWithRooms X s → ∃ h, V.state h = s) →
        ForwardFamilyClauses V 2 X.growthBound (SuppliedFreeCertified X) :=
  fun V hV hall =>
    ⟨suppliedFreeState_certifiedSuccessors X V hV hall,
      suppliedFreeState_certifiedProbes X V hV hall,
      suppliedFreeState_certifiedAimed X V hV hall,
      suppliedFreeState_rebase X V hV hall⟩

end Hilbert16.OneRateLayers.ChartDispersal
