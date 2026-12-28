import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.BiasDomination
import Hilbert16.Separation.FirstBandBarrierDerivative
import Hilbert16.Separation.HolomorphicProxiesPackage
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.NonfinalProxyFamily
import Hilbert16.Separation.Pending.DominatedOuterBandControl
import Hilbert16.Separation.Pending.FinalProxyFamilyControls
import Hilbert16.Separation.Pending.NonfinalProxyAssembly
import Hilbert16.Separation.Pending.NonfinalProxyAssemblyControls
import Hilbert16.Separation.Pending.NonfinalProxyAssemblyMarginControls
import Hilbert16.Separation.Pending.ProxyNarrowingControlsOfMembers
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
/-!
# Holomorphic proxies with common narrowing controls

The region's proxy construction at every coupling depth (`coupled_holomorphic_proxies_proof`,
ZeroTargets/AnalyticDepth.lean:30–39, and its two nonfinal cases) with the controls of the narrowings
carried through: the narrowed geometries of the family have one error modulus, one constant and common
polylogarithmic and buffer powers (`ProxyNarrowingControls`). The uniform chain uses them for the
selected collars of an earlier child (Pending/UniformUpgradeTransport.lean).
Source: 03-separation.tex:321–433,1336–1427 (1358–1360),1376–1379.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- At the first band, when it is not the final retained index, a proxy family with common narrowing
controls. Source: 03-separation.tex:117–120,321–433,1376–1379. -/
theorem exists_firstBand_nonfinal_controlled_proxy_family (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : p.val = 0) (hnonfinal : p.val + 1 < m) :
    ∃ B : CoupledProxyFamily G, ProxyNarrowingControls B := by
  obtain ⟨base, error, rawError, bias, cutFloor, D, hfloor, hD, hQ, hnumeric,
      hbiasAnalytic, hbiasLimit, hbiasSmall, hcorrection⟩ :=
    exists_inward_coupled_corrections_with_outer_band_control G Q
  obtain ⟨derivativeFar, M, hM, hbase, hvertical⟩ :=
    exists_firstBand_inwardBiasedCoupledBarrier_vertical_deriv_control G Q hp hnonfinal
      base bias cutFloor hfloor hbiasAnalytic hbiasLimit hbiasSmall
  obtain ⟨B, hB⟩ := exists_coupled_proxy_family_of_vertical_barrier_deriv_controls G Q base error
    rawError bias cutFloor D M hfloor hD hM hQ hnumeric hcorrection derivativeFar hbase hvertical
  exact ⟨B, proxyNarrowingControls_of_members Q B rawError _ _ hB⟩

/-- At a positive nonfinal retained index, a proxy family with common narrowing controls whose
narrowings start within one allowance after the working anchors once these are far.
Source: 03-separation.tex:321–433,1376–1379. -/
theorem exists_nonfinal_controlled_proxy_family (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (hnonfinal : p.val + 1 < m) (hpos : 0 < p.val) :
    ∃ B : CoupledProxyFamily G, ProxyNarrowingControls B ∧
      ∃ K T : ℝ, ∀ i, (B.narrowing i).geometry.commonStart ≤ max ((A.test i).workingAnchor + K) T := by
  obtain ⟨base, error, rawError, bias, cutFloor, D, hfloor, hD, hQ, hnumeric,
      hbiasAnalytic, _, hbiasSmall, hbiasSector, hdominate, hcorrection⟩ :=
    exists_inward_coupled_corrections_with_outer_band_control_dominated G Q
  obtain ⟨derivativeFar, M, hM, hbase, hvertical⟩ :=
    exists_nonfinal_inwardBiasedCoupledBarrier_vertical_deriv_control G Q S hnonfinal
      base bias cutFloor hfloor hbiasAnalytic hbiasSector hbiasSmall hdominate error
      (fun i ub hub hanchor hready => by
        obtain ⟨_, hscale, hlog, hidentity, _, hlogError, hlogLower, _⟩ :=
          hcorrection i ub hub hanchor hready
        exact ⟨hscale, hlog p (Or.inl le_rfl), fun z hz => hidentity p z le_rfl hz,
          fun z hz => hlogError p z (Or.inl le_rfl) hz, hlogLower⟩)
  obtain ⟨B, hB, hK⟩ := exists_coupled_proxy_family_of_vertical_barrier_deriv_margin_controls G Q hpos
    base error rawError bias cutFloor D M hfloor hD hM hQ hnumeric hcorrection derivativeFar hbase
    hvertical
  exact ⟨B, proxyNarrowingControls_of_members Q B rawError _ _ hB, hK⟩

/-- Holomorphic proxies with common narrowing controls at every coupling depth (at a positive depth
their narrowings start within one allowance after the working anchors once these are far): the final retained
index by the explicit final model, the first band by holomorphic first-band rates, and a nonfinal
positive depth by the nonfinal side construction.
Source: 03-separation.tex:321–433,1336–1427,1376–1379. -/
theorem exists_controlled_coupled_proxy_family (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G) :
    ∃ B : CoupledProxyFamily G, ProxyNarrowingControls B ∧
      (0 < p.val → ∃ K T : ℝ, ∀ i,
        (B.narrowing i).geometry.commonStart ≤ max ((A.test i).workingAnchor + K) T) := by
  by_cases hlast : p.val + 1 = m
  · obtain ⟨B, rawError, hB, hK⟩ := exists_final_coupled_proxy_family_controls G Q hlast
    exact ⟨B, proxyNarrowingControls_of_members Q B rawError _ _ hB, hK⟩
  · have hnonfinal : p.val + 1 < m := by have := p.isLt; omega
    by_cases hp : p.val = 0
    · obtain ⟨B, hB⟩ := exists_firstBand_nonfinal_controlled_proxy_family G Q hp hnonfinal
      exact ⟨B, hB, fun hpos => absurd hp (Nat.pos_iff_ne_zero.mp hpos)⟩
    · obtain ⟨B, hB, hK⟩ :=
        exists_nonfinal_controlled_proxy_family G Q S hnonfinal (Nat.pos_of_ne_zero hp)
      exact ⟨B, hB, fun _ => hK⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_controlled_coupled_proxy_family
