import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextBaseGuardCore
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.ContextBaseGuardNewItemFit
import Hilbert16.FramePolynomial.Pending.ContextPayloadLists
import Hilbert16.FramePolynomial.Pending.ContextSourceCutDomains
import Hilbert16.FramePolynomial.Pending.CrossCoreSourceDomains
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.SourceItemForgetFit
import Hilbert16.FramePolynomial.SourceItemCore
import Hilbert16.IndependentDerivatives.Pending.BaseItemNhds
import Hilbert16.OrdinaryPacketPackages.Pending.InitialSourceBaseDomainPullback
import Hilbert16.OrdinaryPacketPackages.Pending.PolynomialSourceBaseDomainPullback
import Hilbert16.OrdinaryPacketPackages.Pending.SourceCutRadius
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallUses
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyItems
/-! # Native payload guards at canonical polynomial source requests -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus
  Hilbert16.OrdinaryPacketPackages
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Pull fixed context payloads through the actual canonical polynomial
and background source steps. Neither room cuts nor side-weight raises
change the generated items. The lists precede both requests and weights.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,245–313. -/
theorem frameCanonicalPreparationDomains_exists
    (A : PacketTuple C s) (p : PacketPolynomial s) (Y : ItemDomainLists m n b) :
    ∃ Z : ItemDomainLists m n b,
      ∀ (G : Fin s → PacketRequest m n k b → ℝ)
        (G₀ : PacketRequest m n k b → ℝ)
        (K L : PacketRequest m n k b) (U : Set (ComplexSpace n)),
        PacketRequest.NewBaseItemDomain C Y
          (frameContextSourceRequest C (frameJointRequest A p G G₀ K))
          (frameContextSourceRequest C (frameJointRequest A p G G₀ L)) U →
        PacketRequest.NewBaseItemDomain C Z K L U := by
  obtain ⟨Y₁, _, _, _, hY₁⟩ := initialSourcePlan_pullbackBaseDomains_exists C Y
  obtain ⟨Z, _, _, _, hZ⟩ := polynomialSourceStep_pullbackBaseDomains_exists A p Y₁
  refine ⟨Z, ?_⟩
  intro G G₀ K L U hU
  exact hZ K L U (hY₁
    (polyOrdinarySourceRequest A p (polyTransitionClosure A p K))
    (polyOrdinarySourceRequest A p (polyTransitionClosure A p L)) U hU)

private theorem payload_newBase (A : PacketTuple C s) (p : PacketPolynomial s)
    (Z : ItemDomainLists m n b) {K L : PacketRequest m n k b}
    {U : Set (ComplexSpace n)} (hU : PacketRequest.NewBaseItemDomain C Z K L U) :
    PacketRequest.NewBaseItemDomain (framePolyGuardedCore A p)
      (framePolyPayloadLists A p Z) K L U :=
  (Classical.choose_spec (frameContextPayloadLists_exists C (framePolyGuardedCore A p)
    (framePolyInitialSourceDomains A p) Z)).2.2.2.2 K L U hU

private theorem payload_guard_mem (A : PacketTuple C s) (p : PacketPolynomial s)
    (Z : ItemDomainLists m n b) {K L : PacketRequest m n k b}
    {U : Set (ComplexSpace n)} (hU : PacketRequest.NewBaseItemDomain C Z K L U) :
    frameContextDomainGuard b U ∈ frameContextSourceDomains (framePolyPayloadCore A p Z) L ∧
      U ∈ nhds (fun j => (b j : ℂ)) := by
  have hbase := payload_newBase A p Z hU
  rcases hbase with ⟨t, ht, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hu, hn, hU⟩
  · exact ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨t, ht, List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨U, hU, rfl⟩))⟩)),
      ((framePolyPayloadLists A p Z).base_nhds (framePolyGuardedCore A p)).1 t U hU⟩
  · exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨x, Finset.mem_toList.mpr hx, List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨U, hU, rfl⟩))⟩)),
      ((framePolyPayloadLists A p Z).base_nhds (framePolyGuardedCore A p)).2.1 x U hU⟩
  · exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨u, hu, List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨U, hU, rfl⟩))⟩),
      ((framePolyPayloadLists A p Z).base_nhds (framePolyGuardedCore A p)).2.2 u U hU⟩

/-- The actual cut of the decorated polynomial core pays every new
original-context payload domain. No fit or range premise is required.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127. -/
theorem framePolyPayloadCore_sourceCut_pays
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (K L : PacketRequest m n k b) (U : Set (ComplexSpace n))
    (hU : PacketRequest.NewBaseItemDomain C Z K L U) :
    closure (frameContextSourceRequest (framePolyPayloadCore A p Z) L).ordinary.larger ⊆ U := by
  obtain ⟨hmem, hnhds⟩ := payload_guard_mem A p Z hU
  have hguard := frameContextSourceRequest_domains (framePolyPayloadCore A p Z) L
    (frameContextDomainGuard b U) hmem
  exact hguard.trans ((Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by linarith [cutRadius_pos b U]))).trans
      (closedBall_cutRadius_subset hnhds))

/-- A fit on the existing payload core pays the original-context domains
on the stipulated room. Source-list completion and prior guards are kept.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127. -/
theorem framePolyPayloadCore_fit_pays
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (K L O : PacketRequest m n k b)
    (hfit : OrdinaryRoomFits (framePolyPayloadCore A p Z) (K.overlay O) L)
    (U : Set (ComplexSpace n)) (hU : PacketRequest.NewBaseItemDomain C Z K L U) :
    closure O.ordinary.larger ⊆ U := by
  have hbase := payload_newBase A p Z hU
  have hfit₀ := frameSourceItemCore_forgetFit _ _ _ hfit
  have hguard := frameContextBaseGuardCore_newBaseFit _ _ K L O hfit₀ U hbase
  have hnhds := (payload_guard_mem A p Z hU).2
  exact hguard.trans ((Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by linarith [cutRadius_pos b U]))).trans
      (closedBall_cutRadius_subset hnhds))

#print axioms framePolyPayloadCore_fit_pays

end Hilbert16.FramePolynomial
