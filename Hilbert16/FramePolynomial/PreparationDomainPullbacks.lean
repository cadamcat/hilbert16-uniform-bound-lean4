import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.FrameMaps.LiteralLibraryPreparation
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.Pending.CanonicalPreparationDomains
import Hilbert16.FramePolynomial.Pending.ContextPayloadLists
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.MonomialPreparationDomains
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicConcreteCohortLiteralDomains
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # Domain pullbacks retained under finite library preparations

Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:34–77,245–354.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.RawPackets Hilbert16.RawPacketCovers
  Hilbert16.OneRateLayers Hilbert16.OrdinaryPacketPackages Hilbert16.ExponentialMonomial
  Hilbert16.PacketCalculus Hilbert16.FrameMaps

private theorem newBaseItemDomain_union
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    {K₀ K₁ L₀ L₁ : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewBaseItemDomain C Y
      (OwningSymbols.unionReq K₀ K₁) (OwningSymbols.unionReq L₀ L₁) U) :
    PacketRequest.NewBaseItemDomain C Y K₀ L₀ U ∨
      PacketRequest.NewBaseItemDomain C Y K₁ L₁ U := by
  rcases h with ⟨t, ht, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hu, hn, hU⟩
  · rcases List.mem_append.mp ht with ht | ht
    · exact Or.inl (Or.inl ⟨t, ht, fun h => hn (List.mem_append_left _ h), hU⟩)
    · exact Or.inr (Or.inl ⟨t, ht, fun h => hn (List.mem_append_right _ h), hU⟩)
  · rcases Finset.mem_union.mp hx with hx | hx
    · exact Or.inl (Or.inr (Or.inl ⟨x, hx, fun h => hn (Finset.mem_union_left _ h), hU⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨x, hx, fun h => hn (Finset.mem_union_right _ h), hU⟩))
  · rcases List.mem_append.mp hu with hu | hu
    · exact Or.inl (Or.inr (Or.inr ⟨u, hu, fun h => hn (List.mem_append_left _ h), hU⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u, hu, fun h => hn (List.mem_append_right _ h), hU⟩))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Composition keeps the actual intermediate requests and their generated
item domains. -/
theorem PreparationDomainPullbacks.comp
    {prepare Q : PacketRequest m n k b → PacketRequest m n k b}
    (hprepare : PreparationDomainPullbacks C prepare) (hQ : PreparationDomainPullbacks C Q) :
    PreparationDomainPullbacks C (fun R => prepare (Q R)) := by
  intro Y
  obtain ⟨Y₀, hY₀⟩ := hprepare Y
  obtain ⟨Z, hZ⟩ := hQ Y₀
  exact ⟨Z, fun K L U h => hZ K L U (hY₀ (Q K) (Q L) U h)⟩

/-- A finite request union retains both branches' domain pullbacks. -/
theorem PreparationDomainPullbacks.union
    {prepare Q : PacketRequest m n k b → PacketRequest m n k b}
    (hprepare : PreparationDomainPullbacks C prepare) (hQ : PreparationDomainPullbacks C Q) :
    PreparationDomainPullbacks C (fun R => OwningSymbols.unionReq (prepare R) (Q R)) := by
  intro Y
  obtain ⟨Y₀, hY₀⟩ := hprepare Y
  obtain ⟨Y₁, hY₁⟩ := hQ Y
  obtain ⟨Z, _, _, _, hleft, hright⟩ := frameContextPayloadLists_exists C C Y₀ Y₁
  refine ⟨Z, ?_⟩
  intro K L U hU
  rcases newBaseItemDomain_union C Y hU with hU | hU
  · exact hleft K L U (hY₀ K L U hU)
  · exact hright K L U (hY₁ K L U hU)

/-- Numerical side-weight raises leave the request's generated items intact. -/
theorem PreparationDomainPullbacks.raiseInput
    {Q : PacketRequest m n k b → PacketRequest m n k b}
    (hQ : PreparationDomainPullbacks C Q) (w : PacketRequest m n k b → ℝ) :
    PreparationDomainPullbacks C (fun R => Q (R.raiseSideWeight (w R))) := by
  intro Y
  obtain ⟨Z, hZ⟩ := hQ Y
  exact ⟨Z, fun K L U h => hZ (K.raiseSideWeight (w K)) (L.raiseSideWeight (w L)) U h⟩

/-- The literal three-branch map extension preserves the preceding domain
certificate. Its side need is evaluated at the actual source growth. -/
theorem PreparationDomainPullbacks.mapExtension
    {P Q : PacketCore Tag F n b} (M : PreparedPacketEvaluationMap P Q)
    (G : PacketRequest m n k b → ℝ)
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    (hprepare : PreparationDomainPullbacks C prepare)
    (hM : PreparationDomainPullbacks C M.prepare) :
    PreparationDomainPullbacks C (frameMapLibraryPreparation M G prepare) := by
  have hQ := hM.raiseInput (fun R => M.sideNeed R (G (M.prepare R)))
  exact (hprepare.union hQ).union (hprepare.comp hQ)

/-- The actual displayed monomial preparation has domain pullbacks on an
arbitrary context, even when its generating tree differs from that context.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,315–354. -/
theorem preparationDomainPullbacks_displayedMonomial
    (P : PacketCore Tag F n b) (γ : Space m)
    (coeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (rep : ∀ sign j i, OrdinaryCoefficient n b (coeff sign j i)) :
    PreparationDomainPullbacks C (displayedSourceRequest F P γ coeff rep) := by
  intro Y
  obtain ⟨Z, hZ⟩ := frameMonomialPreparation_domains_exists P C γ coeff rep Y
  exact ⟨Z, fun K L U h => hZ K L 0 0 U h⟩

/-- A canonical polynomial source step retains fixed domain pullbacks for
all growth functions chosen at that step. -/
theorem preparationDomainPullbacks_canonicalPolynomial
    {s : ℕ} (B : PacketTuple C s) (p : PacketPolynomial s)
    (growth : Fin s → PacketRequest m n k b → ℝ)
    (growth₀ : PacketRequest m n k b → ℝ) :
    PreparationDomainPullbacks C (fun R => frameContextSourceRequest C
      (frameJointRequest B p growth growth₀ R)) := by
  intro Y
  obtain ⟨Z, hZ⟩ := frameCanonicalPreparationDomains_exists B p Y
  exact ⟨Z, hZ growth growth₀⟩

/-- The two-branch preparation of a polynomial payload library preserves
the preceding domain certificate. -/
theorem PreparationDomainPullbacks.polynomialExtension
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    (hprepare : PreparationDomainPullbacks C prepare)
    {s : ℕ} (B : PacketTuple C s) (p : PacketPolynomial s)
    (growth : Fin s → PacketRequest m n k b → ℝ)
    (growth₀ : PacketRequest m n k b → ℝ) :
    PreparationDomainPullbacks C (fun R => OwningSymbols.unionReq (prepare R)
      (prepare (frameContextSourceRequest C (frameJointRequest B p growth growth₀ R)))) :=
  hprepare.union (hprepare.comp (preparationDomainPullbacks_canonicalPolynomial B p growth growth₀))

variable {a n₀ m₀ extra : ℕ} {S : OpenSystem a n₀ m₀}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n₀ + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A} {X : AtomicFrameContext H} {P : AtomicFrameCohort X}

/-- The whole native member data and exact literal preparation supply the
initial certificate; it is not an additional hypothesis on a frame library.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–127; 11-counting.tex:838–871. -/
theorem preparationDomainPullbacks_literalCohort
    (sources : AtomicFrameCohortConcretePlanSources P)
    (M : ∀ o : Option P.Index, ChartFrameMember X.extension X.packet.regular
      (Option.elim o (FrameAtom.context X.packet.core) P.member).core)
    (hnone : HEq (M none).data X.packet.data)
    (hsome : ∀ i : P.Index, HEq (M (some i)).data (sources.original i).packet.data)
    (l : List (Option P.Index))
    (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
      PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
    (hliteral : ∀ R, prepare R = l.foldr
      (fun o acc => OwningSymbols.unionReq ((M o).data.plan R).working acc) R) :
    PreparationDomainPullbacks X.packet.core prepare :=
  sources.literalPreparation_crossCoreDomains M hnone hsome l prepare hliteral

end Hilbert16.FramePolynomial
