import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Dispersal
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.MixedLayers.WeightedCompatible
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.RawPackets.CanonicalAdditiveDispersal
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
/-! # Canonical finite items of selected concrete chart plans -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPackets

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {D : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model D} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension D} {V : Set (Space k)}
  {X : ChartDispersal A word array E} {Q : ChartFramePacket A word E' V}

private def finiteItems (W : PacketRequest m n k b) :
    Finset (Bool × PacketLabel m) × List (PacketDomainUse m) × List (TransitionRequest m) ×
      List (Set (ComplexSpace n)) :=
  (W.labels, W.domainUses, W.transitions, W.ordinaryDomainRequirements)

private theorem finiteItems_labels {W W' : PacketRequest m n k b}
    (h : finiteItems W = finiteItems W') : W.labels = W'.labels :=
  congrArg (fun p => p.1) h

private theorem finiteItems_domainUses {W W' : PacketRequest m n k b}
    (h : finiteItems W = finiteItems W') : W.domainUses = W'.domainUses :=
  congrArg (fun p => p.2.1) h

private theorem finiteItems_transitions {W W' : PacketRequest m n k b}
    (h : finiteItems W = finiteItems W') : W.transitions = W'.transitions :=
  congrArg (fun p => p.2.2.1) h

private theorem finiteItems_requirements {W W' : PacketRequest m n k b}
    (h : finiteItems W = finiteItems W') : W.ordinaryDomainRequirements = W'.ordinaryDomainRequirements :=
  congrArg (fun p => p.2.2.2) h

private theorem fitChart_labels (R : PacketRequest m n k b) :
    (E'.fitChartRequest R).labels = R.labels := rfl

private theorem fitChart_domainUses (R : PacketRequest m n k b) :
    (E'.fitChartRequest R).domainUses = R.domainUses := rfl

private theorem fitChart_transitions (R : PacketRequest m n k b) :
    (E'.fitChartRequest R).transitions = R.transitions := rfl

private theorem fitChart_requirements (R : PacketRequest m n k b) :
    (E'.fitChartRequest R).ordinaryDomainRequirements = R.ordinaryDomainRequirements := rfl

private theorem flatMap_congr {α β : Type} {f g : α → List β} :
    (l : List α) → (∀ a, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: as, h => by
      rw [List.flatMap_cons, List.flatMap_cons, h a]
      exact congrArg (fun t => g a ++ t) (flatMap_congr as h)

private theorem sourcePrefixTruncation_cutoff (T : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (M : ℝ) :
    (sourcePrefixTruncation T sign j α M).cutoff = max 0 M + 1 := by
  change max 0 M + 1 = max 0 M + 1
  rfl

private theorem truncation_terms_of_children {T T' : PacketTree m n b}
    (hch : T.children = T'.children) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) :
    (sourcePrefixTruncation T sign j α M).terms =
      (sourcePrefixTruncation T' sign j α M).terms := by
  have hc : (sourcePrefixTruncation T sign j α M).cutoff =
      (sourcePrefixTruncation T' sign j α M).cutoff := by
    rw [sourcePrefixTruncation_cutoff T sign j α M, sourcePrefixTruncation_cutoff T' sign j α M]
  ext a
  constructor
  · intro ha
    obtain ⟨hmem, hlt⟩ := (sourcePrefixTruncation T sign j α M).exact_terms a |>.mp ha
    refine (sourcePrefixTruncation T' sign j α M).exact_terms a |>.mpr ⟨?_, ?_⟩
    · simpa [hch] using hmem
    · simpa [hc] using hlt
  · intro ha
    obtain ⟨hmem, hlt⟩ := (sourcePrefixTruncation T' sign j α M).exact_terms a |>.mp ha
    refine (sourcePrefixTruncation T sign j α M).exact_terms a |>.mpr ⟨?_, ?_⟩
    · simpa [← hch] using hmem
    · simpa [← hc] using hlt

private theorem sourceMainUses_children {Tag : Type} {C C' : PacketCore Tag F n b}
    (h : C.tree.children = C'.tree.children) (t : TransitionRequest m) :
    sourceMainUses C t = sourceMainUses C' t := by
  unfold sourceMainUses
  rw [truncation_terms_of_children h t.sign t.band t.prefixValues t.budget]

private theorem sourceMatchingUses_children {Tag : Type} {C C' : PacketCore Tag F n b} {l : Fin m}
    (h : (C.backgroundAtlas l).tree.children = (C'.backgroundAtlas l).tree.children)
    (t : TransitionRequest m) (sign : Bool) (j : Fin m) :
    sourceMatchingBackgroundUsesAt C t l sign j = sourceMatchingBackgroundUsesAt C' t l sign j := by
  unfold sourceMatchingBackgroundUsesAt
  rw [truncation_terms_of_children h sign j 0 t.budget]

private theorem fixedZeroUses_firstBand {Tag : Type} {C C' : PacketCore Tag F n b}
    (h : C.firstBand = C'.firstBand) : fixedZeroUses C = fixedZeroUses C' := by
  unfold fixedZeroUses fixedZeroTerminalBackgroundUses
  rw [h]

private theorem initial_domainUses_children {Tag : Type} {C C' : PacketCore Tag F n b}
    {R₀ R₁ : PacketRequest m n k b}
    (htree : C.tree.children = C'.tree.children)
    (hbg : ∀ l, (C.backgroundAtlas l).tree.children = (C'.backgroundAtlas l).tree.children)
    (hfirst : C.firstBand = C'.firstBand) (hlabels : R₀.labels = R₁.labels)
    (huses : R₀.domainUses = R₁.domainUses) (htrans : R₀.transitions = R₁.transitions) :
    (buildInitialSourcePlan C R₀).working.domainUses =
      (buildInitialSourcePlan C' R₁).working.domainUses := by
  have hmain : R₁.transitions.flatMap (sourceMainUses C) =
      R₁.transitions.flatMap (sourceMainUses C') :=
    flatMap_congr _ fun t => sourceMainUses_children htree t
  have hback : ((List.finRange m).flatMap fun l => [true, false].flatMap fun sign =>
        (List.finRange m).flatMap fun j => R₁.transitions.flatMap fun t =>
          sourceMatchingBackgroundUsesAt C t l sign j) =
      (List.finRange m).flatMap fun l => [true, false].flatMap fun sign =>
        (List.finRange m).flatMap fun j => R₁.transitions.flatMap fun t =>
          sourceMatchingBackgroundUsesAt C' t l sign j :=
    flatMap_congr _ fun l => flatMap_congr _ fun sign => flatMap_congr _ fun j =>
      flatMap_congr _ fun t => sourceMatchingUses_children (hbg l) t sign j
  have hband : R₀.mainBandUses = R₁.mainBandUses := by
    unfold PacketRequest.mainBandUses
    rw [hlabels]
  rw [buildInitialSourcePlan_domainUses, buildInitialSourcePlan_domainUses, huses, htrans, hband,
    fixedZeroUses_firstBand hfirst, hmain, hback]

private theorem initial_labels_children {Tag : Type} {C C' : PacketCore Tag F n b}
    {R₀ R₁ : PacketRequest m n k b} (hlabels : R₀.labels = R₁.labels)
    (htrans : R₀.transitions = R₁.transitions) :
    (buildInitialSourcePlan C R₀).working.labels =
      (buildInitialSourcePlan C' R₁).working.labels := by
  ext x
  rw [mem_buildInitialSourcePlan_labels C R₀ x, mem_buildInitialSourcePlan_labels C' R₁ x,
    hlabels, htrans]

private theorem initial_four_children {Tag : Type} {C C' : PacketCore Tag F n b}
    {R₀ R₁ : PacketRequest m n k b}
    (htree : C.tree.children = C'.tree.children)
    (hbg : ∀ l, (C.backgroundAtlas l).tree.children = (C'.backgroundAtlas l).tree.children)
    (hfirst : C.firstBand = C'.firstBand)
    (hlabels : R₀.labels = R₁.labels) (huses : R₀.domainUses = R₁.domainUses)
    (htrans : R₀.transitions = R₁.transitions)
    (hreq : R₀.ordinaryDomainRequirements = R₁.ordinaryDomainRequirements) :
    (buildInitialSourcePlan C R₀).working.labels = (buildInitialSourcePlan C' R₁).working.labels ∧
      (buildInitialSourcePlan C R₀).working.domainUses =
        (buildInitialSourcePlan C' R₁).working.domainUses ∧
      (buildInitialSourcePlan C R₀).working.transitions =
        (buildInitialSourcePlan C' R₁).working.transitions ∧
      (buildInitialSourcePlan C R₀).working.ordinaryDomainRequirements =
        (buildInitialSourcePlan C' R₁).working.ordinaryDomainRequirements := by
  refine ⟨initial_labels_children hlabels htrans,
    initial_domainUses_children htree hbg hfirst hlabels huses htrans, ?_, ?_⟩
  · rw [buildInitialSourcePlan_transitions, buildInitialSourcePlan_transitions, htrans]
  · rw [buildInitialSourcePlan_requirements, buildInitialSourcePlan_requirements, hreq]

private theorem jet_background_children_zero {E₁ : FlagChartExtension D}
    (J : FlagRawJet A word array E₁) (hm : 0 < m) (l : Fin m) :
    ((J.toCore hm).backgroundAtlas l).tree.children = fun _ _ _ => ({0} : Set ℝ) := by
  funext sign j α
  ext a
  constructor
  · intro ha
    simpa [FlagRawJet.toCore, flagBackgroundAtlas, flagConstantTree] using ha
  · intro ha
    have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
    subst ha0
    simp [FlagRawJet.toCore, flagBackgroundAtlas, flagConstantTree]

private theorem restricted_main_children (trace : ChartFrameCohortPlanTrace X Q) :
    X.core.tree.children = (trace.shrink.jet.toCore X.nodes_pos).tree.children := by
  set_option maxHeartbeats 4000000 in rfl

private theorem restricted_background_children (trace : ChartFrameCohortPlanTrace X Q) (l : Fin m) :
    (X.core.backgroundAtlas l).tree.children =
      ((trace.shrink.jet.toCore X.nodes_pos).backgroundAtlas l).tree.children := by
  rw [jet_background_children_zero X.toFlagRawJet X.nodes_pos l,
    jet_background_children_zero trace.shrink.jet X.nodes_pos l]

private theorem items_of_initial (trace : ChartFrameCohortPlanTrace X Q)
    (R : PacketRequest m n k b)
    (hW : (Q.data.plan R).working = (X.plan (E'.fitChartRequest R)).working)
    (hfin : finiteItems (X.plan (E'.fitChartRequest R)).working =
      finiteItems (buildInitialSourcePlan X.core (E'.fitChartRequest R)).working) :
    (Q.data.plan R).working.labels = (buildInitialSourcePlan Q.core R).working.labels ∧
      (Q.data.plan R).working.domainUses = (buildInitialSourcePlan Q.core R).working.domainUses ∧
      (Q.data.plan R).working.transitions = (buildInitialSourcePlan Q.core R).working.transitions ∧
      (Q.data.plan R).working.ordinaryDomainRequirements =
        (buildInitialSourcePlan Q.core R).working.ordinaryDomainRequirements := by
  have hL := finiteItems_labels hfin
  have hU := finiteItems_domainUses hfin
  have hT := finiteItems_transitions hfin
  have hReq := finiteItems_requirements hfin
  obtain ⟨iL, iU, iT, iReq⟩ := initial_four_children (restricted_main_children trace)
    (fun l => restricted_background_children trace l) rfl (fitChart_labels R)
    (fitChart_domainUses R) (fitChart_transitions R) (fitChart_requirements R)
  have hback : finiteItems (buildInitialSourcePlan (trace.shrink.jet.toCore X.nodes_pos) R).working =
      finiteItems (buildInitialSourcePlan Q.core R).working := by
    rw [trace.core]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg (fun W => W.labels) hW).trans
      (hL.trans (iL.trans (finiteItems_labels hback)))
  · exact (congrArg (fun W => W.domainUses) hW).trans
      (hU.trans (iU.trans (finiteItems_domainUses hback)))
  · exact (congrArg (fun W => W.transitions) hW).trans
      (hT.trans (iT.trans (finiteItems_transitions hback)))
  · exact (congrArg (fun W => W.ordinaryDomainRequirements) hW).trans
      (hReq.trans (iReq.trans (finiteItems_requirements hback)))

/- Induct on the indexed concrete origin for every request. The original five
constructions keep their finite-item computations. In the identification step,
use the copied whole working request and retained raw jet, then compare the
main tree children and every background tree before applying the induction
hypothesis. No equality of total core functions is needed. -/
private theorem concreteOrigin_finiteItems
    (origin : ConcreteChartDispersalOrigin X) (R : PacketRequest m n k b) :
    finiteItems (X.plan R).working =
      finiteItems (buildInitialSourcePlan X.core R).working := by
  induction origin generalizing R with
  | @layer K S Rct N B Φ Xd Cc hC Ad word =>
      set_option maxHeartbeats 16000000 in rfl
  | @stable K S N B Φ Xd Cc hC Ad word =>
      set_option maxHeartbeats 16000000 in rfl
  | @weighted K S Cc word Ad Xd _ _ =>
      set_option maxHeartbeats 16000000 in rfl
  | @charge K S Cc G c₀ word Ad Xd _ =>
      set_option maxHeartbeats 16000000 in rfl
  | @additive K model hmodel Xd A word =>
      set_option maxHeartbeats 16000000 in rfl
  | @primitiveIdentification K0 K1 model0 model1 A0 word0 array E X0 source
      A1 word1 agreement ih =>
      let Data := X0.reidentifyPrimitiveData A1 word1 agreement
      have htree : Data.dispersal.core.tree.children = X0.core.tree.children :=
        congrArg (fun J => J.tree.children) Data.jet
      have hbg : ∀ l, (Data.dispersal.core.backgroundAtlas l).tree.children =
          (X0.core.backgroundAtlas l).tree.children := fun _ => rfl
      obtain ⟨iL, iU, iT, iReq⟩ := initial_four_children htree hbg rfl rfl rfl rfl rfl
      have hcore : finiteItems (buildInitialSourcePlan Data.dispersal.core R).working =
          finiteItems (buildInitialSourcePlan X0.core R).working := by
        unfold finiteItems
        rw [iL, iU, iT, iReq]
      exact (congrArg finiteItems (Data.working R)).trans ((ih R).trans hcore.symm)

/- Use the retained whole-plan and core equalities to reach the same restricted
plan. A chart restriction changes only the input ordinary room. In each
concrete origin the plan changes the room and numerical controls of its
canonical initial plan. Project the four finite-item fields, retaining
all uses, the band uses of the listed labels and all explicit requirements.
Source: 03-separation.tex:62–112; 04-calculus.tex:46–77,90–158. -/
/-- The same selected chart packet retains exactly the finite items of its
canonical initial source plan, through its original concrete construction
and actual chart restriction. No equality of ordinary rooms is asserted.
Source: 03-separation.tex:62–112; 04-calculus.tex:46–77,90–158. -/
theorem concreteChartPlan_initialSourceItems
    (origin : ConcreteChartDispersalOrigin X) (trace : ChartFrameCohortPlanTrace X Q)
    (R : PacketRequest m n k b) :
    (Q.data.plan R).working.labels = (buildInitialSourcePlan Q.core R).working.labels ∧
    (Q.data.plan R).working.domainUses = (buildInitialSourcePlan Q.core R).working.domainUses ∧
    (Q.data.plan R).working.transitions = (buildInitialSourcePlan Q.core R).working.transitions ∧
    (Q.data.plan R).working.ordinaryDomainRequirements =
      (buildInitialSourcePlan Q.core R).working.ordinaryDomainRequirements := by
  have project : ∀ (C₀ C₁ : PacketCore (FlagLift F) F n b)
      (P₀ : ∀ S : PacketRequest m n k b, PlannedPacketRequest C₀ S)
      (P₁ : ∀ S : PacketRequest m n k b, PlannedPacketRequest C₁ S),
      C₀ = C₁ → HEq P₀ P₁ → ∀ S, (P₀ S).working = (P₁ S).working := by
    intro C₀ C₁ P₀ P₁ hcore hplan
    subst C₁
    cases hplan
    intro S
    rfl
  have hW := project Q.core (trace.shrink.jet.toCore X.nodes_pos) Q.data.plan
    (X.restrictPlan trace.shrink) trace.core trace.plan R
  rw [X.restrictPlan_working trace.shrink R] at hW
  exact items_of_initial trace R hW (concreteOrigin_finiteItems origin _)

end Hilbert16.OrdinaryPacketPackages
