import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedRoomFit
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.DerivItemLists
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.Pending.DerivBoundsTransport
import Hilbert16.IndependentDerivatives.Pending.DerivEvaluate
import Hilbert16.IndependentDerivatives.Pending.DerivGrowthTransport
import Hilbert16.IndependentDerivatives.Pending.DerivRoomFit
import Hilbert16.IndependentDerivatives.Pending.DerivativeCore
import Hilbert16.IndependentDerivatives.Pending.DifferentiatedPositive
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.Pending.FringeTailHeldEntries
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.Pending.RootTailShape
import Hilbert16.IndependentDerivatives.RootHeldWithZeros
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeBackstep
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeWindow
import Hilbert16.IndependentDerivatives.SourceControls.RootBackstep
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.IndependentDerivatives.SourceControls.TailTransport
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PreparationRooms.Kept
import Hilbert16.PreparationRooms.Pending.OfItemwise
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Independent derivatives of packets

The derivative of a packet expression is again a packet on the same flag chart
and real room. Its raw at a label `⟨p, α⟩` is the independent derivative of the
raw at `α` plus the mixed children `Σ_{q < p} Σ_{λ' + μ' = α} λ'_q f_{λ'} s^q_{μ'}`
of the owning symbol tails: differentiating a transition
`f_α = Σ_a W_p^a f_{α,a} + r` before truncating gives
`D f_α = Σ_a W_p^a (D f_{α,a} + a f_{α,a} D log W_p) + D r`, and the symbol tail
`D log W_p = Σ_b W_p^b s_b` regroups the children. Its tree is the formal
monomial rule, and its estimates are transported from the packet's along a
loose evaluation map that adds the slot to every requested word.
Source: 03-separation.tex:93–100; 04-calculus.tex:95–127,356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The derivative core with its local structure and its loose evaluation map
from the packet. Source: 03-separation.tex:93–100; 04-calculus.tex:95–127,356–402. -/
structure DerivativeConstruction (C : PacketCore Tag F n b) (S : OwningDerivativeSymbols C)
    (slot : ComplexDerivativeSlot (n + k)) where
  core : PacketCore Tag F n b
  restriction : PacketRestriction C core
  /-- The derivative core takes every lift as its own primitive lift, so that its
  coherence identifies germs at one lift only, where the overlap of representatives
  does (`PacketCoherence.ofPrimitiveLiftInjective`). -/
  primitiveLift_injective : Function.Injective core.primitiveLift
  free_domain : core.freeDomain = C.freeDomain
  room : C.realDomain ⊆ core.realDomain
  actual : ∀ r x, x ∈ core.central.domain r →
    ∃ (W : Set (ComplexSpace (n + k))) (r' : C.central.Representative),
      IsOpen W ∧ x ∈ W ∧ W ⊆ core.central.domain r ∧
      C.central.tag r' = core.central.tag r ∧ W ⊆ C.central.domain r' ∧
      Set.EqOn (core.central.value r)
        (complexIndependentJet [slot] (C.central.value r')) W
  formal : ∀ sign, (core.tree.array sign).toHahnSeries =
    differentiatedArraySeries S slot sign (C.tree.array sign)
  positive : C.tree.array.IsPositive → core.tree.array.IsPositive
  strict_positive : (∀ sign ν, (C.tree.array sign).coeff ν ≠ 0 → 0 < ν) →
    ∀ sign ν, (core.tree.array sign).coeff ν ≠ 0 → 0 < ν
  evaluationMap : LooseEvaluationMap C core
  /-- Every non-terminal raw of the derivative core is a finite local formula in the
  packet's atoms; terminal raws agree with their ordinary coefficients where those are
  defined (`terminal_identity`). -/
  formula : ∀ sign α, α.1.val ≠ m → ∃ f : PacketFormula C, LocalPacketFormula C (core.raw sign α) f
  /-- The bounds transport of the evaluation map can keep the source truncations of the
  derivative tree and the packet's background transitions. -/
  source_bounds : SourceBoundsTransport evaluationMap.prepare evaluationMap.refines
    evaluationMap.evaluateOn evaluationMap.sideNeed
  /-- The cutoff rules are the packet's. -/
  cutoffType : core.Cutoff = C.Cutoff
  cutoff_eq : ∀ c, core.cutoff c = C.cutoff (cast cutoffType c)
  /-- The evaluation map evaluates the cutoffs by the packet's evaluation. -/
  evaluate_cutoff : ∀ R T E c,
    (evaluationMap.evaluate R T E).cutoffDomain c = E.cutoffDomain (cast cutoffType c) ∧
      ∀ word z, ((evaluationMap.evaluate R T E).cutoff c).jet word z =
        (E.cutoff (cast cutoffType c)).jet word z
  /-- The room-fit record of the evaluation map: the core lists, item by item, the base domains
  that the preparation uses (`PacketCore.transitionDomains`, `labelDomains`, `useDomains`). -/
  roomFit : LooseRoomFitTransport evaluationMap
  /-- The room cuts of the preparation are idle on every set inside the later room whose closure lies in the
  lists of the items it adds, for both boxes: the base room of a forward family (leaf-cut balls listed;
  the base family keeps its room).
  Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127. -/
  prepare_room : ∀ R R' : PacketRequest m n k b, R.Refines R' →
    ∀ V W : Set (ComplexSpace n), V ⊆ R'.ordinary.larger → W ⊆ R'.ordinary.smaller → W ⊆ V →
    (∀ U, PacketRequest.NewItemDomain core R R' U → closure V ⊆ U) →
    (evaluationMap.prepare R).ordinary.larger ∩ V ⊆ (evaluationMap.prepare R').ordinary.larger ∧
      (evaluationMap.prepare R).ordinary.smaller ∩ W ⊆ (evaluationMap.prepare R').ordinary.smaller
  /-- The item lists of the core are the source-closed derivative lists of one base list: the
  domains its evaluation through the packet uses item by item, with the items its source plan
  generates from each (`derivativeCore_exists`).
  Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127. -/
  itemLists : ∃ X : ItemDomainLists m n b,
    (∀ t, core.transitionDomains t = derivTransitionLists C X core.tree t) ∧
    (∀ x, core.labelDomains x = derivLabelLists C X x) ∧
    (∀ u, core.useDomains u = derivUseLists C X u)

/-- On the original test the forward evaluation retains the source cutoff
domains and the independent jets at their points.
Source: 04-calculus.tex:95–109,223–241,356–402. -/
def AmbientCutoffJets {C Q : PacketCore Tag F n b} (M : LooseEvaluationMap C Q)
    (hcut : Q.Cutoff = C.Cutoff) : Prop :=
  ∀ R O h T E c,
    (M.evaluateOn R O h T E).cutoffDomain c = E.cutoffDomain (cast hcut c) ∧
      ∀ word z, z ∈ (M.evaluateOn R O h T E).cutoffDomain c →
        ((M.evaluateOn R O h T E).cutoff c).jet word z =
          (E.cutoff (cast hcut c)).jet word z

private theorem cutoffJetsAt {d : ℕ} {g g' : LiftedFunction Tag d} (same : g = g')
    {U V : Set ℂ} {input : ℂ → ComplexSpace d}
    (a : LiftedEvaluation g U input) (b : LiftedEvaluation g' V input)
    (lift : a.lift = b.lift) (word : List (ComplexDerivativeSlot d)) (z : ℂ)
    (ha : z ∈ U) (hb : z ∈ V) : a.jet word z = b.jet word z := by
  subst g'
  obtain ⟨W, r, _, hz, tag, localEq⟩ := b.locally_represented z hb
  obtain ⟨inside, jets⟩ := localEq z ⟨hz, hb⟩
  exact (evaluation_jet_at_representative a ha ⟨r, inside, tag.trans lift.symm⟩ word).trans
    (jets word).symm

/-- A retained cutoff lift determines the jets on its original domain. -/
theorem DerivativeConstruction.cutoffJets_of_lifts {C : PacketCore Tag F n b}
    {S : OwningDerivativeSymbols C} {slot : ComplexDerivativeSlot (n + k)}
    (K : DerivativeConstruction C S slot)
    (source : ∀ R O h T E c,
      (K.evaluationMap.evaluateOn R O h T E).cutoffDomain c = E.cutoffDomain (cast K.cutoffType c) ∧
        ((K.evaluationMap.evaluateOn R O h T E).cutoff c).lift =
          (E.cutoff (cast K.cutoffType c)).lift) :
    AmbientCutoffJets K.evaluationMap K.cutoffType := by
  intro R O h T E c
  obtain ⟨domain, lift⟩ := source R O h T E c
  exact ⟨domain, fun word z hz => cutoffJetsAt (K.cutoff_eq c)
    ((K.evaluationMap.evaluateOn R O h T E).cutoff c) (E.cutoff (cast K.cutoffType c))
    lift word z hz (domain ▸ hz)⟩

/-- The core retains the differentiated root tail and the source-closed item
lists used to form its atlas, representatives and domains.
Source: `04-calculus.tex:95–127,356–402`. -/
def DerivativeCoreCaptured {C : PacketCore Tag F n b} (D : PacketData C)
    (slot : ComplexDerivativeSlot (n + k)) (Q : PacketCore Tag F n b) : Prop :=
  ∃ (hm : 0 < m)
    (T : PacketTailCore C D ⟨0, hm⟩ 0
      (fun sign => liftedIndependentJet (C.raw sign (rootLabel hm)) [slot]))
    (X : ItemDomainLists m n b),
      Q = derivativeTailCore C D hm slot T X

/-- On each prepared test, the derivative evaluation keeps the source
background-raw domains and the source cutoff domains and determinations.
Source: 04-calculus.tex:95–109,223–241,356–402. -/
structure DerivativeEvaluationSources {C Q : PacketCore Tag F n b}
    (M : LooseEvaluationMap C Q) (hcut : Q.Cutoff = C.Cutoff) : Prop where
  backgroundRawDomain : ∀ R O h T E l sign α,
    (M.evaluateOn R O h T E).backgroundRawDomain l sign α = E.backgroundRawDomain l sign α
  cutoff : ∀ R O h T E c,
    (M.evaluateOn R O h T E).cutoffDomain c = E.cutoffDomain (cast hcut c) ∧
      ((M.evaluateOn R O h T E).cutoff c).lift = (E.cutoff (cast hcut c)).lift
  /-- All demanded raw and background labels of the derivative are evaluated
  at every point where the chosen input evaluations cover the preparation.
  Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
  coverage : PreparedCoverageTransport M.prepare M.refines M.evaluateOn

/-- The construction keeps the source-truncated tail and the item lists
fitted to its fringe demand at the preparation used by its evaluation.
Source: 03-separation.tex:91–112,1146–1162; 04-calculus.tex:95–127,280–313,356–402. -/
structure DerivativeSourceCaptured {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
    {slot : ComplexDerivativeSlot (n + k)} (D : PacketData C)
    (K : DerivativeConstruction C S slot) : Prop where
  tail : ∃ (hm : 0 < m)
    (T : PacketTailCore C D ⟨0, hm⟩ 0
      (fun sign => liftedIndependentJet (C.raw sign (rootLabel hm)) [slot]))
    (X : ItemDomainLists m n b),
      K.core = derivativeTailCore C D hm slot T X ∧ T.SourceTruncated ∧
      K.evaluationMap.prepare = rootPrepare hm (fringeTailCoreOf hm T) ∧
      ∀ (L R : PacketRequest m n k b) (hL : PrefixTailRequest ⟨0, hm⟩ 0 L)
        (hR : PrefixTailRequest ⟨0, hm⟩ 0 R), L.Refines R →
        DemandItemFits C X L R ((fringeTailCoreOf hm T).demand L hL)
          ((fringeTailCoreOf hm T).demand R hR)
  evaluation : DerivativeEvaluationSources K.evaluationMap K.cutoffType
  /-- Differentiating the actual finite transitions keeps the slot jet and
  the exponent-weighted products with the chosen owning symbols at every prefix.
  Source: 04-calculus.tex:245–313,387–402. -/
  mixed : ∀ sign α, K.core.raw sign α =
    derivRaw C.toPacketAtlas (fun q => (S q slot).atlas) C.firstBand 0 slot sign α
  /-- The tail is the derivative of the root tail of the packet with the owning symbols of the slot, read at the
  fringe requests, and the item lists are the chosen lists of its fringe demand.
  Source: 04-calculus.tex:95–127,245–313,356–402. -/
  kept : ∃ (hm : 0 < m)
    (hroot : ∀ sign, reachableRawPrefix (packetTailCoreOfBase C D hm).atlas.tree sign
      (Nat.le_of_lt (⟨0, hm⟩ : Fin m).isLt) (0 : Space 0))
    (control : DerivativeProductControl (packetTailCoreOfBase C D hm) slot
      (fun q (_ : (⟨0, hm⟩ : Fin m) ≤ q) => S q slot)),
      K.core = derivativeTailCore C D hm slot (derivativeTailCoreOf (packetTailCoreOfBase C D hm) slot
        (fun q (_ : (⟨0, hm⟩ : Fin m) ≤ q) => S q slot) hroot control)
        (fringeTailCoreOf hm (derivativeTailCoreOf (packetTailCoreOfBase C D hm) slot
          (fun q (_ : (⟨0, hm⟩ : Fin m) ≤ q) => S q slot) hroot control)).demand_itemFits.choose ∧
      K.evaluationMap.prepare = rootPrepare hm (fringeTailCoreOf hm (derivativeTailCoreOf
        (packetTailCoreOfBase C D hm) slot (fun q (_ : (⟨0, hm⟩ : Fin m) ≤ q) => S q slot) hroot control))

theorem DerivativeSourceCaptured.coreCaptured {C : PacketCore Tag F n b}
    {D : PacketData C} {S : OwningDerivativeSymbols C} {slot : ComplexDerivativeSlot (n + k)}
    {K : DerivativeConstruction C S slot} (h : DerivativeSourceCaptured D K) :
    DerivativeCoreCaptured D slot K.core := by
  obtain ⟨hm, T, X, hcore, _, _, _⟩ := h.tail
  exact ⟨hm, T, X, hcore⟩

private theorem derivativeEvaluationMap_exists_with_sources (C : PacketCore Tag F n b) (D : PacketData C)
    (hm : 0 < m) (slot : ComplexDerivativeSlot (n + k))
    (T' : PacketTailCore C D ⟨0, hm⟩ 0
      (fun sign => liftedIndependentJet (C.raw sign (rootLabel hm)) [slot]))
    (core : PacketCore Tag F n b) (htree : core.tree = T'.atlas.tree)
    (hraw : core.raw = T'.atlas.raw) (hbatlas : core.backgroundAtlas = C.backgroundAtlas)
    (hbackground : core.background = C.background) (hlog : core.logarithm = C.logarithm)
    (hfirst : core.firstBand = C.firstBand) (hcut : core.Cutoff = C.Cutoff)
    (hcutoff : HEq core.cutoff C.cutoff) (theta : PacketRequest m n k b → ℝ)
    (hcontrols : SourceTruncatedTailFactorTransport T' theta) (stable : TailBackstepStable T')
    (hfringe : FringeCovered hm T') (hfit : PreparationRoomFit C core (rootPrepare hm T'))
    (hkept : PreparationKeepsFittedRoomsIn core (rootPrepare hm T'))
    (hheld : PreparationKeepsHeld C (rootPrepare hm T'))
    (hshape : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' →
      (∀ K, derivGrowthConst hm T' L K = derivGrowthConst hm T' L' K) ∧
        (rootPrepare hm T' L).SameGrowthShape (rootPrepare hm T' L')) :
    ∃ M : LooseEvaluationMap C core, M.prepare = rootPrepare hm T' ∧
      SourceBoundsTransport M.prepare M.refines M.evaluateOn M.sideNeed ∧
      (∀ R T E c, (M.evaluate R T E).cutoffDomain c = E.cutoffDomain (cast hcut c) ∧
        ∀ word z, ((M.evaluate R T E).cutoff c).jet word z =
          (E.cutoff (cast hcut c)).jet word z) ∧
      (∀ R O h T E c, (M.evaluateOn R O h T E).cutoffDomain c = E.cutoffDomain (cast hcut c) ∧
        ∀ word z, ((M.evaluateOn R O h T E).cutoff c).jet word z =
          (E.cutoff (cast hcut c)).jet word z) ∧
      DerivativeEvaluationSources M hcut := by
  have hc : ∀ c, core.cutoff c = C.cutoff (cast hcut c) := heq_apply_cast hcut hcutoff
  obtain ⟨ev, hspec, hterm, hdom, hzero, hcutLift⟩ :=
    derivEvaluate_with_zero hm T' core hraw hbatlas hbackground hlog hfirst hcut hc
  have hB := derivBoundsTransport hm T' theta hcontrols stable core htree hcut hbatlas hbackground hlog hc ev hspec
    hdom hfringe
  exact ⟨{
    prepare := rootPrepare hm T'
    refines := rootPrepare_refines hm T'
    controlsLoose := rootPrepare_loose hm T'
    evaluate := derivEvaluatePrepared hm T' ev
    coverage := derivativeEvaluation_covers hm T' core hcut ev hspec hdom stable
    lifts := fun R => hspec.1 R _ (PacketRequest.refines_refl _)
    terminal_lifts := fun R => hterm R _ (PacketRequest.refines_refl _)
    evaluateOn := ev
    evaluateOn_lift := hspec.1
    evaluateOn_terminalLift := hterm
    growthTransport := derivGrowthConst hm T'
    growthTransport_raiseSideWeight := derivGrowthConst_raiseSideWeight hm T'
    growthControlInvariant := hshape
    sideNeed := derivSideNeed hm T'
    sideNeed_raiseSideWeight := derivSideNeed_raiseSideWeight hm T'
    prepare_transitions := rootPrepare_transitions hm T'
    prepare_held := hheld
    prepare_growthExtension := fun _ _ h => rootPrepare_growthExtension hm T' h
    prepare_raiseSideWeight := rootPrepare_raiseSideWeight hm T'
    growthOfBase := derivGrowthTransport hm T' core hcut ev hspec hdom hzero stable
    boundsOfBase := hB.toPrepared
    prepare_roomFit := hfit
    prepare_keepsIn := hkept }, rfl, hB, (fun R => hspec.2.2.2.2 R _ (PacketRequest.refines_refl _)), hspec.2.2.2.2,
    ⟨fun R O h T E l sign α => (hspec.2.2.1 R O h T E l sign α).1,
      fun R O h T E c => ⟨(hspec.2.2.2.2 R O h T E c).1, hcutLift R O h T E c⟩,
      derivativeEvaluation_covers hm T' core hcut ev hspec hdom stable⟩⟩

/-- The loose evaluation map of the derivative core: a request is prepared by the
demand of the derivative tail (the slot-extended words, the mixed fibers and the
symbols' demands); the derivative raws are evaluated by the derivative tail and
everything else by the packet's evaluation; growth and differentiated bounds are
transported from the tail's request-level growth and tail bounds (transitions back
to uniform transitions of the core). The derivative tail keeps the factors
of the sources used in its product rule.
Source: 04-calculus.tex:95–127,245–313,356–402,407–429. -/
theorem derivativeEvaluationMap_exists (C : PacketCore Tag F n b) (D : PacketData C)
    (hm : 0 < m) (slot : ComplexDerivativeSlot (n + k))
    (T' : PacketTailCore C D ⟨0, hm⟩ 0
      (fun sign => liftedIndependentJet (C.raw sign (rootLabel hm)) [slot]))
    (core : PacketCore Tag F n b) (htree : core.tree = T'.atlas.tree)
    (hraw : core.raw = T'.atlas.raw) (hbatlas : core.backgroundAtlas = C.backgroundAtlas)
    (hbackground : core.background = C.background) (hlog : core.logarithm = C.logarithm)
    (hfirst : core.firstBand = C.firstBand) (hcut : core.Cutoff = C.Cutoff)
    (hcutoff : HEq core.cutoff C.cutoff) (theta : PacketRequest m n k b → ℝ)
    (hcontrols : SourceTruncatedTailFactorTransport T' theta) (stable : TailBackstepStable T')
    (hfringe : FringeCovered hm T') (hfit : PreparationRoomFit C core (rootPrepare hm T'))
    (hkept : PreparationKeepsFittedRoomsIn core (rootPrepare hm T'))
    (hheld : PreparationKeepsHeld C (rootPrepare hm T'))
    (hshape : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' →
      (∀ K, derivGrowthConst hm T' L K = derivGrowthConst hm T' L' K) ∧
        (rootPrepare hm T' L).SameGrowthShape (rootPrepare hm T' L')) :
    ∃ M : LooseEvaluationMap C core, M.prepare = rootPrepare hm T' ∧
      SourceBoundsTransport M.prepare M.refines M.evaluateOn M.sideNeed ∧
      ∀ R T E c, (M.evaluate R T E).cutoffDomain c = E.cutoffDomain (cast hcut c) ∧
        ∀ word z, ((M.evaluate R T E).cutoff c).jet word z =
          (E.cutoff (cast hcut c)).jet word z := by
  obtain ⟨M, hprep, hbounds, hcutoffEval, _⟩ :=
    derivativeEvaluationMap_exists_with_sources C D hm slot T' core htree hraw hbatlas hbackground
      hlog hfirst hcut hcutoff theta hcontrols stable hfringe hfit hkept hheld hshape
  exact ⟨M, hprep, hbounds, hcutoffEval⟩

/-- The finite preparation of the differentiated root tail keeps the held
demands, with the fixed zero items of the packet.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:95–127,280–304,356–402. -/
def DerivativeTailHeld {C : PacketCore Tag F n b} (D : PacketData C) (S : OwningDerivativeSymbols C)
    (slot : ComplexDerivativeSlot (n + k)) : Prop :=
  ∀ (hm : 0 < m)
    (reachable : ∀ sign, reachableRawPrefix (packetTailCoreOfBase C D hm).atlas.tree sign
      (Nat.le_of_lt (⟨0, hm⟩ : Fin m).isLt) (0 : Space 0))
    (control : DerivativeProductControl (packetTailCoreOfBase C D hm) slot
      (fun q (_ : (⟨0, hm⟩ : Fin m) ≤ q) => S q slot)),
    (derivativeTailCoreOf (packetTailCoreOfBase C D hm) slot
      (fun q (_ : (⟨0, hm⟩ : Fin m) ≤ q) => S q slot) reachable control).HeldWithZeros

/-- A packet core has a first band, so there is no packet without bands. -/
theorem derivativeConstruction_noBands (C : PacketCore Tag F n b) (D : PacketData C)
    (S : OwningDerivativeSymbols C) (slot : ComplexDerivativeSlot (n + k)) (hm : m = 0) :
    Nonempty (DerivativeConstruction C S slot) := by
  subst hm
  exact C.firstBand.elim0

/-- At the first band all symbols participate in the finite product rule.
Source: 04-calculus.tex:356–402. -/
private theorem derivativeTail_mixed (C : PacketCore Tag F n b) (D : PacketData C)
    (hm : 0 < m) (S : OwningDerivativeSymbols C) (slot : ComplexDerivativeSlot (n + k))
    (sign : Bool) (α : PacketLabel m) :
    (derivAtlas (packetTailCoreOfBase C D hm) slot (fun q _ => S q slot)).raw sign α =
      derivRaw C.toPacketAtlas (fun q => (S q slot).atlas) C.firstBand 0 slot sign α := by
  let T := packetTailCoreOfBase C D hm
  let σ := fun q (_ : (⟨0, hm⟩ : Fin m) ≤ q) => S q slot
  have hs : symAtlas T.atlas σ = fun q => (S q slot).atlas := by
    funext q
    exact dif_pos (show (⟨0, hm⟩ : Fin m) ≤ q from Nat.zero_le _)
  have hp : C.firstBand = ⟨0, hm⟩ := Fin.ext C.firstBand_zero
  have raw := (derivAtlas_spec T slot σ).2.2.2 sign α
  rw [hs] at raw
  rw [hp]
  exact raw

/-- The derivative core: raws are the independent derivative of the packet's
raws plus the mixed children of the symbol tails, by the finite raw product
fibers; the tree is the formal monomial rule; the evaluation map evaluates the
packet's raws at the slot-extended words and the symbol tails along the same
test, and transports growth and differentiated bounds. The symbols are used
through their local formulas (`actual`, with `LiftedFunction.overlap` near each
point) and their estimates along the families of the derivative's requests.
Source: 04-calculus.tex:95–127,245–313,356–402. The differentiated symbols retain the source bounds
at this slot and the same finite formulas on a longer backward interval,
03-separation.tex:1380–1392 and 04-calculus.tex:46–77,356–402,407–429. -/
theorem derivativeConstruction_exists_with_sources (C : PacketCore Tag F n b) (D : PacketData C)
    (S : OwningDerivativeSymbols C)
    (slot : ComplexDerivativeSlot (n + k))
    (hsource : ∀ q, ∃ theta : PacketRequest m n k b → ℝ, (∀ R, 0 < theta R) ∧
      Hilbert16.IndependentDerivatives.OwningSymbolFactorTransport (S q slot) theta ∧
      Hilbert16.IndependentDerivatives.SymbolBackstepStable (S q slot))
    (hheld : DerivativeTailHeld D S slot) :
    ∃ K : DerivativeConstruction C S slot, DerivativeSourceCaptured D K := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst m
    exact C.firstBand.elim0
  let T := packetTailCoreOfBase C D hm
  let σ := fun q (_ : (⟨0, hm⟩ : Fin m) ≤ q) => S q slot
  have hroot := fun sign => reachableRawPrefix_zero T.atlas.tree sign 0
  choose factors hpos htransport hb using hsource
  let thetaS := fun q (_ : (⟨0, hm⟩ : Fin m) ≤ q) => factors q
  have base := packetTail_factorTransport C D hm
  have symbols : ∀ q h, OwningSymbolFactorTransport (σ q h) (thetaS q h) :=
    fun q _ => htransport q
  have control := derivativeProductControl_of_origins T slot σ (thetaS := thetaS) base symbols
  let T' := derivativeTailCoreOf T slot σ hroot control
  let theta := fun R => derivativeSourceMinimum T slot σ (fun _ => 1) thetaS R / 2
  have hcontrols : SourceTruncatedTailFactorTransport T' theta :=
    (derivativeTail_source_controls T slot σ hroot (fun _ => 1) thetaS
      (fun _ => zero_lt_one) (fun q _ => hpos q) base symbols).2
  have hsrc : T'.SourceTruncated := by
    intro R hR hG W hW ι A E B K hK hside
    obtain ⟨TB, _, htr⟩ := hcontrols R hR hG W hW ι A E B K hK hside
    exact ⟨TB, htr⟩
  have hT' := (derivativeTailCoreOf_spec T slot σ hroot control).1
  let T'' := fringeTailCoreOf hm T'
  have hfringe := (fringeTailCoreOf_spec hm T' hsrc).2
  have stable : TailBackstepStable T'' := fringeTail_backstep hm T'
    (derivativeTail_backstep T slot σ hroot control (packetTail_backstep C D hm)
      (fun q _ => hb q))
  have htrunc := fringeTail_truncatedFactorTransport hm T' theta hcontrols
  let X := T''.demand_itemFits.choose
  have hX := T''.demand_itemFits.choose_spec
  obtain ⟨core, hcore, htree, hraw, hbatlas, hbackground, hlog, hlift, hreal, hfree, hfirst, hcut, hcutoff,
    hprim, hlt, hll, hlu, hactual⟩ := derivativeCore_exists_captured C D hm slot T' X
  have hformal : ∀ sign, (core.tree.array sign).toHahnSeries =
      differentiatedArraySeries S slot sign (C.tree.array sign) := by
    intro sign
    rw [htree, hT' sign]
    rfl
  obtain ⟨hfit, hroom⟩ := derivRoomFit hm T'' core X hX
    (fun t U hU => by rw [hlt t]; exact List.mem_append_left _ hU)
    (fun x U hU => by rw [hll x]; exact List.mem_append_left _ hU)
    (fun u U hU => by rw [hlu u]; exact List.mem_append_left _ (List.mem_append_left _ hU))
  obtain ⟨M, hMprep, hM, hMc, _, hMs⟩ := derivativeEvaluationMap_exists_with_sources C D hm slot T'' core
    htree hraw
    hbatlas hbackground hlog hfirst hcut hcutoff
    (fun R => theta (fringeTailSourceRequest T'.atlas R)) htrunc stable hfringe hfit
    (PreparationKeepsFittedRoomsIn.of_itemwise hroom)
    (rootPrepare_keepsHeld hm T'' (fringeTailCoreOf_heldWithZeros hm T' (hheld hm hroot control)))
    (rootTail_shape hm T'')
  have hpos := differentiated_positive C S slot core.tree.array hformal
  let K : DerivativeConstruction C S slot := {
    core := core
    restriction := {
      backgroundAtlas := hbatlas
      background := hbackground
      logarithm := hlog
      lift := hlift
      real_subset := hreal.le
      cofinal := fun R => ⟨R, R.refines_refl, fun T => Filter.Eventually.of_forall
        (fun q => by rw [hreal]; exact T.point_admissible q)⟩ }
    primitiveLift_injective := hprim
    free_domain := hfree
    room := hreal.ge
    actual := hactual
    formal := hformal
    positive := hpos.1
    strict_positive := hpos.2
    evaluationMap := M
    formula := fun sign α hm => by rw [hraw]; exact T'.formula sign α hm
    source_bounds := hM
    cutoffType := hcut
    cutoff_eq := heq_apply_cast hcut hcutoff
    evaluate_cutoff := hMc
    roomFit := by
      unfold LooseRoomFitTransport
      rw [hMprep]
      exact hfit
    prepare_room := by
      rw [hMprep]
      exact hroom
    itemLists := ⟨X, fun t => by rw [hlt t, htree], hll, hlu⟩ }
  refine ⟨K, ⟨⟨hm, T', X, hcore, hsrc, hMprep, hX⟩, hMs, ?_, ⟨hm, hroot, control, hcore, hMprep⟩⟩⟩
  intro sign α
  change core.raw sign α = _
  rw [hraw]
  exact derivativeTail_mixed C D hm S slot sign α

/-- The derivative construction retains the root tail that determines its core.
Source: 04-calculus.tex:95–127,356–402. The differentiated symbols retain the source bounds
at this slot and the same finite formulas on a longer backward interval,
03-separation.tex:1380–1392 and 04-calculus.tex:46–77,356–402,407–429. -/
theorem derivativeConstruction_exists_captured (C : PacketCore Tag F n b) (D : PacketData C)
    (S : OwningDerivativeSymbols C)
    (slot : ComplexDerivativeSlot (n + k))
    (hsource : ∀ q, ∃ theta : PacketRequest m n k b → ℝ, (∀ R, 0 < theta R) ∧
      Hilbert16.IndependentDerivatives.OwningSymbolFactorTransport (S q slot) theta ∧
      Hilbert16.IndependentDerivatives.SymbolBackstepStable (S q slot))
    (hheld : DerivativeTailHeld D S slot) :
    ∃ K : DerivativeConstruction C S slot, DerivativeCoreCaptured D slot K.core := by
  obtain ⟨K, hK⟩ := derivativeConstruction_exists_with_sources C D S slot hsource hheld
  exact ⟨K, hK.coreCaptured⟩

/-- A derivative construction exists for each fixed independent slot.
Source: `04-calculus.tex:356–402`. The differentiated symbols retain the source bounds
at this slot and the same finite formulas on a longer backward interval,
03-separation.tex:1380–1392 and 04-calculus.tex:46–77,356–402,407–429. -/
theorem derivativeConstruction_exists (C : PacketCore Tag F n b) (D : PacketData C)
    (S : OwningDerivativeSymbols C) (slot : ComplexDerivativeSlot (n + k))
    (hsource : ∀ q, ∃ theta : PacketRequest m n k b → ℝ, (∀ R, 0 < theta R) ∧
      Hilbert16.IndependentDerivatives.OwningSymbolFactorTransport (S q slot) theta ∧
      Hilbert16.IndependentDerivatives.SymbolBackstepStable (S q slot))
    (hheld : DerivativeTailHeld D S slot) :
    Nonempty (DerivativeConstruction C S slot) := by
  obtain ⟨K, _⟩ := derivativeConstruction_exists_captured C D S slot hsource hheld
  exact ⟨K⟩

end Hilbert16.IndependentDerivatives
