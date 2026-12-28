import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Owning-band symbols and differentiated packet trees

A logarithmic derivative symbol starts at its own band. Its later raw
coefficients retain their local functions, finite differentiated transitions
and supported defects. The full derivative of an expression is a separate
packet with an actual central function.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Evaluate an actual tail atlas on the current packet's independent inputs.
Domain uses retain the owning-band, owning-fringe or terminal-label guard.
Source: 04-calculus.tex:95–109,356–390. -/
structure TailEvaluation (V : PacketAtlas Tag F n b)
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) where
  domain : Bool → PacketLabel m → Set ℂ
  /-- The local smooth formula is available in a path neighborhood
  even at the side and at the start of the admitted interval.
  Source: 03-separation.tex:67–76,115–120 and 04-calculus.tex:95–109. -/
  domain_open : ∀ sign α, IsOpen (domain sign α)
  raw : ∀ sign α, LiftedEvaluation (V.raw sign α) (domain sign α) T.input
  lift : ∀ sign (j : Fin m) α, (raw sign ⟨j.castSucc, α⟩).lift = E.lift sign j
  /-- The late comparisons for an individual path.
  Source: 03-separation.tex:91–112 and 04-calculus.tex:34–42,73–77. -/
  coverageThreshold : RateThreshold m
  /-- A later start can be chosen on this very path.
  Source: 03-separation.tex:106–112 and 04-calculus.tex:73–77. -/
  coverage_ready : ∀ᶠ u in atTop, coverageThreshold.Ready T.path u
  /-- The active labels of this tail are covered on the actual test.
  Source: 03-separation.tex:91–119 and 04-calculus.tex:46–77,356–402. -/
  requested : ∀ sign (j : Fin m) α, (sign, ⟨j.castSucc, α⟩) ∈ R.labels →
    T.admittedRegion coverageThreshold sign j .band ⊆ domain sign ⟨j.castSucc, α⟩
  /-- Tail uses keep the band's owner and the parent's owning fringe.
  Source: 03-separation.tex:132–147 and 04-calculus.tex:95–109,356–402. -/
  domain_uses : ∀ u ∈ R.domainUses, u.backgroundNode = none →
    u.Owned →
    T.admittedRegion coverageThreshold u.sign u.owner u.region ⊆ domain u.sign u.label

/-- An actual differentiated tail remainder uses the current band's rate.
Its local formula is differentiated before the independent inputs are tested.
Source: 04-calculus.tex:315–402. -/
structure UniformTailTransition (V : PacketAtlas Tag F n b)
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (t : TransitionRequest m) (H : RateThreshold m) (K : ℝ) where
  truncation : PrefixTruncation V.tree t.sign t.band t.prefixValues t.budget
  remainder : ι → List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ
  /-- All retained terms use the same ready owning fringe.
  Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:46–77,101–109,141–158. -/
  local_remainder : ∀ i z, z ∈ ((A.test i).admittedRegion H t.sign t.band .fringe) →
    ∃ (W : Set (ComplexSpace (n + k)))
      (parent : (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).Representative)
      (child : ∀ a : truncation.terms,
        (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).Representative)
      (rate : (C.logarithm t.sign t.band t.band).Representative),
      IsOpen W ∧ (A.test i).input z ∈ W ∧
      W ⊆ (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).domain parent ∧
      (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).tag parent = (E i).lift t.sign t.band ∧
      (∀ a, W ⊆ (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).domain (child a) ∧
        (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).tag (child a) =
          (E i).lift t.sign t.band) ∧
      W ⊆ (C.logarithm t.sign t.band t.band).domain rate ∧
      (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band ∧
      ∀ word, remainder i word z = complexIndependentJet word (fun x =>
        (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value parent x -
          ∑ a : truncation.terms,
            Complex.exp (-(a.val : ℂ) *
              Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).value (child a) x)
          ((A.test i).input z)
  /-- The differentiated estimate uses that same interval.
  Source: 03-separation.tex:132–147 and 04-calculus.tex:46–77,101–109. -/
  estimate : ∀ i word, word ∈ R.derivatives → ∀ z,
    z ∈ ((A.test i).admittedRegion H t.sign t.band .fringe) →
      ‖remainder i word z‖ ≤ K * Real.exp
        (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)

/-- Every tail defect is a finite sum of the actual supported source types
of the current packet chart. Source: 04-calculus.tex:101–127,356–402. -/
structure TailSourceDecomposition {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T}
    (L : TailEvaluation V E) (sign : Bool) (j : Fin m) (α : Space j.val)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m) where
  count : ℕ
  source : Fin count → PacketSource E sign j H
  /-- Use the open atom domain on the ready band, including its side.
  Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:46–77,101–127. -/
  domain : T.mainRegion R H sign j α ⊆ L.domain sign ⟨j.castSucc, α⟩
  /-- The supported sum represents the defect on that same interval.
  Source: 03-separation.tex:174–205 and 04-calculus.tex:101–127,356–402. -/
  exact_sum : ∀ z ∈ T.mainRegion R H sign j α,
    liftedDefect (L.raw sign ⟨j.castSucc, α⟩) word direction z =
      ∑ q, (source q).value z
  root_count : j.val = 0 → count = 0

/-- Uniform finite-request bounds on the actual tail functions. Growth and
safe-column growth are measured at or below the side; transition and source
bounds keep their named forward domains.
Source: 03-separation.tex:149–205; 04-calculus.tex:101–122. -/
structure UniformTailBounds (V : PacketAtlas Tag F n b)
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (L : ∀ i, TailEvaluation V (E i)) where
  constant : ℝ
  constant_positive : 0 < constant
  threshold : RateThreshold m
  threshold_expressions : ∀ e ∈ threshold.comparisons,
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  /-- The family threshold covers the tail demand on the backward
  and forward interval of the original test. Source: 03-separation.tex:91–112
  and 04-calculus.tex:46–77,356–402. -/
  coverage : ∀ i sign α (z : ℂ), (A.test i).InWindow threshold z.re →
    (A.test i).MainDemandAt R sign α z → z ∈ (L i).domain sign α
  /-- The growth bound follows the actual occurrence of the tail label.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  growth : ∀ i sign (j : Fin m) α, ∀ word ∈ R.derivatives, ∀ z ∈ (A.test i).mainRegion R threshold sign j α,
      logPlusNorm (((L i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        constant * (((A.test i).geometry.determination sign j).scale j z).re +
          constant * (A.test i).path.enteringExceptional j
  /-- Near the side the exceptional term drops out for each demanded occurrence.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  side_growth : ∀ i sign (j : Fin m) α, ∀ word ∈ R.derivatives, ∀ z ∈ (A.test i).admittedRegion threshold sign j .fringe,
    (A.test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((L i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        constant * (((A.test i).geometry.determination sign j).scale j z).re
  /-- A column and its entering collars serve the finitely many requested derivatives
  together.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  safe_columns : ∀ i a, (A.test i).path.start < a →
    (∀ u ∈ Set.Icc a (a + R.safeIntervalLength), threshold.Ready (A.test i).path u) →
    ∃ u ∈ Set.Icc a (a + R.safeIntervalLength),
      SafeColumn (E i) threshold constant u ∧
      (∀ sign (j : Fin m) α, ∀ word ∈ R.derivatives, ∀ z ∈ (A.test i).mainRegion R threshold sign j α, z.re = u →
          logPlusNorm (((L i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
            constant * (((A.test i).geometry.determination sign j).scale j z).re) ∧
      (∀ sign (j : Fin m) (hj : 0 < j.val) α,
        (A.test i).path.scale j u /
          Real.rpow ((A.test i).path.referenceLog j u) ((A.test i).geometry.sidePower + 3) <
            (A.test i).path.enteringExceptional j →
        ∀ word ∈ R.derivatives, ∀ z,
        z ∈ ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
        z ∈ ((A.test i).geometry.room sign j).domain →
        (A.test i).InWindow threshold z.re →
        (A.test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z →
        |(A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
          (A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
            R.collarWindowConstant * Real.log (2 + (A.test i).path.enteringExceptional j) →
          logPlusNorm (((L i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
            constant * (((A.test i).geometry.determination sign j).scale j z).re)
  transition : ∀ t ∈ R.transitions, UniformTailTransition V A E t threshold constant
  sourceCount : ℕ
  sourcePrecision : ℝ
  sourcePrecision_positive : 0 < sourcePrecision
  /-- Decompose the differentiated defect wherever the tail label is requested, including an
  owned use.
  See 03-separation.tex:174–205 and 04-calculus.tex:101–109,407–429. -/
  sources : ∀ i sign (j : Fin m) α, R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
    ∀ word ∈ R.derivatives, ∀ direction,
      TailSourceDecomposition (L i) sign j α word direction threshold
  source_count : ∀ i sign j α ha word hw direction,
    (sources i sign j α ha word hw direction).count ≤ sourceCount
  source_precision : ∀ i sign j α ha word hw direction q,
    sourcePrecision ≤ ((sources i sign j α ha word hw direction).source q).precision
  source_prefactor : ∀ i sign j α ha word hw direction q,
    ((sources i sign j α ha word hw direction).source q).prefactor ≤ constant
  source_cost : ∀ i sign j α ha word hw direction q,
    sourcePrecision ≤ ((sources i sign j α ha word hw direction).source q).costLower

/-- The precise formula for D log W_i at its owning band. -/
def owningSymbolFormula (C : PacketCore Tag F n b) (sign : Bool) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) : PacketFormula C :=
  .mul (.constant (-1)) (.differentiate slot (.exp (.atom (.logarithm sign i i))))

/-- A symbol has a genuine later-band tail tree, beginning at coordinate i.
It is not identified with the value of the rate in an earlier background.
Source: 04-calculus.tex:356–390. -/
structure OwningDerivativeSymbol (C : PacketCore Tag F n b) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) where
  atlas : PacketAtlas Tag F n b
  actual : ∀ sign, LocalPacketFormula C (atlas.raw sign ⟨i.castSucc, 0⟩)
    (owningSymbolFormula C sign i slot)
  support : ∀ sign ν, (atlas.tree.array sign).coeff ν ≠ 0 →
    (∀ j, j < i → exponentCoordinates m ν j = 0) ∧ 0 ≤ exponentCoordinates m ν i
  /-- The zero prefix below the owning band is a branch of the tree: the owning root `⟨i, 0⟩`
  is reached from the root through zero children (the symbol is a tail beginning at coordinate
  `i`, below which every exponent is zero).
  Source: 03-separation.tex:62–76; 04-calculus.tex:356–390. -/
  zero_reachable : ∀ sign (j : Fin m), j < i → (0 : ℝ) ∈ atlas.tree.children sign j 0
  /-- Finite local formulas identify the germs of every later non-terminal raw;
  terminal raws agree with their ordinary coefficients where those are defined
  (`terminal_identity`).
  Source: 04-calculus.tex:93–109,223–241,356–390. -/
  formula : ∀ sign α, α.1.val ≠ m → ∃ f : PacketFormula C, LocalPacketFormula C (atlas.raw sign α) f
  demand : ∀ R : PacketRequest m n k b, TailRequest i R → PacketRequest m n k b
  /-- Prepare every requested output and both owning roots in the input demand.
  Source: 04-calculus.tex:95–127,245–313,356–390. -/
  demand_refines : ∀ (R : PacketRequest m n k b) (hR : TailRequest i R),
    (requestedTailRequest i R).Refines (demand R hR)
  demand_guarded : ∀ (R : PacketRequest m n k b) (hR : TailRequest i R),
    TailUsesGuarded R → TailUsesGuarded (demand R hR)
  /-- The demand adds finite demands and orders only, as a loose preparation. -/
  demand_loose : ∀ (R : PacketRequest m n k b) (hR : TailRequest i R),
    RequestControlsLoose (demand R hR) R
  demand_raiseSideWeight : ∀ (R : PacketRequest m n k b) (hR : TailRequest i R)
    (W : ℝ), demand (R.raiseSideWeight W) hR = (demand R hR).raiseSideWeight W
  /-- Every required transition is generated by a transition at
  the same band. Keeping that input entry keeps the generated entry.
  Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
  demand_transitions : ∀ (L R : PacketRequest m n k b) (hL : TailRequest i L)
    (hR : TailRequest i R),
    TransitionOrigins L.transitions R.transitions
      (demand L hL).transitions (demand R hR).transitions
  demand_growthExtension : ∀ (L R : PacketRequest m n k b) (hL : TailRequest i L)
    (hR : TailRequest i R), L.GrowthExtension R →
      (demand L hL).GrowthExtension (demand R hR)
  /-- The demand is monotone in the request: the demand of a later request refines the
  earlier one's (the source prepares a later finite request by the same finite rule,
  03-separation.tex:91–112; a preparation by symbol demands is then monotone, as the room-fit
  sidecar of the derivative map asks, Blueprint/FlagCalculus/PreparedRoomFit.lean).
  Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,95–127,356–390. -/
  demand_mono : ∀ (L R : PacketRequest m n k b) (hL : TailRequest i L)
    (hR : TailRequest i R), L.Refines R → (demand L hL).Refines (demand R hR)
  /-- The demand reads only the shape of the request: requests with the same labels, domain
  uses, transitions and words have demands with the same shape (its room cuts may differ).
  Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
  demand_sameShape : ∀ (L L' : PacketRequest m n k b) (hL : TailRequest i L)
    (hL' : TailRequest i L'), L.SameGrowthShape L' → (demand L hL).SameGrowthShape (demand L' hL')
  /-- The demand fits item by item on lists of its own (`DemandItemFits`): the base
  terminal labels, requirements and base item domains that the demand of a later request adds are
  base domains of items the later request adds, and its room cuts are idle on a room inside those
  lists. The lists are chosen with the tail, before any request.
  Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
  demand_itemFits : ∃ X : ItemDomainLists m n b, ∀ (L R : PacketRequest m n k b)
    (hL : TailRequest i L) (hR : TailRequest i R), L.Refines R →
      DemandItemFits C X L R (demand L hL) (demand R hR)
  /-- The demand of an item-free request (`PacketRequest.ItemFree` over the two owning roots)
  adds only domains of one finite list of open neighbourhoods of the germ point, chosen with the
  symbol before any request, and its room cuts are idle on every room inside the request's room
  whose closure lies in that list (`DemandFloor`). The request's labels are restricted to
  the owning roots; the floor bounds any additional domains and room cuts introduced by its demand.
  Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
  demand_floor : ∃ Lst : List (Set (ComplexSpace n)),
    (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
    (∀ U ∈ Lst, IsOpen U) ∧
    ∀ (E : PacketRequest m n k b) (hE : TailRequest i E), E.ItemFree (PacketRequest.rootPair i 0) →
      DemandFloor C Lst E (demand E hE)
  /-- The requested tail and both owning roots are evaluated along every test
  refining the input demand. Source: 04-calculus.tex:95–127,245–313,356–390. -/
  evaluate : ∀ (R : PacketRequest m n k b) (hR : TailRequest i R)
    (W : PacketRequest m n k b), (demand R hR).Refines W →
    ∀ (T : PacketTest F n b W) (E : PacketEvaluation C T), TailEvalOn (requestedTailRequest i R) atlas E
  /-- Forgetting demands at an unchanged backstep preserves the evaluated domains.
  Source: 03-separation.tex:91–112, 04-calculus.tex:93–109,356–390. -/
  evaluate_weaken : ∀ (R : PacketRequest m n k b) (hR : TailRequest i R)
    (W W' : PacketRequest m n k b) (hW : (demand R hR).Refines W) (hW' : (demand R hR).Refines W')
    (h : W.Refines W') (hB : W.backstep = W'.backstep)
    (T : PacketTest F n b W') (E : PacketEvaluation C T),
    (evaluate R hR W hW (T.weaken h) (E.weaken h)).domain = (evaluate R hR W' hW' T E).domain
  /-- Request-level growth constants of the tail labels. -/
  growth : PacketRequest m n k b → ℝ → ℝ
  growth_raiseSideWeight : ∀ (L : PacketRequest m n k b) (W K : ℝ),
    growth (L.raiseSideWeight W) K = growth L K
  /-- The growth constants read only the shape of the smaller request.
  Source: 03-separation.tex:93–103; 04-calculus.tex:245–313. -/
  growth_sameShape : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' →
    ∀ K, growth L K = growth L' K
  /-- Grow the requested smaller labels on the requested output evaluation,
  using the prepared input labels. Source: 04-calculus.tex:288–304,356–390. -/
  growthOfBase : ∀ (R : PacketRequest m n k b) (hR : TailRequest i R)
    (W : PacketRequest m n k b) (hW : (demand R hR).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (L : PacketRequest m n k b) (hL : TailRequest i L) (K : ℝ), L.GrowthExtension R →
    PacketLabelGrowth A E (demand L hL) K →
      TailLabelGrowth L (requestedTailRequest i R) atlas A
        (fun a => evaluate R hR W hW (A.test a) (E a)) (growth L K)
  /-- The side weight that absorbs the tail's logarithmic losses. -/
  sideNeed : PacketRequest m n k b → ℝ → ℝ
  sideNeed_raiseSideWeight : ∀ (R : PacketRequest m n k b) (W K : ℝ),
    sideNeed (R.raiseSideWeight W) K = sideNeed R K
  /-- On a supplied family paying the input demand's growth and side weight,
  bound the requested tail and both owning roots.
  Source: 04-calculus.tex:95–127,245–313,356–402. -/
  bounds : ∀ (R : PacketRequest m n k b) (hR : TailRequest i R), TailUsesGuarded R →
    ∀ (W : PacketRequest m n k b) (hW : (demand R hR).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
    PacketLabelGrowth A E (demand R hR) K → sideNeed R K ≤ R.minimumSideWeight →
      Nonempty (TailBoundsOn (requestedTailRequest i R) atlas A E B
        (fun a => evaluate R hR W hW (A.test a) (E a)))

abbrev OwningDerivativeSymbols (C : PacketCore Tag F n b) :=
  ∀ i : Fin m, ∀ slot : ComplexDerivativeSlot (n + k), OwningDerivativeSymbol C i slot

/-- The ordinary coefficient derivative in an independent complex slot. -/
def coefficientSlotDerivative (slot : ComplexDerivativeSlot (n + k))
    (c : ComplexOrdinaryGerm b) : ComplexOrdinaryGerm b :=
  if h : slot.1.val < n then
    ComplexOrdinaryGerm.ofFun (fun _ => if slot.2 then Complex.I else 1) analyticAt_const *
      ComplexOrdinaryGerm.directionalDerivative (Pi.single ⟨slot.1.val, h⟩ 1) c
  else 0

@[simp]
theorem coefficientSlotDerivative_zero (slot : ComplexDerivativeSlot (n + k)) :
    coefficientSlotDerivative slot (0 : ComplexOrdinaryGerm b) = 0 := by
  unfold coefficientSlotDerivative
  split <;> simp only [ComplexOrdinaryGerm.directionalDerivative_zero, mul_zero]

def slotDerivativeArray (slot : ComplexDerivativeSlot (n + k))
    (A : Retest.CoefficientArray m (ComplexOrdinaryGerm b)) :
    Retest.CoefficientArray m (ComplexOrdinaryGerm b) where
  coeff ν := coefficientSlotDerivative slot (A.coeff ν)
  prefixLeftFinite := A.prefixLeftFinite.mono (by
    intro ν hν hzero
    apply hν
    change coefficientSlotDerivative slot (A.coeff ν) = 0
    rw [hzero, coefficientSlotDerivative_zero])

def exponentWeightArray (i : Fin m) (A : Retest.CoefficientArray m (ComplexOrdinaryGerm b)) :
    Retest.CoefficientArray m (ComplexOrdinaryGerm b) where
  coeff ν := ComplexOrdinaryGerm.ofFun (fun _ => (exponentCoordinates m ν i : ℂ))
    analyticAt_const * A.coeff ν
  prefixLeftFinite := A.prefixLeftFinite.mono (by
    intro ν hν hzero
    exact hν (by simp only [hzero, mul_zero]))

/-- The full monomial rule uses the actual owning-band tail arrays. -/
def differentiatedArraySeries {C : PacketCore Tag F n b} (S : OwningDerivativeSymbols C)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool)
    (A : Retest.CoefficientArray m (ComplexOrdinaryGerm b)) :
    HahnSeries (Retest.FlagExponent m) (ComplexOrdinaryGerm b) :=
  (slotDerivativeArray slot A).toHahnSeries +
    ∑ i, (exponentWeightArray i A).toHahnSeries *
      ((S i slot).atlas.tree.array sign).toHahnSeries

/-- A complete derivative packet retains the independent local derivative,
the prefixwise formal monomial rule and full differentiated PacketData.
Every representative is differentiated on its own domain, so the derivative
core keeps the whole real room; only finite requests shrink ordinary rooms.
The derivative packet is evaluated from the input's own tests: a request is
prepared by adding the slot to its derivative words (and raising the jet
order), the derivative raws are slot jets of the input raws, and growth and
differentiated bounds are transported from the input (`evaluationMap`).
Source: 03-separation.tex:93–100; 04-calculus.tex:95–127,356–402. -/
structure IndependentDerivativePacket (C : PacketCore Tag F n b)
    (S : OwningDerivativeSymbols C) (slot : ComplexDerivativeSlot (n + k)) where
  core : PacketCore Tag F n b
  data : PacketData core
  path_supply : PacketPathSupply core data
  restriction : PacketRestriction C core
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

end Hilbert16.Blueprint
