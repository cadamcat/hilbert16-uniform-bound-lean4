import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.OwningSymbols.LeafRoomDemand
import Hilbert16.OwningSymbols.Pending.DerivAtlas
import Hilbert16.OwningSymbols.Pending.DerivRequests
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The derivative atlas and the derivative demand

The demand of a derivative tail is the union of its requested part with the demand of
the tail at the tail request and the demands of the symbols at their requests, with its
ordinary room cut into the terminal coefficient domains of the tail, the derivative atlas
and the symbols, so that the terminal children at the last band are bounded by
compactness.
Source: 04-calculus.tex:245–313,356–402.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Classical in
/-- The sign and label of each use in a finite domain list. -/
def derivativeUseKeys (uses : List (PacketDomainUse m)) : Finset (Bool × PacketLabel m) :=
  (uses.map fun u => (u.sign, u.label)).toFinset

theorem mem_derivativeUseKeys {uses : List (PacketDomainUse m)} {x : Bool × PacketLabel m} :
    x ∈ derivativeUseKeys uses ↔ ∃ u ∈ uses, (u.sign, u.label) = x := by
  classical
  simp only [derivativeUseKeys, List.mem_toFinset, List.mem_map]

open Classical in
/-- The listed tail labels and the coefficient reads of its transition
fringes. The latter are used to cut the ordinary room. -/
def derivTailCoefficientKeys (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (slot : ComplexDerivativeSlot (n + k))
    (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  (derivTailRequest V S p π slot R).labels ∪ derivativeUseKeys
    ((R.transitions.flatMap fun t => (derivTailTransitions V S p π t).flatMap (transitionChildUses V)) ++
      derivChildUses V S p R)

open Classical in
/-- The listed symbol labels and the coefficient reads of its transition fringes. -/
def derivSymbolCoefficientKeys (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (q : Fin m) (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  (derivSymbolRequest V S p π q R).labels ∪ derivativeUseKeys
    (R.transitions.flatMap fun t => (derivSymbolTransitions V S p π q t).flatMap (transitionChildUses (S q)))

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
  (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)

/-- The derivative atlas of a tail. -/
def derivAtlas : PacketAtlas Tag F n b :=
  (derivAtlas_exists (π := π) T.atlas slot σ T.prefix_support).choose

theorem derivAtlas_spec :
    (derivAtlas T slot σ).tree.children = derivChildren T.atlas (symAtlas T.atlas σ) p ∧
      (∀ sign, ((derivAtlas T slot σ).tree.array sign).toHahnSeries =
        (slotDerivativeArray slot (T.atlas.tree.array sign)).toHahnSeries +
          ∑ q : Fin m, if h : p ≤ q then
            (exponentWeightArray q (T.atlas.tree.array sign)).toHahnSeries *
              ((σ q h).atlas.tree.array sign).toHahnSeries
          else 0) ∧
      (∀ sign ν, ((derivAtlas T slot σ).tree.array sign).coeff ν ≠ 0 →
        ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩) ∧
      ∀ sign α, (derivAtlas T slot σ).raw sign α =
        derivRaw T.atlas (symAtlas T.atlas σ) p π slot sign α :=
  (derivAtlas_exists (π := π) T.atlas slot σ T.prefix_support).choose_spec

theorem mem_bandsFrom {q : Fin m} (hq : q ∈ bandsFrom p) : p ≤ q :=
  (Finset.mem_filter.mp hq).2

/-- The demand of the symbol at one band from `p` on, at its request. -/
def symbolDemandAt (R : PacketRequest m n k b) (q : {q : Fin m // q ∈ bandsFrom p}) :
    PacketRequest m n k b :=
  (σ q.1 (mem_bandsFrom q.2)).demand (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q.1 R)
    ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).symbol q.1 (mem_bandsFrom q.2) R)

/-- The demands of the symbols, joined. -/
def symbolDemands (R : PacketRequest m n k b) : PacketRequest m n k b :=
  List.foldr (fun (q : {q : Fin m // q ∈ bandsFrom p}) (acc : PacketRequest m n k b) =>
      unionReq (symbolDemandAt T slot σ R q) acc)
    (tailRequested p π R) (bandsFrom p).attach.toList

/-- The tail demand of a derivative request. -/
def derivTailDemand (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    PacketRequest m n k b :=
  T.demand (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)
    ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).tail R hR)

/-- The demand of the derivative tail. -/
def derivDemand (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    PacketRequest m n k b :=
  unionReq (unionReq (tailRequested p π R) (derivTailDemand T slot σ R hR))
    (symbolDemands T slot σ R)

/-- The atlases whose terminal raws a derivative tail meets: the tail, the derivative
atlas and the symbol atlases. -/
def derivLeafAtlases : List (PacketAtlas Tag F n b) :=
  T.atlas :: derivAtlas T slot σ :: (List.finRange m).map (symAtlas T.atlas σ)

open Classical in
/-- Coefficient domains of the tail and symbol labels and of the retained
children on their transition fringes.
Source: 03-separation.tex:91–98; 04-calculus.tex:157–158,280–313. -/
def derivCutLabels (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  derivTailCoefficientKeys T.atlas (symAtlas T.atlas σ) p π slot R ∪
    (bandsFrom p).biUnion (fun q => derivSymbolCoefficientKeys T.atlas (symAtlas T.atlas σ) p π q R)

/-- The demand of the derivative tail with its room cut into the terminal coefficient domains of
`derivLeafAtlases` at the selected labels `derivCutLabels` (the labels of the abstract tail and
symbol demands are fitted by those demands themselves). All items of `derivDemand` are kept.
Source: 03-separation.tex:91–98; 04-calculus.tex:157–158,280–313. -/
def derivLeafDemand (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    PacketRequest m n k b :=
  leafRoomRequestSelected (derivLeafAtlases T slot σ) (derivCutLabels T slot σ R)
    (derivDemand T slot σ R hR)

/-- The derivative requests use one transition at a time for both
the tail and the owning symbols. The finite union over symbol bands
retains these origins, even for a fiber with several pairs.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem derivLeafDemand_transitions (L R : PacketRequest m n k b)
    (hL : PrefixTailRequest p π L) (hR : PrefixTailRequest p π R) :
    TransitionOrigins L.transitions R.transitions (derivLeafDemand T slot σ L hL).transitions
      (derivLeafDemand T slot σ R hR).transitions := by
  let S := symAtlas T.atlas σ
  let spec := derivRequestSpec T.atlas S p π slot
  have tail : TransitionOrigins L.transitions R.transitions
      (derivTailDemand T slot σ L hL).transitions (derivTailDemand T slot σ R hR).transitions := by
    refine TransitionOrigins.trans ?_ (T.demand_transitions _ _ (spec.tail L hL) (spec.tail R hR))
    refine TransitionOrigins.flatMap (derivTailTransitions T.atlas S p π) ?_
    intro u t ht
    rcases List.mem_cons.mp ht with rfl | rest
    · rfl
    obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp rest
    obtain ⟨pair, _, rfl⟩ := List.mem_map.mp hq
    rfl
  have symbol (q : {j : Fin m // j ∈ bandsFrom p}) :
      TransitionOrigins L.transitions R.transitions (symbolDemandAt T slot σ L q).transitions
        (symbolDemandAt T slot σ R q).transitions := by
    have H := mem_bandsFrom q.2
    refine TransitionOrigins.trans ?_ ((σ q.1 H).demand_transitions _ _
      (spec.symbol q.1 H L) (spec.symbol q.1 H R))
    refine TransitionOrigins.flatMap (derivSymbolTransitions T.atlas S p π q.1) ?_
    intro u t ht
    unfold derivSymbolTransitions at ht
    rcases List.mem_append.mp ht with root | fiber
    · split at root
      · obtain rfl := List.mem_singleton.mp root
        rfl
      · exact (List.not_mem_nil root).elim
    · split at fiber
      · obtain ⟨pair, _, rfl⟩ := List.mem_map.mp fiber
        rfl
      · exact (List.not_mem_nil fiber).elim
  have symbols : TransitionOrigins L.transitions R.transitions
      (symbolDemands T slot σ L).transitions (symbolDemands T slot σ R).transitions := by
    unfold symbolDemands
    induction (bandsFrom p).attach.toList with
    | nil => exact TransitionOrigins.identity _ _
    | cons q _ ih => exact (symbol q).append ih
  exact ((TransitionOrigins.identity _ _).append tail).append symbols

theorem derivDemand_refines_leaf (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    (derivDemand T slot σ R hR).Refines (derivLeafDemand T slot σ R hR) :=
  leafRoomRequestSelected_refines _ _ _

theorem derivDemand_refines (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    (tailRequested p π R).Refines (derivDemand T slot σ R hR) :=
  (unionReq_refines_left _ _).trans (unionReq_refines_left _ _)

theorem derivTailDemand_refines (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    (derivTailDemand T slot σ R hR).Refines (derivDemand T slot σ R hR) :=
  (unionReq_refines_right _ _).trans (unionReq_refines_left _ _)

theorem derivTailLeafDemand_refines (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    (derivTailDemand T slot σ R hR).Refines (derivLeafDemand T slot σ R hR) :=
  (derivTailDemand_refines T slot σ R hR).trans (derivDemand_refines_leaf T slot σ R hR)

theorem symbolDemands_refines (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    (symbolDemands T slot σ R).Refines (derivDemand T slot σ R hR) :=
  unionReq_refines_right _ _

/-- Request-level growth of the symbols at their requests (zero off the bands from `p`). -/
def symGrowth (L : PacketRequest m n k b) (K : ℝ) (q : Fin m) : ℝ :=
  if h : p ≤ q then (σ q h).growth (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q L) K else 0

/-- The side weights needed by the symbols at their requests. -/
def symSideNeed (R : PacketRequest m n k b) (K : ℝ) (q : Fin m) : ℝ :=
  if h : p ≤ q then (σ q h).sideNeed (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) K else 0

/-- A size bound for the mixed fibers (number of pairs and sizes of the weights) and the
words of a request, including the labels of its domain uses.
Source: 03-separation.tex:91–112 and 04-calculus.tex:101–127,245–313. -/
def derivGrowthExtra (L : PacketRequest m n k b) : ℝ :=
  ((tailGrowthLabels L).sum fun x => ∑ q : Fin m,
      ∑ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q x.1 x.2.1 x.2.2,
        (1 + ∑ l, |pr.1 l|)) +
    ((L.derivatives.sup List.length : ℕ) : ℝ) + 1

end

/-- An evaluation of the derivative atlas from evaluations of the tail and of the symbols:
on its domain the tail evaluation covers the label and the evaluations cover every
contributing mixed fiber pair; off its domain its jets vanish. -/
def DerivEvalSpec {C : PacketCore Tag F n b} {p : Fin m} (π : Space p.val)
    {slot : ComplexDerivativeSlot (n + k)} (V : PacketAtlas Tag F n b)
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (V' : PacketAtlas Tag F n b)
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    {W : PacketRequest m n k b} {T : PacketTest F n b W} {E : PacketEvaluation C T}
    (L : TailEvalOn S₁ V E) (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S V' E) : Prop :=
  (∀ sign α z, z ∈ L'.domain sign α →
    z ∈ L.domain sign α ∧
      ∀ q (h : p ≤ q), q.val < α.1.val →
        ∀ pr ∈ mixedFiber V (symAtlas V σ) p π q sign α.1 α.2,
          UnderPrefix p π ⟨α.1, pr.1⟩ → UnderPrefix q 0 ⟨α.1, pr.2⟩ →
            z ∈ L.domain sign ⟨α.1, pr.1⟩ ∧ z ∈ (Ls q h).domain sign ⟨α.1, pr.2⟩) ∧
  ∀ sign α word z, z ∉ L'.domain sign α → (L'.raw sign α).jet word z = 0

/-- The domains of a derivative evaluation are fixed by those of the tail and symbol
evaluations: a point lies in the domain of a label when it lies in the tail domain at the
label and, for every contributing mixed fiber pair, in the tail domain of its tail label
(under the prefix) and in the symbol domain of its symbol label (under the zero prefix).
Source: 04-calculus.tex:93–109,245–268,356–402. -/
def DerivEvalDomains {C : PacketCore Tag F n b} {p : Fin m} (π : Space p.val)
    {slot : ComplexDerivativeSlot (n + k)} (V : PacketAtlas Tag F n b)
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (V' : PacketAtlas Tag F n b)
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    {W : PacketRequest m n k b} {T : PacketTest F n b W} {E : PacketEvaluation C T}
    (L : TailEvalOn S₁ V E) (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S V' E) : Prop :=
  ∀ sign α z, z ∈ L'.domain sign α ↔
    z ∈ L.domain sign α ∧
      (∀ (q : Fin m) (_hq : p ≤ q) (_hlt : q.val < α.1.val)
        (pr : Space α.1.val × Space α.1.val)
        (_hpr : pr ∈ mixedFiber V (symAtlas V σ) p π q sign α.1 α.2),
        UnderPrefix p π ⟨α.1, pr.1⟩ → z ∈ L.domain sign ⟨α.1, pr.1⟩) ∧
      (∀ (q : Fin m) (hq : p ≤ q) (_hlt : q.val < α.1.val)
        (pr : Space α.1.val × Space α.1.val)
        (_hpr : pr ∈ mixedFiber V (symAtlas V σ) p π q sign α.1 α.2),
        UnderPrefix q 0 ⟨α.1, pr.2⟩ → z ∈ (Ls q hq).domain sign ⟨α.1, pr.2⟩)

end Hilbert16.OwningSymbols
