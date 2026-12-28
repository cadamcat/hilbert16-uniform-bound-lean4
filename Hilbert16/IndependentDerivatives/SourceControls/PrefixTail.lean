import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.Pending.BackgroundDemandMono
import Hilbert16.OwningSymbols.Pending.BackgroundDemandShape
import Hilbert16.OwningSymbols.Pending.BackgroundDemandSpec
import Hilbert16.OwningSymbols.Pending.BackgroundEvalWeaken
import Hilbert16.OwningSymbols.Pending.BackgroundGrowth
import Hilbert16.OwningSymbols.Pending.BackgroundItemFits
import Hilbert16.OwningSymbols.Pending.BackgroundLabelBounds
import Hilbert16.OwningSymbols.Pending.BackgroundTransitions
import Hilbert16.OwningSymbols.Pending.LeafRoomMono
import Hilbert16.OwningSymbols.Pending.LeafRoomSpec
import Hilbert16.OwningSymbols.Pending.OpenBackgroundDemandFloor
import Hilbert16.OwningSymbols.Pending.RestrictedAtlasFormula
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Background tails with the fixed prefix path retained

Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:141–158,356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The children of a tree with the fixed prefix path `π` adjoined at every band `j < p`:
the coordinate `π j` is a child of the prefix `π` up to `j`. -/
private def prefixPathChildren (T : PacketTree m n b) (p : Fin m) (π : Space p.val)
    (sign : Bool) (j : Fin m) (α : Space j.val) : Set ℝ :=
  T.children sign j α ∪ {x : ℝ | ∃ h : j.val < p.val,
    (∀ l : Fin j.val, α l = π ⟨l.val, lt_trans l.isLt h⟩) ∧ x = π ⟨j.val, h⟩}

private theorem prefixPathChildren_left_finite (T : PacketTree m n b) (p : Fin m) (π : Space p.val)
    (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) :
    (prefixPathChildren T p π sign j α ∩ Set.Iic M).Finite := by
  have hB : {x : ℝ | ∃ h : j.val < p.val,
      (∀ l : Fin j.val, α l = π ⟨l.val, lt_trans l.isLt h⟩) ∧ x = π ⟨j.val, h⟩}.Finite := by
    apply Set.Subsingleton.finite
    rintro x ⟨h1, -, rfl⟩ y ⟨h2, -, rfl⟩
    rfl
  refine Set.Finite.subset ((T.children_left_finite sign j α M).union
    (hB.inter_of_left (Set.Iic M))) ?_
  rintro x ⟨hx | hx, hM⟩
  · exact Set.mem_union_left _ ⟨hx, hM⟩
  · exact Set.mem_union_right _ ⟨hx, hM⟩

private theorem mem_prefixPathChildren_left (T : PacketTree m n b) (p : Fin m) (π : Space p.val)
    {sign : Bool} {j : Fin m} {α : Space j.val} {x : ℝ} (h : x ∈ T.children sign j α) :
    x ∈ prefixPathChildren T p π sign j α :=
  Set.mem_union_left _ h

private theorem mem_prefixPathChildren_self (T : PacketTree m n b) (p : Fin m) (π : Space p.val)
    (sign : Bool) {j : Fin m} {α : Space j.val} (hj : j.val < p.val)
    (hα : ∀ l : Fin j.val, α l = π ⟨l.val, lt_trans l.isLt hj⟩) :
    π ⟨j.val, hj⟩ ∈ prefixPathChildren T p π sign j α :=
  Set.mem_union_right _ ⟨hj, hα, rfl⟩

private theorem prefixPathChildren_eq_of_le (T : PacketTree m n b) (p : Fin m) {j : Fin m}
    (π : Space p.val) (sign : Bool) (α : Space j.val) (hpj : p ≤ j) :
    prefixPathChildren T p π sign j α = T.children sign j α := by
  refine Set.union_eq_left.mpr ?_
  rintro x ⟨h, -⟩
  exact absurd h (not_lt.mpr hpj)

/-- The tree with the fixed prefix path adjoined strictly below band `p`. Its coefficient
array is that of the given tree, and its absent children are a subset of the old ones. -/
private def prefixTailTree (T : PacketTree m n b) (p : Fin m) (π : Space p.val) :
    PacketTree m n b where
  children := prefixPathChildren T p π
  children_left_finite := prefixPathChildren_left_finite T p π
  array := T.array
  absent_leaf := fun sign ν j h =>
    T.absent_leaf sign ν j (fun hm => h (mem_prefixPathChildren_left T p π hm))

/-- The atlas with the augmented tree and the raws, central data and coefficients of `V`. -/
def prefixTailAtlas (V : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val) :
    PacketAtlas Tag F n b where
  tree := prefixTailTree V.tree p π
  raw := V.raw
  raw_independent := V.raw_independent
  central := V.central
  central_holomorphic := V.central_holomorphic
  root_coverage := V.root_coverage
  root_identity := V.root_identity
  coefficient := V.coefficient
  terminal_identity := V.terminal_identity
  absent_raw := fun sign j α a ha r x hx =>
    V.absent_raw sign j α a (fun hm => ha (mem_prefixPathChildren_left V.tree p π hm)) r x hx

private theorem prefixTailChildren_eq (V : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
    (sign : Bool) {j : Fin m} (α : Space j.val) (hpj : p ≤ j) :
    (prefixTailAtlas V p π).tree.children sign j α = V.tree.children sign j α :=
  prefixPathChildren_eq_of_le V.tree p π sign α hpj

/-- A tail evaluation along the augmented atlas: the raws, domains and lifts are unchanged.
See 04-calculus.tex:95–109,245–261,288–304. -/
def prefixTailEval {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} (p : Fin m) (π : Space p.val) (L : TailEvalOn S V E) :
    TailEvalOn S (prefixTailAtlas V p π) E where
  room := L.room
  coverageThreshold := L.coverageThreshold
  coverage_ready := L.coverage_ready
  domain := L.domain
  domain_open := L.domain_open
  raw := L.raw
  lift := L.lift
  terminal_lift := L.terminal_lift
  requested := L.requested
  domain_uses := L.domain_uses

private def prefixTailSources {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} (p : Fin m) (π : Space p.val) {L : TailEvalOn S V E}
    {sign : Bool} {j : Fin m} {α : Space j.val} {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H : RateThreshold m}
    (src : TailSourcesOn L sign j α word direction H) :
    TailSourcesOn (prefixTailEval p π L) sign j α word direction H where
  count := src.count
  cutoff := src.cutoff
  source := src.source
  domain := src.domain
  exact_sum := src.exact_sum
  root_count := src.root_count

private def prefixTailTransition {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn S V (E i)} {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (p : Fin m) (π : Space p.val) (hpt : p ≤ t.band)
    (tr : Hilbert16.OwningSymbols.TailTransitionOn S V A E L t H K) :
    Hilbert16.OwningSymbols.TailTransitionOn S (prefixTailAtlas V p π) A E
      (fun i => prefixTailEval p π (L i)) t H K where
  truncation :=
    { cutoff := tr.truncation.cutoff
      deeper := tr.truncation.deeper
      terms := tr.truncation.terms
      exact_terms := fun a => by
        rw [prefixTailChildren_eq V p π t.sign t.prefixValues hpt]
        exact tr.truncation.exact_terms a }
  truncation_terms := tr.truncation_terms
  remainder := tr.remainder
  local_remainder := tr.local_remainder
  estimate := tr.estimate

private def prefixTailLabelBounds {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E} {L : ∀ i, TailEvalOn S V (E i)} (p : Fin m)
    (π : Space p.val) (X : Hilbert16.OwningSymbols.TailLabelBoundsOn S V A E B L) :
    Hilbert16.OwningSymbols.TailLabelBoundsOn S (prefixTailAtlas V p π) A E B
      (fun i => prefixTailEval p π (L i)) where
  constant := X.constant
  constant_positive := X.constant_positive
  threshold := X.threshold
  threshold_expressions := X.threshold_expressions
  threshold_base := X.threshold_base
  cap_control := X.cap_control
  coverage := X.coverage
  growth := X.growth
  side_growth := X.side_growth
  safe_columns := X.safe_columns
  sourceCount := X.sourceCount
  sourcePrecision := X.sourcePrecision
  sourcePrecision_positive := X.sourcePrecision_positive
  sources := fun i sign j α ha word hw direction =>
    prefixTailSources p π (X.sources i sign j α ha word hw direction)
  source_count := X.source_count
  source_precision := X.source_precision
  source_prefactor := X.source_prefactor
  source_cost := X.source_cost
  lossFactor := X.lossFactor
  lossFactor_nonnegative := X.lossFactor_nonnegative
  lossOffset := X.lossOffset
  lossOffset_nonnegative := X.lossOffset_nonnegative
  losses := X.losses
  join_losses := X.join_losses

def prefixTailBoundsOf {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E} {L : ∀ i, TailEvalOn S V (E i)} (p : Fin m)
    (π : Space p.val) (hS : ∀ t ∈ S.transitions, p ≤ t.band)
    (X : Hilbert16.OwningSymbols.TailBoundsOn S V A E B L) :
    Hilbert16.OwningSymbols.TailBoundsOn S (prefixTailAtlas V p π) A E B
      (fun i => prefixTailEval p π (L i)) where
  toTailLabelBoundsOn := prefixTailLabelBounds p π X.toTailLabelBoundsOn
  transitionThreshold := X.transitionThreshold
  transitionThreshold_expressions := X.transitionThreshold_expressions
  transitionConstant := X.transitionConstant
  transition := fun t ht => prefixTailTransition p π (hS t ht) (X.transition t ht)

/-- The tail with the augmented atlas. Every field is that of the given tail, transported
along the equal raws; the evaluations and bounds change only in their tree index. -/
def prefixTailCoreOf {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {root : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π root) : PacketTailCore C D p π root where
  atlas := prefixTailAtlas T.atlas p π
  root_eq := T.root_eq
  prefix_support := T.prefix_support
  formula := T.formula
  demand := T.demand
  demand_refines := T.demand_refines
  demand_guarded := T.demand_guarded
  demand_loose := T.demand_loose
  demand_raiseSideWeight := T.demand_raiseSideWeight
  demand_transitions := T.demand_transitions
  demand_growthExtension := T.demand_growthExtension
  demand_mono := T.demand_mono
  demand_itemFits := T.demand_itemFits
  demand_floor := T.demand_floor
  evaluate := fun R hR W hW τ E => prefixTailEval p π (T.evaluate R hR W hW τ E)
  evaluate_weaken := T.evaluate_weaken
  demand_sameShape := T.demand_sameShape
  growth_sameShape := T.growth_sameShape
  growth := T.growth
  growth_raiseSideWeight := T.growth_raiseSideWeight
  growthOfBase := T.growthOfBase
  sideNeed := T.sideNeed
  sideNeed_raiseSideWeight := T.sideNeed_raiseSideWeight
  bounds := fun R hR hG W hW ι A E B K hL hs => by
    obtain ⟨X⟩ := T.bounds R hR hG W hW ι A E B K hL hs
    exact ⟨prefixTailBoundsOf p π (fun t ht => (hR.2 t ht).1) X⟩

/-- In the augmented tree, every band-`i` prefix coordinate `π i` is a child of its prefix. -/
private theorem prefixTailTree_reachable (T : PacketTree m n b) (p : Fin m)
    (π : Space p.val) (sign : Bool) :
    reachableRawPrefix (prefixTailTree T p π) sign (Nat.le_of_lt p.isLt) π := by
  intro i
  exact mem_prefixPathChildren_self T p π sign i.isLt (fun l => rfl)

/-- Retaining the fixed prefix path preserves the coefficient array and both
requested derivative orders. Source: 03-separation.tex:62–76,238–253. -/
theorem prefixTailCoreOf_spec {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {root : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π root) :
    (∀ sign, reachableRawPrefix (prefixTailCoreOf T).atlas.tree sign (Nat.le_of_lt p.isLt) π) ∧
      (∀ sign ν, ((prefixTailCoreOf T).atlas.tree.array sign).coeff ν =
        (T.atlas.tree.array sign).coeff ν) ∧
      (T.KeepsOrders → (prefixTailCoreOf T).KeepsOrders) :=
  ⟨fun sign => prefixTailTree_reachable T.atlas.tree p π sign,
    fun _ _ => rfl, fun h => h⟩

end Hilbert16.IndependentDerivatives
