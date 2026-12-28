import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFieldRetest
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-! # Actual field retests and recoverable free variations -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology
open Elimination

/-- An actual field uses the given independent real flag chart, including
its selected backgrounds and original real anchors.
Source: 05-elimination.tex:43–67; 11-counting.tex:838–871. -/
structure FieldFlagIdentity {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (C : RealFlagCoordinates F n b) where
  domain : P.core.realDomain ⊆ C.domain
  scales : ∀ x ∈ P.core.realDomain, P.scale x = C.scale x
  backgrounds : ∀ x hx i,
    (P.core.realBackground x hx i).value =
      (C.background (fun j => x (Fin.castAdd k j)) i : ℂ)
  covered : ∀ᶠ q in atTop, C.reference q ∈ P.core.realDomain

/-- A retest of a whole finite recipe retains its actual current packet
backgrounds, rather than requiring them to be ordinary functions alone.
All old free inputs and scales are recovered exactly; ordinary graph
restrictions may reduce dimension. Positive increments and every selected
real lift are actual data on one genuine target packet chart.
Source: 05-elimination.tex:35–39,1038–1051; 11-counting.tex:881–923. -/
structure FieldRetestInput {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core) where
  TargetTag : Type
  scaleCount : ℕ
  ordinaryCount : ℕ
  freeCount : ℕ
  signature : FlagSignature scaleCount freeCount
  point : Space ordinaryCount
  context : RealPacketField TargetTag signature ordinaryCount point
  anchors : PacketRegimeWitness context.core
  insertion : Retest.FlagInsertion m scaleCount
  oldNode : Fin m ↪o Fin scaleCount
  oldFree : Fin k ↪o Fin freeCount
  free_node : ∀ j, oldNode (F.freeNode j) = signature.freeNode (oldFree j)
  exponent_coordinates : ∀ ν i,
    exponentCoordinates scaleCount (insertion.map (exponentOfCoordinates m ν)) (oldNode i) = ν i
  exponent_zero_elsewhere : ∀ ν j, j ∉ Set.range oldNode →
    exponentCoordinates scaleCount (insertion.map (exponentOfCoordinates m ν)) j = 0
  map : Space (ordinaryCount + freeCount) → Space (n + k)
  analytic : AnalyticOnNhd ℝ map context.core.realDomain
  source_room : ∀ x ∈ context.core.realDomain, map x ∈ P.core.realDomain
  current_scales : ∀ x ∈ context.core.realDomain, ∀ i,
    P.scale (map x) i = context.scale x (oldNode i)
  free_recovery : ∀ x ∈ context.core.realDomain, ∀ j,
    map x (Fin.natAdd n j) = x (Fin.natAdd ordinaryCount (oldFree j))
  liftMap : TargetTag → Tag
  lifts : ∀ x ∈ context.core.realDomain,
    P.core.realLift (map x) = liftMap (context.core.realLift x)
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  perturbation : Tendsto (fun q =>
    dist (map (anchors.point q)) (A.point (subsequence q))) atTop (𝓝 0)
  ordinary : Space ordinaryCount → Space n
  ordinary_analytic : AnalyticAt ℝ ordinary point
  ordinary_base : ordinary point = b
  increment : Fin n → RealPacketField TargetTag signature ordinaryCount point
  increment_flag : ∀ j, SamePacketFlag context (increment j)
  increment_room : ∀ j, context.core.realDomain ⊆ (increment j).core.realDomain
  increment_positive : ∀ j sign ν, ν ≤ 0 → ((increment j).core.tree.array sign).coeff ν = 0
  increment_identity : ∀ j x, x ∈ context.core.realDomain →
    (increment j).value x = map x (Fin.castAdd k j) -
      ordinary (fun l => x (Fin.castAdd freeCount l)) j
  /-- The primitive flag data are retested before the field's finite recipe:
  background packet germs extracted along this input, the same real lateral
  backgrounds, and the old affine relations, which do not read the unused
  inserted nodes. Source: 04-calculus.tex:1107–1144; 05-elimination.tex:1038–1051. -/
  primitive_data_retest :
    PrimitiveFieldRetest P.core context insertion oldNode oldFree free_node
      exponent_coordinates exponent_zero_elsewhere map analytic source_room
      current_scales free_recovery liftMap lifts ordinary ordinary_analytic
      ordinary_base increment increment_flag increment_room increment_positive
      increment_identity
  /-- The coordinate-increment packets are evaluable from the target context: they are
  coordinate packets of the target chart, built by the chart calculus with their maps.
  Source: 04-calculus.tex:245–313,1107–1118; 05-elimination.tex:1038–1051. -/
  increment_map : ∀ j, PreparedPacketEvaluationMap context.core (increment j).core

/-- A retest returns a full actual pullback packet on the supplied current
flag. Its terminal leaves are the finite Taylor extraction of the already
extracted source leaves, using the actual coordinate-increment packets.
Source: 05-elimination.tex:1038–1051,1106–1125. -/
structure FieldRetest {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
    (R : FieldRetestInput P A) where
  field : RealPacketField R.TargetTag R.signature R.ordinaryCount R.point
  flag : SamePacketFlag R.context field
  covered : ∀ᶠ q in atTop, R.anchors.point q ∈ field.core.realDomain
  actual : ∀ x ∈ field.core.realDomain, field.value x = P.value (R.map x)
  extraction : TaylorRetest
    (c := ({context := (), dimension := R.ordinaryCount, point := R.point} :
      Retest.OrdinaryChart Unit))
    (m' := R.scaleCount) (pairedArrayInChart () P.core.tree.array)
  insertion : extraction.insertion = R.insertion
  ordinary : extraction.ordinary.toFun = R.ordinary
  increments : ∀ sign j ν, ((extraction.increment sign j).coeff ν).germ =
    (((R.increment j).core.tree.array sign).coeff ν)
  coefficients : ∀ sign ν,
    (extraction.apply sign ν).germ = (field.core.tree.array sign).coeff ν
  /-- The retest field is evaluable from the target context by a loose prepared evaluation map,
  whose preparation may add finitely many derivative words and raise the jet and Taylor orders
  so later polynomial, derivative, and implicit operations on the target chart can take it as an
  input. Source: 04-calculus.tex:95–127,245–313,356–402,1107–1118. -/
  evaluationMap : LooseEvaluationMap R.context.core field.core

/-- A passive refinement input onto an extended or refined flag retains each old ordinary
input via the coordinate embedding `lower`, with vanishing formal coordinate-increment arrays
prior to any subsequent ordinary substitution.
Source: 04-calculus.tex:1121–1135; 05-elimination.tex:1038–1051; 11-counting.tex:881–923. -/
structure PassiveFieldRetestInput {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core)
    extends FieldRetestInput P A where
  /-- Embedding of the retained ordinary inputs among the target context's ordinary inputs
  (`04-calculus.tex:1121–1124`; `05-elimination.tex:1038–1046`). -/
  lower : Fin n ↪ Fin ordinaryCount
  /-- On the target context's real domain, the old ordinary block of `map` is the projection
  onto `lower` (`04-calculus.tex:1121–1124`; `05-elimination.tex:1038–1046`). -/
  lower_map : ∀ x ∈ context.core.realDomain, ∀ i,
    map x (Fin.castAdd k i) = context.ordinaryInput x (lower i)
  /-- Before any new ordinary substitution on the refined flag, the limiting ordinary map is the
  coordinate projection onto `lower` (`04-calculus.tex:1121–1124`). -/
  lower_ordinary : ∀ t i, ordinary t i = t (lower i)
  /-- Before any new ordinary substitution on the refined flag, the coordinate-increment packets
  relative to the retained ordinary projection have identically zero formal arrays
  (`04-calculus.tex:1121–1124,1133–1135`; `05-elimination.tex:1045–1046`). -/
  increment_zero : ∀ i, (increment i).core.tree.array.IsZero

/-- A library of anchored packet fields closed under passive flag refinement: every passive
retest input produces a differentiated pullback packet (with a loose prepared evaluation map
from the target context) that remains in the library at every regime witness on its domain.
Source: 04-calculus.tex:73–77,95–127,356–402,1107–1144; 05-elimination.tex:1038–1051;
11-counting.tex:881–923. -/
def ClosedPassiveLibrary
    (Inv : ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      (Q : RealPacketField Tag F n b), PacketRegimeWitness Q.core → Prop) : Prop :=
  ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Q : RealPacketField Tag F n b} {A : PacketRegimeWitness Q.core},
    Inv Q A → ∀ R : PassiveFieldRetestInput Q A,
      ∃ T : FieldRetest R.toFieldRetestInput,
        ∀ A' : PacketRegimeWitness T.field.core, Inv T.field A'

/-- Passive-first retestability of an anchored packet field: membership in a library closed
under passive flag refinement. Each passive refinement selects a genuine differentiated pullback
packet on an output room of the target context together with its coefficient-extraction diagram
and loose prepared evaluation map, and the resulting field remains passively retestable at every
regime witness on its domain for subsequent refinements and ordinary stages.
Source: 04-calculus.tex:73–77,95–127,356–402,1107–1144; 05-elimination.tex:35–39,1038–1051;
11-counting.tex:881–923. -/
def FieldRetestable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core) : Prop :=
  ∃ Inv : ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (Q : RealPacketField Tag F n b), PacketRegimeWitness Q.core → Prop,
    ClosedPassiveLibrary Inv ∧ Inv P A

/-- Coinduction principle for `FieldRetestable`: any library predicate closed under passive
refinement embeds into `FieldRetestable`.
Source: 04-calculus.tex:1107–1144; 05-elimination.tex:1038–1051. -/
theorem FieldRetestable.coind
    {Inv : ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      (Q : RealPacketField Tag F n b), PacketRegimeWitness Q.core → Prop}
    (hclosed : ClosedPassiveLibrary Inv)
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
    (hPA : Inv P A) : FieldRetestable P A :=
  ⟨Inv, hclosed, hPA⟩

/-- Unfolding a `FieldRetestable` certificate along one passive refinement yields both the
selected `FieldRetest` and `FieldRetestable` of the resulting target field at every regime
witness on its domain.
Source: 04-calculus.tex:1107–1144; 05-elimination.tex:1038–1051. -/
theorem FieldRetestable.passive {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
    (h : FieldRetestable P A) (R : PassiveFieldRetestInput P A) :
    ∃ T : FieldRetest R.toFieldRetestInput,
      ∀ A' : PacketRegimeWitness T.field.core, FieldRetestable T.field A' := by
  obtain ⟨Inv, hclosed, hPA⟩ := h
  obtain ⟨T, hT⟩ := hclosed hPA R
  exact ⟨T, fun A' => ⟨Inv, hclosed, hT A'⟩⟩

/-- One-step introduction principle for `FieldRetestable` (Lambek's lemma for the greatest
fixed point): if every passive refinement of `(P, A)` produces a `FieldRetest` whose output
field is already `FieldRetestable` at every regime witness, then `FieldRetestable P A` holds.
Source: 04-calculus.tex:1107–1144; 05-elimination.tex:1038–1051. -/
theorem FieldRetestable.of_passive {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
    (hstep : ∀ R : PassiveFieldRetestInput P A,
      ∃ T : FieldRetest R.toFieldRetestInput,
        ∀ A' : PacketRegimeWitness T.field.core, FieldRetestable T.field A') :
    FieldRetestable P A := by
  refine FieldRetestable.coind
    (Inv := fun Q A_Q =>
      ∀ R : PassiveFieldRetestInput Q A_Q,
        ∃ T : FieldRetest R.toFieldRetestInput,
          ∀ A' : PacketRegimeWitness T.field.core, FieldRetestable T.field A')
    ?_ hstep
  intro _ _ _ _ _ _ _ _ hInv R
  obtain ⟨T, hT⟩ := hInv R
  exact ⟨T, fun A' => (hT A').passive⟩

/-- Zero of the already extracted source leaves survives an actual field
retest; no arbitrary zero-preserving map is substituted for its diagram. -/
theorem FieldRetest.preserves_zero {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
    {R : FieldRetestInput P A} (T : FieldRetest R) (hzero : P.core.tree.array.IsZero) :
    T.field.core.tree.array.IsZero := by
  have hs : ∀ sign ν,
      ((pairedArrayInChart () P.core.tree.array) sign).coeff ν = 0 := by
    intro sign ν
    apply ComplexChartGerm.ext
    exact hzero sign ν
  have ht := T.extraction.map_zero hs
  intro sign ν
  rw [← T.coefficients sign ν, congrFun (congrFun ht sign) ν]
  rfl

/-- Any retest input of `Q` at a subsequence witness `A_Q` of `A_P` along
`SamePacketFlag P Q` is immediately a retest input of `P` at `A_P` with the
same target context, anchors, node/free embeddings, map, and increments. -/
def FieldRetestInput.ofSamePacketFlag {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n}
    {P Q : RealPacketField Tag F n b} (hflag : SamePacketFlag P Q)
    {A_P : PacketRegimeWitness P.core} {A_Q : PacketRegimeWitness Q.core}
    {sub : ℕ → ℕ} (hsub : StrictMono sub)
    (hpt : ∀ q, A_Q.point q = A_P.point (sub q))
    (R : FieldRetestInput Q A_Q) : FieldRetestInput P A_P where
  TargetTag := R.TargetTag
  scaleCount := R.scaleCount
  ordinaryCount := R.ordinaryCount
  freeCount := R.freeCount
  signature := R.signature
  point := R.point
  context := R.context
  anchors := R.anchors
  insertion := R.insertion
  oldNode := R.oldNode
  oldFree := R.oldFree
  free_node := R.free_node
  exponent_coordinates := R.exponent_coordinates
  exponent_zero_elsewhere := R.exponent_zero_elsewhere
  map := R.map
  analytic := R.analytic
  source_room x hx := hflag.domain_subset (R.source_room x hx)
  current_scales x hx i :=
    (congrFun (hflag.scale (R.map x) (R.source_room x hx)) i).symm.trans
      (R.current_scales x hx i)
  free_recovery := R.free_recovery
  liftMap := R.liftMap
  lifts x hx := (hflag.lift (R.map x) (R.source_room x hx)).symm.trans (R.lifts x hx)
  subsequence q := sub (R.subsequence q)
  strictMono := hsub.comp R.strictMono
  perturbation := by
    have h := R.perturbation
    simp only [hpt] at h
    exact h
  ordinary := R.ordinary
  ordinary_analytic := R.ordinary_analytic
  ordinary_base := R.ordinary_base
  increment := R.increment
  increment_flag := R.increment_flag
  increment_room := R.increment_room
  increment_positive := R.increment_positive
  increment_identity := R.increment_identity
  primitive_data_retest :=
    PrimitiveFlagRetest.ofSamePacketFlag hflag R.primitive_data_retest _
  increment_map := R.increment_map

/-- Any passive retest input of `Q` at a subsequence witness `A_Q` of `A_P` along
`SamePacketFlag P Q` is immediately a passive retest input of `P` at `A_P` with the
same target context, retained ordinary coordinates `lower`, map, and increments.
Source: 04-calculus.tex:1121–1135; 05-elimination.tex:1038–1051. -/
def PassiveFieldRetestInput.ofSamePacketFlag {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n}
    {P Q : RealPacketField Tag F n b} (hflag : SamePacketFlag P Q)
    {A_P : PacketRegimeWitness P.core} {A_Q : PacketRegimeWitness Q.core}
    {sub : ℕ → ℕ} (hsub : StrictMono sub)
    (hpt : ∀ q, A_Q.point q = A_P.point (sub q))
    (R : PassiveFieldRetestInput Q A_Q) : PassiveFieldRetestInput P A_P where
  toFieldRetestInput := R.toFieldRetestInput.ofSamePacketFlag hflag hsub hpt
  lower := R.lower
  lower_map := R.lower_map
  lower_ordinary := R.lower_ordinary
  increment_zero := R.increment_zero

/-- When a source field `P` has vanishing formal array (`P.core.tree.array.IsZero`),
any target field `field` on `R.context`'s flag that pulls back `P.value ∘ R.map`
and also has vanishing formal array (`field.core.tree.array.IsZero`), with a loose evaluation
map from the target context, automatically carries a valid `FieldRetest R`, since
`TaylorRetest.map_zero` sends the zero source array to `0`. -/
def FieldRetest.of_isZero {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
    (hzeroP : P.core.tree.array.IsZero) (R : FieldRetestInput P A)
    (field : RealPacketField R.TargetTag R.signature R.ordinaryCount R.point)
    (flag : SamePacketFlag R.context field)
    (covered : ∀ᶠ q in atTop, R.anchors.point q ∈ field.core.realDomain)
    (actual : ∀ x ∈ field.core.realDomain, field.value x = P.value (R.map x))
    (hzeroF : field.core.tree.array.IsZero)
    (evaluationMap : LooseEvaluationMap R.context.core field.core) : FieldRetest R := by
  classical
  let c : Retest.OrdinaryChart Unit :=
    { context := (), dimension := R.ordinaryCount, point := R.point }
  let d : Retest.OrdinaryChart Unit :=
    { context := (), dimension := n, point := b }
  let inc : Bool → Fin n → Retest.CoefficientArray R.scaleCount (ComplexChartGerm c) :=
    fun sign j => pairedArrayInChart () (R.increment j).core.tree.array sign
  have hz : ∀ (c' : Retest.OrdinaryChart Unit), (0 : ComplexChartGerm c').germ = 0 :=
    fun c' => map_zero (ComplexChartGerm.ringEquiv c')
  have hsrc : ∀ sign ν, (pairedArrayInChart () P.core.tree.array sign).coeff ν = 0 := by
    intro sign ν
    apply ComplexChartGerm.ext
    change (P.core.tree.array sign).coeff ν = (0 : ComplexChartGerm d).germ
    rw [hzeroP sign ν, hz d]
  let E' : TaylorRetest (c := c) (m' := R.scaleCount)
      (pairedArrayInChart () P.core.tree.array) :=
    { insertion := R.insertion
      ordinary :=
        { toFun := R.ordinary
          analytic := R.ordinary_analytic
          map_point := R.ordinary_base }
      increment := inc
      incrementSupport := fun sign =>
        ⋃ j ∈ (Set.univ : Set (Fin n)), Function.support (inc sign j).coeff
      exact_increment_support := fun sign ν => by
        simp only [Set.mem_iUnion, Set.mem_univ, exists_true_left, Function.mem_support]
      increment_left_finite := fun sign =>
        Retest.PrefixLeftFinite.biUnion Set.finite_univ
          (fun j _ => (inc sign j).prefixLeftFinite)
      increment_positive := fun sign ν hν => by
        simp only [Set.mem_iUnion, Set.mem_univ, exists_true_left, Function.mem_support] at hν
        obtain ⟨j, hj⟩ := hν
        refine not_le.mp fun hle => hj ?_
        apply ComplexChartGerm.ext
        change ((R.increment j).core.tree.array sign).coeff ν = (0 : ComplexChartGerm c).germ
        rw [R.increment_positive j sign ν hle, hz c]
      rawSupport := fun _ => ∅
      raw_left_finite := fun _ => Retest.PrefixLeftFinite.of_finite Set.finite_empty
      retained_support := fun sign ν hν => by
        have hseries : (pairedArrayInChart () P.core.tree.array sign).toHahnSeries = 0 :=
          HahnSeries.ext (funext fun μ => hsrc sign μ)
        simp only [Function.mem_support, ne_eq, hseries, map_zero, HahnSeries.coeff_zero,
          not_true_eq_false] at hν }
  refine
    { field := field
      flag := flag
      covered := covered
      actual := actual
      extraction := E'
      insertion := rfl
      ordinary := rfl
      increments := fun _ _ _ => rfl
      coefficients := fun sign ν => ?_
      evaluationMap := evaluationMap }
  have ht := congrFun (congrFun (E'.map_zero hsrc) sign) ν
  rw [ht, hz c, hzeroF sign ν]

/-- A chosen original free input can vary inside every open neighborhood of
one actual zero anchor, while all ordinary equations still vanish. The index
of that anchor may depend on the retained free input.
Source: 05-elimination.tex:1106–1135; 11-counting.tex:911–930. -/
def PacketFreeVariation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core) : Prop :=
  ∀ j : Fin k, ∃ q : ℕ, ∀ U : Set (Space (n + k)),
    IsOpen U → A.point q ∈ U → ∃ x ∈ U, x ∈ P.core.realDomain ∧ P.value x = 0 ∧
      x (Fin.natAdd n j) ≠ A.point q (Fin.natAdd n j)

/-- The exact-mode elimination consequence needed after scalar compilation.
All coordinates are variables. A perturbed regime sequence of a packet field
is tested with the same formal data and packet data, which do not depend on
the regime sequence; the germ invariance of a retestable library is carried
by the packet data of its primitives.
Source: 05-elimination.tex:1038–1051,1085–1135. -/
def PacketFreeVariationPrinciple : Prop :=
  ∀ (Tag : Type) (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core),
    P.Positive → (∀ q, P.value (A.point q) = 0) →
      PacketFreeVariation P A

#print axioms FieldRetestable.coind
#print axioms FieldRetestable.passive
#print axioms FieldRetestable.of_passive
#print axioms FieldRetest.preserves_zero
#print axioms FieldRetestInput.ofSamePacketFlag
#print axioms PassiveFieldRetestInput.ofSamePacketFlag
#print axioms FieldRetest.of_isZero

end Hilbert16.Blueprint

