import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Sharp.Bounds
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.OrdinaryPacketPackages.Sharp.Formulas
/-!
# Uniform and differentiated bounds on the sharp core

Every estimate of raw, background and logarithm jets is unchanged. Source lists
are the old ones, charged to the global logistic cutoff. The cutoff losses of
the global cutoff hold with the old loss modulus after enlarging the additive
loss constant by the logarithm of a bound for its finitely many requested jets.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {t₀ : Tag} {e : Fin (n + k)}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The old atom of a requested source atom of the sharp core. -/
def unsharpAtomOf {sign : Bool} {j : Fin m} :
    (a : PacketAtom (sharpCore C t₀ e)) → RequestedSourceObject R sign j a → PacketAtom C
  | .raw s α, _ => .raw s α
  | .backgroundRaw l s α, _ => .backgroundRaw l s α
  | .background s j' l, _ => .background s j' l
  | .logarithm _ _ _, ha => (requested_not_logarithm ha).elim
  | .cutoff _, ha => (requested_not_cutoff ha).elim

theorem unsharpAtomOf_spec {sign : Bool} {j : Fin m} (a : PacketAtom (sharpCore C t₀ e))
    (ha : RequestedSourceObject R sign j a) :
    sharpAtom (unsharpAtomOf a ha) = a ∧ RequestedSourceObject R sign j (unsharpAtomOf a ha) ∧
      ∀ c, unsharpAtomOf a ha ≠ .cutoff c := by
  cases a with
  | raw s α => exact ⟨rfl, requested_of_sharp (a := .raw s α) ha, fun _ h => by cases h⟩
  | backgroundRaw l s α =>
    exact ⟨rfl, requested_of_sharp (a := .backgroundRaw l s α) ha, fun _ h => by cases h⟩
  | background s j' l =>
    exact ⟨rfl, requested_of_sharp (a := .background s j' l) ha, fun _ h => by cases h⟩
  | logarithm s j' l => exact (requested_not_logarithm ha).elim
  | cutoff c => exact (requested_not_cutoff ha).elim

/-- A source decomposition of an old atom, for the sharp atom it names. -/
def sharpDecompositionAt {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool}
    {j : Fin m} {a : PacketAtom C} {a' : PacketAtom (sharpCore C t₀ e)}
    {word : List (ComplexDerivativeSlot (n + k))} {d : DefectDirection (n + k)}
    {H : RateThreshold m} (S : SourceDecomposition E sign j a word d H)
    (ha : sharpAtom a = a') (hc : ∀ c, a ≠ .cutoff c) :
    SourceDecomposition (sharpEvaluation (t₀ := t₀) (e := e) E) sign j a' word d H where
  count := S.count
  source q := sharpSource (S.source q)
  atom_domain := by
    subst ha
    rw [sharpAtom_domain E a hc, sharpAtom_sourceRegion a hc]
    exact S.atom_domain
  exact_sum := by
    intro z hz
    subst ha
    rw [sharpAtom_sourceRegion a hc] at hz
    rw [sharpAtom_evaluation_eq E a hc]
    exact S.exact_sum z hz
  root_count := S.root_count

/-- The source lists of the sharp evaluations: old lists of the same atoms. -/
def sharpSources (U : UniformPacketBounds A E) (i : ι) (sign : Bool) (j : Fin m)
    (a : PacketAtom (sharpCore C t₀ e)) (ha : RequestedSourceObject R sign j a)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (d : DefectDirection (n + k)) :
    SourceDecomposition (sharpEvaluation (t₀ := t₀) (e := e) (E i)) sign j a word d U.threshold :=
  sharpDecompositionAt (U.sources i sign j (unsharpAtomOf a ha) (unsharpAtomOf_spec a ha).2.1
    word hw d) (unsharpAtomOf_spec a ha).1 (unsharpAtomOf_spec a ha).2.2

/-- A uniform transition on the sharp core. -/
def sharpTransition {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (U : UniformTransition A E t H K) :
    UniformTransition A (fun i => sharpEvaluation (t₀ := t₀) (e := e) (E i)) t H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation i := castFormula (sharpFormula_transition _ _ _ _)
    (sharpFormulaEvaluation (E i) _ (cutoffFree_transition _ _ _ _) (U.evaluation i))
  estimate := U.estimate

/-- The uniform bounds of the old family on the sharp core. -/
def sharpUniformBounds (U : UniformPacketBounds A E) :
    UniformPacketBounds A (fun i => sharpEvaluation (t₀ := t₀) (e := e) (E i)) where
  constant := U.constant
  constant_positive := U.constant_positive
  threshold := U.threshold
  threshold_expressions := U.threshold_expressions
  coverage := U.coverage
  comparisons_diverge := U.comparisons_diverge
  raw_growth := U.raw_growth
  side_growth := U.side_growth
  background_raw_growth := U.background_raw_growth
  background_raw_side := U.background_raw_side
  background_jets := U.background_jets
  safe_columns i a ha hr := by
    obtain ⟨u, hu, hS⟩ := U.safe_columns i a ha hr
    exact ⟨u, hu, ⟨hS.growth, hS.entering, hS.background_growth, hS.background_entering⟩⟩
  transition t ht := sharpTransition (U.transition t ht)
  joinPrecision := U.joinPrecision
  joinPrecision_positive := U.joinPrecision_positive
  fringePrecision := U.fringePrecision
  fringePrecision_positive := U.fringePrecision_positive
  background_join := U.background_join
  background_fringe := U.background_fringe
  sourceCount := U.sourceCount
  sourcePrecision := U.sourcePrecision
  sourcePrecision_positive := U.sourcePrecision_positive
  sources := sharpSources U
  source_count i sign j a ha word hw d :=
    U.source_count i sign j _ (unsharpAtomOf_spec a ha).2.1 word hw d
  source_precision i sign j a ha word hw d q :=
    U.source_precision i sign j _ (unsharpAtomOf_spec a ha).2.1 word hw d q
  source_prefactor i sign j a ha word hw d q :=
    U.source_prefactor i sign j _ (unsharpAtomOf_spec a ha).2.1 word hw d q
  source_cost_lower i sign j a ha word hw d q :=
    U.source_cost_lower i sign j _ (unsharpAtomOf_spec a ha).2.1 word hw d q

/-! ### Source indices -/

/-- The old source index of a source index of the sharp bounds. -/
def unsharpIndex {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (sharpUniformBounds (t₀ := t₀) (e := e) U)) : PacketSourceIndex U where
  member := s.member
  sign := s.sign
  band := s.band
  atom := unsharpAtomOf s.atom s.requested
  requested := (unsharpAtomOf_spec s.atom s.requested).2.1
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

theorem unsharpIndex_term {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (sharpUniformBounds (t₀ := t₀) (e := e) U)) :
    s.term = sharpSource (unsharpIndex s).term := rfl

theorem unsharpIndex_joinIndex {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (sharpUniformBounds (t₀ := t₀) (e := e) U)) :
    s.term.mechanism.joinIndex = (unsharpIndex s).term.mechanism.joinIndex :=
  sharpMechanism_joinIndex _

theorem unsharpIndex_active {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (sharpUniformBounds (t₀ := t₀) (e := e) U)) :
    s.active = (unsharpIndex s).active := by
  have hreg : (A.test s.member).sourceRegion U.threshold s.sign s.band s.atom =
      (A.test s.member).sourceRegion U.threshold s.sign s.band
        (unsharpAtomOf s.atom s.requested) := by
    rw [← sharpAtom_sourceRegion (t₀ := t₀) (e := e) (unsharpAtomOf s.atom s.requested)
      (unsharpAtomOf_spec s.atom s.requested).2.2, (unsharpAtomOf_spec s.atom s.requested).1]
  show {z | z ∈ (A.test s.member).sourceRegion U.threshold s.sign s.band s.atom ∧
      s.term.value z ≠ 0} =
    {z | z ∈ (A.test s.member).sourceRegion U.threshold s.sign s.band
      (unsharpAtomOf s.atom s.requested) ∧ (unsharpIndex s).term.value z ≠ 0}
  rw [hreg]
  rfl

end Hilbert16.OrdinaryPacketPackages
