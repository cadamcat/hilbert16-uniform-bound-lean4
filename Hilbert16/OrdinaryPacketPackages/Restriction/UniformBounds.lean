import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
/-!
# Packet bounds of a restricted core

Uniform and differentiated packet bounds of the old core, on a controlled
family with its evaluations, are bounds of the restricted core on the same
family with the copied evaluations: every estimate concerns the same raw,
background, logarithm and cutoff evaluations, and source terms are copied.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

namespace ProductRoom

variable (D : ProductRoom C)

section Formulas

theorem toFormula_sum (fs : List (PacketFormula C)) :
    D.toFormula (PacketFormula.sum fs) = PacketFormula.sum (fs.map D.toFormula) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change PacketFormula.add (D.toFormula f) (D.toFormula (PacketFormula.sum fs)) = _
    rw [ih]
    rfl

theorem toFormula_transition (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    D.toFormula (PacketFormula.transition sign j α terms) =
      PacketFormula.transition sign j α terms := by
  change PacketFormula.add _ (PacketFormula.mul _ (D.toFormula (PacketFormula.sum _))) = _
  rw [toFormula_sum, List.map_map]
  rfl

theorem toFormula_backgroundTransition (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : List ℝ) :
    D.toFormula (PacketFormula.backgroundTransition l sign j terms) =
      PacketFormula.backgroundTransition l sign j terms := by
  change PacketFormula.add _ (PacketFormula.mul _ (D.toFormula (PacketFormula.sum _))) = _
  rw [toFormula_sum, List.map_map]
  rfl

theorem toFormula_backgroundLabelTransition (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    D.toFormula (PacketFormula.backgroundLabelTransition l sign j α terms) =
      PacketFormula.backgroundLabelTransition l sign j α terms := by
  change PacketFormula.add _ (PacketFormula.mul _ (D.toFormula (PacketFormula.sum _))) = _
  rw [toFormula_sum, List.map_map]
  rfl

theorem toFormula_normalization (sign : Bool) (j : Fin m) (ν : Space m) :
    D.toFormula (PacketFormula.normalization sign j ν) =
      PacketFormula.normalization sign j ν := by
  change PacketFormula.exp (D.toFormula (PacketFormula.sum _)) = _
  rw [toFormula_sum, List.map_ofFn]
  rfl

end Formulas

/-- Transport a formula evaluation along an equality of formulas. -/
def castFormulaEvaluation {Tag' : Type} {C' : PacketCore Tag' F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C' T} {f g : PacketFormula C'} {U : Set ℂ}
    (h : f = g) (V : FormulaEvaluation E f U) : FormulaEvaluation E g U :=
  h ▸ V

@[simp] theorem castFormulaEvaluation_jet {Tag' : Type} {C' : PacketCore Tag' F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C' T}
    {f g : PacketFormula C'} {U : Set ℂ} (h : f = g) (V : FormulaEvaluation E f U) :
    (castFormulaEvaluation h V).jet = V.jet := by
  subst h
  rfl

variable {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- Source mechanisms of the old core are mechanisms of the restricted core. -/
def toMechanism {j : Fin m} : SourceMechanism C j → SourceMechanism D.core j
  | .cutoff c r hr hd hl cos hc => .cutoff c r hr hd hl cos hc
  | .join i hi => .join i hi

def ofMechanism {j : Fin m} : SourceMechanism D.core j → SourceMechanism C j
  | .cutoff c r hr hd hl cos hc => .cutoff c r hr hd hl cos hc
  | .join i hi => .join i hi

theorem toMechanism_joinIndex {j : Fin m} (μ : SourceMechanism C j) :
    (D.toMechanism μ).joinIndex = μ.joinIndex := by
  cases μ <;> rfl

theorem toMechanism_baseline {j : Fin m} (μ : SourceMechanism C j) (sign : Bool) :
    (D.toMechanism μ).baseline sign T = μ.baseline sign T := by
  cases μ with
  | cutoff c r hr hd hl cos hc => cases cos <;> rfl
  | join i hi => rfl

theorem toMechanism_region {j : Fin m} (μ : SourceMechanism C j) (E : PacketEvaluation C T)
    (sign : Bool) : (D.toMechanism μ).region (D.toEval E) sign = μ.region E sign := by
  cases μ <;> rfl

theorem toMechanism_eq_cutoff {j : Fin m} {μ : SourceMechanism C j} {c : C.Cutoff} {r : Fin m}
    {hr : r < j} {hd : r ∉ Set.range F.freeNode} {hl : ∀ l, l < j → F.coefficient r l = 0}
    {cos : Option (Fin m)} {hc : ∀ l, cos = some l → j ≤ l}
    (h : D.toMechanism μ = SourceMechanism.cutoff (C := D.core) c r hr hd hl cos hc) :
    μ = SourceMechanism.cutoff c r hr hd hl cos hc := by
  cases μ with
  | cutoff c' r' hr' hd' hl' cos' hc' =>
    simp only [toMechanism, SourceMechanism.cutoff.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | join i hi => simp [toMechanism] at h

/-- A source term of the old core is a source term of the restricted core. -/
def toSource {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) : PacketSource (D.toEval E) sign j H where
  mechanism := D.toMechanism S.mechanism
  value := S.value
  support := by rw [D.toMechanism_region]; exact S.support
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := by
    intro z hz hready hv
    rw [D.toMechanism_baseline]
    exact S.cost_comparison z hz hready hv
  cost_positive := S.cost_positive
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := S.estimate

theorem ofRequested {sign : Bool} {j : Fin m} {a : PacketAtom D.core}
    (h : RequestedSourceObject R sign j a) : RequestedSourceObject R sign j (D.ofAtom a) := by
  rcases h with ⟨α, rfl, hα⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, hα⟩
  · exact Or.inl ⟨α, rfl, hα⟩
  · exact Or.inr (Or.inl ⟨l, rfl⟩)
  · exact Or.inr (Or.inr ⟨l, α, rfl, hα⟩)

theorem liftedDefect_ofAtom (E : PacketEvaluation C T) (a : PacketAtom D.core)
    (word : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k)) :
    liftedDefect (a.evaluation (D.toEval E)) word dir =
      liftedDefect ((D.ofAtom a).evaluation E) word dir := by
  cases a <;> rfl

/-- An atom and its copy in the old core pay on the same source region. -/
theorem sourceRegion_ofAtom (T : PacketTest F n b R) (H : RateThreshold m) (sign : Bool)
    (j : Fin m) (a : PacketAtom D.core) :
    T.sourceRegion H sign j a = T.sourceRegion H sign j (D.ofAtom a) := by
  cases a <;> rfl

/-- A source decomposition of the old core is one of the restricted core. -/
def toDecomposition {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {a : PacketAtom D.core}
    {word : List (ComplexDerivativeSlot (n + k))} {dir : DefectDirection (n + k)}
    {H : RateThreshold m} (S : SourceDecomposition E sign j (D.ofAtom a) word dir H) :
    SourceDecomposition (D.toEval E) sign j a word dir H where
  count := S.count
  source q := D.toSource (S.source q)
  atom_domain := by
    have h := S.atom_domain
    cases a <;> exact h
  exact_sum := by
    intro z hz
    rw [D.liftedDefect_ofAtom]
    rw [D.sourceRegion_ofAtom] at hz
    exact S.exact_sum z hz
  root_count := S.root_count

variable {ι : Type} {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Transition bounds of the old core are transition bounds of the restricted core. -/
def toUniformTransition {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (U : UniformTransition A E t H K) :
    UniformTransition A (fun i => D.toEval (E i)) t H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation i := castFormulaEvaluation (D.toFormula_transition _ _ _ _)
    (D.toFormulaEvaluation (U.evaluation i))
  estimate := by
    intro i word hw z hz
    rw [castFormulaEvaluation_jet]
    exact U.estimate i word hw z hz

/-- Uniform bounds of the old core are uniform bounds of the restricted core. -/
def toUniformBounds (B : UniformPacketBounds A E) :
    UniformPacketBounds A (fun i => D.toEval (E i)) where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  comparisons_diverge := B.comparisons_diverge
  raw_growth := B.raw_growth
  side_growth := B.side_growth
  background_raw_growth := B.background_raw_growth
  background_raw_side := B.background_raw_side
  background_jets := B.background_jets
  coverage := B.coverage
  safe_columns := by
    intro i a h1 h2
    obtain ⟨u, hu, hS⟩ := B.safe_columns i a h1 h2
    exact ⟨u, hu, ⟨hS.growth, hS.entering, hS.background_growth, hS.background_entering⟩⟩
  transition t ht := D.toUniformTransition (B.transition t ht)
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join := B.background_join
  background_fringe := B.background_fringe
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources i sign j a ha word hw dir :=
    D.toDecomposition (B.sources i sign j (D.ofAtom a) (D.ofRequested ha) word hw dir)
  source_count i sign j a ha word hw dir :=
    B.source_count i sign j (D.ofAtom a) (D.ofRequested ha) word hw dir
  source_precision i sign j a ha word hw dir q :=
    B.source_precision i sign j (D.ofAtom a) (D.ofRequested ha) word hw dir q
  source_prefactor i sign j a ha word hw dir q :=
    B.source_prefactor i sign j (D.ofAtom a) (D.ofRequested ha) word hw dir q
  source_cost_lower i sign j a ha word hw dir q :=
    B.source_cost_lower i sign j (D.ofAtom a) (D.ofRequested ha) word hw dir q

/-- A source index of the copied bounds is a source index of the old bounds. -/
def ofIndex {B : UniformPacketBounds A E} (s : PacketSourceIndex (D.toUniformBounds B)) :
    PacketSourceIndex B where
  member := s.member
  sign := s.sign
  band := s.band
  atom := D.ofAtom s.atom
  requested := D.ofRequested s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

theorem ofIndex_term {B : UniformPacketBounds A E} (s : PacketSourceIndex (D.toUniformBounds B)) :
    s.term = D.toSource (D.ofIndex s).term := rfl

theorem ofIndex_active {B : UniformPacketBounds A E}
    (s : PacketSourceIndex (D.toUniformBounds B)) : s.active = (D.ofIndex s).active := by
  unfold PacketSourceIndex.active
  rw [D.sourceRegion_ofAtom (A.test s.member) _ s.sign s.band s.atom]
  rfl

theorem ofIndex_joinIndex {B : UniformPacketBounds A E}
    (s : PacketSourceIndex (D.toUniformBounds B)) :
    s.term.mechanism.joinIndex = (D.ofIndex s).term.mechanism.joinIndex :=
  D.toMechanism_joinIndex _

/-- Background transitions of the old core are those of the restricted core. -/
def toBackgroundTransition {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H : RateThreshold m}
    {K : ℝ} (U : UniformBackgroundTransition A E l sign j M H K) :
    UniformBackgroundTransition A (fun i => D.toEval (E i)) l sign j M H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  cutoff_positive := U.cutoff_positive
  evaluation i := castFormulaEvaluation (D.toFormula_backgroundTransition _ _ _ _)
    (D.toFormulaEvaluation (U.evaluation i))
  estimate := by
    intro i word hw z hz
    rw [castFormulaEvaluation_jet]
    exact U.estimate i word hw z hz
  zero_child := U.zero_child

/-- Background label transitions of the old core are those of the restricted core. -/
def toBackgroundLabelTransition {l : Fin m} {sign : Bool} {j : Fin m} {α : Space j.val}
    {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundLabelTransition A E l sign j α M H K) :
    UniformBackgroundLabelTransition A (fun i => D.toEval (E i)) l sign j α M H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation i := castFormulaEvaluation (D.toFormula_backgroundLabelTransition _ _ _ _ _)
    (D.toFormulaEvaluation (U.evaluation i))
  estimate := by
    intro i word hw z hz
    rw [castFormulaEvaluation_jet]
    exact U.estimate i word hw z hz

/-- The copied normalization and join data, fixed on the same source list
before the numerical loss level. -/
def toFixedSourceLossData (B : DifferentiatedPacketBounds A E) :
    FixedSourceLossData A (fun i => D.toEval (E i)) (D.toUniformBounds B.toUniformPacketBounds) where
  normalization i sign r hr := castFormulaEvaluation (D.toFormula_normalization _ _ _)
    (D.toFormulaEvaluation (B.normalization i sign r hr))
  joinWeight := B.joinWeight
  joinWeight_nonnegative := B.joinWeight_nonnegative
  joinReserve := B.joinReserve
  joinReserve_positive := B.joinReserve_positive
  joinReserve_lt_one := B.joinReserve_lt_one
  join_precision_room s j hj :=
    B.join_precision_room (D.ofIndex s) j ((D.ofIndex_joinIndex s).symm.trans hj)

end ProductRoom

end Hilbert16.OrdinaryPacketPackages
