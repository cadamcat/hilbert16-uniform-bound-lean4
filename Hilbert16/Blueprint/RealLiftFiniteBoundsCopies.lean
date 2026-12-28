import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RealLiftNamedFormulas
import Hilbert16.Blueprint.Pending.RealLiftRequestedSources
import Hilbert16.Blueprint.Pending.RealLiftSourceDecomposition
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftFormulaCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.RealLiftSourceCopies
import Hilbert16.Blueprint.RealLiftSupportedSources
import Hilbert16.Blueprint.Systems
/-! # Literal finite bounds under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Change only a formula's equality certificate; its jet function is copied.
Source: 04-calculus.tex:101–109. -/
def FormulaEvaluation.withFormula
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {f f' : PacketFormula C} {D : Set ℂ}
    (V : FormulaEvaluation E f D) (h : f = f') : FormulaEvaluation E f' D where
  atom_domains := h ▸ V.atom_domains
  jet := V.jet
  local_formula := h ▸ V.local_formula

/-- Keep the exact finite sources, their order, values and root count.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
def SourceDecomposition.ofOriginalRealLiftAtom (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {a : PacketAtom (C.reselectRealLift L hL)}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m}
    (S : SourceDecomposition E sign j (a.toOriginalRealLift C L hL) word direction H) :
    SourceDecomposition (E.reselectRealLift C L hL) sign j a word direction H where
  count := S.count
  source := fun q => (S.source q).reselectRealLift C L hL
  atom_domain := (sourceDecomposition_reselect_certificates C L hL a S).1
  exact_sum := (sourceDecomposition_reselect_certificates C L hL a S).2
  root_count := S.root_count

/-- Keep the selected truncation, coefficients, jets and owning-fringe error.
Source: 03-separation.tex:132–147; 04-calculus.tex:101–109. -/
def UniformTransition.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {t : TransitionRequest m}
    {H : RateThreshold m} {K : ℝ} (U : UniformTransition A E t H K) :
    UniformTransition A (fun i => (E i).reselectRealLift C L hL) t H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := fun i => ((U.evaluation i).reselectRealLift C L hL).withFormula
    ((packetFormula_reselect_named C L hL).2.1 t.sign t.band t.prefixValues
      U.truncation.terms.toList)
  estimate := U.estimate

/-- Keep the same positive truncation and the exact zero-child identity.
Source: 04-calculus.tex:141–158. -/
def UniformBackgroundTransition.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {l : Fin m} {sign : Bool} {j : Fin m}
    {M : ℝ} {H : RateThreshold m} {K : ℝ} (U : UniformBackgroundTransition A E l sign j M H K) :
    UniformBackgroundTransition A (fun i => (E i).reselectRealLift C L hL) l sign j M H K where
  truncation := U.truncation
  cutoff_positive := U.cutoff_positive
  truncation_terms := U.truncation_terms
  evaluation := fun i => ((U.evaluation i).reselectRealLift C L hL).withFormula
    ((packetFormula_reselect_named C L hL).2.2.1 l sign j U.truncation.terms.toList)
  estimate := U.estimate
  zero_child := U.zero_child

/-- Keep the selected nonzero-prefix truncation and every differentiated jet.
Source: 03-separation.tex:132–147; 04-calculus.tex:141–158. -/
def UniformBackgroundLabelTransition.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {l : Fin m} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundLabelTransition A E l sign j α M H K) :
    UniformBackgroundLabelTransition A (fun i => (E i).reselectRealLift C L hL) l sign j α M H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := fun i => ((U.evaluation i).reselectRealLift C L hL).withFormula
    ((packetFormula_reselect_named C L hL).2.2.2 l sign j α U.truncation.terms.toList)
  estimate := U.estimate

/-- Keep the same safe-column facts on the same path and geometry.
Source: 03-separation.tex:149–172; 04-calculus.tex:101–109. -/
def SafeColumn.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {H : RateThreshold m} {K u : ℝ} (S : SafeColumn E H K u) :
    SafeColumn (E.reselectRealLift C L hL) H K u where
  growth := S.growth
  entering := S.entering
  background_growth := S.background_growth
  background_entering := S.background_entering

/-- Copy all common numerical controls and the actual source selection.
Source: 03-separation.tex:91–205; 04-calculus.tex:90–158. -/
def UniformPacketBounds.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : UniformPacketBounds A E) :
    UniformPacketBounds A (fun i => (E i).reselectRealLift C L hL) where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  coverage := B.coverage
  comparisons_diverge := B.comparisons_diverge
  raw_growth := B.raw_growth
  side_growth := B.side_growth
  background_raw_growth := B.background_raw_growth
  background_raw_side := B.background_raw_side
  background_jets := B.background_jets
  safe_columns := fun i a ha hready => (B.safe_columns i a ha hready).imp
    (fun _ hu => ⟨hu.1, hu.2.reselectRealLift C L hL⟩)
  transition := fun t ht => (B.transition t ht).reselectRealLift C L hL
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join := B.background_join
  background_fringe := B.background_fringe
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources := fun i sign j a ha word hw direction =>
    (B.sources i sign j (a.toOriginalRealLift C L hL)
      ((requestedSourceObject_toOriginalRealLift C L hL R sign j a).mpr ha)
      word hw direction).ofOriginalRealLiftAtom C L hL
  source_count := fun i sign j a ha word hw direction => B.source_count i sign j
    (a.toOriginalRealLift C L hL)
    ((requestedSourceObject_toOriginalRealLift C L hL R sign j a).mpr ha) word hw direction
  source_precision := fun i sign j a ha word hw direction q => B.source_precision i sign j
    (a.toOriginalRealLift C L hL)
    ((requestedSourceObject_toOriginalRealLift C L hL R sign j a).mpr ha) word hw direction q
  source_prefactor := fun i sign j a ha word hw direction q => B.source_prefactor i sign j
    (a.toOriginalRealLift C L hL)
    ((requestedSourceObject_toOriginalRealLift C L hL R sign j a).mpr ha) word hw direction q
  source_cost_lower := fun i sign j a ha word hw direction q => B.source_cost_lower i sign j
    (a.toOriginalRealLift C L hL)
    ((requestedSourceObject_toOriginalRealLift C L hL R sign j a).mpr ha) word hw direction q

end Hilbert16.Blueprint
