import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.IdentityBoundsTransport
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.SectionEvaluations
import Hilbert16.CleanRoom.SectionFormulas
import Hilbert16.CleanRoom.SectionRequests
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.OrdinaryProducers.SectionJet
import Hilbert16.OrdinaryProducers.SectionPlan
import Hilbert16.OrdinaryProducers.SectionRequest
/-! # Uniform bounds on the zero section

A controlled family of the restricted request is pushed to a controlled family of the old request
on the zero section. Uniform bounds of old evaluations along the pushed family restrict to uniform
bounds of the restricted evaluations along the family itself, with the same constants, thresholds,
precisions and source data. A jet of a restricted word is the old jet of the embedded word, a
defect in a retained direction is the old defect in the embedded direction, and every source keeps
its mechanism: a cutoff source lies in the domain of its cutoff, which is the region of the
visible cutoff. Without any input every defect vanishes, and the sources are dropped.
Source: `03-separation.tex:115–205`; `04-calculus.tex:59–127,1089–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionLaw

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OrdinaryProducers
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {C : PacketCore Tag F (n + 1) 0}

theorem bandRoom_domain_open {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have hre : Continuous fun z : ℂ => z.re := Complex.continuous_re
  have hh : Continuous fun z : ℂ => signedHeight sign z :=
    continuous_const.mul Complex.continuous_im
  unfold BandRoom.domain
  simp only [Set.setOf_and]
  exact (isOpen_lt continuous_const hre).inter
    ((isOpen_lt (B.continuous_lower.comp hre) hh).inter (isOpen_lt hh (B.continuous_upper.comp hre)))

/-- The embedded word of a restricted word of the pulled-back request is a word of the old request. -/
theorem embed_mem {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {reqs : List (Set (ComplexSpace n))} {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (sectionRequest W reqs).derivatives) :
    word.map (embedZeroSectionSlot n k) ∈ W.derivatives :=
  (mem_pullbackDerivativeWords W.derivatives word).1 hw

/-- The old defect direction of a restricted direction. -/
def sectionDirection : DefectDirection (n + k) → DefectDirection ((n + 1) + k)
  | .independent j => .independent (embedZeroSectionIndex n k j)
  | .path => .path

/-- The mechanism of an old source, read on the restricted scalar. -/
def sectionMechanism {j : Fin m} : SourceMechanism C j → SourceMechanism (sectionCore C) j
  | .cutoff c node earlier dependent child_later cosine later =>
      .cutoff c node earlier dependent child_later cosine later
  | .join i earlier => .join i earlier

variable {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
  {reqs : List (Set (ComplexSpace n))} {T : PacketTest F n (0 : Space n) (sectionRequest W reqs)}

theorem sectionMechanism_baseline {j : Fin m} (M : SourceMechanism C j) (sign : Bool) :
    (sectionMechanism M).baseline sign T = M.baseline sign (sectionTest T) := by
  cases M with
  | cutoff c node earlier dependent child_later cosine later => cases cosine <;> rfl
  | join i earlier => rfl

theorem sectionMechanism_region (hpos : 0 < n + k) (E : PacketEvaluation C (sectionTest T))
    {j : Fin m} (M : SourceMechanism C j) (sign : Bool) :
    M.region E sign ⊆ (sectionMechanism M).region (sectionEvaluation E) sign := by
  cases M with
  | cutoff c node earlier dependent child_later cosine later =>
    rintro z ⟨hz, -⟩
    exact ⟨hz, (⟨0, hpos⟩, false), visibleRule_jet_ne hpos _⟩
  | join i earlier => exact fun _ hz => hz

/-- An old source on the restricted evaluation. Without any input it is dropped. -/
def sectionSource {E : PacketEvaluation C (sectionTest T)} {sign : Bool}
    {j : Fin m} {H : RateThreshold m} (S : PacketSource E sign j H) :
    PacketSource (sectionEvaluation E) sign j H where
  mechanism := sectionMechanism S.mechanism
  value := if 0 < n + k then S.value else 0
  support := by
    split_ifs with hpos
    · exact S.support.trans (sectionMechanism_region hpos E S.mechanism sign)
    · simp
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := by
    intro z hz hready hval
    rw [sectionMechanism_baseline]
    split_ifs at hval with hpos
    · exact S.cost_comparison z hz hready hval
    · exact absurd rfl hval
  cost_positive := by
    intro z hz hready hval
    split_ifs at hval with hpos
    · exact S.cost_positive z hz hready hval
    · exact absurd rfl hval
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := by
    intro z hz hready
    split_ifs with hpos
    · exact S.estimate z hz hready
    · simp only [Pi.zero_apply, norm_zero]
      exact mul_nonneg S.prefactor_positive.le (Real.exp_pos _).le

theorem sectionSource_value_pos (hpos : 0 < n + k) {E : PacketEvaluation C (sectionTest T)}
    {sign : Bool} {j : Fin m} {H : RateThreshold m} (S : PacketSource E sign j H) :
    (sectionSource S).value = S.value := by
  simp [sectionSource, hpos]

theorem sectionSource_value_zero (hpos : ¬ 0 < n + k) {E : PacketEvaluation C (sectionTest T)}
    {sign : Bool} {j : Fin m} {H : RateThreshold m} (S : PacketSource E sign j H) :
    (sectionSource S).value = 0 := by
  simp [sectionSource, hpos]

/-- The defect of a restricted atom other than a cutoff is the old defect of the embedded word in
the embedded direction. -/
theorem section_liftedDefect (E : PacketEvaluation C (sectionTest T)) (a : PacketAtom (sectionCore C))
    (h : NotCutoff a) (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) :
    liftedDefect (a.evaluation (sectionEvaluation E)) word direction =
      liftedDefect ((oldAtom a).evaluation E) (word.map (embedZeroSectionSlot n k)) (sectionDirection direction) := by
  cases a with
  | cutoff c => exact h.elim
  | raw sign α => cases direction <;> rfl
  | backgroundRaw l sign α => cases direction <;> rfl
  | background sign j l => cases direction <;> rfl
  | logarithm sign j l => cases direction <;> rfl

theorem section_sourceRegion (a : PacketAtom (sectionCore C)) (H : RateThreshold m) (sign : Bool) (j : Fin m) :
    T.sourceRegion H sign j a = (sectionTest T).sourceRegion H sign j (oldAtom a) := by
  cases a <;> rfl

theorem section_atom_domain (E : PacketEvaluation C (sectionTest T)) (a : PacketAtom (sectionCore C)) :
    a.domain (sectionEvaluation E) = (oldAtom a).domain E := by
  cases a <;> rfl

/-- Without any input the evaluation along a test is locally constant, so every defect vanishes on an
open domain. -/
theorem liftedDefect_eq_zero_of_empty {N : ℕ} (hN : N = 0) {g : LiftedFunction Tag N} {D : Set ℂ}
    (hD : IsOpen D) {input : ℂ → ComplexSpace N} (V : LiftedEvaluation g D input)
    (word : List (ComplexDerivativeSlot N)) (direction : DefectDirection N) {z : ℂ} (hz : z ∈ D) :
    liftedDefect V word direction z = 0 := by
  subst hN
  cases direction with
  | independent j => exact j.elim0
  | path =>
    obtain ⟨U, r, hU, hzU, _, hrep⟩ := V.locally_represented z hz
    have hconst : V.jet word =ᶠ[𝓝 z] fun _ => V.jet word z := by
      filter_upwards [(hU.inter hD).mem_nhds ⟨hzU, hz⟩] with w hw
      rw [(hrep w hw).2 word, (hrep z ⟨hzU, hz⟩).2 word, Subsingleton.elim (input w) (input z)]
    show fderiv ℝ (V.jet word) z Complex.I - Complex.I * fderiv ℝ (V.jet word) z 1 = 0
    rw [hconst.fderiv_eq, fderiv_const_apply]
    simp

theorem requested_notCutoff {R : PacketRequest m n k (0 : Space n)} {sign : Bool} {j : Fin m}
    {a : PacketAtom (sectionCore C)} (h : RequestedSourceObject R sign j a) : NotCutoff a := by
  rcases h with ⟨α, rfl, _⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, _⟩ <;> trivial

theorem requested_old {sign : Bool} {j : Fin m} {a : PacketAtom (sectionCore C)}
    (h : RequestedSourceObject (sectionRequest W reqs) sign j a) :
    RequestedSourceObject W sign j (oldAtom a) := by
  rcases h with ⟨α, rfl, hα⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, hα⟩
  · exact Or.inl ⟨α, rfl, hα⟩
  · exact Or.inr (Or.inl ⟨l, rfl⟩)
  · exact Or.inr (Or.inr ⟨l, α, rfl, hα⟩)

theorem requested_domain_open (E : PacketEvaluation C (sectionTest T)) {sign : Bool} {j : Fin m}
    {a : PacketAtom (sectionCore C)} (h : RequestedSourceObject (sectionRequest W reqs) sign j a) :
    IsOpen (a.domain (sectionEvaluation E)) := by
  rcases h with ⟨α, rfl, _⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, _⟩
  · exact (sectionEvaluation E).domain_open sign _
  · exact bandRoom_domain_open _
  · exact (sectionEvaluation E).backgroundRawDomain_open l sign _

/-- The source decomposition of a requested restricted atom, from the old decomposition of the
embedded word in the embedded direction. -/
def sectionDecomposition (E : PacketEvaluation C (sectionTest T)) {sign : Bool} {j : Fin m}
    {a : PacketAtom (sectionCore C)} (ha : RequestedSourceObject (sectionRequest W reqs) sign j a)
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)} {H : RateThreshold m}
    (D : SourceDecomposition E sign j (oldAtom a) (word.map (embedZeroSectionSlot n k))
      (sectionDirection direction) H) :
    SourceDecomposition (sectionEvaluation E) sign j a word direction H where
  count := D.count
  source q := sectionSource (D.source q)
  atom_domain := by
    rw [section_sourceRegion, section_atom_domain]
    exact D.atom_domain
  exact_sum := by
    intro z hz
    rw [section_sourceRegion] at hz
    by_cases hpos : 0 < n + k
    · simp only [sectionSource_value_pos hpos]
      rw [section_liftedDefect E a (requested_notCutoff ha)]
      exact D.exact_sum z hz
    · simp only [sectionSource_value_zero hpos, Pi.zero_apply, Finset.sum_const_zero]
      have hdom : z ∈ a.domain (sectionEvaluation E) := by
        rw [section_atom_domain]
        exact D.atom_domain hz
      exact liftedDefect_eq_zero_of_empty (by omega) (requested_domain_open E ha) _ word direction hdom
  root_count := D.root_count

/-! ### Transitions -/

/-- A formula evaluation along an equal formula. -/
def FormulaEvaluation.recast {K : PacketCore Tag F n (0 : Space n)} {R : PacketRequest m n k (0 : Space n)}
    {U : PacketTest F n (0 : Space n) R} {E : PacketEvaluation K U} {f g : Blueprint.PacketFormula K} {D : Set ℂ}
    (h : f = g) (ev : FormulaEvaluation E f D) : FormulaEvaluation E g D := h ▸ ev

theorem FormulaEvaluation.recast_jet {K : PacketCore Tag F n (0 : Space n)} {R : PacketRequest m n k (0 : Space n)}
    {U : PacketTest F n (0 : Space n) R} {E : PacketEvaluation K U} {f g : Blueprint.PacketFormula K} {D : Set ℂ}
    (h : f = g) (ev : FormulaEvaluation E f D) : (FormulaEvaluation.recast h ev).jet = ev.jet := by
  subst h
  rfl

variable {ι : Type} (A : ControlledPacketTests F (0 : Space n) (sectionRequest W reqs) ι)
  (E : ∀ i, PacketEvaluation C ((pushFamily A).test i))

/-- The restricted evaluations along a family. -/
abbrev sectionEvaluations : ∀ i, PacketEvaluation (sectionCore C) (A.test i) :=
  fun i => sectionEvaluation (E i)

/-- A uniform transition of the pushed family restricts to the family. -/
def sectionUniformTransition {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (tr : UniformTransition (pushFamily A) E t H K) :
    UniformTransition A (sectionEvaluations A E) t H K where
  truncation := pullbackPrefixTruncation tr.truncation
  truncation_terms := tr.truncation_terms
  evaluation i := FormulaEvaluation.recast (sectionFormula_transition _ _ _ _)
    (sectionFormulaEvaluation (E i) (plain_transition _ _ _ _) (tr.evaluation i))
  estimate := by
    intro i word hw z hz
    rw [FormulaEvaluation.recast_jet]
    exact tr.estimate i _ (embed_mem hw) z hz

/-! ### Uniform bounds -/

/-- Uniform bounds of the pushed family restrict to the family, with the same constants.
Source: `03-separation.tex:115–205`; `04-calculus.tex:59–127,1089–1105`. -/
def sectionUniformBounds (B : UniformPacketBounds (pushFamily A) E) :
    UniformPacketBounds A (sectionEvaluations A E) where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  coverage := B.coverage
  comparisons_diverge := B.comparisons_diverge
  raw_growth i sign j α word hw z hz := B.raw_growth i sign j α _ (embed_mem hw) z hz
  side_growth i sign j α word hw z hz hdem := B.side_growth i sign j α _ (embed_mem hw) z hz hdem
  background_raw_growth i sign j α l hl word hw z hz hwin hdem :=
    B.background_raw_growth i sign j α l hl _ (embed_mem hw) z hz hwin hdem
  background_raw_side i sign j α l hl word hw z hz hwin hdem :=
    B.background_raw_side i sign j α l hl _ (embed_mem hw) z hz hwin hdem
  background_jets := by
    obtain ⟨K, hK⟩ := B.background_jets
    exact ⟨K, fun i sign j l word hw z hz hready => hK i sign j l _ (embed_mem hw) z hz hready⟩
  safe_columns := by
    intro i a start ready
    obtain ⟨u, hu, safe⟩ := B.safe_columns i a start ready
    refine ⟨u, hu, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro sign j α word hw z hz hre hready hdem
      exact safe.growth sign j α _ (embed_mem hw) z hz hre hready hdem
    · intro sign j hj α hexc word hw z hz hz' hready hdem hwin
      exact safe.entering sign j hj α hexc _ (embed_mem hw) z hz hz' hready hdem hwin
    · intro sign j α l hl word hw z hz hre hready hdem
      exact safe.background_growth sign j α l hl _ (embed_mem hw) z hz hre hready hdem
    · intro sign j hj α l hl hexc word hw z hz hz' hready hdem hwin
      exact safe.background_entering sign j hj α l hl hexc _ (embed_mem hw) z hz hz' hready hdem hwin
  transition t ht := sectionUniformTransition A E (B.transition t ht)
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join := B.background_join
  background_fringe := B.background_fringe
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources i sign j a ha word hw direction :=
    sectionDecomposition (E i) ha (B.sources i sign j (oldAtom a) (requested_old ha) _ (embed_mem hw)
      (sectionDirection direction))
  source_count i sign j a ha word hw direction :=
    B.source_count i sign j (oldAtom a) (requested_old ha) _ (embed_mem hw) (sectionDirection direction)
  source_precision i sign j a ha word hw direction q :=
    B.source_precision i sign j (oldAtom a) (requested_old ha) _ (embed_mem hw) (sectionDirection direction) q
  source_prefactor i sign j a ha word hw direction q :=
    B.source_prefactor i sign j (oldAtom a) (requested_old ha) _ (embed_mem hw) (sectionDirection direction) q
  source_cost_lower i sign j a ha word hw direction q :=
    B.source_cost_lower i sign j (oldAtom a) (requested_old ha) _ (embed_mem hw) (sectionDirection direction) q

#print axioms sectionDecomposition
#print axioms sectionUniformTransition
#print axioms sectionUniformBounds

end Hilbert16.CleanRoom.SectionLaw
