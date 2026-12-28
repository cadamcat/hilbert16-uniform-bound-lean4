import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.OrdinaryPacketPackages.Restriction.UniformBounds
/-! # Differentiated bounds of a restricted core read on the old core

The restricted core keeps the raw functions, backgrounds, logarithms, cutoffs, labels and coefficients of the old core and only cuts
its real domains, and the evaluations are copied field by field. So bounds of the restricted core on a family are bounds of the old
core on the same family, with the same sources, safe columns, losses and joins.
Source: `03-separation.tex:93–103,132–147,187–204`; `04-calculus.tex:245–313,407–424`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

namespace ProductRoom

section BackHelpers

variable (D : ProductRoom C) {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {T : PacketTest F n b R}

private theorem backMechanism_joinIndex {j : Fin m} (μ : SourceMechanism D.core j) :
    (D.ofMechanism μ).joinIndex = μ.joinIndex := by
  cases μ <;> rfl

private theorem backMechanism_baseline {j : Fin m} (μ : SourceMechanism D.core j)
    (sign : Bool) : (D.ofMechanism μ).baseline sign T = μ.baseline sign T := by
  cases μ with
  | cutoff c r hr hd hl cos hc => cases cos <;> rfl
  | join i hi => rfl

private theorem backMechanism_region {j : Fin m} (μ : SourceMechanism D.core j)
    (E : PacketEvaluation D.core T) (sign : Bool) :
    (D.ofMechanism μ).region (D.ofEval E) sign = μ.region E sign := by
  cases μ <;> rfl

private theorem backMechanism_eq_cutoff {j : Fin m} (μ : SourceMechanism D.core j)
    {c : C.Cutoff} {r : Fin m} {hr : r < j} {hd : r ∉ Set.range F.freeNode}
    {hl : ∀ l, l < j → F.coefficient r l = 0} {cos : Option (Fin m)}
    {hc : ∀ l, cos = some l → j ≤ l}
    (h : D.ofMechanism μ = SourceMechanism.cutoff (C := C) c r hr hd hl cos hc) :
    μ = SourceMechanism.cutoff (C := D.core) c r hr hd hl cos hc := by
  cases μ with
  | cutoff c' r' hr' hd' hl' cos' hc' =>
    simp only [ofMechanism] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | join i hi => simp [ofMechanism] at h

/-- A source of the restricted core, read as a source of the old core with the same values. -/
private def backSource {E : PacketEvaluation D.core T} {sign : Bool} {j : Fin m}
    {H : RateThreshold m} (S : PacketSource E sign j H) :
    PacketSource (D.ofEval E) sign j H where
  mechanism := D.ofMechanism S.mechanism
  value := S.value
  support := by
    rw [D.backMechanism_region]
    exact S.support
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := by
    intro z hz hready hv
    rw [D.backMechanism_baseline]
    exact S.cost_comparison z hz hready hv
  cost_positive := S.cost_positive
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := S.estimate

private theorem backToAtom_domain {E : PacketEvaluation D.core T} (a : PacketAtom C) :
    (D.toAtom a).domain E = a.domain (D.ofEval E) := by
  cases a <;> rfl

private theorem backLiftedDefect {E : PacketEvaluation D.core T} (a : PacketAtom C)
    (word : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k)) :
    liftedDefect ((D.toAtom a).evaluation E) word dir =
      liftedDefect (a.evaluation (D.ofEval E)) word dir := by
  cases a <;> rfl

/-- An atom of the old core pays on the same source region as its copy in the restricted core. -/
private theorem backSourceRegion (T : PacketTest F n b R) (H : RateThreshold m) (sign : Bool) (j : Fin m) (a : PacketAtom C) :
    T.sourceRegion H sign j (D.toAtom a) = T.sourceRegion H sign j a := by
  cases a <;> rfl

/-- A source decomposition of the copy of an atom in the restricted core is one of the atom of the old core, with the same
terms. -/
private def backDecomposition {E : PacketEvaluation D.core T} {sign : Bool} {j : Fin m}
    {a : PacketAtom C} {word : List (ComplexDerivativeSlot (n + k))}
    {dir : DefectDirection (n + k)} {H : RateThreshold m}
    (S : SourceDecomposition E sign j (D.toAtom a) word dir H) :
    SourceDecomposition (D.ofEval E) sign j a word dir H where
  count := S.count
  source q := D.backSource (S.source q)
  atom_domain := by
    have h := S.atom_domain
    cases a <;> exact h
  exact_sum := by
    intro z hz
    rw [← D.backLiftedDefect]
    rw [← D.backSourceRegion] at hz
    exact S.exact_sum z hz
  root_count := S.root_count

private theorem backRequested {sign : Bool} {j : Fin m} {a : PacketAtom C}
    (h : RequestedSourceObject R sign j a) : RequestedSourceObject R sign j (D.toAtom a) := by
  rcases h with ⟨α, rfl, hα⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, hα⟩
  · exact Or.inl ⟨α, rfl, hα⟩
  · exact Or.inr (Or.inl ⟨l, rfl⟩)
  · exact Or.inr (Or.inr ⟨l, α, rfl, hα⟩)

private theorem backFormula_sum (fs : List (PacketFormula D.core)) :
    D.ofFormula (PacketFormula.sum fs) = PacketFormula.sum (fs.map D.ofFormula) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change PacketFormula.add (D.ofFormula f) (D.ofFormula (PacketFormula.sum fs)) = _
    rw [ih]
    rfl

private theorem backFormula_transition (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) :
    D.ofFormula (PacketFormula.transition (C := D.core) sign j α terms) =
      PacketFormula.transition (C := C) sign j α terms := by
  change PacketFormula.add _ (PacketFormula.mul _ (D.ofFormula (PacketFormula.sum _))) = _
  rw [backFormula_sum, List.map_map]
  rfl

private theorem backFormula_backgroundTransition (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : List ℝ) :
    D.ofFormula (PacketFormula.backgroundTransition (C := D.core) l sign j terms) =
      PacketFormula.backgroundTransition (C := C) l sign j terms := by
  change PacketFormula.add _ (PacketFormula.mul _ (D.ofFormula (PacketFormula.sum _))) = _
  rw [backFormula_sum, List.map_map]
  rfl

private theorem backFormula_backgroundLabelTransition (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    D.ofFormula (PacketFormula.backgroundLabelTransition (C := D.core) l sign j α terms) =
      PacketFormula.backgroundLabelTransition (C := C) l sign j α terms := by
  change PacketFormula.add _ (PacketFormula.mul _ (D.ofFormula (PacketFormula.sum _))) = _
  rw [backFormula_sum, List.map_map]
  rfl

private theorem backFormula_normalization (sign : Bool) (j : Fin m) (ν : Space m) :
    D.ofFormula (PacketFormula.normalization (C := D.core) sign j ν) =
      PacketFormula.normalization (C := C) sign j ν := by
  change PacketFormula.exp (D.ofFormula (PacketFormula.sum _)) = _
  rw [backFormula_sum, List.map_ofFn]
  rfl

private theorem backFormula_eval_toAtom (v : PacketAtom D.core → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula D.core) :
    (D.ofFormula f).eval (fun a => v (D.toAtom a)) = f.eval v := by
  rw [D.ofFormula_eval]
  simp only [D.toAtom_ofAtom]

private theorem backFormula_regular (v : PacketAtom D.core → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula D.core) (x : ComplexSpace (n + k)) :
    (D.ofFormula f).RegularAt (fun a => v (D.toAtom a)) x ↔ f.RegularAt v x := by
  induction f generalizing x with
  | constant c => rfl
  | coordinate j => rfl
  | atom a => rfl
  | add f g hf hg => simp only [ofFormula, PacketFormula.RegularAt, hf, hg]
  | mul f g hf hg => simp only [ofFormula, PacketFormula.RegularAt, hf, hg]
  | inv f hf =>
    simp only [ofFormula, PacketFormula.RegularAt, hf]
    rw [D.backFormula_eval_toAtom]
  | exp f hf => simp only [ofFormula, PacketFormula.RegularAt, hf]
  | differentiate s f hf => simp only [ofFormula, PacketFormula.RegularAt, hf]

/-- A formula evaluation of the restricted core is one of the old core, with the same jets. -/
private def backFormulaEvaluation {E : PacketEvaluation D.core T} {f : PacketFormula D.core}
    {U : Set ℂ} (V : FormulaEvaluation E f U) :
    FormulaEvaluation (D.ofEval E) (D.ofFormula f) U where
  atom_domains := by
    intro a ha
    rw [D.ofFormula_atoms] at ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    rw [D.ofAtom_domain]
    exact V.atom_domains a' ha'
  jet := V.jet
  local_formula := by
    intro z hz
    obtain ⟨W, v, hW, hzW, hatoms, hreg, hjet⟩ := V.local_formula z hz
    refine ⟨W, fun a => v (D.toAtom a), hW, hzW, ?_, ?_, ?_⟩
    · intro a ha
      rw [D.ofFormula_atoms] at ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      obtain ⟨r, htag, hdom, heq⟩ := hatoms a' ha'
      cases a' <;> exact ⟨r, htag, hdom, heq⟩
    · intro x hx
      rw [D.backFormula_regular]
      exact hreg x hx
    · intro word
      rw [D.backFormula_eval_toAtom]
      exact hjet word

variable {E : ∀ i, PacketEvaluation D.core (A.test i)}

private def backUniformTransition {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (U : UniformTransition A E t H K) : UniformTransition A (fun i => D.ofEval (E i)) t H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation i := castFormulaEvaluation (D.backFormula_transition _ _ _ _)
    (D.backFormulaEvaluation (U.evaluation i))
  estimate := by
    intro i word hw z hz
    rw [castFormulaEvaluation_jet]
    exact U.estimate i word hw z hz

private def backBackgroundTransition {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ}
    {H : RateThreshold m} {K : ℝ} (U : UniformBackgroundTransition A E l sign j M H K) :
    UniformBackgroundTransition A (fun i => D.ofEval (E i)) l sign j M H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  cutoff_positive := U.cutoff_positive
  evaluation i := castFormulaEvaluation (D.backFormula_backgroundTransition _ _ _ _)
    (D.backFormulaEvaluation (U.evaluation i))
  estimate := by
    intro i word hw z hz
    rw [castFormulaEvaluation_jet]
    exact U.estimate i word hw z hz
  zero_child := U.zero_child

private def backBackgroundLabelTransition {l : Fin m} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundLabelTransition A E l sign j α M H K) :
    UniformBackgroundLabelTransition A (fun i => D.ofEval (E i)) l sign j α M H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation i := castFormulaEvaluation (D.backFormula_backgroundLabelTransition _ _ _ _ _)
    (D.backFormulaEvaluation (U.evaluation i))
  estimate := by
    intro i word hw z hz
    rw [castFormulaEvaluation_jet]
    exact U.estimate i word hw z hz

private def backUniformBounds (B : UniformPacketBounds A E) : UniformPacketBounds A (fun i => D.ofEval (E i)) where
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
  transition t ht := D.backUniformTransition (B.transition t ht)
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
    D.backDecomposition (B.sources i sign j (D.toAtom a) (D.backRequested ha) word hw dir)
  source_count i sign j a ha word hw dir :=
    B.source_count i sign j (D.toAtom a) (D.backRequested ha) word hw dir
  source_precision i sign j a ha word hw dir q :=
    B.source_precision i sign j (D.toAtom a) (D.backRequested ha) word hw dir q
  source_prefactor i sign j a ha word hw dir q :=
    B.source_prefactor i sign j (D.toAtom a) (D.backRequested ha) word hw dir q
  source_cost_lower i sign j a ha word hw dir q :=
    B.source_cost_lower i sign j (D.toAtom a) (D.backRequested ha) word hw dir q

/-- The source index of the bounds of the restricted core which a source index of the copied bounds names. -/
private def backIndex {B : UniformPacketBounds A E} (s : PacketSourceIndex (D.backUniformBounds B)) : PacketSourceIndex B where
  member := s.member
  sign := s.sign
  band := s.band
  atom := D.toAtom s.atom
  requested := D.backRequested s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

private theorem backIndex_active {B : UniformPacketBounds A E} (s : PacketSourceIndex (D.backUniformBounds B)) :
    s.active = (D.backIndex s).active := by
  unfold PacketSourceIndex.active
  rw [← D.backSourceRegion (A.test s.member) _ s.sign s.band s.atom]
  rfl

private theorem backIndex_joinIndex {B : UniformPacketBounds A E} (s : PacketSourceIndex (D.backUniformBounds B)) :
    s.term.mechanism.joinIndex = (D.backIndex s).term.mechanism.joinIndex :=
  D.backMechanism_joinIndex _

private def backFixedSourceLossData (B : DifferentiatedPacketBounds A E) :
    FixedSourceLossData A (fun i => D.ofEval (E i)) (D.backUniformBounds B.toUniformPacketBounds) where
  normalization i sign r hr := castFormulaEvaluation (D.backFormula_normalization _ _ _)
    (D.backFormulaEvaluation (B.normalization i sign r hr))
  joinWeight := B.joinWeight
  joinWeight_nonnegative := B.joinWeight_nonnegative
  joinReserve := B.joinReserve
  joinReserve_positive := B.joinReserve_positive
  joinReserve_lt_one := B.joinReserve_lt_one
  join_precision_room s j hj :=
    B.join_precision_room (D.backIndex s) j ((D.backIndex_joinIndex s).symm.trans hj)

private theorem backFixedSourceLossData_normalization_jet (B : DifferentiatedPacketBounds A E)
    (i : ι) (sign : Bool) (r : NormalizationRequest m) (hr : r ∈ R.normalizations) :
    ((D.backFixedSourceLossData B).normalization i sign r hr).jet = (B.normalization i sign r hr).jet :=
  castFormulaEvaluation_jet _ _

private theorem backSourceLossEvent (B : DifferentiatedPacketBounds A E) :
    FixedSourceLossEvent A (fun i => D.ofEval (E i)) (D.backUniformBounds B.toUniformPacketBounds)
      (D.backFixedSourceLossData B) := by
  intro epsilon hepsilon
  obtain ⟨K0, H0, hH0, hP⟩ := B.sourceLossEvent epsilon hepsilon
  refine ⟨K0, H0, hH0, ?_⟩
  intro K H hK hH
  obtain ⟨hK_nonneg, hLoss⟩ := hP K H hK hH
  refine ⟨hK_nonneg, ?_⟩
  intro hHcomp
  have hLossB := hLoss hHcomp
  have hact : ∀ (s : PacketSourceIndex (D.backUniformBounds B.toUniformPacketBounds)) z,
      z ∈ s.active → z ∈ (D.backIndex s).active := fun s z hz => by
    rw [← D.backIndex_active s]; exact hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s z hz hready
    exact hLossB.cost_large (D.backIndex s) z (hact s z hz) hready
  · intro s hjoin sign α word hword z hz hready hdem hloss
    have hjoin' : (D.backIndex s).term.mechanism.joinIndex = none :=
      (D.backIndex_joinIndex s).symm.trans hjoin
    exact hLossB.cutoff_raw_loss (D.backIndex s) hjoin' sign α word hword z (hact s z hz) hready hdem hloss
  · intro s hjoin sign j α l hreq word hword z hz hready hdem hdom
    have hjoin' : (D.backIndex s).term.mechanism.joinIndex = none :=
      (D.backIndex_joinIndex s).symm.trans hjoin
    exact hLossB.cutoff_background_raw_loss (D.backIndex s) hjoin' sign j α l hreq word hword z
      (hact s z hz) hready hdem hdom
  · intro s hjoin l word hword z hz hready
    have hjoin' : (D.backIndex s).term.mechanism.joinIndex = none :=
      (D.backIndex_joinIndex s).symm.trans hjoin
    exact hLossB.cutoff_background_loss (D.backIndex s) hjoin' l word hword z (hact s z hz) hready
  · intro s c r hr hd hl cos hc hmech word hword z hz hready
    exact hLossB.cutoff_rule_loss (D.backIndex s) c r hr hd hl cos hc
      (D.backMechanism_eq_cutoff _ hmech) word hword z (hact s z hz) hready
  · intro s hjoin r hr hband word hword z hz hready
    have hjoin' : (D.backIndex s).term.mechanism.joinIndex = none :=
      (D.backIndex_joinIndex s).symm.trans hjoin
    rw [D.backFixedSourceLossData_normalization_jet B]
    exact hLossB.cutoff_normalization_loss (D.backIndex s) hjoin' r hr hband word hword z (hact s z hz) hready
  · intro s hjoin sign j l hj z hz hready hroom
    have hjoin' : (D.backIndex s).term.mechanism.joinIndex = none :=
      (D.backIndex_joinIndex s).symm.trans hjoin
    exact hLossB.cutoff_scale_loss (D.backIndex s) hjoin' sign j l hj z (hact s z hz) hready hroom
  · intro s j hjoin r hr hband word hword z hz hready hcollar
    have hjoin' : (D.backIndex s).term.mechanism.joinIndex = some j :=
      (D.backIndex_joinIndex s).symm.trans hjoin
    rw [D.backFixedSourceLossData_normalization_jet B]
    exact hLossB.join_normalization_loss (D.backIndex s) j hjoin' r hr hband word hword z (hact s z hz) hready hcollar
  · intro s j hjoin r hr hband word hword z hz hready hroom
    have hjoin' : (D.backIndex s).term.mechanism.joinIndex = some j :=
      (D.backIndex_joinIndex s).symm.trans hjoin
    rw [D.backFixedSourceLossData_normalization_jet B]
    exact hLossB.later_join_normalization_loss (D.backIndex s) j hjoin' r hr hband word hword z (hact s z hz) hready hroom
  · intro s j hjoin z hz hready
    have hjoin' : (D.backIndex s).term.mechanism.joinIndex = some j :=
      (D.backIndex_joinIndex s).symm.trans hjoin
    exact hLossB.join_factor_loss (D.backIndex s) j hjoin' z (hact s z hz) hready

end BackHelpers

variable {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- Differentiated bounds on a family evaluated in the restricted core are differentiated bounds on the same family evaluated in the
old core. Source: `03-separation.tex:93–103,132–147,187–204`; `04-calculus.tex:245–313,407–424`. -/
def ofDifferentiatedBounds (D : ProductRoom C) {E : ∀ i, PacketEvaluation D.core (A.test i)} (B : DifferentiatedPacketBounds A E) :
    DifferentiatedPacketBounds A (fun i => D.ofEval (E i)) where
  toUniformPacketBounds := D.backUniformBounds B.toUniformPacketBounds
  fixedSourceLossData := D.backFixedSourceLossData B
  sourceLossEvent := D.backSourceLossEvent B
  background_transition l sign j t ht hm :=
    D.backBackgroundTransition (B.background_transition l sign j t ht hm)
  background_label_transition l sign j α t ht hα hreq :=
    D.backBackgroundLabelTransition (B.background_label_transition l sign j α t ht hα hreq)
  differentiated_background_join := B.differentiated_background_join

/-- Label growth of the restricted core is label growth of the old core. -/
theorem ofLabelGrowth (D : ProductRoom C) {E : ∀ i, PacketEvaluation D.core (A.test i)} {L : PacketRequest m n k b} {K : ℝ}
    (h : PacketLabelGrowth A E L K) : PacketLabelGrowth A (fun i => D.ofEval (E i)) L K := by
  obtain ⟨H, hH, hg⟩ := h
  exact ⟨H, hH, ⟨hg.raw_growth, hg.side_growth, hg.background_raw_growth, hg.background_raw_side⟩⟩

theorem ofEval_lift (D : ProductRoom C) {T : PacketTest F n b R} (E : PacketEvaluation D.core T) : (D.ofEval E).lift = E.lift := rfl

#print axioms ofDifferentiatedBounds
#print axioms ofLabelGrowth

end ProductRoom

end Hilbert16.OrdinaryPacketPackages
