import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Bounds
import Hilbert16.OrdinaryPacketPackages.Affine.Coefficients
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Formulas
import Hilbert16.OrdinaryPacketPackages.Affine.Growth
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Sources
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-!
# Differentiated packet bounds under an affine ordinary change

Normalizations, background transitions and differentiated background joins of
the pulled evaluations are the expanded old ones; the join reserves are
unchanged because the pulled sources keep their mechanisms, costs and
precisions.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n) {C : PacketCore Tag F n b}

local notation "Slot" => ComplexDerivativeSlot (n + k)

/-! ### Formulas -/

theorem oldFormula_normalization (sign : Bool) (j : Fin m) (ν : Space m) :
    oldFormula b c L (PacketFormula.normalization (C := affineCore b c L C) sign j ν) =
      PacketFormula.normalization sign j ν := by
  simp only [PacketFormula.normalization]
  change PacketFormula.exp (oldFormula b c L (PacketFormula.sum _)) = _
  rw [oldFormula_sum, List.map_ofFn]
  rfl

theorem pure_normalization {b' : Space n} {C' : PacketCore Tag F n b'} (sign : Bool) (j : Fin m)
    (ν : Space m) : PureFormula (PacketFormula.normalization (C := C') sign j ν) := by
  refine pureFormula_sum fun f hf => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  exact ⟨trivial, trivial⟩

theorem oldFormula_backgroundTransition (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) :
    oldFormula b c L
        (PacketFormula.backgroundTransition (C := affineCore b c L C) l sign j terms) =
      PacketFormula.backgroundTransition l sign j terms := by
  simp only [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg]
  change PacketFormula.add _ (PacketFormula.mul _ (oldFormula b c L (PacketFormula.sum _))) = _
  rw [oldFormula_sum, List.map_map]
  rfl

theorem pure_backgroundTransition {b' : Space n} {C' : PacketCore Tag F n b'} (l : Fin m)
    (sign : Bool) (j : Fin m) (terms : List ℝ) :
    PureFormula (PacketFormula.backgroundTransition (C := C') l sign j terms) := by
  refine ⟨trivial, trivial, pureFormula_sum fun f hf => ?_⟩
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hf
  exact ⟨⟨trivial, trivial⟩, trivial⟩

theorem oldFormula_backgroundLabelTransition (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    oldFormula b c L
        (PacketFormula.backgroundLabelTransition (C := affineCore b c L C) l sign j α terms) =
      PacketFormula.backgroundLabelTransition l sign j α terms := by
  simp only [PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg]
  change PacketFormula.add _ (PacketFormula.mul _ (oldFormula b c L (PacketFormula.sum _))) = _
  rw [oldFormula_sum, List.map_map]
  rfl

theorem pure_backgroundLabelTransition {b' : Space n} {C' : PacketCore Tag F n b'} (l : Fin m)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    PureFormula (PacketFormula.backgroundLabelTransition (C := C') l sign j α terms) := by
  refine ⟨trivial, trivial, pureFormula_sum fun f hf => ?_⟩
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hf
  exact ⟨⟨trivial, trivial⟩, trivial⟩

/-! ### Expanded jets -/

theorem logPlusNorm_nonneg (z : ℂ) : 0 ≤ logPlusNorm z :=
  Real.log_nonneg (le_max_left _ _)

theorem expandJet_congr_of_coeff {J J' : List Slot → ℂ → ℂ} {w : List Slot} {z : ℂ}
    (h : ∀ σ : Fin w.length → Slot, wordCoeff L w (List.ofFn σ) ≠ 0 →
      J (List.ofFn σ) z = J' (List.ofFn σ) z) :
    expandJet L J w z = expandJet L J' w z := by
  unfold expandJet
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hc : wordCoeff L w (List.ofFn σ) = 0
  · simp [hc]
  · rw [h σ hc]

theorem expandJet_sub (J J' : List Slot → ℂ → ℂ) (w : List Slot) (z : ℂ) :
    expandJet L J w z - expandJet L J' w z = expandJet L (fun v z => J v z - J' v z) w z := by
  unfold expandJet
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- A norm bound of an expanded jet, absorbed in the pulled constant. -/
theorem norm_expandJet_le_pulled (J : List Slot → ℂ → ℂ) {W : Finset (List Slot)}
    {w : List Slot} (hw : w ∈ W) (z : ℂ) {K B : ℝ} (hB : 0 ≤ B)
    (hJ : ∀ σ : Fin w.length → Slot, wordCoeff L w (List.ofFn σ) ≠ 0 →
      ‖J (List.ofFn σ) z‖ ≤ K * B) (hK : 0 < K) :
    ‖expandJet L J w z‖ ≤ pulledConstant L W K * B := by
  refine (norm_expandJet_le L J w z hJ).trans ?_
  have hM := (le_max_right _ _).trans (max_wordMass_le L hw)
  calc wordMass L w * (K * B) ≤ coeffBound L W * (K * B) :=
        mul_le_mul_of_nonneg_right hM (mul_nonneg hK.le hB)
    _ = (coeffBound L W * K) * B := by ring
    _ ≤ pulledConstant L W K * B := mul_le_mul_of_nonneg_right (mul_le_pulledConstant L W K) hB

/-! ### Pulled transitions of background trees -/

variable {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)}

def pullBackgroundTransition {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ}
    {H H' : RateThreshold m} {K : ℝ} (U : UniformBackgroundTransition A E l sign j M H K)
    (hK : 0 < K) (hH : ∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u) :
    UniformBackgroundTransition (pullControlled b c L A) (fun i => pullEvaluation b c L (E i))
      l sign j M H' (pulledConstant L (pullRequest b c L R).derivatives K) where
  truncation := ⟨U.truncation.cutoff, U.truncation.deeper, U.truncation.terms,
    U.truncation.exact_terms⟩
  truncation_terms := U.truncation_terms
  cutoff_positive := U.cutoff_positive
  evaluation i := pullFormulaEvaluation b c L (E i) _ (pure_backgroundTransition _ _ _ _)
    (castFormulaEvaluation (oldFormula_backgroundTransition b c L _ _ _ _).symm ((U.evaluation i).restrict (fun z hz => ⟨hz.1, hz.2.1, hH i _ hz.2.2⟩)))
  estimate := by
    intro i word hw z hz
    exact norm_expandJet_le_pulled L _ hw z (Real.exp_pos _).le (fun σ hσ =>
      U.estimate i _ (mem_derivatives_of_pull b c L hw hσ) z ⟨hz.1, hz.2.1, hH i _ hz.2.2⟩) hK
  zero_child := by
    intro i h word hw z hz
    exact expandJet_congr_of_coeff L fun σ hσ =>
      U.zero_child i h _ (mem_derivatives_of_pull b c L hw hσ) z ⟨hz.1, hz.2.1, hH i _ hz.2.2⟩

def pullBackgroundLabelTransition {l : Fin m} {sign : Bool} {j : Fin m} {α : Space j.val}
    {M : ℝ} {H H' : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundLabelTransition A E l sign j α M H K)
    (hK : 0 < K) (hH : ∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u) :
    UniformBackgroundLabelTransition (pullControlled b c L A)
      (fun i => pullEvaluation b c L (E i)) l sign j α M H'
      (pulledConstant L (pullRequest b c L R).derivatives K) where
  truncation := ⟨U.truncation.cutoff, U.truncation.deeper, U.truncation.terms,
    U.truncation.exact_terms⟩
  truncation_terms := U.truncation_terms
  evaluation i := pullFormulaEvaluation b c L (E i) _ (pure_backgroundLabelTransition _ _ _ _ _)
    (castFormulaEvaluation (oldFormula_backgroundLabelTransition b c L _ _ _ _ _).symm
      ((U.evaluation i).restrict (fun z hz => ⟨hz.1, hz.2.1, hH i _ hz.2.2⟩)))
  estimate := by
    intro i word hw z hz
    exact norm_expandJet_le_pulled L _ hw z (Real.exp_pos _).le (fun σ hσ =>
      U.estimate i _ (mem_derivatives_of_pull b c L hw hσ) z ⟨hz.1, hz.2.1, hH i _ hz.2.2⟩) hK

/-! ### Source indices -/

/-- The old source index of a pulled source index. -/
def oldIndex {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (pullUniformBounds b c L U)) : PacketSourceIndex U :=
  let x := (Fintype.equivFin (Σ p : DefectIndex L s.direction s.word,
    Fin (U.sources s.member s.sign s.band (oldAtom b c L s.atom)
      (requestedSourceObject_old b c L s.requested) (List.ofFn p.1.2)
      (mem_derivatives_of_pull b c L s.word_requested (defectCoeff_ne_zero L p.2))
      (dirOf p.1.1)).count)).symm s.index
  { member := s.member
    sign := s.sign
    band := s.band
    atom := oldAtom b c L s.atom
    requested := requestedSourceObject_old b c L s.requested
    word := List.ofFn x.1.1.2
    word_requested := mem_derivatives_of_pull b c L s.word_requested (defectCoeff_ne_zero L x.1.2)
    direction := dirOf x.1.1.1
    index := x.2 }

theorem oldIndex_precision {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (pullUniformBounds b c L U)) :
    s.term.precision = (oldIndex b c L s).term.precision := rfl

theorem oldIndex_costLower {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (pullUniformBounds b c L U)) :
    s.term.costLower = (oldIndex b c L s).term.costLower := rfl

theorem oldIndex_joinIndex {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (pullUniformBounds b c L U)) :
    s.term.mechanism.joinIndex = (oldIndex b c L s).term.mechanism.joinIndex :=
  newMechanism_joinIndex b c L _

/-! ### Pulled differentiated bounds -/

/-- The pulled normalization evaluations. -/
def pullNormalization (DB : DifferentiatedPacketBounds A E) (i : ι) (sign : Bool)
    (r : NormalizationRequest m) (hr : r ∈ R.normalizations) :
    FormulaEvaluation (pullEvaluation b c L (E i))
      (PacketFormula.normalization sign r.band r.exponent)
      (((pullControlled b c L A).test i).geometry.room sign r.band).domain :=
  pullFormulaEvaluation b c L (E i) _ (pure_normalization _ _ _)
    (castFormulaEvaluation (oldFormula_normalization b c L _ _ _).symm
      (DB.normalization i sign r hr))

/-- A loss bound of an expanded jet: the old bound plus the logarithm of the
coefficient bound. -/
theorem logPlusNorm_expandJet_le_loss (J : List Slot → ℂ → ℂ) {W : Finset (List Slot)}
    {w : List Slot} (hw : w ∈ W) (z : ℂ) {X : ℝ} (hX : 0 ≤ X)
    (hJ : ∀ σ : Fin w.length → Slot, wordCoeff L w (List.ofFn σ) ≠ 0 →
      logPlusNorm (J (List.ofFn σ) z) ≤ X) :
    logPlusNorm (expandJet L J w z) ≤ X + Real.log (coeffBound L W) := by
  have h := logPlusNorm_sum_le Finset.univ (fun σ => (wordCoeff L w (List.ofFn σ) : ℂ))
    (fun σ => J (List.ofFn σ) z) hX (fun σ _ hc => hJ σ (by exact_mod_cast hc))
  have hlog : Real.log (max 1 (wordMass L w)) ≤ Real.log (coeffBound L W) :=
    Real.log_le_log (lt_max_of_lt_left one_pos) (max_wordMass_le L hw)
  exact h.trans (by unfold wordMass at hlog; linarith)

theorem logPlusNorm_expandJet_le_loss' (J : List Slot → ℂ → ℂ) {W : Finset (List Slot)}
    {w : List Slot} (hw : w ∈ W) (z : ℂ) {a K : ℝ} (hX : 0 ≤ a + K)
    (hJ : ∀ σ : Fin w.length → Slot, wordCoeff L w (List.ofFn σ) ≠ 0 →
      logPlusNorm (J (List.ofFn σ) z) ≤ a + K) :
    logPlusNorm (expandJet L J w z) ≤ a + (K + Real.log (coeffBound L W)) :=
  (logPlusNorm_expandJet_le_loss L J hw z hX hJ).trans_eq (add_assoc _ _ _)

theorem oldIndex_cost {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (pullUniformBounds b c L U)) :
    s.term.cost = (oldIndex b c L s).term.cost := rfl

theorem oldIndex_mechanism {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (pullUniformBounds b c L U)) :
    s.term.mechanism = newMechanism b c L (oldIndex b c L s).term.mechanism := rfl

theorem oldIndex_active {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (pullUniformBounds b c L U)) {z : ℂ} (hz : z ∈ s.active) :
    z ∈ (oldIndex b c L s).active := by
  have hr : z ∈ (pullPacketTest b c L (A.test s.member)).sourceRegion
      (withLogFloor U.threshold (logFloor A)) s.sign s.band s.atom := hz.1
  rw [oldAtom_sourceRegion] at hr
  exact ⟨⟨⟨hr.1.1, hr.1.2.1, (withLogFloor_ready hr.1.2.2).1⟩, hr.2⟩,
    right_ne_zero_of_mul hz.2⟩

theorem cost_loss_nonneg {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (pullUniformBounds b c L U)) {z : ℂ} (hz : z ∈ s.active)
    (V : VanishingModulus) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ V.value z.re * s.term.cost z + K := by
  have := s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2
  have := V.nonnegative z.re
  positivity


/-- Pulled normalization and join data fixed before every numerical loss
level on the pulled source list. -/
def pullFixedSourceLossData (DB : DifferentiatedPacketBounds A E) :
    FixedSourceLossData (pullControlled b c L A) (fun i => pullEvaluation b c L (E i))
      (pullUniformBounds b c L DB.toUniformPacketBounds) where
  normalization := pullNormalization b c L DB
  joinWeight := DB.joinWeight
  joinWeight_nonnegative := DB.joinWeight_nonnegative
  joinReserve := DB.joinReserve
  joinReserve_positive := DB.joinReserve_positive
  joinReserve_lt_one := DB.joinReserve_lt_one
  join_precision_room := by
    intro s j hj
    rw [oldIndex_joinIndex] at hj
    exact DB.join_precision_room (oldIndex b c L s) j hj

end Hilbert16.OrdinaryPacketPackages
