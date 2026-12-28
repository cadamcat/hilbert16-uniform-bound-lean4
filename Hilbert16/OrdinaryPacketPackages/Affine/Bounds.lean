import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Coefficients
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Formulas
import Hilbert16.OrdinaryPacketPackages.Affine.Growth
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Sources
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-!
# Uniform packet bounds under an affine ordinary change

The pulled evaluations along the carried controlled family satisfy the uniform
bounds of the old family for the pulled request. Every pulled jet is a fixed
combination of old jets, so growth is absorbed once the reference logarithms
exceed a floor making the current scale at least one on the band proper,
transition remainders and background joins are multiplied by a fixed constant,
and sources are the scaled old sources.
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

theorem oldFormula_sum (fs : List (PacketFormula (affineCore b c L C))) :
    oldFormula b c L (PacketFormula.sum fs) = PacketFormula.sum (fs.map (oldFormula b c L)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change PacketFormula.add (oldFormula b c L f) (oldFormula b c L (PacketFormula.sum fs)) = _
    rw [ih]
    rfl

theorem pureFormula_sum {b' : Space n} {C' : PacketCore Tag F n b'} {fs : List (PacketFormula C')}
    (h : ∀ f ∈ fs, PureFormula f) : PureFormula (PacketFormula.sum fs) := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    exact ⟨h f List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

theorem oldFormula_transition (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    oldFormula b c L (PacketFormula.transition (C := affineCore b c L C) sign j α terms) =
      PacketFormula.transition sign j α terms := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg]
  change PacketFormula.add _ (PacketFormula.mul _ (oldFormula b c L (PacketFormula.sum _))) = _
  rw [oldFormula_sum, List.map_map]
  rfl

theorem pure_transition {b' : Space n} {C' : PacketCore Tag F n b'} (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    PureFormula (PacketFormula.transition (C := C') sign j α terms) := by
  refine ⟨trivial, trivial, pureFormula_sum fun f hf => ?_⟩
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hf
  exact ⟨⟨trivial, trivial⟩, trivial⟩

/-- Change the formula of an evaluation along an equality, keeping the jets. -/
def castFormulaEvaluation {b' : Space n} {C' : PacketCore Tag F n b'}
    {R' : PacketRequest m n k b'} {T : PacketTest F n b' R'}
    {E : PacketEvaluation C' T} {f g : PacketFormula C'} {D : Set ℂ} (h : f = g)
    (V : FormulaEvaluation E f D) : FormulaEvaluation E g D where
  atom_domains := h ▸ V.atom_domains
  jet := V.jet
  local_formula := h ▸ V.local_formula

/-! ### Thresholds and sources -/

variable {R : PacketRequest m n k b}

/-- A source along a weaker threshold is a source along a stronger one. -/
def strengthenSource {b' : Space n} {C' : PacketCore Tag F n b'} {R' : PacketRequest m n k b'}
    {T : PacketTest F n b' R'} {E : PacketEvaluation C' T} {sign : Bool}
    {j : Fin m} {H H' : RateThreshold m} (hH : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (S : PacketSource E sign j H) : PacketSource E sign j H' where
  mechanism := S.mechanism
  value := S.value
  support := S.support
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison z hz hr hv := S.cost_comparison z hz (hH _ hr) hv
  cost_positive z hz hr hv := S.cost_positive z hz (hH _ hr) hv
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate z hz hr := S.estimate z hz (hH _ hr)

def strengthenDecomposition {b' : Space n} {C' : PacketCore Tag F n b'}
    {R' : PacketRequest m n k b'} {T : PacketTest F n b' R'} {E : PacketEvaluation C' T}
    {sign : Bool} {j : Fin m} {a : PacketAtom C'} {word : List Slot}
    {d : DefectDirection (n + k)} {H H' : RateThreshold m}
    (hH : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (S : SourceDecomposition E sign j a word d H) : SourceDecomposition E sign j a word d H' where
  count := S.count
  source q := strengthenSource hH (S.source q)
  atom_domain := fun _ hz => S.atom_domain ⟨⟨hz.1.1, hz.1.2.1, hH _ hz.1.2.2⟩, hz.2⟩
  exact_sum z hz := S.exact_sum z ⟨⟨hz.1.1, hz.1.2.1, hH _ hz.1.2.2⟩, hz.2⟩
  root_count := S.root_count

theorem requestedSourceObject_old {sign : Bool} {j : Fin m} {a : PacketAtom (affineCore b c L C)}
    (h : RequestedSourceObject (pullRequest b c L R) sign j a) :
    RequestedSourceObject R sign j (oldAtom b c L a) := by
  rcases h with ⟨α, rfl, hα⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, hl⟩
  · exact Or.inl ⟨α, rfl, hα⟩
  · exact Or.inr (Or.inl ⟨l, rfl⟩)
  · exact Or.inr (Or.inr ⟨l, α, rfl, hl⟩)

/-! ### Geometry -/

/-- The entering collar of the previous band lies at or below the side. -/
theorem entering_belowSide {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    (h : 0 < j.val) {z : ℂ} (hc : z ∈ (G.room sign ⟨j.val - 1, by omega⟩).collar)
    (hd : z ∈ (G.room sign j).domain) : z ∈ (G.room sign j).belowSide := by
  refine ⟨hd, ?_⟩
  have hstart : G.commonStart < z.re := by
    have := hd.1; rwa [G.common_start] at this
  have hi1 : (j.val - 1) + 1 < m := by omega
  have hnest := G.contours_nested sign ⟨j.val - 1, by omega⟩ hi1 z.re hstart
  have hj : (⟨(j.val - 1) + 1, hi1⟩ : Fin m) = j := Fin.ext (by simp; omega)
  rw [hj] at hnest
  have hordi := (G.room sign ⟨j.val - 1, by omega⟩).ordered z.re
    (by rw [G.common_start]; exact hstart)
  have hordj := (G.room sign j).ordered z.re (by rw [G.common_start]; exact hstart)
  have hcw := (G.room sign j).collar_positive z.re (by rw [G.common_start]; exact hstart)
  have hsw := (G.room sign j).side_positive z.re (by rw [G.common_start]; exact hstart)
  have hsw' := (G.room sign ⟨j.val - 1, by omega⟩).side_positive z.re
    (by rw [G.common_start]; exact hstart)
  have hcol := (abs_lt.mp hc.2).2
  linarith

/-- The log floor of a pulled threshold. -/
def logFloor {b' : Space n} {R' : PacketRequest m n k b'} {ι : Type}
    (A : ControlledPacketTests F b' R' ι) : ℝ := max 1 (720 * A.commonBound)

theorem one_le_scale_of_floor {b' : Space n} {R' : PacketRequest m n k b'} {ι : Type}
    (A : ControlledPacketTests F b' R' ι) (i : ι)
    {H : RateThreshold m} {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).belowSide)
    (hready : (withLogFloor H (logFloor A)).Ready (A.test i).path z.re) :
    1 ≤ (((A.test i).geometry.determination sign j).scale j z).re :=
  one_le_scale_re (A.test i).geometry hz (A.geometry_bound i) ((withLogFloor_ready hready).2 j)

theorem floor_comparisons_diverge {b' : Space n} {R' : PacketRequest m n k b'} {ι : Type}
    (A : ControlledPacketTests F b' R' ι)
    {H : RateThreshold m} (hH : ∀ i e, e ∈ H.comparisons → Tendsto (e.1.eval (A.test i).path) atTop atTop)
    (i : ι) (e) (he : e ∈ (withLogFloor H (logFloor A)).comparisons) :
    Tendsto (e.1.eval (A.test i).path) atTop atTop := by
  rcases List.mem_append.mp he with he | he
  · exact hH i e he
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
    obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons j
    have := A.comparisons_diverge i t ht
    rwa [hte] at this

/-! ### Pulled bounds -/

variable {ι : Type} {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

theorem mem_derivatives_of_pull {w : List Slot} (hw : w ∈ (pullRequest b c L R).derivatives)
    {σ : Fin w.length → Slot} (hσ : wordCoeff L w (List.ofFn σ) ≠ 0) :
    List.ofFn σ ∈ R.derivatives :=
  ((mem_pullWords L).mp hw).2 ((mem_expandSet L).mpr hσ)

/-- A pulled uniform transition. -/
def pullTransition {t : TransitionRequest m} {H H' : RateThreshold m} {K K' : ℝ}
    (U : UniformTransition A E t H K) (hK : 0 < K)
    (hH : ∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u)
    (hK' : coeffBound L (pullRequest b c L R).derivatives * K ≤ K') :
    UniformTransition (pullControlled b c L A) (fun i => pullEvaluation b c L (E i)) t H' K' where
  truncation := ⟨U.truncation.cutoff, U.truncation.deeper, U.truncation.terms,
    U.truncation.exact_terms⟩
  truncation_terms := U.truncation_terms
  evaluation i := pullFormulaEvaluation b c L (E i) _ (pure_transition _ _ _ _)
    (castFormulaEvaluation (oldFormula_transition b c L _ _ _ _).symm ((U.evaluation i).restrict
      (fun z hz => ⟨hz.1, hz.2.1, hH i _ hz.2.2⟩)))
  estimate := by
    intro i word hw z hz
    change ‖expandJet L (U.evaluation i).jet word z‖ ≤ _
    have hexp := Real.exp_pos (-t.budget *
      (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)
    refine (norm_expandJet_le L _ word z fun σ hσ =>
      U.estimate i _ (mem_derivatives_of_pull b c L hw hσ) z ⟨hz.1, hz.2.1, hH i _ hz.2.2⟩).trans ?_
    have hM := (max_wordMass_le L hw).trans' (le_max_right _ _)
    calc wordMass L word * (K * Real.exp _) ≤ coeffBound L (pullRequest b c L R).derivatives *
          (K * Real.exp _) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ ≤ K' * Real.exp _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hK' hexp.le

/-- The uniform bounds of the old family, pulled back along the affine change. -/
def pullUniformBounds (U : UniformPacketBounds A E) :
    UniformPacketBounds (pullControlled b c L A) (fun i => pullEvaluation b c L (E i)) :=
  have hH : ∀ i u, (withLogFloor U.threshold (logFloor A)).Ready (A.test i).path u →
      U.threshold.Ready (A.test i).path u := fun _ _ h => (withLogFloor_ready h).1
  have hK := U.constant_positive
  have hlog := add_log_le_pulledConstant L (pullRequest b c L R).derivatives hK
  { constant := pulledConstant L (pullRequest b c L R).derivatives U.constant
    constant_positive := pulledConstant_positive L _ hK
    threshold := withLogFloor U.threshold (logFloor A)
    threshold_expressions :=
      withLogFloor_expressions U.threshold_expressions A.logarithm_comparisons
    coverage := fun i z hz => U.coverage i z ⟨hz.1, hH i _ hz.2⟩
    comparisons_diverge := fun i e he =>
      floor_comparisons_diverge A U.comparisons_diverge i e he
    raw_growth := by
      intro i sign j α word hw z hz
      exact logPlusNorm_expand_absorb L _ word z hK (one_le_scale_of_floor A i hz.1.1 hz.1.2.2)
        (enteringExceptional_nonneg _ j) (max_wordMass_le L hw) hlog fun σ hσ =>
          U.raw_growth i sign j α _ (mem_derivatives_of_pull b c L hw hσ) z
            ⟨⟨hz.1.1, hz.1.2.1, hH i _ hz.1.2.2⟩, hz.2⟩
    side_growth := by
      intro i sign j α word hw z hz hd
      exact logPlusNorm_expand_absorb_zero L _ word z hK
        (one_le_scale_of_floor A i (BandRoom.fringe_subset_belowSide _ hz.1) hz.2.2)
        (max_wordMass_le L hw) hlog fun σ hσ =>
          U.side_growth i sign j α _ (mem_derivatives_of_pull b c L hw hσ) z
            ⟨hz.1, hz.2.1, hH i _ hz.2.2⟩ hd
    background_raw_growth := by
      intro i sign j α l hl word hw z hz hready hd
      exact logPlusNorm_expand_absorb L _ word z hK (one_le_scale_of_floor A i hz hready.2)
        (enteringExceptional_nonneg _ j) (max_wordMass_le L hw) hlog fun σ hσ =>
          U.background_raw_growth i sign j α l hl _ (mem_derivatives_of_pull b c L hw hσ) z hz
            ⟨hready.1, hH i _ hready.2⟩ hd
    background_raw_side := by
      intro i sign j α l hl word hw z hz hready hd
      exact logPlusNorm_expand_absorb_zero L _ word z hK
        (one_le_scale_of_floor A i (BandRoom.fringe_subset_belowSide _ hz) hready.2)
        (max_wordMass_le L hw) hlog fun σ hσ =>
          U.background_raw_side i sign j α l hl _ (mem_derivatives_of_pull b c L hw hσ) z hz
            ⟨hready.1, hH i _ hready.2⟩ hd
    background_jets := by
      obtain ⟨K₀, hK₀⟩ := U.background_jets
      refine ⟨coeffBound L (pullRequest b c L R).derivatives * max K₀ 0, ?_⟩
      intro i sign j l word hw z hz hready
      change ‖expandJet L ((E i).background sign j l).jet word z‖ ≤ _
      refine (norm_expandJet_le L _ word z (B := max K₀ 0) fun σ hσ =>
        (hK₀ i sign j l _ (mem_derivatives_of_pull b c L hw hσ) z hz (hH i _ hready)).trans
          (le_max_left _ _)).trans ?_
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (max_wordMass_le L hw))
        (le_max_right _ _)
    safe_columns := by
      intro i a ha hready
      obtain ⟨u, hu, hS⟩ := U.safe_columns i a ha fun v hv => hH i v (hready v hv)
      refine ⟨u, hu, ⟨?_, ?_, ?_, ?_⟩⟩
      · intro sign j α word hw z hz hzu hr hdemand
        exact logPlusNorm_expand_absorb_zero L _ word z hK (one_le_scale_of_floor A i hz hr.2)
          (max_wordMass_le L hw) hlog fun σ hσ =>
            hS.growth sign j α _ (mem_derivatives_of_pull b c L hw hσ) z hz hzu ⟨hr.1, hH i _ hr.2⟩ hdemand
      · intro sign j h α hexc word hw z hc hd hr hdemand hwin
        exact logPlusNorm_expand_absorb_zero L _ word z hK
          (one_le_scale_of_floor A i (entering_belowSide _ h hc hd) hr.2)
          (max_wordMass_le L hw) hlog fun σ hσ =>
            hS.entering sign j h α hexc _ (mem_derivatives_of_pull b c L hw hσ) z hc hd
              ⟨hr.1, hH i _ hr.2⟩ hdemand hwin
      · intro sign j α l hl word hw z hz hzu hr hdemand
        exact logPlusNorm_expand_absorb_zero L _ word z hK (one_le_scale_of_floor A i hz hr.2)
          (max_wordMass_le L hw) hlog fun σ hσ =>
            hS.background_growth sign j α l hl _ (mem_derivatives_of_pull b c L hw hσ) z hz hzu
              ⟨hr.1, hH i _ hr.2⟩ hdemand
      · intro sign j h α l hl hexc word hw z hc hd hr hdemand hwin
        exact logPlusNorm_expand_absorb_zero L _ word z hK
          (one_le_scale_of_floor A i (entering_belowSide _ h hc hd) hr.2)
          (max_wordMass_le L hw) hlog fun σ hσ =>
            hS.background_entering sign j h α l hl hexc _ (mem_derivatives_of_pull b c L hw hσ)
              z hc hd ⟨hr.1, hH i _ hr.2⟩ hdemand hwin
    transition := fun t ht =>
      pullTransition b c L (U.transition t ht) hK hH (mul_le_pulledConstant L _ U.constant)
    joinPrecision := U.joinPrecision
    joinPrecision_positive := U.joinPrecision_positive
    fringePrecision := U.fringePrecision
    fringePrecision_positive := U.fringePrecision_positive
    background_join := by
      intro i sign j h l z hz hr
      change ‖expandJet L _ [] z - expandJet L _ [] z‖ ≤ _
      simp only [expandJet_nil]
      exact (U.background_join i sign j h l z hz (hH i _ hr)).trans
        (mul_le_mul_of_nonneg_right (le_pulledConstant L _ hK) (Real.exp_pos _).le)
    background_fringe := by
      intro i sign j h l z hz hr
      change ‖expandJet L _ [] z - expandJet L _ [] z‖ ≤ _
      simp only [expandJet_nil]
      exact (U.background_fringe i sign j h l z hz (hH i _ hr)).trans
        (mul_le_mul_of_nonneg_right (le_pulledConstant L _ hK) (Real.exp_pos _).le)
    sourceCount := (∑ w ∈ (pullRequest b c L R).derivatives,
      Fintype.card (Option (Fin (n + k)) × (Fin w.length → Slot))) * U.sourceCount
    sourcePrecision := U.sourcePrecision
    sourcePrecision_positive := U.sourcePrecision_positive
    sources := fun i sign j a ha word hw d =>
      strengthenDecomposition (hH i)
        (pullDecomposition b c L
          (fun p => U.sources i sign j (oldAtom b c L a) (requestedSourceObject_old b c L ha)
            (List.ofFn p.1.2) (mem_derivatives_of_pull b c L hw (defectCoeff_ne_zero L p.2))
            (dirOf p.1.1))
          (requestedSourceObject_old b c L ha)
          (by
            obtain ⟨v, hv⟩ := expandSet_nonempty L word
            exact (U.sources i sign j (oldAtom b c L a) (requestedSourceObject_old b c L ha) v
              (((mem_pullWords L).mp hw).2 hv) .path).atom_domain))
    source_count := by
      intro i sign j a ha word hw d
      change Fintype.card (Σ p : DefectIndex L d word, Fin _) ≤ _
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      refine (Finset.sum_le_sum fun p _ => U.source_count i sign j _ _ _ _ _).trans ?_
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      refine Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans ?_)
      exact Finset.single_le_sum (f := fun w : List Slot =>
        Fintype.card (Option (Fin (n + k)) × (Fin w.length → Slot)))
        (fun _ _ => Nat.zero_le _) hw
    source_precision := by
      intro i sign j a ha word hw d q
      exact U.source_precision i sign j _ _ _ _ _ _
    source_prefactor := by
      intro i sign j a ha word hw d q
      refine (mul_le_mul (abs_defectCoeff_le L hw d _) (U.source_prefactor i sign j _ _ _ _ _ _)
        (PacketSource.prefactor_positive _).le
        (by linarith [one_le_coeffBound L (pullRequest b c L R).derivatives])).trans ?_
      exact mul_le_pulledConstant L _ U.constant
    source_cost_lower := by
      intro i sign j a ha word hw d q
      exact U.source_cost_lower i sign j _ _ _ _ _ _ }

end Hilbert16.OrdinaryPacketPackages
