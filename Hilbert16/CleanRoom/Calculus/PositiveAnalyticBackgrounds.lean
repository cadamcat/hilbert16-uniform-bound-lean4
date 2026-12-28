import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.UniformBoundsStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLosses
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
/-! # The backgrounds of the analytic output are those of the frame

The output's backgrounds, logarithms and background raws are the frame's, and a cutoff rule of
the frame is a cutoff rule of the output. A formula of the frame without raws is a formula of the
output with the same atoms' evaluations, so the frame's formula evaluations, background
transitions, normalizations and supported sources of its non-raw atoms are those of the output.
Sources and decompositions also pass to a stronger threshold.
Source: `03-separation.tex:132–147,174–205`, `04-calculus.tex:95–109,141–158`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## Stronger thresholds -/

section Threshold

variable {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq} {C' : PacketCore Tag F n b}
  {E' : PacketEvaluation C' T} {sign : Bool} {j : Fin m} {H₀ H₁ : RateThreshold m}

/-- A supported source at a threshold is one at every stronger threshold. -/
def sourceStrengthen (hReady : ∀ u, H₁.Ready T.path u → H₀.Ready T.path u)
    (src : PacketSource E' sign j H₀) : PacketSource E' sign j H₁ where
  mechanism := src.mechanism
  value := src.value
  support := src.support
  cost := src.cost
  costLower := src.costLower
  costLower_positive := src.costLower_positive
  cost_comparison := fun z hz hr hv => src.cost_comparison z hz (hReady _ hr) hv
  cost_positive := fun z hz hr hv => src.cost_positive z hz (hReady _ hr) hv
  prefactor := src.prefactor
  prefactor_positive := src.prefactor_positive
  precision := src.precision
  precision_positive := src.precision_positive
  estimate := fun z hz hr => src.estimate z hz (hReady _ hr)

theorem sourceRegion_strengthen (hReady : ∀ u, H₁.Ready T.path u → H₀.Ready T.path u)
    (a : PacketAtom C') : T.sourceRegion H₁ sign j a ⊆ T.sourceRegion H₀ sign j a :=
  fun _ hz => ⟨⟨hz.1.1, hz.1.2.1, hReady _ hz.1.2.2⟩, hz.2⟩

/-- A source decomposition at a threshold is one at every stronger threshold. -/
def decompositionStrengthen (hReady : ∀ u, H₁.Ready T.path u → H₀.Ready T.path u)
    {a : PacketAtom C'} {word : List (ComplexDerivativeSlot (n + k))}
    {dir : DefectDirection (n + k)} (D : SourceDecomposition E' sign j a word dir H₀) :
    SourceDecomposition E' sign j a word dir H₁ where
  count := D.count
  source := fun q => sourceStrengthen hReady (D.source q)
  atom_domain := (sourceRegion_strengthen hReady a).trans D.atom_domain
  exact_sum := fun z hz => D.exact_sum z (sourceRegion_strengthen hReady a hz)
  root_count := D.root_count

end Threshold

/-! ## Frame atoms and formulas -/

section Formulas

variable (H : RegularOperation A B) (rm : Room A H.domain)

/-- An atom that is not a raw label. -/
def IsRaw {C' : PacketCore Tag F n b} : PacketAtom C' → Prop
  | .raw _ _ => True
  | _ => False

/-- A frame atom as an atom of the output; a frame cutoff rule is an output cutoff rule. -/
def frameAtom : PacketAtom C → PacketAtom (core H rm)
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign l l' => .background sign l l'
  | .logarithm sign l l' => .logarithm sign l l'
  | .cutoff c => .cutoff (show (core H rm).Cutoff from Sum.inl c)

/-- A cutoff rule of the output read back in the frame, where it is one. -/
def frameCutoffUnmap (c : (core H rm).Cutoff) : PacketAtom C :=
  Sum.elim (fun c => .cutoff c) (fun _ => .raw true (PacketLabel.root m))
    (show C.Cutoff ⊕ (Σ e : Fin s, (A.core e).Cutoff) from c)

/-- An output atom read back in the frame. -/
def frameUnmap : PacketAtom (core H rm) → PacketAtom C
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign l l' => .background sign l l'
  | .logarithm sign l l' => .logarithm sign l l'
  | .cutoff c => frameCutoffUnmap H rm c

theorem frameUnmap_frameAtom (a : PacketAtom C) : frameUnmap H rm (frameAtom H rm a) = a := by
  cases a <;> rfl

/-- A frame formula as an output formula. -/
def frameFormula : Blueprint.PacketFormula C → Blueprint.PacketFormula (core H rm)
  | .constant c => .constant c
  | .coordinate a => .coordinate a
  | .atom a => .atom (frameAtom H rm a)
  | .add f g => .add (frameFormula f) (frameFormula g)
  | .mul f g => .mul (frameFormula f) (frameFormula g)
  | .inv f => .inv (frameFormula f)
  | .exp f => .exp (frameFormula f)
  | .differentiate a f => .differentiate a (frameFormula f)

theorem frameFormula_atoms (f : Blueprint.PacketFormula C) :
    (frameFormula H rm f).atoms = f.atoms.map (frameAtom H rm) := by
  induction f <;> simp [frameFormula, Blueprint.PacketFormula.atoms, *]

theorem frameFormula_eval (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (f : Blueprint.PacketFormula C) :
    (frameFormula H rm f).eval (fun a x => v (frameUnmap H rm a) x) = f.eval v := by
  induction f <;> simp [frameFormula, Blueprint.PacketFormula.eval, frameUnmap_frameAtom, *]

theorem frameFormula_regular (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (f : Blueprint.PacketFormula C) :
    (frameFormula H rm f).RegularAt (fun a x => v (frameUnmap H rm a) x) = f.RegularAt v := by
  induction f <;>
    simp [frameFormula, Blueprint.PacketFormula.RegularAt, frameFormula_eval, *]

theorem frameFormula_sum (fs : List (Blueprint.PacketFormula C)) :
    frameFormula H rm (Blueprint.PacketFormula.sum fs) = Blueprint.PacketFormula.sum (fs.map (frameFormula H rm)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change Blueprint.PacketFormula.add (frameFormula H rm f) (frameFormula H rm (Blueprint.PacketFormula.sum fs)) = _
    rw [ih]
    rfl

theorem atoms_sum' {C' : PacketCore Tag F n b} (fs : List (Blueprint.PacketFormula C')) :
    (Blueprint.PacketFormula.sum fs).atoms = fs.flatMap Blueprint.PacketFormula.atoms := by
  induction fs with
  | nil => simp [Blueprint.PacketFormula.sum, Blueprint.PacketFormula.atoms]
  | cons f fs ih =>
    change (Blueprint.PacketFormula.add f (Blueprint.PacketFormula.sum fs)).atoms =
      f.atoms ++ fs.flatMap Blueprint.PacketFormula.atoms
    simp [Blueprint.PacketFormula.atoms, ih]

theorem frameFormula_normalization (sign : Bool) (l : Fin m) (ν : Space m) :
    frameFormula H rm (Blueprint.PacketFormula.normalization (C := C) sign l ν) =
      Blueprint.PacketFormula.normalization (C := core H rm) sign l ν := by
  simp only [Blueprint.PacketFormula.normalization]
  change Blueprint.PacketFormula.exp (frameFormula H rm (Blueprint.PacketFormula.sum _)) = _
  rw [frameFormula_sum, List.map_ofFn]
  rfl

theorem frameFormula_backgroundTransition (node : Fin m) (sign : Bool) (l : Fin m)
    (terms : List ℝ) :
    frameFormula H rm (Blueprint.PacketFormula.backgroundTransition (C := C) node sign l terms) =
      Blueprint.PacketFormula.backgroundTransition (C := core H rm) node sign l terms := by
  simp only [Blueprint.PacketFormula.backgroundTransition, Blueprint.PacketFormula.sub, Blueprint.PacketFormula.neg]
  change Blueprint.PacketFormula.add _ (Blueprint.PacketFormula.mul _ (frameFormula H rm (Blueprint.PacketFormula.sum _))) = _
  rw [frameFormula_sum, List.map_map]
  rfl

theorem frameFormula_backgroundLabelTransition (node : Fin m) (sign : Bool) (l : Fin m)
    (α : Space l.val) (terms : List ℝ) :
    frameFormula H rm (Blueprint.PacketFormula.backgroundLabelTransition (C := C) node sign l α terms) =
      Blueprint.PacketFormula.backgroundLabelTransition (C := core H rm) node sign l α terms := by
  simp only [Blueprint.PacketFormula.backgroundLabelTransition, Blueprint.PacketFormula.sub, Blueprint.PacketFormula.neg]
  change Blueprint.PacketFormula.add _ (Blueprint.PacketFormula.mul _ (frameFormula H rm (Blueprint.PacketFormula.sum _))) = _
  rw [frameFormula_sum, List.map_map]
  rfl

/-- A frame source mechanism as an output mechanism. -/
def frameMechanism {j : Fin m} : SourceMechanism C j → SourceMechanism (core H rm) j
  | .cutoff c r hr hd hl cos hc =>
      .cutoff (show (core H rm).Cutoff from Sum.inl c) r hr hd hl cos hc
  | .join i h => .join i h

theorem frameMechanism_joinIndex {j : Fin m} (μ : SourceMechanism C j) :
    (frameMechanism H rm μ).joinIndex = μ.joinIndex := by
  cases μ <;> rfl

theorem frameMechanism_baseline {Rq : PacketRequest m n k b} (T : PacketTest F n b Rq)
    (sign : Bool) {j : Fin m} (μ : SourceMechanism C j) :
    (frameMechanism H rm μ).baseline sign T = μ.baseline sign T := by
  cases μ with
  | cutoff c r hr hd hl cos hc => cases cos <;> rfl
  | join i h => rfl

theorem frameMechanism_eq_cutoff {j : Fin m} {μ : SourceMechanism C j}
    {c' : (core H rm).Cutoff} {node : Fin m} {hr : node < j}
    {hd : node ∉ Set.range F.freeNode} {hl : ∀ l, l < j → F.coefficient node l = 0}
    {cos : Option (Fin m)} {hc : ∀ l, cos = some l → j ≤ l}
    (h : frameMechanism H rm μ = .cutoff c' node hr hd hl cos hc) :
    ∃ c : C.Cutoff, c' = (show (core H rm).Cutoff from Sum.inl c) ∧
      μ = .cutoff c node hr hd hl cos hc := by
  cases μ with
  | cutoff c node' hr' hd' hl' cos' hc' =>
    change SourceMechanism.cutoff _ node' hr' hd' hl' cos' hc' = _ at h
    cases h
    exact ⟨c, rfl, rfl⟩
  | join i hi => simp [frameMechanism] at h

end Formulas

/-! ## Transport to the output on one test -/

section Transport

variable (H : RegularOperation A B) (rm : Room A H.domain) {Rq : PacketRequest m n k b}
  (T : PacketTest F n b Rq) (E : PacketEvaluation C T)
  (members : ∀ i, PacketEvaluation (A.core i) T) (window : RateThreshold m)
  (ready : ∀ᶠ u in atTop, window.Ready T.path u)
  (covers : ∀ sign α z, T.InWindow window z.re → T.MainDemandAt Rq sign α z →
    z ∈ outputDomain H T E members sign α)

theorem frameMechanism_region (sign : Bool) {j : Fin m} (μ : SourceMechanism C j) :
    (frameMechanism H rm μ).region (evaluation H rm T E members window ready covers) sign =
      μ.region E sign := by
  cases μ <;> rfl

theorem frameAtom_domain (a : PacketAtom C) (ha : ¬ IsRaw a) :
    (frameAtom H rm a).domain (evaluation H rm T E members window ready covers) =
      a.domain E := by
  cases a <;> first | exact (ha trivial).elim | rfl

theorem frameAtom_defect (a : PacketAtom C) (ha : ¬ IsRaw a)
    (word : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k)) :
    liftedDefect ((frameAtom H rm a).evaluation (evaluation H rm T E members window ready covers))
      word dir = liftedDefect (a.evaluation E) word dir := by
  cases a <;> first | exact (ha trivial).elim | rfl

theorem frameAtom_sourceRegion (a : PacketAtom C) (ha : ¬ IsRaw a) (Hth : RateThreshold m)
    (sign : Bool) (j : Fin m) :
    T.sourceRegion Hth sign j (frameAtom H rm a) = T.sourceRegion Hth sign j a := by
  cases a <;> first | exact (ha trivial).elim | rfl

/-- A frame source as an output source, at a stronger threshold. -/
def frameSource {sign : Bool} {j : Fin m} {H₀ H₁ : RateThreshold m}
    (hReady : ∀ u, H₁.Ready T.path u → H₀.Ready T.path u) (src : PacketSource E sign j H₀) :
    PacketSource (evaluation H rm T E members window ready covers) sign j H₁ where
  mechanism := frameMechanism H rm src.mechanism
  value := src.value
  support := by
    rw [frameMechanism_region]
    exact src.support
  cost := src.cost
  costLower := src.costLower
  costLower_positive := src.costLower_positive
  cost_comparison := fun z hz hr hv => by
    rw [frameMechanism_baseline]
    exact src.cost_comparison z hz (hReady _ hr) hv
  cost_positive := fun z hz hr hv => src.cost_positive z hz (hReady _ hr) hv
  prefactor := src.prefactor
  prefactor_positive := src.prefactor_positive
  precision := src.precision
  precision_positive := src.precision_positive
  estimate := fun z hz hr => src.estimate z hz (hReady _ hr)

/-- A source decomposition of a frame atom other than a raw is one of the output atom. -/
def frameDecomposition {sign : Bool} {j : Fin m} {H₀ H₁ : RateThreshold m}
    (hReady : ∀ u, H₁.Ready T.path u → H₀.Ready T.path u) {a : PacketAtom C} (ha : ¬ IsRaw a)
    {word : List (ComplexDerivativeSlot (n + k))} {dir : DefectDirection (n + k)}
    (D : SourceDecomposition E sign j a word dir H₀) :
    SourceDecomposition (evaluation H rm T E members window ready covers) sign j
      (frameAtom H rm a) word dir H₁ where
  count := D.count
  source := fun q => frameSource H rm T E members window ready covers hReady (D.source q)
  atom_domain := by
    rw [frameAtom_domain H rm T E members window ready covers a ha,
      frameAtom_sourceRegion H rm T a ha]
    exact (sourceRegion_strengthen hReady a).trans D.atom_domain
  exact_sum := fun z hz => by
    rw [frameAtom_defect H rm T E members window ready covers a ha word dir]
    rw [frameAtom_sourceRegion H rm T a ha] at hz
    exact D.exact_sum z (sourceRegion_strengthen hReady a hz)
  root_count := D.root_count

/-- A formula evaluation of a frame formula without raws is one of the output formula. -/
def frameFormulaEvaluation {f : Blueprint.PacketFormula C} {D : Set ℂ} (V : FormulaEvaluation E f D)
    (hf : ∀ a, a ∈ f.atoms → ¬ IsRaw a) :
    FormulaEvaluation (evaluation H rm T E members window ready covers)
      (frameFormula H rm f) D := by
  refine ⟨?_, V.jet, ?_⟩
  · intro a ha
    rw [frameFormula_atoms] at ha
    rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
    rw [frameAtom_domain H rm T E members window ready covers a₀ (hf a₀ ha₀)]
    exact V.atom_domains a₀ ha₀
  · intro z hz
    obtain ⟨W, v, hW, hzin, hreps, hregular, hjet⟩ := V.local_formula z hz
    refine ⟨W, fun a x => v (frameUnmap H rm a) x, hW, hzin, ?_, ?_, ?_⟩
    · intro a ha
      rw [frameFormula_atoms] at ha
      rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
      cases a₀ with
      | raw sign α => exact (hf _ ha₀ trivial).elim
      | backgroundRaw node sign α => exact hreps (.backgroundRaw node sign α) ha₀
      | background sign l l' => exact hreps (.background sign l l') ha₀
      | logarithm sign l l' => exact hreps (.logarithm sign l l') ha₀
      | cutoff c => exact hreps (.cutoff c) ha₀
    · intro x hx
      rw [frameFormula_regular]
      exact hregular x hx
    · intro w
      rw [frameFormula_eval]
      exact hjet w

theorem frameFormulaEvaluation_jet {f : Blueprint.PacketFormula C} {D : Set ℂ}
    (V : FormulaEvaluation E f D) (hf : ∀ a, a ∈ f.atoms → ¬ IsRaw a) :
    (frameFormulaEvaluation H rm T E members window ready covers V hf).jet = V.jet := rfl

/-- A normalization of the frame is one of the output. -/
def frameNormalization {sign : Bool} {l : Fin m} {ν : Space m} {D : Set ℂ}
    (V : FormulaEvaluation E (Blueprint.PacketFormula.normalization sign l ν) D) :
    FormulaEvaluation (evaluation H rm T E members window ready covers)
      (Blueprint.PacketFormula.normalization sign l ν) D :=
  have hf : ∀ a, a ∈ (Blueprint.PacketFormula.normalization (C := C) sign l ν).atoms →
      ¬ IsRaw a := by
    intro a ha
    cases a <;> simp [IsRaw, Blueprint.PacketFormula.normalization,
      Blueprint.PacketFormula.atoms, atoms_sum'] at ha ⊢
  { atom_domains := by
      have h := (frameFormulaEvaluation H rm T E members window ready covers V hf).atom_domains
      rwa [frameFormula_normalization] at h
    jet := V.jet
    local_formula := by
      have h := (frameFormulaEvaluation H rm T E members window ready covers V hf).local_formula
      rw [frameFormulaEvaluation_jet] at h
      rwa [frameFormula_normalization] at h }

end Transport

/-! ## Background transitions on a family -/

section Family

variable (H : RegularOperation A B) (rm : Room A H.domain) {Rq : PacketRequest m n k b}
  {ι : Type} (fam : ControlledPacketTests F b Rq ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (members : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready (fam.test i).path u)
  (covers : ∀ i sign α z, (fam.test i).InWindow (window i) z.re →
    (fam.test i).MainDemandAt Rq sign α z →
    z ∈ outputDomain H (fam.test i) (E i) (members i) sign α)

/-- The output evaluations on a family. -/
abbrev familyEvaluation (i : ι) : PacketEvaluation (core H rm) (fam.test i) :=
  evaluation H rm (fam.test i) (E i) (members i) (window i) (ready i) (covers i)

/-- A background transition of the frame is one of the output, at a stronger threshold and a
larger constant. -/
def frameBackgroundTransition {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ}
    {H₀ H₁ : RateThreshold m} {K₀ K₁ : ℝ}
    (hReady : ∀ i u, H₁.Ready (fam.test i).path u → H₀.Ready (fam.test i).path u)
    (hK : K₀ ≤ K₁) (U : UniformBackgroundTransition fam E l sign j M H₀ K₀) :
    UniformBackgroundTransition fam (familyEvaluation H rm fam E members window ready covers)
      l sign j M H₁ K₁ := by
  have sub (i : ι) : (fam.test i).admittedRegion H₁ sign j .fringe ⊆
      (fam.test i).admittedRegion H₀ sign j .fringe :=
    fun _ hz => ⟨hz.1, hz.2.1, hReady i _ hz.2.2⟩
  have hf : ∀ a, a ∈ (Blueprint.PacketFormula.backgroundTransition (C := C) l sign j
      U.truncation.terms.toList).atoms → ¬ IsRaw a := by
    intro a ha
    cases a <;> simp [IsRaw, Blueprint.PacketFormula.backgroundTransition, Blueprint.PacketFormula.atoms,
      Blueprint.PacketFormula.sub, Blueprint.PacketFormula.neg, atoms_sum'] at ha ⊢
  refine ⟨U.truncation, U.cutoff_positive, U.truncation_terms, fun i => ?_, ?_, ?_⟩
  · exact
      { atom_domains := by
          have h := (frameFormulaEvaluation H rm (fam.test i) (E i) (members i) (window i)
            (ready i) (covers i) ((U.evaluation i).restrict (sub i)) hf).atom_domains
          rwa [frameFormula_backgroundTransition] at h
        jet := ((U.evaluation i).restrict (sub i)).jet
        local_formula := by
          have h := (frameFormulaEvaluation H rm (fam.test i) (E i) (members i) (window i)
            (ready i) (covers i) ((U.evaluation i).restrict (sub i)) hf).local_formula
          rw [frameFormulaEvaluation_jet] at h
          rwa [frameFormula_backgroundTransition] at h }
  · intro i word hw z hz
    exact (U.estimate i word hw z (sub i hz)).trans
      (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)
  · intro i next word hw z hz
    exact U.zero_child i next word hw z (sub i hz)

/-- A background label transition of the frame is one of the output. -/
def frameBackgroundLabelTransition {l : Fin m} {sign : Bool} {j : Fin m} {α : Space j.val}
    {M : ℝ} {H₀ H₁ : RateThreshold m} {K₀ K₁ : ℝ}
    (hReady : ∀ i u, H₁.Ready (fam.test i).path u → H₀.Ready (fam.test i).path u)
    (hK : K₀ ≤ K₁) (U : UniformBackgroundLabelTransition fam E l sign j α M H₀ K₀) :
    UniformBackgroundLabelTransition fam (familyEvaluation H rm fam E members window ready covers)
      l sign j α M H₁ K₁ := by
  have sub (i : ι) : (fam.test i).admittedRegion H₁ sign j .fringe ⊆
      (fam.test i).admittedRegion H₀ sign j .fringe :=
    fun _ hz => ⟨hz.1, hz.2.1, hReady i _ hz.2.2⟩
  have hf : ∀ a, a ∈ (Blueprint.PacketFormula.backgroundLabelTransition (C := C) l sign j α
      U.truncation.terms.toList).atoms → ¬ IsRaw a := by
    intro a ha
    cases a <;> simp [IsRaw, Blueprint.PacketFormula.backgroundLabelTransition, Blueprint.PacketFormula.atoms,
      Blueprint.PacketFormula.sub, Blueprint.PacketFormula.neg, atoms_sum'] at ha ⊢
  refine ⟨U.truncation, U.truncation_terms, fun i => ?_, ?_⟩
  · exact
      { atom_domains := by
          have h := (frameFormulaEvaluation H rm (fam.test i) (E i) (members i) (window i)
            (ready i) (covers i) ((U.evaluation i).restrict (sub i)) hf).atom_domains
          rwa [frameFormula_backgroundLabelTransition] at h
        jet := ((U.evaluation i).restrict (sub i)).jet
        local_formula := by
          have h := (frameFormulaEvaluation H rm (fam.test i) (E i) (members i) (window i)
            (ready i) (covers i) ((U.evaluation i).restrict (sub i)) hf).local_formula
          rw [frameFormulaEvaluation_jet] at h
          rwa [frameFormula_backgroundLabelTransition] at h }
  · intro i word hw z hz
    exact (U.estimate i word hw z (sub i hz)).trans
      (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)

end Family

#print axioms decompositionStrengthen
#print axioms frameDecomposition
#print axioms frameFormulaEvaluation
#print axioms frameNormalization
#print axioms frameBackgroundTransition
#print axioms frameBackgroundLabelTransition

end Hilbert16.CleanRoom.PositiveAnalytic
