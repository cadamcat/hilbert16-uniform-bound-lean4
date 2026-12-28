import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RealLiftFormulaDomains
import Hilbert16.Blueprint.Pending.RealLiftFormulaLocal
import Hilbert16.Blueprint.RealLiftAvailabilityCopies
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftDifferentiatedCopies
import Hilbert16.Blueprint.RealLiftFiniteBoundsCopies
import Hilbert16.Blueprint.RealLiftGrowthCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.RealLiftSourceCopies
import Hilbert16.Blueprint.Systems
/-! # Selected affine-subspace production under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

section SubspaceReselectCopies

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem reselect_sum (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (fs : List (PacketFormula C)) :
    (PacketFormula.sum fs).reselectRealLift C L hL =
      PacketFormula.sum (fs.map (PacketFormula.reselectRealLift C L hL)) := by
  induction fs with
  | nil => unfold PacketFormula.sum; rfl
  | cons f fs ih =>
    unfold PacketFormula.sum at ih ⊢
    simp only [List.foldr_cons, List.map_cons, PacketFormula.reselectRealLift]
    exact congrArg (PacketFormula.add (f.reselectRealLift C L hL)) ih

private theorem reselect_ofFn (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {ν : ℕ} (g : Fin ν → PacketFormula C) :
    (PacketFormula.sum (List.ofFn g)).reselectRealLift C L hL =
      PacketFormula.sum (List.ofFn fun i => (g i).reselectRealLift C L hL) := by
  rw [reselect_sum, List.map_ofFn]
  exact congrArg PacketFormula.sum (congrArg List.ofFn (funext fun i => rfl))

private theorem reselect_mapped_sum (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (terms : List ℝ) (φ : ℝ → PacketFormula C) :
    (PacketFormula.sum (terms.map φ)).reselectRealLift C L hL =
      PacketFormula.sum (terms.map fun a => (φ a).reselectRealLift C L hL) := by
  rw [reselect_sum, List.map_map]
  exact congrArg PacketFormula.sum
    (congrArg (fun ψ => List.map ψ terms) (funext fun a => rfl))

private theorem reselect_sub (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (f g : PacketFormula C) :
    (f.sub g).reselectRealLift C L hL =
      (f.reselectRealLift C L hL).sub (g.reselectRealLift C L hL) := by
  unfold PacketFormula.sub PacketFormula.neg
  rfl

private theorem reselect_exp (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (f : PacketFormula C) :
    (PacketFormula.exp f).reselectRealLift C L hL =
      PacketFormula.exp (f.reselectRealLift C L hL) := rfl

/-- The four named formulas commute with reading them in the reselected core. -/
private theorem packetFormula_reselect_named_copy (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain) :
    (∀ sign j ν,
      (PacketFormula.normalization (C := C) sign j ν).reselectRealLift C L hL =
        PacketFormula.normalization (C := C.reselectRealLift L hL) sign j ν) ∧
    (∀ sign j α terms,
      (PacketFormula.transition (C := C) sign j α terms).reselectRealLift C L hL =
        PacketFormula.transition (C := C.reselectRealLift L hL) sign j α terms) ∧
    (∀ l sign j terms,
      (PacketFormula.backgroundTransition (C := C) l sign j terms).reselectRealLift C L hL =
        PacketFormula.backgroundTransition (C := C.reselectRealLift L hL) l sign j terms) ∧
    (∀ l sign j α terms,
      (PacketFormula.backgroundLabelTransition (C := C) l sign j α terms).reselectRealLift C L hL =
        PacketFormula.backgroundLabelTransition (C := C.reselectRealLift L hL)
          l sign j α terms) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign j ν
    unfold PacketFormula.normalization
    rw [reselect_exp, reselect_ofFn]
    rfl
  · intro sign j α terms
    unfold PacketFormula.transition
    rw [reselect_sub, reselect_mapped_sum]
    rfl
  · intro l sign j terms
    unfold PacketFormula.backgroundTransition
    rw [reselect_sub, reselect_mapped_sum]
    rfl
  · intro l sign j α terms
    unfold PacketFormula.backgroundLabelTransition
    rw [reselect_sub, reselect_mapped_sum]
    rfl

private theorem packetFormula_reselect_atoms (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (f : PacketFormula C) :
    (f.reselectRealLift C L hL).atoms =
      f.atoms.map (PacketAtom.reselectRealLift C L hL) := by
  induction f with
  | constant _ => rfl
  | coordinate _ => rfl
  | atom _ => rfl
  | add f g ihf ihg =>
    simp [PacketFormula.atoms, PacketFormula.reselectRealLift, ihf, ihg, List.map_append]
  | mul f g ihf ihg =>
    simp [PacketFormula.atoms, PacketFormula.reselectRealLift, ihf, ihg, List.map_append]
  | inv f ih => simp [PacketFormula.atoms, PacketFormula.reselectRealLift, ih]
  | exp f ih => simp [PacketFormula.atoms, PacketFormula.reselectRealLift, ih]
  | differentiate _ f ih => simp [PacketFormula.atoms, PacketFormula.reselectRealLift, ih]

private theorem packetFormula_reselect_eval (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (f : PacketFormula C) :
    (f.reselectRealLift C L hL).eval (fun a => v (a.toOriginalRealLift C L hL)) = f.eval v := by
  induction f with
  | constant _ => rfl
  | coordinate _ => rfl
  | atom a => cases a <;> rfl
  | add f g ihf ihg =>
    funext x
    simp [PacketFormula.eval, PacketFormula.reselectRealLift, ihf, ihg]
  | mul f g ihf ihg =>
    funext x
    simp [PacketFormula.eval, PacketFormula.reselectRealLift, ihf, ihg]
  | inv f ih =>
    funext x
    simp [PacketFormula.eval, PacketFormula.reselectRealLift, ih]
  | exp f ih =>
    funext x
    simp [PacketFormula.eval, PacketFormula.reselectRealLift, ih]
  | differentiate slot f ih =>
    have hR : PacketFormula.eval v (PacketFormula.differentiate slot f) =
        complexIndependentJet [slot] (PacketFormula.eval v f) := rfl
    rw [hR]
    rw [show (PacketFormula.differentiate slot f).reselectRealLift C L hL =
      PacketFormula.differentiate slot (f.reselectRealLift C L hL) from rfl]
    rw [show (PacketFormula.differentiate slot (f.reselectRealLift C L hL)).eval
          (fun a => v (a.toOriginalRealLift C L hL)) =
        complexIndependentJet [slot]
          ((f.reselectRealLift C L hL).eval (fun a => v (a.toOriginalRealLift C L hL))) from rfl]
    rw [ih]

private theorem packetFormula_reselect_regular (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (f : PacketFormula C)
    (x : ComplexSpace (n + k)) :
    (f.reselectRealLift C L hL).RegularAt (fun a => v (a.toOriginalRealLift C L hL)) x ↔
      f.RegularAt v x := by
  induction f with
  | constant _ => simp [PacketFormula.RegularAt, PacketFormula.reselectRealLift]
  | coordinate _ => simp [PacketFormula.RegularAt, PacketFormula.reselectRealLift]
  | atom _ => simp [PacketFormula.RegularAt, PacketFormula.reselectRealLift]
  | add f g ihf ihg =>
    simp [PacketFormula.RegularAt, PacketFormula.reselectRealLift, ihf, ihg]
  | mul f g ihf ihg =>
    simp [PacketFormula.RegularAt, PacketFormula.reselectRealLift, ihf, ihg]
  | inv f ih =>
    simp [PacketFormula.RegularAt, PacketFormula.reselectRealLift, ih, packetFormula_reselect_eval]
  | exp f ih => simp [PacketFormula.RegularAt, PacketFormula.reselectRealLift, ih]
  | differentiate _ f ih => simp [PacketFormula.RegularAt, PacketFormula.reselectRealLift, ih]

private theorem formulaEvaluation_atom_domains_copy (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (f : PacketFormula C) {D : Set ℂ} (V : FormulaEvaluation E f D) :
    ∀ a ∈ (f.reselectRealLift C L hL).atoms, D ⊆ a.domain (E.reselectRealLift C L hL) := by
  intro a ha
  rw [packetFormula_reselect_atoms] at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hD := V.atom_domains b hb
  cases b <;> exact hD

private theorem atom_rep_of_reselect (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    (b : PacketAtom C) {W : Set (ComplexSpace (n + k))}
    {v : PacketAtom C → ComplexSpace (n + k) → ℂ}
    (hrep : ∃ r : b.function.Representative,
      b.function.tag r = (b.evaluation E).lift ∧ W ⊆ b.function.domain r ∧
        Set.EqOn (v b) (b.function.value r) W) :
    ∃ r : (b.reselectRealLift C L hL).function.Representative,
      (b.reselectRealLift C L hL).function.tag r =
          ((b.reselectRealLift C L hL).evaluation (E.reselectRealLift C L hL)).lift ∧
        W ⊆ (b.reselectRealLift C L hL).function.domain r ∧
        Set.EqOn (fun x => v ((b.reselectRealLift C L hL).toOriginalRealLift C L hL) x)
          ((b.reselectRealLift C L hL).function.value r) W := by
  cases b <;> exact hrep

private theorem formulaEvaluation_local_copy (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (f : PacketFormula C) {D : Set ℂ} (V : FormulaEvaluation E f D) :
    ∀ z ∈ D,
      ∃ (W : Set (ComplexSpace (n + k)))
        (v : PacketAtom (C.reselectRealLift L hL) → ComplexSpace (n + k) → ℂ),
        IsOpen W ∧ T.input z ∈ W ∧
        (∀ a ∈ (f.reselectRealLift C L hL).atoms,
          ∃ r : a.function.Representative,
            a.function.tag r = (a.evaluation (E.reselectRealLift C L hL)).lift ∧
              W ⊆ a.function.domain r ∧ Set.EqOn (v a) (a.function.value r) W) ∧
        (∀ x ∈ W, (f.reselectRealLift C L hL).RegularAt v x) ∧
        ∀ word, V.jet word z = complexIndependentJet word
          ((f.reselectRealLift C L hL).eval v) (T.input z) := by
  intro z hz
  obtain ⟨W, v, hW, hin, hrep, hreg, hjet⟩ := V.local_formula z hz
  refine ⟨W, fun a => v (a.toOriginalRealLift C L hL), hW, hin, ?_, ?_, ?_⟩
  · intro a ha
    rw [packetFormula_reselect_atoms] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact atom_rep_of_reselect C L hL b (hrep b hb)
  · intro x hx
    exact (packetFormula_reselect_regular C L hL v f x).mpr (hreg x hx)
  · intro word
    simpa [packetFormula_reselect_eval] using hjet word

private def formulaEvaluationReselect (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {f : PacketFormula C} {D : Set ℂ}
    (V : FormulaEvaluation E f D) :
    FormulaEvaluation (E.reselectRealLift C L hL) (f.reselectRealLift C L hL) D where
  atom_domains := formulaEvaluation_atom_domains_copy C L hL E f V
  jet := V.jet
  local_formula := formulaEvaluation_local_copy C L hL E f V

private theorem sourceMechanism_indices_copy (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {j : Fin m} (s : SourceMechanism C j) :
    (s.reselectRealLift C L hL).toOriginalRealLift C L hL = s ∧
      (s.reselectRealLift C L hL).joinIndex = s.joinIndex := by
  cases s <;> exact ⟨rfl, rfl⟩

private theorem sourceMechanism_region_copy (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) {j : Fin m} (s : SourceMechanism C j) :
    (s.reselectRealLift C L hL).region (E.reselectRealLift C L hL) sign = s.region E sign ∧
      (s.reselectRealLift C L hL).baseline sign T = s.baseline sign T := by
  cases s with
  | cutoff _ _ _ _ _ cosineNode _ => cases cosineNode <;> exact ⟨rfl, rfl⟩
  | join _ _ => exact ⟨rfl, rfl⟩

private theorem requestedSource_copy (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (R : PacketRequest m n k b) (sign : Bool) (j : Fin m)
    (a : PacketAtom (C.reselectRealLift L hL)) :
    RequestedSourceObject R sign j (a.toOriginalRealLift C L hL) ↔
      RequestedSourceObject R sign j a := by
  cases a with
  | raw s ℓ =>
    simp only [RequestedSourceObject, PacketAtom.toOriginalRealLift]
    constructor
    · rintro (⟨α, h, hmem⟩ | ⟨l, h⟩ | ⟨l, α, h, hbg⟩)
      · cases h; exact Or.inl ⟨α, rfl, hmem⟩
      · cases h
      · cases h
    · rintro (⟨α, h, hmem⟩ | ⟨l, h⟩ | ⟨l, α, h, hbg⟩)
      · cases h; exact Or.inl ⟨α, rfl, hmem⟩
      · cases h
      · cases h
  | backgroundRaw node s ℓ =>
    simp only [RequestedSourceObject, PacketAtom.toOriginalRealLift]
    constructor
    · rintro (⟨α, h, hmem⟩ | ⟨l, h⟩ | ⟨l, α, h, hbg⟩)
      · cases h
      · cases h
      · cases h; exact Or.inr (Or.inr ⟨node, α, rfl, hbg⟩)
    · rintro (⟨α, h, hmem⟩ | ⟨l, h⟩ | ⟨l, α, h, hbg⟩)
      · cases h
      · cases h
      · cases h; exact Or.inr (Or.inr ⟨node, α, rfl, hbg⟩)
  | background s band node =>
    simp only [RequestedSourceObject, PacketAtom.toOriginalRealLift]
    constructor
    · rintro (⟨α, h, hmem⟩ | ⟨l, h⟩ | ⟨l, α, h, hbg⟩)
      · cases h
      · cases h; exact Or.inr (Or.inl ⟨node, rfl⟩)
      · cases h
    · rintro (⟨α, h, hmem⟩ | ⟨l, h⟩ | ⟨l, α, h, hbg⟩)
      · cases h
      · cases h; exact Or.inr (Or.inl ⟨node, rfl⟩)
      · cases h
  | logarithm s band node =>
    simp only [RequestedSourceObject, PacketAtom.toOriginalRealLift]
    constructor
    · rintro (⟨α, h, hmem⟩ | ⟨l, h⟩ | ⟨l, α, h, hbg⟩)
      · cases h
      · cases h
      · cases h
    · rintro (⟨α, h, hmem⟩ | ⟨l, h⟩ | ⟨l, α, h, hbg⟩)
      · cases h
      · cases h
      · cases h
  | cutoff c =>
    simp only [RequestedSourceObject, PacketAtom.toOriginalRealLift]
    constructor
    · rintro (⟨α, h, hmem⟩ | ⟨l, h⟩ | ⟨l, α, h, hbg⟩)
      · cases h
      · cases h
      · cases h
    · rintro (⟨α, h, hmem⟩ | ⟨l, h⟩ | ⟨l, α, h, hbg⟩)
      · cases h
      · cases h
      · cases h

/-- The new real lift does not change the certificates of the source terms.
Formal detail (no source line, bookkeeping). -/
private theorem sourceDecomposition_certificates_copy (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    (a : PacketAtom (C.reselectRealLift L hL))
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m}
    (S : SourceDecomposition E sign j (a.toOriginalRealLift C L hL) word direction H) :
    T.sourceRegion H sign j a ⊆ a.domain (E.reselectRealLift C L hL) ∧
      ∀ z ∈ T.sourceRegion H sign j a,
        liftedDefect (a.evaluation (E.reselectRealLift C L hL)) word direction z =
          ∑ q, (S.source q).value z := by
  cases a <;> exact ⟨S.atom_domain, S.exact_sum⟩

private def packetSourceReselect (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) : PacketSource (E.reselectRealLift C L hL) sign j H where
  mechanism := S.mechanism.reselectRealLift C L hL
  value := S.value
  support := Eq.mp (congrArg (fun U => Function.support S.value ⊆ U)
    (sourceMechanism_region_copy C L hL E sign S.mechanism).1.symm) S.support
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := fun z hz hready hv => Eq.mp
    (congrArg (fun baseline : ℂ → ℝ => S.costLower * baseline z ≤ S.cost z)
      (sourceMechanism_region_copy C L hL E sign S.mechanism).2.symm)
    (S.cost_comparison z hz hready hv)
  cost_positive := S.cost_positive
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := S.estimate

private def sourceDecompositionReselect (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {a : PacketAtom (C.reselectRealLift L hL)}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m}
    (S : SourceDecomposition E sign j (a.toOriginalRealLift C L hL) word direction H) :
    SourceDecomposition (E.reselectRealLift C L hL) sign j a word direction H where
  count := S.count
  source := fun q => packetSourceReselect C L hL (S.source q)
  atom_domain := (sourceDecomposition_certificates_copy C L hL a S).1
  exact_sum := (sourceDecomposition_certificates_copy C L hL a S).2
  root_count := S.root_count

private def uniformTransitionReselect (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {t : TransitionRequest m}
    {H : RateThreshold m} {K : ℝ} (U : UniformTransition A E t H K) :
    UniformTransition A (fun i => (E i).reselectRealLift C L hL) t H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := fun i => (formulaEvaluationReselect C L hL (U.evaluation i)).withFormula
    ((packetFormula_reselect_named_copy C L hL).2.1 t.sign t.band t.prefixValues
      U.truncation.terms.toList)
  estimate := U.estimate

private def uniformBackgroundTransitionReselect (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {l : Fin m} {sign : Bool} {j : Fin m}
    {M : ℝ} {H : RateThreshold m} {K : ℝ} (U : UniformBackgroundTransition A E l sign j M H K) :
    UniformBackgroundTransition A (fun i => (E i).reselectRealLift C L hL) l sign j M H K where
  truncation := U.truncation
  cutoff_positive := U.cutoff_positive
  truncation_terms := U.truncation_terms
  evaluation := fun i => (formulaEvaluationReselect C L hL (U.evaluation i)).withFormula
    ((packetFormula_reselect_named_copy C L hL).2.2.1 l sign j U.truncation.terms.toList)
  estimate := U.estimate
  zero_child := U.zero_child

private def uniformBackgroundLabelTransitionReselect (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {l : Fin m} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundLabelTransition A E l sign j α M H K) :
    UniformBackgroundLabelTransition A (fun i => (E i).reselectRealLift C L hL)
      l sign j α M H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := fun i => (formulaEvaluationReselect C L hL (U.evaluation i)).withFormula
    ((packetFormula_reselect_named_copy C L hL).2.2.2 l sign j α U.truncation.terms.toList)
  estimate := U.estimate

/-- Retain the original estimates when reselecting a lift that agrees on the real domain.
Formal detail (no source line, bookkeeping). -/
private def uniformPacketBoundsReselect (C : PacketCore Tag F n b)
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
  transition := fun t ht => uniformTransitionReselect C L hL (B.transition t ht)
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
    sourceDecompositionReselect C L hL
      (B.sources i sign j (a.toOriginalRealLift C L hL)
        ((requestedSource_copy C L hL R sign j a).mpr ha) word hw direction)
  source_count := fun i sign j a ha word hw direction => B.source_count i sign j
    (a.toOriginalRealLift C L hL)
    ((requestedSource_copy C L hL R sign j a).mpr ha) word hw direction
  source_precision := fun i sign j a ha word hw direction q => B.source_precision i sign j
    (a.toOriginalRealLift C L hL)
    ((requestedSource_copy C L hL R sign j a).mpr ha) word hw direction q
  source_prefactor := fun i sign j a ha word hw direction q => B.source_prefactor i sign j
    (a.toOriginalRealLift C L hL)
    ((requestedSource_copy C L hL R sign j a).mpr ha) word hw direction q
  source_cost_lower := fun i sign j a ha word hw direction q => B.source_cost_lower i sign j
    (a.toOriginalRealLift C L hL)
    ((requestedSource_copy C L hL R sign j a).mpr ha) word hw direction q

private def packetSourceIndexToOriginal (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {B : UniformPacketBounds A E}
    (s : PacketSourceIndex (uniformPacketBoundsReselect C L hL B)) : PacketSourceIndex B where
  member := s.member
  sign := s.sign
  band := s.band
  atom := s.atom.toOriginalRealLift C L hL
  requested := (requestedSource_copy C L hL R s.sign s.band s.atom).mpr s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

private def differentiatedPacketBoundsReselect (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : DifferentiatedPacketBounds A E) :
    DifferentiatedPacketBounds A (fun i => (E i).reselectRealLift C L hL) :=
  DifferentiatedPacketBounds.reselectRealLift C L hL B

end SubspaceReselectCopies

/-- Use the old subspace producer on the inverse-mapped target. Copy its SAME
ordinary scalar profile/control, full ordinary path, family, bounds, angular
controls and continuing histories, with the original request-level constants.
Source: 03-separation.tex:78–112,1211–1287,1335–1374;
04-calculus.tex:34–77,210–241,704–794; 05-elimination.tex:724–727. -/
theorem uniformForwardAnchor_reselect_subspace {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (V : PacketAvailability C plan) (U : UniformForwardAnchorProduction C plan V)
    (p : ℕ) (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets (C.reselectRealLift L hL) (plan R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T (plan R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤ U.rateConstant * (I.family.test q).path.rate i u) ∧
      (∀ Q : PacketRequest m n k b, Q.GrowthExtension R →
        PacketLabelGrowth I.family I.evaluation Q (U.growthBound Q)) ∧
      ∃ history : ℕ → V.History, ∀ q,
        (V.state (history q)).request = (plan R).working ∧
        HEq ((V.state (history q)).family.test ()) (I.family.test q) ∧
        ((V.state (history q)).evaluation ()).lift = (I.evaluation q).lift ∧
        ∀ Q : PacketRequest m n k b, Q.GrowthExtension R →
          PacketLabelGrowth (V.state (history q)).family
            (fun i => ((V.state (history q)).evaluation i).reselectRealLift C L hL) Q
            (U.growthBound Q) := by
  let T0 := T.toOriginalRealLift C L hL
  obtain ⟨I0, ⟨profile⟩, hsub, ⟨bounds⟩, ⟨geom⟩, hthr, hrate, hgrowth, history, hh⟩ :=
    U.subspace_produce p M R T0 fun q => hT q
  -- The inverse target has the same points, so the same family, scalar profile
  -- and histories witness the reselected target. Only evaluations are reread.
  let I : IndependentAnchorTests T (plan R).comparisons := {
    subsequence := I0.subsequence
    strictMono := I0.strictMono
    family := I0.family
    evaluation := fun q => (I0.evaluation q).reselectRealLift C L hL
    comparisons := I0.comparisons
    coverage := I0.coverage
    anchor_input := I0.anchor_input
    anchor_room := I0.anchor_room
    anchor_lift := I0.anchor_lift
    anchors_far := I0.anchors_far
    threshold_clockFree := I0.threshold_clockFree
  }
  refine ⟨I,
    ⟨{ scalar := profile.scalar
       domain := profile.domain
       start := profile.start
       anchor := profile.anchor
       range := profile.range
       values := profile.values
       control := profile.control
       scalar_deriv := profile.scalar_deriv
       scalar_taylor := profile.scalar_taylor
       scalar_complex_jets := profile.scalar_complex_jets }⟩,
    hsub,
    ⟨differentiatedPacketBoundsReselect C L hL bounds⟩,
    ⟨{ start := geom.start
       path_bound := geom.path_bound
       polylogPower := geom.polylogPower
       polylog_bound := geom.polylog_bound
       bufferPower := geom.bufferPower
       buffer_bound := geom.buffer_bound
       sideWeight := geom.sideWeight
       side_weight_bound := geom.side_weight_bound
       epsilon := geom.epsilon
       epsilon_positive := geom.epsilon_positive
       epsilon_fixed := geom.epsilon_fixed }⟩,
    hthr, hrate,
    fun Q hQ => (hgrowth Q hQ).reselectRealLift C L hL,
    history,
    fun q => ⟨(hh q).1, (hh q).2.1, (hh q).2.2.1,
      fun Q hQ => ((hh q).2.2.2 Q hQ).reselectRealLift C L hL⟩⟩

end Hilbert16.Blueprint
