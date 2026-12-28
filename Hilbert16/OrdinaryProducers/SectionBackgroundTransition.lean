import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.SectionBounds
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionDifferentiated
import Hilbert16.OrdinaryProducers.SectionEval
import Hilbert16.OrdinaryProducers.SectionFamily
import Hilbert16.OrdinaryProducers.SectionGrowthJets
import Hilbert16.OrdinaryProducers.SectionJet
import Hilbert16.OrdinaryProducers.SectionPlan
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionResponse
import Hilbert16.OrdinaryProducers.SectionRoom
import Hilbert16.OrdinaryProducers.SectionSource
import Hilbert16.OrdinaryProducers.SectionTransition
/-!
# Background transition formulas on the pulled core

Mirrors the transition-formula algebra (`SectionTransition.lean`) with the
head raw atom replaced by the background atom and child raws by zero-child
background-raw atoms. The logarithm factor is unchanged. These supply the
formula half of the uniform background transition record.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Hilbert16.Blueprint
open Set

variable {n k : ℕ}

/-- The atoms of one background-transition term are the current logarithm
and the zero-child background raw. -/
theorem backgroundTransition_term_atoms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (l : Fin m) (sign : Bool) (j : Fin m)
    (a : ℝ) (c : PacketAtom C) :
    c ∈ (PacketFormula.mul
        (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(a : ℂ)))
          (PacketFormula.exp (PacketFormula.atom (PacketAtom.logarithm sign j j)))))
        (PacketFormula.atom
          (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a)))).atoms ↔
      c = PacketAtom.logarithm sign j j ∨
        c = PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a) := by
  simp [PacketFormula.atoms]

/-- A background-transition formula contains the background atom and, for
each retained term, the current logarithm and that term's zero-child
background raw. -/
theorem mem_backgroundTransition_atoms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : List ℝ) (c : PacketAtom C) :
    c ∈ (PacketFormula.backgroundTransition l sign j terms).atoms ↔
      c = PacketAtom.background sign j l ∨
        ∃ t ∈ terms, c = PacketAtom.logarithm sign j j ∨
          c = PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 t) := by
  unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.atoms, List.mem_append, List.mem_singleton, List.mem_nil_iff,
    false_or, formula_sum_atoms, List.mem_map]
  constructor
  · rintro (hc | ⟨_f, ⟨t, ht, rfl⟩, hcf⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨t, ht, (backgroundTransition_term_atoms l sign j t c).1 hcf⟩
  · rintro (hc | ⟨t, ht, hc⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨_, ⟨t, ht, rfl⟩, (backgroundTransition_term_atoms l sign j t c).2 hc⟩

theorem backgroundTransition_term_regular {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (l : Fin m) (sign : Bool) (j : Fin m)
    (a : ℝ) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.mul
        (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(a : ℂ)))
          (PacketFormula.exp (PacketFormula.atom (PacketAtom.logarithm sign j j)))))
        (PacketFormula.atom
          (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a)))).RegularAt v x := by
  simp [PacketFormula.RegularAt]

/-- A background transition has no inverse, so it is regular at every atom value. -/
theorem backgroundTransition_regular {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : List ℝ) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.backgroundTransition l sign j terms).RegularAt v x := by
  unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.RegularAt]
  refine ⟨trivial, ⟨trivial, ?_⟩⟩
  rw [formula_sum_regular]
  intro f hf
  rw [List.mem_map] at hf
  obtain ⟨t, _, rfl⟩ := hf
  exact backgroundTransition_term_regular l sign j t v x

/-- Pointwise value of a background transition: the background minus the
weighted zero-child background raws. -/
theorem backgroundTransition_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : List ℝ) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.backgroundTransition l sign j terms).eval v x =
      v (PacketAtom.background sign j l) x +
        (-1 : ℂ) * List.sum (terms.map (fun a : ℝ =>
          Complex.exp ((-(a : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) x)) *
            v (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a)) x)) := by
  unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.eval]
  refine congrArg (fun t => v (PacketAtom.background sign j l) x + (-1 : ℂ) * t) ?_
  rw [formula_sum_eval]
  simp only [List.map_map]
  refine congrArg List.sum ?_
  refine List.map_congr_left ?_
  intro a _
  simp [PacketFormula.eval]

/-- Atom values that agree on the background-transition atoms give the same
background-transition value. -/
theorem backgroundTransition_eval_congr {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : List ℝ) {v w : PacketAtom C → ComplexSpace (n + k) → ℂ}
    {S : Set (ComplexSpace (n + k))}
    (hvw : ∀ c ∈ (PacketFormula.backgroundTransition l sign j terms).atoms,
      EqOn (v c) (w c) S) :
    EqOn ((PacketFormula.backgroundTransition l sign j terms).eval v)
      ((PacketFormula.backgroundTransition l sign j terms).eval w) S := by
  intro x hx
  rw [backgroundTransition_eval l sign j terms v x,
    backgroundTransition_eval l sign j terms w x]
  have hparent := hvw (PacketAtom.background sign j l)
    ((mem_backgroundTransition_atoms l sign j terms _).2 (Or.inl rfl)) hx
  rw [hparent]
  refine congrArg (fun t => w (PacketAtom.background sign j l) x + (-1 : ℂ) * t) ?_
  refine congrArg List.sum ?_
  refine List.map_congr_left ?_
  intro a ha
  have hlog := hvw (PacketAtom.logarithm sign j j)
    ((mem_backgroundTransition_atoms l sign j terms _).2 (Or.inr ⟨a, ha, Or.inl rfl⟩)) hx
  have hraw := hvw (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a))
    ((mem_backgroundTransition_atoms l sign j terms _).2
      (Or.inr ⟨a, ha, Or.inr rfl⟩)) hx
  rw [hlog, hraw]

#print axioms backgroundTransition_term_atoms
#print axioms mem_backgroundTransition_atoms
#print axioms backgroundTransition_term_regular
#print axioms backgroundTransition_regular
#print axioms backgroundTransition_eval
#print axioms backgroundTransition_eval_congr

theorem backgroundTransition_terms_contDiffOn {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ)
    {W : Set (ComplexSpace (n + k))}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (hlog : ∀ t ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (v (PacketAtom.logarithm sign j j)) W)
    (hraw : ∀ t ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞)
      (v (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 t))) W) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => List.sum (terms.map (fun a : ℝ =>
      Complex.exp ((-(a : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) x)) *
        v (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a)) x))) W := by
  induction terms with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact contDiffOn_const
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    refine ContDiffOn.add ?_ ?_
    · refine ContDiffOn.mul ?_ ?_
      · have hmul : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun x => (-(a : ℂ)) • Complex.exp (v (PacketAtom.logarithm sign j j) x)) W :=
          ContDiffOn.const_smul (-(a : ℂ))
            (ContDiffOn.cexp (hlog a (List.mem_cons_self (a := a) (l := as))))
        exact ContDiffOn.cexp (by simpa [smul_eq_mul] using hmul)
      · exact hraw a (List.mem_cons_self (a := a) (l := as))
    · exact ih (fun t ht => hlog t (List.mem_cons_of_mem a ht))
        (fun t ht => hraw t (List.mem_cons_of_mem a ht))

/-- On an open set where every background-transition atom is smooth, the
background-transition value is smooth. -/
theorem backgroundTransition_contDiffOn {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ)
    {W : Set (ComplexSpace (n + k))}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (hv : ∀ c ∈ (PacketFormula.backgroundTransition l sign j terms).atoms,
      ContDiffOn ℝ (⊤ : ℕ∞) (v c) W) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      ((PacketFormula.backgroundTransition l sign j terms).eval v) W := by
  have hfun : (PacketFormula.backgroundTransition l sign j terms).eval v =
      fun x => v (PacketAtom.background sign j l) x +
        (-1 : ℂ) * List.sum (terms.map (fun a : ℝ =>
          Complex.exp ((-(a : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) x)) *
            v (PacketAtom.backgroundRaw l sign
              (PacketLabel.child j 0 a)) x)) := by
    funext x
    exact backgroundTransition_eval l sign j terms v x
  rw [hfun]
  refine ContDiffOn.add ?_ ?_
  · exact hv (PacketAtom.background sign j l)
      ((mem_backgroundTransition_atoms l sign j terms _).2 (Or.inl rfl))
  · have hsum := backgroundTransition_terms_contDiffOn l sign j terms v
      (fun t ht => hv (PacketAtom.logarithm sign j j)
        ((mem_backgroundTransition_atoms l sign j terms _).2
          (Or.inr ⟨t, ht, Or.inl rfl⟩)))
      (fun t ht => hv (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 t))
        ((mem_backgroundTransition_atoms l sign j terms _).2
          (Or.inr ⟨t, ht, Or.inr rfl⟩)))
    simpa [smul_eq_mul] using ContDiffOn.const_smul (-1 : ℂ) hsum

/-- An atom of the pulled background transition is the pullback of an atom
of the old background transition. -/
theorem backgroundTransition_atom_pullback {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0} (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : List ℝ) {a : PacketAtom (pullbackCore C)}
    (ha : a ∈ (PacketFormula.backgroundTransition (C := pullbackCore C)
      l sign j terms).atoms) :
    ∃ a0 : PacketAtom C,
      a0 ∈ (PacketFormula.backgroundTransition (C := C) l sign j terms).atoms ∧
      a = pullbackAtom a0 := by
  have hshape := (mem_backgroundTransition_atoms (C := pullbackCore C)
    l sign j terms a).1 ha
  rcases hshape with h | ⟨t, ht, h⟩
  · subst h
    refine ⟨PacketAtom.background sign j l, ?_, rfl⟩
    exact (mem_backgroundTransition_atoms (C := C) l sign j terms _).2 (Or.inl rfl)
  · rcases h with h | h
    · subst h
      refine ⟨PacketAtom.logarithm sign j j, ?_, rfl⟩
      exact (mem_backgroundTransition_atoms (C := C) l sign j terms _).2
        (Or.inr ⟨t, ht, Or.inl rfl⟩)
    · subst h
      refine ⟨PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 t), ?_, rfl⟩
      exact (mem_backgroundTransition_atoms (C := C) l sign j terms _).2
        (Or.inr ⟨t, ht, Or.inr rfl⟩)

theorem backgroundTransition_eval_section {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0} (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : List ℝ) (v : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ)
    (y : ComplexSpace (n + k)) :
    (PacketFormula.backgroundTransition (C := pullbackCore C) l sign j terms).eval
        (sectionAtomValue v) y =
      (PacketFormula.backgroundTransition (C := C) l sign j terms).eval v
        (complexZeroSection n k y) := by
  rw [backgroundTransition_eval l sign j terms (sectionAtomValue v) y,
    backgroundTransition_eval l sign j terms v (complexZeroSection n k y)]
  simp [sectionAtomValue_background, sectionAtomValue_backgroundRaw,
    sectionAtomValue_logarithm]

#print axioms backgroundTransition_terms_contDiffOn
#print axioms backgroundTransition_contDiffOn
#print axioms backgroundTransition_atom_pullback
#print axioms backgroundTransition_eval_section

/-- The pulled background transition, evaluated along the zero section.
Each jet is the old jet of the embedded word. Local representatives are
the linear pullbacks of the old representatives, on the preimage of the
old neighborhood. -/
def projectBackgroundTransitionEvaluation {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {Wreq : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (U : PacketTest F (n + 1) (0 : Space (n + 1)) Wreq)
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : List ℝ) {D : Set ℂ}
    (ev : FormulaEvaluation E
      (PacketFormula.backgroundTransition (C := C) l sign j terms) D) :
    FormulaEvaluation (projectPacketEvaluation U hsec E)
      (PacketFormula.backgroundTransition (C := pullbackCore C) l sign j terms)
      D where
  atom_domains := by
    intro a ha
    obtain ⟨a0, ha0, rfl⟩ := backgroundTransition_atom_pullback l sign j terms ha
    rw [pullbackAtom_domain hsec E a0]
    exact ev.atom_domains a0 ha0
  jet word z := ev.jet (embedZeroSectionWord n k word) z
  local_formula := by
    classical
    intro z hz
    obtain ⟨W, v, hW, hzW, hrep, _, hjet⟩ := ev.local_formula z hz
    let L := complexZeroSection n k
    let W' := L ⁻¹' W
    have hW' : IsOpen W' := hW.preimage L.continuous
    have hzIn : (projectPacketTest U hsec).input z ∈ W' := by
      rw [mem_preimage, ← projectPacketTest_input U hsec z]
      exact hzW
    let formula := PacketFormula.backgroundTransition (C := C) l sign j terms
    let atoms := formula.atoms
    let vS : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ := fun a x =>
      if h : a ∈ atoms then a.function.value (Classical.choose (hrep a h)) x else v a x
    have hvS_val : ∀ a (ha : a ∈ atoms), ∀ x,
        vS a x = a.function.value (Classical.choose (hrep a ha)) x := by
      intro a ha x
      simp [vS, dite_eq_left ha]
    have hvEq : ∀ a ∈ atoms, EqOn (v a) (vS a) W := by
      intro a ha x hx
      have hspec := Classical.choose_spec (hrep a ha)
      rw [hvS_val a ha]
      exact hspec.2.2 hx
    have hEvalEq : EqOn (formula.eval v) (formula.eval vS) W :=
      backgroundTransition_eval_congr l sign j terms hvEq
    have hvS_smooth : ∀ a ∈ atoms, ContDiffOn ℝ (⊤ : ℕ∞) (vS a) W := by
      intro a ha
      have hspec := Classical.choose_spec (hrep a ha)
      have hvS_eq : vS a = a.function.value (Classical.choose (hrep a ha)) :=
        funext (hvS_val a ha)
      rw [hvS_eq]
      exact (a.function.smooth _).mono hspec.2.1
    have hcont : ContDiffOn ℝ (⊤ : ℕ∞) (formula.eval vS) W :=
      backgroundTransition_contDiffOn l sign j terms vS hvS_smooth
    let v' := sectionAtomValue vS
    refine ⟨W', v', hW', hzIn, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨a0, ha0, rfl⟩ := backgroundTransition_atom_pullback l sign j terms ha
      have hspec := Classical.choose_spec (hrep a0 ha0)
      exact pullback_transition_atom_data hsec E vS (Classical.choose (hrep a0 ha0))
        hspec.1 hspec.2.1 (hvS_val a0 ha0)
    · intro x _
      exact backgroundTransition_regular (C := pullbackCore C) l sign j terms v' x
    · intro word
      rw [hjet (embedZeroSectionWord n k word),
        complexIndependentJet_eqOn _ hW hEvalEq hzW,
        projectPacketTest_input U hsec z]
      have hsecEval :
          (PacketFormula.backgroundTransition (C := pullbackCore C) l sign j terms).eval
              v' =
            fun y => formula.eval vS (L y) := by
        funext y
        simpa [v', L, formula] using backgroundTransition_eval_section l sign j terms vS y
      rw [hsecEval]
      exact (complexIndependentJet_zeroSection_on word hW hcont hW'
        (mapsTo_preimage L W) hzIn).symm

theorem projectBackgroundTransitionEvaluation_jet {Tag : Type} {m : ℕ}
    {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {Wreq : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (U : PacketTest F (n + 1) (0 : Space (n + 1)) Wreq)
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : List ℝ) {D : Set ℂ}
    (ev : FormulaEvaluation E
      (PacketFormula.backgroundTransition (C := C) l sign j terms) D)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (projectBackgroundTransitionEvaluation U hsec E l sign j terms ev).jet word z =
      ev.jet (embedZeroSectionWord n k word) z := rfl

#print axioms projectBackgroundTransitionEvaluation
#print axioms projectBackgroundTransitionEvaluation_jet

/-- The pulled background transition keeps the old remainder bound at the
embedded word, on the admitted fringe. -/
theorem projectBackgroundTransition_estimate {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {ι : Type} {C : PacketCore Tag F (n + 1) 0}
    {Wreq : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) Wreq ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (tr : UniformBackgroundTransition A E l sign j M H K) (i : ι)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (pullbackPacketRequest Wreq).derivatives) {z : ℂ}
    (hz : z ∈ (projectPacketTest (A.test i) (hsec i)).admittedRegion H sign j .fringe) :
    ‖(projectBackgroundTransitionEvaluation (A.test i) (hsec i) (E i) l sign j
        tr.truncation.terms.toList (tr.evaluation i)).jet word z‖ ≤
      K * Real.exp (-M * (((projectPacketTest (A.test i) (hsec i)).geometry.determination
        sign j).scale j z).re) := by
  have hgeom : (projectPacketTest (A.test i) (hsec i)).geometry = (A.test i).geometry := rfl
  have hold := tr.estimate i (embedZeroSectionWord n k word)
    (embedWord_mem_of_pullback Wreq hw) z hz
  have hjet := projectBackgroundTransitionEvaluation_jet (A.test i) (hsec i) (E i)
    l sign j tr.truncation.terms.toList (tr.evaluation i) word z
  simp only [hjet, hgeom]
  exact hold

/-- The pulled background transition is a uniform background transition of
the projected family. The truncation is the pulled child set, each jet is
the old jet of the embedded word, the remainder bound is the old bound,
and the zero child replays the old zero-child identity. -/
def projectUniformBackgroundTransition {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {ι : Type} {C : PacketCore Tag F (n + 1) 0}
    {Wreq : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) Wreq ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (tr : UniformBackgroundTransition A E l sign j M H K) :
    UniformBackgroundTransition (sectionControlledTests A hsec)
      (fun i => projectPacketEvaluation (A.test i) (hsec i) (E i)) l sign j M H K where
  truncation := by
    have htree : ((pullbackCore C).backgroundAtlas l).tree =
        pullbackTree (C.backgroundAtlas l).tree := rfl
    rw [htree]
    exact pullbackPrefixTruncation tr.truncation
  truncation_terms := tr.truncation_terms
  cutoff_positive := tr.cutoff_positive
  evaluation i :=
    projectBackgroundTransitionEvaluation (A.test i) (hsec i) (E i) l sign j
      tr.truncation.terms.toList (tr.evaluation i)
  estimate := by
    intro i word hw z hz
    exact projectBackgroundTransition_estimate A E hsec tr i word hw hz
  zero_child := by
    intro i h word hw z hz
    have hold := tr.zero_child i h (embedZeroSectionWord n k word)
      (embedWord_mem_of_pullback Wreq hw) z hz
    have h1 := projectPacketEvaluation_backgroundRaw_jet (hsec i) (E i) l sign
      (PacketLabel.child j 0 0) word z
    have h2 := projectPacketEvaluation_background_jet (hsec i) (E i) sign
      ⟨j.val + 1, h⟩ l word z
    rw [h1, h2]
    exact hold

#print axioms projectBackgroundTransition_estimate
#print axioms projectUniformBackgroundTransition

/-- The atoms of a normalization formula are the current logarithms. -/
theorem mem_normalization_atoms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (ν : Space m) (c : PacketAtom C) :
    c ∈ (PacketFormula.normalization sign j ν).atoms ↔
      ∃ i, c = PacketAtom.logarithm sign j i := by
  unfold PacketFormula.normalization
  simp only [PacketFormula.atoms, formula_sum_atoms, List.mem_map,
    List.mem_ofFn]
  constructor
  · rintro ⟨_f, ⟨i, rfl⟩, hcf⟩
    refine ⟨i, ?_⟩
    simpa [PacketFormula.atoms] using hcf
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, by simp [PacketFormula.atoms]⟩

/-- Pointwise value of a normalization: exp of the weighted log sum. -/
theorem normalization_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (ν : Space m) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν).eval v x =
      Complex.exp (∑ i, (ν i : ℂ) *
        Complex.exp (v (PacketAtom.logarithm sign j i) x)) := by
  unfold PacketFormula.normalization
  simp only [PacketFormula.eval, formula_sum_eval, List.map_ofFn,
    List.sum_ofFn]
  congr 1

/-- Atom values that agree on the normalization atoms give the same
normalization value. -/
theorem normalization_eval_congr {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (ν : Space m) {v w : PacketAtom C → ComplexSpace (n + k) → ℂ}
    {S : Set (ComplexSpace (n + k))}
    (hvw : ∀ c ∈ (PacketFormula.normalization sign j ν).atoms,
      EqOn (v c) (w c) S) :
    EqOn ((PacketFormula.normalization sign j ν).eval v)
      ((PacketFormula.normalization sign j ν).eval w) S := by
  intro x hx
  rw [normalization_eval sign j ν v x, normalization_eval sign j ν w x]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  have h := hvw (PacketAtom.logarithm sign j i)
    ((mem_normalization_atoms sign j ν _).2 ⟨i, rfl⟩) hx
  rw [h]

/-- A normalization has no inverse, so it is regular at every atom value. -/
theorem normalization_regular {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (ν : Space m) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν).RegularAt v x := by
  unfold PacketFormula.normalization
  simp only [PacketFormula.RegularAt]
  rw [formula_sum_regular]
  intro f hf
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  simp [PacketFormula.RegularAt]

/-- On an open set where every normalization atom is smooth, the
normalization value is smooth. -/
theorem normalization_contDiffOn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (ν : Space m) {W : Set (ComplexSpace (n + k))}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (hv : ∀ c ∈ (PacketFormula.normalization sign j ν).atoms,
      ContDiffOn ℝ (⊤ : ℕ∞) (v c) W) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((PacketFormula.normalization sign j ν).eval v) W := by
  have hfun : (PacketFormula.normalization sign j ν).eval v =
      fun x => Complex.exp (∑ i, (ν i : ℂ) *
        Complex.exp (v (PacketAtom.logarithm sign j i) x)) := by
    funext x
    exact normalization_eval sign j ν v x
  rw [hfun]
  refine ContDiffOn.cexp ?_
  refine ContDiffOn.sum ?_
  intro i _
  refine ContDiffOn.mul contDiffOn_const ?_
  exact ContDiffOn.cexp
    (hv _ ((mem_normalization_atoms sign j ν _).2 ⟨i, rfl⟩))

/-- An atom of the pulled normalization is the pullback of an atom of the
old normalization. -/
theorem normalization_atom_pullback {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0} (sign : Bool) (j : Fin m) (ν : Space m)
    {a : PacketAtom (pullbackCore C)}
    (ha : a ∈ (PacketFormula.normalization (C := pullbackCore C)
      sign j ν).atoms) :
    ∃ a0 : PacketAtom C,
      a0 ∈ (PacketFormula.normalization (C := C) sign j ν).atoms ∧
      a = pullbackAtom a0 := by
  have hshape := (mem_normalization_atoms (C := pullbackCore C)
    sign j ν a).1 ha
  obtain ⟨i, h⟩ := hshape
  subst h
  refine ⟨PacketAtom.logarithm sign j i, ?_, rfl⟩
  exact (mem_normalization_atoms (C := C) sign j ν _).2 ⟨i, rfl⟩

theorem normalization_eval_section {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0} (sign : Bool) (j : Fin m) (ν : Space m)
    (v : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ)
    (y : ComplexSpace (n + k)) :
    (PacketFormula.normalization (C := pullbackCore C) sign j ν).eval
        (sectionAtomValue v) y =
      (PacketFormula.normalization (C := C) sign j ν).eval v
        (complexZeroSection n k y) := by
  rw [normalization_eval sign j ν (sectionAtomValue v) y,
    normalization_eval sign j ν v (complexZeroSection n k y)]
  congr 1

/-- The pulled normalization, evaluated along the zero section. Each jet
is the old jet of the embedded word. -/
def projectNormalizationEvaluation {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {Wreq : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (U : PacketTest F (n + 1) (0 : Space (n + 1)) Wreq)
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (sign : Bool) (j : Fin m) (ν : Space m)
    {D : Set ℂ}
    (ev : FormulaEvaluation E
      (PacketFormula.normalization (C := C) sign j ν) D) :
    FormulaEvaluation (projectPacketEvaluation U hsec E)
      (PacketFormula.normalization (C := pullbackCore C) sign j ν) D where
  atom_domains := by
    intro a ha
    obtain ⟨a0, ha0, rfl⟩ := normalization_atom_pullback sign j ν ha
    rw [pullbackAtom_domain hsec E a0]
    exact ev.atom_domains a0 ha0
  jet word z := ev.jet (embedZeroSectionWord n k word) z
  local_formula := by
    classical
    intro z hz
    obtain ⟨W, v, hW, hzW, hrep, _, hjet⟩ := ev.local_formula z hz
    let L := complexZeroSection n k
    let W' := L ⁻¹' W
    have hW' : IsOpen W' := hW.preimage L.continuous
    have hzIn : (projectPacketTest U hsec).input z ∈ W' := by
      rw [mem_preimage, ← projectPacketTest_input U hsec z]
      exact hzW
    let formula := PacketFormula.normalization (C := C) sign j ν
    let atoms := formula.atoms
    let vS : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ := fun a x =>
      if h : a ∈ atoms then a.function.value (Classical.choose (hrep a h)) x else v a x
    have hvS_val : ∀ a (ha : a ∈ atoms), ∀ x,
        vS a x = a.function.value (Classical.choose (hrep a ha)) x := by
      intro a ha x
      simp [vS, dite_eq_left ha]
    have hvEq : ∀ a ∈ atoms, EqOn (v a) (vS a) W := by
      intro a ha x hx
      have hspec := Classical.choose_spec (hrep a ha)
      rw [hvS_val a ha]
      exact hspec.2.2 hx
    have hEvalEq : EqOn (formula.eval v) (formula.eval vS) W :=
      normalization_eval_congr sign j ν hvEq
    have hvS_smooth : ∀ a ∈ atoms, ContDiffOn ℝ (⊤ : ℕ∞) (vS a) W := by
      intro a ha
      have hspec := Classical.choose_spec (hrep a ha)
      have hvS_eq : vS a = a.function.value (Classical.choose (hrep a ha)) :=
        funext (hvS_val a ha)
      rw [hvS_eq]
      exact (a.function.smooth _).mono hspec.2.1
    have hcont : ContDiffOn ℝ (⊤ : ℕ∞) (formula.eval vS) W :=
      normalization_contDiffOn sign j ν vS hvS_smooth
    let v' := sectionAtomValue vS
    refine ⟨W', v', hW', hzIn, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨a0, ha0, rfl⟩ := normalization_atom_pullback sign j ν ha
      have hspec := Classical.choose_spec (hrep a0 ha0)
      exact pullback_transition_atom_data hsec E vS (Classical.choose (hrep a0 ha0))
        hspec.1 hspec.2.1 (hvS_val a0 ha0)
    · intro x _
      exact normalization_regular (C := pullbackCore C) sign j ν v' x
    · intro word
      rw [hjet (embedZeroSectionWord n k word),
        complexIndependentJet_eqOn _ hW hEvalEq hzW,
        projectPacketTest_input U hsec z]
      have hsecEval :
          (PacketFormula.normalization (C := pullbackCore C) sign j ν).eval v' =
            fun y => formula.eval vS (L y) := by
        funext y
        simpa [v', L, formula] using normalization_eval_section sign j ν vS y
      rw [hsecEval]
      exact (complexIndependentJet_zeroSection_on word hW hcont hW'
        (mapsTo_preimage L W) hzIn).symm

theorem projectNormalizationEvaluation_jet {Tag : Type} {m : ℕ}
    {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {Wreq : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (U : PacketTest F (n + 1) (0 : Space (n + 1)) Wreq)
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (sign : Bool) (j : Fin m) (ν : Space m)
    {D : Set ℂ}
    (ev : FormulaEvaluation E
      (PacketFormula.normalization (C := C) sign j ν) D)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (projectNormalizationEvaluation U hsec E sign j ν ev).jet word z =
      ev.jet (embedZeroSectionWord n k word) z := rfl

#print axioms mem_normalization_atoms
#print axioms normalization_eval
#print axioms normalization_eval_congr
#print axioms normalization_regular
#print axioms normalization_contDiffOn
#print axioms normalization_atom_pullback
#print axioms normalization_eval_section
#print axioms projectNormalizationEvaluation
#print axioms projectNormalizationEvaluation_jet

end Hilbert16.OrdinaryProducers
