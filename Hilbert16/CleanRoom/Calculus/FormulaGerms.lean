import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.MonomialFormula
/-! # Finite formulas and the germs of their atoms

A finite formula without divisions has an evaluation wherever its atoms are defined, and the jets of every evaluation
are those of the formula in any functions which have the germs of the atoms at the point. The transition remainders of
the raw functions, of the backgrounds and of the raw functions of the background trees are one such formula.
Source: `04-calculus.tex:95–109,141–158,280–304,1068–1076`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

theorem eval_germ (f : PacketFormula C) {v w : PacketAtom C → ComplexSpace (n + k) → ℂ} {x : ComplexSpace (n + k)}
    (near : ∀ a ∈ f.atoms, v a =ᶠ[𝓝 x] w a) : f.eval v =ᶠ[𝓝 x] f.eval w := by
  induction f with
  | constant c => exact Eventually.of_forall fun _ => rfl
  | coordinate j => exact Eventually.of_forall fun _ => rfl
  | atom a => exact near a (List.mem_singleton_self a)
  | add f g hf hg =>
    filter_upwards [hf fun a ha => near a (List.mem_append_left _ ha), hg fun a ha => near a (List.mem_append_right _ ha)]
      with y h1 h2
    exact congrArg₂ (· + ·) h1 h2
  | mul f g hf hg =>
    filter_upwards [hf fun a ha => near a (List.mem_append_left _ ha), hg fun a ha => near a (List.mem_append_right _ ha)]
      with y h1 h2
    exact congrArg₂ (· * ·) h1 h2
  | inv f hf => exact (hf near).mono fun y h => congrArg (·⁻¹) h
  | exp f hf => exact (hf near).mono fun y h => congrArg Complex.exp h
  | differentiate slot f hf =>
    filter_upwards [(hf near).fderiv (𝕜 := ℝ)] with y h
    exact congrArg (fun D : ComplexSpace (n + k) →L[ℝ] ℂ => D (Pi.single slot.1 (if slot.2 then Complex.I else 1))) h

theorem jet_germ {d : ℕ} (word : List (ComplexDerivativeSlot d)) {f g : ComplexSpace d → ℂ} {x : ComplexSpace d}
    (near : f =ᶠ[𝓝 x] g) : complexIndependentJet word f =ᶠ[𝓝 x] complexIndependentJet word g := by
  induction word with
  | nil => exact near
  | cons slot word ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y h
    exact congrArg (fun D : ComplexSpace d →L[ℝ] ℂ => D (Pi.single slot.1 (if slot.2 then Complex.I else 1))) h

section Evaluation

variable {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T} {f : PacketFormula C} {D : Set ℂ}

theorem lifted_representative {d : ℕ} {g : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (e : LiftedEvaluation g D input) {z : ℂ} (hz : z ∈ D) : Nonempty (RepresentativeAt g e.lift (input z)) := by
  obtain ⟨W, r, _, zW, tag, read⟩ := e.locally_represented z hz
  exact ⟨⟨r, (read z ⟨zW, hz⟩).1, tag⟩⟩

theorem atom_representative (a : PacketAtom C) {z : ℂ} (hz : z ∈ a.domain E) :
    Nonempty (RepresentativeAt a.function (a.evaluation E).lift (T.input z)) := by
  cases a with
  | raw sign α => exact lifted_representative (E.raw sign α) hz
  | backgroundRaw l sign α => exact lifted_representative (E.backgroundRaw l sign α) hz
  | background sign i l => exact lifted_representative (E.background sign i l) hz
  | logarithm sign i l => exact lifted_representative (E.logarithm sign i l) hz
  | cutoff c => exact lifted_representative (E.cutoff c) hz

/-- The jets of an evaluated formula are those of the formula in any functions with the germs of its atoms.
Source: `04-calculus.tex:101–109`. -/
theorem formula_jet (V : FormulaEvaluation E f D) {z : ℂ} (hz : z ∈ D) {w : PacketAtom C → ComplexSpace (n + k) → ℂ}
    (near : ∀ a ∈ f.atoms, ∀ r : RepresentativeAt a.function (a.evaluation E).lift (T.input z),
      a.function.value r.representative =ᶠ[𝓝 (T.input z)] w a) (word : List (ComplexDerivativeSlot (n + k))) :
    V.jet word z = complexIndependentJet word (f.eval w) (T.input z) := by
  obtain ⟨U, v, openU, zU, reps, _, jet⟩ := V.local_formula z hz
  rw [jet]
  refine (jet_germ word (eval_germ f fun a ha => ?_)).eq_of_nhds
  obtain ⟨r, tag, dom, same⟩ := reps a ha
  have here : v a =ᶠ[𝓝 (T.input z)] a.function.value r := mem_of_superset (openU.mem_nhds zU) same
  exact here.trans (near a ha ⟨r, dom zU, tag⟩)

/-- A formula without divisions is evaluated wherever its atoms are defined. Source: `04-calculus.tex:101–109`. -/
def formulaEvaluation (regular : ∀ v x, f.RegularAt v x) (domains : ∀ a ∈ f.atoms, D ⊆ a.domain E) :
    FormulaEvaluation E f D := by
  classical
  let rep (z : ℂ) (hz : z ∈ D) (a : PacketAtom C) (ha : a ∈ f.atoms) :
      RepresentativeAt a.function (a.evaluation E).lift (T.input z) := (atom_representative a (domains a ha hz)).some
  let v (z : ℂ) (hz : z ∈ D) (a : PacketAtom C) : ComplexSpace (n + k) → ℂ :=
    if ha : a ∈ f.atoms then a.function.value (rep z hz a ha).representative else 0
  refine
    { atom_domains := domains
      jet := fun word z => if hz : z ∈ D then complexIndependentJet word (f.eval (v z hz)) (T.input z) else 0
      local_formula := fun z hz => ⟨⋂ a : {a // a ∈ f.atoms}, a.val.function.domain (rep z hz a.val a.property).representative,
        v z hz, ?_, ?_, fun a ha => ?_, fun x _ => regular _ x, fun word => dite_eq_left hz⟩ }
  · have : Finite {a // a ∈ f.atoms} := (List.finite_toSet f.atoms).to_subtype
    exact isOpen_iInter_of_finite fun a => a.val.function.domain_open _
  · exact mem_iInter.mpr fun a => (rep z hz a.val a.property).contains
  · refine ⟨(rep z hz a ha).representative, (rep z hz a ha).same_lift, iInter_subset _ (⟨a, ha⟩ : {a // a ∈ f.atoms}), ?_⟩
    have e : v z hz a = a.function.value (rep z hz a ha).representative := dite_eq_left ha
    rw [e]
    exact fun _ _ => rfl

end Evaluation

/-! ### Remainders of transitions -/

/-- One retained term of a transition. -/
def remainderTerm (L : PacketAtom C) (c : ℝ → PacketAtom C) (a : ℝ) : PacketFormula C :=
  .mul (.exp (.mul (.constant (-(a : ℂ))) (.exp (.atom L)))) (.atom (c a))

/-- A parent without finitely many extracted terms. Source: `04-calculus.tex:280–304`. -/
def remainderFormula (p L : PacketAtom C) (c : ℝ → PacketAtom C) (terms : Finset ℝ) : PacketFormula C :=
  .sub (.atom p) (.sum (terms.toList.map (remainderTerm L c)))

theorem transition_eq (sign : Bool) (j : Fin m) (α : Space j.val) (terms : Finset ℝ) :
    PacketFormula.transition (C := C) sign j α terms.toList = remainderFormula (.raw sign ⟨j.castSucc, α⟩) (.logarithm sign j j)
      (fun a => .raw sign (PacketLabel.child j α a)) terms := rfl

theorem backgroundTransition_eq (l : Fin m) (sign : Bool) (j : Fin m) (terms : Finset ℝ) :
    PacketFormula.backgroundTransition (C := C) l sign j terms.toList = remainderFormula (.background sign j l)
      (.logarithm sign j j) (fun a => .backgroundRaw l sign (PacketLabel.child j 0 a)) terms := rfl

theorem backgroundLabelTransition_eq (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (terms : Finset ℝ) :
    PacketFormula.backgroundLabelTransition (C := C) l sign j α terms.toList = remainderFormula
      (.backgroundRaw l sign ⟨j.castSucc, α⟩) (.logarithm sign j j) (fun a => .backgroundRaw l sign (PacketLabel.child j α a)) terms :=
  rfl

variable {p L : PacketAtom C} {c : ℝ → PacketAtom C} {terms : Finset ℝ}

theorem remainder_atoms {a : PacketAtom C} (h : a ∈ (remainderFormula p L c terms).atoms) :
    a = p ∨ ∃ s ∈ terms, a = L ∨ a = c s := by
  change a ∈ [p] ++ ([] ++ (PacketFormula.sum (terms.toList.map (remainderTerm L c))).atoms) at h
  rw [List.nil_append, List.mem_append, List.mem_singleton] at h
  refine h.imp_right fun h => ?_
  obtain ⟨g, hg, ha⟩ := (formula_sum_atoms _ _).mp h
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hg
  refine ⟨s, Finset.mem_toList.mp hs, ?_⟩
  simpa [remainderTerm, PacketFormula.atoms] using ha

theorem remainder_regular (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (remainderFormula p L c terms).RegularAt v x := by
  refine ⟨trivial, trivial, (formula_sum_regular _ _ _).mpr fun g hg => ?_⟩
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hg
  exact ⟨⟨trivial, trivial⟩, trivial⟩

theorem remainder_eval (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (y : ComplexSpace (n + k)) :
    (remainderFormula p L c terms).eval v y = v p y - ∑ a ∈ terms, Complex.exp (-(a : ℂ) * Complex.exp (v L y)) * v (c a) y := by
  change v p y + (-1) * (PacketFormula.sum (terms.toList.map (remainderTerm L c))).eval v y = _
  rw [formula_sum_eval, List.map_map, sub_eq_add_neg, neg_one_mul]
  exact congrArg (fun t => v p y + -t) (Finset.sum_map_toList _ _)

section Remainder

variable {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T} {D : Set ℂ}

/-- The evaluation of a remainder where its parent, its logarithm and its children are defined. -/
def remainderEvaluation (parent : D ⊆ p.domain E) (log : D ⊆ L.domain E) (child : ∀ a ∈ terms, D ⊆ (c a).domain E) :
    FormulaEvaluation E (remainderFormula p L c terms) D :=
  formulaEvaluation (fun v x => remainder_regular v x) fun a ha => by
    rcases remainder_atoms ha with rfl | ⟨s, hs, rfl | rfl⟩
    · exact parent
    · exact log
    · exact child s hs

/-- The jets of a remainder from the germs of its parent, its logarithm and its children.
Source: `04-calculus.tex:101–109,280–304`. -/
theorem remainder_jet (V : FormulaEvaluation E (remainderFormula p L c terms) D) {z : ℂ} (hz : z ∈ D)
    {fp fL : ComplexSpace (n + k) → ℂ} {fc : ℝ → ComplexSpace (n + k) → ℂ}
    (parent : ∀ r : RepresentativeAt p.function (p.evaluation E).lift (T.input z),
      p.function.value r.representative =ᶠ[𝓝 (T.input z)] fp)
    (log : ∀ r : RepresentativeAt L.function (L.evaluation E).lift (T.input z),
      L.function.value r.representative =ᶠ[𝓝 (T.input z)] fL)
    (child : ∀ a ∈ terms, ∀ r : RepresentativeAt (c a).function ((c a).evaluation E).lift (T.input z),
      (c a).function.value r.representative =ᶠ[𝓝 (T.input z)] fc a) (word : List (ComplexDerivativeSlot (n + k))) :
    V.jet word z = complexIndependentJet word
      (fun y => fp y - ∑ a ∈ terms, Complex.exp (-(a : ℂ) * Complex.exp (fL y)) * fc a y) (T.input z) := by
  classical
  let good (a : PacketAtom C) : Prop := a ∈ (remainderFormula p L c terms).atoms
  let w : PacketAtom C → ComplexSpace (n + k) → ℂ := fun a =>
    if h : good a then a.function.value (atom_representative a (V.atom_domains a h hz)).some.representative else 0
  have value (a : PacketAtom C) (h : good a) :
      w a = a.function.value (atom_representative a (V.atom_domains a h hz)).some.representative := dite_eq_left h
  have sums (s : ℝ) (hs : s ∈ terms) (a : PacketAtom C) (ha : a ∈ (remainderTerm L c s).atoms) : good a :=
    List.mem_append_right _ (List.mem_append_right _ ((formula_sum_atoms _ _).mpr
      ⟨_, List.mem_map.mpr ⟨s, Finset.mem_toList.mpr hs, rfl⟩, ha⟩))
  have hp : good p := List.mem_append_left _ (List.mem_singleton_self p)
  have hL (s : ℝ) (hs : s ∈ terms) : good L := sums s hs L (by simp [remainderTerm, PacketFormula.atoms])
  have hc (s : ℝ) (hs : s ∈ terms) : good (c s) := sums s hs (c s) (by simp [remainderTerm, PacketFormula.atoms])
  rw [formula_jet V hz (w := w) (fun a ha r => ?_) word]
  · refine (jet_germ word ?_).eq_of_nhds
    have near : ∀ᶠ y in 𝓝 (T.input z), ∀ s ∈ terms, Complex.exp (-(s : ℂ) * Complex.exp (w L y)) * w (c s) y =
        Complex.exp (-(s : ℂ) * Complex.exp (fL y)) * fc s y := (terms.finite_toSet.eventually_all).mpr fun s hs => by
      have h1 := log (atom_representative L (V.atom_domains L (hL s hs) hz)).some
      have h2 := child s hs (atom_representative (c s) (V.atom_domains (c s) (hc s hs) hz)).some
      rw [← value L (hL s hs)] at h1
      rw [← value (c s) (hc s hs)] at h2
      filter_upwards [h1, h2] with y e1 e2
      rw [e1, e2]
    have h0 := parent (atom_representative p (V.atom_domains p hp hz)).some
    rw [← value p hp] at h0
    filter_upwards [near, h0] with y e1 e0
    rw [remainder_eval, e0, Finset.sum_congr rfl e1]
  · rw [value a ha]
    let r' := (atom_representative a (V.atom_domains a ha hz)).some
    filter_upwards [((a.function.domain_open r.representative).inter (a.function.domain_open r'.representative)).mem_nhds
      ⟨r.contains, r'.contains⟩] with y hy
    exact a.function.overlap r.representative r'.representative (r.same_lift.trans r'.same_lift.symm) hy

end Remainder

#print axioms formula_jet
#print axioms formulaEvaluation
#print axioms remainder_jet

end Hilbert16.CleanRoom.Series
