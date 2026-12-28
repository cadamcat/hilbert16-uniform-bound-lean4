import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.UniformBoundsStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.SectionEvaluations
import Hilbert16.CleanRoom.SectionRequests
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.OrdinaryProducers.SectionBounds
import Hilbert16.OrdinaryProducers.SectionEval
import Hilbert16.OrdinaryProducers.SectionJet
import Hilbert16.OrdinaryProducers.SectionPullback
/-! # Finite formulas on the zero section

A formula built from constants and atoms by sums, products and exponentials reads the same atoms
on the restricted scalar. Its value on the section is the old value at the section point, and each
jet of its evaluation along a test is the old jet of the embedded word along the pushed test. The
transition remainders, the background transitions and the normalizations are such formulas.
Source: `04-calculus.tex:101–109,141–158,1089–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OrdinaryProducers
open scoped Topology

theorem jet_eqOn_of_isOpen {d : ℕ} {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hfg : EqOn f g U) (w : List (ComplexDerivativeSlot d)) :
    EqOn (complexIndependentJet w f) (complexIndependentJet w g) U := by
  induction w with
  | nil => exact hfg
  | cons slot rest ih =>
    intro x hx
    have hev : complexIndependentJet rest f =ᶠ[𝓝 x] complexIndependentJet rest g := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    obtain ⟨j, imaginary⟩ := slot
    simp only [complexIndependentJet]
    rw [hev.fderiv_eq]

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {C : PacketCore Tag F (n + 1) 0}

namespace SectionLaw

/-- The atom of the restricted scalar with the same constructor. -/
def liftAtom : PacketAtom C → PacketAtom (sectionCore C)
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff c

/-- The old atom with the same constructor. -/
def oldAtom : PacketAtom (sectionCore C) → PacketAtom C
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff c

@[simp] theorem oldAtom_liftAtom (a : PacketAtom C) : oldAtom (liftAtom a) = a := by
  cases a <;> rfl

@[simp] theorem liftAtom_oldAtom (a : PacketAtom (sectionCore C)) : liftAtom (oldAtom a) = a := by
  cases a <;> rfl

/-- An atom which is not a cutoff. -/
def NotCutoff {D : Type} {m' n' k' : ℕ} {F' : FlagSignature m' k'} {b' : Space n'}
    {K : PacketCore D F' n' b'} : PacketAtom K → Prop
  | .cutoff _ => False
  | _ => True

/-- Formulas in atoms other than cutoffs, constants, sums, products and exponentials. -/
inductive Plain {D : Type} {m' n' k' : ℕ} {F' : FlagSignature m' k'} {b' : Space n'}
    {K : PacketCore D F' n' b'} : Blueprint.PacketFormula K → Prop
  | constant (c : ℂ) : Plain (.constant c)
  | atom (a : PacketAtom K) (h : NotCutoff a) : Plain (.atom a)
  | add {f g : Blueprint.PacketFormula K} : Plain f → Plain g → Plain (.add f g)
  | mul {f g : Blueprint.PacketFormula K} : Plain f → Plain g → Plain (.mul f g)
  | exp {f : Blueprint.PacketFormula K} : Plain f → Plain (.exp f)

/-- A formula read on the restricted scalar. -/
def sectionFormula : Blueprint.PacketFormula C → Blueprint.PacketFormula (sectionCore C)
  | .constant c => .constant c
  | .coordinate _ => .constant 0
  | .atom a => .atom (liftAtom a)
  | .add f g => .add (sectionFormula f) (sectionFormula g)
  | .mul f g => .mul (sectionFormula f) (sectionFormula g)
  | .inv f => .inv (sectionFormula f)
  | .exp f => .exp (sectionFormula f)
  | .differentiate _ _ => .constant 0

theorem Plain.atoms_notCutoff {f : Blueprint.PacketFormula C} (hf : Plain f) : ∀ a ∈ f.atoms, NotCutoff a := by
  induction hf with
  | constant c => simp [Blueprint.PacketFormula.atoms]
  | atom a h => intro b hb; simp only [Blueprint.PacketFormula.atoms, List.mem_singleton] at hb; exact hb ▸ h
  | add _ _ ihf ihg =>
    intro b hb
    rcases List.mem_append.mp hb with h | h
    exacts [ihf b h, ihg b h]
  | mul _ _ ihf ihg =>
    intro b hb
    rcases List.mem_append.mp hb with h | h
    exacts [ihf b h, ihg b h]
  | exp _ ih => exact ih

theorem Plain.sectionFormula_atoms {f : Blueprint.PacketFormula C} (hf : Plain f) :
    (sectionFormula f).atoms = f.atoms.map liftAtom := by
  induction hf with
  | constant c => rfl
  | atom a _ => rfl
  | add _ _ ihf ihg => simp only [sectionFormula, Blueprint.PacketFormula.atoms, ihf, ihg, List.map_append]
  | mul _ _ ihf ihg => simp only [sectionFormula, Blueprint.PacketFormula.atoms, ihf, ihg, List.map_append]
  | exp _ ih => simpa only [sectionFormula, Blueprint.PacketFormula.atoms] using ih

theorem Plain.regularAt {D : Type} {m' n' k' : ℕ} {F' : FlagSignature m' k'} {b' : Space n'}
    {K : PacketCore D F' n' b'} {f : Blueprint.PacketFormula K} (hf : Plain f)
    (v : PacketAtom K → ComplexSpace (n' + k') → ℂ) (x : ComplexSpace (n' + k')) : f.RegularAt v x := by
  induction hf with
  | constant c => trivial
  | atom a _ => trivial
  | add _ _ ihf ihg => exact ⟨ihf, ihg⟩
  | mul _ _ ihf ihg => exact ⟨ihf, ihg⟩
  | exp _ ih => exact ih

theorem Plain.contDiffOn {D : Type} {m' n' k' : ℕ} {F' : FlagSignature m' k'} {b' : Space n'}
    {K : PacketCore D F' n' b'} {f : Blueprint.PacketFormula K} (hf : Plain f)
    {v : PacketAtom K → ComplexSpace (n' + k') → ℂ} {W : Set (ComplexSpace (n' + k'))}
    (hv : ∀ a ∈ f.atoms, ContDiffOn ℝ (⊤ : ℕ∞) (v a) W) : ContDiffOn ℝ (⊤ : ℕ∞) (f.eval v) W := by
  induction hf with
  | constant c => exact contDiffOn_const
  | atom a _ => exact hv a (List.mem_singleton_self a)
  | add _ _ ihf ihg =>
    exact (ihf fun a ha => hv a (List.mem_append_left _ ha)).add
      (ihg fun a ha => hv a (List.mem_append_right _ ha))
  | mul _ _ ihf ihg =>
    exact (ihf fun a ha => hv a (List.mem_append_left _ ha)).mul
      (ihg fun a ha => hv a (List.mem_append_right _ ha))
  | exp _ ih => exact (ih hv).cexp

/-- On the section the restricted formula has the old value at the section point. -/
theorem Plain.sectionFormula_eval {f : Blueprint.PacketFormula C} (hf : Plain f)
    (v : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ) (y : ComplexSpace (n + k)) :
    (sectionFormula f).eval (fun a y => v (oldAtom a) (complexZeroSection n k y)) y =
      f.eval v (complexZeroSection n k y) := by
  induction hf with
  | constant c => rfl
  | atom a _ => simp only [sectionFormula, Blueprint.PacketFormula.eval, oldAtom_liftAtom]
  | add _ _ ihf ihg => simp only [sectionFormula, Blueprint.PacketFormula.eval, ihf, ihg]
  | mul _ _ ihf ihg => simp only [sectionFormula, Blueprint.PacketFormula.eval, ihf, ihg]
  | exp _ ih => simp only [sectionFormula, Blueprint.PacketFormula.eval, ih]

variable {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
  {reqs : List (Set (ComplexSpace n))} {T : PacketTest F n (0 : Space n) (sectionRequest W reqs)}

/-- A restricted atom other than a cutoff reads the old function and keeps the old domain and the
old determination. -/
theorem liftAtom_data (E : PacketEvaluation C (sectionTest T)) (a : PacketAtom C) (h : NotCutoff a) :
    (liftAtom a).domain (sectionEvaluation E) = a.domain E ∧
      ((liftAtom a).evaluation (sectionEvaluation E)).lift = (a.evaluation E).lift ∧
      ∃ same : (liftAtom a).function.Representative = a.function.Representative,
        ∀ r, (liftAtom a).function.tag r = a.function.tag (cast same r) ∧
          (liftAtom a).function.domain r = complexZeroSection n k ⁻¹' a.function.domain (cast same r) ∧
          ∀ y, (liftAtom a).function.value r y = a.function.value (cast same r) (complexZeroSection n k y) := by
  cases a with
  | cutoff c => exact h.elim
  | raw sign α => exact ⟨rfl, rfl, rfl, fun r => ⟨rfl, rfl, fun _ => rfl⟩⟩
  | backgroundRaw l sign α => exact ⟨rfl, rfl, rfl, fun r => ⟨rfl, rfl, fun _ => rfl⟩⟩
  | background sign j l => exact ⟨rfl, rfl, rfl, fun r => ⟨rfl, rfl, fun _ => rfl⟩⟩
  | logarithm sign j l => exact ⟨rfl, rfl, rfl, fun r => ⟨rfl, rfl, fun _ => rfl⟩⟩

/-- The evaluation of a formula on the restricted scalar along a test, from its evaluation along the
pushed test. Every jet is the old jet of the embedded word.
Source: `04-calculus.tex:101–109,1089–1105`. -/
def sectionFormulaEvaluation (E : PacketEvaluation C (sectionTest T)) {f : Blueprint.PacketFormula C}
    (hf : Plain f) {D : Set ℂ} (ev : FormulaEvaluation E f D) :
    FormulaEvaluation (sectionEvaluation E) (sectionFormula f) D where
  atom_domains := by
    intro a ha
    rw [hf.sectionFormula_atoms, List.mem_map] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    rw [(liftAtom_data E a₀ (hf.atoms_notCutoff a₀ ha₀)).1]
    exact ev.atom_domains a₀ ha₀
  jet word z := ev.jet (word.map (embedZeroSectionSlot n k)) z
  local_formula := by
    classical
    intro z hz
    obtain ⟨V, v, hV, hzV, hrep, _, hjet⟩ := ev.local_formula z hz
    let L := complexZeroSection n k
    let vS : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ := fun a x =>
      if h : a ∈ f.atoms then a.function.value (Classical.choose (hrep a h)) x else v a x
    have hvS : ∀ a (ha : a ∈ f.atoms) x, vS a x = a.function.value (Classical.choose (hrep a ha)) x := by
      intro a ha x
      simp [vS, ha]
    have hvEq : EqOn (f.eval v) (f.eval vS) V := by
      have key : ∀ g : Blueprint.PacketFormula C, (∀ a ∈ g.atoms, a ∈ f.atoms) → Plain g → EqOn (g.eval v) (g.eval vS) V := by
        intro g sub hg
        induction hg with
        | constant c => exact fun _ _ => rfl
        | atom a _ =>
          intro x hx
          have ha : a ∈ f.atoms := sub a (List.mem_singleton_self a)
          simp only [Blueprint.PacketFormula.eval]
          rw [hvS a ha]
          exact (Classical.choose_spec (hrep a ha)).2.2 hx
        | add _ _ ihf ihg =>
          intro x hx
          simp only [Blueprint.PacketFormula.eval]
          rw [ihf (fun a h => sub a (List.mem_append_left _ h)) hx,
            ihg (fun a h => sub a (List.mem_append_right _ h)) hx]
        | mul _ _ ihf ihg =>
          intro x hx
          simp only [Blueprint.PacketFormula.eval]
          rw [ihf (fun a h => sub a (List.mem_append_left _ h)) hx,
            ihg (fun a h => sub a (List.mem_append_right _ h)) hx]
        | exp _ ih =>
          intro x hx
          simp only [Blueprint.PacketFormula.eval]
          rw [ih sub hx]
      exact key f (fun _ h => h) hf
    have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (f.eval vS) V := by
      refine hf.contDiffOn fun a ha => ?_
      have hfun : vS a = a.function.value (Classical.choose (hrep a ha)) := funext (hvS a ha)
      rw [hfun]
      exact (a.function.smooth _).mono (Classical.choose_spec (hrep a ha)).2.1
    let v' : PacketAtom (sectionCore C) → ComplexSpace (n + k) → ℂ := fun a y => vS (oldAtom a) (L y)
    have hinput : (sectionTest T).input z = L (T.input z) := sectionPacketTest_input T.unrequire z
    refine ⟨L ⁻¹' V, v', hV.preimage L.continuous, ?_, ?_, fun x _ => ?_, fun word => ?_⟩
    · rw [mem_preimage, ← hinput]
      exact hzV
    · intro a ha
      rw [hf.sectionFormula_atoms, List.mem_map] at ha
      obtain ⟨a₀, ha₀, rfl⟩ := ha
      obtain ⟨_, hlift, same, hr⟩ := liftAtom_data E a₀ (hf.atoms_notCutoff a₀ ha₀)
      have hspec := Classical.choose_spec (hrep a₀ ha₀)
      refine ⟨cast same.symm (Classical.choose (hrep a₀ ha₀)), ?_, ?_, ?_⟩
      · rw [(hr _).1, cast_cast, cast_eq, hlift]
        exact hspec.1
      · rw [(hr _).2.1, cast_cast, cast_eq]
        exact preimage_mono hspec.2.1
      · intro y _
        rw [(hr _).2.2, cast_cast, cast_eq]
        simp only [v', oldAtom_liftAtom]
        exact hvS a₀ ha₀ (L y)
    · exact (sectionFormula_regular hf v' x)
    · change ev.jet (word.map (embedZeroSectionSlot n k)) z = _
      rw [hjet, jet_eqOn_of_isOpen hV hvEq _ hzV, hinput]
      have heval : (sectionFormula f).eval v' = fun y => f.eval vS (L y) :=
        funext (hf.sectionFormula_eval vS)
      rw [heval]
      exact (complexIndependentJet_zeroSection_on word hV hsmooth (hV.preimage L.continuous)
        (mapsTo_preimage L V) (show T.input z ∈ L ⁻¹' V by rw [mem_preimage, ← hinput]; exact hzV)).symm
where
  sectionFormula_regular {f : Blueprint.PacketFormula C} (hf : Plain f)
      (v : PacketAtom (sectionCore C) → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
      (sectionFormula f).RegularAt v x := by
    induction hf with
    | constant c => trivial
    | atom a _ => trivial
    | add _ _ ihf ihg => exact ⟨ihf, ihg⟩
    | mul _ _ ihf ihg => exact ⟨ihf, ihg⟩
    | exp _ ih => exact ih

theorem sectionFormulaEvaluation_jet (E : PacketEvaluation C (sectionTest T)) {f : Blueprint.PacketFormula C}
    (hf : Plain f) {D : Set ℂ} (ev : FormulaEvaluation E f D) (word : List (ComplexDerivativeSlot (n + k)))
    (z : ℂ) : (sectionFormulaEvaluation E hf ev).jet word z = ev.jet (word.map (embedZeroSectionSlot n k)) z :=
  rfl

/-! ### The formulas of the bounds -/

theorem plain_sum {fs : List (Blueprint.PacketFormula C)} (h : ∀ f ∈ fs, Plain f) : Plain (Blueprint.PacketFormula.sum fs) := by
  induction fs with
  | nil => exact Plain.constant 0
  | cons f fs ih =>
    exact Plain.add (h f (List.mem_cons_self ..)) (ih fun g hg => h g (List.mem_cons_of_mem _ hg))

theorem sectionFormula_sum (fs : List (Blueprint.PacketFormula C)) :
    sectionFormula (Blueprint.PacketFormula.sum fs) = Blueprint.PacketFormula.sum (fs.map sectionFormula) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [Blueprint.PacketFormula.sum, List.foldr_cons, List.map_cons, sectionFormula]
    exact congrArg (Blueprint.PacketFormula.add (sectionFormula f)) (by simpa [Blueprint.PacketFormula.sum] using ih)

/-- The term of a transition with exponent `a` and child atom `child`. -/
private theorem plain_term (sign : Bool) (j : Fin m) (a : ℝ) (child : PacketAtom C) (h : NotCutoff child) :
    Plain (Blueprint.PacketFormula.mul
      (Blueprint.PacketFormula.exp (Blueprint.PacketFormula.mul (Blueprint.PacketFormula.constant (-(a : ℂ)))
        (Blueprint.PacketFormula.exp (Blueprint.PacketFormula.atom (PacketAtom.logarithm sign j j)))))
      (Blueprint.PacketFormula.atom child)) :=
  Plain.mul (Plain.exp (Plain.mul (Plain.constant _) (Plain.exp (Plain.atom _ trivial)))) (Plain.atom _ h)

theorem plain_transition (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    Plain (Blueprint.PacketFormula.transition (C := C) sign j α terms) := by
  unfold Blueprint.PacketFormula.transition Blueprint.PacketFormula.sub Blueprint.PacketFormula.neg
  refine Plain.add (Plain.atom _ trivial) (Plain.mul (Plain.constant _) (plain_sum ?_))
  intro f hf
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
  exact plain_term sign j a _ trivial

theorem plain_backgroundTransition (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) :
    Plain (Blueprint.PacketFormula.backgroundTransition (C := C) l sign j terms) := by
  unfold Blueprint.PacketFormula.backgroundTransition Blueprint.PacketFormula.sub Blueprint.PacketFormula.neg
  refine Plain.add (Plain.atom _ trivial) (Plain.mul (Plain.constant _) (plain_sum ?_))
  intro f hf
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
  exact plain_term sign j a _ trivial

theorem plain_backgroundLabelTransition (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) : Plain (Blueprint.PacketFormula.backgroundLabelTransition (C := C) l sign j α terms) := by
  unfold Blueprint.PacketFormula.backgroundLabelTransition Blueprint.PacketFormula.sub Blueprint.PacketFormula.neg
  refine Plain.add (Plain.atom _ trivial) (Plain.mul (Plain.constant _) (plain_sum ?_))
  intro f hf
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
  exact plain_term sign j a _ trivial

theorem plain_normalization (sign : Bool) (j : Fin m) (ν : Space m) :
    Plain (Blueprint.PacketFormula.normalization (C := C) sign j ν) := by
  unfold Blueprint.PacketFormula.normalization
  refine Plain.exp (plain_sum ?_)
  intro f hf
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  exact Plain.mul (Plain.constant _) (Plain.exp (Plain.atom _ trivial))

theorem sectionFormula_transition (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    sectionFormula (Blueprint.PacketFormula.transition (C := C) sign j α terms) =
      Blueprint.PacketFormula.transition (C := sectionCore C) sign j α terms := by
  unfold Blueprint.PacketFormula.transition Blueprint.PacketFormula.sub Blueprint.PacketFormula.neg
  simp only [sectionFormula, sectionFormula_sum, List.map_map]
  rfl

theorem sectionFormula_backgroundTransition (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) :
    sectionFormula (Blueprint.PacketFormula.backgroundTransition (C := C) l sign j terms) =
      Blueprint.PacketFormula.backgroundTransition (C := sectionCore C) l sign j terms := by
  unfold Blueprint.PacketFormula.backgroundTransition Blueprint.PacketFormula.sub Blueprint.PacketFormula.neg
  simp only [sectionFormula, sectionFormula_sum, List.map_map]
  rfl

theorem sectionFormula_backgroundLabelTransition (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) :
    sectionFormula (Blueprint.PacketFormula.backgroundLabelTransition (C := C) l sign j α terms) =
      Blueprint.PacketFormula.backgroundLabelTransition (C := sectionCore C) l sign j α terms := by
  unfold Blueprint.PacketFormula.backgroundLabelTransition Blueprint.PacketFormula.sub Blueprint.PacketFormula.neg
  simp only [sectionFormula, sectionFormula_sum, List.map_map]
  rfl

theorem sectionFormula_normalization (sign : Bool) (j : Fin m) (ν : Space m) :
    sectionFormula (Blueprint.PacketFormula.normalization (C := C) sign j ν) =
      Blueprint.PacketFormula.normalization (C := sectionCore C) sign j ν := by
  unfold Blueprint.PacketFormula.normalization
  simp only [sectionFormula, sectionFormula_sum, List.map_ofFn]
  rfl

end SectionLaw

#print axioms SectionLaw.sectionFormulaEvaluation
#print axioms SectionLaw.sectionFormula_transition
#print axioms SectionLaw.sectionFormula_normalization

end Hilbert16.CleanRoom
