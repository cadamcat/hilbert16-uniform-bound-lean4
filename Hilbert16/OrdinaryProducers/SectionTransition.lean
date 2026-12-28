import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftCompare
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthCompare
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.Pending.ProjectOrdinaryDeriv
import Hilbert16.OrdinaryProducers.Pending.ProjectOrdinaryDrift
import Hilbert16.OrdinaryProducers.Pending.SectionBackgroundJets
import Hilbert16.OrdinaryProducers.Pending.SectionBackgroundRawGrowth
import Hilbert16.OrdinaryProducers.Pending.SectionBackgroundRawSide
import Hilbert16.OrdinaryProducers.Pending.SectionRawGrowth
import Hilbert16.OrdinaryProducers.Pending.SectionSideGrowth
import Hilbert16.OrdinaryProducers.SectionBounds
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionEval
import Hilbert16.OrdinaryProducers.SectionFamily
import Hilbert16.OrdinaryProducers.SectionGrowth
import Hilbert16.OrdinaryProducers.SectionJet
import Hilbert16.OrdinaryProducers.SectionPlan
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionResponse
import Hilbert16.OrdinaryProducers.SectionRoom
import Hilbert16.OrdinaryProducers.SectionSource
import Hilbert16.Retest.FormalArray
/-!
# Transition formulas along the ordinary zero section

A prefix truncation of the old tree is already a truncation of the pulled
tree. The transition formula uses only constants, raw atoms, and logarithm
atoms. Reading those atoms on the pulled core leaves the formula unchanged.
An inserted-axis coordinate becomes the constant zero, and an embedded
coordinate or derivative slot is read in the lower space. A derivative along
the inserted axis is sent to the constant zero; the transition formula does
not contain a derivative slot.

The pulled transition is evaluated on the preimage of each old neighborhood.
Its jet is the old jet of the embedded word, and the numerical remainder
bound is the old bound at that word. A controlled family whose ordinary
values lie on the zero section projects to a controlled family of the
pulled-back request, and the uniform transition travels with it.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Hilbert16.Blueprint

variable {n k : ℕ}

/-- The copied truncation is a truncation of the pulled core's tree. -/
def pullbackCore_prefixTruncation {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0} {sign : Bool} {j : Fin m} {α : Space j.val}
    {M : ℝ} (S : PrefixTruncation C.tree sign j α M) :
    PrefixTruncation (pullbackCore C).tree sign j α M :=
  pullbackCore_tree C ▸ pullbackPrefixTruncation S

/-- Read a finite formula on the pulled core. -/
def pullbackFormula {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0} :
    PacketFormula C → PacketFormula (pullbackCore C)
  | .constant c => .constant c
  | .coordinate j =>
      Fin.addCases
        (fun i : Fin (n + 1) =>
          Fin.lastCases (.constant 0)
            (fun t : Fin n => .coordinate (Fin.castAdd k t)) i)
        (fun i : Fin k => .coordinate (Fin.natAdd n i)) j
  | .atom a => .atom (pullbackAtom a)
  | .add f g => .add (pullbackFormula f) (pullbackFormula g)
  | .mul f g => .mul (pullbackFormula f) (pullbackFormula g)
  | .inv f => .inv (pullbackFormula f)
  | .exp f => .exp (pullbackFormula f)
  | .differentiate slot f =>
      let pulled := pullbackFormula f
      Fin.addCases
        (fun i : Fin (n + 1) =>
          Fin.lastCases (.constant 0)
            (fun t : Fin n => .differentiate (Fin.castAdd k t, slot.2) pulled) i)
        (fun i : Fin k => .differentiate (Fin.natAdd n i, slot.2) pulled) slot.1

theorem pullbackFormula_sum {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0} (fs : List (PacketFormula C)) :
    pullbackFormula (PacketFormula.sum fs) =
      PacketFormula.sum (fs.map pullbackFormula) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, List.map_cons, pullbackFormula]
    exact congrArg (PacketFormula.add (pullbackFormula f))
      (by simpa [PacketFormula.sum] using ih)

/-- The transition remainder on the pulled core is the pullback of the old
remainder. Child labels and logarithm atoms are unchanged. -/
theorem pullbackFormula_transition {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0} (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) :
    pullbackFormula (PacketFormula.transition (C := C) sign j α terms) =
      PacketFormula.transition (C := pullbackCore C) sign j α terms := by
  unfold PacketFormula.transition PacketFormula.sub PacketFormula.neg
  simp only [pullbackFormula, pullbackAtom]
  rw [pullbackFormula_sum]
  simp only [List.map_map]
  refine congrArg (PacketFormula.add (PacketFormula.atom (PacketAtom.raw sign ⟨j.castSucc, α⟩))) ?_
  refine congrArg (fun s => (PacketFormula.constant (-1)).mul s) ?_
  refine congrArg PacketFormula.sum ?_
  induction terms with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, Function.comp_apply, pullbackFormula, pullbackAtom, ih]

open Set Filter
open scoped Topology

theorem formula_sum_atoms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (fs : List (PacketFormula C)) (a : PacketAtom C) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ ∃ g ∈ f :: fs, a ∈ g.atoms
    simp [ih]

theorem formula_sum_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (fs : List (PacketFormula C))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x =
      List.sum (fs.map (fun f => f.eval v x)) := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.eval]
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval, List.map_cons,
      List.sum_cons]
    exact congrArg (fun t => f.eval v x + t) (by simpa [PacketFormula.sum] using ih)

theorem formula_sum_regular {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (fs : List (PacketFormula C))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).RegularAt v x ↔ ∀ f ∈ fs, f.RegularAt v x := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.RegularAt]
  | cons f fs ih =>
    change (f.RegularAt v x ∧ (PacketFormula.sum fs).RegularAt v x) ↔
      ∀ g ∈ f :: fs, g.RegularAt v x
    simp [ih]

/-- The atoms of one transition term are the current logarithm and the child raw. -/
theorem transition_term_atoms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (c : PacketAtom C) :
    c ∈ (PacketFormula.mul
        (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(a : ℂ)))
          (PacketFormula.exp (PacketFormula.atom (PacketAtom.logarithm sign j j)))))
        (PacketFormula.atom (PacketAtom.raw sign (PacketLabel.child j α a)))).atoms ↔
      c = PacketAtom.logarithm sign j j ∨
        c = PacketAtom.raw sign (PacketLabel.child j α a) := by
  simp [PacketFormula.atoms]

/-- A transition formula contains the parent raw atom and, for each retained
child, the current logarithm and that child's raw atom. -/
theorem mem_transition_atoms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) (c : PacketAtom C) :
    c ∈ (PacketFormula.transition sign j α terms).atoms ↔
      c = PacketAtom.raw sign ⟨j.castSucc, α⟩ ∨
        ∃ t ∈ terms, c = PacketAtom.logarithm sign j j ∨
          c = PacketAtom.raw sign (PacketLabel.child j α t) := by
  unfold PacketFormula.transition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.atoms, List.mem_append, List.mem_singleton, List.mem_nil_iff,
    false_or, formula_sum_atoms, List.mem_map]
  constructor
  · rintro (hc | ⟨_f, ⟨t, ht, rfl⟩, hcf⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨t, ht, (transition_term_atoms sign j α t c).1 hcf⟩
  · rintro (hc | ⟨t, ht, hc⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨_, ⟨t, ht, rfl⟩, (transition_term_atoms sign j α t c).2 hc⟩

theorem transition_term_regular {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.mul
        (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(a : ℂ)))
          (PacketFormula.exp (PacketFormula.atom (PacketAtom.logarithm sign j j)))))
        (PacketFormula.atom (PacketAtom.raw sign (PacketLabel.child j α a)))).RegularAt v x := by
  simp [PacketFormula.RegularAt]

/-- A transition has no inverse, so it is regular at every atom value. -/
theorem transition_regular {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign j α terms).RegularAt v x := by
  unfold PacketFormula.transition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.RegularAt]
  refine ⟨trivial, ⟨trivial, ?_⟩⟩
  rw [formula_sum_regular]
  intro f hf
  rw [List.mem_map] at hf
  obtain ⟨t, _, rfl⟩ := hf
  exact transition_term_regular sign j α t v x

/-- Pointwise value of a transition: the parent raw minus the weighted child raws. -/
theorem transition_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign j α terms).eval v x =
      v (PacketAtom.raw sign ⟨j.castSucc, α⟩) x +
        (-1 : ℂ) * List.sum (terms.map (fun a : ℝ =>
          Complex.exp ((-(a : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) x)) *
            v (PacketAtom.raw sign (PacketLabel.child j α a)) x)) := by
  unfold PacketFormula.transition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.eval]
  refine congrArg (fun t => v (PacketAtom.raw sign ⟨j.castSucc, α⟩) x + (-1 : ℂ) * t) ?_
  rw [formula_sum_eval]
  simp only [List.map_map]
  refine congrArg List.sum ?_
  refine List.map_congr_left ?_
  intro a _
  simp [PacketFormula.eval]

/-- Atom values that agree on the transition atoms give the same transition value. -/
theorem transition_eval_congr {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) {v w : PacketAtom C → ComplexSpace (n + k) → ℂ}
    {S : Set (ComplexSpace (n + k))}
    (hvw : ∀ c ∈ (PacketFormula.transition sign j α terms).atoms, EqOn (v c) (w c) S) :
    EqOn ((PacketFormula.transition sign j α terms).eval v)
      ((PacketFormula.transition sign j α terms).eval w) S := by
  intro x hx
  rw [transition_eval sign j α terms v x, transition_eval sign j α terms w x]
  have hparent := hvw (PacketAtom.raw sign ⟨j.castSucc, α⟩)
    ((mem_transition_atoms sign j α terms _).2 (Or.inl rfl)) hx
  rw [hparent]
  refine congrArg (fun t => w (PacketAtom.raw sign ⟨j.castSucc, α⟩) x + (-1 : ℂ) * t) ?_
  refine congrArg List.sum ?_
  refine List.map_congr_left ?_
  intro a ha
  have hlog := hvw (PacketAtom.logarithm sign j j)
    ((mem_transition_atoms sign j α terms _).2 (Or.inr ⟨a, ha, Or.inl rfl⟩)) hx
  have hraw := hvw (PacketAtom.raw sign (PacketLabel.child j α a))
    ((mem_transition_atoms sign j α terms _).2 (Or.inr ⟨a, ha, Or.inr rfl⟩)) hx
  rw [hlog, hraw]

theorem transition_terms_contDiffOn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) {W : Set (ComplexSpace (n + k))}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (hlog : ∀ t ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (v (PacketAtom.logarithm sign j j)) W)
    (hraw : ∀ t ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞)
      (v (PacketAtom.raw sign (PacketLabel.child j α t))) W) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => List.sum (terms.map (fun a : ℝ =>
      Complex.exp ((-(a : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) x)) *
        v (PacketAtom.raw sign (PacketLabel.child j α a)) x))) W := by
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

/-- On an open set where every transition atom is smooth, the transition value is smooth. -/
theorem transition_contDiffOn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) {W : Set (ComplexSpace (n + k))}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (hv : ∀ c ∈ (PacketFormula.transition sign j α terms).atoms, ContDiffOn ℝ (⊤ : ℕ∞) (v c) W) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((PacketFormula.transition sign j α terms).eval v) W := by
  have hfun : (PacketFormula.transition sign j α terms).eval v =
      fun x => v (PacketAtom.raw sign ⟨j.castSucc, α⟩) x +
        (-1 : ℂ) * List.sum (terms.map (fun a : ℝ =>
          Complex.exp ((-(a : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) x)) *
            v (PacketAtom.raw sign (PacketLabel.child j α a)) x)) := by
    funext x
    exact transition_eval sign j α terms v x
  rw [hfun]
  refine ContDiffOn.add ?_ ?_
  · exact hv (PacketAtom.raw sign ⟨j.castSucc, α⟩)
      ((mem_transition_atoms sign j α terms _).2 (Or.inl rfl))
  · have hsum := transition_terms_contDiffOn sign j α terms v
      (fun t ht => hv (PacketAtom.logarithm sign j j)
        ((mem_transition_atoms sign j α terms _).2 (Or.inr ⟨t, ht, Or.inl rfl⟩)))
      (fun t ht => hv (PacketAtom.raw sign (PacketLabel.child j α t))
        ((mem_transition_atoms sign j α terms _).2 (Or.inr ⟨t, ht, Or.inr rfl⟩)))
    simpa [smul_eq_mul] using ContDiffOn.const_smul (-1 : ℂ) hsum

/-- Read an old atom value on the zero section. -/
def sectionAtomValue {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    (v : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ) :
    PacketAtom (pullbackCore C) → ComplexSpace (n + k) → ℂ
  | .raw sign α, y => v (.raw sign α) (complexZeroSection n k y)
  | .backgroundRaw node sign α, y =>
      v (.backgroundRaw node sign α) (complexZeroSection n k y)
  | .background sign band node, y =>
      v (.background sign band node) (complexZeroSection n k y)
  | .logarithm sign band node, y =>
      v (.logarithm sign band node) (complexZeroSection n k y)
  | .cutoff c, y => v (.cutoff c) (complexZeroSection n k y)

@[simp] theorem sectionAtomValue_raw {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    (v : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ)
    (sign : Bool) (α : PacketLabel m) (y : ComplexSpace (n + k)) :
    sectionAtomValue v (PacketAtom.raw sign α) y =
      v (PacketAtom.raw sign α) (complexZeroSection n k y) := rfl

@[simp] theorem sectionAtomValue_backgroundRaw {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    (v : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ)
    (node : Fin m) (sign : Bool) (α : PacketLabel m) (y : ComplexSpace (n + k)) :
    sectionAtomValue v (PacketAtom.backgroundRaw node sign α) y =
      v (PacketAtom.backgroundRaw node sign α) (complexZeroSection n k y) := rfl

@[simp] theorem sectionAtomValue_background {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    (v : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ)
    (sign : Bool) (band node : Fin m) (y : ComplexSpace (n + k)) :
    sectionAtomValue v (PacketAtom.background sign band node) y =
      v (PacketAtom.background sign band node) (complexZeroSection n k y) := rfl

@[simp] theorem sectionAtomValue_logarithm {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    (v : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ)
    (sign : Bool) (band node : Fin m) (y : ComplexSpace (n + k)) :
    sectionAtomValue v (PacketAtom.logarithm sign band node) y =
      v (PacketAtom.logarithm sign band node) (complexZeroSection n k y) := rfl

@[simp] theorem sectionAtomValue_cutoff {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    (v : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ)
    (c : C.Cutoff) (y : ComplexSpace (n + k)) :
    sectionAtomValue v (PacketAtom.cutoff c) y =
      v (PacketAtom.cutoff c) (complexZeroSection n k y) := rfl

/-- The pulled transition, read on section atom values, is the old transition
along the zero section. -/
theorem transition_eval_section {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0} (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) (v : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ)
    (y : ComplexSpace (n + k)) :
    (PacketFormula.transition (C := pullbackCore C) sign j α terms).eval
        (sectionAtomValue v) y =
      (PacketFormula.transition (C := C) sign j α terms).eval v
        (complexZeroSection n k y) := by
  rw [transition_eval sign j α terms (sectionAtomValue v) y,
    transition_eval sign j α terms v (complexZeroSection n k y)]
  simp [sectionAtomValue_raw, sectionAtomValue_logarithm]

/-- A representative of an old transition atom is a representative of its
linear pullback on the preimage of the old neighborhood. -/
theorem pullback_transition_atom_data {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {Wreq : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) Wreq}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U)
    (vS : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ)
    {W : Set (ComplexSpace ((n + 1) + k))}
    {a0 : PacketAtom C} (r : a0.function.Representative)
    (htag : a0.function.tag r = (a0.evaluation E).lift)
    (hdom : W ⊆ a0.function.domain r)
    (hval : ∀ x, vS a0 x = a0.function.value r x) :
    ∃ r' : (pullbackAtom a0).function.Representative,
      (pullbackAtom a0).function.tag r' =
          ((pullbackAtom a0).evaluation (projectPacketEvaluation U hsec E)).lift ∧
        complexZeroSection n k ⁻¹' W ⊆ (pullbackAtom a0).function.domain r' ∧
        EqOn (sectionAtomValue vS (pullbackAtom a0))
          ((pullbackAtom a0).function.value r') (complexZeroSection n k ⁻¹' W) := by
  cases a0 <;>
    dsimp only [pullbackAtom, PacketAtom.function, pullbackCore, pullbackAtlas,
      LiftedFunction.linearPullback, sectionAtomValue] <;>
    exact ⟨r, htag, preimage_mono hdom,
      fun y _ => hval (complexZeroSection n k y)⟩

/-- An atom of the pulled transition is the pullback of an atom of the old transition. -/
theorem transition_atom_pullback {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0} (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) {a : PacketAtom (pullbackCore C)}
    (ha : a ∈ (PacketFormula.transition (C := pullbackCore C) sign j α terms).atoms) :
    ∃ a0 : PacketAtom C,
      a0 ∈ (PacketFormula.transition (C := C) sign j α terms).atoms ∧
      a = pullbackAtom a0 := by
  have hshape := (mem_transition_atoms (C := pullbackCore C) sign j α terms a).1 ha
  rcases hshape with h | ⟨t, ht, h⟩
  · subst h
    refine ⟨PacketAtom.raw sign ⟨j.castSucc, α⟩, ?_, rfl⟩
    exact (mem_transition_atoms (C := C) sign j α terms _).2 (Or.inl rfl)
  · rcases h with h | h
    · subst h
      refine ⟨PacketAtom.logarithm sign j j, ?_, rfl⟩
      exact (mem_transition_atoms (C := C) sign j α terms _).2
        (Or.inr ⟨t, ht, Or.inl rfl⟩)
    · subst h
      refine ⟨PacketAtom.raw sign (PacketLabel.child j α t), ?_, rfl⟩
      exact (mem_transition_atoms (C := C) sign j α terms _).2
        (Or.inr ⟨t, ht, Or.inr rfl⟩)

/-- The pulled transition, evaluated along the zero section.
Each jet is the old jet of the embedded word. Local representatives are the
linear pullbacks of the old representatives, on the preimage of the old
neighborhood. -/
def projectTransitionEvaluation {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {Wreq : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (U : PacketTest F (n + 1) (0 : Space (n + 1)) Wreq)
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) {D : Set ℂ}
    (ev : FormulaEvaluation E (PacketFormula.transition (C := C) sign j α terms) D) :
    FormulaEvaluation (projectPacketEvaluation U hsec E)
      (PacketFormula.transition (C := pullbackCore C) sign j α terms) D where
  atom_domains := by
    intro a ha
    obtain ⟨a0, ha0, rfl⟩ := transition_atom_pullback sign j α terms ha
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
    let formula := PacketFormula.transition (C := C) sign j α terms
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
      transition_eval_congr sign j α terms hvEq
    have hvS_smooth : ∀ a ∈ atoms, ContDiffOn ℝ (⊤ : ℕ∞) (vS a) W := by
      intro a ha
      have hspec := Classical.choose_spec (hrep a ha)
      have hvS_eq : vS a = a.function.value (Classical.choose (hrep a ha)) :=
        funext (hvS_val a ha)
      rw [hvS_eq]
      exact (a.function.smooth _).mono hspec.2.1
    have hcont : ContDiffOn ℝ (⊤ : ℕ∞) (formula.eval vS) W :=
      transition_contDiffOn sign j α terms vS hvS_smooth
    let v' := sectionAtomValue vS
    refine ⟨W', v', hW', hzIn, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨a0, ha0, rfl⟩ := transition_atom_pullback sign j α terms ha
      have hspec := Classical.choose_spec (hrep a0 ha0)
      exact pullback_transition_atom_data hsec E vS (Classical.choose (hrep a0 ha0))
        hspec.1 hspec.2.1 (hvS_val a0 ha0)
    · intro x _
      exact transition_regular (C := pullbackCore C) sign j α terms v' x
    · intro word
      rw [hjet (embedZeroSectionWord n k word),
        complexIndependentJet_eqOn _ hW hEvalEq hzW,
        projectPacketTest_input U hsec z]
      have hsecEval :
          (PacketFormula.transition (C := pullbackCore C) sign j α terms).eval v' =
            fun y => formula.eval vS (L y) := by
        funext y
        simpa [v', L, formula] using transition_eval_section sign j α terms vS y
      rw [hsecEval]
      exact (complexIndependentJet_zeroSection_on word hW hcont hW'
        (mapsTo_preimage L W) hzIn).symm

theorem projectTransitionEvaluation_jet {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {Wreq : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (U : PacketTest F (n + 1) (0 : Space (n + 1)) Wreq)
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) {D : Set ℂ}
    (ev : FormulaEvaluation E (PacketFormula.transition (C := C) sign j α terms) D)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (projectTransitionEvaluation U hsec E sign j α terms ev).jet word z =
      ev.jet (embedZeroSectionWord n k word) z := rfl

/-- The pulled transition keeps the old remainder bound at the embedded word. -/
theorem projectTransition_estimate {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {C : PacketCore Tag F (n + 1) 0}
    {Wreq : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) Wreq ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (tr : UniformTransition A E t H K) (i : ι)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (pullbackPacketRequest Wreq).derivatives) {z : ℂ}
    (hz : z ∈ (projectPacketTest (A.test i) (hsec i)).admittedRegion H t.sign t.band .fringe) :
    ‖(projectTransitionEvaluation (A.test i) (hsec i) (E i) t.sign t.band t.prefixValues
        tr.truncation.terms.toList (tr.evaluation i)).jet word z‖ ≤
      K * Real.exp (-t.budget *
        (((projectPacketTest (A.test i) (hsec i)).geometry.determination t.sign t.band).scale
          t.band z).re) := by
  have hgeom : (projectPacketTest (A.test i) (hsec i)).geometry = (A.test i).geometry := rfl
  have hold := tr.estimate i (embedZeroSectionWord n k word)
    (embedWord_mem_of_pullback Wreq hw) z hz
  have hjet := projectTransitionEvaluation_jet (A.test i) (hsec i) (E i) t.sign t.band
    t.prefixValues tr.truncation.terms.toList (tr.evaluation i) word z
  simp only [hjet, hgeom]
  exact hold

/-- A controlled family on the zero section projects to the pulled-back request.
Paths, thresholds and angular geometry are copied. Each ordinary jet bound is
the bound already known for the retained coordinate. -/
def sectionControlledTests {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z))) :
    ControlledPacketTests F (0 : Space n) (pullbackPacketRequest W) ι where
  test i := projectPacketTest (A.test i) (hsec i)
  ordinary_forward_strip := A.ordinary_forward_strip
  ordinary_room_width := A.ordinary_room_width
  anchorFloor := A.anchorFloor
  anchor_floor := A.anchor_floor
  startFloor := A.startFloor
  start_floor := A.start_floor
  polylogBound := A.polylogBound
  polylog_bound := A.polylog_bound
  bufferBound := A.bufferBound
  buffer_bound := A.buffer_bound
  free_rules := A.free_rules
  cap_control := A.cap_control
  commonBound := A.commonBound
  commonBound_positive := A.commonBound_positive
  smallJets := A.smallJets
  threshold := A.threshold
  logarithm_comparisons := A.logarithm_comparisons
  speed_comparisons := A.speed_comparisons
  gap_comparisons := A.gap_comparisons
  speed_gap_comparisons := A.speed_gap_comparisons
  comparisons_diverge := by
    intro i e he
    have hpath : (projectPacketTest (A.test i) (hsec i)).path = (A.test i).path := rfl
    rw [hpath]
    exact A.comparisons_diverge i e he
  ordinary_jet_bound := by
    intro i j a ha u hu
    have huU : (u : ℂ) ∈ (A.test i).ordinary.domain := by
      simpa [projectPacketTest, projectOrdinaryTest] using hu
    have hfun :
        (fun v =>
          ((projectPacketTest (A.test i) (hsec i)).ordinary.real_reference v j : ℂ)) =
          fun v => ((A.test i).ordinary.real_reference v j.castSucc : ℂ) := by
      funext v
      rfl
    rw [hfun]
    exact A.ordinary_jet_bound i j.castSucc a ha u huU
  positive_jet_small := by
    intro L i j a ha hN u hu
    have huU : (u : ℂ) ∈ (A.test i).ordinary.domain := by
      simpa [projectPacketTest, projectOrdinaryTest] using hu
    have hfun :
        (fun v =>
          ((projectPacketTest (A.test i) (hsec i)).ordinary.real_reference v j : ℂ)) =
          fun v => ((A.test i).ordinary.real_reference v j.castSucc : ℂ) := by
      funext v
      rfl
    rw [hfun]
    exact A.positive_jet_small L i j.castSucc a ha hN u huU
  backgroundControl := A.backgroundControl
  background_domain := by
    intro i sign j l
    have hgeom : (projectPacketTest (A.test i) (hsec i)).geometry = (A.test i).geometry := rfl
    rw [hgeom]
    exact A.background_domain i sign j l
  background_value := by
    intro i sign j l
    have hgeom : (projectPacketTest (A.test i) (hsec i)).geometry = (A.test i).geometry := rfl
    rw [hgeom]
    exact A.background_value i sign j l
  background_reference := by
    intro i sign j l u
    have hpath : (projectPacketTest (A.test i) (hsec i)).path = (A.test i).path := rfl
    rw [hpath]
    exact A.background_reference i sign j l u
  background_bound := A.background_bound
  geometry_bound := by
    intro i
    have hgeom : (projectPacketTest (A.test i) (hsec i)).geometry = (A.test i).geometry := rfl
    rw [hgeom]
    exact A.geometry_bound i
  geometry_error := A.geometry_error
  geometry_error_bound := by
    intro i u
    have hgeom : (projectPacketTest (A.test i) (hsec i)).geometry = (A.test i).geometry := rfl
    rw [hgeom]
    exact A.geometry_error_bound i u
  ordinary_room_growth :=
    OrdinaryRoomGrowth.of_deriv_le A.ordinary_room_growth _ A.threshold id A.bufferBound
      A.buffer_bound 1 0 zero_le_one le_rfl (fun _ _ _ _ hz _ => hz) (fun _ _ _ _ _ h => h)
      (fun i sign j z hz _ _ => le_add_of_le_of_nonneg
        ((projectOrdinaryTest_deriv_le (A.test i).ordinary z
          ((A.test i).room_ordinary_range hz).1).trans (one_mul _).symm.le) le_rfl)
      (fun _ _ _ _ _ _ => le_rfl) (fun _ => le_rfl)
  ordinary_room_drift :=
    OrdinaryRoomDrift.of_le A.ordinary_room_drift _ id 1 zero_le_one (fun _ _ _ _ hz _ => hz)
      (fun i _ _ z _ _ => (projectOrdinaryTest_drift_le (A.test i).ordinary z z.re).trans
        (one_mul _).symm.le) (fun _ => le_rfl)
  ordinary_derivative_taylor := A.ordinary_derivative_taylor.coordinates
    (fun _ _ _ => Set.Subset.rfl) le_rfl
    (fun _ j => Or.inl ⟨j.castSucc, rfl, rfl⟩)
  individual_return := by
    intro W0 hW hb i
    have hpre : IsOpen (realOrdinaryProjection n ⁻¹' W0) :=
      hW.preimage (realOrdinaryProjection n).continuous
    have h0 : (0 : Space (n + 1)) ∈ realOrdinaryProjection n ⁻¹' W0 := by
      rw [mem_preimage, realOrdinaryProjection_zero]
      exact hb
    obtain ⟨start, hstart⟩ := A.individual_return _ hpre h0 i
    refine ⟨start, ?_⟩
    intro u hu
    have href : (projectPacketTest (A.test i) (hsec i)).ordinary.real_reference u =
        realOrdinaryProjection n ((A.test i).ordinary.real_reference u) := by
      funext j
      have hcomp :
          (projectPacketTest (A.test i) (hsec i)).ordinary.real_reference u j =
            (A.test i).ordinary.real_reference u j.castSucc := rfl
      exact hcomp.trans
        (realOrdinaryProjection_apply n ((A.test i).ordinary.real_reference u) j).symm
    rw [href]
    exact hstart u hu

/-- The pulled transition is a uniform transition of the projected family.
The truncation is the old child set, each jet is the old jet of the embedded
word, and the remainder bound is the old bound. -/
def projectUniformTransition {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {C : PacketCore Tag F (n + 1) 0}
    {Wreq : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) Wreq ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (tr : UniformTransition A E t H K) :
    UniformTransition (sectionControlledTests A hsec)
      (fun i => projectPacketEvaluation (A.test i) (hsec i) (E i)) t H K where
  truncation := pullbackCore_prefixTruncation tr.truncation
  truncation_terms := tr.truncation_terms
  evaluation i :=
    projectTransitionEvaluation (A.test i) (hsec i) (E i) t.sign t.band t.prefixValues
      tr.truncation.terms.toList (tr.evaluation i)
  estimate := by
    intro i word hw z hz
    exact projectTransition_estimate A E hsec tr i word hw hz

/-- A requested source atom of the pulled core is the pullback of the same
constructor. A logarithm or a cutoff is not a requested source. -/
def projectedRequestedSource
    {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E)
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    (hvis : ∀ i, EmbeddedCutoffJetsVisible (E i))
    (i : ι) (sign : Bool) (j : Fin m)
    (a : PacketAtom (pullbackCore C))
    (hreq : RequestedSourceObject (pullbackPacketRequest W) sign j a)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (pullbackPacketRequest W).derivatives)
    (direction : DefectDirection (n + k)) :
    SourceDecomposition (projectPacketEvaluation (A.test i) (hsec i) (E i))
      sign j a word direction B.threshold := by
  cases a with
  | raw s α =>
    exact projectUniformSources A E B hsec hvis i (.raw s α) hreq hw direction
  | backgroundRaw node s α =>
    exact projectUniformSources A E B hsec hvis i (.backgroundRaw node s α) hreq hw direction
  | background s band node =>
    exact projectUniformSources A E B hsec hvis i (.background s band node) hreq hw direction
  | logarithm _ _ _ =>
    exact False.elim <| by
      rcases hreq with ⟨_, ha, _⟩ | ⟨_, ha⟩ | ⟨_, _, ha, _⟩
      all_goals nomatch ha
  | cutoff _ =>
    exact False.elim <| by
      rcases hreq with ⟨_, ha, _⟩ | ⟨_, ha⟩ | ⟨_, _, ha, _⟩
      all_goals nomatch ha

/-- Uniform bounds of the projected family. Growth, safe columns and transitions
do not use cutoff visibility. Source lists do: every charged cutoff jet of each
evaluation meets an embedded slot. -/
def projectUniformPacketBounds
    {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E)
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    (hvis : ∀ i, EmbeddedCutoffJetsVisible (E i)) :
    UniformPacketBounds (sectionControlledTests A hsec)
      (fun i => projectPacketEvaluation (A.test i) (hsec i) (E i)) where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  coverage := B.coverage
  comparisons_diverge := by
    intro i e he
    have hpath : ((sectionControlledTests A hsec).test i).path = (A.test i).path := rfl
    simpa [hpath] using B.comparisons_diverge i e he
  raw_growth := by
    intro i sign j α word hw z hz
    exact projectUniform_raw_growth A E B hsec i sign j α hw hz
  side_growth := by
    intro i sign j α word hw z hz hdem
    exact projectUniform_side_growth A E B hsec i sign j α hw hz hdem
  background_raw_growth := by
    intro i sign j α l hback word hw z hz hwin hdem
    exact projectUniform_background_raw_growth A E B hsec i sign j α l hback hw hz hwin hdem
  background_raw_side := by
    intro i sign j α l hback word hw z hz hwin hdem
    exact projectUniform_background_raw_side A E B hsec i sign j α l hback hw hz hwin hdem
  background_jets := projectUniform_background_jets A E B hsec
  safe_columns := by
    intro i a hstart hready
    exact projectUniform_safe_columns A E B hsec i a hstart hready
  transition := by
    intro t ht
    have ht' : t ∈ W.transitions := by simpa [pullbackPacketRequest] using ht
    exact projectUniformTransition A E hsec (B.transition t ht')
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join := by
    intro i sign j hj l z hz hready
    exact projectUniform_background_join A E B hsec i sign j hj l z hz hready
  background_fringe := by
    intro i sign j hj l z hz hready
    exact projectUniform_background_fringe A E B hsec i sign j hj l z hz hready
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources i sign j a hreq word hw direction :=
    projectedRequestedSource A E B hsec hvis i sign j a hreq word hw direction
  source_count := by
    intro i sign j a ha word hw direction
    cases a with
    | raw s α =>
      exact projectUniformSources_count A E B hsec hvis i (.raw s α) ha hw direction
    | backgroundRaw node s α =>
      exact projectUniformSources_count A E B hsec hvis i
        (.backgroundRaw node s α) ha hw direction
    | background s band node =>
      exact projectUniformSources_count A E B hsec hvis i
        (.background s band node) ha hw direction
    | logarithm _ _ _ =>
      rcases ha with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩
      all_goals nomatch h
    | cutoff _ =>
      rcases ha with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩
      all_goals nomatch h
  source_precision := by
    intro i sign j a ha word hw direction q
    cases a with
    | raw s α =>
      exact projectUniformSources_precision A E B hsec hvis i (.raw s α) ha hw direction q
    | backgroundRaw node s α =>
      exact projectUniformSources_precision A E B hsec hvis i
        (.backgroundRaw node s α) ha hw direction q
    | background s band node =>
      exact projectUniformSources_precision A E B hsec hvis i
        (.background s band node) ha hw direction q
    | logarithm _ _ _ =>
      rcases ha with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩
      all_goals nomatch h
    | cutoff _ =>
      rcases ha with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩
      all_goals nomatch h
  source_prefactor := by
    intro i sign j a ha word hw direction q
    cases a with
    | raw s α =>
      exact projectUniformSources_prefactor A E B hsec hvis i (.raw s α) ha hw direction q
    | backgroundRaw node s α =>
      exact projectUniformSources_prefactor A E B hsec hvis i
        (.backgroundRaw node s α) ha hw direction q
    | background s band node =>
      exact projectUniformSources_prefactor A E B hsec hvis i
        (.background s band node) ha hw direction q
    | logarithm _ _ _ =>
      rcases ha with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩
      all_goals nomatch h
    | cutoff _ =>
      rcases ha with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩
      all_goals nomatch h
  source_cost_lower := by
    intro i sign j a ha word hw direction q
    cases a with
    | raw s α =>
      exact projectUniformSources_costLower A E B hsec hvis i (.raw s α) ha hw direction q
    | backgroundRaw node s α =>
      exact projectUniformSources_costLower A E B hsec hvis i
        (.backgroundRaw node s α) ha hw direction q
    | background s band node =>
      exact projectUniformSources_costLower A E B hsec hvis i
        (.background s band node) ha hw direction q
    | logarithm _ _ _ =>
      rcases ha with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩
      all_goals nomatch h
    | cutoff _ =>
      rcases ha with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩
      all_goals nomatch h

#print axioms pullbackCore_prefixTruncation
#print axioms pullbackFormula
#print axioms pullbackFormula_sum
#print axioms pullbackFormula_transition
#print axioms transition_eval
#print axioms transition_eval_section
#print axioms transition_contDiffOn
#print axioms projectTransitionEvaluation
#print axioms projectTransitionEvaluation_jet
#print axioms projectTransition_estimate
#print axioms sectionControlledTests
#print axioms projectUniformTransition
#print axioms projectedRequestedSource
#print axioms projectUniformPacketBounds

end Hilbert16.OrdinaryProducers
