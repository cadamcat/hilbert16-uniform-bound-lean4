import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ItemGuardCore
/-! # Copies of packet estimates to one layer of fixed item domains

Every formula, cutoff, source and bound of a core is kept when fixed item domains
are added to it. The core is a variable here, so each copy compares one layer of
domain lists only. Copies to several layers are compositions of these copies.

Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:46–77,95–127,245–313,407–429.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial.ItemGuard
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem growthAt (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R L : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {H : RateThreshold m} {K : ℝ} (P : PacketLabelGrowthAt T E L H K) :
    PacketLabelGrowthAt T (fun i => itemGuardEvaluation C X (E i)) L H K where
  raw_growth := P.raw_growth
  side_growth := P.side_growth
  background_raw_growth := P.background_raw_growth
  background_raw_side := P.background_raw_side

theorem growth (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R L : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {K : ℝ} (P : PacketLabelGrowth T E L K) :
    PacketLabelGrowth T (fun i => itemGuardEvaluation C X (E i)) L K :=
  P.imp (fun _ h => ⟨h.1, growthAt C X h.2⟩)

theorem safeColumn (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {H : RateThreshold m} {K u : ℝ}
    (P : SafeColumn E H K u) : SafeColumn (itemGuardEvaluation C X E) H K u where
  growth := P.growth
  entering := P.entering
  background_growth := P.background_growth
  background_entering := P.background_entering

def mechanism (C : PacketCore Tag F n b) (X : ItemDomainLists m n b) {j : Fin m} :
    SourceMechanism C j → SourceMechanism (itemGuardCore C X) j
  | .cutoff c r hr hd hl cos hc => .cutoff c r hr hd hl cos hc
  | .join r hr => .join r hr

theorem mechanism_baseline (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool) {j : Fin m}
    (M : SourceMechanism C j) :
    (mechanism C X M).baseline sign T = M.baseline sign T := by
  cases M with
  | cutoff c r hr hd hl cos hc => cases cos <;> rfl
  | join r hr => rfl

theorem mechanism_region (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) {j : Fin m}
    (M : SourceMechanism C j) :
    (mechanism C X M).region (itemGuardEvaluation C X E) sign =
      M.region E sign := by
  cases M <;> rfl

def source (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) : PacketSource (itemGuardEvaluation C X E) sign j H where
  mechanism := mechanism C X S.mechanism
  value := S.value
  support := by rw [mechanism_region]; exact S.support
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := by simpa only [mechanism_baseline] using S.cost_comparison
  cost_positive := S.cost_positive
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := S.estimate

def atomIndex (C : PacketCore Tag F n b) (X : ItemDomainLists m n b) :
    PacketAtom C → PacketAtom (itemGuardCore C X)
  | .raw sign label => .raw sign label
  | .backgroundRaw node sign label => .backgroundRaw node sign label
  | .background sign band node => .background sign band node
  | .logarithm sign band node => .logarithm sign band node
  | .cutoff c => .cutoff c

def originalAtomIndex (C : PacketCore Tag F n b) (X : ItemDomainLists m n b) :
    PacketAtom (itemGuardCore C X) → PacketAtom C
  | .raw sign label => .raw sign label
  | .backgroundRaw node sign label => .backgroundRaw node sign label
  | .background sign band node => .background sign band node
  | .logarithm sign band node => .logarithm sign band node
  | .cutoff c => .cutoff c

def formula (C : PacketCore Tag F n b) (X : ItemDomainLists m n b) :
    PacketFormula C → PacketFormula (itemGuardCore C X)
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .atom a => .atom (atomIndex C X a)
  | .add f g => .add (formula C X f) (formula C X g)
  | .mul f g => .mul (formula C X f) (formula C X g)
  | .inv f => .inv (formula C X f)
  | .exp f => .exp (formula C X f)
  | .differentiate slot f => .differentiate slot (formula C X f)

theorem formula_atoms (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (f : PacketFormula C) :
    (formula C X f).atoms =
      f.atoms.map (atomIndex C X) := by
  induction f with
  | constant _ =>
    simp only [formula, PacketFormula.atoms, List.map_nil]
  | coordinate _ =>
    simp only [formula, PacketFormula.atoms, List.map_nil]
  | atom _ =>
    simp only [formula, PacketFormula.atoms,
      List.map_cons, List.map_nil]
  | add _ _ ihf ihg =>
    simp only [formula, PacketFormula.atoms, ihf, ihg,
      List.map_append]
  | mul _ _ ihf ihg =>
    simp only [formula, PacketFormula.atoms, ihf, ihg,
      List.map_append]
  | inv _ ih =>
    simp only [formula, PacketFormula.atoms, ih]
  | exp _ ih =>
    simp only [formula, PacketFormula.atoms, ih]
  | differentiate _ _ ih =>
    simp only [formula, PacketFormula.atoms, ih]

theorem atom_domain (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (a : PacketAtom C) :
    (atomIndex C X a).domain (itemGuardEvaluation C X E) =
      a.domain E := by
  cases a <;> rfl

theorem formula_domains (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (f : PacketFormula C) {D : Set ℂ}
    (V : FormulaEvaluation E f D) :
    ∀ a ∈ (formula C X f).atoms,
      D ⊆ a.domain (itemGuardEvaluation C X E) := by
  intro a ha
  rw [formula_atoms] at ha
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
  rw [atom_domain C X E a0]
  exact V.atom_domains a0 ha0

theorem atom_roundtrip (C : PacketCore Tag F n b) (X : ItemDomainLists m n b) (a : PacketAtom C) :
    originalAtomIndex C X (atomIndex C X a) = a := by
  cases a <;> rfl

theorem formula_mem_atoms (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (a : PacketAtom (itemGuardCore C X)) (f : PacketFormula C)
    (ha : a ∈ (formula C X f).atoms) :
    originalAtomIndex C X a ∈ f.atoms := by
  induction f with
  | constant _ =>
    simp only [formula, PacketFormula.atoms] at ha
    cases ha
  | coordinate _ =>
    simp only [formula, PacketFormula.atoms] at ha
    cases ha
  | atom a' =>
    simp only [formula, PacketFormula.atoms,
      List.mem_singleton] at ha ⊢
    rw [ha]
    exact atom_roundtrip C X a'
  | add f g ihf ihg =>
    simp only [formula, PacketFormula.atoms,
      List.mem_append] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (ihf ha)
    · exact Or.inr (ihg ha)
  | mul f g ihf ihg =>
    simp only [formula, PacketFormula.atoms,
      List.mem_append] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (ihf ha)
    · exact Or.inr (ihg ha)
  | inv f ih =>
    simp only [formula, PacketFormula.atoms] at ha ⊢
    exact ih ha
  | exp f ih =>
    simp only [formula, PacketFormula.atoms] at ha ⊢
    exact ih ha
  | differentiate _ f ih =>
    simp only [formula, PacketFormula.atoms] at ha ⊢
    exact ih ha

theorem formula_eval (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (v0 : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula C) (x : ComplexSpace (n + k)) :
    (formula C X f).eval
        (fun a => v0 (originalAtomIndex C X a)) x =
      f.eval v0 x := by
  induction f generalizing x with
  | constant _ => rfl
  | coordinate _ => rfl
  | atom a =>
    dsimp only [formula, PacketFormula.eval]
    rw [atom_roundtrip]
  | add f g ihf ihg =>
    simp only [formula, PacketFormula.eval]
    rw [ihf x, ihg x]
  | mul f g ihf ihg =>
    simp only [formula, PacketFormula.eval]
    rw [ihf x, ihg x]
  | inv f ih =>
    simp only [formula, PacketFormula.eval]
    rw [ih x]
  | exp f ih =>
    simp only [formula, PacketFormula.eval]
    rw [ih x]
  | differentiate _ f ih =>
    simp only [formula, PacketFormula.eval]
    rw [funext ih]

theorem formula_regular (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (v0 : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula C) (x : ComplexSpace (n + k)) :
    (formula C X f).RegularAt
        (fun a => v0 (originalAtomIndex C X a)) x ↔
      f.RegularAt v0 x := by
  induction f with
  | constant _ => rfl
  | coordinate _ => rfl
  | atom _ => rfl
  | add f g ihf ihg =>
    simp only [formula, PacketFormula.RegularAt]
    exact and_congr ihf ihg
  | mul f g ihf ihg =>
    simp only [formula, PacketFormula.RegularAt]
    exact and_congr ihf ihg
  | inv f ih =>
    simp only [formula, PacketFormula.RegularAt]
    exact and_congr ih (by rw [formula_eval C X v0 f x])
  | exp f ih =>
    simp only [formula, PacketFormula.RegularAt]
    exact ih
  | differentiate _ f ih =>
    simp only [formula, PacketFormula.RegularAt]
    exact ih

theorem atom_representatives (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T)
    (a : PacketAtom (itemGuardCore C X))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (W : Set (ComplexSpace (n + k)))
    (h : ∃ r : (originalAtomIndex C X a).function.Representative,
      (originalAtomIndex C X a).function.tag r = ((originalAtomIndex C X a).evaluation E).lift ∧
      W ⊆ (originalAtomIndex C X a).function.domain r ∧
      Set.EqOn (v (originalAtomIndex C X a)) ((originalAtomIndex C X a).function.value r) W) :
    ∃ r : a.function.Representative,
      a.function.tag r = (a.evaluation (itemGuardEvaluation C X E)).lift ∧
      W ⊆ a.function.domain r ∧
      Set.EqOn (v (originalAtomIndex C X a)) (a.function.value r) W := by
  cases a <;> exact h

theorem formula_local (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (f : PacketFormula C) {D : Set ℂ}
    (V : FormulaEvaluation E f D) :
    ∀ z ∈ D,
      ∃ (W : Set (ComplexSpace (n + k)))
        (v : PacketAtom (itemGuardCore C X) → ComplexSpace (n + k) → ℂ),
        IsOpen W ∧ T.input z ∈ W ∧
        (∀ a ∈ (formula C X f).atoms,
          ∃ r : a.function.Representative,
            a.function.tag r = (a.evaluation (itemGuardEvaluation C X E)).lift ∧
              W ⊆ a.function.domain r ∧ Set.EqOn (v a) (a.function.value r) W) ∧
        (∀ x ∈ W, (formula C X f).RegularAt v x) ∧
        ∀ word, V.jet word z = complexIndependentJet word
          ((formula C X f).eval v) (T.input z) := by
  intro z hz
  obtain ⟨W, v, hW, hzW, hreps, hreg, hjet⟩ := V.local_formula z hz
  refine ⟨W, fun a => v (originalAtomIndex C X a), hW, hzW, ?_, ?_, ?_⟩
  · intro a ha
    have ha0 : originalAtomIndex C X a ∈ f.atoms :=
      formula_mem_atoms C X a f ha
    exact atom_representatives C X E a v W (hreps _ ha0)
  · intro x hx
    exact (formula_regular C X v f x).mpr (hreg x hx)
  · intro word
    rw [hjet word]
    rw [funext (formula_eval C X v f)]

def formulaEvaluation (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {f : PacketFormula C} {D : Set ℂ}
    (V : FormulaEvaluation E f D) :
    FormulaEvaluation (itemGuardEvaluation C X E) (formula C X f) D where
  atom_domains := formula_domains C X E f V
  jet := V.jet
  local_formula := formula_local C X E f V

lemma formula_sum (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (fs : List (PacketFormula C)) :
    (formula C X (PacketFormula.sum fs)) =
      PacketFormula.sum (fs.map fun f => formula C X f) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    calc
      (formula C X (PacketFormula.sum (f :: fs)))
          = (formula C X (PacketFormula.add f (PacketFormula.sum fs))) := rfl
      _ = PacketFormula.add (formula C X f)
            ((formula C X (PacketFormula.sum fs))) := rfl
      _ = PacketFormula.add (formula C X f)
            (PacketFormula.sum (fs.map fun g => formula C X g)) := by
          rw [ih]
      _ = PacketFormula.sum ((f :: fs).map fun g => formula C X g) := rfl

lemma formula_sub (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (f g : PacketFormula C) :
    (formula C X (f.sub g)) =
      (formula C X f).sub (formula C X g) := rfl

lemma formula_exp (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (f : PacketFormula C) :
    (formula C X (PacketFormula.exp f)) =
      PacketFormula.exp (formula C X f) := rfl

theorem formula_named (C : PacketCore Tag F n b) (X : ItemDomainLists m n b) :
    (∀ sign j ν,
      (formula C X (PacketFormula.normalization (C := C) sign j ν)) =
        PacketFormula.normalization (C := itemGuardCore C X) sign j ν) ∧
    (∀ sign j α terms,
      (formula C X (PacketFormula.transition (C := C) sign j α terms)) =
        PacketFormula.transition (C := itemGuardCore C X) sign j α terms) ∧
    (∀ l sign j terms,
      (formula C X (PacketFormula.backgroundTransition (C := C) l sign j terms)) =
        PacketFormula.backgroundTransition (C := itemGuardCore C X) l sign j terms) ∧
    (∀ l sign j α terms,
      (formula C X (PacketFormula.backgroundLabelTransition (C := C) l sign j α terms)) =
        PacketFormula.backgroundLabelTransition (C := itemGuardCore C X) l sign j α terms) := by
  refine ⟨fun sign j ν => ?_, fun sign j α terms => ?_, fun l sign j terms => ?_,
    fun l sign j α terms => ?_⟩
  · unfold PacketFormula.normalization
    rw [formula_exp, formula_sum, List.map_ofFn]
    rfl
  · unfold PacketFormula.transition
    rw [formula_sub, formula_sum, List.map_map]
    rfl
  · unfold PacketFormula.backgroundTransition
    rw [formula_sub, formula_sum, List.map_map]
    rfl
  · unfold PacketFormula.backgroundLabelTransition
    rw [formula_sub, formula_sum, List.map_map]
    rfl

def transition (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (U : UniformTransition T E t H K) :
    UniformTransition T (fun i => itemGuardEvaluation C X (E i)) t H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := fun i =>
    let V := formulaEvaluation C X (U.evaluation i)
    { atom_domains := (formula_named C X).2.1 t.sign t.band t.prefixValues
        U.truncation.terms.toList ▸ V.atom_domains
      jet := V.jet
      local_formula := (formula_named C X).2.1 t.sign t.band t.prefixValues
        U.truncation.terms.toList ▸ V.local_formula }
  estimate := U.estimate

theorem requestedOriginal (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (R : PacketRequest m n k b) (sign : Bool) (j : Fin m)
    (a : PacketAtom (itemGuardCore C X))
    (ha : RequestedSourceObject R sign j a) :
    RequestedSourceObject R sign j (originalAtomIndex C X a) := by
  rcases ha with ⟨α, h, hm⟩ | ⟨l, h⟩ | ⟨l, α, h, hm⟩
  · exact Or.inl ⟨α, congrArg (originalAtomIndex C X) h, hm⟩
  · exact Or.inr (Or.inl ⟨l, congrArg (originalAtomIndex C X) h⟩)
  · exact Or.inr (Or.inr ⟨l, α, congrArg (originalAtomIndex C X) h, hm⟩)

def decomposition (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {a : PacketAtom (itemGuardCore C X)}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m}
    (S : SourceDecomposition E sign j (originalAtomIndex C X a) word direction H) :
    SourceDecomposition (itemGuardEvaluation C X E) sign j a word direction H where
  count := S.count
  source := fun q => source C X (S.source q)
  atom_domain := by
    have hd : a.domain (itemGuardEvaluation C X E) =
        (originalAtomIndex C X a).domain E := by cases a <;> rfl
    rw [hd]
    intro z hz
    exact S.atom_domain (by cases a <;> exact hz)
  exact_sum := by
    have he : liftedDefect (a.evaluation (itemGuardEvaluation C X E)) word direction =
        liftedDefect ((originalAtomIndex C X a).evaluation E) word direction := by
      cases a <;> rfl
    intro z hz
    rw [he]
    exact S.exact_sum z (by cases a <;> exact hz)
  root_count := S.root_count

theorem decomposition_count (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {a : PacketAtom (itemGuardCore C X)}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m}
    (S : SourceDecomposition E sign j (originalAtomIndex C X a) word direction H) :
    (decomposition C X (a := a) S).count = S.count := rfl

theorem decomposition_source (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {a : PacketAtom (itemGuardCore C X)}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m}
    (S : SourceDecomposition E sign j (originalAtomIndex C X a) word direction H)
    (q : Fin (decomposition C X (a := a) S).count) :
    (decomposition C X (a := a) S).source q =
      source C X (S.source (Fin.cast (decomposition_count C X (a := a) S) q)) := rfl

def uniformBounds (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    (B : UniformPacketBounds T E) :
    UniformPacketBounds T (fun i => itemGuardEvaluation C X (E i)) where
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
    (fun _ hu => ⟨hu.1, safeColumn C X hu.2⟩)
  transition := fun t ht => transition C X (B.transition t ht)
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
    decomposition C X (B.sources i sign j (originalAtomIndex C X a)
      (requestedOriginal C X R sign j a ha) word hw direction)
  source_count := fun i sign j a ha word hw direction =>
    B.source_count i sign j (originalAtomIndex C X a)
      (requestedOriginal C X R sign j a ha) word hw direction
  source_precision := fun i sign j a ha word hw direction q =>
    B.source_precision i sign j (originalAtomIndex C X a)
      (requestedOriginal C X R sign j a ha) word hw direction q
  source_prefactor := fun i sign j a ha word hw direction q =>
    B.source_prefactor i sign j (originalAtomIndex C X a)
      (requestedOriginal C X R sign j a ha) word hw direction q
  source_cost_lower := fun i sign j a ha word hw direction q =>
    B.source_cost_lower i sign j (originalAtomIndex C X a)
      (requestedOriginal C X R sign j a ha) word hw direction q

def originalSourceIndex (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {B : UniformPacketBounds T E}
    (q : PacketSourceIndex (uniformBounds C X B)) : PacketSourceIndex B where
  member := q.member
  sign := q.sign
  band := q.band
  atom := originalAtomIndex C X q.atom
  requested := requestedOriginal C X R q.sign q.band q.atom q.requested
  word := q.word
  word_requested := q.word_requested
  direction := q.direction
  index := q.index

theorem activeOriginal (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {B : UniformPacketBounds T E}
    (q : PacketSourceIndex (uniformBounds C X B)) :
    q.active ⊆ (originalSourceIndex C X q).active := by
  intro z hz
  have orig : (T.test q.member).SourceDemandAt (originalAtomIndex C X q.atom) z := by
    have old : (T.test q.member).SourceDemandAt q.atom z := hz.1.2
    generalize q.atom = a at old ⊢
    cases a <;> exact old
  exact ⟨⟨hz.1.1,orig⟩,hz.2⟩

def originalMechanism (C : PacketCore Tag F n b) (X : ItemDomainLists m n b) {j : Fin m} :
    SourceMechanism (itemGuardCore C X) j → SourceMechanism C j
  | .cutoff c r hr hd hl cos hc => .cutoff c r hr hd hl cos hc
  | .join r hr => .join r hr

theorem mechanism_indices (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {j : Fin m} (M : SourceMechanism C j) :
    originalMechanism C X (mechanism C X M) = M ∧
    (mechanism C X M).joinIndex = M.joinIndex := by
  cases M <;> exact ⟨rfl, rfl⟩

theorem sourceIndex_joinIndex (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {B : UniformPacketBounds T E}
    (q : PacketSourceIndex (uniformBounds C X B)) :
    q.term.mechanism.joinIndex = (originalSourceIndex C X q).term.mechanism.joinIndex :=
  (mechanism_indices C X (originalSourceIndex C X q).term.mechanism).2

theorem sourceIndex_cutoff (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {B : UniformPacketBounds T E}
    (q : PacketSourceIndex (uniformBounds C X B))
    {c r hr hd hl cos hc}
    (hmech : q.term.mechanism = SourceMechanism.cutoff c r hr hd hl cos hc) :
    (originalSourceIndex C X q).term.mechanism =
      originalMechanism C X (SourceMechanism.cutoff c r hr hd hl cos hc) :=
  (mechanism_indices C X (originalSourceIndex C X q).term.mechanism).1.symm.trans
    (congrArg (originalMechanism C X) hmech)

def fixedLossData (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {U : UniformPacketBounds T E} (D : FixedSourceLossData T E U) :
    FixedSourceLossData T (fun i => itemGuardEvaluation C X (E i))
      (uniformBounds C X U) where
  normalization := fun i sign r hr =>
    let V := formulaEvaluation C X (D.normalization i sign r hr)
    { atom_domains := (formula_named C X).1 sign r.band r.exponent ▸ V.atom_domains
      jet := V.jet
      local_formula := (formula_named C X).1 sign r.band r.exponent ▸ V.local_formula }
  joinWeight := D.joinWeight
  joinWeight_nonnegative := D.joinWeight_nonnegative
  joinReserve := D.joinReserve
  joinReserve_positive := D.joinReserve_positive
  joinReserve_lt_one := D.joinReserve_lt_one
  join_precision_room := fun q j h => D.join_precision_room (originalSourceIndex C X q) j
    ((sourceIndex_joinIndex C X q).symm.trans h)

theorem numerical_copy_cost_large (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (uniformBounds C X U)) z, z ∈ s.active →
    H.Ready (T.test s.member).path z.re → 1 ≤ epsilon * s.term.cost z :=
  fun q z hz hready =>
    B.cost_large (originalSourceIndex C X q) z (activeOriginal C X q hz) hready

theorem numerical_copy_cutoff_raw_loss (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (uniformBounds C X U)),
    s.term.mechanism.joinIndex = none → ∀ sign α,
    ∀ word ∈ R.derivatives, ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
    (T.test s.member).MainLossDemandAt R sign α z → z ∈ ((fun i => itemGuardEvaluation C X (E i)) s.member).lossDomain sign α →
      logPlusNorm ((((fun i => itemGuardEvaluation C X (E i)) s.member).raw sign α).jet word z) ≤
        epsilon * s.term.cost z + K :=
  fun q hjoin sign α word hw z hz hready hα hdom =>
    B.cutoff_raw_loss (originalSourceIndex C X q)
      ((sourceIndex_joinIndex C X q).symm.trans hjoin)
      sign α word hw z (activeOriginal C X q hz) hready hα hdom

theorem numerical_copy_cutoff_background_raw_loss (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (uniformBounds C X U)),
    s.term.mechanism.joinIndex = none → ∀ sign (j : Fin m) (α : Space j.val) l,
    RequestedBackgroundLabel R sign j α l → ∀ word ∈ R.derivatives, ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
    (T.test s.member).BackgroundDemandAt R l sign ⟨j.castSucc,α⟩ z →
    z ∈ ((fun i => itemGuardEvaluation C X (E i)) s.member).backgroundRawDomain l sign ⟨j.castSucc, α⟩ →
      logPlusNorm ((((fun i => itemGuardEvaluation C X (E i)) s.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
        epsilon * s.term.cost z + K :=
  fun q hjoin sign j α l hl word hw z hz hready use hdom =>
    B.cutoff_background_raw_loss (originalSourceIndex C X q)
      ((sourceIndex_joinIndex C X q).symm.trans hjoin)
      sign j α l hl word hw z (activeOriginal C X q hz) hready use hdom

theorem numerical_copy_cutoff_background_loss (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (uniformBounds C X U)),
    s.term.mechanism.joinIndex = none → ∀ l word, word ∈ R.derivatives →
    ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
      logPlusNorm ((((fun i => itemGuardEvaluation C X (E i)) s.member).background s.sign s.band l).jet word z) ≤
        epsilon * s.term.cost z + K :=
  fun q hjoin l word hw z hz hready =>
    B.cutoff_background_loss (originalSourceIndex C X q)
      ((sourceIndex_joinIndex C X q).symm.trans hjoin)
      l word hw z (activeOriginal C X q hz) hready

theorem numerical_copy_cutoff_rule_loss (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (uniformBounds C X U)),
    ∀ c r hr hd hl cos hc,
      s.term.mechanism = SourceMechanism.cutoff c r hr hd hl cos hc →
      ∀ word ∈ R.derivatives, ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
        logPlusNorm ((((fun i => itemGuardEvaluation C X (E i)) s.member).cutoff c).jet word z) ≤
          epsilon * s.term.cost z + K :=
  fun q c r hr hd hl cos hc hmech word hw z hz hready =>
    B.cutoff_rule_loss (originalSourceIndex C X q) c r hr hd hl cos hc
      (sourceIndex_cutoff C X q hmech) word hw z (activeOriginal C X q hz) hready

theorem numerical_copy_cutoff_normalization_loss (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (uniformBounds C X U)),
    s.term.mechanism.joinIndex = none → ∀ r (hr : r ∈ R.normalizations), r.band = s.band →
    ∀ word ∈ R.derivatives, ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
      logPlusNorm (((fixedLossData C X D).normalization s.member s.sign r hr).jet word z) ≤
        epsilon * s.term.cost z + K :=
  fun q hjoin r hr hband word hw z hz hready =>
    B.cutoff_normalization_loss (originalSourceIndex C X q)
      ((sourceIndex_joinIndex C X q).symm.trans hjoin)
      r hr hband word hw z (activeOriginal C X q hz) hready

theorem numerical_copy_cutoff_scale_loss (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (uniformBounds C X U)),
    s.term.mechanism.joinIndex = none → ∀ sign (j l : Fin m), j ≤ l → ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
    z ∈ ((T.test s.member).geometry.room sign j).domain →
      |(((T.test s.member).geometry.determination sign j).scale l z).re| +
          logPlusNorm (((T.test s.member).geometry.determination sign j).scale l z) ≤
        epsilon * s.term.cost z + K :=
  fun q hjoin sign j l hjl z hz hready hroom =>
    B.cutoff_scale_loss (originalSourceIndex C X q)
      ((sourceIndex_joinIndex C X q).symm.trans hjoin)
      sign j l hjl z (activeOriginal C X q hz) hready hroom

theorem numerical_copy_join_normalization_loss (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (uniformBounds C X U)) j,
    s.term.mechanism.joinIndex = some j → ∀ r (hr : r ∈ R.normalizations), r.band = j →
    ∀ word ∈ R.derivatives, ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
      z ∈ ((T.test s.member).geometry.room s.sign j).collar →
      logPlusNorm (((fixedLossData C X D).normalization s.member s.sign r hr).jet word z) ≤
        (fixedLossData C X D).joinWeight * (((T.test s.member).geometry.determination s.sign j).scale j z).re +
          epsilon * (T.test s.member).path.joinCost j z.re + K :=
  fun q j hjoin r hr hband word hw z hz hready hcol =>
    B.join_normalization_loss (originalSourceIndex C X q) j
      ((sourceIndex_joinIndex C X q).symm.trans hjoin)
      r hr hband word hw z (activeOriginal C X q hz) hready hcol

theorem numerical_copy_later_join_normalization_loss (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (uniformBounds C X U)) j,
    s.term.mechanism.joinIndex = some j → ∀ r (hr : r ∈ R.normalizations), j < r.band →
    ∀ word ∈ R.derivatives, ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
      z ∈ ((T.test s.member).geometry.room s.sign r.band).domain →
      logPlusNorm (((fixedLossData C X D).normalization s.member s.sign r hr).jet word z) ≤
        epsilon * (T.test s.member).path.joinCost j z.re + K :=
  fun q j hjoin r hr hlt word hw z hz hready hdom =>
    B.later_join_normalization_loss (originalSourceIndex C X q) j
      ((sourceIndex_joinIndex C X q).symm.trans hjoin)
      r hr hlt word hw z (activeOriginal C X q hz) hready hdom

theorem numerical_copy_join_factor_loss (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    ∀ (s : PacketSourceIndex (uniformBounds C X U)) j,
    s.term.mechanism.joinIndex = some j → ∀ z ∈ s.active, H.Ready (T.test s.member).path z.re →
      JoinFactorsBoundedAt T (fun i => itemGuardEvaluation C X (E i)) s.member j z
        (epsilon * (T.test s.member).path.joinCost j z.re + K) :=
  fun q j hjoin z hz hready =>
    B.join_factor_loss (originalSourceIndex C X q) j
      ((sourceIndex_joinIndex C X q).symm.trans hjoin)
      z (activeOriginal C X q hz) hready

theorem numericalLoss (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds T E U D epsilon K H) :
    NumericalSourceLossBounds T (fun i => itemGuardEvaluation C X (E i))
      (uniformBounds C X U) (fixedLossData C X D) epsilon K H where
  cost_large := numerical_copy_cost_large C X B
  cutoff_raw_loss := numerical_copy_cutoff_raw_loss C X B
  cutoff_background_raw_loss := numerical_copy_cutoff_background_raw_loss C X B
  cutoff_background_loss := numerical_copy_cutoff_background_loss C X B
  cutoff_rule_loss := numerical_copy_cutoff_rule_loss C X B
  cutoff_normalization_loss := numerical_copy_cutoff_normalization_loss C X B
  cutoff_scale_loss := numerical_copy_cutoff_scale_loss C X B
  join_normalization_loss := numerical_copy_join_normalization_loss C X B
  later_join_normalization_loss := numerical_copy_later_join_normalization_loss C X B
  join_factor_loss := numerical_copy_join_factor_loss C X B

theorem lossEvent (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    (h : FixedSourceLossEvent T E U D) :
    FixedSourceLossEvent T (fun i => itemGuardEvaluation C X (E i))
      (uniformBounds C X U) (fixedLossData C X D) := by
  intro epsilon hε
  obtain ⟨K₀, H₀, hallowed, htail⟩ := h epsilon hε
  refine ⟨K₀, H₀, hallowed, ?_⟩
  intro K H hK hH
  obtain ⟨hKnn, hbounds⟩ := htail K H hK hH
  exact ⟨hKnn, fun hcmp => numericalLoss C X (hbounds hcmp)⟩

def backgroundTransition (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundTransition T E l sign j M H K) :
    UniformBackgroundTransition T (fun i => itemGuardEvaluation C X (E i))
      l sign j M H K where
  truncation := U.truncation
  cutoff_positive := U.cutoff_positive
  truncation_terms := U.truncation_terms
  evaluation := fun i =>
    let V := formulaEvaluation C X (U.evaluation i)
    { atom_domains := (formula_named C X).2.2.1 l sign j U.truncation.terms.toList ▸ V.atom_domains
      jet := V.jet
      local_formula := (formula_named C X).2.2.1 l sign j U.truncation.terms.toList ▸ V.local_formula }
  estimate := U.estimate
  zero_child := U.zero_child

def backgroundLabelTransition (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    {l : Fin m} {sign : Bool} {j : Fin m} {α : Space j.val}
    {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundLabelTransition T E l sign j α M H K) :
    UniformBackgroundLabelTransition T (fun i => itemGuardEvaluation C X (E i))
      l sign j α M H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := fun i =>
    let V := formulaEvaluation C X (U.evaluation i)
    { atom_domains := (formula_named C X).2.2.2 l sign j α U.truncation.terms.toList ▸ V.atom_domains
      jet := V.jet
      local_formula := (formula_named C X).2.2.2 l sign j α U.truncation.terms.toList ▸ V.local_formula }
  estimate := U.estimate

def differentiatedBounds (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)}
    (B : DifferentiatedPacketBounds T E) :
    DifferentiatedPacketBounds T (fun i => itemGuardEvaluation C X (E i)) where
  toUniformPacketBounds := uniformBounds C X B.toUniformPacketBounds
  fixedSourceLossData := fixedLossData C X B.fixedSourceLossData
  sourceLossEvent := lossEvent C X B.sourceLossEvent
  background_transition := fun l sign j t ht matchAt => backgroundTransition C X (B.background_transition l sign j t ht matchAt)
  background_label_transition := fun l sign j α t ht hα hreq =>
    backgroundLabelTransition C X (B.background_label_transition l sign j α t ht hα hreq)
  differentiated_background_join := B.differentiated_background_join

/-- The copied bounds use the same finite truncation at every transition. -/
theorem differentiatedBounds_transition (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)} (B : DifferentiatedPacketBounds T E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) :
    ((differentiatedBounds C X B).transition t ht).truncation = (B.transition t ht).truncation := rfl

/-- The copied bounds use the same finite truncation at every background transition. -/
theorem differentiatedBounds_background (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)} (B : DifferentiatedPacketBounds T E)
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (matchAt : t.Matches sign j 0) :
    ((differentiatedBounds C X B).background_transition l sign j t ht matchAt).truncation =
      (B.background_transition l sign j t ht matchAt).truncation := rfl

/-- Forget one layer of item domains on the flags of a test. -/
def originalFlag (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagEvaluation (itemGuardCore C X) T) : PacketFlagEvaluation C T :=
  { E with lift := E.lift }

theorem originalFlag_lift (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagEvaluation (itemGuardCore C X) T) : (originalFlag C X E).lift = E.lift := rfl

/-- Copy a response to the core with one more layer of item domains: the family,
its angles, contours, thresholds and lifts are the same.
Source: 03-separation.tex:78–105,132–147; 04-calculus.tex:93–109,245–313. -/
def response (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation (itemGuardCore C X) (T.test i)}
    (P : FlagPacketResponse T (fun i => originalFlag C X (seed i))) : FlagPacketResponse T seed where
  family := P.family
  evaluation := fun i => itemGuardEvaluation C X (P.evaluation i)
  bounds := differentiatedBounds C X P.bounds
  same_inputs := P.same_inputs
  domain_subset := P.domain_subset
  side_weight := P.side_weight
  side_power := P.side_power
  epsilon := P.epsilon
  contours := P.contours
  side_defining := P.side_defining
  cutoff_overlap := P.cutoff_overlap
  threshold := P.threshold
  threshold_expressions := P.threshold_expressions
  seed_coverage := P.seed_coverage
  retained_threshold_expressions := P.retained_threshold_expressions
  family_threshold_expressions := P.family_threshold_expressions
  family_ready := P.family_ready
  family_logarithm := P.family_logarithm
  full_forward_ray := P.full_forward_ray
  lifts := P.lifts

theorem response_transition_truncation (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation (itemGuardCore C X) (T.test i)}
    (P : FlagPacketResponse T (fun i => originalFlag C X (seed i)))
    (t : TransitionRequest m) (ht : t ∈ R.transitions) :
    ((response C X P).bounds.transition t ht).truncation =
      (P.bounds.transition t ht).truncation := rfl

theorem response_background_truncation (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation (itemGuardCore C X) (T.test i)}
    (P : FlagPacketResponse T (fun i => originalFlag C X (seed i)))
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (matchAt : t.Matches sign j 0) :
    ((response C X P).bounds.background_transition l sign j t ht matchAt).truncation =
      (P.bounds.background_transition l sign j t ht matchAt).truncation := rfl

theorem response_growth (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation (itemGuardCore C X) (T.test i)}
    (P : FlagPacketResponse T (fun i => originalFlag C X (seed i)))
    {L : PacketRequest m n k b} {K : ℝ} (label : PacketLabelGrowth P.family P.evaluation L K) :
    PacketLabelGrowth (response C X P).family (response C X P).evaluation L K :=
  growth C X label

/-- **Planned responses pass to one more layer of item domains.** The families, their rooms,
the finite truncations of the plan and the request-dependent growth are the same.
Source: 03-separation.tex:91–112,174–205; 04-calculus.tex:46–77,95–127,245–313,407–452. -/
theorem plannedResponses (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (P : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (rooms : ∀ (R : PacketRequest m n k b) (ι' : Type),
      ControlledPacketTests F b (P R).working ι' → Prop)
    (g : PacketRequest m n k b → ℝ)
    (h : ∃ resp : ∀ (R : PacketRequest m n k b) (ι' : Type)
        (A' : ControlledPacketTests F b (P R).working ι'),
        A'.Covers (P R).comparisons → rooms R ι' A' →
        ∀ E : ∀ i, PacketFlagEvaluation C (A'.test i), FlagPacketResponse A' E,
      (∀ R ι' A' h hr E t ht, ((resp R ι' A' h hr E).bounds.transition t ht).truncation =
        (P R).truncation t ht) ∧
      (∀ R ι' A' h hr E l sign j t ht matchAt,
        ((resp R ι' A' h hr E).bounds.background_transition l sign j t ht matchAt).truncation =
          (P R).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ R ι' A' h hr E (L' : PacketRequest m n k b), L'.GrowthExtension R →
        PacketLabelGrowth (resp R ι' A' h hr E).family (resp R ι' A' h hr E).evaluation L' (g L'))) :
    ∃ resp : ∀ (R : PacketRequest m n k b) (ι' : Type)
        (A' : ControlledPacketTests F b (itemGuardPlan X (P R)).working ι'),
        A'.Covers (itemGuardPlan X (P R)).comparisons → rooms R ι' A' →
        ∀ E : ∀ i, PacketFlagEvaluation (itemGuardCore C X) (A'.test i), FlagPacketResponse A' E,
      (∀ R ι' A' h hr E t ht, ((resp R ι' A' h hr E).bounds.transition t ht).truncation =
        (itemGuardPlan X (P R)).truncation t ht) ∧
      (∀ R ι' A' h hr E l sign j t ht matchAt,
        ((resp R ι' A' h hr E).bounds.background_transition l sign j t ht matchAt).truncation =
          (itemGuardPlan X (P R)).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ R ι' A' h hr E (L' : PacketRequest m n k b), L'.GrowthExtension R →
        PacketLabelGrowth (resp R ι' A' h hr E).family (resp R ι' A' h hr E).evaluation L' (g L')) := by
  obtain ⟨resp, htr, hbg, hgrow⟩ := h
  exact ⟨fun R ι' A' h hr E => response C X (resp R ι' A' h hr (fun i => originalFlag C X (E i))),
    fun R ι' A' h hr E t ht => htr R ι' A' h hr (fun i => originalFlag C X (E i)) t ht,
    fun R ι' A' h hr E l sign j t ht matchAt =>
      hbg R ι' A' h hr (fun i => originalFlag C X (E i)) l sign j t ht matchAt,
    fun R ι' A' h hr E L' hL' =>
      response_growth C X (resp R ι' A' h hr (fun i => originalFlag C X (E i)))
        (hgrow R ι' A' h hr (fun i => originalFlag C X (E i)) L' hL')⟩

end Hilbert16.FramePolynomial.ItemGuard
