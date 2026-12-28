import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.OrdinaryPacketPackages.Sharp.Formulas
import Hilbert16.OrdinaryPacketPackages.Sharp.Logistic
/-!
# Uniform bounds on the sharp core

Raw, background and logarithm evaluations are unchanged, so every growth and
transition estimate is the old one. A cutoff source keeps its value, cost,
precision and band data and is charged to the global logistic cutoff, whose
one-slot jet in its real direction never vanishes; its support therefore lies
in the new region.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {t₀ : Tag} {e : Fin (n + k)}

/-! ### Formulas without cutoffs -/

theorem cutoffFree_constant (z : ℂ) : CutoffFree (PacketFormula.constant (C := C) z) := by
  intro a ha
  simp [PacketFormula.atoms] at ha

theorem cutoffFree_atom {a : PacketAtom C} (ha : ∀ c, a ≠ .cutoff c) :
    CutoffFree (PacketFormula.atom a) := by
  intro a' h
  rw [List.mem_singleton.mp h]
  exact ha

theorem CutoffFree.add {f g : PacketFormula C} (hf : CutoffFree f) (hg : CutoffFree g) :
    CutoffFree (.add f g) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  exacts [hf a h, hg a h]

theorem CutoffFree.mul {f g : PacketFormula C} (hf : CutoffFree f) (hg : CutoffFree g) :
    CutoffFree (.mul f g) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  exacts [hf a h, hg a h]

theorem CutoffFree.exp {f : PacketFormula C} (hf : CutoffFree f) : CutoffFree (.exp f) := hf

theorem CutoffFree.sub {f g : PacketFormula C} (hf : CutoffFree f) (hg : CutoffFree g) :
    CutoffFree (PacketFormula.sub f g) :=
  hf.add ((cutoffFree_constant _).mul hg)

theorem cutoffFree_extracted {sign : Bool} {j : Fin m} (a : ℝ) (x : PacketAtom C)
    (hx : ∀ c, x ≠ .cutoff c) :
    CutoffFree (PacketFormula.mul
      (.exp (.mul (.constant (-(a : ℂ))) (.exp (.atom (.logarithm sign j j)))))
      (.atom x)) :=
  (((cutoffFree_constant _).mul (cutoffFree_atom (fun _ h => by cases h)).exp).exp).mul
    (cutoffFree_atom hx)

theorem cutoffFree_normalization (sign : Bool) (j : Fin m) (ν : Space m) :
    CutoffFree (PacketFormula.normalization (C := C) sign j ν) := by
  refine CutoffFree.exp (cutoffFree_sum fun f hf => ?_)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  exact (cutoffFree_constant _).mul (cutoffFree_atom (fun _ h => by cases h)).exp

theorem cutoffFree_transition (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    CutoffFree (PacketFormula.transition (C := C) sign j α terms) := by
  refine (cutoffFree_atom (fun _ h => by cases h)).sub (cutoffFree_sum fun f hf => ?_)
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hf
  exact cutoffFree_extracted a _ (fun _ h => by cases h)

theorem cutoffFree_backgroundTransition (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) :
    CutoffFree (PacketFormula.backgroundTransition (C := C) l sign j terms) := by
  refine (cutoffFree_atom (fun _ h => by cases h)).sub (cutoffFree_sum fun f hf => ?_)
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hf
  exact cutoffFree_extracted a _ (fun _ h => by cases h)

theorem cutoffFree_backgroundLabelTransition (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    CutoffFree (PacketFormula.backgroundLabelTransition (C := C) l sign j α terms) := by
  refine (cutoffFree_atom (fun _ h => by cases h)).sub (cutoffFree_sum fun f hf => ?_)
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hf
  exact cutoffFree_extracted a _ (fun _ h => by cases h)

theorem sharpFormula_normalization (sign : Bool) (j : Fin m) (ν : Space m) :
    sharpFormula (t₀ := t₀) (e := e) (PacketFormula.normalization (C := C) sign j ν) =
      PacketFormula.normalization sign j ν := by
  simp only [PacketFormula.normalization]
  change PacketFormula.exp (sharpFormula (PacketFormula.sum _)) = _
  rw [sharpFormula_sum, List.map_ofFn]
  rfl

theorem sharpFormula_transition (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    sharpFormula (t₀ := t₀) (e := e) (PacketFormula.transition (C := C) sign j α terms) =
      PacketFormula.transition sign j α terms := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg]
  change PacketFormula.add _ (PacketFormula.mul _ (sharpFormula (PacketFormula.sum _))) = _
  rw [sharpFormula_sum, List.map_map]
  rfl

theorem sharpFormula_backgroundTransition (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : List ℝ) :
    sharpFormula (t₀ := t₀) (e := e)
        (PacketFormula.backgroundTransition (C := C) l sign j terms) =
      PacketFormula.backgroundTransition l sign j terms := by
  simp only [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg]
  change PacketFormula.add _ (PacketFormula.mul _ (sharpFormula (PacketFormula.sum _))) = _
  rw [sharpFormula_sum, List.map_map]
  rfl

theorem sharpFormula_backgroundLabelTransition (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    sharpFormula (t₀ := t₀) (e := e)
        (PacketFormula.backgroundLabelTransition (C := C) l sign j α terms) =
      PacketFormula.backgroundLabelTransition l sign j α terms := by
  simp only [PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg]
  change PacketFormula.add _ (PacketFormula.mul _ (sharpFormula (PacketFormula.sum _))) = _
  rw [sharpFormula_sum, List.map_map]
  rfl

/-- Change the formula of an evaluation along an equality, keeping the jets. -/
def castFormula {b' : Space n} {C' : PacketCore Tag F n b'} {R' : PacketRequest m n k b'}
    {T : PacketTest F n b' R'} {E : PacketEvaluation C' T} {f g : PacketFormula C'} {D : Set ℂ}
    (h : f = g) (V : FormulaEvaluation E f D) : FormulaEvaluation E g D where
  atom_domains := h ▸ V.atom_domains
  jet := V.jet
  local_formula := h ▸ V.local_formula

/-! ### Sources -/

/-- A source mechanism of the old core, charged to the global cutoff. -/
def sharpMechanism {j : Fin m} : SourceMechanism C j → SourceMechanism (sharpCore C t₀ e) j
  | .cutoff _ node earlier dependent child_later cosine later =>
      .cutoff () node earlier dependent child_later cosine later
  | .join node earlier => .join node earlier

variable {R : PacketRequest m n k b} {T : PacketTest F n b R}

theorem sharpMechanism_baseline {j : Fin m} (μ : SourceMechanism C j) (sign : Bool) :
    (sharpMechanism (t₀ := t₀) (e := e) μ).baseline sign T = μ.baseline sign T := by
  cases μ with
  | cutoff r node hr hd hl cos hc => cases cos <;> rfl
  | join i hi => rfl

theorem sharpMechanism_joinIndex {j : Fin m} (μ : SourceMechanism C j) :
    (sharpMechanism (t₀ := t₀) (e := e) μ).joinIndex = μ.joinIndex := by
  cases μ <;> rfl

theorem region_subset_sharpMechanism {j : Fin m} (μ : SourceMechanism C j)
    (E : PacketEvaluation C T) (sign : Bool) :
    μ.region E sign ⊆ (sharpMechanism (t₀ := t₀) (e := e) μ).region (sharpEvaluation E) sign := by
  cases μ with
  | cutoff r node hr hd hl cos hc =>
    intro z _
    exact ⟨trivial, (e, false), complexIndependentJet_sigmoidCutoff_ne e (T.input z)⟩
  | join i hi => exact fun z hz => hz

/-- An old source, charged to the global cutoff. -/
def sharpSource {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) : PacketSource (sharpEvaluation (t₀ := t₀) (e := e) E) sign j H where
  mechanism := sharpMechanism S.mechanism
  value := S.value
  support := S.support.trans (region_subset_sharpMechanism S.mechanism E sign)
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := by
    intro z hz hr hv
    rw [sharpMechanism_baseline]
    exact S.cost_comparison z hz hr hv
  cost_positive := S.cost_positive
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := S.estimate

theorem sharpAtom_evaluation_eq (E : PacketEvaluation C T) (a : PacketAtom C)
    (ha : ∀ c, a ≠ .cutoff c) (word : List (ComplexDerivativeSlot (n + k)))
    (d : DefectDirection (n + k)) :
    liftedDefect ((sharpAtom (t₀ := t₀) (e := e) a).evaluation (sharpEvaluation E)) word d =
      liftedDefect (a.evaluation E) word d := by
  cases a with
  | cutoff c => exact absurd rfl (ha c)
  | _ => rfl

/-- A non-cutoff atom is demanded on the sharp core exactly where it is demanded on the old core.
Source: 03-separation.tex:115–147,174–205. -/
theorem sharpAtom_sourceRegion {H : RateThreshold m} {sign : Bool} {j : Fin m}
    (a : PacketAtom C) (ha : ∀ c, a ≠ .cutoff c) :
    T.sourceRegion H sign j (sharpAtom (t₀ := t₀) (e := e) a) = T.sourceRegion H sign j a := by
  cases a with
  | cutoff c => exact absurd rfl (ha c)
  | _ => rfl

/-- A source decomposition of an old non-cutoff atom on the sharp core. -/
def sharpDecomposition {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {a : PacketAtom C}
    {word : List (ComplexDerivativeSlot (n + k))} {d : DefectDirection (n + k)}
    {H : RateThreshold m} (S : SourceDecomposition E sign j a word d H)
    (ha : ∀ c, a ≠ .cutoff c) :
    SourceDecomposition (sharpEvaluation (t₀ := t₀) (e := e) E) sign j (sharpAtom a) word d H where
  count := S.count
  source q := sharpSource (S.source q)
  atom_domain := by
    rw [sharpAtom_domain E a ha, sharpAtom_sourceRegion a ha]
    exact S.atom_domain
  exact_sum := by
    intro z hz
    rw [sharpAtom_sourceRegion a ha] at hz
    rw [sharpAtom_evaluation_eq E a ha]
    exact S.exact_sum z hz
  root_count := S.root_count

theorem requested_of_sharp {sign : Bool} {j : Fin m} {a : PacketAtom C}
    (h : RequestedSourceObject (C := sharpCore C t₀ e) R sign j (sharpAtom a)) :
    RequestedSourceObject R sign j a := by
  cases a with
  | raw s α =>
    rcases h with ⟨α', h, hl⟩ | ⟨l, h⟩ | ⟨l, α', h, hl⟩
    · cases h; exact Or.inl ⟨α', rfl, hl⟩
    · cases h
    · cases h
  | backgroundRaw l s α =>
    rcases h with ⟨α', h, hl⟩ | ⟨l', h⟩ | ⟨l', α', h, hl⟩
    · cases h
    · cases h
    · cases h; exact Or.inr (Or.inr ⟨_, _, rfl, hl⟩)
  | background s j' l =>
    rcases h with ⟨α', h, hl⟩ | ⟨l', h⟩ | ⟨l', α', h, hl⟩
    · cases h
    · cases h; exact Or.inr (Or.inl ⟨_, rfl⟩)
    · cases h
  | logarithm s j' l =>
    rcases h with ⟨α', h, hl⟩ | ⟨l', h⟩ | ⟨l', α', h, hl⟩ <;> cases h
  | cutoff c =>
    rcases h with ⟨α', h, hl⟩ | ⟨l', h⟩ | ⟨l', α', h, hl⟩ <;> cases h

theorem requested_not_logarithm {sign : Bool} {j : Fin m} {s : Bool} {j' l : Fin m}
    (h : RequestedSourceObject (C := sharpCore C t₀ e) R sign j (.logarithm s j' l)) : False := by
  rcases h with ⟨α', h, hl⟩ | ⟨l', h⟩ | ⟨l', α', h, hl⟩ <;> cases h

theorem requested_not_cutoff {sign : Bool} {j : Fin m} {c : Unit}
    (h : RequestedSourceObject (C := sharpCore C t₀ e) R sign j (.cutoff c)) : False := by
  rcases h with ⟨α', h, hl⟩ | ⟨l', h⟩ | ⟨l', α', h, hl⟩ <;> cases h

end Hilbert16.OrdinaryPacketPackages
