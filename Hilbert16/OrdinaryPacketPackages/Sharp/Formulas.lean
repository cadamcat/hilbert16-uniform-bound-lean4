import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
/-!
# Formula evaluations on the sharp core

A formula without cutoff atoms has the same atoms, the same local
representatives and the same jets on the core with the global logistic cutoff.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {t₀ : Tag} {e : Fin (n + k)}

/-- No atom of the formula is a cutoff. -/
def CutoffFree (f : PacketFormula C) : Prop :=
  ∀ a ∈ f.atoms, ∀ c, a ≠ .cutoff c

/-- Atom values of the old core as atom values of the sharp core. -/
def sharpValues {X : Type} (v : PacketAtom C → X) (x₀ : X) :
    PacketAtom (sharpCore C t₀ e) → X
  | .raw sign α => v (.raw sign α)
  | .backgroundRaw l sign α => v (.backgroundRaw l sign α)
  | .background sign j l => v (.background sign j l)
  | .logarithm sign j l => v (.logarithm sign j l)
  | .cutoff _ => x₀

theorem sharpValues_sharpAtom {X : Type} (v : PacketAtom C → X) (x₀ : X) (a : PacketAtom C)
    (ha : ∀ c, a ≠ .cutoff c) :
    sharpValues (t₀ := t₀) (e := e) v x₀ (sharpAtom a) = v a := by
  cases a with
  | cutoff c => exact absurd rfl (ha c)
  | _ => rfl

theorem sharpFormula_atoms (f : PacketFormula C) :
    (sharpFormula (t₀ := t₀) (e := e) f).atoms = f.atoms.map sharpAtom := by
  induction f with
  | constant => rfl
  | coordinate => rfl
  | atom a => rfl
  | add f g hf hg => simp [sharpFormula, PacketFormula.atoms, hf, hg]
  | mul f g hf hg => simp [sharpFormula, PacketFormula.atoms, hf, hg]
  | inv f hf => simpa [sharpFormula, PacketFormula.atoms] using hf
  | exp f hf => simpa [sharpFormula, PacketFormula.atoms] using hf
  | differentiate s f hf => simpa [sharpFormula, PacketFormula.atoms] using hf

theorem cutoffFree_add {f g : PacketFormula C} (h : CutoffFree (.add f g)) :
    CutoffFree f ∧ CutoffFree g :=
  ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩

theorem cutoffFree_mul {f g : PacketFormula C} (h : CutoffFree (.mul f g)) :
    CutoffFree f ∧ CutoffFree g :=
  ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩

theorem sharpFormula_eval (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x₀ : ComplexSpace (n + k) → ℂ)
    (f : PacketFormula C) (hf : CutoffFree f) :
    (sharpFormula (t₀ := t₀) (e := e) f).eval (sharpValues v x₀) = f.eval v := by
  induction f with
  | constant => rfl
  | coordinate => rfl
  | atom a => exact sharpValues_sharpAtom v x₀ a (hf a (List.mem_singleton_self a))
  | add f g hf' hg' =>
    obtain ⟨h1, h2⟩ := cutoffFree_add hf
    funext x
    simp only [PacketFormula.eval, sharpFormula, hf' h1, hg' h2]
  | mul f g hf' hg' =>
    obtain ⟨h1, h2⟩ := cutoffFree_mul hf
    funext x
    simp only [PacketFormula.eval, sharpFormula, hf' h1, hg' h2]
  | inv f hf' =>
    funext x
    simp only [PacketFormula.eval, sharpFormula, hf' hf]
  | exp f hf' =>
    funext x
    simp only [PacketFormula.eval, sharpFormula, hf' hf]
  | differentiate s f hf' =>
    simp only [PacketFormula.eval, sharpFormula, hf' hf]

theorem sharpFormula_regular (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x₀ : ComplexSpace (n + k) → ℂ) (f : PacketFormula C) (hf : CutoffFree f)
    (x : ComplexSpace (n + k)) :
    (sharpFormula (t₀ := t₀) (e := e) f).RegularAt (sharpValues v x₀) x ↔ f.RegularAt v x := by
  induction f generalizing x with
  | constant => rfl
  | coordinate => rfl
  | atom a => rfl
  | add f g hf' hg' =>
    obtain ⟨h1, h2⟩ := cutoffFree_add hf
    simp only [PacketFormula.RegularAt, sharpFormula, hf' h1, hg' h2]
  | mul f g hf' hg' =>
    obtain ⟨h1, h2⟩ := cutoffFree_mul hf
    simp only [PacketFormula.RegularAt, sharpFormula, hf' h1, hg' h2]
  | inv f hf' =>
    simp only [PacketFormula.RegularAt, sharpFormula, hf' hf, sharpFormula_eval v x₀ f hf]
  | exp f hf' => simp only [PacketFormula.RegularAt, sharpFormula, hf' hf]
  | differentiate s f hf' => simp only [PacketFormula.RegularAt, sharpFormula, hf' hf]

variable {R : PacketRequest m n k b} {T : PacketTest F n b R}

theorem sharpAtom_domain (E : PacketEvaluation C T) (a : PacketAtom C) (ha : ∀ c, a ≠ .cutoff c) :
    (sharpAtom (t₀ := t₀) (e := e) a).domain (sharpEvaluation E) = a.domain E := by
  cases a with
  | cutoff c => exact absurd rfl (ha c)
  | _ => rfl

/-- A formula evaluation without cutoff atoms on the sharp core. -/
def sharpFormulaEvaluation (E : PacketEvaluation C T) (f : PacketFormula C) (hf : CutoffFree f)
    {D : Set ℂ} (V : FormulaEvaluation E f D) :
    FormulaEvaluation (sharpEvaluation (t₀ := t₀) (e := e) E) (sharpFormula f) D where
  atom_domains := by
    intro a' ha'
    rw [sharpFormula_atoms] at ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    rw [sharpAtom_domain E a (hf a ha)]
    exact V.atom_domains a ha
  jet := V.jet
  local_formula := by
    intro z hz
    obtain ⟨W, v, hW, hzW, hrep, hreg, hjet⟩ := V.local_formula z hz
    refine ⟨W, sharpValues v 0, hW, hzW, ?_, fun x hx =>
      (sharpFormula_regular v 0 f hf x).mpr (hreg x hx), ?_⟩
    · intro a' ha'
      rw [sharpFormula_atoms] at ha'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨r, htag, hWr, heq⟩ := hrep a ha
      have hc := hf a ha
      cases a with
      | cutoff c => exact absurd rfl (hc c)
      | _ => exact ⟨r, htag, hWr, heq⟩
    · intro word
      rw [sharpFormula_eval v 0 f hf]
      exact hjet word

theorem cutoffFree_sum {fs : List (PacketFormula C)} (h : ∀ f ∈ fs, CutoffFree f) :
    CutoffFree (PacketFormula.sum fs) := by
  induction fs with
  | nil => intro a ha; simp [PacketFormula.sum, PacketFormula.atoms] at ha
  | cons f fs ih =>
    intro a ha
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h f List.mem_cons_self a ha
    · exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) a ha

theorem sharpFormula_sum (fs : List (PacketFormula C)) :
    sharpFormula (t₀ := t₀) (e := e) (PacketFormula.sum fs) =
      PacketFormula.sum (fs.map sharpFormula) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, List.map_cons] at ih ⊢
    rw [← ih]
    rfl

end Hilbert16.OrdinaryPacketPackages
