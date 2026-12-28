import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Sources
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
/-!
# Formula evaluations under an affine ordinary change

A formula built from atoms by constants, sums, products, inverses and
exponentials (no coordinate functions and no inner derivatives) commutes with
the affine pullback of its atoms. Its pulled evaluation has the expanded jets.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n) {C : PacketCore Tag F n b}

/-- Formulas of the transported core as formulas of the old core. -/
def oldFormula : PacketFormula (affineCore b c L C) → PacketFormula C
  | .constant z => .constant z
  | .coordinate j => .coordinate j
  | .atom a => .atom (oldAtom b c L a)
  | .add f g => .add (oldFormula f) (oldFormula g)
  | .mul f g => .mul (oldFormula f) (oldFormula g)
  | .inv f => .inv (oldFormula f)
  | .exp f => .exp (oldFormula f)
  | .differentiate slot f => .differentiate slot (oldFormula f)

/-- No coordinate functions and no inner derivatives. -/
def PureFormula {b' : Space n} {C' : PacketCore Tag F n b'} : PacketFormula C' → Prop
  | .constant _ => True
  | .coordinate _ => False
  | .atom _ => True
  | .add f g => PureFormula f ∧ PureFormula g
  | .mul f g => PureFormula f ∧ PureFormula g
  | .inv f => PureFormula f
  | .exp f => PureFormula f
  | .differentiate _ _ => False

theorem oldFormula_pure (f : PacketFormula (affineCore b c L C)) (hf : PureFormula f) :
    PureFormula (oldFormula b c L f) := by
  induction f with
  | constant => trivial
  | coordinate => exact hf
  | atom => trivial
  | add f g hf' hg' => exact ⟨hf' hf.1, hg' hf.2⟩
  | mul f g hf' hg' => exact ⟨hf' hf.1, hg' hf.2⟩
  | inv f hf' => exact hf' hf
  | exp f hf' => exact hf' hf
  | differentiate s f _ => exact hf

theorem oldFormula_atoms (f : PacketFormula (affineCore b c L C)) :
    (oldFormula b c L f).atoms = f.atoms.map (oldAtom b c L) := by
  induction f with
  | constant => rfl
  | coordinate => rfl
  | atom a => rfl
  | add f g hf hg => simp [oldFormula, PacketFormula.atoms, hf, hg]
  | mul f g hf hg => simp [oldFormula, PacketFormula.atoms, hf, hg]
  | inv f hf => simpa [oldFormula, PacketFormula.atoms] using hf
  | exp f hf => simpa [oldFormula, PacketFormula.atoms] using hf
  | differentiate s f hf => simpa [oldFormula, PacketFormula.atoms] using hf

/-- The pulled atoms of a pure formula evaluate to the old formula after the change. -/
theorem oldFormula_eval (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula (affineCore b c L C)) (hf : PureFormula f) :
    f.eval (fun a x => v (oldAtom b c L a) (complexAffinePacketInput k b c L x)) =
      fun x => (oldFormula b c L f).eval v (complexAffinePacketInput k b c L x) := by
  induction f with
  | constant => rfl
  | coordinate => exact absurd hf id
  | atom a => rfl
  | add f g hf' hg' =>
    funext x
    simp only [PacketFormula.eval, oldFormula, hf' hf.1, hg' hf.2]
  | mul f g hf' hg' =>
    funext x
    simp only [PacketFormula.eval, oldFormula, hf' hf.1, hg' hf.2]
  | inv f hf' =>
    funext x
    simp only [PacketFormula.eval, oldFormula, hf' hf]
  | exp f hf' =>
    funext x
    simp only [PacketFormula.eval, oldFormula, hf' hf]
  | differentiate s f _ => exact absurd hf id

theorem oldFormula_regular (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula (affineCore b c L C)) (hf : PureFormula f) (x : ComplexSpace (n + k)) :
    f.RegularAt (fun a x => v (oldAtom b c L a) (complexAffinePacketInput k b c L x)) x ↔
      (oldFormula b c L f).RegularAt v (complexAffinePacketInput k b c L x) := by
  induction f generalizing x with
  | constant => rfl
  | coordinate => exact absurd hf id
  | atom a => rfl
  | add f g hf' hg' => simp only [PacketFormula.RegularAt, oldFormula, hf' hf.1, hg' hf.2]
  | mul f g hf' hg' => simp only [PacketFormula.RegularAt, oldFormula, hf' hf.1, hg' hf.2]
  | inv f hf' =>
    simp only [PacketFormula.RegularAt, oldFormula, hf' hf, oldFormula_eval b c L v f hf]
  | exp f hf' => simp only [PacketFormula.RegularAt, oldFormula, hf' hf]
  | differentiate s f _ => exact absurd hf id

/-- A pure formula of smooth atoms is smooth where it is regular. -/
theorem formula_contDiffOn {b' : Space n} {C' : PacketCore Tag F n b'} (v : PacketAtom C' → ComplexSpace (n + k) → ℂ)
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W) (f : PacketFormula C') (hf : PureFormula f)
    (hv : ∀ a ∈ f.atoms, ContDiffOn ℝ (⊤ : ℕ∞) (v a) W) (hreg : ∀ x ∈ W, f.RegularAt v x) :
    ContDiffOn ℝ (⊤ : ℕ∞) (f.eval v) W := by
  induction f with
  | constant => exact contDiffOn_const
  | coordinate => exact absurd hf id
  | atom a => exact hv a (by simp [PacketFormula.atoms])
  | add f g hf' hg' =>
    exact (hf' hf.1 (fun a ha => hv a (List.mem_append_left _ ha)) (fun x hx => (hreg x hx).1)).add
      (hg' hf.2 (fun a ha => hv a (List.mem_append_right _ ha)) (fun x hx => (hreg x hx).2))
  | mul f g hf' hg' =>
    exact (hf' hf.1 (fun a ha => hv a (List.mem_append_left _ ha)) (fun x hx => (hreg x hx).1)).mul
      (hg' hf.2 (fun a ha => hv a (List.mem_append_right _ ha)) (fun x hx => (hreg x hx).2))
  | inv f hf' =>
    exact (hf' hf hv (fun x hx => (hreg x hx).1)).inv (fun x hx => (hreg x hx).2)
  | exp f hf' =>
    have hexp : ContDiff ℝ (⊤ : ℕ∞) Complex.exp := (Complex.contDiff_exp (𝕜 := ℂ) (n := (⊤ : ℕ∞))).restrict_scalars ℝ
    exact hexp.comp_contDiffOn (hf' hf hv hreg)
  | differentiate s f _ => exact absurd hf id

variable {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- A formula evaluation of the old formula pulls back to the transported core;
its jets are the expanded old jets. -/
def pullFormulaEvaluation (E : PacketEvaluation C T) (f : PacketFormula (affineCore b c L C))
    (hf : PureFormula f) {D : Set ℂ} (V : FormulaEvaluation E (oldFormula b c L f) D) :
    FormulaEvaluation (pullEvaluation b c L E) f D where
  atom_domains := by
    intro a ha
    rw [oldAtom_domain]
    exact V.atom_domains _ (by rw [oldFormula_atoms]; exact List.mem_map_of_mem ha)
  jet := expandJet L V.jet
  local_formula := by
    intro z hz
    obtain ⟨W, v, hW, hzW, hrep, hreg, hjet⟩ := V.local_formula z hz
    have hcont := complexAffinePacketInput_continuous (k := k) b c L
    refine ⟨complexAffinePacketInput k b c L ⁻¹' W,
      fun a x => v (oldAtom b c L a) (complexAffinePacketInput k b c L x), hW.preimage hcont,
      ?_, ?_, ?_, ?_⟩
    · change complexAffinePacketInput k b c L (pullPacketTest b c L T |>.input z) ∈ W
      rw [pullPacketTest_input]
      exact hzW
    · intro a ha
      obtain ⟨r, htag, hWr, heq⟩ :=
        hrep (oldAtom b c L a) (by rw [oldFormula_atoms]; exact List.mem_map_of_mem ha)
      cases a <;> exact ⟨r, htag, fun x hx => hWr hx, fun x hx => heq hx⟩
    · intro x hx
      exact (oldFormula_regular b c L v f hf x).mpr (hreg _ hx)
    · intro word
      have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) ((oldFormula b c L f).eval v) W := by
        refine formula_contDiffOn v hW _ (oldFormula_pure b c L f hf) (fun a ha => ?_) hreg
        obtain ⟨r, -, hWr, heq⟩ := hrep a ha
        exact ((a.function.smooth r).mono hWr).congr heq
      have hin : complexAffinePacketInput k b c L ((pullPacketTest b c L T).input z) = T.input z :=
        pullPacketTest_input b c L T z
      rw [oldFormula_eval b c L v f hf]
      change _ = complexIndependentJet word
        ((oldFormula b c L f).eval v ∘ complexAffinePacketInput k b c L) _
      rw [complexIndependentJet_affine b c L hW hsmooth word _ (by rw [hin]; exact hzW), hin]
      simp only [expandJet, hjet]

end Hilbert16.OrdinaryPacketPackages
