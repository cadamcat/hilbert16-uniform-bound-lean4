import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Sharp.Logistic
/-!
# A packet core with one global logistic cutoff

The cutoffs of a packet core enter its data only through cutoff sources: a
cutoff source is supported where a one-slot jet of its cutoff is nonzero.
Replacing all cutoffs by one global logistic cutoff in a fixed independent
input, whose one-slot jet in that real direction never vanishes, keeps every
other part of the core. Its evaluation along any test is the composition with
the test input on the whole complex line.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The global logistic cutoff, with one representative on the whole space. -/
def sigmoidLifted (t₀ : Tag) (e : Fin (n + k)) : LiftedFunction Tag (n + k) where
  Representative := Unit
  tag _ := t₀
  domain _ := univ
  domain_open _ := isOpen_univ
  value _ := sigmoidCutoff e
  smooth _ := (contDiff_sigmoidCutoff e).contDiffOn.of_le le_top
  overlap _ _ _ := fun _ _ => rfl

/-- The core with its cutoffs replaced by the global logistic cutoff. -/
def sharpCore (C : PacketCore Tag F n b) (t₀ : Tag) (e : Fin (n + k)) : PacketCore Tag F n b :=
  { C with
    Cutoff := Unit
    cutoff := fun _ => sigmoidLifted t₀ e
    cutoff_real := by
      intro _ _ x _
      refine ⟨Complex.ofReal_im _, ?_, ?_⟩
      · change 0 ≤ (Real.sigmoid (x e).re : ℂ).re
        rw [Complex.ofReal_re]
        exact Real.sigmoid_nonneg _
      · change (Real.sigmoid (x e).re : ℂ).re ≤ 1
        rw [Complex.ofReal_re]
        exact Real.sigmoid_le_one _ }

variable {C : PacketCore Tag F n b} {t₀ : Tag} {e : Fin (n + k)}

/-- The logistic cutoff along an input path, on the whole complex line. -/
def sigmoidEvaluation (t₀ : Tag) (e : Fin (n + k)) (input : ℂ → ComplexSpace (n + k)) :
    LiftedEvaluation (sigmoidLifted t₀ e) univ input where
  lift := t₀
  jet word z := complexIndependentJet word (sigmoidCutoff e) (input z)
  locally_represented z _ :=
    ⟨univ, (), isOpen_univ, trivial, rfl, fun _ _ => ⟨trivial, fun _ => rfl⟩⟩

/-- Jets of any evaluation of the logistic cutoff are its jets at the input. -/
theorem sigmoid_jet_eq {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (V : LiftedEvaluation (sigmoidLifted t₀ e) D input) {z : ℂ} (hz : z ∈ D)
    (word : List (ComplexDerivativeSlot (n + k))) :
    V.jet word z = complexIndependentJet word (sigmoidCutoff e) (input z) := by
  obtain ⟨W, r, -, hzW, -, hrep⟩ := V.locally_represented z hz
  exact (hrep z ⟨hzW, hz⟩).2 word

/-- An evaluation of the old core along a test, with the global logistic cutoff. -/
def sharpEvaluation {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) : PacketEvaluation (sharpCore C t₀ e) T :=
  { E with
    cutoffDomain := fun _ => univ
    cutoff := fun _ => sigmoidEvaluation t₀ e T.input }

/-- An evaluation along the sharp core gives an evaluation of the old core
whose old cutoffs are evaluated nowhere. -/
def unsharpEvaluation {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (sharpCore C t₀ e) T) : PacketEvaluation C T :=
  { E with
    cutoffDomain := fun _ => ∅
    cutoff := fun _ =>
      { lift := t₀
        jet := fun _ _ => 0
        locally_represented := fun _ h => absurd h (Set.notMem_empty _) } }

/-- Atoms of the old core as atoms of the sharp core. -/
def sharpAtom : PacketAtom C → PacketAtom (sharpCore C t₀ e)
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff _ => .cutoff ()

/-- Formulas of the old core as formulas of the sharp core. -/
def sharpFormula : PacketFormula C → PacketFormula (sharpCore C t₀ e)
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .atom a => .atom (sharpAtom a)
  | .add f g => .add (sharpFormula f) (sharpFormula g)
  | .mul f g => .mul (sharpFormula f) (sharpFormula g)
  | .inv f => .inv (sharpFormula f)
  | .exp f => .exp (sharpFormula f)
  | .differentiate slot f => .differentiate slot (sharpFormula f)

end Hilbert16.OrdinaryPacketPackages
