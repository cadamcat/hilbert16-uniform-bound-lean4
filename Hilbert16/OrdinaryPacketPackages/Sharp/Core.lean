import Hilbert16.Blueprint.PacketFormulas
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

end Hilbert16.OrdinaryPacketPackages
