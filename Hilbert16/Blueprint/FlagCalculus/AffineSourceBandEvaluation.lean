import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.RootPhase
import Hilbert16.Blueprint.FlagCalculus.TailAtlasWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Affine source evaluations on the entire retained root band -/

noncomputable section

namespace Hilbert16.Blueprint

/-- The selected affine raw functions cover every room before any comparison.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–158. -/
theorem affineSourceBandEvaluation_covered
    (C : PacketCore Unit singleFreeSignature 1 (0 : Space 1))
    (raw_coverage : ∀ sign α x, Nonempty (RepresentativeAt (C.raw sign α) () x))
    (background_zero : ∀ l, (C.backgroundAtlas l).asLaterTail =
      zeroLaterTailAtlas Unit singleFreeSignature 1 0 0)
    (logarithm_coverage : ∀ sign j l x, x (Fin.natAdd 1 (0 : Fin 1)) ∈ Complex.slitPlane →
      Nonempty (RepresentativeAt (C.logarithm sign j l) () x))
    (logarithm_value : ∀ sign j l r x, x ∈ (C.logarithm sign j l).domain r →
      (C.logarithm sign j l).value r x = Complex.log (x (Fin.natAdd 1 (0 : Fin 1))))
    (nocutoffs : IsEmpty C.Cutoff) {R : PacketRequest 1 1 1 (0 : Space 1)}
    (T : PacketTest singleFreeSignature 1 (0 : Space 1) R)
    (background_geometry : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
      (T.geometry.determination sign j).background z l = 0) :
    ∃ E : PacketEvaluation C T, E.coverageThreshold = ⟨[]⟩ := by
  apply affineSourceEvaluation_covered C raw_coverage background_zero logarithm_coverage logarithm_value
    nocutoffs T background_geometry
  intro sign j z hz
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  have h := T.geometry.single_free_principal_phase sign hz
  constructor <;> linarith [Real.pi_pos]

/-- The root-band buffer supplies the original principal logarithm branch.
Only actual source coverage and the literal zero background determination
remain as inputs; no evaluation or separate phase bound is assumed.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–173. -/
theorem affineSourceBandEvaluation
    (C : PacketCore Unit singleFreeSignature 1 (0 : Space 1))
    (raw_coverage : ∀ sign α x, Nonempty (RepresentativeAt (C.raw sign α) () x))
    (background_zero : ∀ l, (C.backgroundAtlas l).asLaterTail =
      zeroLaterTailAtlas Unit singleFreeSignature 1 0 0)
    (logarithm_coverage : ∀ sign j l x, x (Fin.natAdd 1 (0 : Fin 1)) ∈ Complex.slitPlane →
      Nonempty (RepresentativeAt (C.logarithm sign j l) () x))
    (logarithm_value : ∀ sign j l r x, x ∈ (C.logarithm sign j l).domain r →
      (C.logarithm sign j l).value r x = Complex.log (x (Fin.natAdd 1 (0 : Fin 1))))
    (nocutoffs : IsEmpty C.Cutoff) {R : PacketRequest 1 1 1 (0 : Space 1)}
    (T : PacketTest singleFreeSignature 1 (0 : Space 1) R)
    (background_geometry : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
      (T.geometry.determination sign j).background z l = 0) :
    Nonempty (PacketEvaluation C T) := by
  obtain ⟨E, _⟩ := affineSourceBandEvaluation_covered C raw_coverage background_zero
    logarithm_coverage logarithm_value nocutoffs T background_geometry
  exact ⟨E⟩

#print axioms affineSourceBandEvaluation

end Hilbert16.Blueprint
