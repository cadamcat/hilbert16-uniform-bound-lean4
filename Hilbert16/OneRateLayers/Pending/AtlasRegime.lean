import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagAtlas
/-!
# The reference regime of a flag atlas
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}

/- Proof sketch. From `X.reference_covered` take `N` with `C.reference q ∈ X.core.realDomain`
for `q ≥ N`. Set `point q := C.reference (q + N)`, `flag := C.flag.tail N`
(`FlagSequence.tail`, saturated by `Saturated.tail C.flag_saturated N`). Ordinary
convergence: `C.ordinary_limit` composed with `q ↦ q + N` (tends to `atTop`). Scales:
`C.flag.scale (q+N) i = C.scale (C.reference (q+N)) i` (`C.reference_scale`) and
`X.scale_identity` gives `Real.exp (realLogarithm …).value.re = C.scale … i`. Backgrounds:
`C.reference_background` and `X.background_identity`, taking real parts (`Complex.ofReal_re`). -/
private theorem tendsto_nat_tail (N : ℕ) : Tendsto (fun q : ℕ => q + N) atTop atTop :=
  tendsto_atTop.mpr fun Q => eventually_atTop.mpr ⟨Q, fun q _ => by omega⟩

/-- The reference anchors of the chart, from a tail on which they lie in the
atlas domain, form a saturated regime witness of the atlas.
Source: `02-flags.tex:25–49,92–105`; `03-separation.tex:78–89`. -/
theorem FlagAtlas.nonempty_regime (X : FlagAtlas A word array) :
    Nonempty (PacketRegimeWitness X.core) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp X.reference_covered
  refine ⟨{
    point := fun q => C.reference (q + N)
    admissible := fun q => hN (q + N) (by omega)
    ordinary_converges := C.ordinary_limit.comp (tendsto_nat_tail N)
    flag := C.flag.tail N
    flag_saturated := Saturated.tail C.flag_saturated N
    flag_scale := by
      intro q i
      have h_scale : (C.flag.tail N).scale q i = C.scale (C.reference (q + N)) i := by
        change C.flag.scale (q + N) i = C.scale (C.reference (q + N)) i
        exact congr_fun (C.reference_scale (q + N)) i
      rw [h_scale]
      exact (X.scale_identity (C.reference (q + N)) (hN (q + N) (by omega)) i).symm
    flag_background := by
      intro q i
      have h_bg : (C.flag.tail N).background q i =
          C.background (fun j => C.reference (q + N) (Fin.castAdd k j)) i := by
        change C.flag.background (q + N) i =
          C.background (fun j => C.reference (q + N) (Fin.castAdd k j)) i
        exact congr_fun (C.reference_background (q + N)) i
      rw [h_bg]
      have h_id := X.background_identity (C.reference (q + N)) (hN (q + N) (by omega)) i
      have h_re := congr_arg Complex.re h_id
      rw [Complex.ofReal_re] at h_re
      exact h_re.symm
  }⟩

end Hilbert16.OneRateLayers
