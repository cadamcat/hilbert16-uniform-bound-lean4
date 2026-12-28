import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Real points lie in the real logarithm domain
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/- Proof sketch. Ordinary part: `complexOrdinaryPart (complexify x) = complexify (ordinary part of x)`, in `E.domain` by `E.ball_domain`. Free part: with `t` the ordinary and `S` the free part of `x`, `x = Fin.append t S` (`Fin.append_castAdd_natAdd`), `t ∈ C.ordinaryDomain` (`E.ball_inside`, `Metric.ball_subset_closedBall`), `S ∈ C.freeDomain` (`hV`); `S l = C.scale x (F.freeNode l) > 0` by `C.free_identity` and `C.positive`, so `(S l : ℂ) ∈ Complex.slitPlane` (`Complex.ofReal_mem_slitPlane`). -/
/-- Complexified real packet points lie in the domain of the real principal logarithms. -/
theorem complexify_mem_flagLogDomain (E : FlagChartExtension C) {V : Set (Space k)}
    (hV : V ⊆ C.freeDomain) {x : Space (n + k)} (hx : x ∈ flagRealDomain E V) :
    complexify x ∈ flagLogDomain E none := by
  let t : Space n := fun j => x (Fin.castAdd k j)
  let S : Space k := fun j => x (Fin.natAdd n j)
  change t ∈ Metric.ball b E.radius ∧ S ∈ V at hx
  have ht : t ∈ C.ordinaryDomain :=
    E.ball_inside (Metric.ball_subset_closedBall hx.1)
  have hS : S ∈ C.freeDomain := hV hx.2
  have hord : complexOrdinaryPart (complexify x) ∈ E.domain := by
    change complexify t ∈ E.domain
    exact E.ball_domain t hx.1
  have hfree : ∀ l, complexify x (Fin.natAdd n l) ∈ Complex.slitPlane := by
    intro l
    change (x (Fin.natAdd n l) : ℂ) ∈ Complex.slitPlane
    have hscale : C.scale (Fin.append t S) (F.freeNode l) = S l :=
      C.free_identity t ht S hS l
    have hpos : 0 < S l := by
      calc
        0 < C.scale (Fin.append t S) (F.freeNode l) := C.positive t ht S hS _
        _ = S l := hscale
    have hpos' : 0 < x (Fin.natAdd n l) := by
      simpa [S] using hpos
    exact Complex.ofReal_mem_slitPlane.mpr hpos'
  change complexify x ∈ flagFreeLogDomain none ∧
    complexOrdinaryPart (complexify x) ∈ E.domain
  exact ⟨hfree, hord⟩

end Hilbert16.OneRateLayers
