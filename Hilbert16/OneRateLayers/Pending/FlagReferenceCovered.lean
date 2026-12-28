import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
/-!
# The reference anchors enter the real packet domain
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/- Proof sketch. `C.ordinary_limit` and `Metric.ball_mem_nhds b E.radius_positive` give eventual membership of the ordinary parts in the ball; combine with `hV` by `Filter.Eventually.and`. -/
/-- A tail of the reference anchors lies in the real packet domain once a tail of their free parts lies in the free domain. -/
theorem flagReference_covered (E : FlagChartExtension C) {V : Set (Space k)}
    (hV : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) :
    ∀ᶠ q in atTop, C.reference q ∈ flagRealDomain E V := by
  have hOrd : ∀ᶠ q in atTop,
      (fun j => C.reference q (Fin.castAdd k j)) ∈ Metric.ball b E.radius :=
    C.ordinary_limit.eventually (Metric.ball_mem_nhds b E.radius_positive)
  filter_upwards [hOrd, hV] with q hOrd hFree
  exact ⟨hOrd, hFree⟩

end Hilbert16.OneRateLayers
