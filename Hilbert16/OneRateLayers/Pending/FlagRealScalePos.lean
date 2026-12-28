import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
/-!
# Positivity of the chart scales on the real packet domain
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/- Proof sketch. Write `x = Fin.append t S` with `t`, `S` the ordinary and free parts (`Fin.append_castAdd_natAdd` or `funext` with `Fin.addCases`); `t ∈ C.ordinaryDomain` from `E.ball_inside` and `Metric.ball_subset_closedBall`, `S ∈ C.freeDomain` from `hV`; apply `C.positive`. -/
/-- The chart scales are positive on the real packet domain. -/
theorem flagRealDomain_scale_pos (E : FlagChartExtension C) {V : Set (Space k)}
    (hV : V ⊆ C.freeDomain) {x : Space (n + k)} (hx : x ∈ flagRealDomain E V) (i : Fin m) :
    0 < C.scale x i := by
  have ht : (fun j => x (Fin.castAdd k j)) ∈ C.ordinaryDomain :=
    E.ball_inside (Metric.ball_subset_closedBall hx.1)
  have hS : (fun j => x (Fin.natAdd n j)) ∈ C.freeDomain :=
    hV hx.2
  have hx_eq : Fin.append (fun j => x (Fin.castAdd k j)) (fun j => x (Fin.natAdd n j)) = x := by
    refine funext (Fin.addCases (fun j => ?_) (fun j => ?_))
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  rw [← hx_eq]
  exact C.positive _ ht _ hS i

end Hilbert16.OneRateLayers
