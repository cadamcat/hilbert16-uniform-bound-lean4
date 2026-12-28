import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
/-!
# Openness of the real packet domain
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/- Proof sketch. Intersection of preimages of `Metric.ball b E.radius` and `V` under the continuous coordinate projections `x ↦ fun j => x (Fin.castAdd k j)` and `x ↦ fun j => x (Fin.natAdd n j)` (`continuous_pi`, `continuous_apply`). -/
/-- The real packet domain is open. -/
theorem isOpen_flagRealDomain (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V) :
    IsOpen (flagRealDomain E V) := by
  have hOrdinary : Continuous
      (fun x : Space (n + k) => fun j : Fin n => x (Fin.castAdd k j)) :=
    continuous_pi fun j => continuous_apply (Fin.castAdd k j)
  have hFree : Continuous
      (fun x : Space (n + k) => fun j : Fin k => x (Fin.natAdd n j)) :=
    continuous_pi fun j => continuous_apply (Fin.natAdd n j)
  change IsOpen
    ((fun x : Space (n + k) => fun j : Fin n => x (Fin.castAdd k j)) ⁻¹'
        Metric.ball b E.radius ∩
      (fun x : Space (n + k) => fun j : Fin k => x (Fin.natAdd n j)) ⁻¹' V)
  exact (Metric.isOpen_ball.preimage hOrdinary).inter (hV.preimage hFree)

end Hilbert16.OneRateLayers
