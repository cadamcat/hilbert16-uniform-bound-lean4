import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.EndpointIntegrals.FlowConstancy
/-!
# Endpoint identities and mismatch decomposition

Reference endpoint values, hitting relations and the transverse
decomposition of the endpoint difference.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Hilbert16.EndpointIntegrals

open Hilbert16.Blueprint

@[simp] theorem leftEndpoint_endpointPair (x y : Plane) :
    leftEndpoint (endpointPair x y) = x := by
  simp [leftEndpoint, endpointPair]

@[simp] theorem rightEndpoint_endpointPair (x y : Plane) :
    rightEndpoint (endpointPair x y) = y := by
  simp [rightEndpoint, endpointPair]

/-- The clock coordinates of the hit and the proposed right endpoint agree. -/
theorem hitting_clock_eq {V : Hilbert16.PolynomialVectorField} {e : Space 4}
    (G : EndpointFlowGerm V e) {x : Space 4} (hx : x ∈ G.room) :
    physicalClock G.horizontalClock (hitPoint G x) =
      physicalClock G.horizontalClock (rightEndpoint x) :=
  G.hitting x hx

/-- The endpoint difference is purely transverse. -/
theorem sub_eq_perp_smul (horizontal : Bool) {r w : Plane}
    (h : physicalClock horizontal r = physicalClock horizontal w) :
    r - w = (physicalClock (!horizontal) r - physicalClock (!horizontal) w) •
      perpDirection horizontal := by
  rcases r with ⟨r₁, r₂⟩
  rcases w with ⟨w₁, w₂⟩
  cases horizontal <;> simp_all [physicalClock, perpDirection]

/-- The mismatch is the transverse coordinate difference. -/
theorem mismatch_eq {V : Hilbert16.PolynomialVectorField} {e : Space 4}
    (G : EndpointFlowGerm V e) (x : Space 4) :
    G.mismatch x = physicalClock (!G.horizontalClock) (rightEndpoint x) -
      physicalClock (!G.horizontalClock) (hitPoint G x) := rfl

/-- The hit at the reference endpoints is the reference finish point. -/
theorem hitPoint_reference {V : Hilbert16.PolynomialVectorField}
    {curve : ℝ → Plane} {start finish : ℝ}
    {G : EndpointFlowGerm V (endpointPair (curve start) (curve finish))}
    (hduration : G.time (endpointPair (curve start) (curve finish)) = finish - start)
    (hfollows : ∀ t ∈ Icc (0 : ℝ) (finish - start),
      G.flow (endpointPair (curve start) (curve finish)) t = curve (start + t)) :
    hitPoint G (endpointPair (curve start) (curve finish)) = curve finish := by
  unfold hitPoint
  rw [hduration]
  have hmem : finish - start ∈ Icc (0 : ℝ) (finish - start) := by
    have hpos : 0 < G.time (endpointPair (curve start) (curve finish)) :=
      G.time_positive _ G.contains
    rw [hduration] at hpos
    exact ⟨hpos.le, le_rfl⟩
  have h := hfollows _ hmem
  rwa [show start + (finish - start) = finish by ring] at h

end Hilbert16.EndpointIntegrals
