import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryCoefficientZero
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.ExponentialOrdinary
import Hilbert16.ExponentialMonomial.Pending.OrdinaryCoefficientRoomZero
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Zero-germ normalization preserves every ambient jet on the ordinary room. -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology

private theorem ordinaryCoefficient_eq_zero_on_room_of_zero
    {n : ℕ} {b : Space n} {c : ComplexOrdinaryGerm b}
    (A : OrdinaryCoefficient n b c) (V : OrdinaryRoom n b)
    (hV : V.larger ⊆ A.domain) (hc : c = 0) :
    Set.EqOn A.value (fun _ => (0 : ℂ)) V.larger := by
  have hlocal : A.value =ᶠ[𝓝 (fun j => (b j : ℂ))] fun _ => (0 : ℂ) :=
    (A.eventually_zero_nhds hc).mono fun _ hz => hz
  have hbase : (fun j => (b j : ℂ)) ∈ V.larger :=
    V.closure_inside (subset_closure V.contains_germ)
  exact (A.analytic.mono hV).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const V.larger_convex.isPreconnected hbase hlocal

private theorem complexIndependentJet_eqOn_open_local {d : ℕ}
    {f g : ComplexSpace d → ℂ} {s : Set (ComplexSpace d)}
    (hs : IsOpen s) (hfg : Set.EqOn f g s)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ s) :
    complexIndependentJet word f x = complexIndependentJet word g x := by
  induction word generalizing x with
  | nil =>
    simpa [complexIndependentJet] using hfg hx
  | cons _ rest ih =>
    simp only [complexIndependentJet]
    have hrest : Set.EqOn (complexIndependentJet rest f) (complexIndependentJet rest g) s :=
      fun y hy => ih hy
    have hev := hrest.eventuallyEq_of_mem (hs.mem_nhds hx)
    rw [Filter.EventuallyEq.fderiv_eq hev]

/-- Zero-germ normalization preserves every ambient jet on the ordinary room.
Split on c=0; ordinaryCoefficient_zero_on_room and ordinaryVanish_zero give
value agreement on V.larger. Pull it back along the continuous ordinaryProjection.
Locality of complexIndependentJet on that open preimage gives every word.
Source: 04-calculus.tex:90–158,337–346. -/
theorem ordinaryVanish_jets_on_room {n k : ℕ} {b : Space n} {c : ComplexOrdinaryGerm b}
    (A : OrdinaryCoefficient n b c) (V : OrdinaryRoom n b)
    (hV : V.larger ⊆ A.domain) (word : List (ComplexDerivativeSlot (n + k)))
    {x : ComplexSpace (n + k)} (hx : ordinaryProjection (n := n) (k := k) x ∈ V.larger) :
    complexIndependentJet word
      (fun y : ComplexSpace (n + k) => (ordinaryVanish A).value (ordinaryProjection y)) x =
    complexIndependentJet word
      (fun y : ComplexSpace (n + k) => A.value (ordinaryProjection y)) x := by
  by_cases hc : c = 0
  · let s : Set (ComplexSpace (n + k)) :=
      ordinaryProjection (n := n) (k := k) ⁻¹' V.larger
    have hs : IsOpen s := by
      dsimp [s]
      exact V.larger_open.preimage (ordinaryProjectionCLM n k).continuous
    have hvalues : Set.EqOn
        (fun y : ComplexSpace (n + k) => (ordinaryVanish A).value (ordinaryProjection y))
        (fun y : ComplexSpace (n + k) => A.value (ordinaryProjection y)) s := by
      intro y hy
      change ordinaryProjection y ∈ V.larger at hy
      change (ordinaryVanish A).value (ordinaryProjection y) = A.value (ordinaryProjection y)
      rw [ordinaryVanish_zero A hc (ordinaryProjection y)]
      exact (ordinaryCoefficient_eq_zero_on_room_of_zero A V hV hc hy).symm
    exact complexIndependentJet_eqOn_open_local hs hvalues word hx
  · simp [ordinaryVanish, hc]

end Hilbert16.ExponentialMonomial
