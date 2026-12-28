import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.OpeningGrowth
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
/-! # Growth of the coordinate map of the opening

The coordinate map of the thickness change keeps the lower and the free
inputs, and on the room its transverse coordinate is a power of a stored
slot times the new passive coordinate. Every component then has
derivatives of bounded growth on the cut balls in the room.
Source: `05-elimination.tex:233–262,295–308,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem growDIn_thickness_map {n K : ℕ} {a : ℕ → Space ((n + 1) + K)} {ρ : ℕ → ℝ} {pw : ℕ}
    {slice : ℕ → Set (Space ((n + 1) + K))} {U : Set (Space ((n + 1) + K))}
    (order p : ℕ) (Φ : Space ((n + 1) + K) → Space ((n + 1) + K))
    (vs : Space ((n + 1) + K) → ℝ)
    (lower : ∀ x (j : Fin n), Φ x (Fin.castAdd K (Fin.castAdd 1 j)) = x (Fin.castAdd K (Fin.castAdd 1 j)))
    (free : ∀ x (i : Fin K), Φ x (Fin.natAdd (n + 1) i) = x (Fin.natAdd (n + 1) i))
    (transverse : ∀ x ∈ U, Φ x (Fin.castAdd K (Fin.last n)) =
      vs x ^ p * x (Fin.castAdd K (Fin.last n)))
    (room : RoomIn a ρ pw slice U) (hU : IsOpen U)
    (hv : GrowIn a ρ pw slice order 0 (fun _ => vs)) {t : ℝ}
    (conv : Tendsto (fun i => a i (Fin.castAdd K (Fin.last n))) atTop (𝓝 t))
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    ∀ l, GrowDIn a ρ pw slice order 0 (fun _ x => Φ x l) := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  intro l
  induction l using Fin.addCases with
  | left l =>
    induction l using Fin.lastCases with
    | last =>
      exact GrowDIn.of_power_mul room hU hv p _ conv (fun _ x hx => transverse x hx) unit
    | cast j =>
      have e : (fun (_ : ℕ) (x : Space ((n + 1) + K)) => Φ x (Fin.castAdd K (Fin.castSucc j))) =
          fun _ x => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((n + 1) + K) => ℝ)
            (Fin.castAdd K (Fin.castAdd 1 j)) x := by
        funext _ x
        exact lower x j
      rw [e]
      exact GrowDIn.of_clm _
  | right i =>
    have e : (fun (_ : ℕ) (x : Space ((n + 1) + K)) => Φ x (Fin.natAdd (n + 1) i)) =
        fun _ x => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((n + 1) + K) => ℝ)
          (Fin.natAdd (n + 1) i) x := by
      funext _ x
      exact free x i
    rw [e]
    exact GrowDIn.of_clm _

#print axioms growDIn_thickness_map

end Hilbert16.CleanRoom
