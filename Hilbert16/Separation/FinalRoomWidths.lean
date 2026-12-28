import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.FinalMargins
import Hilbert16.Separation.InwardRooms
/-!
The final real rate equals its reference logarithm. Consequently the
quantitative good-to-side gap gives both width bounds for actual inward
rooms with one enlarged constant, valid for both signs and the entire
later real ray. Source: §3, lines 413–433.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} {p : Fin m}

/-- The actual final rate and reference logarithm coincide on the path
ray; both are the normalized exponential. -/
theorem smallest_rate_eq_referenceLog (P : FreePath F) {u : ℝ} (hu : P.start < u) :
    P.rate P.smallestNode u = P.referenceLog P.smallestNode u := by
  rw [smallest_rate_eq_exp P hu, P.smallest_log u hu]

/-- At the final level, the universal good-to-side gap gives the angular
collar and side-width bounds with a single constant chosen before either
sign or any point of the real ray. The original extra room is retained. -/
theorem exists_final_inwardRoom_width_bounds (geometry : AngularGeometry P)
    (hp : p = P.smallestNode) (start : ℝ) (hstart : geometry.commonStart ≤ start)
    (side : Bool → ℝ → ℝ) (hcontinuous : ∀ sign, Continuous (side sign))
    (hside : ∀ sign u, start < u →
      side sign u ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u))
    (hgap : ∀ sign u, start < u →
      geometry.epsilon p / (8 * Real.exp 2 * (P.rate p u) ^ 2) ≤
        side sign u - (geometry.room sign p).good u) :
    let rooms := fun sign => inwardRoom (geometry.room sign p) start (side sign)
      (by rw [geometry.common_start]; exact hstart) (hcontinuous sign) (hside sign)
    ∃ C' : ℝ, 0 < C' ∧ geometry.constant ≤ C' ∧ ∀ sign u, start < u →
      geometry.epsilon p / (C' * (P.rate p u) ^ 2) ≤ (rooms sign).collarWidth u ∧
      1 / (C' * P.rate p u * (1 + P.referenceLog p u) ^ (geometry.bufferPower + 1)) ≤
        (rooms sign).sideWidth u := by
  let D : ℝ := 8 * Real.exp 2
  let C' := max geometry.constant (max (4 * D) (4 * D / geometry.epsilon p))
  have hD : 0 < D := by dsimp only [D]; positivity
  have hC : geometry.constant ≤ C' := le_max_left _ _
  have hCpos : 0 < C' := geometry.constant_positive.trans_le hC
  have hDC : 4 * D ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hDCepsilon : 4 * D ≤ C' * geometry.epsilon p := by
    apply (div_le_iff₀ (geometry.epsilon_positive p)).mp
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C', hCpos, hC, ?_⟩
  intro sign u hu
  have hroom : (geometry.room sign p).start < u := by
    rw [geometry.common_start]
    exact hstart.trans_lt hu
  have hpath : P.start < u := geometry.path_start.trans_lt (hstart.trans_lt hu)
  have hrate := geometry.rates_positive sign p u hroom
  have hrateRef : P.rate p u = P.referenceLog p u := by
    rw [hp]
    exact smallest_rate_eq_referenceLog P hpath
  have hroomStart : (geometry.room sign p).start ≤ start := by
    rw [geometry.common_start]
    exact hstart
  have hsideOld : 1 / (geometry.constant * P.rate p u * (1 + P.rate p u) ^ geometry.bufferPower) ≤
      (geometry.room sign p).sideWidth u := by
    simpa only [hrateRef] using geometry.side_width_lower sign p u hroom
  refine ⟨inwardRoom_collar_lower (hstart := hroomStart) (hcontinuous := hcontinuous sign)
    (hside := hside sign) (geometry.epsilon_positive p).le hrate geometry.constant_positive hD
    hC hDC (geometry.collar_width_lower sign p u hroom) (hgap sign u hu), ?_⟩
  simpa only [hrateRef] using inwardRoom_side_lower
    (hstart := hroomStart) (hcontinuous := hcontinuous sign) (hside := hside sign)
    (geometry.epsilon_positive p) hrate geometry.constant_positive hD hC hDCepsilon
    hsideOld (hgap sign u hu)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.smallest_rate_eq_referenceLog
#print axioms Hilbert16.Separation.exists_final_inwardRoom_width_bounds
