import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # Exact correction by the power inverse of the square map

The target lies in the prescribed image ball once its discrepancy
is small at the image power. Paying the inverse Jacobian loss also
makes the displacement smaller than each fixed fraction of the
requested power radius.
Source: `05-elimination.tex:184–200,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N pw : ℕ} {a x : ℕ → Space N} {ρ : ℕ → ℝ}

theorem PowerMove.lower {smaller : ℕ} (move : PowerMove a x ρ pw) (le : smaller ≤ pw)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    PowerMove a x ρ smaller := by
  intro c hc
  filter_upwards [move c hc, unit] with i hi hu
  exact hi.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2 le) hc.le)

theorem PowerMove.inverse {y z : ℕ → Space N} {loss : ℕ} {K : ℝ} (hK : 0 < K)
    (move : PowerMove a x ρ (pw + loss)) (pos : ∀ᶠ i in atTop, 0 < ρ i)
    (bound : ∀ᶠ i in atTop, dist (z i) (y i) ≤ K * (ρ i ^ loss)⁻¹ * dist (x i) (a i)) :
    PowerMove y z ρ pw := by
  intro c hc
  filter_upwards [move (c / K) (div_pos hc hK), pos, bound] with i hi hp hb
  refine hb.trans_lt ((mul_lt_mul_of_pos_left hi (by positivity : 0 < K * (ρ i ^ loss)⁻¹)).trans_eq ?_)
  rw [pow_add]
  field_simp

namespace Layout

variable {T : Type} {m k n e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {L : Layout C e r} {p : Powers} {accuracy : Option ℕ}

/-- The chosen inverse is the one supplied by the existing layout bound. -/
theorem Bounds.correct_square (bounds : L.Bounds ρ order p accuracy)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) {target : ℕ → Space (X.n + e)}
    (move : PowerMove (fun i => L.square i (L.anchor i)) target ρ
      (max p.image (pw + p.inverseJacobian))) :
    ∃ (z : ℕ → Space (X.n + e)) (K : ℝ), 0 < K ∧ PowerMove L.anchor z ρ pw ∧
      ∀ᶠ i in atTop, z i ∈ L.domain i ∧ L.square i (z i) = target i ∧
        dist (z i) (L.anchor i) ≤ K * (ρ i ^ p.inverseJacobian)⁻¹ *
          dist (target i) (L.square i (L.anchor i)) := by
  classical
  obtain ⟨c, s, t, K, _, _, ht, hK, ev⟩ := bounds
  let ok (i : ℕ) (u : Space (X.n + e)) : Prop :=
    u ∈ L.domain i ∧ L.square i u = target i ∧
    dist u (L.anchor i) ≤ K * (ρ i ^ p.inverseJacobian)⁻¹ *
      dist (target i) (L.square i (L.anchor i))
  have sol : ∀ᶠ i in atTop, ∃ u, ok i u := by
    filter_upwards [ev, move.lower (le_max_left _ _) unit t ht] with i hi near
    obtain ⟨_, room, _, _, _, B, _⟩ := hi
    have mem : target i ∈ ball (L.square i (L.anchor i)) (t * ρ i ^ p.image) := near
    refine ⟨B.inverse (target i), room (B.maps_to _ mem), B.right_inverse _ mem, ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact B.correction _ mem
  let z (i : ℕ) := if h : ∃ u, ok i u then h.choose else L.anchor i
  have good : ∀ᶠ i in atTop, ok i (z i) := by
    filter_upwards [sol] with i hi
    rw [show z i = hi.choose from dite_eq_left hi]
    exact hi.choose_spec
  exact ⟨z, K, hK, PowerMove.inverse hK (move.lower (le_max_right _ _) unit)
    (unit.mono fun _ h => h.1) (good.mono fun _ h => h.2.2), good⟩

end Layout

#print axioms PowerMove.lower
#print axioms PowerMove.inverse
#print axioms Layout.Bounds.correct_square

end Hilbert16.CleanRoom
