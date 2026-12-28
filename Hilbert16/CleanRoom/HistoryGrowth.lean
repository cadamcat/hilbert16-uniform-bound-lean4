import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReverseNearIn
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Root
/-! # Bounded jets of positive history values on cut balls

A positive formula of a stage history has bounded jets at every point
of its room whose ordinary inputs are near the base and whose free
inputs are near those of an anchor. So on cut power balls about the
anchors inside the room it grows with no loss.
Source: `05-elimination.tex:120–131,264–293,307–317`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome)
  (pos : ((H.packet f).get ok).Positive)

include ok pos in
/-- A positive formula grows with no loss on cut balls about the anchors
inside its room. -/
theorem growIn_value (order : ℕ) {ρ : ℕ → ℝ} {power : ℕ} (lim : Tendsto ρ atTop (𝓝 0))
    (positive : ∀ᶠ a in atTop, 0 < ρ a) (slice : ℕ → Set (Space (N + K)))
    (room : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ a in atTop, ∀ z ∈ region B.point ρ power slice c₀ a,
      z ∈ ((H.packet f).get ok).core.realDomain) :
    GrowIn B.point ρ power slice order 0 (fun _ => H.value f) := by
  obtain ⟨c₀, hc₀, hroom⟩ := room
  obtain ⟨r, D, hr, hD, near⟩ := H.jets_near f ok pos order 1
  let c' := min c₀ (min 1 (r / 2))
  have hc' : 0 < c' := lt_min hc₀ (lt_min one_pos (by positivity))
  refine ⟨c', D, hc', hD, ?_⟩
  have ord : ∀ᶠ a in atTop, ∀ j, dist (B.point a (Fin.castAdd K j)) (c j) < r / 2 := by
    have conv := B.ordinary_converges
    rw [tendsto_pi_nhds] at conv
    exact Filter.eventually_all.mpr fun j =>
      (Metric.tendsto_nhds.mp (conv j)) (r / 2) (by positivity)
  have unit : ∀ᶠ a in atTop, ρ a ≤ 1 := lim.eventually (ge_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  filter_upwards [near, hroom, ord, unit, positive] with a hnear hroom' hord hunit hρ x hx
  have hρp : ρ a ^ power ≤ 1 := pow_le_one₀ hρ.le hunit
  have hdist : dist x (B.point a) < c' * ρ a ^ power := hx.1
  have hc'le : c' * ρ a ^ power ≤ c' := mul_le_of_le_one_right hc'.le hρp
  have coord : ∀ i, dist (x i) (B.point a i) < c' := fun i =>
    lt_of_le_of_lt (dist_le_pi_dist x (B.point a) i) (lt_of_lt_of_le hdist hc'le)
  have inRoom : x ∈ ((H.packet f).get ok).core.realDomain :=
    hroom' x ⟨ball_sub_of_le (pow_nonneg hρ.le _) (min_le_left _ _) hx.1, hx.2⟩
  have ordNear : ∀ j, dist (x (Fin.castAdd K j)) (c j) < r := by
    intro j
    have h1 : c' ≤ r / 2 := (min_le_right _ _).trans (min_le_right _ _)
    calc dist (x (Fin.castAdd K j)) (c j)
        ≤ dist (x (Fin.castAdd K j)) (B.point a (Fin.castAdd K j)) +
            dist (B.point a (Fin.castAdd K j)) (c j) := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add (lt_of_lt_of_le (coord _) h1) (hord j)
      _ = r := by ring
  have freeNear : ∀ i, |x (Fin.natAdd N i) - B.point a (Fin.natAdd N i)| ≤ 1 := by
    intro i
    have e := coord (Fin.natAdd N i)
    rw [Real.dist_eq] at e
    have h1 : c' ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  refine ⟨(H.analytic_on_room f ok x inRoom).contDiffAt, fun j hj => ?_⟩
  rw [pow_zero, mul_one]
  exact hnear x inRoom ordNear freeNear j hj

#print axioms growIn_value

end Hilbert16.CleanRoom.StageHistory
