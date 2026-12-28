import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCompare
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReverseNear
import Hilbert16.CleanRoom.ReverseNearIn
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.TaylorDerivatives
import Hilbert16.EliminationCharts.TaylorErrors
/-! # The reverse Taylor leaf on power balls about any centers

On power balls about centers whose ordinary inputs tend to the base and
whose transverse coordinate is of the size of the transverse scale, so the reverse Taylor polynomial of a
positive operand is close to its value on the zero section to the
requested power of that scale, with all derivatives through the order.
Source: `05-elimination.tex:264–281,307–317,452–474`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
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
/-- The reverse Taylor leaf in power-ball form about any centers whose
ordinary inputs tend to the base and whose free inputs are those of the
anchors along an index tending to infinity. The room of the operand must contain
the balls, and the transverse coordinate of the centers must be of the
size of the scale. -/
theorem reverse_nearIn_at (q : ℕ → Space (N + K))
    (conv : ∀ j, Tendsto (fun i => q i (Fin.castAdd K j)) atTop (𝓝 (c j)))
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
    (free : ∀ᶠ a in atTop, ∀ i, q a (Fin.natAdd N i) = B.point (σ a) (Fin.natAdd N i)) (w : Fin N)
    (center : c w = 0) (J order requested : ℕ)
    (depth : order < J) (accuracy : requested + order ≤ J)
    {ρ : ℕ → ℝ} {power : ℕ} (hpower : 1 ≤ power) (lim : Tendsto ρ atTop (𝓝 0))
    (positive : ∀ᶠ a in atTop, 0 < ρ a) (slice : ℕ → Set (Space (N + K)))
    (room : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ a in atTop, ∀ z ∈ region q ρ power slice c₀ a,
      z ∈ ((H.packet f).get ok).core.realDomain)
    (transverse : ∃ C : ℝ, ∀ᶠ a in atTop, |q a (Fin.castAdd K w)| ≤ C * ρ a) :
    NearIn q ρ power slice order requested
      (fun _ => H.value (f.reverseTaylor w J))
      (fun _ z => H.value f (transverseCenter (Fin.castAdd K w) z)) := by
  obtain ⟨r, D, hr, hD, near⟩ := H.reverse_near f ok pos w center J order requested depth accuracy 1
  obtain ⟨c₀, hc₀, hroom⟩ := room
  obtain ⟨C, hC⟩ := transverse
  let R := (H.packet f).get ok
  obtain ⟨r₂, hr₂, sub⟩ := Metric.isOpen_iff.mp R.core.ordinaryDomain_open c R.core.ordinary_contains
  let r₀ := min r r₂
  have hr₀ : 0 < r₀ := lt_min hr hr₂
  let c' := min c₀ 1
  have hc' : 0 < c' := lt_min hc₀ one_pos
  refine ⟨c', D * (|C| + 1) ^ requested, hc', by positivity, ?_⟩
  have ord : ∀ᶠ a in atTop, ∀ j, dist (q a (Fin.castAdd K j)) (c j) < r₀ / 2 := by
    exact Filter.eventually_all.mpr fun j =>
      (Metric.tendsto_nhds.mp (conv j)) (r₀ / 2) (by positivity)
  have small : ∀ᶠ a in atTop, ρ a ≤ 1 ∧ c' * ρ a ^ power < r₀ / 2 := by
    have h1 := lim.eventually (ge_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    have h2 : Tendsto (fun a => c' * ρ a ^ power) atTop (𝓝 0) := by
      simpa only [zero_pow (by omega : power ≠ 0), mul_zero] using (lim.pow power).const_mul c'
    exact h1.and (h2.eventually (gt_mem_nhds (by positivity)))
  filter_upwards [hσ.eventually near, hroom, hC, positive, ord, small, free]
    with a hnear hroom' hCa hρ hord hsmall hfree x hx
  obtain ⟨hball, hslice⟩ := hx
  have hdist : dist x (q a) < c' * ρ a ^ power := hball
  have hpow : ρ a ^ power ≤ ρ a := pow_le_of_le_one hρ.le hsmall.1 (by omega)
  have coord : ∀ i, dist (x i) (q a i) < c' * ρ a ^ power := fun i =>
    lt_of_le_of_lt (dist_le_pi_dist x (q a) i) hdist
  have inRoom : x ∈ R.core.realDomain :=
    hroom' x ⟨ball_sub_of_le (by positivity) (min_le_left _ _) hball, hslice⟩
  have ordNear : ∀ j, dist (x (Fin.castAdd K j)) (c j) < r₀ := by
    intro j
    calc dist (x (Fin.castAdd K j)) (c j)
        ≤ dist (x (Fin.castAdd K j)) (q a (Fin.castAdd K j)) +
            dist (q a (Fin.castAdd K j)) (c j) := dist_triangle _ _ _
      _ < r₀ / 2 + r₀ / 2 := add_lt_add (lt_trans (coord _) hsmall.2) (hord j)
      _ = r₀ := by ring
  have freeNear : ∀ i, |x (Fin.natAdd N i) - B.point (σ a) (Fin.natAdd N i)| ≤ 1 := by
    intro i
    rw [← hfree i]
    have e := coord (Fin.natAdd N i)
    rw [Real.dist_eq] at e
    have : c' * ρ a ^ power ≤ 1 :=
      mul_le_one₀ (min_le_right _ _) (by positivity) (pow_le_one₀ hρ.le hsmall.1)
    linarith
  have transverseSmall : |x (Fin.castAdd K w)| ≤ (|C| + 1) * ρ a := by
    have e := coord (Fin.castAdd K w)
    rw [Real.dist_eq] at e
    have h1 : |x (Fin.castAdd K w)| ≤
        |x (Fin.castAdd K w) - q a (Fin.castAdd K w)| + |q a (Fin.castAdd K w)| := by
      have := abs_add_le (x (Fin.castAdd K w) - q a (Fin.castAdd K w)) (q a (Fin.castAdd K w))
      simpa only [sub_add_cancel] using this
    have h2 : c' * ρ a ^ power ≤ ρ a :=
      (mul_le_of_le_one_left (by positivity) (min_le_right _ _)).trans hpow
    have h3 : C * ρ a ≤ |C| * ρ a := mul_le_mul_of_nonneg_right (le_abs_self C) hρ.le
    nlinarith
  have analyticHere : AnalyticAt ℝ (H.value f) x := H.analytic_on_room f ok x inRoom
  have centerRoom : transverseCenter (Fin.castAdd K w) x ∈ R.core.realDomain := by
    have hx' := (R.core.real_domain_product x).mp inRoom
    refine (R.core.real_domain_product _).mpr ⟨sub ?_, ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hr₂]
      intro j
      by_cases hj : j = w
      · subst hj
        simp only [transverseCenter, Function.update_self, center, dist_self]
        exact hr₂
      · have ne : Fin.castAdd K j ≠ Fin.castAdd K w := fun h => hj (Fin.castAdd_injective _ _ h)
        simp only [transverseCenter, Function.update_of_ne ne]
        exact lt_of_lt_of_le (ordNear j) (min_le_right _ _)
    · have eq : (fun i => transverseCenter (Fin.castAdd K w) x (Fin.natAdd N i)) =
          fun i => x (Fin.natAdd N i) := by
        funext i
        have ne : Fin.natAdd N i ≠ Fin.castAdd K w := by
          intro h
          have := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at this
          omega
        simp only [transverseCenter, Function.update_of_ne ne]
      rw [eq]
      exact hx'.2
  have analyticCenter : AnalyticAt ℝ (H.value f) (transverseCenter (Fin.castAdd K w) x) :=
    H.analytic_on_room f ok _ centerRoom
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rw [H.reverse_value]
    exact (analyticAt_reverseTaylor analyticHere (Fin.castAdd K w) J).contDiffAt
  · exact (analyticAt_transverseCenter (Fin.castAdd K w) analyticCenter).contDiffAt
  · have bound := hnear x inRoom (fun j => lt_of_lt_of_le (ordNear j) (min_le_left _ _))
      freeNear j hj
    refine bound.trans ?_
    calc D * |x (Fin.castAdd K w)| ^ requested ≤ D * ((|C| + 1) * ρ a) ^ requested :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) transverseSmall _) hD.le
      _ = D * (|C| + 1) ^ requested * ρ a ^ requested := by rw [mul_pow]; ring

#print axioms reverse_nearIn_at

end Hilbert16.CleanRoom.StageHistory
