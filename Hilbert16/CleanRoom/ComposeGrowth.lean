import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCompare
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.PowerBalls
import Hilbert16.CleanRoom.PowerDerivs
import Hilbert16.CleanRoom.RealInputs
/-! # Growth of compositions and monotonicity on power balls -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology Nat
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N s : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ}

/-- A comparison holds at a lower order and a lower accuracy. -/
theorem NearOn.of_le {order order' A A' : ℕ} {f g : ℕ → Space N → ℝ}
    (h : NearOn a ρ power order A f g) (ho : order' ≤ order) (hA : A' ≤ A)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) : NearOn a ρ power order' A' f g := by
  obtain ⟨c, K, hc, hK, ev⟩ := h
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [ev, unit] with i hi hu x hx
  obtain ⟨sf, sg, d⟩ := hi x hx
  refine ⟨sf.of_le (by exact_mod_cast ho), sg.of_le (by exact_mod_cast ho), fun j hj => ?_⟩
  exact (d j (hj.trans ho)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2 hA) hK.le)

/-- A growth bound holds at a lower order and a larger loss. -/
theorem GrowOn.of_le {order order' B B' : ℕ} {f : ℕ → Space N → ℝ}
    (h : GrowOn a ρ power order B f) (ho : order' ≤ order) (hB : B ≤ B')
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) : GrowOn a ρ power order' B' f := by
  obtain ⟨c, K, hc, hK, ev⟩ := h
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [ev, unit] with i hi hu x hx
  obtain ⟨sf, d⟩ := hi x hx
  refine ⟨sf.of_le (by exact_mod_cast ho), fun j hj => ?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2 hB)
    (norm_nonneg _)).trans (d j (hj.trans ho))

/-- Equal smooth families are compared at every accuracy. -/
theorem NearOn.refl {order A : ℕ} {f : ℕ → Space N → ℝ}
    (smooth : ∀ i x, ContDiffAt ℝ order (f i) x) (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    NearOn a ρ power order A f f :=
  NearOn.of_eqOn ⟨1, one_pos, Eventually.of_forall fun i x _ => ⟨smooth i x, rfl⟩⟩ nonneg

/-- A constant has no loss. -/
theorem GrowOn.const {order B : ℕ} (c : ℝ) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    GrowOn a ρ power order B (fun _ _ => c) := by
  refine ⟨1, |c| + 1, one_pos, by positivity, ?_⟩
  filter_upwards [unit] with i hu x _
  refine ⟨contDiffAt_const, fun j _ => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    calc |c| * ρ i ^ B ≤ |c| * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hu.1.le hu.2) (abs_nonneg c)
      _ ≤ |c| + 1 := by linarith
  · rw [iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hj), Pi.zero_apply, norm_zero,
      zero_mul]
    positivity

/-- Growth of a smooth function of a finite family of growing
arguments that stay in a ball of its domain: the loss is multiplied by
the order. Source: `04-calculus.tex:197–209`, `05-elimination.tex:319–332`. -/
theorem GrowOn.comp {order : ℕ} {g : Space s → ℝ} {V : Set (Space s)} (hV : IsOpen V)
    (hg : ContDiffOn ℝ order g V) {z : Space s} {r : ℝ} (hzV : closedBall z r ⊆ V)
    {F' : ℕ → Space N → Space s} {B : ℕ}
    (grow : ∀ l, GrowOn a ρ power order B (fun i x => F' i x l))
    (inside : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (a i) (c * ρ i ^ power),
      F' i x ∈ ball z r)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    GrowOn a ρ power order (order * B) (fun i x => g (F' i x)) := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  obtain ⟨c₂, G, hc₂, hG, ev₂⟩ := GrowOn.uniform grow nonneg
  obtain ⟨c₃, hc₃, ev₃⟩ := inside
  obtain ⟨C, hC0, hC⟩ := exists_iteratedFDeriv_bound hV (isCompact_closedBall z r) hzV hg
  refine ⟨min c₂ c₃, (order)! * C * (1 + G) ^ order + 1, lt_min hc₂ hc₃, by positivity, ?_⟩
  filter_upwards [ev₂, ev₃, unit] with i e₂ e₃ hu x hx
  have hρ := hu.1
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ.le power
  let S := ball (a i) (min c₂ c₃ * ρ i ^ power)
  have in₂ : ∀ y ∈ S, y ∈ ball (a i) (c₂ * ρ i ^ power) := fun y hy => ball_min_left scale hy
  have in₃ : ∀ y ∈ S, y ∈ ball (a i) (c₃ * ρ i ^ power) := fun y hy => ball_min_right scale hy
  have sF' : ∀ y ∈ S, ContDiffAt ℝ order (F' i) y := fun y hy =>
    contDiffAt_pi.2 fun l => (e₂ y (in₂ y hy) l).1
  have ballV : ball z r ⊆ V := ball_subset_closedBall.trans hzV
  have gat : ContDiffAt ℝ order g (F' i x) := hg.contDiffAt (hV.mem_nhds (ballV (e₃ x (in₃ x hx))))
  refine ⟨gat.comp x (sF' x hx), fun j hj => ?_⟩
  have hρB : 0 < ρ i ^ B := pow_pos hρ B
  let D : ℝ := (1 + G) / ρ i ^ B
  have D1 : 1 ≤ D := by
    rw [le_div_iff₀ hρB]
    nlinarith [pow_le_one₀ (n := B) hρ.le hu.2]
  have boundF : ∀ k, 1 ≤ k → k ≤ j → ‖iteratedFDeriv ℝ k (F' i) x‖ ≤ D ^ k := by
    intro k hk1 hk
    have sk : ContDiffAt ℝ k (F' i) x := (sF' x hx).of_le (by exact_mod_cast hk.trans hj)
    refine (norm_iteratedFDeriv_pi_le sk (by positivity) fun l => ?_).trans
      (le_self_pow₀ D1 (by omega))
    have gl := (e₂ x (in₂ x hx) l).2 k (hk.trans hj)
    have e : (fun y => F' i y l) = fun y => F' i y l := rfl
    rw [le_div_iff₀ hρB]
    linarith
  have hF' : ContDiffOn ℝ order (F' i) S := fun y hy => (sF' y hy).contDiffWithinAt
  have maps : MapsTo (F' i) S V := fun y hy => ballV (e₃ y (in₃ y hy))
  have fdb := norm_iteratedFDerivWithin_comp_le (g := g) (f := F' i) (n := j)
    (N := ((order : ℕ) : WithTop ℕ∞)) hg hF' (by exact_mod_cast hj) hV.uniqueDiffOn
    isOpen_ball.uniqueDiffOn maps hx (C := C) (D := D)
    (fun k hk => by
      rw [iteratedFDerivWithin_of_isOpen k hV (maps hx)]
      exact hC k (hk.trans hj) _ (ball_subset_closedBall (e₃ x (in₃ x hx))))
    (fun k hk1 hk => by
      rw [iteratedFDerivWithin_of_isOpen k isOpen_ball hx]
      exact boundF k hk1 hk)
  rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hx] at fdb
  have pow_le : D ^ j * ρ i ^ (order * B) ≤ (1 + G) ^ j := by
    have e : D ^ j = (1 + G) ^ j / ρ i ^ (B * j) := by
      simp only [D]
      rw [div_pow, ← pow_mul]
    rw [e, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hρ _)]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hu.2 ?_) (by positivity)
    rw [Nat.mul_comm order B]
    exact Nat.mul_le_mul_left B hj
  calc ‖iteratedFDeriv ℝ j (fun x => g (F' i x)) x‖ * ρ i ^ (order * B)
      ≤ j ! * C * D ^ j * ρ i ^ (order * B) :=
        mul_le_mul_of_nonneg_right fdb (pow_nonneg hρ.le _)
    _ = j ! * C * (D ^ j * ρ i ^ (order * B)) := by ring
    _ ≤ j ! * C * (1 + G) ^ j := mul_le_mul_of_nonneg_left pow_le (by positivity)
    _ ≤ (order)! * C * (1 + G) ^ order :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hC0)
          (pow_le_pow_right₀ (by linarith) hj) (by positivity) (by positivity)
    _ ≤ (order)! * C * (1 + G) ^ order + 1 := by linarith

/-- Arguments close to accuracy at least one, whose second family stays
in the half ball, both stay in the ball once the scale is small. -/
theorem NearOn.inside {F F' : ℕ → Space N → Space s} {order A : ℕ}
    (close : ∀ l, NearOn a ρ power order A (fun i x => F i x l) (fun i x => F' i x l))
    (pos : 1 ≤ A) (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    {z : Space s} {r : ℝ} (hr : 0 < r)
    (half : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (a i) (c * ρ i ^ power),
      F' i x ∈ ball z (r / 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (a i) (c * ρ i ^ power),
      F i x ∈ ball z r ∧ F' i x ∈ ball z r := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  obtain ⟨c₁, K, hc₁, hK, ev₁⟩ := NearOn.uniform close nonneg
  obtain ⟨c₂, hc₂, ev₂⟩ := half
  have small : ∀ᶠ i in atTop, K * ρ i < r / 2 := by
    have t : Tendsto (fun i => K * ρ i) atTop (𝓝 (K * 0)) := lim.const_mul K
    rw [mul_zero] at t
    exact t.eventually (gt_mem_nhds (by positivity))
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [ev₁, ev₂, small, unit] with i e₁ e₂ hs hu x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hu.1.le power
  have h₂ := e₂ x (ball_min_right scale hx)
  have d : dist (F i x) (F' i x) ≤ K * ρ i := by
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK.le hu.1.le)).2 fun l => ?_
    have t := (e₁ x (ball_min_left scale hx) l).2.2 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at t
    calc ‖(F i x - F' i x) l‖ = ‖F i x l - F' i x l‖ := rfl
      _ ≤ K * ρ i ^ A := t
      _ ≤ K * ρ i := mul_le_mul_of_nonneg_left (pow_le_of_le_one hu.1.le hu.2 (by omega)) hK.le
  refine ⟨?_, ball_subset_ball (by linarith) h₂⟩
  rw [mem_ball] at h₂ ⊢
  calc dist (F i x) z ≤ dist (F i x) (F' i x) + dist (F' i x) z := dist_triangle _ _ _
    _ < r / 2 + r / 2 := by linarith
    _ = r := by ring


#print axioms NearOn.of_le
#print axioms GrowOn.of_le
#print axioms NearOn.refl
#print axioms GrowOn.const
#print axioms GrowOn.comp
#print axioms NearOn.inside

end Hilbert16.CleanRoom
