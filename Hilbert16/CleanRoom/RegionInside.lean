import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionFormula
/-! # Analytic arguments stay near their limits on the regions

If the arguments of an analytic operation converge at the anchors to a
real point of its domain and have bounded first derivatives on the power
regions, then on small enough regions they stay in any prescribed ball
about that point. Applied at every analytic node, this gives the inside
condition of the region calculus. Source: `05-elimination.tex:319–332`
("their analytic arguments remain in a smaller common neighborhood of
their regular limits"). -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Values with bounded first derivatives on the regions that converge at
the anchors stay in any ball about the limit. -/
theorem ball_of_limit {N s : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ}
    {slice : ℕ → Set (Space N)} {Φ : ℕ → Space N → Space s} {w : Space s}
    (grow : ∀ l, GrowIn a ρ power slice 1 0 (fun i x => Φ i x l))
    (convex : ∀ i, Convex ℝ (slice i)) (center : ∀ᶠ i in atTop, a i ∈ slice i)
    (lim : Tendsto (fun i => Φ i (a i)) atTop (𝓝 w)) (one : 1 ≤ power)
    (hρ : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i, Φ i x ∈ ball w ε := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  obtain ⟨c₀, G, hc₀, hG, ev⟩ := GrowDIn.uniform (fun l => (grow l).growDIn) nonneg
  refine ⟨c₀, hc₀, ?_⟩
  have small : ∀ᶠ i in atTop, G * c₀ * ρ i < ε / 2 := by
    have t : Tendsto (fun i => G * c₀ * ρ i) atTop (𝓝 0) := by
      simpa using hρ.const_mul (G * c₀)
    exact t.eventually (gt_mem_nhds (half_pos hε))
  have near : ∀ᶠ i in atTop, dist (Φ i (a i)) w < ε / 2 :=
    (Metric.tendsto_nhds.mp lim) (ε / 2) (half_pos hε)
  filter_upwards [ev, center, unit, small, near] with i hi hcen hu hs hn x hx
  have scale : 0 < ρ i ^ power := pow_pos hu.1 power
  have convR : Convex ℝ (region a ρ power slice c₀ i) := (convex_ball _ _).inter (convex i)
  have aR : a i ∈ region a ρ power slice c₀ i := ⟨mem_ball_self (mul_pos hc₀ scale), hcen⟩
  have lip : ∀ l, |Φ i x l - Φ i (a i) l| ≤ G * ‖x - a i‖ := by
    intro l
    have diff : ∀ z ∈ region a ρ power slice c₀ i, DifferentiableAt ℝ (fun y => Φ i y l) z :=
      fun z hz => (hi z hz l).1.differentiableAt (by norm_num)
    have bound : ∀ z ∈ region a ρ power slice c₀ i, ‖fderiv ℝ (fun y => Φ i y l) z‖ ≤ G := by
      intro z hz
      have e := (hi z hz l).2 1 le_rfl le_rfl
      rw [pow_zero, mul_one, norm_iteratedFDeriv_one] at e
      exact e
    have e := Convex.norm_image_sub_le_of_norm_fderiv_le diff bound convR aR hx
    simpa only [Real.norm_eq_abs] using e
  have hdist : ‖x - a i‖ < c₀ * ρ i ^ power := by
    rw [← dist_eq_norm]
    exact hx.1
  have hpow : ρ i ^ power ≤ ρ i := by
    calc ρ i ^ power ≤ ρ i ^ 1 := pow_le_pow_of_le_one hu.1.le hu.2 one
      _ = ρ i := pow_one _
  have step : dist (Φ i x) (Φ i (a i)) ≤ G * (c₀ * ρ i) := by
    refine (dist_pi_le_iff (mul_nonneg hG.le (mul_nonneg hc₀.le hu.1.le))).2 fun l => ?_
    rw [Real.dist_eq]
    refine (lip l).trans (mul_le_mul_of_nonneg_left ?_ hG.le)
    exact hdist.le.trans (mul_le_mul_of_nonneg_left hpow hc₀.le)
  rw [mem_ball]
  calc dist (Φ i x) w ≤ dist (Φ i x) (Φ i (a i)) + dist (Φ i (a i)) w := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 :=
        add_lt_add_of_le_of_lt (step.trans ((le_of_eq (mul_assoc G c₀ (ρ i)).symm).trans hs.le)) hn
    _ = ε := by ring

namespace PacketFormula

variable {count n m k : ℕ}

section

variable (a : ℕ → Space (n + k)) (ρ : ℕ → ℝ) (power : ℕ) (slice : ℕ → Set (Space (n + k)))
  (base' : ℕ → Fin count → Space (n + k) → ℝ) (scale' : ℕ → Space (n + k) → Space m)

/-- At every analytic node the domain is open, the operation is analytic,
the arguments converge at the anchors to a real point of the domain, and
they are bounded with bounded first derivatives on the regions. -/
def LimitsIn : PacketFormula count n m k → Prop
  | .base _ => True
  | .ordinary _ => True
  | .const _ => True
  | .monomial _ => True
  | .add f g => LimitsIn f ∧ LimitsIn g
  | .mul f g => LimitsIn f ∧ LimitsIn g
  | .deriv _ f => LimitsIn f
  | .freeDeriv _ f => LimitsIn f
  | .analytic s G U args => (∀ l, LimitsIn (args l)) ∧ IsOpen U ∧ AnalyticOnNhd ℂ G U ∧
      ∃ w : Space s, w ∈ realPoints U ∧
        Tendsto (fun i l => eval (base' i) (scale' i) (args l) (a i)) atTop (𝓝 w) ∧
        ∀ l, GrowIn a ρ power slice 1 0 (fun i x => eval (base' i) (scale' i) (args l) x)

end

variable {a : ℕ → Space (n + k)} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space (n + k))}
  {base' : ℕ → Fin count → Space (n + k) → ℝ} {scale' : ℕ → Space (n + k) → Space m}

/-- Limits and bounded first derivatives at every analytic node give the
inside condition on small regions. -/
theorem InsideIn.of_limitsIn (convex : ∀ i, Convex ℝ (slice i))
    (center : ∀ᶠ i in atTop, a i ∈ slice i) (one : 1 ≤ power)
    (hρ : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    ∀ f : PacketFormula count n m k, LimitsIn a ρ power slice base' scale' f →
      InsideIn a ρ power slice base' scale' f
  | .base _, _ => trivial
  | .ordinary _, _ => trivial
  | .const _, _ => trivial
  | .monomial _, _ => trivial
  | .add f g, h => ⟨InsideIn.of_limitsIn convex center one hρ unit f h.1,
      InsideIn.of_limitsIn convex center one hρ unit g h.2⟩
  | .mul f g, h => ⟨InsideIn.of_limitsIn convex center one hρ unit f h.1,
      InsideIn.of_limitsIn convex center one hρ unit g h.2⟩
  | .deriv _ f, h => InsideIn.of_limitsIn convex center one hρ unit f h
  | .freeDeriv _ f, h => InsideIn.of_limitsIn convex center one hρ unit f h
  | .analytic s G U args, ⟨hargs, hU, hG, w, hw, lim, grow⟩ => by
    have hopen : IsOpen (realPoints U) :=
      hU.preimage (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hopen w hw
    obtain ⟨c, hc, ev⟩ := ball_of_limit
      (Φ := fun i x l => eval (base' i) (scale' i) (args l) x) grow convex center lim one hρ unit
      (half_pos (half_pos hr))
    exact ⟨fun l => InsideIn.of_limitsIn convex center one hρ unit (args l) (hargs l), hU, hG,
      w, r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hb, c, hc, ev⟩

end PacketFormula

#print axioms ball_of_limit
#print axioms PacketFormula.InsideIn.of_limitsIn

end Hilbert16.CleanRoom
