import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.MapsGrowth
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
/-! # Growth of derivatives only

Pulling a comparison back along a map uses the derivatives of the map
of positive order only, so free coordinates, whose values at the
anchors need not stay bounded, may serve as components. A continuous
linear map has constant derivatives, and powers of a growing family
grow. Source: `05-elimination.tex:264–293,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology Nat
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N M : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}
  {a' : ℕ → Space M} {power' : ℕ} {slice' : ℕ → Set (Space M)}

/-- A scalar family is smooth with derivatives of positive order through
`order` of size at most `K ρ^(-loss)` on the cut power balls. -/
def GrowDIn (a : ℕ → Space N) (ρ : ℕ → ℝ) (power : ℕ) (slice : ℕ → Set (Space N))
    (order loss : ℕ) (f : ℕ → Space N → ℝ) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i,
    ContDiffAt ℝ order (f i) x ∧
      ∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j (f i) x‖ * ρ i ^ loss ≤ K

theorem GrowIn.growDIn {order B : ℕ} {f : ℕ → Space N → ℝ}
    (h : GrowIn a ρ power slice order B f) : GrowDIn a ρ power slice order B f := by
  obtain ⟨c, K, hc, hK, ev⟩ := h
  exact ⟨c, K, hc, hK, ev.mono fun i hi x hx => ⟨(hi x hx).1, fun j _ hj => (hi x hx).2 j hj⟩⟩

theorem GrowDIn.uniform {order B : ℕ} {ι : Type} [Fintype ι] {f : ι → ℕ → Space N → ℝ}
    (h : ∀ l, GrowDIn a ρ power slice order B (f l)) (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i, ∀ l,
      ContDiffAt ℝ order (f l i) x ∧
        ∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j (f l i) x‖ * ρ i ^ B ≤ K := by
  choose c K hc hK ev using h
  have S : 0 ≤ ∑ l, 1 / c l := Finset.sum_nonneg fun l _ => (one_div_pos.mpr (hc l)).le
  have SK : 0 ≤ ∑ l, K l := Finset.sum_nonneg fun l _ => (hK l).le
  refine ⟨1 / (1 + ∑ l, 1 / c l), 1 + ∑ l, K l, one_div_pos.mpr (by linarith), by linarith, ?_⟩
  filter_upwards [Filter.eventually_all.mpr ev, nonneg] with i hi hρ x hx l
  have cl : 1 / (1 + ∑ l, 1 / c l) ≤ c l := by
    rw [div_le_iff₀ (by linarith)]
    have : 1 / c l ≤ ∑ l, 1 / c l :=
      Finset.single_le_sum (f := fun l => 1 / c l) (fun l _ => (one_div_pos.mpr (hc l)).le)
        (Finset.mem_univ l)
    have hcl := hc l
    calc 1 = c l * (1 / c l) := by field_simp
      _ ≤ c l * (1 + ∑ l, 1 / c l) := by gcongr; linarith
  obtain ⟨s₁, d⟩ := hi l x (mem_region_of_le (pow_nonneg hρ _) cl hx)
  refine ⟨s₁, fun j hj1 hj => (d j hj1 hj).trans ?_⟩
  have := Finset.single_le_sum (f := K) (fun l _ => (hK l).le) (Finset.mem_univ l)
  linarith

/-- `growth_powers` from the derivatives of positive order. -/
theorem growth_powers' {Φ : Space N → Space M} {x : Space N} {n B : ℕ} {r G : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hG : 0 < G) (hΦ : ContDiffAt ℝ n Φ x)
    (grow : ∀ l, ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j (fun y => Φ y l) x‖ * r ^ B ≤ G) :
    ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k Φ x‖ ≤ ((1 + G) / r ^ B) ^ k := by
  intro k hk1 hk
  have hrB : 0 < r ^ B := pow_pos hr B
  have D1 : 1 ≤ (1 + G) / r ^ B := by
    rw [le_div_iff₀ hrB]
    nlinarith [pow_le_one₀ (n := B) hr.le hr1]
  refine (norm_iteratedFDeriv_pi_le (hΦ.of_le (by exact_mod_cast hk)) (by positivity)
    fun l => ?_).trans (le_self_pow₀ D1 (by omega))
  rw [le_div_iff₀ hrB]
  linarith [grow l k hk1 hk]

namespace NearIn

/-- `comp_right` from the derivatives of positive order of the map. -/
theorem comp_right' {order A B : ℕ} {f g : ℕ → Space M → ℝ} {Φ : ℕ → Space N → Space M}
    (h : NearIn a' ρ power' slice' order A f g)
    (grow : ∀ l, GrowDIn a ρ power slice order B (fun i x => Φ i x l))
    (maps : MapsRegions a ρ power slice a' power' slice' Φ) (le : order * B ≤ A)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    NearIn a ρ power slice order (A - order * B) (fun i x => f i (Φ i x))
      (fun i x => g i (Φ i x)) := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  obtain ⟨c', K, hc', hK, ev⟩ := h
  obtain ⟨c₁, hc₁, evm⟩ := maps c' hc'
  obtain ⟨c₂, G, hc₂, hG, ev₂⟩ := GrowDIn.uniform grow nonneg
  refine ⟨min c₁ c₂, (order)! * K * (1 + G) ^ order, lt_min hc₁ hc₂, by positivity, ?_⟩
  filter_upwards [ev, evm, ev₂, unit] with i e em e₂ hu x hx
  have hρ := hu.1
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ.le power
  have x₁ := mem_region_of_le scale (min_le_left _ _) hx
  have x₂ := mem_region_of_le scale (min_le_right _ _) hx
  obtain ⟨sf, sg, d⟩ := e _ (em x x₁)
  have sΦ : ContDiffAt ℝ order (Φ i) x := contDiffAt_pi.2 fun l => (e₂ x x₂ l).1
  refine ⟨sf.comp x sΦ, sg.comp x sΦ, fun j hj => ?_⟩
  have sd : ContDiffAt ℝ j (fun y => f i y - g i y) (Φ i x) :=
    (sf.sub sg).of_le (by exact_mod_cast hj)
  have fdb := norm_iteratedFDeriv_comp_le_at sd (sΦ.of_le (by exact_mod_cast hj))
    (C := K * ρ i ^ A) (D := (1 + G) / ρ i ^ B) (fun k hk => d k (hk.trans hj))
    (fun k hk1 hk => growth_powers' hρ hu.2 hG sΦ
      (fun l j' hj1 hj' => (e₂ x x₂ l).2 j' hj1 hj') k hk1 (hk.trans hj))
  have split : ρ i ^ A = ρ i ^ (A - order * B) * ρ i ^ (order * B) := by
    rw [← pow_add, Nat.sub_add_cancel le]
  have sc := faa_scale hρ hu.2 hG.le (B := B) hj
  have eq : (fun z => f i (Φ i z) - g i (Φ i z)) = (fun y => f i y - g i y) ∘ Φ i := rfl
  rw [eq]
  calc ‖iteratedFDeriv ℝ j ((fun y => f i y - g i y) ∘ Φ i) x‖
      ≤ j ! * (K * ρ i ^ A) * ((1 + G) / ρ i ^ B) ^ j := fdb
    _ = j ! * K * ρ i ^ (A - order * B) * (((1 + G) / ρ i ^ B) ^ j * ρ i ^ (order * B)) := by
        rw [split]; ring
    _ ≤ j ! * K * ρ i ^ (A - order * B) * (1 + G) ^ order :=
        mul_le_mul_of_nonneg_left sc (by positivity)
    _ ≤ (order)! * K * ρ i ^ (A - order * B) * (1 + G) ^ order :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.factorial_le hj) hK.le) (pow_nonneg hρ.le _)) (by positivity)
    _ = (order)! * K * (1 + G) ^ order * ρ i ^ (A - order * B) := by ring

end NearIn

/-- `MapsRegions.of_growIn` from first derivatives only. -/
theorem MapsRegions.of_growDIn {Φ : ℕ → Space N → Space M} {order : ℕ} (one : 1 ≤ order)
    (grow : ∀ l, GrowDIn a ρ power slice order 0 (fun i x => Φ i x l))
    (convex : ∀ i, Convex ℝ (slice i))
    (center : ∀ᶠ i in atTop, a i ∈ slice i ∧ Φ i (a i) = a' i)
    (into : ∀ᶠ i in atTop, ∀ x ∈ slice i, Φ i x ∈ slice' i)
    (le : power' ≤ power) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    MapsRegions a ρ power slice a' power' slice' Φ := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  obtain ⟨c₀, G, hc₀, hG, ev⟩ := GrowDIn.uniform grow nonneg
  intro c' hc'
  have hcG : 0 < c' / (G + 1) := div_pos hc' (by linarith)
  refine ⟨min c₀ (c' / (G + 1)), lt_min hc₀ hcG, ?_⟩
  filter_upwards [ev, center, into, unit] with i hi hcen hin hu x hx
  have hρ := hu.1
  have scale : 0 < ρ i ^ power := pow_pos hρ power
  have convR : Convex ℝ (region a ρ power slice c₀ i) := (convex_ball _ _).inter (convex i)
  have aR : a i ∈ region a ρ power slice c₀ i := ⟨mem_ball_self (mul_pos hc₀ scale), hcen.1⟩
  have xR : x ∈ region a ρ power slice c₀ i := mem_region_of_le scale.le (min_le_left _ _) hx
  have lip : ∀ l, |Φ i x l - Φ i (a i) l| ≤ G * ‖x - a i‖ := by
    intro l
    have diff : ∀ z ∈ region a ρ power slice c₀ i, DifferentiableAt ℝ (fun y => Φ i y l) z :=
      fun z hz => (hi z hz l).1.differentiableAt
        (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp one))
    have bound : ∀ z ∈ region a ρ power slice c₀ i, ‖fderiv ℝ (fun y => Φ i y l) z‖ ≤ G := by
      intro z hz
      have e := (hi z hz l).2 1 le_rfl one
      rw [pow_zero, mul_one, norm_iteratedFDeriv_one] at e
      exact e
    have e := Convex.norm_image_sub_le_of_norm_fderiv_le diff bound convR aR xR
    simpa only [Real.norm_eq_abs] using e
  refine ⟨?_, hin x hx.2⟩
  rw [mem_ball, ← hcen.2]
  have hdist : ‖x - a i‖ < min c₀ (c' / (G + 1)) * ρ i ^ power := by
    rw [← dist_eq_norm]
    exact hx.1
  have step : dist (Φ i x) (Φ i (a i)) ≤ G * ‖x - a i‖ := by
    refine (dist_pi_le_iff (mul_nonneg hG.le (norm_nonneg _))).2 fun l => ?_
    rw [Real.dist_eq]
    exact lip l
  have small : G * (c' / (G + 1)) < c' := by
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    nlinarith
  calc dist (Φ i x) (Φ i (a i)) ≤ G * ‖x - a i‖ := step
    _ ≤ G * (c' / (G + 1) * ρ i ^ power) :=
        mul_le_mul_of_nonneg_left
          (hdist.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) scale.le)) hG.le
    _ = (G * (c' / (G + 1))) * ρ i ^ power := by ring
    _ < c' * ρ i ^ power := mul_lt_mul_of_pos_right small scale
    _ ≤ c' * ρ i ^ power' :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hu.2 le) hc'.le

/-- The derivatives of positive order of a continuous linear map do not
depend on the point. -/
theorem iteratedFDeriv_clm_succ (L : Space N →L[ℝ] ℝ) (n : ℕ) (x y : Space N) :
    iteratedFDeriv ℝ (n + 1) L x = iteratedFDeriv ℝ (n + 1) L y := by
  have e : (fun z : Space N => fderiv ℝ L z) = fun _ => L := funext fun z => L.fderiv
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply, e]
  congr 1
  rcases n with _ | n
  · simp [iteratedFDeriv_zero_eq_comp]
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
    rfl

/-- A continuous linear map grows in its derivatives with no loss. -/
theorem GrowDIn.of_clm {order : ℕ} (L : Space N →L[ℝ] ℝ) :
    GrowDIn a ρ power slice order 0 (fun _ x => L x) := by
  refine ⟨1, 1 + ∑ j : Fin (order + 1), ‖iteratedFDeriv ℝ j L 0‖, one_pos, by positivity,
    Eventually.of_forall fun i x _ => ⟨L.contDiff.contDiffAt, fun j hj1 hj => ?_⟩⟩
  rw [pow_zero, mul_one]
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have same := iteratedFDeriv_clm_succ L n x 0
  change ‖iteratedFDeriv ℝ (n + 1) L x‖ ≤ _
  rw [same]
  have := Finset.single_le_sum (f := fun j : Fin (order + 1) => ‖iteratedFDeriv ℝ j L 0‖)
    (fun j _ => norm_nonneg _) (Finset.mem_univ ⟨n + 1, by omega⟩)
  simp only at this
  linarith

/-- Powers of a growing family grow with no loss. -/
theorem GrowIn.pow {order : ℕ} {f : ℕ → Space N → ℝ} (h : GrowIn a ρ power slice order 0 f)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    ∀ p : ℕ, GrowIn a ρ power slice order 0 (fun i x => f i x ^ p)
  | 0 => by
    simpa only [pow_zero] using (GrowIn.const (a := a) (slice := slice) (power := power)
      (order := order) (B := 0) 1 unit)
  | p + 1 => by
    have step := GrowIn.mul (GrowIn.pow h unit p) h (unit.mono fun _ h => h.1.le)
    simpa only [pow_succ, add_zero] using step

#print axioms GrowIn.growDIn
#print axioms GrowDIn.uniform
#print axioms growth_powers'
#print axioms NearIn.comp_right'
#print axioms MapsRegions.of_growDIn
#print axioms iteratedFDeriv_clm_succ
#print axioms GrowDIn.of_clm
#print axioms GrowIn.pow

end Hilbert16.CleanRoom
