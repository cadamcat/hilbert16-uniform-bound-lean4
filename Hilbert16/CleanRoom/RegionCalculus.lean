import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCompare
import Hilbert16.CleanRoom.ComposeGrowth
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.ParamIntegral
import Hilbert16.CleanRoom.PowerBalls
import Hilbert16.CleanRoom.PowerDerivs
/-! # Comparisons on power balls cut to a slice

The comparisons of the replay hold at the original free inputs of the
anchors. The jets there include every independent direction, so the
derivatives are those of the actual maps; only the points are restricted.
Every bound below is pointwise, and smoothness is used on a neighbourhood
of the point. Source: `05-elimination.tex:96–98,264–293,319–332,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric MeasureTheory
open scoped Topology Interval Nat ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N s : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}

/-- The power ball about the `i`-th anchor, cut to the `i`-th slice. -/
def region (a : ℕ → Space N) (ρ : ℕ → ℝ) (power : ℕ) (slice : ℕ → Set (Space N)) (c : ℝ)
    (i : ℕ) : Set (Space N) :=
  ball (a i) (c * ρ i ^ power) ∩ slice i

theorem mem_region_of_le {c c' : ℝ} {i : ℕ} {x : Space N} (hρ : 0 ≤ ρ i ^ power) (le : c ≤ c')
    (hx : x ∈ region a ρ power slice c i) : x ∈ region a ρ power slice c' i :=
  ⟨ball_sub_of_le hρ le hx.1, hx.2⟩

/-- Two scalar families are smooth and close to accuracy `ρ^accuracy`
in `C^order` on the cut power balls. -/
def NearIn (a : ℕ → Space N) (ρ : ℕ → ℝ) (power : ℕ) (slice : ℕ → Set (Space N))
    (order accuracy : ℕ) (f g : ℕ → Space N → ℝ) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i,
    ContDiffAt ℝ order (f i) x ∧ ContDiffAt ℝ order (g i) x ∧
    ∀ j ≤ order, ‖iteratedFDeriv ℝ j (fun z => f i z - g i z) x‖ ≤ K * ρ i ^ accuracy

/-- A scalar family is smooth with derivatives through `order` of size at
most `K ρ^(-loss)` on the cut power balls. -/
def GrowIn (a : ℕ → Space N) (ρ : ℕ → ℝ) (power : ℕ) (slice : ℕ → Set (Space N))
    (order loss : ℕ) (f : ℕ → Space N → ℝ) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i,
    ContDiffAt ℝ order (f i) x ∧ ∀ j ≤ order, ‖iteratedFDeriv ℝ j (f i) x‖ * ρ i ^ loss ≤ K

theorem natCast_ne_infty (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≠ ∞ := by simp

/-- The Leibniz bound at a point where both factors are smooth. -/
theorem norm_iteratedFDeriv_mul_le_at {f g : Space N → ℝ} {x : Space N} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have ev := (hf.eventually (natCast_ne_infty n)).and (hg.eventually (natCast_ne_infty n))
  obtain ⟨t, ht, topen, hxt⟩ := _root_.mem_nhds_iff.1 ev
  exact norm_iteratedFDeriv_mul_le_of_isOpen topen (fun y hy => (ht hy).1) (fun y hy => (ht hy).2)
    hxt

namespace NearIn

theorem add {order A : ℕ} {f₁ g₁ f₂ g₂ : ℕ → Space N → ℝ}
    (h₁ : NearIn a ρ power slice order A f₁ g₁) (h₂ : NearIn a ρ power slice order A f₂ g₂)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    NearIn a ρ power slice order A (fun i z => f₁ i z + f₂ i z) (fun i z => g₁ i z + g₂ i z) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, ev₁⟩ := h₁
  obtain ⟨c₂, K₂, hc₂, hK₂, ev₂⟩ := h₂
  refine ⟨min c₁ c₂, K₁ + K₂, lt_min hc₁ hc₂, add_pos hK₁ hK₂, ?_⟩
  filter_upwards [ev₁, ev₂, nonneg] with i e₁ e₂ hρ x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ power
  obtain ⟨sf₁, sg₁, d₁⟩ := e₁ x (mem_region_of_le scale (min_le_left _ _) hx)
  obtain ⟨sf₂, sg₂, d₂⟩ := e₂ x (mem_region_of_le scale (min_le_right _ _) hx)
  refine ⟨sf₁.add sf₂, sg₁.add sg₂, fun j hj => ?_⟩
  have split : (fun z => (f₁ i z + f₂ i z) - (g₁ i z + g₂ i z)) =
      (fun z => f₁ i z - g₁ i z) + (fun z => f₂ i z - g₂ i z) := by
    funext z
    simp only [Pi.add_apply]
    ring
  have s₁ : ContDiffAt ℝ j (fun z => f₁ i z - g₁ i z) x := (sf₁.sub sg₁).of_le (by exact_mod_cast hj)
  have s₂ : ContDiffAt ℝ j (fun z => f₂ i z - g₂ i z) x := (sf₂.sub sg₂).of_le (by exact_mod_cast hj)
  rw [split, iteratedFDeriv_add_apply s₁ s₂, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (d₁ j hj) (d₂ j hj))

/-- The product of two comparisons, paying the growth of the factors. -/
theorem mul {order A B : ℕ} {f₁ g₁ f₂ g₂ : ℕ → Space N → ℝ}
    (h₁ : NearIn a ρ power slice order A f₁ g₁) (h₂ : NearIn a ρ power slice order A f₂ g₂)
    (gf₂ : GrowIn a ρ power slice order B f₂) (gg₁ : GrowIn a ρ power slice order B g₁)
    (le : B ≤ A) (pos : ∀ᶠ i in atTop, 0 < ρ i) :
    NearIn a ρ power slice order (A - B) (fun i z => f₁ i z * f₂ i z)
      (fun i z => g₁ i z * g₂ i z) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, ev₁⟩ := h₁
  obtain ⟨c₂, K₂, hc₂, hK₂, ev₂⟩ := h₂
  obtain ⟨c₃, G₂, hc₃, hG₂, ev₃⟩ := gf₂
  obtain ⟨c₄, G₁, hc₄, hG₁, ev₄⟩ := gg₁
  refine ⟨min (min c₁ c₂) (min c₃ c₄), 2 ^ order * (K₁ * G₂ + K₂ * G₁),
    lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄), by positivity, ?_⟩
  filter_upwards [ev₁, ev₂, ev₃, ev₄, pos] with i e₁ e₂ e₃ e₄ hρ x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ.le power
  have x₁ := mem_region_of_le scale ((min_le_left _ _).trans (min_le_left _ _)) hx
  have x₂ := mem_region_of_le scale ((min_le_left _ _).trans (min_le_right _ _)) hx
  have x₃ := mem_region_of_le scale ((min_le_right _ _).trans (min_le_left _ _)) hx
  have x₄ := mem_region_of_le scale ((min_le_right _ _).trans (min_le_right _ _)) hx
  refine ⟨(e₁ x x₁).1.mul (e₂ x x₂).1, (e₁ x x₁).2.1.mul (e₂ x x₂).2.1, fun j hj => ?_⟩
  have split : (fun z => f₁ i z * f₂ i z - g₁ i z * g₂ i z) =
      (fun z => (f₁ i z - g₁ i z) * f₂ i z) + (fun z => (f₂ i z - g₂ i z) * g₁ i z) := by
    funext z
    simp only [Pi.add_apply]
    ring
  have smooth₁ : ContDiffAt ℝ j (fun z => f₁ i z - g₁ i z) x :=
    ((e₁ x x₁).1.sub (e₁ x x₁).2.1).of_le (by exact_mod_cast hj)
  have smooth₂ : ContDiffAt ℝ j (fun z => f₂ i z - g₂ i z) x :=
    ((e₂ x x₂).1.sub (e₂ x x₂).2.1).of_le (by exact_mod_cast hj)
  have smoothF : ContDiffAt ℝ j (f₂ i) x := (e₂ x x₂).1.of_le (by exact_mod_cast hj)
  have smoothG : ContDiffAt ℝ j (g₁ i) x := (e₁ x x₁).2.1.of_le (by exact_mod_cast hj)
  have t₁ := norm_iteratedFDeriv_mul_le_at smooth₁ smoothF
  have t₂ := norm_iteratedFDeriv_mul_le_at smooth₂ smoothG
  have b₁ := leibniz_small_grow hρ le (fun j' hj' => (e₁ x x₁).2.2 j' (hj'.trans hj))
    (fun j' hj' => (e₃ x x₃).2 j' (hj'.trans hj)) hK₁.le
  have b₂ := leibniz_small_grow hρ le (fun j' hj' => (e₂ x x₂).2.2 j' (hj'.trans hj))
    (fun j' hj' => (e₄ x x₄).2 j' (hj'.trans hj)) hK₂.le
  have m₁ : ContDiffAt ℝ j (fun z => (f₁ i z - g₁ i z) * f₂ i z) x := smooth₁.mul smoothF
  have m₂ : ContDiffAt ℝ j (fun z => (f₂ i z - g₂ i z) * g₁ i z) x := smooth₂.mul smoothG
  have two : (2 : ℝ) ^ j ≤ 2 ^ order := pow_le_pow_right₀ (by norm_num) hj
  have r : 0 ≤ ρ i ^ (A - B) := pow_nonneg hρ.le _
  rw [split, iteratedFDeriv_add_apply m₁ m₂]
  calc _ ≤ ‖iteratedFDeriv ℝ j (fun z => (f₁ i z - g₁ i z) * f₂ i z) x‖ +
        ‖iteratedFDeriv ℝ j (fun z => (f₂ i z - g₂ i z) * g₁ i z) x‖ := norm_add_le _ _
    _ ≤ 2 ^ j * (K₁ * G₂) * ρ i ^ (A - B) + 2 ^ j * (K₂ * G₁) * ρ i ^ (A - B) :=
        add_le_add (t₁.trans b₁) (t₂.trans b₂)
    _ ≤ 2 ^ order * (K₁ * G₂) * ρ i ^ (A - B) + 2 ^ order * (K₂ * G₁) * ρ i ^ (A - B) := by
        gcongr
    _ = 2 ^ order * (K₁ * G₂ + K₂ * G₁) * ρ i ^ (A - B) := by ring

/-- A family close to a growing one grows at most as fast. -/
theorem growIn {order A B : ℕ} {f g : ℕ → Space N → ℝ} (h : NearIn a ρ power slice order A f g)
    (hg : GrowIn a ρ power slice order B g) (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    GrowIn a ρ power slice order B f := by
  obtain ⟨c₁, K₁, hc₁, hK₁, ev₁⟩ := h
  obtain ⟨c₂, G, hc₂, hG, ev₂⟩ := hg
  refine ⟨min c₁ c₂, G + K₁, lt_min hc₁ hc₂, add_pos hG hK₁, ?_⟩
  filter_upwards [ev₁, ev₂, unit] with i e₁ e₂ hu x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hu.1 power
  obtain ⟨sf, sg, d⟩ := e₁ x (mem_region_of_le scale (min_le_left _ _) hx)
  obtain ⟨-, dg⟩ := e₂ x (mem_region_of_le scale (min_le_right _ _) hx)
  refine ⟨sf, fun j hj => ?_⟩
  have split : f i = (fun z => f i z - g i z) + g i := by
    funext z
    simp
  have s₁ : ContDiffAt ℝ j (fun z => f i z - g i z) x := (sf.sub sg).of_le (by exact_mod_cast hj)
  have s₂ : ContDiffAt ℝ j (g i) x := sg.of_le (by exact_mod_cast hj)
  have pA : ρ i ^ A ≤ 1 := pow_le_one₀ hu.1 hu.2
  have pB : ρ i ^ B ≤ 1 := pow_le_one₀ hu.1 hu.2
  have pB0 : 0 ≤ ρ i ^ B := pow_nonneg hu.1 B
  rw [split, iteratedFDeriv_add_apply s₁ s₂]
  calc ‖iteratedFDeriv ℝ j (fun z => f i z - g i z) x + iteratedFDeriv ℝ j (g i) x‖ * ρ i ^ B
      ≤ (‖iteratedFDeriv ℝ j (fun z => f i z - g i z) x‖ + ‖iteratedFDeriv ℝ j (g i) x‖) *
          ρ i ^ B := mul_le_mul_of_nonneg_right (norm_add_le _ _) pB0
    _ = ‖iteratedFDeriv ℝ j (fun z => f i z - g i z) x‖ * ρ i ^ B +
          ‖iteratedFDeriv ℝ j (g i) x‖ * ρ i ^ B := by ring
    _ ≤ K₁ * 1 * 1 + G := by
        refine add_le_add ?_ (dg j hj)
        calc ‖iteratedFDeriv ℝ j (fun z => f i z - g i z) x‖ * ρ i ^ B
            ≤ K₁ * ρ i ^ A * ρ i ^ B := mul_le_mul_of_nonneg_right (d j hj) pB0
          _ ≤ K₁ * 1 * 1 := by gcongr
    _ = G + K₁ := by ring

/-- A comparison through one more order compares the directional
derivatives. -/
theorem deriv {order A : ℕ} {f g : ℕ → Space N → ℝ}
    (h : NearIn a ρ power slice (order + 1) A f g) (v : Space N)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    NearIn a ρ power slice order A (fun i z => fderiv ℝ (f i) z v)
      (fun i z => fderiv ℝ (g i) z v) := by
  obtain ⟨c, K, hc, hK, ev⟩ := h
  refine ⟨c, K * (‖v‖ + 1), hc, by positivity, ?_⟩
  filter_upwards [ev, nonneg] with i hi hρ x hx
  obtain ⟨sf, sg, d⟩ := hi x hx
  have df : ContDiffAt ℝ order (fun z => fderiv ℝ (f i) z v) x :=
    (sf.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const
  have dg : ContDiffAt ℝ order (fun z => fderiv ℝ (g i) z v) x :=
    (sg.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const
  refine ⟨df, dg, fun j hj => ?_⟩
  have near : (fun z => fderiv ℝ (f i) z v - fderiv ℝ (g i) z v) =ᶠ[𝓝 x]
      (fun z => fderiv ℝ (fun w => f i w - g i w) z v) := by
    filter_upwards [sf.eventually (natCast_ne_infty _), sg.eventually (natCast_ne_infty _)]
      with z sfz sgz
    have e : (fun w => f i w - g i w) = f i - g i := rfl
    rw [e, fderiv_sub (sfz.differentiableAt (by simp)) (sgz.differentiableAt (by simp))]
    rfl
  rw [(near.iteratedFDeriv ℝ j).self_of_nhds]
  have smooth : ContDiffAt ℝ (j + 1 : ℕ) (fun w => f i w - g i w) x :=
    (sf.sub sg).of_le (by exact_mod_cast Nat.succ_le_succ hj)
  have pA : 0 ≤ ρ i ^ A := pow_nonneg hρ A
  calc _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (j + 1) (fun w => f i w - g i w) x‖ :=
        norm_iteratedFDeriv_dir_le smooth v
    _ ≤ ‖v‖ * (K * ρ i ^ A) := mul_le_mul_of_nonneg_left (d (j + 1) (by omega)) (norm_nonneg v)
    _ ≤ (‖v‖ + 1) * (K * ρ i ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hK.le pA)
    _ = K * (‖v‖ + 1) * ρ i ^ A := by ring

/-- Families agreeing near every point of the cut balls are compared at
every accuracy. -/
theorem of_eventuallyEq {order A : ℕ} {f g : ℕ → Space N → ℝ}
    (smooth : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i,
      ContDiffAt ℝ order (f i) x ∧ f i =ᶠ[𝓝 x] g i)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    NearIn a ρ power slice order A f g := by
  obtain ⟨c, hc, ev⟩ := smooth
  refine ⟨c, 1, hc, one_pos, ?_⟩
  filter_upwards [ev, nonneg] with i hi hρ x hx
  obtain ⟨sf, e⟩ := hi x hx
  have near : (fun z => f i z - g i z) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [e] with z hz
    rw [hz, sub_self]
  refine ⟨sf, sf.congr_of_eventuallyEq e.symm, fun j _ => ?_⟩
  rw [(near.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
  exact mul_nonneg zero_le_one (pow_nonneg hρ A)

/-- Equal smooth families are compared at every accuracy. -/
theorem refl {order A : ℕ} {f : ℕ → Space N → ℝ}
    (smooth : ∀ i x, ContDiffAt ℝ order (f i) x) (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    NearIn a ρ power slice order A f f :=
  of_eventuallyEq ⟨1, one_pos, Eventually.of_forall fun i x _ => ⟨smooth i x, EventuallyEq.rfl⟩⟩
    nonneg

/-- A comparison holds at a lower order and a lower accuracy. -/
theorem of_le {order order' A A' : ℕ} {f g : ℕ → Space N → ℝ}
    (h : NearIn a ρ power slice order A f g) (ho : order' ≤ order) (hA : A' ≤ A)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) : NearIn a ρ power slice order' A' f g := by
  obtain ⟨c, K, hc, hK, ev⟩ := h
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [ev, unit] with i hi hu x hx
  obtain ⟨sf, sg, d⟩ := hi x hx
  refine ⟨sf.of_le (by exact_mod_cast ho), sg.of_le (by exact_mod_cast ho), fun j hj => ?_⟩
  exact (d j (hj.trans ho)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2 hA) hK.le)

/-- A finite family of comparisons holds with common constants. -/
theorem uniform {order A : ℕ} {ι : Type} [Fintype ι] {f g : ι → ℕ → Space N → ℝ}
    (h : ∀ l, NearIn a ρ power slice order A (f l) (g l)) (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i, ∀ l,
      ContDiffAt ℝ order (f l i) x ∧ ContDiffAt ℝ order (g l i) x ∧
      ∀ j ≤ order, ‖iteratedFDeriv ℝ j (fun z => f l i z - g l i z) x‖ ≤ K * ρ i ^ A := by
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
  obtain ⟨s₁, s₂, d⟩ := hi l x (mem_region_of_le (pow_nonneg hρ _) cl hx)
  refine ⟨s₁, s₂, fun j hj => (d j hj).trans ?_⟩
  have : K l ≤ 1 + ∑ l, K l := by
    have := Finset.single_le_sum (f := K) (fun l _ => (hK l).le) (Finset.mem_univ l)
    linarith
  exact mul_le_mul_of_nonneg_right this (pow_nonneg hρ _)

end NearIn

namespace GrowIn

theorem add {order B : ℕ} {f g : ℕ → Space N → ℝ}
    (hf : GrowIn a ρ power slice order B f) (hg : GrowIn a ρ power slice order B g)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    GrowIn a ρ power slice order B (fun i z => f i z + g i z) := by
  obtain ⟨c₁, G₁, hc₁, hG₁, ev₁⟩ := hf
  obtain ⟨c₂, G₂, hc₂, hG₂, ev₂⟩ := hg
  refine ⟨min c₁ c₂, G₁ + G₂, lt_min hc₁ hc₂, add_pos hG₁ hG₂, ?_⟩
  filter_upwards [ev₁, ev₂, nonneg] with i e₁ e₂ hρ x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ power
  obtain ⟨sf, df⟩ := e₁ x (mem_region_of_le scale (min_le_left _ _) hx)
  obtain ⟨sg, dg⟩ := e₂ x (mem_region_of_le scale (min_le_right _ _) hx)
  refine ⟨sf.add sg, fun j hj => ?_⟩
  have s₁ : ContDiffAt ℝ j (f i) x := sf.of_le (by exact_mod_cast hj)
  have s₂ : ContDiffAt ℝ j (g i) x := sg.of_le (by exact_mod_cast hj)
  have eq : (fun z => f i z + g i z) = f i + g i := rfl
  rw [eq, iteratedFDeriv_add_apply s₁ s₂]
  calc ‖iteratedFDeriv ℝ j (f i) x + iteratedFDeriv ℝ j (g i) x‖ * ρ i ^ B
      ≤ (‖iteratedFDeriv ℝ j (f i) x‖ + ‖iteratedFDeriv ℝ j (g i) x‖) * ρ i ^ B :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hρ B)
    _ = ‖iteratedFDeriv ℝ j (f i) x‖ * ρ i ^ B + ‖iteratedFDeriv ℝ j (g i) x‖ * ρ i ^ B := by ring
    _ ≤ G₁ + G₂ := add_le_add (df j hj) (dg j hj)

/-- Growth of a product: the losses add. -/
theorem mul {order B₁ B₂ : ℕ} {f g : ℕ → Space N → ℝ}
    (hf : GrowIn a ρ power slice order B₁ f) (hg : GrowIn a ρ power slice order B₂ g)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    GrowIn a ρ power slice order (B₁ + B₂) (fun i z => f i z * g i z) := by
  obtain ⟨c₁, G₁, hc₁, hG₁, ev₁⟩ := hf
  obtain ⟨c₂, G₂, hc₂, hG₂, ev₂⟩ := hg
  refine ⟨min c₁ c₂, 2 ^ order * (G₁ * G₂), lt_min hc₁ hc₂, by positivity, ?_⟩
  filter_upwards [ev₁, ev₂, nonneg] with i e₁ e₂ hρ x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ power
  have x₁ := mem_region_of_le scale (min_le_left _ _) hx
  have x₂ := mem_region_of_le scale (min_le_right _ _) hx
  refine ⟨(e₁ x x₁).1.mul (e₂ x x₂).1, fun j hj => ?_⟩
  have t := norm_iteratedFDeriv_mul_le_at ((e₁ x x₁).1.of_le (by exact_mod_cast hj))
    ((e₂ x x₂).1.of_le (by exact_mod_cast hj))
  have df := (e₁ x x₁).2
  have dg := (e₂ x x₂).2
  have p0 : 0 ≤ ρ i ^ (B₁ + B₂) := pow_nonneg hρ _
  have term : ∀ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * ‖iteratedFDeriv ℝ l (f i) x‖ *
      ‖iteratedFDeriv ℝ (j - l) (g i) x‖ * ρ i ^ (B₁ + B₂) ≤ (j.choose l : ℝ) * (G₁ * G₂) := by
    intro l hl
    have hl' : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [pow_add]
    calc (j.choose l : ℝ) * ‖iteratedFDeriv ℝ l (f i) x‖ * ‖iteratedFDeriv ℝ (j - l) (g i) x‖ *
          (ρ i ^ B₁ * ρ i ^ B₂)
        = (j.choose l : ℝ) * ((‖iteratedFDeriv ℝ l (f i) x‖ * ρ i ^ B₁) *
            (‖iteratedFDeriv ℝ (j - l) (g i) x‖ * ρ i ^ B₂)) := by ring
      _ ≤ (j.choose l : ℝ) * (G₁ * G₂) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul (df l (hl'.trans hj)) (dg _ ((Nat.sub_le j l).trans hj))
            (mul_nonneg (norm_nonneg _) (pow_nonneg hρ _)) hG₁.le
  have two : (2 : ℝ) ^ j ≤ 2 ^ order := pow_le_pow_right₀ (by norm_num) hj
  calc ‖iteratedFDeriv ℝ j (fun z => f i z * g i z) x‖ * ρ i ^ (B₁ + B₂)
      ≤ (∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * ‖iteratedFDeriv ℝ l (f i) x‖ *
          ‖iteratedFDeriv ℝ (j - l) (g i) x‖) * ρ i ^ (B₁ + B₂) :=
        mul_le_mul_of_nonneg_right t p0
    _ = ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * ‖iteratedFDeriv ℝ l (f i) x‖ *
          ‖iteratedFDeriv ℝ (j - l) (g i) x‖ * ρ i ^ (B₁ + B₂) := Finset.sum_mul _ _ _
    _ ≤ ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * (G₁ * G₂) := Finset.sum_le_sum term
    _ = 2 ^ j * (G₁ * G₂) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring
    _ ≤ 2 ^ order * (G₁ * G₂) := by gcongr

/-- Growth through one more order bounds the directional derivatives. -/
theorem deriv {order B : ℕ} {f : ℕ → Space N → ℝ}
    (h : GrowIn a ρ power slice (order + 1) B f) (v : Space N)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    GrowIn a ρ power slice order B (fun i z => fderiv ℝ (f i) z v) := by
  obtain ⟨c, G, hc, hG, ev⟩ := h
  refine ⟨c, G * (‖v‖ + 1), hc, by positivity, ?_⟩
  filter_upwards [ev, nonneg] with i hi hρ x hx
  obtain ⟨sf, d⟩ := hi x hx
  refine ⟨(sf.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const, fun j hj => ?_⟩
  have smooth : ContDiffAt ℝ (j + 1 : ℕ) (f i) x := sf.of_le (by exact_mod_cast Nat.succ_le_succ hj)
  have pB : 0 ≤ ρ i ^ B := pow_nonneg hρ B
  calc ‖iteratedFDeriv ℝ j (fun z => fderiv ℝ (f i) z v) x‖ * ρ i ^ B
      ≤ ‖v‖ * ‖iteratedFDeriv ℝ (j + 1) (f i) x‖ * ρ i ^ B :=
        mul_le_mul_of_nonneg_right (norm_iteratedFDeriv_dir_le smooth v) pB
    _ = ‖v‖ * (‖iteratedFDeriv ℝ (j + 1) (f i) x‖ * ρ i ^ B) := by ring
    _ ≤ ‖v‖ * G := mul_le_mul_of_nonneg_left (d (j + 1) (by omega)) (norm_nonneg v)
    _ ≤ G * (‖v‖ + 1) := by nlinarith [norm_nonneg v]

/-- A growth bound holds at a lower order and a larger loss. -/
theorem of_le {order order' B B' : ℕ} {f : ℕ → Space N → ℝ}
    (h : GrowIn a ρ power slice order B f) (ho : order' ≤ order) (hB : B ≤ B')
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) : GrowIn a ρ power slice order' B' f := by
  obtain ⟨c, K, hc, hK, ev⟩ := h
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [ev, unit] with i hi hu x hx
  obtain ⟨sf, d⟩ := hi x hx
  refine ⟨sf.of_le (by exact_mod_cast ho), fun j hj => ?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2 hB)
    (norm_nonneg _)).trans (d j (hj.trans ho))

/-- A constant has no loss. -/
theorem const {order B : ℕ} (c : ℝ) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    GrowIn a ρ power slice order B (fun _ _ => c) := by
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

theorem uniform {order B : ℕ} {ι : Type} [Fintype ι] {f : ι → ℕ → Space N → ℝ}
    (h : ∀ l, GrowIn a ρ power slice order B (f l)) (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    ∃ c G : ℝ, 0 < c ∧ 0 < G ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i, ∀ l,
      ContDiffAt ℝ order (f l i) x ∧
      ∀ j ≤ order, ‖iteratedFDeriv ℝ j (f l i) x‖ * ρ i ^ B ≤ G := by
  choose c G hc hG ev using h
  have S : 0 ≤ ∑ l, 1 / c l := Finset.sum_nonneg fun l _ => (one_div_pos.mpr (hc l)).le
  have SK : 0 ≤ ∑ l, G l := Finset.sum_nonneg fun l _ => (hG l).le
  refine ⟨1 / (1 + ∑ l, 1 / c l), 1 + ∑ l, G l, one_div_pos.mpr (by linarith), by linarith, ?_⟩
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
  refine ⟨s₁, fun j hj => (d j hj).trans ?_⟩
  have := Finset.single_le_sum (f := G) (fun l _ => (hG l).le) (Finset.mem_univ l)
  linarith

/-- Growth of a smooth function of a finite family of growing arguments
that stay in a ball of its domain: the loss is multiplied by the order. -/
theorem comp {order : ℕ} {g : Space s → ℝ} {V : Set (Space s)} (hV : IsOpen V)
    (hg : ContDiffOn ℝ order g V) {z : Space s} {r : ℝ} (hzV : closedBall z r ⊆ V)
    {F' : ℕ → Space N → Space s} {B : ℕ}
    (grow : ∀ l, GrowIn a ρ power slice order B (fun i x => F' i x l))
    (inside : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i,
      F' i x ∈ ball z r)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    GrowIn a ρ power slice order (order * B) (fun i x => g (F' i x)) := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  obtain ⟨c₂, G, hc₂, hG, ev₂⟩ := GrowIn.uniform grow nonneg
  obtain ⟨c₃, hc₃, ev₃⟩ := inside
  obtain ⟨C, hC0, hC⟩ := exists_iteratedFDeriv_bound hV (isCompact_closedBall z r) hzV hg
  refine ⟨min c₂ c₃, (order)! * C * (1 + G) ^ order + 1, lt_min hc₂ hc₃, by positivity, ?_⟩
  filter_upwards [ev₂, ev₃, unit] with i e₂ e₃ hu x hx
  have hρ := hu.1
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ.le power
  have x₂ := mem_region_of_le scale (min_le_left _ _) hx
  have x₃ := mem_region_of_le scale (min_le_right _ _) hx
  have sFx : ContDiffAt ℝ order (F' i) x := contDiffAt_pi.2 fun l => (e₂ x x₂ l).1
  have ballV : ball z r ⊆ V := ball_subset_closedBall.trans hzV
  have near : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ order (F' i) y ∧ F' i y ∈ ball z r :=
    (sFx.eventually (natCast_ne_infty _)).and
      (sFx.continuousAt.eventually_mem (isOpen_ball.mem_nhds (e₃ x x₃)))
  obtain ⟨O, hO, Oopen, xO⟩ := _root_.mem_nhds_iff.1 near
  have gat : ContDiffAt ℝ order g (F' i x) := hg.contDiffAt (hV.mem_nhds (ballV (e₃ x x₃)))
  refine ⟨gat.comp x sFx, fun j hj => ?_⟩
  have hρB : 0 < ρ i ^ B := pow_pos hρ B
  let D : ℝ := (1 + G) / ρ i ^ B
  have D1 : 1 ≤ D := by
    rw [le_div_iff₀ hρB]
    nlinarith [pow_le_one₀ (n := B) hρ.le hu.2]
  have boundF : ∀ k, 1 ≤ k → k ≤ j → ‖iteratedFDeriv ℝ k (F' i) x‖ ≤ D ^ k := by
    intro k hk1 hk
    have sk : ContDiffAt ℝ k (F' i) x := sFx.of_le (by exact_mod_cast hk.trans hj)
    refine (norm_iteratedFDeriv_pi_le sk (by positivity) fun l => ?_).trans
      (le_self_pow₀ D1 (by omega))
    have gl := (e₂ x x₂ l).2 k (hk.trans hj)
    rw [le_div_iff₀ hρB]
    linarith
  have hF' : ContDiffOn ℝ order (F' i) O := fun y hy => (hO hy).1.contDiffWithinAt
  have maps : MapsTo (F' i) O V := fun y hy => ballV (hO hy).2
  have fdb := norm_iteratedFDerivWithin_comp_le (g := g) (f := F' i) (n := j)
    (N := ((order : ℕ) : WithTop ℕ∞)) hg hF' (by exact_mod_cast hj) hV.uniqueDiffOn
    Oopen.uniqueDiffOn maps xO (C := C) (D := D)
    (fun k hk => by
      rw [iteratedFDerivWithin_of_isOpen k hV (maps xO)]
      exact hC k (hk.trans hj) _ (ball_subset_closedBall (e₃ x x₃)))
    (fun k hk1 hk => by
      rw [iteratedFDerivWithin_of_isOpen k Oopen xO]
      exact boundF k hk1 hk)
  rw [iteratedFDerivWithin_of_isOpen j Oopen xO] at fdb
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

end GrowIn

namespace NearIn

/-- Arguments close to accuracy at least one, whose second family stays
in the half ball, both stay in the ball once the scale is small. -/
theorem inside {F F' : ℕ → Space N → Space s} {order A : ℕ}
    (close : ∀ l, NearIn a ρ power slice order A (fun i x => F i x l) (fun i x => F' i x l))
    (pos : 1 ≤ A) (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    {z : Space s} {r : ℝ} (hr : 0 < r)
    (half : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i,
      F' i x ∈ ball z (r / 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i,
      F i x ∈ ball z r ∧ F' i x ∈ ball z r := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  obtain ⟨c₁, K, hc₁, hK, ev₁⟩ := NearIn.uniform close nonneg
  obtain ⟨c₂, hc₂, ev₂⟩ := half
  have small : ∀ᶠ i in atTop, K * ρ i < r / 2 := by
    have t : Tendsto (fun i => K * ρ i) atTop (𝓝 (K * 0)) := lim.const_mul K
    rw [mul_zero] at t
    exact t.eventually (gt_mem_nhds (by positivity))
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [ev₁, ev₂, small, unit] with i e₁ e₂ hs hu x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hu.1.le power
  have h₂ := e₂ x (mem_region_of_le scale (min_le_right _ _) hx)
  have d : dist (F i x) (F' i x) ≤ K * ρ i := by
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK.le hu.1.le)).2 fun l => ?_
    have t := (e₁ x (mem_region_of_le scale (min_le_left _ _) hx) l).2.2 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at t
    calc ‖(F i x - F' i x) l‖ = ‖F i x l - F' i x l‖ := rfl
      _ ≤ K * ρ i ^ A := t
      _ ≤ K * ρ i := mul_le_mul_of_nonneg_left (pow_le_of_le_one hu.1.le hu.2 (by omega)) hK.le
  refine ⟨?_, ball_subset_ball (by linarith) h₂⟩
  rw [mem_ball] at h₂ ⊢
  calc dist (F i x) z ≤ dist (F i x) (F' i x) + dist (F' i x) z := dist_triangle _ _ _
    _ < r / 2 + r / 2 := by linarith
    _ = r := by ring

/-- A smooth function of two close finite families of arguments inside a
ball of its domain. The comparison pays `order` times the growth loss of
the arguments. Source: `04-calculus.tex:197–209,623–652`,
`05-elimination.tex:319–332`. -/
theorem comp {order : ℕ} {g : Space s → ℝ} {V : Set (Space s)} (hV : IsOpen V)
    (hg : ContDiffOn ℝ (order + 2 : ℕ) g V)
    {z : Space s} {r : ℝ} (hzV : closedBall z r ⊆ V)
    {F F' : ℕ → Space N → Space s} {A B : ℕ}
    (close : ∀ l, NearIn a ρ power slice (order + 1) A (fun i x => F i x l)
      (fun i x => F' i x l))
    (grow : ∀ l, GrowIn a ρ power slice order B (fun i x => F' i x l))
    (inside : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i,
      F i x ∈ ball z r ∧ F' i x ∈ ball z r)
    (le : order * B ≤ A) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    NearIn a ρ power slice order (A - order * B) (fun i x => g (F i x))
      (fun i x => g (F' i x)) := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  obtain ⟨c₁, K, hc₁, hK, ev₁⟩ := NearIn.uniform close nonneg
  obtain ⟨c₂, G, hc₂, hG, ev₂⟩ := GrowIn.uniform grow nonneg
  obtain ⟨c₃, hc₃, ev₃⟩ := inside
  have hg' : ContDiffOn ℝ (order + 1 : ℕ) (fderiv ℝ g) V :=
    hg.fderiv_of_isOpen hV (by exact_mod_cast le_rfl)
  obtain ⟨C, hC0, hC⟩ := exists_iteratedFDeriv_bound hV (isCompact_closedBall z r) hzV hg'
  let B' : (Space s →L[ℝ] ℝ) →L[ℝ] Space s →L[ℝ] ℝ := ContinuousLinearMap.id ℝ (Space s →L[ℝ] ℝ)
  let Ĝ : ℝ := (order)! * C * (1 + G + K) ^ order
  have hĜ : 0 ≤ Ĝ := by positivity
  refine ⟨min (min c₁ c₂) c₃, (‖B'‖ + 1) * 2 ^ order * (K * (Ĝ + 1)),
    lt_min (lt_min hc₁ hc₂) hc₃, by positivity, ?_⟩
  filter_upwards [ev₁, ev₂, ev₃, unit] with i e₁ e₂ e₃ hu x hx
  have hρ := hu.1
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ.le power
  have x₁ := mem_region_of_le scale ((min_le_left _ _).trans (min_le_left _ _)) hx
  have x₂ := mem_region_of_le scale ((min_le_left _ _).trans (min_le_right _ _)) hx
  have x₃ := mem_region_of_le scale (min_le_right _ _) hx
  have sFx : ContDiffAt ℝ (order + 1 : ℕ) (F i) x := contDiffAt_pi.2 fun l => (e₁ x x₁ l).1
  have sF'x : ContDiffAt ℝ (order + 1 : ℕ) (F' i) x := contDiffAt_pi.2 fun l => (e₁ x x₁ l).2.1
  -- an open neighbourhood of `x` where both arguments are smooth and inside the ball
  have near : ∀ᶠ y in 𝓝 x, (ContDiffAt ℝ (order + 1 : ℕ) (F i) y ∧
      ContDiffAt ℝ (order + 1 : ℕ) (F' i) y) ∧ (F i y ∈ ball z r ∧ F' i y ∈ ball z r) :=
    ((sFx.eventually (natCast_ne_infty _)).and (sF'x.eventually (natCast_ne_infty _))).and
      ((sFx.continuousAt.eventually_mem (isOpen_ball.mem_nhds (e₃ x x₃).1)).and
        (sF'x.continuousAt.eventually_mem (isOpen_ball.mem_nhds (e₃ x x₃).2)))
  obtain ⟨S, hS, Sopen, xS⟩ := _root_.mem_nhds_iff.1 near
  have sF : ∀ y ∈ S, ContDiffAt ℝ (order + 1 : ℕ) (F i) y := fun y hy => (hS hy).1.1
  have sF' : ∀ y ∈ S, ContDiffAt ℝ (order + 1 : ℕ) (F' i) y := fun y hy => (hS hy).1.2
  have ballV : ball z r ⊆ V := ball_subset_closedBall.trans hzV
  have seg : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, F' i y + t • (F i y - F' i y) ∈ ball z r :=
    fun y hy t ht => (convex_ball z r).add_smul_sub_mem (hS hy).2.2 (hS hy).2.1 ht
  -- the integrated derivative
  let Ψ : Space N × ℝ → (Space s →L[ℝ] ℝ) :=
    fun q => fderiv ℝ g (F' i q.1 + q.2 • (F i q.1 - F' i q.1))
  have hΨ : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (order + 1 : ℕ) Ψ (y, t) := by
    intro y hy t ht
    have inner : ContDiffAt ℝ (order + 1 : ℕ)
        (fun q : Space N × ℝ => F' i q.1 + q.2 • (F i q.1 - F' i q.1)) (y, t) :=
      ((sF' y hy).comp (y, t) contDiffAt_fst).add (contDiffAt_snd.smul
        (((sF y hy).comp (y, t) contDiffAt_fst).sub ((sF' y hy).comp (y, t) contDiffAt_fst)))
    exact (hg'.contDiffAt (hV.mem_nhds (ballV (seg y hy t ht)))).comp (y, t) inner
  let H : Space N → (Space s →L[ℝ] ℝ) := fun y => ∫ t in (0 : ℝ)..1, Ψ (y, t)
  have smoothH : ContDiffOn ℝ order H S :=
    (ParamIntegral.integral_smooth order Sopen Ψ hΨ).1
  let δ : Space N → Space s := fun y => F i y - F' i y
  have smoothδ : ContDiffOn ℝ order δ S := fun y hy =>
    (((sF y hy).sub (sF' y hy)).of_le (by exact_mod_cast Nat.le_succ order)).contDiffWithinAt
  -- the identity near `x`
  have ident : ∀ y ∈ S, g (F i y) - g (F' i y) = B' (H y) (δ y) := by
    intro y hy
    have h1 : ∀ p ∈ ball z r, ContDiffAt ℝ 1 g p := fun p hp =>
      (hg.contDiffAt (hV.mem_nhds (ballV hp))).of_le
        (by exact_mod_cast Nat.le_add_left 1 (order + 1))
    exact sub_eq_integral_fderiv h1 (seg y hy)
  have ev : (fun y => g (F i y) - g (F' i y)) =ᶠ[𝓝 x] fun y => B' (H y) (δ y) := by
    filter_upwards [Sopen.mem_nhds xS] with y hy using ident y hy
  -- smoothness of the two compositions
  have gat : ContDiffAt ℝ (order + 1 : ℕ) g (F i x) :=
    (hg.contDiffAt (hV.mem_nhds (ballV (e₃ x x₃).1))).of_le
      (by exact_mod_cast Nat.le_succ (order + 1))
  have gat' : ContDiffAt ℝ (order + 1 : ℕ) g (F' i x) :=
    (hg.contDiffAt (hV.mem_nhds (ballV (e₃ x x₃).2))).of_le
      (by exact_mod_cast Nat.le_succ (order + 1))
  have gF : ContDiffAt ℝ order (fun y => g (F i y)) x :=
    (gat.comp x sFx).of_le (by exact_mod_cast Nat.le_succ order)
  have gF' : ContDiffAt ℝ order (fun y => g (F' i y)) x :=
    (gat'.comp x sF'x).of_le (by exact_mod_cast Nat.le_succ order)
  -- bounds for the displacement
  have hρB : 0 < ρ i ^ B := pow_pos hρ B
  have ρB1 : ρ i ^ B ≤ 1 := pow_le_one₀ hρ.le hu.2
  have ρA1 : ρ i ^ A ≤ 1 := pow_le_one₀ hρ.le hu.2
  have boundδ : ∀ m ≤ order, ‖iteratedFDeriv ℝ m δ x‖ ≤ K * ρ i ^ A := by
    intro m hm
    have sδ : ContDiffAt ℝ m δ x :=
      (sFx.sub sF'x).of_le (by exact_mod_cast hm.trans (Nat.le_succ order))
    exact norm_iteratedFDeriv_pi_le sδ (by positivity) fun l =>
      (e₁ x x₁ l).2.2 m (hm.trans (Nat.le_succ order))
  -- growth of the integrated derivative
  let D : ℝ := (1 + G + K) / ρ i ^ B
  have D1 : 1 ≤ D := by
    rw [le_div_iff₀ hρB]
    nlinarith
  have boundΛ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, 1 ≤ k → k ≤ order →
      ‖iteratedFDeriv ℝ k (fun y => F' i y + t • (F i y - F' i y)) x‖ ≤ D ^ k := by
    intro t ht k hk1 hk
    have kle : (k : WithTop ℕ∞) ≤ ((order + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast hk.trans (Nat.le_succ order)
    have sΛ : ContDiffAt ℝ k (fun y => F' i y + t • (F i y - F' i y)) x :=
      (sF'x.add ((sFx.sub sF'x).const_smul t)).of_le kle
    refine (norm_iteratedFDeriv_pi_le sΛ (by positivity) fun l => ?_).trans
      (le_self_pow₀ D1 (by omega))
    have c1 : ContDiffAt ℝ k (fun y => F' i y l) x := (e₁ x x₁ l).2.1.of_le kle
    have c2 : ContDiffAt ℝ k (fun y => F i y l - F' i y l) x :=
      ((e₁ x x₁ l).1.sub (e₁ x x₁ l).2.1).of_le kle
    have eq : (fun y => (F' i y + t • (F i y - F' i y)) l) =
        (fun y => F' i y l) + t • (fun y => F i y l - F' i y l) := by
      funext y
      simp [smul_eq_mul]
    have c3 : ContDiffAt ℝ k (t • fun y => F i y l - F' i y l) x := c2.const_smul t
    rw [eq, iteratedFDeriv_add_apply c1 c3, iteratedFDeriv_const_smul_apply c2]
    have g1 := (e₂ x x₂ l).2 k hk
    have d1 := (e₁ x x₁ l).2.2 k (hk.trans (Nat.le_succ order))
    have ht' : |t| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have kA : K * ρ i ^ A ≤ K / ρ i ^ B := by
      rw [le_div_iff₀ hρB]
      calc K * ρ i ^ A * ρ i ^ B ≤ K * 1 * 1 := by gcongr
        _ = K := by ring
    have gB : ‖iteratedFDeriv ℝ k (fun y => F' i y l) x‖ ≤ G / ρ i ^ B := by
      rw [le_div_iff₀ hρB]
      exact g1
    calc ‖iteratedFDeriv ℝ k (fun y => F' i y l) x +
          t • iteratedFDeriv ℝ k (fun y => F i y l - F' i y l) x‖
        ≤ ‖iteratedFDeriv ℝ k (fun y => F' i y l) x‖ +
            |t| * ‖iteratedFDeriv ℝ k (fun y => F i y l - F' i y l) x‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ G / ρ i ^ B + 1 * (K / ρ i ^ B) := by
          gcongr
          exact d1.trans kA
      _ ≤ D := by
          simp only [D]
          rw [one_mul, ← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hρB.le
  have boundH : ∀ m ≤ order, ‖iteratedFDeriv ℝ m H x‖ * ρ i ^ (order * B) ≤ Ĝ + 1 := by
    intro m hm
    have hΨm : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1 : ℕ) Ψ (y, t) :=
      fun y hy t ht => (hΨ y hy t ht).of_le (by exact_mod_cast Nat.succ_le_succ hm)
    have bound : ‖iteratedFDeriv ℝ m H x‖ ≤ m ! * C * D ^ m := by
      refine ParamIntegral.norm_iteratedFDeriv_integral_le Sopen hΨm xS fun t ht => ?_
      let Λt : Space N → Space s := fun y => F' i y + t • (F i y - F' i y)
      have hΛ : ContDiffOn ℝ (order + 1 : ℕ) Λt S := fun y hy =>
        ((sF' y hy).add (((sF y hy).sub (sF' y hy)).const_smul t)).contDiffWithinAt
      have maps : MapsTo Λt S V := fun y hy => ballV (seg y hy t ht)
      have fdb := norm_iteratedFDerivWithin_comp_le (g := fderiv ℝ g) (f := Λt) (n := m)
        (N := ((order + 1 : ℕ) : WithTop ℕ∞)) hg' hΛ
        (by exact_mod_cast hm.trans (Nat.le_succ order)) hV.uniqueDiffOn
        Sopen.uniqueDiffOn maps xS (C := C) (D := D)
        (fun k hk => by
          rw [iteratedFDerivWithin_of_isOpen k hV (maps xS)]
          exact hC k (hk.trans (hm.trans (Nat.le_succ order))) _
            (ball_subset_closedBall (seg x xS t ht)))
        (fun k hk1 hk => by
          rw [iteratedFDerivWithin_of_isOpen k Sopen xS]
          exact boundΛ t ht k hk1 (hk.trans hm))
      rw [iteratedFDerivWithin_of_isOpen m Sopen xS] at fdb
      exact fdb
    have pow_le : D ^ m * ρ i ^ (order * B) ≤ (1 + G + K) ^ m := by
      have e : D ^ m = (1 + G + K) ^ m / ρ i ^ (B * m) := by
        simp only [D]
        rw [div_pow, ← pow_mul]
      rw [e, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hρ _)]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hu.2 ?_) (by positivity)
      rw [Nat.mul_comm order B]
      exact Nat.mul_le_mul_left B hm
    calc ‖iteratedFDeriv ℝ m H x‖ * ρ i ^ (order * B)
        ≤ m ! * C * D ^ m * ρ i ^ (order * B) :=
          mul_le_mul_of_nonneg_right bound (pow_nonneg hρ.le _)
      _ = m ! * C * (D ^ m * ρ i ^ (order * B)) := by ring
      _ ≤ m ! * C * (1 + G + K) ^ m := mul_le_mul_of_nonneg_left pow_le (by positivity)
      _ ≤ (order)! * C * (1 + G + K) ^ order :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hm) hC0)
            (pow_le_pow_right₀ (by linarith) hm) (by positivity) (by positivity)
      _ ≤ Ĝ + 1 := by simp only [Ĝ]; linarith
  -- the bilinear Leibniz bound
  refine ⟨gF, gF', fun j hj => ?_⟩
  rw [(ev.iteratedFDeriv ℝ j).self_of_nhds]
  have bil := B'.norm_iteratedFDerivWithin_le_of_bilinear (f := H) (g := δ)
    (N := (order : WithTop ℕ∞)) smoothH smoothδ Sopen.uniqueDiffOn xS (n := j)
    (by exact_mod_cast hj)
  have e0 : iteratedFDerivWithin ℝ j (fun y => B' (H y) (δ y)) S x =
      iteratedFDeriv ℝ j (fun y => B' (H y) (δ y)) x := iteratedFDerivWithin_of_isOpen j Sopen xS
  have eH : ∀ m, iteratedFDerivWithin ℝ m H S x = iteratedFDeriv ℝ m H x := fun m =>
    iteratedFDerivWithin_of_isOpen m Sopen xS
  have eδ : ∀ m, iteratedFDerivWithin ℝ m δ S x = iteratedFDeriv ℝ m δ x := fun m =>
    iteratedFDerivWithin_of_isOpen m Sopen xS
  rw [e0] at bil
  simp only [eH, eδ] at bil
  have lb := leibniz_grow_small' (v := H) (u := δ) (x := x) (n := j) (K := K) (G := Ĝ + 1)
    (A := A) (B := order * B) hρ le (fun m hm => boundH m (hm.trans hj))
    (fun m hm => boundδ m (hm.trans hj)) hK.le
  have two : (2 : ℝ) ^ j ≤ 2 ^ order := pow_le_pow_right₀ (by norm_num) hj
  have rA : 0 ≤ ρ i ^ (A - order * B) := pow_nonneg hρ.le _
  calc ‖iteratedFDeriv ℝ j (fun y => B' (H y) (δ y)) x‖
      ≤ ‖B'‖ * (2 ^ j * (K * (Ĝ + 1)) * ρ i ^ (A - order * B)) :=
        bil.trans (mul_le_mul_of_nonneg_left lb (norm_nonneg _))
    _ ≤ (‖B'‖ + 1) * (2 ^ order * (K * (Ĝ + 1)) * ρ i ^ (A - order * B)) := by
        gcongr
        linarith
    _ = (‖B'‖ + 1) * 2 ^ order * (K * (Ĝ + 1)) * ρ i ^ (A - order * B) := by ring

end NearIn

#print axioms mem_region_of_le
#print axioms norm_iteratedFDeriv_mul_le_at
#print axioms NearIn.add
#print axioms NearIn.mul
#print axioms NearIn.growIn
#print axioms NearIn.deriv
#print axioms NearIn.of_eventuallyEq
#print axioms NearIn.refl
#print axioms NearIn.of_le
#print axioms NearIn.uniform
#print axioms GrowIn.add
#print axioms GrowIn.mul
#print axioms GrowIn.deriv
#print axioms GrowIn.of_le
#print axioms GrowIn.const
#print axioms GrowIn.uniform
#print axioms GrowIn.comp
#print axioms NearIn.inside
#print axioms NearIn.comp

end Hilbert16.CleanRoom
