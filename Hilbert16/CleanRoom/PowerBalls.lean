import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CloseOnAlgebra
/-! # Scalar comparisons and growth on power balls -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N : ℕ}

/-- Two scalar families are smooth and within `K ρ^accuracy` in every
derivative order through `order` on the balls of radius `c ρ^power`
about the anchors. Source: `05-elimination.tex:264–281,319–332`. -/
def NearOn (a : ℕ → Space N) (ρ : ℕ → ℝ) (power order accuracy : ℕ)
    (f g : ℕ → Space N → ℝ) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (a i) (c * ρ i ^ power),
    ContDiffAt ℝ order (f i) x ∧ ContDiffAt ℝ order (g i) x ∧
    ∀ j ≤ order, ‖iteratedFDeriv ℝ j (fun z => f i z - g i z) x‖ ≤ K * ρ i ^ accuracy

/-- A scalar family is smooth with derivatives through `order` of size
at most `K ρ^(-loss)` on the power balls.
Source: `05-elimination.tex:264–293` (the moderate monomial denominators). -/
def GrowOn (a : ℕ → Space N) (ρ : ℕ → ℝ) (power order loss : ℕ)
    (f : ℕ → Space N → ℝ) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (a i) (c * ρ i ^ power),
    ContDiffAt ℝ order (f i) x ∧ ∀ j ≤ order, ‖iteratedFDeriv ℝ j (f i) x‖ * ρ i ^ loss ≤ K

/-- The Leibniz bound on an open set, for functions smooth there. -/
theorem norm_iteratedFDeriv_mul_le_of_isOpen {f g : Space N → ℝ} {s : Set (Space N)}
    (hs : IsOpen s) {n : ℕ} (hf : ∀ x ∈ s, ContDiffAt ℝ n f x) (hg : ∀ x ∈ s, ContDiffAt ℝ n g x)
    {x : Space N} (hx : x ∈ s) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have h := norm_iteratedFDerivWithin_mul_le (N := n) (fun y hy => (hf y hy).contDiffWithinAt)
    (fun y hy => (hg y hy).contDiffWithinAt) hs.uniqueDiffOn hx le_rfl
  have eq : ∀ (j : ℕ) (h : Space N → ℝ), iteratedFDerivWithin ℝ j h s x = iteratedFDeriv ℝ j h x :=
    fun j h => iteratedFDerivWithin_of_isOpen j hs hx
  simpa only [eq] using h

/-- One Leibniz sum with a small factor and a growing factor. -/
theorem leibniz_small_grow {u v : Space N → ℝ} {x : Space N} {n : ℕ} {ρ K G : ℝ} {A B : ℕ}
    (hρ : 0 < ρ) (le : B ≤ A) (hu : ∀ j ≤ n, ‖iteratedFDeriv ℝ j u x‖ ≤ K * ρ ^ A)
    (hv : ∀ j ≤ n, ‖iteratedFDeriv ℝ j v x‖ * ρ ^ B ≤ G) (hK : 0 ≤ K) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i u x‖ *
      ‖iteratedFDeriv ℝ (n - i) v x‖ ≤ 2 ^ n * (K * G) * ρ ^ (A - B) := by
  have term : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i u x‖ *
      ‖iteratedFDeriv ℝ (n - i) v x‖ ≤ (n.choose i : ℝ) * (K * G * ρ ^ (A - B)) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have split : ρ ^ A = ρ ^ (A - B) * ρ ^ B := by
      rw [← pow_add, Nat.sub_add_cancel le]
    calc ‖iteratedFDeriv ℝ i u x‖ * ‖iteratedFDeriv ℝ (n - i) v x‖
        ≤ K * ρ ^ A * ‖iteratedFDeriv ℝ (n - i) v x‖ :=
          mul_le_mul_of_nonneg_right (hu i hi') (norm_nonneg _)
      _ = K * ρ ^ (A - B) * (‖iteratedFDeriv ℝ (n - i) v x‖ * ρ ^ B) := by rw [split]; ring
      _ ≤ K * ρ ^ (A - B) * G :=
          mul_le_mul_of_nonneg_left (hv _ (Nat.sub_le n i))
            (mul_nonneg hK (pow_nonneg hρ.le _))
      _ = K * G * ρ ^ (A - B) := by ring
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (K * G * ρ ^ (A - B)) :=
        Finset.sum_le_sum term
    _ = 2 ^ n * (K * G) * ρ ^ (A - B) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring

variable {a : ℕ → Space N} {ρ : ℕ → ℝ} {power order : ℕ}

theorem ball_min_left {c₁ c₂ r : ℝ} {x y : Space N} (hr : 0 ≤ r) (h : y ∈ ball x (min c₁ c₂ * r)) :
    y ∈ ball x (c₁ * r) :=
  ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) hr) h

theorem ball_min_right {c₁ c₂ r : ℝ} {x y : Space N} (hr : 0 ≤ r) (h : y ∈ ball x (min c₁ c₂ * r)) :
    y ∈ ball x (c₂ * r) :=
  ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_right _ _) hr) h

namespace NearOn

theorem add {f₁ g₁ f₂ g₂ : ℕ → Space N → ℝ} {A : ℕ}
    (h₁ : NearOn a ρ power order A f₁ g₁) (h₂ : NearOn a ρ power order A f₂ g₂)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    NearOn a ρ power order A (fun i z => f₁ i z + f₂ i z) (fun i z => g₁ i z + g₂ i z) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, ev₁⟩ := h₁
  obtain ⟨c₂, K₂, hc₂, hK₂, ev₂⟩ := h₂
  refine ⟨min c₁ c₂, K₁ + K₂, lt_min hc₁ hc₂, add_pos hK₁ hK₂, ?_⟩
  filter_upwards [ev₁, ev₂, nonneg] with i e₁ e₂ hρ x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ power
  obtain ⟨sf₁, sg₁, d₁⟩ := e₁ x (ball_min_left scale hx)
  obtain ⟨sf₂, sg₂, d₂⟩ := e₂ x (ball_min_right scale hx)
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

/-- The product of two comparisons, paying the growth of the factors.
Source: `05-elimination.tex:264–293,319–332`. -/
theorem mul {f₁ g₁ f₂ g₂ : ℕ → Space N → ℝ} {A B : ℕ}
    (h₁ : NearOn a ρ power order A f₁ g₁) (h₂ : NearOn a ρ power order A f₂ g₂)
    (gf₂ : GrowOn a ρ power order B f₂) (gg₁ : GrowOn a ρ power order B g₁) (le : B ≤ A)
    (pos : ∀ᶠ i in atTop, 0 < ρ i) :
    NearOn a ρ power order (A - B) (fun i z => f₁ i z * f₂ i z) (fun i z => g₁ i z * g₂ i z) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, ev₁⟩ := h₁
  obtain ⟨c₂, K₂, hc₂, hK₂, ev₂⟩ := h₂
  obtain ⟨c₃, G₂, hc₃, hG₂, ev₃⟩ := gf₂
  obtain ⟨c₄, G₁, hc₄, hG₁, ev₄⟩ := gg₁
  refine ⟨min (min c₁ c₂) (min c₃ c₄), 2 ^ order * (K₁ * G₂ + K₂ * G₁),
    lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄), by positivity, ?_⟩
  filter_upwards [ev₁, ev₂, ev₃, ev₄, pos] with i e₁ e₂ e₃ e₄ hρ x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ.le power
  let s := ball (a i) (min (min c₁ c₂) (min c₃ c₄) * ρ i ^ power)
  have in₁ : ∀ y ∈ s, y ∈ ball (a i) (c₁ * ρ i ^ power) := fun y hy =>
    ball_min_left scale (ball_min_left scale hy)
  have in₂ : ∀ y ∈ s, y ∈ ball (a i) (c₂ * ρ i ^ power) := fun y hy =>
    ball_min_right scale (ball_min_left scale hy)
  have in₃ : ∀ y ∈ s, y ∈ ball (a i) (c₃ * ρ i ^ power) := fun y hy =>
    ball_min_left scale (ball_min_right scale hy)
  have in₄ : ∀ y ∈ s, y ∈ ball (a i) (c₄ * ρ i ^ power) := fun y hy =>
    ball_min_right scale (ball_min_right scale hy)
  refine ⟨(e₁ x (in₁ x hx)).1.mul (e₂ x (in₂ x hx)).1,
    (e₁ x (in₁ x hx)).2.1.mul (e₂ x (in₂ x hx)).2.1, fun j hj => ?_⟩
  have split : (fun z => f₁ i z * f₂ i z - g₁ i z * g₂ i z) =
      (fun z => (f₁ i z - g₁ i z) * f₂ i z) + (fun z => (f₂ i z - g₂ i z) * g₁ i z) := by
    funext z
    simp only [Pi.add_apply]
    ring
  have smooth₁ : ∀ y ∈ s, ContDiffAt ℝ j (fun z => f₁ i z - g₁ i z) y := fun y hy =>
    ((e₁ y (in₁ y hy)).1.sub (e₁ y (in₁ y hy)).2.1).of_le (by exact_mod_cast hj)
  have smooth₂ : ∀ y ∈ s, ContDiffAt ℝ j (fun z => f₂ i z - g₂ i z) y := fun y hy =>
    ((e₂ y (in₂ y hy)).1.sub (e₂ y (in₂ y hy)).2.1).of_le (by exact_mod_cast hj)
  have smoothF : ∀ y ∈ s, ContDiffAt ℝ j (f₂ i) y := fun y hy =>
    (e₂ y (in₂ y hy)).1.of_le (by exact_mod_cast hj)
  have smoothG : ∀ y ∈ s, ContDiffAt ℝ j (g₁ i) y := fun y hy =>
    (e₁ y (in₁ y hy)).2.1.of_le (by exact_mod_cast hj)
  have t₁ := norm_iteratedFDeriv_mul_le_of_isOpen isOpen_ball smooth₁ smoothF hx
  have t₂ := norm_iteratedFDeriv_mul_le_of_isOpen isOpen_ball smooth₂ smoothG hx
  have b₁ := leibniz_small_grow hρ le (fun j' hj' => (e₁ x (in₁ x hx)).2.2 j' (hj'.trans hj))
    (fun j' hj' => (e₃ x (in₃ x hx)).2 j' (hj'.trans hj)) hK₁.le
  have b₂ := leibniz_small_grow hρ le (fun j' hj' => (e₂ x (in₂ x hx)).2.2 j' (hj'.trans hj))
    (fun j' hj' => (e₄ x (in₄ x hx)).2 j' (hj'.trans hj)) hK₂.le
  have m₁ : ContDiffAt ℝ j (fun z => (f₁ i z - g₁ i z) * f₂ i z) x :=
    (smooth₁ x hx).mul (smoothF x hx)
  have m₂ : ContDiffAt ℝ j (fun z => (f₂ i z - g₂ i z) * g₁ i z) x :=
    (smooth₂ x hx).mul (smoothG x hx)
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

/-- A family close to a growing one grows at most as fast, when the scale
is at most one. -/
theorem growOn {f g : ℕ → Space N → ℝ} {A B : ℕ} (h : NearOn a ρ power order A f g)
    (hg : GrowOn a ρ power order B g) (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    GrowOn a ρ power order B f := by
  obtain ⟨c₁, K₁, hc₁, hK₁, ev₁⟩ := h
  obtain ⟨c₂, G, hc₂, hG, ev₂⟩ := hg
  refine ⟨min c₁ c₂, G + K₁, lt_min hc₁ hc₂, add_pos hG hK₁, ?_⟩
  filter_upwards [ev₁, ev₂, unit] with i e₁ e₂ hu x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hu.1 power
  obtain ⟨sf, sg, d⟩ := e₁ x (ball_min_left scale hx)
  obtain ⟨-, dg⟩ := e₂ x (ball_min_right scale hx)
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

end NearOn

namespace GrowOn

theorem add {f g : ℕ → Space N → ℝ} {B : ℕ}
    (hf : GrowOn a ρ power order B f) (hg : GrowOn a ρ power order B g)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    GrowOn a ρ power order B (fun i z => f i z + g i z) := by
  obtain ⟨c₁, G₁, hc₁, hG₁, ev₁⟩ := hf
  obtain ⟨c₂, G₂, hc₂, hG₂, ev₂⟩ := hg
  refine ⟨min c₁ c₂, G₁ + G₂, lt_min hc₁ hc₂, add_pos hG₁ hG₂, ?_⟩
  filter_upwards [ev₁, ev₂, nonneg] with i e₁ e₂ hρ x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ power
  obtain ⟨sf, df⟩ := e₁ x (ball_min_left scale hx)
  obtain ⟨sg, dg⟩ := e₂ x (ball_min_right scale hx)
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
theorem mul {f g : ℕ → Space N → ℝ} {B₁ B₂ : ℕ}
    (hf : GrowOn a ρ power order B₁ f) (hg : GrowOn a ρ power order B₂ g)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    GrowOn a ρ power order (B₁ + B₂) (fun i z => f i z * g i z) := by
  obtain ⟨c₁, G₁, hc₁, hG₁, ev₁⟩ := hf
  obtain ⟨c₂, G₂, hc₂, hG₂, ev₂⟩ := hg
  refine ⟨min c₁ c₂, 2 ^ order * (G₁ * G₂), lt_min hc₁ hc₂, by positivity, ?_⟩
  filter_upwards [ev₁, ev₂, nonneg] with i e₁ e₂ hρ x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ power
  refine ⟨(e₁ x (ball_min_left scale hx)).1.mul (e₂ x (ball_min_right scale hx)).1,
    fun j hj => ?_⟩
  have sF : ∀ y ∈ ball (a i) (min c₁ c₂ * ρ i ^ power), ContDiffAt ℝ j (f i) y := fun y hy =>
    (e₁ y (ball_min_left scale hy)).1.of_le (by exact_mod_cast hj)
  have sG : ∀ y ∈ ball (a i) (min c₁ c₂ * ρ i ^ power), ContDiffAt ℝ j (g i) y := fun y hy =>
    (e₂ y (ball_min_right scale hy)).1.of_le (by exact_mod_cast hj)
  have t := norm_iteratedFDeriv_mul_le_of_isOpen isOpen_ball sF sG hx
  have df := (e₁ x (ball_min_left scale hx)).2
  have dg := (e₂ x (ball_min_right scale hx)).2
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

end GrowOn

#print axioms norm_iteratedFDeriv_mul_le_of_isOpen
#print axioms leibniz_small_grow
#print axioms NearOn.add
#print axioms NearOn.mul
#print axioms NearOn.growOn
#print axioms GrowOn.add
#print axioms GrowOn.mul

end Hilbert16.CleanRoom
