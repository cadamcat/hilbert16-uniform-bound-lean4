import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.Pending.DirectionBounds
import Hilbert16.AdditiveA.Pending.RadialTransport
import Hilbert16.AdditiveA.Pending.SegmentRe
import Hilbert16.AdditiveA.Pending.ShortTransport
/-!
# Transport along the legs of the comparison path

Transport relations along real rays and along segments away from the origin
compose; the real part of a primitive of the diagonal coefficient decreases
along the comparison path, at rate at least `3/4` along its real legs.
Source: `06-additive.tex:696–726`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem PathTransport.trans {μ μ' : ℂ → ℂ} {C : ℝ} {V : Set ℂ} {a b c : ℂ} {γ₁ γ₂ : ℝ}
    (h₁ : PathTransport μ μ' C V a b γ₁) (h₂ : PathTransport μ μ' C V b c γ₂) :
    PathTransport μ μ' C V a c (γ₁ * γ₂) := by
  refine ⟨mul_nonneg h₁.1 h₂.1, fun f f' hf hle => ?_⟩
  obtain ⟨h₁f, h₁b⟩ := h₁.2 f f' hf hle
  obtain ⟨h₂f, h₂b⟩ := h₂.2 f f' hf hle
  have e1 : (μ c - μ a).re = (μ b - μ a).re + (μ c - μ b).re := by
    simp only [Complex.sub_re]; ring
  constructor
  · calc ‖f c‖ ≤ ‖f b‖ * Real.exp ((μ c - μ b).re) * γ₂ := h₂f
      _ ≤ (‖f a‖ * Real.exp ((μ b - μ a).re) * γ₁) * Real.exp ((μ c - μ b).re) * γ₂ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h₁f (Real.exp_pos _).le) h₂.1
      _ = ‖f a‖ * Real.exp ((μ c - μ a).re) * (γ₁ * γ₂) := by rw [e1, Real.exp_add]; ring
  · calc ‖f a‖ ≤ ‖f b‖ * Real.exp (-(μ b - μ a).re) * γ₁ := h₁b
      _ ≤ (‖f c‖ * Real.exp (-(μ c - μ b).re) * γ₂) * Real.exp (-(μ b - μ a).re) * γ₁ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h₂b (Real.exp_pos _).le) h₁.1
      _ = ‖f c‖ * Real.exp (-(μ c - μ a).re) * (γ₁ * γ₂) := by
          rw [e1, neg_add, Real.exp_add]; ring

theorem PathTransport.mono {μ μ' : ℂ → ℂ} {C : ℝ} {V : Set ℂ} {a b : ℂ} {γ γ' : ℝ}
    (h : PathTransport μ μ' C V a b γ) (hγ : γ ≤ γ') : PathTransport μ μ' C V a b γ' := by
  refine ⟨h.1.trans hγ, fun f f' hf hle => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 f f' hf hle
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left hγ (by positivity)),
    h2.trans (mul_le_mul_of_nonneg_left hγ (by positivity))⟩

theorem PathTransport.refl (μ μ' : ℂ → ℂ) (C : ℝ) (V : Set ℂ) (a : ℂ) :
    PathTransport μ μ' C V a a 1 := by
  refine ⟨zero_le_one, fun f f' _ _ => ?_⟩
  simp

theorem pathTransport_ray {μ μ' : ℂ → ℂ} {C : ℝ} {V : Set ℂ} (hC : 0 ≤ C)
    (hμ : ∀ ζ ∈ V, HasDerivAt μ (μ' ζ) ζ) {ε a b : ℝ} (hε : ε = 1 ∨ ε = -1) (ha : 0 < a)
    (hb : 0 < b) (hV : ∀ τ : ℝ, min a b ≤ τ → τ ≤ max a b → ((ε * τ : ℝ) : ℂ) ∈ V) :
    PathTransport μ μ' C V ((ε * a : ℝ) : ℂ) ((ε * b : ℝ) : ℂ) ((max a b / min a b) ^ C) := by
  have hmin : 0 < min a b := lt_min ha hb
  refine ⟨Real.rpow_nonneg (div_nonneg (hmin.le.trans (min_le_max)) hmin.le) _,
    fun f f' hf hle => ?_⟩
  have hnorm : ∀ τ : ℝ, 0 < τ → ‖((ε * τ : ℝ) : ℂ)‖ = τ := by
    intro τ hτ
    rcases hε with rfl | rfl <;> simp [abs_of_pos hτ]
  have key : ∀ a b : ℝ, 0 < a → 0 < b →
      (∀ τ : ℝ, min a b ≤ τ → τ ≤ max a b → ((ε * τ : ℝ) : ℂ) ∈ V) →
      ‖f ((ε * b : ℝ) : ℂ)‖ ≤ ‖f ((ε * a : ℝ) : ℂ)‖ *
        Real.exp ((μ ((ε * b : ℝ) : ℂ) - μ ((ε * a : ℝ) : ℂ)).re) * (max a b / min a b) ^ C := by
    intro a b ha hb hV
    refine radial_leg_transport hε ha hb hC (fun τ h1 h2 => hf _ (hV τ h1 h2))
      (fun τ h1 h2 => hμ _ (hV τ h1 h2)) (fun τ h1 h2 => ?_)
    have h := hle _ (hV τ h1 h2)
    rwa [hnorm τ (lt_of_lt_of_le (lt_min ha hb) h1)] at h
  refine ⟨key a b ha hb hV, ?_⟩
  have h := key b a hb ha (fun τ h1 h2 => hV τ (by rwa [min_comm]) (by rwa [max_comm]))
  rw [max_comm, min_comm] at h
  calc ‖f ((ε * a : ℝ) : ℂ)‖ ≤ _ := h
    _ = _ := by
      congr 2
      rw [← Complex.neg_re, neg_sub]

theorem pathTransport_pos {μ μ' : ℂ → ℂ} {C : ℝ} {V : Set ℂ} (hC : 0 ≤ C)
    (hμ : ∀ ζ ∈ V, HasDerivAt μ (μ' ζ) ζ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hV : ∀ τ : ℝ, min a b ≤ τ → τ ≤ max a b → (τ : ℂ) ∈ V) :
    PathTransport μ μ' C V (a : ℂ) (b : ℂ) ((max a b / min a b) ^ C) := by
  have h := pathTransport_ray (ε := 1) hC hμ (Or.inl rfl) ha hb
    (fun τ h1 h2 => by simpa using hV τ h1 h2)
  simpa using h

theorem pathTransport_neg {μ μ' : ℂ → ℂ} {C : ℝ} {V : Set ℂ} (hC : 0 ≤ C)
    (hμ : ∀ ζ ∈ V, HasDerivAt μ (μ' ζ) ζ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hV : ∀ τ : ℝ, min a b ≤ τ → τ ≤ max a b → -(τ : ℂ) ∈ V) :
    PathTransport μ μ' C V (-(a : ℂ)) (-(b : ℂ)) ((max a b / min a b) ^ C) := by
  have h := pathTransport_ray (ε := -1) hC hμ (Or.inr rfl) ha hb
    (fun τ h1 h2 => by simpa using hV τ h1 h2)
  simpa using h

theorem pathTransport_short {μ μ' : ℂ → ℂ} {C : ℝ} {V : Set ℂ} (hC : 0 ≤ C)
    (hμ : ∀ ζ ∈ V, HasDerivAt μ (μ' ζ) ζ) {A B : ℂ} {m : ℝ} (hm : 0 < m)
    (hV : ∀ s ∈ Icc (0 : ℝ) 1, A + (s : ℂ) * (B - A) ∈ V)
    (hlow : ∀ s ∈ Icc (0 : ℝ) 1, m ≤ ‖A + (s : ℂ) * (B - A)‖) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    PathTransport μ μ' C V A (A + (s₀ : ℂ) * (B - A)) (Real.exp (C * ‖B - A‖ / m)) := by
  refine ⟨(Real.exp_pos _).le, fun f f' hf hle => ?_⟩
  exact short_leg_transport hm hC hlow (fun s hs => hf _ (hV s hs)) (fun s hs => hμ _ (hV s hs))
    (fun s hs => hle _ (hV s hs)) s₀ hs₀

/-- Along a real leg in the decaying direction, the real part of the primitive
of `σ (1 + Z)` decreases at rate `3/4`. -/
theorem re_primitive_real {μ Z : ℂ → ℂ} {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) {x y : ℝ}
    (hμ : ∀ τ : ℝ, min x y ≤ τ → τ ≤ max x y →
      HasDerivAt μ ((σ : ℂ) * (1 + Z τ)) τ)
    (hZ : ∀ τ : ℝ, min x y ≤ τ → τ ≤ max x y → ‖Z τ‖ ≤ 1 / 4)
    (hdir : σ * (y - x) ≤ 0) :
    (μ y - μ x).re ≤ -(3 / 4) * |y - x| := by
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, min x y ≤ x + s * (y - x) ∧ x + s * (y - x) ≤ max x y := by
    intro s hs
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]; constructor <;> nlinarith [hs.1, hs.2]
    · rw [min_eq_right h, max_eq_left h]; constructor <;> nlinarith [hs.1, hs.2]
  have hcast : ∀ s : ℝ, (x : ℂ) + (s : ℂ) * ((y : ℂ) - x) = ((x + s * (y - x) : ℝ) : ℂ) := by
    intro s; push_cast; ring
  refine re_sub_le_of_segment (μ' := fun ζ => (σ : ℂ) * (1 + Z ζ)) (fun s hs => ?_)
    (fun s hs => ?_)
  · rw [hcast]; exact hμ _ (hpt s hs).1 (hpt s hs).2
  · rw [hcast]
    have h := (lateral_direction_bounds hσ (hZ _ (hpt s hs).1 (hpt s hs).2) true).1 (y - x) hdir
    simpa using h

/-- The same along the negative real axis. -/
theorem re_primitive_negative {μ Z : ℂ → ℂ} {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) {x y : ℝ}
    (hμ : ∀ τ : ℝ, min x y ≤ τ → τ ≤ max x y →
      HasDerivAt μ ((σ : ℂ) * (1 + Z (-(τ : ℂ)))) (-(τ : ℂ)))
    (hZ : ∀ τ : ℝ, min x y ≤ τ → τ ≤ max x y → ‖Z (-(τ : ℂ))‖ ≤ 1 / 4)
    (hdir : σ * (x - y) ≤ 0) :
    (μ (-(y : ℂ)) - μ (-(x : ℂ))).re ≤ -(3 / 4) * |y - x| := by
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, min x y ≤ x + s * (y - x) ∧ x + s * (y - x) ≤ max x y := by
    intro s hs
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]; constructor <;> nlinarith [hs.1, hs.2]
    · rw [min_eq_right h, max_eq_left h]; constructor <;> nlinarith [hs.1, hs.2]
  have hcast : ∀ s : ℝ, -(x : ℂ) + (s : ℂ) * (-(y : ℂ) - -(x : ℂ)) =
      -((x + s * (y - x) : ℝ) : ℂ) := by
    intro s; push_cast; ring
  refine re_sub_le_of_segment (μ' := fun ζ => (σ : ℂ) * (1 + Z ζ)) (fun s hs => ?_)
    (fun s hs => ?_)
  · rw [hcast]; exact hμ _ (hpt s hs).1 (hpt s hs).2
  · rw [hcast]
    have h := (lateral_direction_bounds hσ (hZ _ (hpt s hs).1 (hpt s hs).2) true).1 (x - y) hdir
    have he : (-(y : ℂ) - -(x : ℂ)) = ((x - y : ℝ) : ℂ) := by push_cast; ring
    rw [he]
    calc _ ≤ -(3 / 4) * |x - y| := h
      _ = -(3 / 4) * |y - x| := by rw [abs_sub_comm]

end Hilbert16.AdditiveA
