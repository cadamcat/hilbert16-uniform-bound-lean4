import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CentreComparison
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.LogBranchJets
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.TaylorProducts
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # One root for each complex input in the first band

In the first band all sheets carry the real determination of the old chart, and the sheets of different
tests may meet at one complex input. A root in the first band is recorded with a real curve of far points
which has almost the given complex value at the height of the input. The Taylor centres of two such curves
agree far inside the ball where the old equations have a single zero, so the root is unique.
Source: `04-calculus.tex:95–109,664–669,825–855,889–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k}

/-! ### Curves at another speed -/

private theorem jet_rescale (f : ℝ → ℝ) (c : ℝ) (a : ℕ) :
    iteratedDeriv a (fun t => f (c * t)) 0 = c ^ a * iteratedDeriv a f 0 := by
  have h := congrFun (realJet_rescale (fun t => (f t : ℂ)) c a) 0
  rw [congrFun (realJet_ofReal a fun t => f (c * t)) 0, realJet_ofReal a f, mul_zero] at h
  beta_reduce at h
  exact_mod_cast h

/-- A slower run along a far curve is a far curve with smaller ordinary jets. -/
theorem FarCurve.rescale {V : Set (Space n)} {T power size c : ℝ} {M : ℕ} {γ : ℝ → Space (n + k)}
    (h : FarCurve F V T M power size γ) (c0 : 0 ≤ c) (c1 : c ≤ 1) (size0 : 0 ≤ size) :
    FarCurve F V T M power (c * size) fun t => γ (c * t) where
  smooth := by
    have inner : ContDiffAt ℝ ∞ (fun t : ℝ => c * t) 0 := (contDiff_const.mul contDiff_id).contDiffAt
    have outer : ContDiffAt ℝ ∞ γ ((fun t : ℝ => c * t) 0) := by
      change ContDiffAt ℝ ∞ γ (c * 0)
      rw [mul_zero]
      exact h.smooth
    exact outer.comp (0 : ℝ) inner
  ordinary := by simpa only [mul_zero] using h.ordinary
  far := by simpa only [mul_zero] using h.far
  ordinary_jets := fun a one le j => by
    rw [jet_rescale (fun t => γ t (Fin.castAdd k j)) c a, abs_mul, abs_of_nonneg (pow_nonneg c0 a)]
    have small : c ^ a ≤ c := pow_le_of_le_one c0 c1 (by omega)
    exact mul_le_mul small (h.ordinary_jets a one le j) (abs_nonneg _) c0
  free_jets := fun a one le l => by
    rw [jet_rescale (fun t => γ t (Fin.natAdd n l)) c a, abs_mul, abs_of_nonneg (pow_nonneg c0 a), mul_zero]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ c0 c1)).trans (h.free_jets a one le l)

theorem FarCurve.larger {V : Set (Space n)} {T power size size' : ℝ} {M : ℕ} {γ : ℝ → Space (n + k)}
    (h : FarCurve F V T M power size γ) (le : size ≤ size') : FarCurve F V T M power size' γ :=
  { h with ordinary_jets := fun a one low j => (h.ordinary_jets a one low j).trans le }

theorem curveCentre_rescale (g : Space (n + k) → Space q) (M : ℕ) (γ : ℝ → Space (n + k)) (c v : ℝ) :
    curveCentre g M (fun t => γ (c * t)) v = curveCentre g M γ (c * v) :=
  funext fun i => realTaylor_rescale (fun t => (g (γ t) i : ℂ)) M c v

/-! ### Recorded roots -/

/-- The orders, the sizes and the real branch in the free logarithms by which roots are recorded. -/
structure CentreScheme (F : FlagSignature m k) (n q : ℕ) where
  branch : Space (n + k) → Space q
  room : Set (Space n)
  level : ℝ
  order : ℕ
  broad : ℕ
  power : ℝ
  height : ℝ

/-- A zero of lifted equations near the Taylor centre of the real branch along a far curve, in a ball where the
equations have a single zero. Source: `04-calculus.tex:825–855,889–939`. -/
structure CurveRoot (X : CentreScheme F n q) (E : Fin q → LiftedFunction Tag ((n + q) + k)) (t : Tag)
    (w : ComplexSpace (n + k)) (x : ComplexSpace q) (v size : ℝ) (γ : ℝ → Space (n + k)) : Prop where
  positive : 0 < v
  short : v ≤ X.height
  size_one : 1 ≤ size
  cheap : size ^ (X.order + 1) * v ≤ 1
  curve : FarCurve F X.room (Real.exp 1 * X.level) X.order X.power size γ
  ordinary_value : ∀ j : Fin n,
    ‖realTaylor X.order (fun t => (γ t (Fin.castAdd k j) : ℂ)) 0 v - w (Fin.castAdd k j)‖ ≤ v ^ X.order
  centre : ‖x - curveCentre X.branch X.order γ v‖ ≤ v ^ X.broad
  zero : ZeroAt E t w x
  single : SingleZero E t w x (4 * v ^ X.broad)

/-- A recorded root whose curve has the free inputs as its complex value, with logarithms of imaginary parts
below `π`. Source: `04-calculus.tex:95–109,825–855,889–939`. -/
def FirstBandRoot (X : CentreScheme F n q) (E : Fin q → LiftedFunction Tag ((n + q) + k)) (t : Tag)
    (w : ComplexSpace (n + k)) (x : ComplexSpace q) : Prop :=
  ∃ (v size : ℝ) (γ : ℝ → Space (n + k)) (ξ : Fin k → ℂ), CurveRoot X E t w x v size γ ∧
    ∀ l, Complex.exp (ξ l) = w (Fin.natAdd n l) ∧ |(ξ l).im| < Real.pi ∧ |(ξ l).re - γ 0 (Fin.natAdd n l)| ≤ 1 / 2 ∧
      ‖realTaylor X.order (fun t => (γ t (Fin.natAdd n l) : ℂ)) 0 v - ξ l‖ ≤
        v ^ X.order * Real.exp (X.power * γ 0 (Fin.natAdd n l))

/-- The real branch of a scheme has small free derivatives over its far region.
Source: `04-calculus.tex:46–77,540–605,675–687`. -/
structure CentreScheme.Regular (X : CentreScheme F n q) (K : ℝ) : Prop where
  level_one : 1 ≤ X.level
  room_convex : Convex ℝ X.room
  room_small : ∀ x ∈ X.room, ∀ y ∈ X.room, ∀ j, |x j - y j| ≤ 1
  ordered : ∀ p ∈ farFree F X.level, ∀ l r : Fin k, l ≤ r → Real.log (p r) ≤ Real.log (p l)
  jets : ∀ z : Space (n + k), (fun j => z (Fin.castAdd k j)) ∈ X.room →
    (fun l => Real.exp (z (Fin.natAdd n l))) ∈ farFree F X.level →
      ContDiffAt ℝ ∞ X.branch z ∧ LogJets X.branch (X.order + 1) K (3 * (X.order + 1) * X.power) 1 z

private theorem realTaylor_sub {f g : ℝ → ℝ} {M : ℕ} {t v : ℝ} (hf : ContDiffAt ℝ M f t) (hg : ContDiffAt ℝ M g t) :
    realTaylor M (fun s => ((f s - g s : ℝ) : ℂ)) t v =
      realTaylor M (fun s => (f s : ℂ)) t v - realTaylor M (fun s => (g s : ℂ)) t v := by
  unfold realTaylor
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have low : (a : ℕ∞ω) ≤ M := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  rw [congrFun (realJet_ofReal a fun s => f s - g s) t, congrFun (realJet_ofReal a f) t,
    congrFun (realJet_ofReal a g) t, iteratedDeriv_fun_sub (hf.of_le low) (hg.of_le low)]
  push_cast
  ring

/-- Two recorded roots whose curves have almost the same complex values, and near free logarithms, are equal, as
soon as the lower root is a zero of the equations of the higher one at its determination. The heights may differ: the
lower curve is run at a slower speed. Source: `04-calculus.tex:825–855,889–939`. -/
theorem curveRoot_unique_cross (n k M broad : ℕ) (orders : broad + 2 ≤ M) {power K ρ : ℝ} (power0 : 0 ≤ power) (K1 : 1 ≤ K)
    (ρ0 : 0 ≤ ρ) :
    ∃ height : ℝ, 0 < height ∧ ∀ {Tag : Type} {m q : ℕ} {F : FlagSignature m k} (X : CentreScheme F n q),
      X.order = M → X.broad = broad → X.power = power → X.height ≤ height → X.Regular K →
      ∀ (E E' : Fin q → LiftedFunction Tag ((n + q) + k)) (t t' : Tag) (w : ComplexSpace (n + k))
        (x₀ x₁ : ComplexSpace q) (v₀ v₁ size₀ size₁ : ℝ) (γ₀ γ₁ : ℝ → Space (n + k)), v₁ ≤ v₀ →
        CurveRoot X E t w x₀ v₀ size₀ γ₀ → CurveRoot X E' t' w x₁ v₁ size₁ γ₁ → ZeroAt E t w x₁ →
        (∀ l, |γ₁ 0 (Fin.natAdd n l) - γ₀ 0 (Fin.natAdd n l)| ≤ 1) →
        (∀ l, ‖realTaylor M (fun t => (γ₁ t (Fin.natAdd n l) : ℂ)) 0 v₁ -
          realTaylor M (fun t => (γ₀ t (Fin.natAdd n l) : ℂ)) 0 v₀‖ ≤
            ρ * v₀ ^ M * Real.exp (power * γ₀ 0 (Fin.natAdd n l))) → x₀ = x₁ := by
  obtain ⟨C, C0, compare⟩ := curveCentre_comparison n k M power0
  let total := C * K * (ρ + 3)
  have K0 : 0 < K := zero_lt_one.trans_le K1
  have total0 : 0 < total := by positivity
  refine ⟨min 1 (1 / total), lt_min one_pos (by positivity), ?_⟩
  intro Tag m q F X order_ broad_ power_ height_ regular E E' t t' w x₀ x₁ v₀ v₁ size₀ size₁ γ₀ γ₁ le root₀ root₁ zero₁
    near values
  subst order_ broad_ power_
  have v0 := root₀.positive
  have u0 := root₁.positive
  have short := root₀.short.trans height_
  have v1 : v₀ ≤ 1 := short.trans (min_le_left _ _)
  have paid : total * v₀ ≤ 1 := by
    have h := short.trans (min_le_right _ _)
    rw [le_div_iff₀ total0] at h
    linarith
  let c := v₁ / v₀
  have c0 : 0 ≤ c := div_nonneg u0.le v0.le
  have c1 : c ≤ 1 := (div_le_one v0).mpr le
  have cv : c * v₀ = v₁ := div_mul_cancel₀ _ v0.ne'
  let size := max size₀ (max 1 (c * size₁))
  have size1 : 1 ≤ size := root₀.size_one.trans (le_max_left _ _)
  have cheap : size ^ (X.order + 1) * v₀ ≤ 1 := by
    have cases_ : size = size₀ ∨ size = 1 ∨ size = c * size₁ := by
      rcases max_choice size₀ (max 1 (c * size₁)) with h | h
      · exact Or.inl h
      · rcases max_choice 1 (c * size₁) with h' | h'
        · exact Or.inr (Or.inl (h.trans h'))
        · exact Or.inr (Or.inr (h.trans h'))
    rcases cases_ with h | h | h
    · rw [h]
      exact root₀.cheap
    · rw [h, one_pow, one_mul]
      exact v1
    · rw [h, mul_pow]
      calc c ^ (X.order + 1) * size₁ ^ (X.order + 1) * v₀
          = c ^ X.order * (size₁ ^ (X.order + 1) * (c * v₀)) := by ring
        _ ≤ 1 * 1 := by
            rw [cv]
            exact mul_le_mul (pow_le_one₀ c0 c1) root₁.cheap
              (mul_nonneg (pow_nonneg (zero_le_one.trans root₁.size_one) _) u0.le) zero_le_one
        _ = 1 := one_mul 1
  have curve₀ := root₀.curve.larger (le_max_left size₀ (max 1 (c * size₁)))
  have curve₁ := (root₁.curve.rescale c0 c1 (zero_le_one.trans root₁.size_one)).larger
    ((le_max_right 1 (c * size₁)).trans (le_max_right size₀ _))
  have finite : (X.order : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have component₀ (r : Fin (n + k)) : ContDiffAt ℝ X.order (fun t => γ₀ t r) 0 :=
    (contDiffAt_pi.mp curve₀.smooth r).of_le finite
  have component₁ (r : Fin (n + k)) : ContDiffAt ℝ X.order (fun t => γ₁ (c * t) r) 0 :=
    (contDiffAt_pi.mp curve₁.smooth r).of_le finite
  have slow (r : Fin (n + k)) : realTaylor X.order (fun t => (γ₁ (c * t) r : ℂ)) 0 v₀ =
      realTaylor X.order (fun t => (γ₁ t r : ℂ)) 0 v₁ := by
    rw [realTaylor_rescale (fun t => (γ₁ t r : ℂ)) X.order c v₀, cv]
  have powers {a b : ℕ} (h : a ≤ b) : v₀ ^ b ≤ v₀ ^ a := pow_le_pow_of_le_one v0.le v1 h
  let δ := (ρ + 2) * v₀ ^ X.order
  have δ0 : 0 ≤ δ := by positivity
  have centres := compare regular.level_one size1 K1 regular.room_convex regular.ordered regular.jets curve₀ curve₁
    (fun l => by simpa only [mul_zero] using near l)
    (fun j => by
      simp only [mul_zero]
      exact (regular.room_small _ root₁.curve.ordinary _ root₀.curve.ordinary j).trans size1)
    (by rw [abs_of_pos v0]; exact v1) δ0
    (fun j => by
      rw [realTaylor_sub (component₁ _) (component₀ _), slow]
      have h₀ := root₀.ordinary_value j
      have h₁ := root₁.ordinary_value j
      have lower : v₁ ^ X.order ≤ v₀ ^ X.order := pow_le_pow_left₀ u0.le le _
      have split := norm_sub_le
        (realTaylor X.order (fun t => (γ₁ t (Fin.castAdd k j) : ℂ)) 0 v₁ - w (Fin.castAdd k j))
        (realTaylor X.order (fun t => (γ₀ t (Fin.castAdd k j) : ℂ)) 0 v₀ - w (Fin.castAdd k j))
      rw [sub_sub_sub_cancel_right] at split
      have extra : 0 ≤ ρ * v₀ ^ X.order := by positivity
      refine split.trans ?_
      dsimp only [δ]
      linarith)
    (fun l => by
      rw [realTaylor_sub (component₁ _) (component₀ _), slow]
      refine (values l).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg v0.le _))
  rw [curveCentre_rescale, cv, abs_of_pos v0] at centres
  -- the centres agree far inside the ball
  have close : ‖curveCentre X.branch X.order γ₁ v₁ - curveCentre X.branch X.order γ₀ v₀‖ ≤ v₀ ^ X.broad := by
    refine centres.trans ?_
    have last : v₀ ^ (X.order + 1) ≤ v₀ ^ X.order := powers (Nat.le_succ _)
    calc C * (size ^ (X.order + 1) * K) * (δ + v₀ ^ (X.order + 1))
        ≤ C * (size ^ (X.order + 1) * K) * ((ρ + 3) * v₀ ^ X.order) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp only [δ]
          linarith
      _ ≤ C * (size ^ (X.order + 1) * K) * ((ρ + 3) * v₀ ^ (X.broad + 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (powers orders) (by linarith)) (by positivity)
      _ = (size ^ (X.order + 1) * v₀) * (total * v₀) * v₀ ^ X.broad := by
          dsimp only [total]
          ring
      _ ≤ 1 * 1 * v₀ ^ X.broad := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg v0.le _)
          exact mul_le_mul cheap paid (by positivity) zero_le_one
      _ = v₀ ^ X.broad := by ring
  have lower : v₁ ^ X.broad ≤ v₀ ^ X.broad := pow_le_pow_left₀ u0.le le _
  have distance : ‖x₁ - x₀‖ ≤ 4 * v₀ ^ X.broad := by
    have h₀ := root₀.centre
    have h₁ := root₁.centre
    have split : x₁ - x₀ = (x₁ - curveCentre X.branch X.order γ₁ v₁) +
        (curveCentre X.branch X.order γ₁ v₁ - curveCentre X.branch X.order γ₀ v₀) -
          (x₀ - curveCentre X.branch X.order γ₀ v₀) := by abel
    rw [split]
    have h := (norm_sub_le _ _).trans (add_le_add (norm_add_le (x₁ - curveCentre X.branch X.order γ₁ v₁)
      (curveCentre X.branch X.order γ₁ v₁ - curveCentre X.branch X.order γ₀ v₀))
      (le_refl ‖x₀ - curveCentre X.branch X.order γ₀ v₀‖))
    have base : 0 ≤ v₀ ^ X.broad := pow_nonneg v0.le _
    linarith
  refine root₀.single x₀ x₁ ?_ distance root₀.zero zero₁
  rw [sub_self, norm_zero]
  positivity

/-- Two recorded roots of one determination whose curves have almost the same complex values, and near free
logarithms, are equal. Source: `04-calculus.tex:825–855,889–939`. -/
theorem curveRoot_unique (n k M broad : ℕ) (orders : broad + 2 ≤ M) {power K ρ : ℝ} (power0 : 0 ≤ power) (K1 : 1 ≤ K)
    (ρ0 : 0 ≤ ρ) :
    ∃ height : ℝ, 0 < height ∧ ∀ {Tag : Type} {m q : ℕ} {F : FlagSignature m k} (X : CentreScheme F n q),
      X.order = M → X.broad = broad → X.power = power → X.height ≤ height → X.Regular K →
      ∀ (E : Fin q → LiftedFunction Tag ((n + q) + k)) (t : Tag) (w : ComplexSpace (n + k)) (x₀ x₁ : ComplexSpace q)
        (v₀ v₁ size₀ size₁ : ℝ) (γ₀ γ₁ : ℝ → Space (n + k)), v₁ ≤ v₀ → CurveRoot X E t w x₀ v₀ size₀ γ₀ →
        CurveRoot X E t w x₁ v₁ size₁ γ₁ → (∀ l, |γ₁ 0 (Fin.natAdd n l) - γ₀ 0 (Fin.natAdd n l)| ≤ 1) →
        (∀ l, ‖realTaylor M (fun t => (γ₁ t (Fin.natAdd n l) : ℂ)) 0 v₁ -
          realTaylor M (fun t => (γ₀ t (Fin.natAdd n l) : ℂ)) 0 v₀‖ ≤
            ρ * v₀ ^ M * Real.exp (power * γ₀ 0 (Fin.natAdd n l))) → x₀ = x₁ := by
  obtain ⟨height, height0, unique⟩ := curveRoot_unique_cross n k M broad orders power0 K1 ρ0
  exact ⟨height, height0, fun X order_ broad_ power_ height_ regular E t w x₀ x₁ v₀ v₁ size₀ size₁ γ₀ γ₁ le root₀ root₁ =>
    unique X order_ broad_ power_ height_ regular E E t t w x₀ x₁ v₀ v₁ size₀ size₁ γ₀ γ₁ le root₀ root₁ root₁.zero⟩

/-- A first-band root is a zero of its equations. -/
theorem FirstBandRoot.zero {X : CentreScheme F n q} {E : Fin q → LiftedFunction Tag ((n + q) + k)} {t : Tag}
    {w : ComplexSpace (n + k)} {x : ComplexSpace q} (h : FirstBandRoot X E t w x) : ZeroAt E t w x := by
  obtain ⟨_, _, _, _, root, _⟩ := h
  exact root.zero

/-- Two first-band roots at one complex input are equal, as soon as each is a zero of the equations of the other at
its determination. Source: `04-calculus.tex:95–109,825–855,889–939`. -/
theorem firstBandRoot_unique_cross (n k M broad : ℕ) (orders : broad + 2 ≤ M) {power K : ℝ} (power0 : 0 ≤ power)
    (K1 : 1 ≤ K) :
    ∃ height : ℝ, 0 < height ∧ ∀ {Tag : Type} {m q : ℕ} {F : FlagSignature m k} (X : CentreScheme F n q),
      X.order = M → X.broad = broad → X.power = power → X.height ≤ height → X.Regular K →
      ∀ (E E' : Fin q → LiftedFunction Tag ((n + q) + k)) (t t' : Tag) (w : ComplexSpace (n + k))
        (x x' : ComplexSpace q), FirstBandRoot X E t w x → FirstBandRoot X E' t' w x' → ZeroAt E t w x' →
        ZeroAt E' t' w x → x = x' := by
  obtain ⟨height, height0, unique⟩ := curveRoot_unique_cross n k M broad orders (ρ := 1 + Real.exp power) power0 K1
    (by positivity)
  refine ⟨height, height0, ?_⟩
  intro Tag m q F X order_ broad_ power_ height_ regular
  -- the lower curve is compared with the higher one, at the equations of the higher one
  have ordered (E E' : Fin q → LiftedFunction Tag ((n + q) + k)) (t t' : Tag) (w : ComplexSpace (n + k))
      (x₀ x₁ : ComplexSpace q) (v₀ v₁ size₀ size₁ : ℝ) (γ₀ γ₁ : ℝ → Space (n + k)) (ξ₀ ξ₁ : Fin k → ℂ)
      (le : v₁ ≤ v₀) (root₀ : CurveRoot X E t w x₀ v₀ size₀ γ₀) (root₁ : CurveRoot X E' t' w x₁ v₁ size₁ γ₁)
      (zero₁ : ZeroAt E t w x₁)
      (free₀ : ∀ l, Complex.exp (ξ₀ l) = w (Fin.natAdd n l) ∧ |(ξ₀ l).im| < Real.pi ∧
        |(ξ₀ l).re - γ₀ 0 (Fin.natAdd n l)| ≤ 1 / 2 ∧
          ‖realTaylor X.order (fun t => (γ₀ t (Fin.natAdd n l) : ℂ)) 0 v₀ - ξ₀ l‖ ≤
            v₀ ^ X.order * Real.exp (X.power * γ₀ 0 (Fin.natAdd n l)))
      (free₁ : ∀ l, Complex.exp (ξ₁ l) = w (Fin.natAdd n l) ∧ |(ξ₁ l).im| < Real.pi ∧
        |(ξ₁ l).re - γ₁ 0 (Fin.natAdd n l)| ≤ 1 / 2 ∧
          ‖realTaylor X.order (fun t => (γ₁ t (Fin.natAdd n l) : ℂ)) 0 v₁ - ξ₁ l‖ ≤
            v₁ ^ X.order * Real.exp (X.power * γ₁ 0 (Fin.natAdd n l))) : x₀ = x₁ := by
    have same (l : Fin k) : ξ₀ l = ξ₁ l := by
      obtain ⟨e₀, i₀, -⟩ := free₀ l
      obtain ⟨e₁, i₁, -⟩ := free₁ l
      exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (abs_lt.mp i₀).1 (abs_lt.mp i₀).2.le (abs_lt.mp i₁).1
        (abs_lt.mp i₁).2.le (e₀.trans e₁.symm)
    have near (l : Fin k) : |γ₁ 0 (Fin.natAdd n l) - γ₀ 0 (Fin.natAdd n l)| ≤ 1 := by
      have h₀ := abs_le.mp (free₀ l).2.2.1
      have h₁ := abs_le.mp (free₁ l).2.2.1
      rw [same l] at h₀
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine unique X order_ broad_ power_ height_ regular E E' t t' w x₀ x₁ v₀ v₁ size₀ size₁ γ₀ γ₁ le root₀ root₁ zero₁
      near fun l => ?_
    subst order_ power_
    have h₀ := (free₀ l).2.2.2
    have h₁ := (free₁ l).2.2.2
    rw [same l] at h₀
    have lower : v₁ ^ X.order ≤ v₀ ^ X.order := pow_le_pow_left₀ root₁.positive.le le _
    have scale : Real.exp (X.power * γ₁ 0 (Fin.natAdd n l)) ≤
        Real.exp X.power * Real.exp (X.power * γ₀ 0 (Fin.natAdd n l)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := (abs_le.mp (near l)).2
      nlinarith
    have split := norm_sub_le (realTaylor X.order (fun t => (γ₁ t (Fin.natAdd n l) : ℂ)) 0 v₁ - ξ₁ l)
      (realTaylor X.order (fun t => (γ₀ t (Fin.natAdd n l) : ℂ)) 0 v₀ - ξ₁ l)
    rw [sub_sub_sub_cancel_right] at split
    refine split.trans ((add_le_add h₁ h₀).trans ?_)
    have first : v₁ ^ X.order * Real.exp (X.power * γ₁ 0 (Fin.natAdd n l)) ≤
        v₀ ^ X.order * (Real.exp X.power * Real.exp (X.power * γ₀ 0 (Fin.natAdd n l))) :=
      mul_le_mul lower scale (Real.exp_pos _).le (pow_nonneg root₀.positive.le _)
    calc v₁ ^ X.order * Real.exp (X.power * γ₁ 0 (Fin.natAdd n l)) +
          v₀ ^ X.order * Real.exp (X.power * γ₀ 0 (Fin.natAdd n l))
        ≤ v₀ ^ X.order * (Real.exp X.power * Real.exp (X.power * γ₀ 0 (Fin.natAdd n l))) +
          v₀ ^ X.order * Real.exp (X.power * γ₀ 0 (Fin.natAdd n l)) := add_le_add first le_rfl
      _ = (1 + Real.exp X.power) * v₀ ^ X.order * Real.exp (X.power * γ₀ 0 (Fin.natAdd n l)) := by ring
  intro E E' t t' w x x' ⟨v, size, γ, ξ, root, free⟩ ⟨v', size', γ', ξ', root', free'⟩ zero zero'
  rcases le_total v' v with h | h
  · exact ordered E E' t t' w x x' v v' size size' γ γ' ξ ξ' h root root' zero free free'
  · exact (ordered E' E t' t w x' x v' v size' size γ' γ ξ' ξ h root' root zero' free' free).symm

/-- A complex input of the first band has at most one recorded root of one determination.
Source: `04-calculus.tex:95–109,825–855,889–939`. -/
theorem firstBandRoot_unique (n k M broad : ℕ) (orders : broad + 2 ≤ M) {power K : ℝ} (power0 : 0 ≤ power) (K1 : 1 ≤ K) :
    ∃ height : ℝ, 0 < height ∧ ∀ {Tag : Type} {m q : ℕ} {F : FlagSignature m k} (X : CentreScheme F n q),
      X.order = M → X.broad = broad → X.power = power → X.height ≤ height → X.Regular K →
      ∀ (E : Fin q → LiftedFunction Tag ((n + q) + k)) (t : Tag) (w : ComplexSpace (n + k)) (x x' : ComplexSpace q),
        FirstBandRoot X E t w x → FirstBandRoot X E t w x' → x = x' := by
  obtain ⟨height, height0, unique⟩ := firstBandRoot_unique_cross n k M broad orders power0 K1
  exact ⟨height, height0, fun X order_ broad_ power_ height_ regular E t w x x' h h' =>
    unique X order_ broad_ power_ height_ regular E E t t w x x' h h' h'.zero h.zero⟩

#print axioms FarCurve.rescale
#print axioms curveRoot_unique_cross
#print axioms curveRoot_unique
#print axioms firstBandRoot_unique_cross
#print axioms firstBandRoot_unique

end Hilbert16.CleanRoom
