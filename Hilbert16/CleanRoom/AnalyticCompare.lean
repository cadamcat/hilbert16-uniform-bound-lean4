import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.ParamIntegral
import Hilbert16.CleanRoom.PowerBalls
/-! # Comparing a smooth function of two close argument families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric MeasureTheory
open scoped Topology Interval Nat
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N s : ℕ}

/-- `leibniz_small_grow` for any normed codomains. -/
theorem leibniz_small_grow' {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {u : Space N → X} {v : Space N → Y} {x : Space N}
    {n : ℕ} {ρ K G : ℝ} {A B : ℕ} (hρ : 0 < ρ) (le : B ≤ A)
    (hu : ∀ j ≤ n, ‖iteratedFDeriv ℝ j u x‖ ≤ K * ρ ^ A)
    (hv : ∀ j ≤ n, ‖iteratedFDeriv ℝ j v x‖ * ρ ^ B ≤ G) (hK : 0 ≤ K) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i u x‖ *
      ‖iteratedFDeriv ℝ (n - i) v x‖ ≤ 2 ^ n * (K * G) * ρ ^ (A - B) := by
  have term : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i u x‖ *
      ‖iteratedFDeriv ℝ (n - i) v x‖ ≤ (n.choose i : ℝ) * (K * G * ρ ^ (A - B)) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have split : ρ ^ A = ρ ^ (A - B) * ρ ^ B := by rw [← pow_add, Nat.sub_add_cancel le]
    calc ‖iteratedFDeriv ℝ i u x‖ * ‖iteratedFDeriv ℝ (n - i) v x‖
        ≤ K * ρ ^ A * ‖iteratedFDeriv ℝ (n - i) v x‖ :=
          mul_le_mul_of_nonneg_right (hu i hi') (norm_nonneg _)
      _ = K * ρ ^ (A - B) * (‖iteratedFDeriv ℝ (n - i) v x‖ * ρ ^ B) := by rw [split]; ring
      _ ≤ K * ρ ^ (A - B) * G :=
          mul_le_mul_of_nonneg_left (hv _ (Nat.sub_le n i)) (mul_nonneg hK (pow_nonneg hρ.le _))
      _ = K * G * ρ ^ (A - B) := by ring
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (K * G * ρ ^ (A - B)) :=
        Finset.sum_le_sum term
    _ = 2 ^ n * (K * G) * ρ ^ (A - B) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring

/-- Uniform bounds for finitely many derivatives on a compact set where
the function is smooth. -/
theorem exists_iteratedFDeriv_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ψ : X → Y} {V K : Set X} (hV : IsOpen V)
    (hK : IsCompact K) (sub : K ⊆ V) {n : ℕ} (hψ : ContDiffOn ℝ n ψ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ n, ∀ p ∈ K, ‖iteratedFDeriv ℝ j ψ p‖ ≤ C := by
  have each : ∀ j ∈ Finset.range (n + 1), ∃ C : ℝ, ∀ p ∈ K, ‖iteratedFDeriv ℝ j ψ p‖ ≤ C := by
    intro j hj
    have hj' : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have cont : ContinuousOn (iteratedFDeriv ℝ j ψ) V :=
      ((hψ.continuousOn_iteratedFDerivWithin hj' hV.uniqueDiffOn).congr
        fun p hp => (iteratedFDerivWithin_of_isOpen j hV hp).symm)
    exact hK.exists_bound_of_continuousOn (cont.mono sub)
  choose! C hC using each
  refine ⟨∑ j ∈ Finset.range (n + 1), |C j|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun j hj p hp => ?_⟩
  have mem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact (hC j mem p hp).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) mem))

variable {a : ℕ → Space N} {ρ : ℕ → ℝ} {power order : ℕ}

theorem ball_sub_of_le {x y : Space N} {c c' r : ℝ} (hr : 0 ≤ r) (le : c ≤ c')
    (h : y ∈ ball x (c * r)) : y ∈ ball x (c' * r) :=
  ball_subset_ball (mul_le_mul_of_nonneg_right le hr) h

/-- A finite family of comparisons holds with common constants. -/
theorem NearOn.uniform {ι : Type} [Fintype ι] {f g : ι → ℕ → Space N → ℝ} {A : ℕ}
    (h : ∀ l, NearOn a ρ power order A (f l) (g l)) (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (a i) (c * ρ i ^ power), ∀ l,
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
  obtain ⟨s₁, s₂, d⟩ := hi l x (ball_sub_of_le (pow_nonneg hρ _) cl hx)
  refine ⟨s₁, s₂, fun j hj => (d j hj).trans ?_⟩
  have : K l ≤ 1 + ∑ l, K l := by
    have := Finset.single_le_sum (f := K) (fun l _ => (hK l).le) (Finset.mem_univ l)
    linarith
  exact mul_le_mul_of_nonneg_right this (pow_nonneg hρ _)

theorem GrowOn.uniform {ι : Type} [Fintype ι] {f : ι → ℕ → Space N → ℝ} {B : ℕ}
    (h : ∀ l, GrowOn a ρ power order B (f l)) (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    ∃ c G : ℝ, 0 < c ∧ 0 < G ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (a i) (c * ρ i ^ power), ∀ l,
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
  obtain ⟨s₁, d⟩ := hi l x (ball_sub_of_le (pow_nonneg hρ _) cl hx)
  refine ⟨s₁, fun j hj => (d j hj).trans ?_⟩
  have := Finset.single_le_sum (f := G) (fun l _ => (hG l).le) (Finset.mem_univ l)
  linarith

/-- The Leibniz sum with a growing first factor and a small second one. -/
theorem leibniz_grow_small' {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {v : Space N → X} {u : Space N → Y} {x : Space N}
    {n : ℕ} {ρ K G : ℝ} {A B : ℕ} (hρ : 0 < ρ) (le : B ≤ A)
    (hv : ∀ j ≤ n, ‖iteratedFDeriv ℝ j v x‖ * ρ ^ B ≤ G)
    (hu : ∀ j ≤ n, ‖iteratedFDeriv ℝ j u x‖ ≤ K * ρ ^ A) (hK : 0 ≤ K) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i v x‖ *
      ‖iteratedFDeriv ℝ (n - i) u x‖ ≤ 2 ^ n * (K * G) * ρ ^ (A - B) := by
  have term : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i v x‖ *
      ‖iteratedFDeriv ℝ (n - i) u x‖ ≤ (n.choose i : ℝ) * (K * G * ρ ^ (A - B)) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have split : ρ ^ A = ρ ^ (A - B) * ρ ^ B := by rw [← pow_add, Nat.sub_add_cancel le]
    calc ‖iteratedFDeriv ℝ i v x‖ * ‖iteratedFDeriv ℝ (n - i) u x‖
        ≤ ‖iteratedFDeriv ℝ i v x‖ * (K * ρ ^ A) :=
          mul_le_mul_of_nonneg_left (hu _ (Nat.sub_le n i)) (norm_nonneg _)
      _ = K * ρ ^ (A - B) * (‖iteratedFDeriv ℝ i v x‖ * ρ ^ B) := by rw [split]; ring
      _ ≤ K * ρ ^ (A - B) * G :=
          mul_le_mul_of_nonneg_left (hv i hi') (mul_nonneg hK (pow_nonneg hρ.le _))
      _ = K * G * ρ ^ (A - B) := by ring
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (K * G * ρ ^ (A - B)) :=
        Finset.sum_le_sum term
    _ = 2 ^ n * (K * G) * ρ ^ (A - B) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring

/-- A smooth function of two close finite families of arguments inside a
ball of its domain. The comparison pays `order` times the growth loss of
the arguments. Source: `04-calculus.tex:197–209,623–652`,
`05-elimination.tex:319–332`. -/
theorem NearOn.comp {g : Space s → ℝ} {V : Set (Space s)} (hV : IsOpen V)
    (hg : ContDiffOn ℝ (order + 2 : ℕ) g V)
    {z : Space s} {r : ℝ} (hzV : closedBall z r ⊆ V)
    {F F' : ℕ → Space N → Space s} {A B : ℕ}
    (close : ∀ l, NearOn a ρ power (order + 1) A (fun i x => F i x l) (fun i x => F' i x l))
    (grow : ∀ l, GrowOn a ρ power order B (fun i x => F' i x l))
    (inside : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (a i) (c * ρ i ^ power),
      F i x ∈ ball z r ∧ F' i x ∈ ball z r)
    (le : order * B ≤ A) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    NearOn a ρ power order (A - order * B) (fun i x => g (F i x)) (fun i x => g (F' i x)) := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  obtain ⟨c₁, K, hc₁, hK, ev₁⟩ := NearOn.uniform close nonneg
  obtain ⟨c₂, G, hc₂, hG, ev₂⟩ := GrowOn.uniform grow nonneg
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
  let S := ball (a i) (min (min c₁ c₂) c₃ * ρ i ^ power)
  have in₁ : ∀ y ∈ S, y ∈ ball (a i) (c₁ * ρ i ^ power) := fun y hy =>
    ball_sub_of_le scale ((min_le_left _ _).trans (min_le_left _ _)) hy
  have in₂ : ∀ y ∈ S, y ∈ ball (a i) (c₂ * ρ i ^ power) := fun y hy =>
    ball_sub_of_le scale ((min_le_left _ _).trans (min_le_right _ _)) hy
  have in₃ : ∀ y ∈ S, y ∈ ball (a i) (c₃ * ρ i ^ power) := fun y hy =>
    ball_sub_of_le scale (min_le_right _ _) hy
  have sF : ∀ y ∈ S, ContDiffAt ℝ (order + 1 : ℕ) (F i) y := fun y hy =>
    contDiffAt_pi.2 fun l => (e₁ y (in₁ y hy) l).1
  have sF' : ∀ y ∈ S, ContDiffAt ℝ (order + 1 : ℕ) (F' i) y := fun y hy =>
    contDiffAt_pi.2 fun l => (e₁ y (in₁ y hy) l).2.1
  have ballV : ball z r ⊆ V := ball_subset_closedBall.trans hzV
  have seg : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, F' i y + t • (F i y - F' i y) ∈ ball z r :=
    fun y hy t ht => (convex_ball z r).add_smul_sub_mem (e₃ y (in₃ y hy)).2 (e₃ y (in₃ y hy)).1 ht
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
    (ParamIntegral.integral_smooth order isOpen_ball Ψ hΨ).1
  let δ : Space N → Space s := fun y => F i y - F' i y
  have smoothδ : ContDiffOn ℝ order δ S := fun y hy =>
    (((sF y hy).sub (sF' y hy)).of_le (by exact_mod_cast Nat.le_succ order)).contDiffWithinAt
  -- the identity on the ball
  have ident : ∀ y ∈ S, g (F i y) - g (F' i y) = B' (H y) (δ y) := by
    intro y hy
    have h1 : ∀ p ∈ ball z r, ContDiffAt ℝ 1 g p := fun p hp =>
      (hg.contDiffAt (hV.mem_nhds (ballV hp))).of_le
        (by exact_mod_cast Nat.le_add_left 1 (order + 1))
    exact sub_eq_integral_fderiv h1 (seg y hy)
  have ev : (fun y => g (F i y) - g (F' i y)) =ᶠ[𝓝 x] fun y => B' (H y) (δ y) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using ident y hy
  -- smoothness of the two compositions
  have cg : ∀ y ∈ S, F i y ∈ V ∧ F' i y ∈ V := fun y hy =>
    ⟨ballV (e₃ y (in₃ y hy)).1, ballV (e₃ y (in₃ y hy)).2⟩
  have gat : ContDiffAt ℝ (order + 1 : ℕ) g (F i x) :=
    (hg.contDiffAt (hV.mem_nhds (cg x hx).1)).of_le (by exact_mod_cast Nat.le_succ (order + 1))
  have gat' : ContDiffAt ℝ (order + 1 : ℕ) g (F' i x) :=
    (hg.contDiffAt (hV.mem_nhds (cg x hx).2)).of_le (by exact_mod_cast Nat.le_succ (order + 1))
  have gF : ContDiffAt ℝ order (fun y => g (F i y)) x :=
    (gat.comp x (sF x hx)).of_le (by exact_mod_cast Nat.le_succ order)
  have gF' : ContDiffAt ℝ order (fun y => g (F' i y)) x :=
    (gat'.comp x (sF' x hx)).of_le (by exact_mod_cast Nat.le_succ order)
  -- bounds for the displacement
  have hρB : 0 < ρ i ^ B := pow_pos hρ B
  have ρB1 : ρ i ^ B ≤ 1 := pow_le_one₀ hρ.le hu.2
  have ρA1 : ρ i ^ A ≤ 1 := pow_le_one₀ hρ.le hu.2
  have boundδ : ∀ m ≤ order, ‖iteratedFDeriv ℝ m δ x‖ ≤ K * ρ i ^ A := by
    intro m hm
    have sδ : ContDiffAt ℝ m δ x :=
      ((sF x hx).sub (sF' x hx)).of_le (by exact_mod_cast hm.trans (Nat.le_succ order))
    exact norm_iteratedFDeriv_pi_le sδ (by positivity) fun l =>
      (e₁ x (in₁ x hx) l).2.2 m (hm.trans (Nat.le_succ order))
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
      ((sF' x hx).add (((sF x hx).sub (sF' x hx)).const_smul t)).of_le kle
    refine (norm_iteratedFDeriv_pi_le sΛ (by positivity) fun l => ?_).trans
      (le_self_pow₀ D1 (by omega))
    have c1 : ContDiffAt ℝ k (fun y => F' i y l) x := (e₁ x (in₁ x hx) l).2.1.of_le kle
    have c2 : ContDiffAt ℝ k (fun y => F i y l - F' i y l) x :=
      ((e₁ x (in₁ x hx) l).1.sub (e₁ x (in₁ x hx) l).2.1).of_le kle
    have eq : (fun y => (F' i y + t • (F i y - F' i y)) l) =
        (fun y => F' i y l) + t • (fun y => F i y l - F' i y l) := by
      funext y
      simp [smul_eq_mul]
    have c3 : ContDiffAt ℝ k (t • fun y => F i y l - F' i y l) x := c2.const_smul t
    rw [eq, iteratedFDeriv_add_apply c1 c3, iteratedFDeriv_const_smul_apply c2]
    have g1 := (e₂ x (in₂ x hx) l).2 k hk
    have d1 := (e₁ x (in₁ x hx) l).2.2 k (hk.trans (Nat.le_succ order))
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
      refine ParamIntegral.norm_iteratedFDeriv_integral_le isOpen_ball hΨm hx fun t ht => ?_
      let Λt : Space N → Space s := fun y => F' i y + t • (F i y - F' i y)
      have hΛ : ContDiffOn ℝ (order + 1 : ℕ) Λt S := fun y hy =>
        ((sF' y hy).add (((sF y hy).sub (sF' y hy)).const_smul t)).contDiffWithinAt
      have maps : MapsTo Λt S V := fun y hy => ballV (seg y hy t ht)
      have fdb := norm_iteratedFDerivWithin_comp_le (g := fderiv ℝ g) (f := Λt) (n := m)
        (N := ((order + 1 : ℕ) : WithTop ℕ∞)) hg' hΛ
        (by exact_mod_cast hm.trans (Nat.le_succ order)) hV.uniqueDiffOn
        isOpen_ball.uniqueDiffOn maps hx (C := C) (D := D)
        (fun k hk => by
          rw [iteratedFDerivWithin_of_isOpen k hV (maps hx)]
          exact hC k (hk.trans (hm.trans (Nat.le_succ order))) _
            (ball_subset_closedBall (seg x hx t ht)))
        (fun k hk1 hk => by
          rw [iteratedFDerivWithin_of_isOpen k isOpen_ball hx]
          exact boundΛ t ht k hk1 (hk.trans hm))
      rw [iteratedFDerivWithin_of_isOpen m isOpen_ball hx] at fdb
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
    (N := (order : WithTop ℕ∞)) smoothH smoothδ isOpen_ball.uniqueDiffOn hx (n := j)
    (by exact_mod_cast hj)
  have e0 : iteratedFDerivWithin ℝ j (fun y => B' (H y) (δ y)) S x =
      iteratedFDeriv ℝ j (fun y => B' (H y) (δ y)) x := iteratedFDerivWithin_of_isOpen j isOpen_ball hx
  have eH : ∀ m, iteratedFDerivWithin ℝ m H S x = iteratedFDeriv ℝ m H x := fun m =>
    iteratedFDerivWithin_of_isOpen m isOpen_ball hx
  have eδ : ∀ m, iteratedFDerivWithin ℝ m δ S x = iteratedFDeriv ℝ m δ x := fun m =>
    iteratedFDerivWithin_of_isOpen m isOpen_ball hx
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

#print axioms leibniz_small_grow'
#print axioms exists_iteratedFDeriv_bound
#print axioms NearOn.uniform
#print axioms GrowOn.uniform
#print axioms NearOn.comp

end Hilbert16.CleanRoom
