import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.TowerCompare
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxDerived
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxSetup
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxValues
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealCapped
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealDependent
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealFree
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Tail
/-!
# Uniform vertical control of the band logarithms

`CGood i`: on every band `j ≤ i`, the vertical restrictions of the band
logarithm of node `i` and of its gaps to later nodes have derivatives of
orders `1..S` bounded polylogarithmically by the corresponding real values,
with constants common to all paths, sufficiently far out on each path.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} (V : ControlledPathVariations X J) (S : ℕ)
variable [FirstZero V]

/-- Vertical gap of two band logarithms. -/
def vgap (q : ℕ) (sign : Bool) (j i l : Fin m) (u : ℝ) : ℝ → ℂ :=
  fun w => vfun V q sign j i u w - vfun V q sign j l u w

structure CGood (i : Fin m) : Prop where
  vjets : ∃ K : ℝ, ∃ P : ℕ, 0 ≤ K ∧ Tail (startOf V) (fun q u => ∀ sign j, j ≤ i →
    VJ S (K * pathLog V q i u * plog P (pathLog V q i u)) (vfun V q sign j i u) (segOf V q j u))
  gaps : ∀ l, i < l → ∃ K : ℝ, ∃ P : ℕ, 0 ≤ K ∧ Tail (startOf V) (fun q u => ∀ sign j, j ≤ i →
    VJ S (K * gapFun V q i l u * plog P (gapFun V q i l u)) (vgap V q sign j i l u) (segOf V q j u))

variable {V S}

theorem vgap_smooth {q : ℕ} (sign : Bool) {j : Fin m} (i l : Fin m) {u : ℝ} (hu : startOf V q < u) :
    VSm (vgap V q sign j i l u) (segOf V q j u) :=
  (vfun_smooth sign i hu).sub (vfun_smooth sign l hu)

/-- Sums of controlled vertical gaps. -/
theorem cgap_add {i e l : Fin m} (hie : i < e)
    (h₁ : ∃ K : ℝ, ∃ P : ℕ, 0 ≤ K ∧ Tail (startOf V) (fun q u => ∀ sign j, j ≤ i →
      VJ S (K * gapFun V q i e u * plog P (gapFun V q i e u)) (vgap V q sign j i e u) (segOf V q j u)))
    (h₂ : ∃ K : ℝ, ∃ P : ℕ, 0 ≤ K ∧ Tail (startOf V) (fun q u => ∀ sign j, j ≤ e →
      VJ S (K * gapFun V q e l u * plog P (gapFun V q e l u)) (vgap V q sign j e l u) (segOf V q j u)))
    (hl₁ : ULarge V (fun q => gapFun V q i e)) (hl₂ : ULarge V (fun q => gapFun V q e l)) :
    ∃ K : ℝ, ∃ P : ℕ, 0 ≤ K ∧ Tail (startOf V) (fun q u => ∀ sign j, j ≤ i →
      VJ S (K * gapFun V q i l u * plog P (gapFun V q i l u)) (vgap V q sign j i l u) (segOf V q j u)) := by
  obtain ⟨K₁, P₁, hK₁, t₁⟩ := h₁
  obtain ⟨K₂, P₂, hK₂, t₂⟩ := h₂
  refine ⟨K₁ + K₂, max P₁ P₂, by positivity, ?_⟩
  refine ((t₁.and t₂).and ((hl₁ 1).and (hl₂ 1))).mono fun q u hu ⟨⟨a₁, a₂⟩, b₁, b₂⟩ sign j hj => ?_
  simp only at b₁ b₂
  have hv := (a₁ sign j hj).add (isOpen_segOf q j u) (a₂ sign j (hj.trans hie.le))
    (vgap_smooth sign i e hu) (vgap_smooth sign e l hu)
  have heq : (fun w => vgap V q sign j i e u w + vgap V q sign j e l u w) = vgap V q sign j i l u := by
    funext w; simp only [vgap]; ring
  rw [heq] at hv
  refine hv.mono ?_
  have hsum : gapFun V q i l u = gapFun V q i e u + gapFun V q e l u := by
    simp only [gapFun]; ring
  rw [hsum]
  have e1 : plog P₁ (gapFun V q i e u) ≤ plog (max P₁ P₂) (gapFun V q i e u + gapFun V q e l u) :=
    (plog_mono_pow b₁ (le_max_left _ _)).trans (plog_mono b₁ (by linarith) _)
  have e2 : plog P₂ (gapFun V q e l u) ≤ plog (max P₁ P₂) (gapFun V q i e u + gapFun V q e l u) :=
    (plog_mono_pow b₂ (le_max_right _ _)).trans (plog_mono b₂ (by linarith) _)
  have := plog_nonneg b₁ P₁
  have := plog_nonneg b₂ P₂
  have hp := plog_nonneg (show 1 ≤ gapFun V q i e u + gapFun V q e l u by linarith) (max P₁ P₂)
  nlinarith [mul_le_mul (mul_le_mul_of_nonneg_left (show gapFun V q i e u ≤
      gapFun V q i e u + gapFun V q e l u by linarith) hK₁) e1 (by positivity) (by positivity),
    mul_le_mul (mul_le_mul_of_nonneg_left (show gapFun V q e l u ≤
      gapFun V q i e u + gapFun V q e l u by linarith) hK₂) e2 (by positivity) (by positivity)]

/-- The gap field from the adjacent gap and the successor. -/
theorem cgaps_of_adjacent {i : Fin m} (h : i.val + 1 < m) (hg : Good V S i)
    (hsucc : CGood V S (succNode i h))
    (hadj : ∃ K : ℝ, ∃ P : ℕ, 0 ≤ K ∧ Tail (startOf V) (fun q u => ∀ sign j, j ≤ i →
      VJ S (K * gapFun V q i (succNode i h) u * plog P (gapFun V q i (succNode i h) u))
        (vgap V q sign j i (succNode i h) u) (segOf V q j u)))
    (hgs : Good V S (succNode i h)) :
    ∀ l, i < l → ∃ K : ℝ, ∃ P : ℕ, 0 ≤ K ∧ Tail (startOf V) (fun q u => ∀ sign j, j ≤ i →
      VJ S (K * gapFun V q i l u * plog P (gapFun V q i l u)) (vgap V q sign j i l u) (segOf V q j u)) := by
  intro l hl
  rcases eq_or_lt_of_le (succNode_le_of_lt h hl) with heq | hlt
  · subst heq; exact hadj
  · exact cgap_add (succNode_lt i h) hadj (hsucc.gaps l hlt) (hg.gap_large _ (succNode_lt i h))
      (hgs.gap_large l hlt)

/-- Uniform smallness of `plog P f / f` for large `f`. -/
theorem eventually_plog_div_le (C : ℝ) (P : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x, x₀ ≤ x → C * plog P x ≤ ε * x := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (eventually_mul_plog_le_sq (C / ε) P)
  refine ⟨max x₀ 1, fun x hx => ?_⟩
  have h := hx₀ x ((le_max_left _ _).trans hx)
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have : C / ε * plog P x ≤ x := by
    have := h; rw [sq] at this
    have hx0 : 0 < x := by linarith
    nlinarith [mul_pos hx0 hx0]
  rw [div_mul_eq_mul_div, div_le_iff₀ hε] at this
  linarith

/-- Segment points are controlled by the rate of any later node. -/
theorem abs_le_of_seg {q : ℕ} {j i : Fin m} {u w : ℝ} (hw : w ∈ segOf V q j u)
    (hji : deriv (pathLog V q i) u ≤ deriv (pathLog V q j) u) (hi : 0 < deriv (pathLog V q i) u) :
    |w| ≤ V.width / deriv (pathLog V q i) u := by
  have h1 : |w| < segR V q j u := abs_lt.2 ⟨hw.1, hw.2⟩
  have hW : 0 ≤ V.width := by have := V.width_large; linarith
  refine h1.le.trans ?_
  unfold segR
  exact div_le_div_of_nonneg_left hW hi hji

theorem close_arith {K f Λ W ε w pl : ℝ} (hK : 0 ≤ K) (hf : 1 ≤ f) (hpl : 1 ≤ pl)
    (hΛ : f / 2 ≤ Λ) (hW : 0 ≤ W) (hw : |w| ≤ W / Λ)
    (hkey : (4 * (W + 1) ^ 2 * K + 1) * pl ≤ ε * f) (hε : 0 ≤ ε) :
    K * f * pl * w ^ 2 ≤ ε ∧ K * f * pl * |w| ≤ ε * Λ := by
  have hΛ0 : 0 < Λ := by linarith
  have hf0 : 0 < f := by linarith
  have h1 : |w| * Λ ≤ W := by rwa [le_div_iff₀ hΛ0] at hw
  have h2 : |w| * f ≤ 2 * W := by nlinarith [abs_nonneg w]
  have h3 : (|w| * f) ^ 2 ≤ (2 * W) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hk1 : 4 * W ^ 2 * K * pl ≤ ε * f := by
    have : 4 * W ^ 2 * K ≤ 4 * (W + 1) ^ 2 * K + 1 := by nlinarith
    nlinarith
  have hk2 : 4 * W * K * pl ≤ ε * f := by
    have : 4 * W * K ≤ 4 * (W + 1) ^ 2 * K + 1 := by nlinarith
    nlinarith
  have hKpl : 0 ≤ K * pl := by positivity
  constructor
  · have e1 : K * f * pl * w ^ 2 * f = K * pl * (|w| * f) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    have e2 : K * pl * (|w| * f) ^ 2 ≤ K * pl * (2 * W) ^ 2 := mul_le_mul_of_nonneg_left h3 hKpl
    have e3 : K * f * pl * w ^ 2 * f ≤ ε * f := by nlinarith
    exact le_of_mul_le_mul_right e3 hf0
  · have e1 : K * f * pl * |w| * Λ ≤ K * f * pl * W := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ K * f * pl by positivity)
      linarith [show K * f * pl * (|w| * Λ) = K * f * pl * |w| * Λ by ring]
    have e2 : K * f * pl * W ≤ ε * Λ * Λ := by
      have a1 : K * f * pl * W * 4 = (4 * W * K * pl) * f := by ring
      have a2 : (4 * W * K * pl) * f ≤ ε * f * f := mul_le_mul_of_nonneg_right hk2 hf0.le
      have a3 : f * f ≤ (2 * Λ) * (2 * Λ) := mul_le_mul (by linarith) (by linarith) hf0.le (by linarith)
      have a4 : ε * f * f ≤ ε * ((2 * Λ) * (2 * Λ)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a3 hε
      nlinarith
    exact le_of_mul_le_mul_right (by linarith) hΛ0

/-- Closeness of a band logarithm to the real data on its segments. -/
theorem cgood_close (hall : ∀ i, Good V S i) {i : Fin m} (hJ : 1 ≤ J) (hS : 2 ≤ S)
    (hc : CGood V S i) {ε : ℝ} (hε : 0 < ε) :
    Tail (startOf V) (fun q u => ∀ sign j, j ≤ i → ∀ w ∈ segOf V q j u,
      |(vfun V q sign j i u w).re - pathLog V q i u| ≤ ε ∧
      |(vfun V q sign j i u w).im - w * deriv (pathLog V q i) u| ≤ ε ∧
      ‖deriv (vfun V q sign j i u) w - Complex.I * deriv (pathLog V q i) u‖ ≤
        ε * deriv (pathLog V q i) u) := by
  obtain ⟨K, P, hK, ht⟩ := hc.vjets
  have hW : 4 ≤ V.width := V.width_large
  obtain ⟨x₀, hx₀⟩ := eventually_plog_div_le (4 * (V.width + 1) ^ 2 * K + 1) P hε
  have hbig : Tail (startOf V) (fun q u => max x₀ 1 ≤ pathLog V q i u) := by
    refine ((hall i).exp_le.and (Tail.start_ge (tendsto_startOf V) (max x₀ 1))).mono
      fun q u _ ⟨h1, h2⟩ => ?_
    have := Real.add_one_le_exp u; linarith
  have hrates0 : ∀ j : Fin m, Tail (startOf V) (fun q u => j ≤ i →
      deriv (pathLog V q i) u ≤ deriv (pathLog V q j) u ∧ 0 < deriv (pathLog V q j) u) := by
    intro j
    by_cases hj : j ≤ i
    · exact ((rate_le_of_le hj (hall j)).and (rate_pos (hall j))).mono fun _ _ _ h _ => h
    · exact Tail.of_forall fun _ _ _ h => absurd h hj
  have hrates := Tail.all hrates0
  refine (((ht.and hbig).and hrates).and (hall i).growth).mono
    fun q u hu ⟨⟨⟨hv, hb⟩, hr⟩, hgr⟩ sign j hj w hw => ?_
  simp only at hgr
  obtain ⟨hji, hjpos⟩ := hr j hj
  have hipos : 0 < deriv (pathLog V q i) u := (hr i le_rfl).2
  have hf1 : 1 ≤ pathLog V q i u := (le_max_right _ _).trans hb
  have hpl := one_le_plog hf1 P
  have hwle := abs_le_of_seg hw hji hipos
  have hTC := taylor_consequences hS (vfun_smooth sign i hu) (hv sign j hj)
    (vfun_zero hu hjpos i) (vfun_deriv_zero hJ hu hjpos i) hw
  have hkey := hx₀ (pathLog V q i u) ((le_max_left _ _).trans hb)
  obtain ⟨hA, hB⟩ := close_arith hK hf1 hpl hgr (by linarith) hwle hkey hε.le
  exact ⟨hTC.1.trans hA, hTC.2.1.trans hA, hTC.2.2.trans hB⟩

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
