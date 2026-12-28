import Hilbert16.CleanRoom.Tools.NormalizedCurveComparison
import Hilbert16.CleanRoom.Tools.NormalizedCurveJets
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
/-! # The finite jet of a curve with one leading transverse direction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Function
open scoped Topology ContDiff

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

set_option maxHeartbeats 6000000 in
/-- The normalized directional scalar jet determines the actual
composition along a curve whose other derivative components are
power small. Only the finite scalar jet is prescribed on the
physical direction; the remaining ambient derivatives need bounds. -/
theorem normalized_directional_composite (G : A → ℝ) (g : ℕ → ℝ → A)
    (h : ℕ → ℝ → ℝ) (v : A) (σ : ℕ → ℝ) (p order accuracy : ℕ)
    (depth : order ≤ p) (large : p < accuracy)
    (pos : ∀ a, 0 < σ a) (decay : Tendsto σ atTop (𝓝 0))
    (base : ∀ a, h a 0 = 0)
    (gAn : ∀ a, AnalyticAt ℝ (g a) 0) (hAn : ∀ a, AnalyticAt ℝ (h a) 0)
    (GAn : ∀ a, AnalyticAt ℝ G (g a 0))
    (γ : ℕ → ℝ) (c K : ℝ) (hK : 0 < K)
    (direction : ∀ q ≤ order, Tendsto (fun a =>
      iteratedFDeriv ℝ q G (g a 0) (fun _ => v) / σ a ^ (p-q)) atTop (𝓝 (γ q)))
    (outer : ∀ᶠ a in atTop, ∀ q ≤ order, ‖iteratedFDeriv ℝ q G (g a 0)‖ ≤ K)
    (inner : ∀ q, 0 < q → q ≤ order → Tendsto (fun a => iteratedDeriv q (h a) 0 / σ a)
      atTop (𝓝 (if q=1 then c else 0)))
    (other : ∀ᶠ a in atTop, ∀ q, 0 < q → q ≤ order →
      ‖iteratedDeriv q (g a) 0 - iteratedDeriv q (h a) 0 • v‖ ≤ K * σ a ^ accuracy) :
    ∀ q ≤ order, Tendsto (fun a => iteratedDeriv q (G ∘ g a) 0 / σ a ^ p)
      atTop (𝓝 (γ q * c ^ q)) := by
  let L : ℝ →L[ℝ] A := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let f (a : ℕ) (u : ℝ) := G (g a 0 + u • v)
  let d (a : ℕ) (τ : ℝ) := g a 0 + h a τ • v
  have dBase (a : ℕ) : d a 0 = g a 0 := by simp [d,base]
  have lineAn (a : ℕ) : AnalyticAt ℝ (fun τ : ℝ => g a 0 + τ • v) 0 := by
    change AnalyticAt ℝ (fun τ : ℝ => g a 0 + L τ) 0
    exact analyticAt_const.add (L.analyticAt _)
  have fAn (a : ℕ) : AnalyticAt ℝ (f a) (h a 0) := by
    rw [base]
    have an : AnalyticAt ℝ G ((fun τ : ℝ => g a 0+τ • v) 0) := by simpa using GAn a
    change AnalyticAt ℝ (G ∘ (fun τ : ℝ => g a 0 + τ • v)) 0
    exact AnalyticAt.comp (g := G) (f := fun τ : ℝ => g a 0 + τ • v) (x := 0) an (lineAn a)
  have dAn (a : ℕ) : AnalyticAt ℝ (d a) 0 := by
    change AnalyticAt ℝ (fun τ : ℝ => g a 0 + L (h a τ)) 0
    exact analyticAt_const.add ((L.analyticAt _).comp (hAn a))
  have read (a q : ℕ) (hq : 0 < q) :
      iteratedDeriv q (d a) 0 = iteratedDeriv q (h a) 0 • v := by
    change iteratedDeriv q (fun τ : ℝ => g a 0 + (L ∘ h a) τ) 0 = _
    rw [iteratedDeriv_const_add hq,iteratedDeriv_linear_postcomp (h a) L q (hAn a).contDiffAt]
    rfl
  have lineJet (a q : ℕ) : iteratedDeriv q (f a) (h a 0) =
      iteratedFDeriv ℝ q G (g a 0) (fun _ => v) := by
    rw [base]
    exact iteratedDeriv_directional G (g a 0) v q (GAn a).contDiffAt
  have innerBound (q : ℕ) (hq : 0 < q) (le : q ≤ order) :
      ∀ᶠ a in atTop, ‖iteratedDeriv q (g a) 0‖ ≤ 1 ∧ ‖iteratedDeriv q (d a) 0‖ ≤ 1 := by
    have hzero : Tendsto (fun a => iteratedDeriv q (h a) 0) atTop (𝓝 0) := by
      have lim := (inner q hq le).mul decay
      rw [mul_zero] at lim
      refine lim.congr fun a => ?_
      exact div_mul_cancel₀ _ (pos a).ne'
    have dzero : Tendsto (fun a => iteratedDeriv q (d a) 0) atTop (𝓝 0) := by
      have lim := hzero.smul_const v
      rw [zero_smul] at lim
      exact lim.congr fun a => (read a q hq).symm
    have small : Tendsto (fun a => iteratedDeriv q (g a) 0 - iteratedDeriv q (d a) 0) atTop (𝓝 0) := by
      have lim : Tendsto (fun a => K * σ a ^ accuracy) atTop (𝓝 0) := by
        simpa only [zero_pow (show accuracy ≠ 0 by omega),mul_zero] using (decay.pow accuracy).const_mul K
      refine squeeze_zero_norm' ?_ lim
      filter_upwards [other] with a ha
      rw [read a q hq]
      exact ha q hq le
    have gzero := small.add dzero
    rw [zero_add] at gzero
    have gz : Tendsto (fun a => iteratedDeriv q (g a) 0) atTop (𝓝 0) :=
      gzero.congr fun _ => sub_add_cancel _ _
    have near : ‖(0:A)‖ < (1:ℝ) := by simp
    filter_upwards [gz.norm.eventually (gt_mem_nhds near),dzero.norm.eventually (gt_mem_nhds near)]
      with a hg hd
    exact ⟨le_of_lt (by simpa using hg),le_of_lt (by simpa using hd)⟩
  let K' := max 1 K
  have hK' : 0 < K' := one_pos.trans_le (le_max_left _ _)
  have innerAll : ∀ᶠ a in atTop, ∀ j, 0 < j → j ≤ order →
      ‖iteratedDeriv j (g a) 0‖ ≤ K' ∧ ‖iteratedDeriv j (d a) 0‖ ≤ K' ∧
        ‖iteratedDeriv j (g a) 0-iteratedDeriv j (d a) 0‖ ≤ K' * σ a ^ accuracy := by
    have finite : ∀ᶠ a in atTop, ∀ j : Fin (order+1), 0 < j.val →
        ‖iteratedDeriv j.val (g a) 0‖ ≤ 1 ∧ ‖iteratedDeriv j.val (d a) 0‖ ≤ 1 :=
      Filter.eventually_all.mpr (fun j : Fin (order+1) => by
      by_cases hj : 0 < j.val
      · exact (innerBound j.val hj (by omega)).mono fun a h _ => h
      · exact Eventually.of_forall fun _ h => (hj h).elim)
    filter_upwards [finite,other] with a hx hy j hj le
    obtain ⟨b₁,b₂⟩ := hx ⟨j,by omega⟩ hj
    refine ⟨b₁.trans (le_max_left _ _),b₂.trans (le_max_left _ _),?_⟩
    rw [read a j hj]
    exact (hy j hj le).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (pos a).le _))
  intro q hq
  have pure := normalized_iteratedDeriv_comp f h σ p q (hq.trans depth) pos
    (fun a => (fAn a).contDiffAt) (fun a => (hAn a).contDiffAt) γ c
    (fun j hj => (direction j (hj.trans hq)).congr fun a => by rw [lineJet])
    (fun j hj le => inner j hj (le.trans hq))
  have compare := normalized_composite_comparison G g d σ q p accuracy large pos decay
    (fun a => (dBase a).symm) (fun a => (GAn a).contDiffAt) (fun a => (gAn a).contDiffAt)
    (fun a => (dAn a).contDiffAt) K' hK'
    (outer.mono fun a h j hj => (h j (hj.trans hq)).trans (le_max_right _ _))
    (innerAll.mono fun a h j hj le => h j hj (le.trans hq))
  have total := compare.add pure
  rw [zero_add] at total
  refine total.congr fun a => ?_
  have eq : G ∘ d a = f a ∘ h a := rfl
  change (iteratedDeriv q (G ∘ g a) 0 - iteratedDeriv q (G ∘ d a) 0) / σ a ^ p +
    iteratedDeriv q (f a ∘ h a) 0 / σ a ^ p = _
  rw [eq,← add_div,sub_add_cancel]

#print axioms normalized_directional_composite

end Hilbert16.CleanRoom
