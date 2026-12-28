import Hilbert16.CleanRoom.Tools.SinglePartJet
import Hilbert16.CleanRoom.Tools.StrictCurveComposition
/-! # The higher-partition remainder for bounded outer derivatives -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Function
open scoped Topology ContDiff

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A higher-order partition term of the normalized composite of a
strict width tends to zero when its inner derivatives at those lower
orders are bounded at the width scale. -/
theorem bounded_partition_vanishes (f : A → ℝ) (g : ℕ → ℝ → A) (σ : ℕ → ℝ)
    (j : ℕ) (part : OrderedFinpartition j) (many : 1 < part.length)
    (pos : ∀ a, 0 < σ a) (decay : Tendsto σ atTop (𝓝 0))
    {K : ℝ} (hK : 0 < K) (width : ∀ᶠ a in atTop, ‖iteratedFDeriv ℝ part.length f (g a 0)‖ ≤ K)
    (limits : ℕ → A)
    (inner : ∀ q, 0 < q → q < j → Tendsto (fun a => (σ a)⁻¹ • iteratedDeriv q (g a) 0)
      atTop (𝓝 (limits q))) :
    Tendsto (fun a => iteratedFDeriv ℝ part.length f (g a 0)
      (fun i => iteratedDeriv (part.partSize i) (g a) 0) / σ a) atTop (𝓝 0) := by
  let normalized (a : ℕ) (i : Fin part.length) := (σ a)⁻¹ • iteratedDeriv (part.partSize i) (g a) 0
  let bound (a : ℕ) := σ a ^ (part.length-1) * K *
    ∏ i, ‖normalized a i‖
  have each (i : Fin part.length) := (inner _ (part.partSize_pos i) (part.partSize_lt_of_one_lt many i)).norm
  have prod : Tendsto (fun a => ∏ i, ‖normalized a i‖) atTop (𝓝 (∏ i, ‖limits (part.partSize i)‖)) :=
    tendsto_finsetProd _ fun i _ => each i
  have hpow : Tendsto (fun a => σ a ^ (part.length-1)) atTop (𝓝 0) := by
    simpa [zero_pow (show part.length-1 ≠ 0 by omega)] using decay.pow (part.length-1)
  have lim : Tendsto bound atTop (𝓝 0) := by
    simpa only [bound,norm_zero,zero_mul] using (hpow.mul_const K).mul prod
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [width] with a hw
  let D := iteratedFDeriv ℝ part.length f (g a 0)
  have read (i : Fin part.length) : iteratedDeriv (part.partSize i) (g a) 0 = σ a • normalized a i := by
    simp [normalized,smul_smul,(pos a).ne']
  have expand : D (fun i => iteratedDeriv (part.partSize i) (g a) 0) = σ a ^ part.length * D (normalized a) := by
    rw [show (fun i => iteratedDeriv (part.partSize i) (g a) 0) = fun i => σ a • normalized a i from funext read,
      D.map_smul_univ]
    simp [smul_eq_mul]
  change ‖D _ / σ a‖ ≤ bound a
  rw [expand]
  -- Cancel one positive width before using the multilinear norm estimate.
  have algebra : σ a ^ part.length * D (normalized a) / σ a =
      σ a ^ (part.length-1) * D (normalized a) := by
    have powEq : σ a ^ part.length = σ a ^ (part.length-1) * σ a := by
      rw [← pow_succ,show part.length-1+1 = part.length by omega]
    rw [powEq]
    field_simp [(pos a).ne']
  rw [algebra,norm_mul,Real.norm_of_nonneg (pow_nonneg (pos a).le _)]
  have op := (D.le_opNorm (normalized a)).trans (mul_le_mul_of_nonneg_right hw (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  simpa only [bound,mul_assoc] using mul_le_mul_of_nonneg_left op (pow_nonneg (pos a).le (part.length-1))

#print axioms bounded_partition_vanishes

end Hilbert16.CleanRoom
