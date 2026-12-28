import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationCorrectionDegrees
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationCoefficients
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationJets
import Hilbert16.ImplicitRoots.RealJetBridge
/-!
# Jets of the interpolant at its anchor

On the real line the interpolant is a real function. Its jets at the anchor
are computed from the triangular basis jets: the initial formula matches every
prescribed jet through the matched order, and the two corrections do not change
the jets through the preserved order.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Complex Set Filter Metric
open scoped Topology Real Nat
open Hilbert16.Blueprint

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

/-- The centered real interpolant component. -/
def iCentered (D : OrdinaryInterpolationDatum Q) (c c₀ : ℝ) (coeff : ℕ → Space n)
    (ev od : Space n) (j : Fin n) (w : ℝ) : ℝ :=
  b j + bumpR c₀ w * (D.jet 0 j - b j) +
    (∑ a ∈ Finset.range (Q.matchOrder + 1), if a = 0 then 0 else coeff a j * basisR c c₀ a w) +
    ev j * basisR c c₀ (interpolationEven Q.lowerOrder) w +
    od j * basisR c c₀ (interpolationOdd Q.lowerOrder) w

theorem iRef_eq_centered (D : OrdinaryInterpolationDatum Q) (c c₀ : ℝ) (coeff : ℕ → Space n)
    (ev od : Space n) (j : Fin n) :
    (fun t => iRef D c c₀ coeff ev od t j) =
      fun t => iCentered D c c₀ coeff ev od j (t - D.anchor) := rfl

theorem iCentered_contDiff (D : OrdinaryInterpolationDatum Q) (c c₀ : ℝ) (coeff : ℕ → Space n)
    (ev od : Space n) (j : Fin n) : ContDiff ℝ ⊤ (iCentered D c c₀ coeff ev od j) := by
  unfold iCentered
  refine (((contDiff_const.add ((bumpR_contDiff c₀).mul contDiff_const)).add ?_).add
    (contDiff_const.mul (basisR_contDiff c c₀ _))).add (contDiff_const.mul (basisR_contDiff c c₀ _))
  refine ContDiff.sum fun a _ => ?_
  split_ifs
  · exact contDiff_const
  · exact contDiff_const.mul (basisR_contDiff c c₀ a)

theorem iteratedDeriv_iCentered (D : OrdinaryInterpolationDatum Q) (c c₀ : ℝ)
    (coeff : ℕ → Space n) (ev od : Space n) (j : Fin n) {k : ℕ} (hk : k ≠ 0) (w : ℝ) :
    iteratedDeriv k (iCentered D c c₀ coeff ev od j) w =
      iteratedDeriv k (bumpR c₀) w * (D.jet 0 j - b j) +
      (∑ a ∈ Finset.range (Q.matchOrder + 1),
        if a = 0 then 0 else coeff a j * iteratedDeriv k (basisR c c₀ a) w) +
      ev j * iteratedDeriv k (basisR c c₀ (interpolationEven Q.lowerOrder)) w +
      od j * iteratedDeriv k (basisR c c₀ (interpolationOdd Q.lowerOrder)) w := by
  have hs : ∀ a ∈ Finset.range (Q.matchOrder + 1), ContDiffAt ℝ k
      (fun w => if a = 0 then (0 : ℝ) else coeff a j * basisR c c₀ a w) w := by
    intro a _
    split_ifs
    · exact contDiffAt_const
    · exact (contDiff_const.mul (basisR_contDiff c c₀ a)).contDiffAt.of_le le_top
  set T2 : ℝ → ℝ := fun w => bumpR c₀ w * (D.jet 0 j - b j)
  set T3 : ℝ → ℝ := fun w => ∑ a ∈ Finset.range (Q.matchOrder + 1),
    if a = 0 then 0 else coeff a j * basisR c c₀ a w
  set T4 : ℝ → ℝ := fun w => ev j * basisR c c₀ (interpolationEven Q.lowerOrder) w
  set T5 : ℝ → ℝ := fun w => od j * basisR c c₀ (interpolationOdd Q.lowerOrder) w
  have c2 : ContDiffAt ℝ k T2 w :=
    ((bumpR_contDiff c₀).mul contDiff_const).contDiffAt.of_le le_top
  have c3 : ContDiffAt ℝ k T3 w := ContDiffAt.sum hs
  have c4 : ContDiffAt ℝ k T4 w :=
    (contDiff_const.mul (basisR_contDiff c c₀ _)).contDiffAt.of_le le_top
  have c5 : ContDiffAt ℝ k T5 w :=
    (contDiff_const.mul (basisR_contDiff c c₀ _)).contDiffAt.of_le le_top
  have hfun : iCentered D c c₀ coeff ev od j = fun w => b j + (((T2 w + T3 w) + T4 w) + T5 w) := by
    funext w; simp only [iCentered, T2, T3, T4, T5]; ring
  rw [hfun, iteratedDeriv_const_add (Nat.pos_of_ne_zero hk)]
  have e1 : (fun w => ((T2 w + T3 w) + T4 w) + T5 w) = ((T2 + T3) + T4) + T5 := rfl
  rw [e1, iteratedDeriv_add (f := T2 + T3 + T4) (g := T5) ((c2.add c3).add c4) c5,
    iteratedDeriv_add (f := T2 + T3) (g := T4) (c2.add c3) c4,
    iteratedDeriv_add (f := T2) (g := T3) c2 c3]
  have d2 : iteratedDeriv k T2 w = iteratedDeriv k (bumpR c₀) w * (D.jet 0 j - b j) := by
    simp only [T2]; rw [iteratedDeriv_mul_const_field]
  have d3 : iteratedDeriv k T3 w = ∑ a ∈ Finset.range (Q.matchOrder + 1),
      if a = 0 then 0 else coeff a j * iteratedDeriv k (basisR c c₀ a) w := by
    simp only [T3]
    rw [iteratedDeriv_fun_sum hs]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a = 0
    · simp [ha, iteratedDeriv_const]
    · simp only [ha, if_false]; rw [iteratedDeriv_const_mul_field]
  have d4 : iteratedDeriv k T4 w =
      ev j * iteratedDeriv k (basisR c c₀ (interpolationEven Q.lowerOrder)) w := by
    simp only [T4]; rw [iteratedDeriv_const_mul_field]
  have d5 : iteratedDeriv k T5 w =
      od j * iteratedDeriv k (basisR c c₀ (interpolationOdd Q.lowerOrder)) w := by
    simp only [T5]; rw [iteratedDeriv_const_mul_field]
  rw [d2, d3, d4, d5]

theorem interpolationEven_ne_zero (r : ℕ) : interpolationEven r ≠ 0 := by
  have := (interpolation_correction_degrees r).1; omega

theorem interpolationOdd_ne_zero (r : ℕ) : interpolationOdd r ≠ 0 := by
  have := (interpolation_correction_degrees r).2.2.1; omega

theorem iCentered_zero (D : OrdinaryInterpolationDatum Q) (c c₀ : ℝ) (coeff : ℕ → Space n)
    (ev od : Space n) (j : Fin n) : iCentered D c c₀ coeff ev od j 0 = D.jet 0 j := by
  simp only [iCentered, bumpR_zero, basisR_zero c c₀ (interpolationEven_ne_zero _),
    basisR_zero c c₀ (interpolationOdd_ne_zero _)]
  rw [Finset.sum_eq_zero fun a _ => by
    by_cases ha : a = 0
    · simp [ha]
    · simp [ha, basisR_zero c c₀ ha]]
  ring

/-- Jets of the real interpolant at its anchor. Through the matched order the initial formula
matches the prescribed jets; correction degrees above `k` do not contribute. -/
theorem iteratedDeriv_iRef_anchor (D : OrdinaryInterpolationDatum Q) {c : ℝ} (hc : 0 < c)
    (c₀ : ℝ) (ev od : Space n) (j : Fin n) {k : ℕ} (hkm : k ≤ Q.matchOrder)
    (hke : k < interpolationEven Q.lowerOrder ∨ ev = 0)
    (hko : k < interpolationOdd Q.lowerOrder ∨ od = 0) :
    iteratedDeriv k (fun t => iRef D c c₀ (jetCoeff c c₀ D.jet (D.jet 0 - b)) ev od t j)
      D.anchor = D.jet k j := by
  rw [iRef_eq_centered, iteratedDeriv_comp_sub_const]
  simp only [sub_self]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0; rw [iteratedDeriv_zero, iCentered_zero]
  have hk : k ≠ 0 := by omega
  rw [iteratedDeriv_iCentered D c c₀ _ ev od j hk]
  have hev : ev j * iteratedDeriv k (basisR c c₀ (interpolationEven Q.lowerOrder)) 0 = 0 := by
    rcases hke with h | h
    · rw [(iteratedDeriv_basisR_zero c c₀ _).1 k h, mul_zero]
    · simp [h]
  have hod : od j * iteratedDeriv k (basisR c c₀ (interpolationOdd Q.lowerOrder)) 0 = 0 := by
    rcases hko with h | h
    · rw [(iteratedDeriv_basisR_zero c c₀ _).1 k h, mul_zero]
    · simp [h]
  rw [hev, hod, add_zero, add_zero]
  have hspec := congrFun (jetCoeff_spec hc c₀ D.jet (D.jet 0 - b) hk hkm) j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hspec
  rw [← hspec, Pi.sub_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a = 0
  · simp [ha, jetCoeff_zero]
  · simp [ha, mul_comm]

/-- Complex derivatives at the anchor are the real jets. -/
theorem iteratedDeriv_iFun_anchor (D : OrdinaryInterpolationDatum Q) {c c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc : c₀ ≤ c) (coeff : ℕ → Space n) (ev od : Space n) (j : Fin n) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun z => iFun D c c₀ coeff ev od z j) (t : ℂ) =
      ((iteratedDeriv k (fun t => iRef D c c₀ coeff ev od t j) t : ℝ) : ℂ) := by
  have h1 := realJet_restrict (poleFree_open c) (iFun_analyticOnNhd D hc₀ hc coeff ev od j) k
    (x := t) (by show c * |(t : ℂ).im| < π / 2; simp [Real.pi_pos])
  have h2 := congrFun (realJet_ofReal k (fun t => iRef D c c₀ coeff ev od t j)) t
  rw [← h1, ← h2]
  congr 1
  funext s
  rw [iFun_ofReal]

end Hilbert16.ImplicitRoots
