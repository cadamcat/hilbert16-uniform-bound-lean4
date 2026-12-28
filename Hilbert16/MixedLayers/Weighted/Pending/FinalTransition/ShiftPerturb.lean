import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.Scalar
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.SameStage
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Shifted monomials on small balls -/

noncomputable section
namespace Hilbert16.MixedLayers.FinalTransitionProof
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A bound on a shifted exponential at a fringe point, with its ordinary factor removed. -/
theorem shift_at_fringe {E : FlagChartExtension D} {W : PacketRequest m n k b}
    (P : FlagPresentation E) (T : PacketTest F n b W) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (T.geometry.room sign j).fringe)
    (hscale : ∀ l, flagScales E (T.input z) l =
      (T.geometry.determination sign j).scale l z)
    (hpos : ∀ l, j ≤ l → 0 ≤ ((T.geometry.determination sign j).scale l z).re)
    (s : Fin P.count) :
    ‖flagShiftFrom E (j.val + 1) (P.exponent s) (T.input z)‖ ≤
      Real.exp (((∑ s', ∑ l, |P.exponent s' l|) / T.geometry.sideWeight) *
        ((T.geometry.determination sign j).scale j z).re) := by
  let Q : FlagPresentation E := { P with
    factor := fun _ _ => 1
    factor_analytic := fun _ => analyticOnNhd_const }
  have h := sameStage_shifted_le Q T sign j z hz T.geometry.sideWeight 1
    T.geometry.sideWeight_positive le_rfl (by norm_num) hpos hscale
    (fun _ => by simp [Q]) s
  simpa [Q, FlagPresentation.shifted] using h

/-- A uniformly small change in retained scales has a fixed multiplicative cost on shifted bases. -/
theorem shift_perturb {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (s : Fin P.count) (x y : ComplexSpace (n + k)) (mass rho : ℝ)
    (hmass : ∑ l, |P.exponent s l| ≤ mass) (hrho : 0 ≤ rho)
    (hmove : ∀ l : Fin m, j ≤ l.val → ‖flagScales E y l - flagScales E x l‖ ≤ rho) :
    ‖flagShiftFrom E j (P.exponent s) y‖ ≤
      ‖flagShiftFrom E j (P.exponent s) x‖ * Real.exp (mass * rho) := by
  let v : Fin m → ℝ := fun l => if j ≤ l.val then P.exponent s l else 0
  have hv : ∑ l, |v l| ≤ mass := by
    refine (Finset.sum_le_sum fun l _ => ?_).trans hmass
    dsimp [v]
    split_ifs <;> simp
  have hp := real_perturb j mass rho v
    (flagScales E x) (flagScales E y) hv hrho
    (fun l hl => by simp [v, not_le.mpr hl]) hmove
  have hs : (∑ l, v l * ((flagScales E y l).re - (flagScales E x l).re)) =
      (∑ l, if j ≤ l.val then P.exponent s l * (flagScales E y l).re else 0) -
      (∑ l, if j ≤ l.val then P.exponent s l * (flagScales E x l).re else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    dsimp [v]
    split_ifs <;> ring
  rw [hs] at hp
  rw [sameStage_shift_norm, sameStage_shift_norm, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [(abs_le.mp hp).1]

end Hilbert16.MixedLayers.FinalTransitionProof
