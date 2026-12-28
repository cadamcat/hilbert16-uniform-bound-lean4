import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.SideDeriv
import Hilbert16.PackageProofs.RetainedContours.Construction.SideDerivPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The vertical speed of the side barrier -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

/-- Near the side, the derivative of the real barrier is bounded above by a
negative fixed fraction of the owning scale times its rate. The later
terms and the polynomial margin have smaller derivatives.
Source `02-flags.tex:636–697`. -/
theorem barrier_deriv_le_neg_scale_rate (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) {ε : ℝ} (hε2 : 4 * ε * εmin ≤ 1)
    (hεh : εmin ≤ 1 / 2) (hε0 : 0 ≤ ε) (σ : Bool) (j : Fin m) {K : ℝ} (hK2 : 2 ≤ K)
    (hK4 : K ≤ 4) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) (hs0 : 0 ≤ s)
    (hθ : th (D σ j) σ j u s ≤ Real.pi / 2)
    (hcos : Real.cos (th (D σ j) σ j u s) ≤ ε / (2 * P.rate j u)) :
    ∃ d, HasDerivAt (fun t => ((D σ j).barrier j w K (atHeight σ u t)).re) d s
      ∧ d ≤ -(9 / 10) * (Real.exp (P.referenceLog j u) * P.rate j u) := by
  have hr := in_range hR hw hs
  have hmem := mem_det H σ j hR.start_lt hr
  have hslit : lg (D σ j) σ j u s ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have := rl_ge hR hw σ j hs; rw [rl] at this; linarith
  refine ⟨_, barrier_hasDerivAt (D σ j) σ j w K hmem hslit, ?_⟩
  have hown := own_deriv_le hR hC hP hw hwt hε2 hεh σ j hs hs0 hθ hε0 hcos
  have hmar := abs_le.1 (margin_deriv_le hR hC hP hw hwt hεh σ j hK2 hK4 hs)
  have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos j
  set X := Real.exp (P.referenceLog j u) * P.rate j u with hX
  have hX0 : 0 < X := by rw [hX]; exact mul_pos (Real.exp_pos _) (hR.rate_pos' j)
  have hsum : -(X / 300) ≤ w * ∑ i ∈ Finset.univ.filter (j < ·),
      (Complex.exp (lg (D σ j) σ i u s) * dlg (D σ j) σ i u s).re := by
    rw [Finset.mul_sum]
    calc -(X / 300) ≤ ((Finset.univ.filter (j < ·)).card : ℝ) * (-X / (300 * m)) := by
          have hc := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
          rw [Finset.card_univ, Fintype.card_fin] at hc
          have hc' : ((Finset.univ.filter (j < ·)).card : ℝ) ≤ m := by exact_mod_cast hc
          have : -X / (300 * m) ≤ 0 := by
            apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
          calc -(X / 300) = (m : ℝ) * (-X / (300 * m)) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonpos_right hc' this
      _ = ∑ _i ∈ Finset.univ.filter (j < ·), -X / (300 * m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          have := later_deriv_ge hR hC hP hw hwt hε2 hεh hε0 σ (Finset.mem_filter.1 hi).2 hs hs0
            hθ hcos
          rwa [← hX] at this
  linarith

#print axioms barrier_deriv_le_neg_scale_rate

end Hilbert16.PackageProofs.RetainedContours
