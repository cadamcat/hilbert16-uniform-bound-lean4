import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ScheduledFringePhase
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.RealAnchors
/-! # Vertical variation of a retained logarithm

Integrate the vertical real speed on each band, starting at
height zero or at the preceding good contour.
Source: `02-flags.tex:355–360,389–404`, `03-separation.tex:959–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {j l : Fin m} {u a v : ℝ}

def verticalReal (G : AngularGeometry P) (s : Bool) (j l : Fin m) (u v : ℝ) :=
  ((G.determination s j).logarithm l (atHeight s u v)).re

private theorem verticalReal_deriv (mem : atHeight s u v ∈ (G.room s j).domain) (l : Fin m) :
    HasDerivAt (verticalReal G s j l u)
      (lateralSign s * fderiv ℝ (fun w => ((G.determination s j).logarithm l w).re)
        (atHeight s u v) Complex.I) v := by
  let g : ℂ → ℝ := fun w => ((G.determination s j).logarithm l w).re
  have smooth := ((G.determination s j).logarithm_smooth l).contDiffAt
    ((G.determination s j).domain_open.mem_nhds (G.domain_inside s j mem))
  have dg : DifferentiableAt ℝ g (atHeight s u v) :=
    Complex.reCLM.differentiableAt.comp _ (smooth.differentiableAt (by simp))
  have ofReal : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 v := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := v))
  have along : HasDerivAt (fun t => atHeight s u t) ((lateralSign s : ℂ) * Complex.I) v := by
    simpa [atHeight, mul_comm, mul_left_comm, mul_assoc] using
      (ofReal.mul_const ((lateralSign s : ℂ) * Complex.I)).const_add (u : ℂ)
  have deriv := dg.hasFDerivAt.comp_hasDerivAt v along
  change HasDerivAt (fun t => ((G.determination s j).logarithm l (atHeight s u t)).re) _ v
  cases s <;> simpa [lateralSign, g, map_neg, Function.comp_def] using! deriv

theorem verticalReal_increment (later : j ≤ l) (accurate : G.error.value u ≤ 1)
    (start : atHeight s u a ∈ (G.room s j).domain)
    (stop : atHeight s u v ∈ (G.room s j).domain) (order : a ≤ v) :
    |verticalReal G s j l u v - verticalReal G s j l u a| ≤ P.rate l u * (v - a) := by
  obtain ⟨past, low, _⟩ := (atHeight_mem_band_iff _ _ _).mp start
  have high := ((atHeight_mem_band_iff _ _ _).mp stop).2.2
  have mem (t : ℝ) (ht : t ∈ Icc a v) :=
    (atHeight_mem_band_iff (G.room s j) u t).mpr ⟨past, low.trans_le ht.1, ht.2.trans_lt high⟩
  let f' (t : ℝ) := lateralSign s * fderiv ℝ (fun w => ((G.determination s j).logarithm l w).re)
    (atHeight s u t) Complex.I
  have pos := G.rates_positive s l u (by rwa [G.common_start, ← G.common_start s j])
  have speed (t : ℝ) (ht : t ∈ Icc a v) : ‖f' t‖ ≤ P.rate l u := by
    have bd := G.vertical_real_speed s j l _ later (mem t ht)
    rw [atHeight_re] at bd
    have sign : |lateralSign s| = 1 := by cases s <;> simp [lateralSign]
    unfold f'
    rw [Real.norm_eq_abs, abs_mul, sign, one_mul]
    exact bd.trans (mul_le_of_le_one_left pos.le accurate)
  have le := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := verticalReal G s j l u) (f' := f')
    (fun t ht => (verticalReal_deriv (mem t ht) l).hasDerivWithinAt)
    speed (convex_Icc a v) (left_mem_Icc.mpr order) (right_mem_Icc.mpr order)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr order)] using le

#print axioms verticalReal_increment

end Hilbert16.CleanRoom.Route
