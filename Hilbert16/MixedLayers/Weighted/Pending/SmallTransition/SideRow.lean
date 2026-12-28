import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.SmallCentralPassage.Expansion
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
/-!
# The side inequality against a row of later scales at a fringe point
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof sketch. As the first half of `fastSideWeight_later_scales_bound` (`Weighted/Pending/FastTransitionShifted.lean`,
proved), with the row `a` and the weight `X` in place of `g.clockRow 1` and `(N/ε)(4 C_sum/A)`. Nonnegativity: for
`i ≤ l`, `flagScales E (T.input z) l = (T.geometry.determination sign i).scale l z` (`flagScales_input_eq_scale` with
`hz_dom` from `BandRoom.fringe_subset_belowSide`, `BandRoom.belowSide_subset_domain`), and its real part is at least
`T.path.scale l z.re / (1 + T.path.referenceLog l z.re) ^ bufferPower > 0` (`T.geometry.retained_buffer`,
`T.geometry.reference_positive`). Bound: `T.geometry.side_buffer sign i z hz` gives `sideWeight · ∑_{l > i} Re Z_l ≤
Re Z_i` (drop the nonnegative remainder), `X ∑ |a| ≤ W.minimumSideWeight ≤ sideWeight` (`T.side_weight_guard`), and
`∑_{l > i} |a l| Re Z_l ≤ (∑ |a|) ∑_{l > i} Re Z_l` (`Finset.single_le_sum`). -/
/-- At a fringe point of the band `i`, the later scales have nonnegative real parts, and for every row `a` whose
weighted size `X ∑ |a|` is at most the minimum side weight, `X ∑_{l > i} |a l| Re Z_l ≤ Re Z_i`. -/
theorem sideWeight_later_row_le {W : PacketRequest m n k b} (T : PacketTest F n b W) (E : FlagChartExtension D)
    {sign : Bool} {i : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign i).fringe)
    (hbg : ∀ l, (T.geometry.determination sign i).background z l = E.background (T.ordinary.value z) l)
    (a : Space m) {X : ℝ} (hX : 0 < X) (hXw : X * ∑ l, |a l| ≤ W.minimumSideWeight) :
    (∀ l, i ≤ l → 0 ≤ (flagScales E (T.input z) l).re) ∧
      X * ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), |a l| * (flagScales E (T.input z) l).re ≤
        (flagScales E (T.input z) i).re := by
  have hz_dom : z ∈ (T.geometry.room sign i).domain :=
    (BandRoom.fringe_subset_belowSide _).trans (BandRoom.belowSide_subset_domain _) hz
  have hscale_eq : ∀ l : Fin m,
      flagScales E (T.input z) l = (T.geometry.determination sign i).scale l z :=
    flagScales_input_eq_scale E T hz_dom hbg
  have hscale_re_nn : ∀ l : Fin m, i ≤ l → 0 ≤ (flagScales E (T.input z) l).re := by
    intro l hl
    rw [hscale_eq l]
    have href_pos := T.geometry.reference_positive sign i l z.re hz_dom.1
    have hden_pos : 0 < (1 + T.path.referenceLog l z.re) ^ T.geometry.bufferPower :=
      pow_pos (by linarith) _
    have hpos : 0 < T.path.scale l z.re / (1 + T.path.referenceLog l z.re) ^ T.geometry.bufferPower :=
      div_pos (Real.exp_pos _) hden_pos
    exact hpos.le.trans (T.geometry.retained_buffer sign i l z hl hz_dom)
  have hside_buf : T.geometry.sideWeight *
      (∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), (flagScales E (T.input z) l).re) ≤
      (flagScales E (T.input z) i).re := by
    have hsb := T.geometry.side_buffer sign i z hz
    have hrem_nn : 0 ≤ T.path.scale i z.re /
        (T.geometry.constant * Real.rpow (T.path.referenceLog i z.re) (T.geometry.sidePower + 1)) := by
      have href := T.geometry.reference_positive sign i i z.re hz_dom.1
      exact div_nonneg (Real.exp_pos _).le
        (mul_nonneg T.geometry.constant_positive.le (Real.rpow_nonneg (by linarith) _))
    have hsum_eq : (∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
        (flagScales E (T.input z) l).re) =
      ∑ l ∈ Finset.univ.filter (i < ·), ((T.geometry.determination sign i).scale l z).re :=
      Finset.sum_congr rfl fun l _ => by rw [hscale_eq l]
    rw [hsum_eq, hscale_eq i]
    linarith
  have hrow_le_sum : ∀ l : Fin m, |a l| ≤ ∑ l' : Fin m, |a l'| := fun l =>
    Finset.single_le_sum (f := fun l' : Fin m => |a l'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
  have hsum_later_le :
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), |a l| * (flagScales E (T.input z) l).re ≤
      (∑ l' : Fin m, |a l'|) *
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), (flagScales E (T.input z) l).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    have hil : i ≤ l := (Finset.mem_filter.mp hl).2.le
    exact mul_le_mul_of_nonneg_right (hrow_le_sum l) (hscale_re_nn l hil)
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
      (flagScales E (T.input z) l).re :=
    Finset.sum_nonneg fun l hl => hscale_re_nn l (Finset.mem_filter.mp hl).2.le
  have hXA : X * ∑ l' : Fin m, |a l'| ≤ T.geometry.sideWeight := hXw.trans T.side_weight_guard
  refine ⟨hscale_re_nn, ?_⟩
  calc X * ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), |a l| * (flagScales E (T.input z) l).re
      ≤ X * ((∑ l' : Fin m, |a l'|) *
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), (flagScales E (T.input z) l).re) :=
        mul_le_mul_of_nonneg_left hsum_later_le hX.le
    _ = (X * ∑ l' : Fin m, |a l'|) *
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), (flagScales E (T.input z) l).re := by
        ring
    _ ≤ T.geometry.sideWeight *
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), (flagScales E (T.input z) l).re :=
        mul_le_mul_of_nonneg_right hXA hsum_nn
    _ ≤ (flagScales E (T.input z) i).re := hside_buf

end Hilbert16.MixedLayers
