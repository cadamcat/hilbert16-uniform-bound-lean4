import Hilbert16.MixedLayers.FastCentralPassage.Defs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/- Proof sketch. Union of two sets, each a finite intersection of strict inequalities between continuous functions of
`p` on the open set `{p | 0 < p.1.re}` (which contains both sets since `0 < T`): `p.1.re`, `p.2.re`, `‖p.1‖`, `‖p.2‖`,
`(p.2 * conj p.1).re` are continuous, and `Real.log ‖p.1‖` is continuous where `p.1 ≠ 0`
(`Real.continuousOn_log.comp`, `norm_pos_iff`). Write each set as `{p | 0 < p.1.re} ∩ …` and use
`ContinuousOn.isOpen_inter_preimage` / `isOpen_lt` on that open set. -/
/-- The clock regions of the continued passage are open. -/
theorem isOpen_mixedFastClocks {T : ℝ} (hT : 0 < T) (K δ : ℝ) : IsOpen (mixedFastClocks T K δ) := by
  let H : Set (ℂ × ℂ) := {p | 0 < p.1.re}
  have hH : IsOpen H := by
    dsimp [H]
    exact isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
  have hmaps : Set.MapsTo (fun p : ℂ × ℂ => ‖p.1‖) H {0}ᶜ := by
    intro p hp
    change 0 < p.1.re at hp
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    apply norm_ne_zero_iff.mpr
    intro hp0
    have hre : p.1.re = 0 := by simp [hp0]
    linarith
  have hlog : ContinuousOn (fun p : ℂ × ℂ => Real.log ‖p.1‖) H := by
    simpa only [Function.comp_def] using
      (Real.continuousOn_log.comp (continuous_fst.norm.continuousOn) hmaps)
  have hlogAdd : ContinuousOn (fun p : ℂ × ℂ => Real.log ‖p.1‖ + 1) H := by
    exact hlog.add continuousOn_const
  have hlog1 : IsOpen (H ∩ {p : ℂ × ℂ | K * (Real.log ‖p.1‖ + 1) < p.1.re}) := by
    have hleft : ContinuousOn (fun p : ℂ × ℂ => K * (Real.log ‖p.1‖ + 1)) H :=
      continuousOn_const.mul hlogAdd
    have hre : ContinuousOn (fun p : ℂ × ℂ => p.1.re) H := by fun_prop
    have hc : ContinuousOn (fun p : ℂ × ℂ => K * (Real.log ‖p.1‖ + 1) - p.1.re) H :=
      hleft.sub hre
    have heq : H ∩ (fun p : ℂ × ℂ => K * (Real.log ‖p.1‖ + 1) - p.1.re) ⁻¹' Set.Iio 0 =
        H ∩ {p : ℂ × ℂ | K * (Real.log ‖p.1‖ + 1) < p.1.re} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_setOf_eq]
      constructor <;> rintro ⟨hp, hineq⟩ <;> exact ⟨hp, by linarith⟩
    rw [← heq]
    exact hc.isOpen_inter_preimage hH isOpen_Iio
  have hlog2 : IsOpen (H ∩ {p : ℂ × ℂ |
      K * (Real.log ‖p.1‖ + 1) * ‖p.2‖ < ‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)}) := by
    have hleft : ContinuousOn
        (fun p : ℂ × ℂ => K * (Real.log ‖p.1‖ + 1) * ‖p.2‖) H := by
      exact (continuousOn_const.mul hlogAdd).mul continuous_snd.norm.continuousOn
    have hright : ContinuousOn
        (fun p : ℂ × ℂ => ‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)) H := by fun_prop
    have hc : ContinuousOn
        (fun p : ℂ × ℂ => K * (Real.log ‖p.1‖ + 1) * ‖p.2‖ -
          (‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖))) H := hleft.sub hright
    have heq : H ∩ (fun p : ℂ × ℂ => K * (Real.log ‖p.1‖ + 1) * ‖p.2‖ -
        (‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖))) ⁻¹' Set.Iio 0 =
        H ∩ {p : ℂ × ℂ |
          K * (Real.log ‖p.1‖ + 1) * ‖p.2‖ < ‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_setOf_eq]
      constructor <;> rintro ⟨hp, hineq⟩ <;> exact ⟨hp, by linarith⟩
    rw [← heq]
    exact hc.isOpen_inter_preimage hH isOpen_Iio
  have hfirst : IsOpen {p : ℂ × ℂ | T < p.1.re} :=
    isOpen_lt continuous_const (by fun_prop)
  have hsecond : IsOpen {p : ℂ × ℂ | T < p.2.re} :=
    isOpen_lt continuous_const (by fun_prop)
  have hcross : IsOpen {p : ℂ × ℂ |
      -δ * (‖p.1‖ + ‖p.2‖) < (p.2 * (starRingEnd ℂ) p.1).re} := by
    apply isOpen_lt
    · fun_prop
    · fun_prop
  have hpolyEq : mixedFastPolygonClocks T K δ =
      ({p : ℂ × ℂ | T < p.1.re} ∩ {p | T < p.2.re} ∩
        (H ∩ {p | K * (Real.log ‖p.1‖ + 1) < p.1.re}) ∩
        {p | -δ * (‖p.1‖ + ‖p.2‖) < (p.2 * (starRingEnd ℂ) p.1).re} ∩
        (H ∩ {p | K * (Real.log ‖p.1‖ + 1) * ‖p.2‖ <
          ‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)})) := by
    ext p
    simp only [mixedFastPolygonClocks, Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨⟨⟨h1, h2⟩, ⟨lt_trans hT h1, h3⟩⟩, h4⟩, ⟨lt_trans hT h1, h5⟩⟩
    · rintro ⟨⟨⟨⟨h1, h2⟩, ⟨_, h3⟩⟩, h4⟩, ⟨_, h5⟩⟩
      exact ⟨h1, h2, h3, h4, h5⟩
  have hstraight : IsOpen (mixedFastStraightClocks T δ) := by
    unfold mixedFastStraightClocks
    exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
      ((isOpen_lt (continuous_fst.norm)
          (continuous_const.mul (Complex.continuous_re.comp continuous_fst))).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)))
  have hpoly : IsOpen (mixedFastPolygonClocks T K δ) := by
    rw [hpolyEq]
    exact (((hfirst.inter hsecond).inter hlog1).inter hcross).inter hlog2
  simpa [mixedFastClocks] using hstraight.union hpoly

end Hilbert16.MixedLayers
