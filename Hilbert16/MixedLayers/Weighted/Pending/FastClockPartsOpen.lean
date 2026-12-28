import Hilbert16.MixedLayers.FastCentralPassage.Defs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter

private theorem isOpen_ltOn {f g : ℂ × ℂ → ℝ} {U : Set (ℂ × ℂ)}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (hU : IsOpen U) :
    IsOpen (U ∩ {p | f p < g p}) := by
  have hdiff : ContinuousOn (fun p => g p - f p) U := hg.sub hf
  have hopen : IsOpen (U ∩ (fun p => g p - f p) ⁻¹' Set.Ioi (0 : ℝ)) :=
    hdiff.isOpen_inter_preimage hU isOpen_Ioi
  have heq : U ∩ {p | f p < g p} = U ∩ (fun p => g p - f p) ⁻¹' Set.Ioi (0 : ℝ) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    exact and_congr_right fun _ => sub_pos.symm
  exact heq.symm ▸ hopen

/- Proof sketch. As `isOpen_mixedFastClocks` (`FastClocksOpen.lean`), for each of the two parts separately: finite intersections of
strict inequalities between functions continuous on the open set `{p | 0 < p.1.re}` (which contains both parts as `0 < T`);
`Real.log ‖p.1‖` is continuous where `p.1 ≠ 0`. -/
/-- The straight and polygon clock regions are open. -/
theorem isOpen_mixedFastClockParts {T : ℝ} (hT : 0 < T) (K δ : ℝ) :
    IsOpen (mixedFastStraightClocks T δ) ∧ IsOpen (mixedFastPolygonClocks T K δ) := by
  have hstraight : IsOpen (mixedFastStraightClocks T δ) := by
    have h1 : IsOpen {p : ℂ × ℂ | T < p.1.re} :=
      isOpen_lt (continuous_const : Continuous fun _ : ℂ × ℂ => T) (by fun_prop)
    have h2 : IsOpen {p : ℂ × ℂ | ‖p.1‖ < (2 + δ) * p.1.re} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have h3 : IsOpen {p : ℂ × ℂ | T < p.2.re} :=
      isOpen_lt (continuous_const : Continuous fun _ : ℂ × ℂ => T) (by fun_prop)
    have heq : mixedFastStraightClocks T δ =
        {p : ℂ × ℂ | T < p.1.re} ∩ {p | ‖p.1‖ < (2 + δ) * p.1.re} ∩ {p | T < p.2.re} := by
      ext p
      simp only [mixedFastStraightClocks, Set.mem_ofPred_eq, Set.mem_inter_iff]
      tauto
    rw [heq]
    exact (h1.inter h2).inter h3
  have hpoly : IsOpen (mixedFastPolygonClocks T K δ) := by
    let U : Set (ℂ × ℂ) := {p | 0 < p.1.re}
    have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
    have hlog : ContinuousOn (fun p : ℂ × ℂ => Real.log ‖p.1‖) U := by
      refine Real.continuousOn_log.comp
        ((continuous_norm.comp continuous_fst).continuousOn (s := U)) ?_
      intro p hp
      rw [Set.mem_compl_iff, Set.mem_singleton_iff]
      change ‖p.1‖ ≠ 0
      rw [norm_ne_zero_iff]
      intro hz
      have hp' : 0 < p.1.re := by simpa [U, Set.mem_ofPred_eq] using hp
      rw [hz, Complex.zero_re] at hp'
      exact lt_irrefl (0 : ℝ) hp'
    have hlog1 : ContinuousOn (fun p : ℂ × ℂ => K * (Real.log ‖p.1‖ + 1)) U :=
      (hlog.add continuousOn_const).const_mul K
    have hre1 : ContinuousOn (fun p : ℂ × ℂ => p.1.re) U :=
      (Complex.continuous_re.comp continuous_fst).continuousOn
    have hre2 : ContinuousOn (fun p : ℂ × ℂ => p.2.re) U :=
      (Complex.continuous_re.comp continuous_snd).continuousOn
    have hTconst : ContinuousOn (fun _ : ℂ × ℂ => T) U := continuousOn_const
    have hconj : ContinuousOn (fun p : ℂ × ℂ => (p.2 * (starRingEnd ℂ) p.1).re) U := by
      have hstar : Continuous (fun z : ℂ => (starRingEnd ℂ) z) := by
        have heq : (fun z : ℂ => (starRingEnd ℂ) z) = (star : ℂ → ℂ) := by
          funext z
          exact starRingEnd_apply z
        exact heq.symm ▸ continuous_star
      exact (Complex.continuous_re.comp
        (continuous_snd.mul (hstar.comp continuous_fst))).continuousOn
    have hleft : ContinuousOn (fun p : ℂ × ℂ => -δ * (‖p.1‖ + ‖p.2‖)) U :=
      (by fun_prop : Continuous fun p : ℂ × ℂ => -δ * (‖p.1‖ + ‖p.2‖)).continuousOn
    have hprod : ContinuousOn (fun p : ℂ × ℂ => K * (Real.log ‖p.1‖ + 1) * ‖p.2‖) U :=
      hlog1.mul ((continuous_norm.comp continuous_snd).continuousOn (s := U))
    have hright : ContinuousOn
        (fun p : ℂ × ℂ => ‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)) U :=
      (by fun_prop : Continuous fun p : ℂ × ℂ => ‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)).continuousOn
    have h1 := isOpen_ltOn hTconst hre1 hU
    have h2 := isOpen_ltOn hTconst hre2 hU
    have h3 := isOpen_ltOn hlog1 hre1 hU
    have h4 := isOpen_ltOn hleft hconj hU
    have h5 := isOpen_ltOn hprod hright hU
    let S1 : Set (ℂ × ℂ) := U ∩ {p | T < p.1.re}
    let S2 : Set (ℂ × ℂ) := U ∩ {p | T < p.2.re}
    let S3 : Set (ℂ × ℂ) := U ∩ {p | K * (Real.log ‖p.1‖ + 1) < p.1.re}
    let S4 : Set (ℂ × ℂ) := U ∩ {p | -δ * (‖p.1‖ + ‖p.2‖) < (p.2 * (starRingEnd ℂ) p.1).re}
    let S5 : Set (ℂ × ℂ) := U ∩ {p | K * (Real.log ‖p.1‖ + 1) * ‖p.2‖ <
      ‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)}
    have hopen : IsOpen ((((S1 ∩ S2) ∩ S3) ∩ S4) ∩ S5) :=
      (((h1.inter h2).inter h3).inter h4).inter h5
    have heq : mixedFastPolygonClocks T K δ = (((S1 ∩ S2) ∩ S3) ∩ S4) ∩ S5 := by
      ext p
      simp only [mixedFastPolygonClocks, S1, S2, S3, S4, S5, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨hp1, hp2, hp3, hp4, hp5⟩
        have hpU : 0 < p.1.re := lt_trans hT hp1
        exact ⟨⟨⟨⟨⟨hpU, hp1⟩, ⟨hpU, hp2⟩⟩, ⟨hpU, hp3⟩⟩, ⟨hpU, hp4⟩⟩, ⟨hpU, hp5⟩⟩
      · rintro ⟨⟨⟨⟨⟨_, hp1⟩, ⟨_, hp2⟩⟩, ⟨_, hp3⟩⟩, ⟨_, hp4⟩⟩, ⟨_, hp5⟩⟩
        exact ⟨hp1, hp2, hp3, hp4, hp5⟩
    rw [heq]
    exact hopen
  exact ⟨hstraight, hpoly⟩

end Hilbert16.MixedLayers
