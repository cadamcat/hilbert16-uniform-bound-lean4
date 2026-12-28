import Hilbert16.Blueprint.FlagGeometry
/-!
# Later real parts below the side of the leading band
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/- Proof sketch. `G.inward_buffer sign i z hz hside`: `sideWeight * ∑_{l' > i} Re Z_l' + scale_i / (constant * rpow …) ≤ Re Z_i`. Each `Re Z_l'` with `l' > i` is positive (`G.retained_buffer sign i l' z (le_of_lt _) hz`, the left side is positive: `Real.exp_pos`, `pow_pos`), so `Re Z_l ≤ ∑_{l' > i} Re Z_l'` (`Finset.single_le_sum`, `l ∈ filter (i < ·)`), and the margin term is positive (`constant_positive`, `Real.rpow_pos_of_pos`, `reference_positive`). Hence `K Re Z_l ≤ sideWeight Re Z_l ≤ Re Z_i` (`hK`, `hK0`). -/
/-- Below its own side, the leading band's inward buffer bounds every later real part by the leading one divided by the side weight. -/
theorem leadBand_ratio_belowSide (G : AngularGeometry P) {sign : Bool} {i l : Fin m}
    (hil : i < l) {z : ℂ} (hz : z ∈ (G.room sign i).domain)
    (hside : signedHeight sign z ≤ (G.room sign i).side z.re)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ G.sideWeight) :
    K * ((G.determination sign i).scale l z).re ≤ ((G.determination sign i).scale i z).re := by
  have hu : (G.room sign i).start < z.re := hz.1
  have hbuf := G.inward_buffer sign i z hz hside
  -- Every later real part is positive: the retained lower bound is positive.
  have hpos : ∀ l' : Fin m, i < l' → 0 < ((G.determination sign i).scale l' z).re := by
    intro l' hl'
    have hlog : 1 < P.referenceLog l' z.re := G.reference_positive sign i l' z.re hu
    have hden : 0 < (1 + P.referenceLog l' z.re) ^ G.bufferPower := pow_pos (by linarith) _
    have hnum : 0 < P.scale l' z.re := Real.exp_pos _
    exact lt_of_lt_of_le (div_pos hnum hden) (G.retained_buffer sign i l' z hl'.le hz)
  have hmem : l ∈ Finset.univ.filter (i < ·) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil⟩
  have hnonneg : ∀ l' ∈ Finset.univ.filter (i < ·),
      0 ≤ ((G.determination sign i).scale l' z).re := by
    intro l' hl'
    exact (hpos l' (Finset.mem_filter.mp hl').2).le
  -- The leading later term is at most the filtered sum of later real parts.
  have hsingle : ((G.determination sign i).scale l z).re ≤
      ∑ l' ∈ Finset.univ.filter (i < ·), ((G.determination sign i).scale l' z).re :=
    Finset.single_le_sum (f := fun l' => ((G.determination sign i).scale l' z).re) hnonneg hmem
  -- The margin term of the inward buffer is positive.
  have hmargin : 0 < P.scale i z.re /
      (G.constant * Real.rpow (P.referenceLog i z.re) (G.sidePower + 1)) := by
    have hlog : 1 < P.referenceLog i z.re := G.reference_positive sign i i z.re hu
    have hrpow : 0 < Real.rpow (P.referenceLog i z.re) (G.sidePower + 1) :=
      Real.rpow_pos_of_pos (by linarith) _
    exact div_pos (Real.exp_pos _) (mul_pos G.constant_positive hrpow)
  have hZl : 0 ≤ ((G.determination sign i).scale l z).re := (hpos l hil).le
  calc K * ((G.determination sign i).scale l z).re
      ≤ G.sideWeight * ((G.determination sign i).scale l z).re :=
        mul_le_mul_of_nonneg_right hK hZl
    _ ≤ G.sideWeight *
        ∑ l' ∈ Finset.univ.filter (i < ·), ((G.determination sign i).scale l' z).re :=
        mul_le_mul_of_nonneg_left hsingle G.sideWeight_positive.le
    _ ≤ ((G.determination sign i).scale i z).re := by linarith

end Hilbert16.OneRateLayers
