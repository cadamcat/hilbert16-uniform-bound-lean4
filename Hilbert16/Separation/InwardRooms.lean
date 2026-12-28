import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.RootNarrowing
/-!
An inward side with a quantitative gap above the good contour determines
an angular room with smaller collars and side widths. The original upper
boundary is retained, so its extra room is not consumed by the inward
movement. Source: §3, lines 413–433.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {sign : Bool}

/-- Move a side inward on a later real ray, retaining the original good,
lower and upper contours and at most one quarter of the new gap in each
width. -/
noncomputable def inwardRoom (B : BandRoom sign) (start : ℝ) (side : ℝ → ℝ)
    (hstart : B.start ≤ start) (hcontinuous : Continuous side)
    (hside : ∀ u, start < u → side u ∈ Ioo (B.good u) (B.side u)) : BandRoom sign :=
  { B with
    start := start
    side := side
    collarWidth := fun u => min (B.collarWidth u) ((side u - B.good u) / 4)
    sideWidth := fun u => min (B.sideWidth u) ((side u - B.good u) / 4)
    continuous_side := hcontinuous
    smooth_good := B.smooth_good.mono (Set.Ioi_subset_Ioi hstart)
    collar_positive := by
      intro u hu
      exact lt_min (B.collar_positive u (hstart.trans_lt hu)) (by linarith [(hside u hu).1])
    side_positive := by
      intro u hu
      exact lt_min (B.side_positive u (hstart.trans_lt hu)) (by linarith [(hside u hu).1])
    collar_small := by
      intro u hu
      obtain ⟨hgood, hcollar⟩ := B.collar_small u (hstart.trans_lt hu)
      exact ⟨hgood, (min_le_left _ _).trans_lt hcollar⟩
    ordered := by
      intro u hu
      obtain ⟨hlower, _, hupper⟩ := B.ordered u (hstart.trans_lt hu)
      have hc := min_le_left (B.collarWidth u) ((side u - B.good u) / 4)
      have hcGap := min_le_right (B.collarWidth u) ((side u - B.good u) / 4)
      have hs := min_le_left (B.sideWidth u) ((side u - B.good u) / 4)
      have hsGap := min_le_right (B.sideWidth u) ((side u - B.good u) / 4)
      obtain ⟨hgood, hsideOld⟩ := hside u hu
      exact ⟨by linarith, by linarith, by linarith⟩ }

variable {B : BandRoom sign} {start : ℝ} {side : ℝ → ℝ}
  {hstart : B.start ≤ start} {hcontinuous : Continuous side}
  {hside : ∀ u, start < u → side u ∈ Ioo (B.good u) (B.side u)}

/-- The inward room retains precisely the original room's later tail;
the side movement does not change its lower or upper boundary. -/
theorem inwardRoom_domain :
    (inwardRoom B start side hstart hcontinuous hside).domain =
      B.domain ∩ {z : ℂ | start < z.re} := by
  ext z
  constructor
  · rintro ⟨hu, hlower, hupper⟩
    exact ⟨⟨hstart.trans_lt hu, hlower, hupper⟩, hu⟩
  · rintro ⟨⟨_, hlower, hupper⟩, hu⟩
    exact ⟨hu, hlower, hupper⟩

/-- Shrinking the collar preserves all original collar estimates. -/
theorem inwardRoom_collar_subset :
    (inwardRoom B start side hstart hcontinuous hside).collar ⊆ B.collar := by
  rintro z ⟨hz, hcollar⟩
  refine ⟨(inwardRoom_domain.subset hz).1, ?_⟩
  exact hcollar.trans_le (min_le_left _ _)

/-- The new owning fringe lies in the original owning fringe. -/
theorem inwardRoom_fringe_subset :
    (inwardRoom B start side hstart hcontinuous hside).fringe ⊆ B.fringe := by
  rintro z ⟨hz, hlower, hupper⟩
  have hwidth := min_le_left (B.collarWidth z.re) ((side z.re - B.good z.re) / 4)
  have hsideOld := (hside z.re hz.1).2
  refine ⟨(inwardRoom_domain.subset hz).1, ?_, ?_⟩
  · change B.good z.re - min (B.collarWidth z.re) ((side z.re - B.good z.re) / 4) <
      signedHeight sign z at hlower
    linarith
  · exact hupper.trans hsideOld.le

/-- A polynomial gap and an original collar bound give the same form of
collar bound after narrowing, upon enlarging the common constant. -/
theorem inwardRoom_collar_lower {u epsilon rate C D C' : ℝ}
    (hepsilon : 0 ≤ epsilon) (hrate : 0 < rate) (hC : 0 < C) (hD : 0 < D)
    (hC' : C ≤ C') (hD' : 4 * D ≤ C')
    (hold : epsilon / (C * rate ^ 2) ≤ B.collarWidth u)
    (hgap : epsilon / (D * rate ^ 2) ≤ side u - B.good u) :
    epsilon / (C' * rate ^ 2) ≤
      (inwardRoom B start side hstart hcontinuous hside).collarWidth u := by
  have hr2 := pow_pos hrate 2
  change _ ≤ min _ _
  refine le_min ((div_le_div_of_nonneg_left hepsilon (mul_pos hC hr2)
    (mul_le_mul_of_nonneg_right hC' hr2.le)).trans hold) ?_
  calc
    _ ≤ epsilon / ((4 * D) * rate ^ 2) :=
      div_le_div_of_nonneg_left hepsilon (mul_pos (by linarith) hr2)
        (mul_le_mul_of_nonneg_right hD' hr2.le)
    _ = (epsilon / (D * rate ^ 2)) / 4 := by ring
    _ ≤ (side u - B.good u) / 4 := by linarith

/-- At a final level, where rate equals the reference logarithm, the
same polynomial gap preserves a side-width bound after adding one to
the buffer power and enlarging its common constant. -/
theorem inwardRoom_side_lower {u epsilon rate C D C' : ℝ} {b : ℕ}
    (hepsilon : 0 < epsilon) (hrate : 0 < rate) (hC : 0 < C) (hD : 0 < D)
    (hC' : C ≤ C') (hD' : 4 * D ≤ C' * epsilon)
    (hold : 1 / (C * rate * (1 + rate) ^ b) ≤ B.sideWidth u)
    (hgap : epsilon / (D * rate ^ 2) ≤ side u - B.good u) :
    1 / (C' * rate * (1 + rate) ^ (b + 1)) ≤
      (inwardRoom B start side hstart hcontinuous hside).sideWidth u := by
  have hCpos := hC.trans_le hC'
  have hbase : 1 ≤ 1 + rate := by linarith
  have hpower := one_le_pow₀ (n := b) hbase
  have hstep : (1 + rate) ^ b ≤ (1 + rate) ^ (b + 1) :=
    pow_le_pow_right₀ hbase (by omega)
  have hsmallPower : rate ≤ (1 + rate) ^ (b + 1) := by
    rw [pow_succ]
    nlinarith
  have hdenpos : 0 < C' * rate * (1 + rate) ^ (b + 1) := by positivity
  change _ ≤ min _ _
  refine le_min ((div_le_div_of_nonneg_left (by norm_num)
    (by positivity : 0 < C * rate * (1 + rate) ^ b) ?_).trans hold) ?_
  · exact mul_le_mul (mul_le_mul_of_nonneg_right hC' hrate.le) hstep
      (by positivity) (by positivity)
  · have hden : 4 * (D * rate ^ 2) ≤ epsilon * (C' * rate * (1 + rate) ^ (b + 1)) := by
      have h1 := mul_le_mul_of_nonneg_right hD' (sq_nonneg rate)
      have h2 := mul_le_mul_of_nonneg_left hsmallPower
        (mul_nonneg (mul_nonneg hepsilon.le hCpos.le) hrate.le)
      nlinarith
    have hquot : 1 / (C' * rate * (1 + rate) ^ (b + 1)) ≤
        epsilon / (4 * (D * rate ^ 2)) := by
      rw [div_le_div_iff₀ hdenpos (by positivity)]
      simpa only [one_mul] using hden
    calc
      _ ≤ _ := hquot
      _ = (epsilon / (D * rate ^ 2)) / 4 := by ring
      _ ≤ (side u - B.good u) / 4 := by linarith

end Hilbert16.Separation

#print axioms Hilbert16.Separation.inwardRoom
#print axioms Hilbert16.Separation.inwardRoom_domain
#print axioms Hilbert16.Separation.inwardRoom_collar_subset
#print axioms Hilbert16.Separation.inwardRoom_fringe_subset
#print axioms Hilbert16.Separation.inwardRoom_collar_lower
#print axioms Hilbert16.Separation.inwardRoom_side_lower
