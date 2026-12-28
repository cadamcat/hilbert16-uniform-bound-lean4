import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Pending.PrimaryLeadingLimit
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.OneRateLayers.Pending.FlagBoundedCombination
/-! # The exact row identity behind the unbalanced ratio -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology BigOperators

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

private theorem eventually_log_abs_bounded_of_tendsto
    {f : ℕ → ℝ} {c : ℝ} (hf : Tendsto f atTop (𝓝 c)) (hc : 0 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ q in atTop, 0 < f q ∧ |Real.log (f q)| ≤ M := by
  let lo := c / 2
  let hi := 2 * c
  have hlo : 0 < lo := by dsimp [lo]; linarith
  have hhi : c < hi := by dsimp [hi]; linarith
  refine ⟨max |Real.log lo| |Real.log hi|,
    le_trans (abs_nonneg _) (le_max_left _ _), ?_⟩
  filter_upwards [hf.eventually (Ioi_mem_nhds (by change c / 2 < c; linarith)),
    hf.eventually (Iio_mem_nhds hhi)] with q hlow hhigh
  have hpos : 0 < f q := lt_trans hlo hlow
  have hloglow : Real.log lo ≤ Real.log (f q) :=
    Real.log_le_log hlo (le_of_lt hlow)
  have hloghigh : Real.log (f q) ≤ Real.log hi :=
    Real.log_le_log hpos (le_of_lt hhigh)
  refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
  · calc
      -max |Real.log lo| |Real.log hi| ≤ -|Real.log lo| := neg_le_neg (le_max_left _ _)
      _ ≤ Real.log lo := neg_abs_le _
      _ ≤ Real.log (f q) := hloglow
  · calc
      Real.log (f q) ≤ Real.log hi := hloghigh
      _ ≤ |Real.log hi| := le_abs_self _
      _ ≤ max |Real.log lo| |Real.log hi| := le_max_right _ _

private theorem unbalanced_background_coord_abs_le (D : RealFlagCoordinates F n b)
    (q : ℕ) (i : Fin m) :
    |D.background (fun j => D.reference q (Fin.castAdd k j)) i| ≤ D.backgroundBound := by
  calc
    _ = ‖D.background (fun j => D.reference q (Fin.castAdd k j)) i‖ := by
      rw [Real.norm_eq_abs]
    _ ≤ ‖D.background (fun j => D.reference q (Fin.castAdd k j))‖ := norm_le_pi_norm _ _
    _ ≤ D.backgroundBound := D.background_bounded _ (D.reference_ordinary q)

/-- The logarithmic tie is an exact equality of flag coefficient rows.
Source: `08-mixed.tex:118–127`. -/
private theorem unbalanced_log_row_tie_of_tie {A : PrimitiveFlagMap (.mixed S C) D} {dominant : Fin 2}
    (g : MixedUnbalancedClockData A dominant) (i : Fin m)
    (hi : 0 < (A.primary g.ratioIndex).coefficient i)
    (hbefore : ∀ j, j < i → (A.primary g.ratioIndex).coefficient j = 0)
    (tie : (∀ q, (A.primary g.ratioIndex).eval (D.reference q) =
        max ((PrimitiveCertificate.mixed S C).clock 0 (A.arguments (D.reference q)))
            ((PrimitiveCertificate.mixed S C).clock 1 (A.arguments (D.reference q))) /
          min ((PrimitiveCertificate.mixed S C).clock 0 (A.arguments (D.reference q)))
            ((PrimitiveCertificate.mixed S C).clock 1 (A.arguments (D.reference q))))) :
    F.coefficient (g.leadingNode dominant) =
      F.coefficient (g.leadingNode (otherMixedClock dominant)) + F.coefficient i := by
  let o := otherMixedClock dominant
  let nd := g.leadingNode dominant
  let no := g.leadingNode o
  let Pdom := A.primary (g.primaryIndex dominant)
  let Pother := A.primary (g.primaryIndex o)
  let Paux := A.primary g.ratioIndex
  let pD : ℕ → ℝ := fun q => Pdom.eval (D.reference q)
  let pO : ℕ → ℝ := fun q => Pother.eval (D.reference q)
  let pA : ℕ → ℝ := fun q => Paux.eval (D.reference q)
  let zD : ℕ → ℝ := fun q => D.scale (D.reference q) nd
  let zO : ℕ → ℝ := fun q => D.scale (D.reference q) no
  let zA : ℕ → ℝ := fun q => D.scale (D.reference q) i
  let nD : ℕ → ℝ := fun q => pD q / zD q
  let nO : ℕ → ℝ := fun q => pO q / zO q
  let nA : ℕ → ℝ := fun q => pA q / zA q
  let cD := Pdom.coefficient nd
  let cO := Pother.coefficient no
  let cA := Paux.coefficient i
  have hcD : 0 < cD := by dsimp [cD, Pdom, nd]; exact g.leading_pos dominant
  have hcO : 0 < cO := by dsimp [cO, Pother, no, o]; exact g.leading_pos (otherMixedClock dominant)
  have hcA : 0 < cA := by dsimp [cA, Paux]; exact hi
  have hDlim : Tendsto nD atTop (𝓝 cD) := by
    dsimp [nD, pD, zD, Pdom, nd]
    exact primaryCombination_leading_limit _ _ (g.leading_pos dominant) (g.leading_before dominant)
  have hOlim : Tendsto nO atTop (𝓝 cO) := by
    dsimp [nO, pO, zO, Pother, no, o]
    exact primaryCombination_leading_limit _ _ (g.leading_pos (otherMixedClock dominant))
      (g.leading_before (otherMixedClock dominant))
  have hAlim : Tendsto nA atTop (𝓝 cA) := by
    dsimp [nA, pA, zA, Paux]
    exact primaryCombination_leading_limit _ _ hi hbefore
  obtain ⟨MD, hMD, hDlog⟩ := eventually_log_abs_bounded_of_tendsto hDlim hcD
  obtain ⟨MO, hMO, hOlog⟩ := eventually_log_abs_bounded_of_tendsto hOlim hcO
  obtain ⟨MA, hMA, hAlog⟩ := eventually_log_abs_bounded_of_tendsto hAlim hcA
  have hscalePos (q : ℕ) (j : Fin m) : 0 < D.scale (D.reference q) j := by
    have happend : Fin.append
        (fun l => D.reference q (Fin.castAdd k l))
        (fun l => D.reference q (Fin.natAdd n l)) = D.reference q := by
      ext l
      refine Fin.addCases (fun t => ?_) (fun s => ?_) l <;>
        simp [Fin.append_left, Fin.append_right]
    rw [← happend]
    exact D.positive _ (D.reference_ordinary q) _ (D.reference_free q) j
  have hscaleRatio : Tendsto (fun q => zO q / zD q) atTop (𝓝 0) := by
    have heq : (fun q => zO q / zD q) =
        fun q => D.flag.scale q no / D.flag.scale q nd := by
      funext q
      dsimp [zO, zD]
      rw [← congrFun (D.reference_scale q) no, ← congrFun (D.reference_scale q) nd]
    rw [heq]
    exact D.flag.hierarchy nd no g.dominant_earlier
  have hnOD : Tendsto (fun q => nO q / nD q) atTop (𝓝 (cO / cD)) :=
    hOlim.div hDlim hcD.ne'
  have hratioNorm : Tendsto
      (fun q => (nO q / nD q) * (zO q / zD q)) atTop (𝓝 0) := by
    simpa using hnOD.mul hscaleRatio
  have hpDpos (q : ℕ) (hq : 0 < nD q) : 0 < pD q := by
    have hz := hscalePos q nd
    have heq : pD q = nD q * zD q := by
      dsimp [nD, zD]
      field_simp [ne_of_gt hz]
    rw [heq]
    exact mul_pos hq hz
  have hratioPrimary : Tendsto (fun q => pO q / pD q) atTop (𝓝 0) := by
    apply hratioNorm.congr'
    filter_upwards [hDlog] with q hq
    have hzD := hscalePos q nd
    have hzO := hscalePos q no
    have hpD := hpDpos q hq.1
    dsimp [nO, nD, zO, zD]
    field_simp [ne_of_gt hzD, ne_of_gt hzO, ne_of_gt hpD]
  have hclock (j : Fin 2) (q : ℕ) :
      (PrimitiveCertificate.mixed S C).clock j (A.arguments (D.reference q)) =
        (A.primary (g.primaryIndex j)).eval (D.reference q) := by
    have href : D.reference q ∈ D.domain :=
      ⟨D.reference_ordinary q, D.reference_free q⟩
    calc
      _ = (A.clockExpression j).eval (D.reference q) := A.clock_identity _ href j
      _ = (ClockExpression.primary (g.primaryIndex j)).eval (D.reference q) := by
        rw [g.primary_eq j]
      _ = _ := rfl
  have hclockOrder : ∀ᶠ q in atTop, pO q < pD q := by
    filter_upwards [hratioPrimary.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hDlog] with q hq hDq
    have hpD := hpDpos q hDq.1
    exact (div_lt_iff₀ hpD).mp hq |>.trans_eq (by ring)
  have hauxIdentity : ∀ᶠ q in atTop, pA q = pD q / pO q := by
    filter_upwards [hclockOrder] with q horder
    have hclockD := hclock dominant q
    have hclockO := hclock o q
    have hmaxmin :
        max ((PrimitiveCertificate.mixed S C).clock 0 (A.arguments (D.reference q)))
            ((PrimitiveCertificate.mixed S C).clock 1 (A.arguments (D.reference q))) /
          min ((PrimitiveCertificate.mixed S C).clock 0 (A.arguments (D.reference q)))
            ((PrimitiveCertificate.mixed S C).clock 1 (A.arguments (D.reference q))) =
          pD q / pO q := by
      by_cases hd : dominant = 0
      · have h0 : (PrimitiveCertificate.mixed S C).clock 0
            (A.arguments (D.reference q)) = pD q := by
          simpa [hd, pD, Pdom] using hclockD
        have h1 : (PrimitiveCertificate.mixed S C).clock 1
            (A.arguments (D.reference q)) = pO q := by
          simpa [o, otherMixedClock, hd, pO, Pother] using hclockO
        rw [h0, h1]
        simp [max_eq_left (le_of_lt horder), min_eq_right (le_of_lt horder)]
      · have hd1 : dominant = 1 := by
          fin_cases dominant <;> simp_all
        have h0 : (PrimitiveCertificate.mixed S C).clock 0
            (A.arguments (D.reference q)) = pO q := by
          simpa [o, otherMixedClock, hd1, pO, Pother] using hclockO
        have h1 : (PrimitiveCertificate.mixed S C).clock 1
            (A.arguments (D.reference q)) = pD q := by
          simpa [hd1, pD, Pdom] using hclockD
        rw [h0, h1]
        simp [max_eq_right (le_of_lt horder), min_eq_left (le_of_lt horder)]
    calc
      pA q = max ((PrimitiveCertificate.mixed S C).clock 0 (A.arguments (D.reference q)))
          ((PrimitiveCertificate.mixed S C).clock 1 (A.arguments (D.reference q))) /
          min ((PrimitiveCertificate.mixed S C).clock 0 (A.arguments (D.reference q)))
          ((PrimitiveCertificate.mixed S C).clock 1 (A.arguments (D.reference q))) := by
            exact tie q
      _ = pD q / pO q := hmaxmin
  have happend (q : ℕ) : Fin.append
      (fun l => D.reference q (Fin.castAdd k l))
      (fun l => D.reference q (Fin.natAdd n l)) = D.reference q := by
    ext l
    refine Fin.addCases (fun t => ?_) (fun s => ?_) l <;>
      simp [Fin.append_left, Fin.append_right]
  have hdependent (q : ℕ) (j : Fin m) (hj : j ∉ Set.range F.freeNode) :
      Real.log (D.scale (D.reference q) j) =
        (∑ l, F.coefficient j l * D.scale (D.reference q) l) +
          D.background (fun l => D.reference q (Fin.castAdd k l)) j := by
    have h := D.dependency
      (fun l => D.reference q (Fin.castAdd k l)) (D.reference_ordinary q)
      (fun l => D.reference q (Fin.natAdd n l)) (D.reference_free q) j hj
    rw [happend q] at h
    exact h
  let v : Space m := fun j => F.coefficient nd j - F.coefficient no j - F.coefficient i j
  have hrowsum (q : ℕ) :
      (∑ l, v l * D.scale (D.reference q) l) =
        (∑ l, F.coefficient nd l * D.scale (D.reference q) l) -
          (∑ l, F.coefficient no l * D.scale (D.reference q) l) -
          (∑ l, F.coefficient i l * D.scale (D.reference q) l) := by
    dsimp [v]
    simp only [sub_mul, Finset.sum_sub_distrib]
  have hroweq (q : ℕ) :
      (∑ l, v l * D.scale (D.reference q) l) =
        (Real.log (zD q) - Real.log (zO q) - Real.log (zA q)) -
          (D.background (fun l => D.reference q (Fin.castAdd k l)) nd -
            D.background (fun l => D.reference q (Fin.castAdd k l)) no -
            D.background (fun l => D.reference q (Fin.castAdd k l)) i) := by
    have hd := hdependent q nd (g.leading_dependent dominant)
    have ho := hdependent q no (g.leading_dependent o)
    have ha := hdependent q i (Paux.primary_logs i (ne_of_gt hi))
    have hsd : (∑ l, F.coefficient nd l * D.scale (D.reference q) l) =
        Real.log (zD q) - D.background (fun l => D.reference q (Fin.castAdd k l)) nd := by
      dsimp [zD, nd]
      linarith [hd]
    have hso : (∑ l, F.coefficient no l * D.scale (D.reference q) l) =
        Real.log (zO q) - D.background (fun l => D.reference q (Fin.castAdd k l)) no := by
      dsimp [zO, no]
      linarith [ho]
    have hsa : (∑ l, F.coefficient i l * D.scale (D.reference q) l) =
        Real.log (zA q) - D.background (fun l => D.reference q (Fin.castAdd k l)) i := by
      dsimp [zA]
      linarith [ha]
    rw [hrowsum q, hsd, hso, hsa]
    ring
  have hlogRowBound : ∀ᶠ q in atTop,
      |Real.log (zD q) - Real.log (zO q) - Real.log (zA q)| ≤ MD + MO + MA := by
    filter_upwards [hDlog, hOlog, hAlog, hauxIdentity] with q hDq hOq hAq hidentity
    have hpD := hpDpos q hDq.1
    have hpO : 0 < pO q := by
      have hz := hscalePos q no
      have heq : pO q = nO q * zO q := by
        dsimp [nO, zO]
        field_simp [ne_of_gt hz]
      rw [heq]
      exact mul_pos hOq.1 hz
    have hpA : 0 < pA q := by
      have hz := hscalePos q i
      have heq : pA q = nA q * zA q := by
        dsimp [nA, zA]
        field_simp [ne_of_gt hz]
      rw [heq]
      exact mul_pos hAq.1 hz
    have hlogratio : Real.log (pA q) = Real.log (pD q) - Real.log (pO q) := by
      rw [hidentity, Real.log_div hpD.ne' hpO.ne']
    have hDlogEq : Real.log (pD q) - Real.log (zD q) = Real.log (nD q) := by
      dsimp [nD, zD]
      exact (Real.log_div hpD.ne' (hscalePos q nd).ne').symm
    have hOlogEq : Real.log (pO q) - Real.log (zO q) = Real.log (nO q) := by
      dsimp [nO, zO]
      exact (Real.log_div hpO.ne' (hscalePos q no).ne').symm
    have hAlogEq : Real.log (pA q) - Real.log (zA q) = Real.log (nA q) := by
      dsimp [nA, zA]
      exact (Real.log_div hpA.ne' (hscalePos q i).ne').symm
    have hsumlog : Real.log (zD q) - Real.log (zO q) - Real.log (zA q) =
        -Real.log (nD q) + Real.log (nO q) + Real.log (nA q) := by
      rw [← hDlogEq, ← hOlogEq, ← hAlogEq]
      rw [hlogratio]
      ring
    calc
      _ = |-Real.log (nD q) + Real.log (nO q) + Real.log (nA q)| := by
        rw [hsumlog]
      _ ≤ |Real.log (nD q)| + |Real.log (nO q)| + |Real.log (nA q)| := by
        calc
          _ ≤ |-Real.log (nD q) + Real.log (nO q)| + |Real.log (nA q)| :=
            abs_add_le ((-Real.log (nD q)) + Real.log (nO q)) (Real.log (nA q))
          _ ≤ |Real.log (nA q)| + |-Real.log (nD q) + Real.log (nO q)| := by
            rw [add_comm]
          _ ≤ |Real.log (nA q)| +
              (|Real.log (nD q)| + |Real.log (nO q)|) := by
            simpa only [abs_neg] using add_le_add_right
              (abs_add_le (-Real.log (nD q)) (Real.log (nO q))) _
          _ = |Real.log (nD q)| + |Real.log (nO q)| + |Real.log (nA q)| := by ring
      _ ≤ MD + MO + MA := by
        exact add_le_add (add_le_add hDq.2 hOq.2) hAq.2
  have hbgBound (q : ℕ) (j : Fin m) := unbalanced_background_coord_abs_le D q j
  have hrowBound : ∀ᶠ q in atTop,
      |∑ l, v l * D.scale (D.reference q) l| ≤ MD + MO + MA + 3 * D.backgroundBound := by
    filter_upwards [hlogRowBound] with q hlog
    have hbD := hbgBound q nd
    have hbO := hbgBound q no
    have hbA := hbgBound q i
    have hbg01 :
        |D.background (fun l => D.reference q (Fin.castAdd k l)) nd -
          D.background (fun l => D.reference q (Fin.castAdd k l)) no| ≤
            2 * D.backgroundBound := by
      calc
        _ ≤ |D.background (fun l => D.reference q (Fin.castAdd k l)) nd| +
            |D.background (fun l => D.reference q (Fin.castAdd k l)) no| := by
              simpa [Real.norm_eq_abs] using norm_sub_le
                (D.background (fun l => D.reference q (Fin.castAdd k l)) nd)
                (D.background (fun l => D.reference q (Fin.castAdd k l)) no)
        _ ≤ D.backgroundBound + D.backgroundBound := add_le_add hbD hbO
        _ = 2 * D.backgroundBound := by ring
    have hbg :
        |D.background (fun l => D.reference q (Fin.castAdd k l)) nd -
          D.background (fun l => D.reference q (Fin.castAdd k l)) no -
          D.background (fun l => D.reference q (Fin.castAdd k l)) i| ≤
            3 * D.backgroundBound := by
      calc
        _ ≤ |D.background (fun l => D.reference q (Fin.castAdd k l)) nd -
            D.background (fun l => D.reference q (Fin.castAdd k l)) no| +
            |D.background (fun l => D.reference q (Fin.castAdd k l)) i| := by
              simpa [Real.norm_eq_abs] using norm_sub_le
                (D.background (fun l => D.reference q (Fin.castAdd k l)) nd -
                  D.background (fun l => D.reference q (Fin.castAdd k l)) no)
                (D.background (fun l => D.reference q (Fin.castAdd k l)) i)
        _ ≤ 2 * D.backgroundBound + D.backgroundBound := add_le_add hbg01 hbA
        _ = 3 * D.backgroundBound := by ring
    rw [hroweq q]
    calc
      _ ≤ |Real.log (zD q) - Real.log (zO q) - Real.log (zA q)| +
          |D.background (fun l => D.reference q (Fin.castAdd k l)) nd -
            D.background (fun l => D.reference q (Fin.castAdd k l)) no -
            D.background (fun l => D.reference q (Fin.castAdd k l)) i| := by
              simpa [Real.norm_eq_abs] using norm_sub_le
                (Real.log (zD q) - Real.log (zO q) - Real.log (zA q))
                (D.background (fun l => D.reference q (Fin.castAdd k l)) nd -
                  D.background (fun l => D.reference q (Fin.castAdd k l)) no -
                  D.background (fun l => D.reference q (Fin.castAdd k l)) i)
      _ ≤ MD + MO + MA + 3 * D.backgroundBound := by linarith
  have hv : v = 0 :=
    flag_bounded_combination_eq_zero D v
      (MD + MO + MA + 3 * D.backgroundBound) hrowBound
  funext j
  have hcoord := congrFun hv j
  dsimp [v] at hcoord
  dsimp [nd, no, o]
  linarith

/-- The logarithmic tie is an exact equality of flag coefficient rows.
Source: `08-mixed.tex:113–127`. -/
theorem unbalanced_log_row_tie {A : PrimitiveFlagMap (.mixed S C) D} {dominant : Fin 2}
    (g : MixedUnbalancedClockData A dominant) (i : Fin m)
    (hi : 0 < (A.primary g.ratioIndex).coefficient i)
    (hbefore : ∀ j, j < i → (A.primary g.ratioIndex).coefficient j = 0) :
    F.coefficient (g.leadingNode dominant) =
      F.coefficient (g.leadingNode (otherMixedClock dominant)) + F.coefficient i := by
  rcases g.ratio_evidence with tie | rows
  · exact unbalanced_log_row_tie_of_tie g i hi hbefore tie
  · exact (g.rows_facts rows i hi hbefore).2

end Hilbert16.MixedLayers
