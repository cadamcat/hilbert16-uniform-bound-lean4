import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.MixedLayers.Weighted.Pending.LogRowTie
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/- Proof sketch. Put `z := atHeight true u ((G.room true i).good u)`. Then `z.re = u`, `signedHeight true z =
(G.room true i).good u` (`lateralSign true = 1`), and `(G.room true i).start = G.commonStart < u`
(`G.common_start`) with `(G.room true i).ordered u` gives `z ∈ (G.room true i).domain` (`lower < good - collar <
good < good + collar < side - sideWidth < side + sideWidth < upper`, collar width positive by `collar_positive`).
Derive the complex row identity from the three `dependency_identity` equations and `htie` (the same identity as
`logarithm_row_tie`), then take real parts. Use `G.angular_real true i x z hx hz` for `x = i, o, kr`
(`le_refl i`, `hio`, `hik`) and `|Re w| ≤ ‖w‖ ≤ B` for the three backgrounds
(`Complex.abs_re_le_norm`, `hB`). Linear arithmetic. -/
/-- Under a row tie the real logarithm of the first node exceeds the sum of the other two by at most three
background bounds and three angular errors. Source: `08-mixed.tex:118–127`; `02-flags.tex:581–634`. -/
theorem referenceLog_row_tie_le {P : FreePath F} (G : AngularGeometry P) {i o kr : Fin m}
    (hi : i ∉ Set.range F.freeNode) (ho : o ∉ Set.range F.freeNode) (hk : kr ∉ Set.range F.freeNode)
    (htie : F.coefficient i = F.coefficient o + F.coefficient kr) (hio : i ≤ o) (hik : i ≤ kr) (B : ℝ)
    (hB : ∀ z ∈ (G.room true i).domain, ∀ l, ‖(G.determination true i).background z l‖ ≤ B)
    (u : ℝ) (hu : G.commonStart < u) :
    P.referenceLog i u ≤ P.referenceLog o u + P.referenceLog kr u + 3 * B + 3 * G.error.value u := by
  let z := atHeight true u ((G.room true i).good u)
  have hzre : z.re = u := by simp [z, atHeight]
  have hzh : signedHeight true z = (G.room true i).good u := by
    simp [z, signedHeight, atHeight, lateralSign]
  have hstart : (G.room true i).start < u := by
    rw [G.common_start true i]
    exact hu
  obtain ⟨hlower, hside, hupper⟩ := (G.room true i).ordered u hstart
  have hcollar := (G.room true i).collar_positive u hstart
  have hsideWidth := (G.room true i).side_positive u hstart
  have hgoodlower : (G.room true i).lower u < (G.room true i).good u := by
    linarith
  have hgoodupper : (G.room true i).good u < (G.room true i).upper u := by
    linarith
  have hz : z ∈ (G.room true i).domain := by
    change (G.room true i).start < z.re ∧
      (G.room true i).lower z.re < signedHeight true z ∧
      signedHeight true z < (G.room true i).upper z.re
    rw [hzre, hzh]
    exact ⟨hstart, hgoodlower, hgoodupper⟩
  let D := G.determination true i
  have hdom := G.domain_inside true i hz
  have hdi := D.dependency_identity z hdom i hi
  have hdo := D.dependency_identity z hdom o ho
  have hdk := D.dependency_identity z hdom kr hk
  have hcoeff (j : Fin m) : (F.coefficient i j : ℂ) =
      (F.coefficient o j : ℂ) + (F.coefficient kr j : ℂ) := by
    exact_mod_cast congrFun htie j
  have hsum :
      (∑ j, (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j z)) =
        (∑ j, (F.coefficient o j : ℂ) * Complex.exp (D.logarithm j z)) +
          ∑ j, (F.coefficient kr j : ℂ) * Complex.exp (D.logarithm j z) := by
    calc
      _ = ∑ j, ((F.coefficient o j : ℂ) * Complex.exp (D.logarithm j z) +
          (F.coefficient kr j : ℂ) * Complex.exp (D.logarithm j z)) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [hcoeff j, add_mul]
      _ = _ := Finset.sum_add_distrib
  have hlog : D.logarithm i z = D.logarithm o z + D.logarithm kr z +
      (D.background z i - D.background z o - D.background z kr) := by
    rw [hdi, hsum, hdo, hdk]
    ring
  have hlogRe : (D.logarithm i z).re = (D.logarithm o z).re +
      (D.logarithm kr z).re + (D.background z i).re -
        (D.background z o).re - (D.background z kr).re := by
    rw [hlog]
    rw [Complex.add_re, Complex.add_re, Complex.sub_re, Complex.sub_re]
    ring
  have hai := G.angular_real true i i z (le_rfl) hz
  have hao := G.angular_real true i o z hio hz
  have hak := G.angular_real true i kr z hik hz
  change |(D.logarithm i z).re - P.referenceLog i z.re| ≤ G.error.value z.re at hai
  change |(D.logarithm o z).re - P.referenceLog o z.re| ≤ G.error.value z.re at hao
  change |(D.logarithm kr z).re - P.referenceLog kr z.re| ≤ G.error.value z.re at hak
  rw [hzre] at hai hao hak
  have hbi := (Complex.abs_re_le_norm (D.background z i)).trans (hB z hz i)
  have hbo := (Complex.abs_re_le_norm (D.background z o)).trans (hB z hz o)
  have hbk := (Complex.abs_re_le_norm (D.background z kr)).trans (hB z hz kr)
  have hbie := abs_le.mp hbi
  have hboe := abs_le.mp hbo
  have hbke := abs_le.mp hbk
  have haie := abs_le.mp hai
  have haoe := abs_le.mp hao
  have hake := abs_le.mp hak
  linarith [hlogRe, haie.1, haoe.2, hake.2, hbie.2, hboe.1, hbke.1]

end Hilbert16.MixedLayers
