import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CorrectedStrips
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # The real background at a corrected trial point

Matching the finite ordinary jets of a strip preserves the background jets
of its real chart input. The compact ordinary range permits a uniform
width for the correction. Source: `04-calculus.tex:46–77,101–127,663–709,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ContDiff Topology

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁}
  {ι : Type} {near box : Set (ComplexSpace n)} {order : ℕ}

/-- A fixed compact range in an open room admits uniformly small strip corrections. -/
theorem StripTests.correction_room (O : StripTests n b ι)
    (compact : IsCompact box) (range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box)
    (opened : IsOpen near) (fit : box ⊆ near) :
    ∃ margin : ℝ, 0 < margin ∧ ∃ room : Set (ComplexSpace n),
      IsCompact room ∧ room ⊆ near ∧ ∀ (ψ : StripCorrections n ι) (narrow : O.width ≤ 1),
        (∀ i, ψ.size i ≤ margin) → ∀ i,
          MapsTo ((correctedStrips O ψ narrow).value i) (interpolationStrip O.width) room := by
  obtain ⟨margin, positive, small⟩ := compact.exists_cthickening_subset_open opened fit
  refine ⟨margin, positive, Metric.cthickening margin box, compact.cthickening, small,
    fun ψ narrow bound i z hz => ?_⟩
  apply Metric.mem_cthickening_of_dist_le _ (O.value i z) margin _ (range i hz)
  have h : |z.im| ≤ 2 := by
    change |z.im| < O.width at hz
    linarith
  rw [dist_eq_norm, correctedStrips_value, add_sub_cancel_left]
  refine ((pi_norm_le_iff_of_nonneg (ψ.size_nonneg i)).mpr fun j => ?_).trans (bound i)
  exact (ψ.decay i j z h).trans (mul_le_of_le_one_right (ψ.size_nonneg i)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (z.re - ψ.centre i)])))

/-- The corrected path lies in the product room wherever the earlier free path lies in the
free domain and the corrected strip lies in the ordinary room. -/
theorem StripTests.corrected_real_room (O : StripTests n b ι) (ψ : StripCorrections n ι) (narrow : O.width ≤ 1)
    (range : ∀ i, MapsTo ((correctedStrips O ψ narrow).value i) (interpolationStrip O.width) box)
    (ordinary : ∀ x ∈ box, (fun j => (x j).re) ∈ C.ordinaryDomain)
    {i : ι} {P : FreePath F} {t : ℝ} (old : freePathInput P (O.reference i) t ∈ C.realDomain) :
    freePathInput P ((correctedStrips O ψ narrow).reference i) t ∈ C.realDomain := by
  let S := correctedStrips O ψ narrow
  have fit := ordinary _ (range i (S.onStrip t))
  rw [S.real_value i t] at fit
  refine (C.real_domain_product _).mpr ⟨?_, ?_⟩
  · simpa only [freePathInput, Fin.append_left, Complex.ofReal_re] using fit
  · simpa only [freePathInput, Fin.append_right] using ((C.real_domain_product _).mp old).2

/-- At the target column a correction which preserves the real jets preserves the chart
background jets. This applies to strips controlled on the original anchor windows. -/
theorem StripTests.background_jets_eq (O S : StripTests n b ι) {T : PacketTest F n₁ b₁ R}
    {i : ι} {t : ℝ} (cut : T.workingAnchor - R.backstep < t)
    (room : freePathInput T.path (S.reference i) t ∈ C.realDomain)
    (jets : ∀ e, e ≤ order → ∀ j,
      realJet e (fun s => (S.reference i s j : ℂ)) t = realJet e (fun s => (O.reference i s j : ℂ)) t)
    (l : Fin m) (a : ℕ) (ha : a ≤ order) :
    realJet a (fun s => (C.realBackgroundFunction (freePathInput T.path (S.reference i) s) l : ℂ)) t =
      realJet a (fun s => (C.realBackgroundFunction (freePathInput T.path (O.reference i) s) l : ℂ)) t := by
  have smooth (O' : StripTests n b ι) : ContDiffAt ℝ order (freePathInput T.path (O'.reference i)) t :=
    freePathInput_contDiffAt T C.firstBand C.firstBand_zero cut (O'.reference_contDiffAt i order t)
  have same (e : ℕ) (he : e ≤ order) (j : Fin (n + k)) :
      realJet e (fun s => (freePathInput T.path (S.reference i) s j : ℂ)) t =
        realJet e (fun s => (freePathInput T.path (O.reference i) s j : ℂ)) t := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [freePathInput, Fin.append_left] using jets e he j
    · simp only [freePathInput, Fin.append_right]
  let L : Space m →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj l)
  have outer : ContDiffAt ℝ order (fun x => L (C.realBackgroundFunction x))
      (freePathInput T.path (S.reference i) t) :=
    L.contDiff.comp_contDiffAt _ (C.realBackground_analytic _ room).contDiffAt
  exact realJet_comp_eq (smooth S) (smooth O) outer same a ha

#print axioms StripTests.correction_room
#print axioms StripTests.corrected_real_room
#print axioms StripTests.background_jets_eq

end Hilbert16.CleanRoom
