import Hilbert16.CleanRoom.Calculus.EnteringCorrectionReads
import Hilbert16.CleanRoom.Calculus.EnteringHorizontalTaylor
/-! # Corrected frame trials through two prescribed columns

Each old frame trial already reads its complex sheet and the high real
jets of the branch at that column. The short entering window pays a
flat correction at a second real input, in one compact ordinary range.
Source: `03-separation.tex:149–172`;
`04-calculus.tex:101–127,695–786,839–869,1077–1086`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff Topology

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁}
  {ι : Type} {A : ControlledPacketTests F b₁ R ι}
  {near near' : Set (ComplexSpace n)} {order : ℕ}

/-- A compact range with an open margin admits the two-column
correction of a late strip selection. This construction uses the finite
jets at the target, independent of how the original strips were served. -/
theorem StripTests.exists_two_column_corrections (O : StripTests n b ι)
    {near box : Set (ComplexSpace n)} (compact : IsCompact box) (opened : IsOpen near) (fit : box ⊆ near)
    (stripRange : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box)
    (narrow : O.width ≤ 1) (N : ℕ) (point : ι → ℂ) (u : ι → ℝ) (curve : ι → ℝ → Space n)
    (height : ∀ i, |(point i).im| ≤ 1) (close : ∀ i, |u i - (point i).re| ≤ 1)
    (modulus : VanishingModulus) (short : ∀ i, |u i - (point i).re| ≤ modulus.value (point i).re)
    {B : ℝ} (B0 : 0 ≤ B)
    (smooth : ∀ i j t, t ∈ uIcc (point i).re (u i) → ContDiffAt ℝ (N + 3 : ℕ) (fun s => curve i s j) t)
    (jets : ∀ i j e, e ≤ N + 2 →
      realJet e (fun s => (curve i s j : ℂ)) (point i).re = realJet e (fun s => (O.reference i s j : ℂ)) (point i).re)
    (bounds : ∀ i j t, t ∈ uIcc (point i).re (u i) → ‖realJet (N + 3) (fun s => (curve i s j : ℂ)) t‖ ≤ B) :
    ∃ (U : ℝ) (box' : Set (ComplexSpace n)), IsCompact box' ∧ box' ⊆ near ∧
      ∀ {κ : Type} (pick : κ → ι), (∀ i, U ≤ (point (pick i)).re) →
        ∃ (ψ : StripCorrections n κ) (μ : VanishingModulus),
          (∀ i, ψ.size i ≤ μ.value (ψ.centre i)) ∧
          (∀ i, MapsTo ((correctedStrips (O.reindex pick) ψ narrow).value i) (interpolationStrip O.width) box') ∧
          (∀ i, (correctedStrips (O.reindex pick) ψ narrow).value i (point (pick i)) = O.value (pick i) (point (pick i))) ∧
          (∀ i, (correctedStrips (O.reindex pick) ψ narrow).reference i (u (pick i)) = curve (pick i) (u (pick i))) ∧
          ∀ i j e, e < N → realJet e (fun t => ((correctedStrips (O.reindex pick) ψ narrow).reference i t j : ℂ)) (point (pick i)).re =
            realJet e (fun t => (O.reference (pick i) t j : ℂ)) (point (pick i)).re := by
  obtain ⟨margin, margin0, marginIn⟩ := compact.exists_cthickening_subset_open opened fit
  let room := Metric.cthickening margin box
  let K := flatConstant N * (n * (Real.exp 1 * (B + max 0 (O.jetBound (N + 3)))))
  have K0 : 0 ≤ K := mul_nonneg (flatConstant_nonneg _) (by positivity)
  let μ : VanishingModulus := ⟨fun t => K * modulus.value t, fun t => mul_nonneg K0 (modulus.nonnegative t),
    by simpa only [mul_zero] using modulus.tends_zero.const_mul K⟩
  obtain ⟨U, late⟩ := eventually_atTop.mp (μ.tends_zero.eventually (gt_mem_nhds margin0))
  refine ⟨U, room, compact.cthickening, marginIn, fun {κ} pick big => ?_⟩
  let O₀ := O.reindex pick
  have width : O₀.width ≤ 1 := narrow
  obtain ⟨ψ, centre, small, exactTarget, exactColumn, preserved⟩ := horizontalPointStrips_of_real_jets O₀ width N
    (fun i => (point (pick i)).re) (fun i => u (pick i)) (fun i => (point (pick i)).im) (fun i => curve (pick i))
    (fun i => height (pick i)) (fun i => close (pick i)) B0 (fun i => smooth (pick i))
    (fun i => jets (pick i)) (fun i => bounds (pick i))
  have amplitude (i : κ) : ψ.size i ≤ μ.value (ψ.centre i) := by
    rw [centre]
    exact (small i).trans (mul_le_mul_of_nonneg_left (short (pick i)) K0)
  have range (i : κ) : MapsTo ((correctedStrips O₀ ψ width).value i) (interpolationStrip O₀.width) room := by
    intro z hz
    apply Metric.mem_cthickening_of_dist_le _ (O₀.value i z) margin _ (stripRange (pick i) hz)
    have imag : |z.im| ≤ 2 := by change |z.im| < O₀.width at hz; linarith
    rw [dist_eq_norm, correctedStrips_value, add_sub_cancel_left]
    refine ((pi_norm_le_iff_of_nonneg (ψ.size_nonneg i)).mpr fun j => ?_).trans ((amplitude i).trans ?_)
    · exact (ψ.decay i j z imag).trans (mul_le_of_le_one_right (ψ.size_nonneg i)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (z.re - ψ.centre i)])))
    · rw [centre]
      exact (late _ (big i)).le
  refine ⟨ψ, μ, amplitude, range, fun i => ?_, fun i => ?_, preserved⟩
  · have target := exactTarget i
    rwa [mul_comm Complex.I, Complex.re_add_im] at target
  · let O' := correctedStrips O₀ ψ width
    have eq := exactColumn i
    change O'.value i (u (pick i)) = fun j => (curve (pick i) (u (pick i)) j : ℂ) at eq
    rw [O'.real_value i (u (pick i))] at eq
    exact funext fun j => Complex.ofReal_injective (congrFun eq j)

end Hilbert16.CleanRoom
