import Hilbert16.AdditiveA.InfiniteConstruction
import Hilbert16.AdditivePrimitives.RadialEstimates
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.FormalRadialWordJet
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteWordJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.NormalizedRadialPrimitives
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialWordPartial
import Hilbert16.Blueprint.PrimitiveModels
/-! # Inner bounds of infinite jets from the finite-to-infinite replacement -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.AdditivePrimitives
open scoped Topology

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} {C : RadialSlowCoefficients A B D}

private theorem le_of_forall_large_inverse_add {a b K s : ℝ} (hK : 0 < K)
    (h : ∀ R : ℝ, s < R → a ≤ b + K * R⁻¹) : a ≤ b := by
  by_contra hab
  have hba : b < a := lt_of_not_ge hab
  have hd : 0 < a - b := sub_pos.mpr hba
  obtain ⟨n, hn⟩ := exists_nat_gt (max s (K / (a - b)))
  have hn' : max s (K / (a - b)) < (n : ℝ) := hn
  have hs : s < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn'
  have hratio : K / (a - b) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn'
  have hn0 : 0 < (n : ℝ) := lt_trans (div_pos hK hd) hratio
  have hmul : K < (n : ℝ) * (a - b) := (div_lt_iff₀ hd).1 hratio
  have hfrac : K / (n : ℝ) < a - b :=
    (div_lt_iff₀ hn0).2 (by nlinarith [hmul])
  have hsmall : K * (n : ℝ)⁻¹ < a - b := by
    simpa [div_eq_mul_inv] using hfrac
  have hlarge := h (n : ℝ) hs
  linarith

/- Proof sketch. Fix the data and `z`; put `y = zeroPositiveArguments S z`, which lies in
`C.box R` for every `R` (`zeroPos_mem_box`), and `c = (radialPower (slowWordDegree …) q)⁻¹`.
Jets commute with the constant factor and with the difference
(`complexProfileJet_sub`, `RadialEstimates.lean:514`, plus the analogous constant-multiple
fact; analyticity from `Y.analytic` and `analyticOnNhd_radialWordPartial`), so
`Y.inner_bound` gives `‖c · jet word (Y.value i k q R q) y‖ ≤ Y.constant · q^weight` and
`Y.inner_remainder` gives `‖c · (jet Y - formalRadialWordJet B i k J word q q z)‖ ≤
Y.constant^(J+1) J! q^(weight - J)` (the formal jet is by definition the jet of
`radialWordPartial` at `y`). With `hrep 1`: for all `R > 4q`, the target norm is at most
the bound plus `K / R`; let `R → ∞` (`le_of_forall_pos_lt_add` or `ge_of_tendsto`). -/
/-- Jets with arbitrary power accuracy against the finite outer
normalizations inherit their normalized inner bounds and Gevrey remainders.
Source: `06-additive.tex:995–1002`. -/
theorem inner_of_replacement (Y : NormalizedRadialPrimitives C) (V : InfiniteWordJets S p)
    (hrep : ∀ N : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ i k word q R z, i ≤ k → k ≤ length → word.length ≤ D →
      C.threshold < q → 4 * q < R → z ∈ C.zeroProfileBox →
      ‖(radialPower (slowWordDegree A.degree i k) q)⁻¹ *
        (complexProfileJet word (Y.value i k q R q) (zeroPositiveArguments S z) -
          V i k word q q z)‖ ≤ K * (R ^ N)⁻¹) :
    (∀ i k word q z, i ≤ k → k ≤ length → word.length ≤ D →
      C.threshold < q → z ∈ C.zeroProfileBox →
      ‖(radialPower (slowWordDegree A.degree i k) q)⁻¹ * V i k word q q z‖ ≤
        Y.constant * Real.rpow q (radialJetWeight S word : ℝ)) ∧
    (∀ i k word q (J : ℕ) z, i ≤ k → k ≤ length → word.length ≤ D →
      C.threshold < q → 1 ≤ J → (J : ℝ) ≤ Y.cutoff * q → z ∈ C.zeroProfileBox →
      ‖(radialPower (slowWordDegree A.degree i k) q)⁻¹ *
        (V i k word q q z - formalRadialWordJet B i k J word q q z)‖ ≤
        Y.constant ^ (J + 1) * (J.factorial : ℝ) *
          Real.rpow q ((radialJetWeight S word : ℝ) - (J : ℝ))) := by
  obtain ⟨K, hK, hclose⟩ := hrep 1
  have hU (R : ℝ) : IsOpen (C.box R) := isOpen_coefBox C R
  constructor
  · intro i k word q z hik hk hword hq hz
    let y := zeroPositiveArguments S z
    let c := (radialPower (slowWordDegree A.degree i k) q)⁻¹
    have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
    apply le_of_forall_large_inverse_add (s := 4 * q) hK
    intro R hR
    have hqR : q ≤ R := by linarith
    have hy : y ∈ C.box R := zeroPos_mem_box C hz R
    have hY : AnalyticOnNhd ℂ (Y.value i k q R q) (C.box R) :=
      Y.analytic i k q R q hik hk hq hR ⟨le_rfl, hqR⟩
    have hjetmul := complexProfileJet_const_mul (hU R) hY c word y hy
    have hinner := Y.inner_bound i k q R word y hik hk hq hR hword hy
    rw [hjetmul] at hinner
    have hrepR := hclose i k word q R z hik hk hword hq hR hz
    have hrepR' :
        ‖c * (complexProfileJet word (Y.value i k q R q) y - V i k word q q z)‖ ≤
          K * R⁻¹ := by
      simpa [c, pow_one] using hrepR
    have htarget :
        ‖c * V i k word q q z‖ ≤
          Y.constant * Real.rpow q (radialJetWeight S word : ℝ) + K * R⁻¹ := by
      calc
        ‖c * V i k word q q z‖ =
            ‖(c * complexProfileJet word (Y.value i k q R q) y) -
              (c * (complexProfileJet word (Y.value i k q R q) y - V i k word q q z))‖ := by
                congr 1 <;> ring
        _ ≤ ‖c * complexProfileJet word (Y.value i k q R q) y‖ +
              ‖c * (complexProfileJet word (Y.value i k q R q) y - V i k word q q z)‖ :=
                norm_sub_le _ _
        _ ≤ Y.constant * Real.rpow q (radialJetWeight S word : ℝ) + K * R⁻¹ :=
              add_le_add hinner hrepR'
    simpa [c, y] using htarget
  · intro i k word q J z hik hk hword hq hJ hcut hz
    let y := zeroPositiveArguments S z
    let c := (radialPower (slowWordDegree A.degree i k) q)⁻¹
    have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
    apply le_of_forall_large_inverse_add (s := 4 * q) hK
    intro R hR
    have hqR : q ≤ R := by linarith
    have hy : y ∈ C.box R := zeroPos_mem_box C hz R
    have hY : AnalyticOnNhd ℂ (Y.value i k q R q) (C.box R) :=
      Y.analytic i k q R q hik hk hq hR ⟨le_rfl, hqR⟩
    have hP : AnalyticOnNhd ℂ (radialWordPartial B i k J q q) (C.box R) :=
      analyticOnNhd_radialWordPartial C hik hk J hq0 le_rfl hqR
    have hjetmul := complexProfileJet_const_mul (hU R) (hY.sub hP) c word y hy
    simp only [Pi.sub_apply] at hjetmul
    have hjetsub := complexProfileJet_sub (hU R) hY hP word hy
    have hsubfun : (fun x => Y.value i k q R q x - radialWordPartial B i k J q q x) =
        Y.value i k q R q - radialWordPartial B i k J q q := rfl
    rw [hsubfun] at hjetsub
    have hrem := Y.inner_remainder i k q R word J y hik hk hq hR hword hJ hcut hy
    change ‖complexProfileJet word (fun x => c *
      (Y.value i k q R q x - radialWordPartial B i k J q q x)) y‖ ≤ _ at hrem
    rw [hjetmul, hjetsub] at hrem
    have hrem' :
        ‖c * (complexProfileJet word (Y.value i k q R q) y -
          formalRadialWordJet B i k J word q q z)‖ ≤
          Y.constant ^ (J + 1) * (J.factorial : ℝ) *
            Real.rpow q ((radialJetWeight S word : ℝ) - (J : ℝ)) := by
      simpa [formalRadialWordJet, y] using hrem
    have hrepR := hclose i k word q R z hik hk hword hq hR hz
    have hrepR' :
        ‖c * (complexProfileJet word (Y.value i k q R q) y - V i k word q q z)‖ ≤
          K * R⁻¹ := by
      simpa [c, pow_one] using hrepR
    have htarget :
        ‖c * (V i k word q q z - formalRadialWordJet B i k J word q q z)‖ ≤
          Y.constant ^ (J + 1) * (J.factorial : ℝ) *
            Real.rpow q ((radialJetWeight S word : ℝ) - (J : ℝ)) + K * R⁻¹ := by
      calc
        ‖c * (V i k word q q z - formalRadialWordJet B i k J word q q z)‖ =
            ‖(c * (complexProfileJet word (Y.value i k q R q) y -
                formalRadialWordJet B i k J word q q z)) -
              (c * (complexProfileJet word (Y.value i k q R q) y - V i k word q q z))‖ := by
                congr 1 <;> ring
        _ ≤ ‖c * (complexProfileJet word (Y.value i k q R q) y -
                formalRadialWordJet B i k J word q q z)‖ +
              ‖c * (complexProfileJet word (Y.value i k q R q) y - V i k word q q z)‖ :=
                norm_sub_le _ _
        _ ≤ Y.constant ^ (J + 1) * (J.factorial : ℝ) *
              Real.rpow q ((radialJetWeight S word : ℝ) - (J : ℝ)) + K * R⁻¹ :=
              add_le_add hrem' hrepR'
    simpa [c, y] using htarget

end Hilbert16.AdditiveA
