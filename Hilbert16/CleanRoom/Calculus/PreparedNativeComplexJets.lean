import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.PreparedAngularDiskCutoff
import Hilbert16.CleanRoom.Calculus.PreparedAngularDiskJets
import Hilbert16.CleanRoom.Calculus.PreparedLogDiskJets
import Hilbert16.CleanRoom.Calculus.PreparedNativeBackgroundDisk
import Hilbert16.CleanRoom.Calculus.PreparedNativeGapJets
import Hilbert16.CleanRoom.Calculus.PreparedNativeNodeDisks
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
/-! # Common finite jet bounds on the native angular ranges -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Metric Set Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- A finite request has common bounds for all node and signed-gap
jets and the horizontal jets of the actual free scales. The uniform
cutoff and constants precede the selected native flag.
Source: `02-flags.tex:369–407,426–505,508–552`; `04-calculus.tex:46–77`. -/
theorem nativeComplexJets (F : FlagSignature m k) {width M : ℝ} (widthPositive : 0 < width)
    (order : ℕ) :
    ∃ (floor K Kfree : ℝ) (power : ℕ), 1 ≤ floor ∧ 0 < K ∧ 0 < Kfree ∧
      ∀ (P : FreePath F) (D : BandDetermination P) (A : FlagSequence F) (q : ℕ) (B : ℝ) (η : Fin k → ℝ),
        (∀ l, GlobalFreeNodeRule A q P B η l) → P.start < P.anchor - B →
        ∀ u : ℝ, P.anchor - B ≤ u → D.domain = interpolationStrip width →
          (∀ i, AnalyticOnNhd ℂ (D.logarithm i) D.domain) →
          (∀ i, D.background u i = (P.referenceBackground u i : ℂ)) →
          (∀ z ∈ D.domain, ∀ i, ‖D.background z i‖ ≤ M) →
          (∀ i, floor ≤ P.referenceLog i u) →
          (∀ i j, i < j → floor ≤ P.referenceLog i u - P.referenceLog j u) →
          (∀ i c, LeadingChild F i c → F.coefficient i c * P.scale c u / 4 ≤ P.referenceLog i u) →
          (∀ i j, j.val = i.val + 1 → PreparedAdjacentGapScale P i j u) →
          ∀ (band : Fin m) (v : ℝ), |v| ≤ 8 / P.referenceLog band u →
            let z := (u : ℂ) + Complex.I * (v : ℂ)
            z ∈ D.domain → ∀ r : ℕ, r ≤ order →
              (∀ i, band ≤ i → ‖iteratedDeriv r (D.logarithm i) z‖ ≤
                K * P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ power) ∧
              (∀ i j, band ≤ i → i < j →
                let gap := P.referenceLog i u - P.referenceLog j u
                ‖iteratedDeriv r (fun w => D.logarithm i w - D.logarithm j w) z‖ ≤
                  K * gap * (1 + Real.log gap) ^ power) ∧
              ∀ l, band ≤ F.freeNode l →
                ‖realJet r (fun t => Complex.exp (P.freeLog ((t : ℂ) + Complex.I * (v : ℂ)) l)) u‖ ≤
                  Real.exp (Kfree * P.referenceLog (F.freeNode l) u) := by
  classical
  obtain ⟨floor₀, C, order₀, floorPositive, Cpositive, orderPositive, nodes⟩ :=
    nativeNodeDisks F (M := M) widthPositive
  have Cnonnegative := (Real.exp_pos 1).le.trans Cpositive
  obtain ⟨diskFloor, diskOne, diskPay⟩ := preparedAngularDisk_cutoff order₀
  let gap (r : Fin (order + 1)) := nativeGapJets F (M := M) widthPositive Cnonnegative order₀ r orderPositive
  let gapFloor (r : Fin (order + 1)) := (gap r).choose
  let gapBound (r : Fin (order + 1)) := (gap r).choose_spec.choose
  let totalFloor := 1 + ∑ r, max 0 (gapFloor r)
  let totalBound := 1 + ∑ r, max 0 (gapBound r)
  have covers (r : Fin (order + 1)) : gapFloor r ≤ totalFloor := calc
    _ ≤ max 0 (gapFloor r) := le_max_right _ _
    _ ≤ ∑ j, max 0 (gapFloor j) := Finset.single_le_sum (fun j _ => le_max_left _ _) (Finset.mem_univ r)
    _ ≤ _ := by dsimp only [totalFloor]; linarith
  have dominates (r : Fin (order + 1)) : gapBound r ≤ totalBound := calc
    _ ≤ max 0 (gapBound r) := le_max_right _ _
    _ ≤ ∑ j, max 0 (gapBound j) := Finset.single_le_sum (fun j _ => le_max_left _ _) (Finset.mem_univ r)
    _ ≤ _ := by dsimp only [totalBound]; linarith
  let floor := max floor₀ (max diskFloor (max totalFloor (Real.exp (2 / width))))
  let K := max ((order.factorial : ℝ) * C * 2 ^ order) totalBound
  let Kfree := C + (order.factorial : ℝ) * 2 ^ order + (order₀ * order : ℕ)
  let power := (order₀ + 3) * order
  have floorOne : 1 ≤ floor := diskOne.trans ((le_max_left _ _).trans (le_max_right _ _))
  have Cstrict := (Real.exp_pos 1).trans_le Cpositive
  have Kpos : 0 < K := (by dsimp only [totalBound]; positivity : 0 < totalBound).trans_le (le_max_right _ _)
  have KfreePos : 0 < Kfree := by dsimp only [Kfree]; positivity
  refine ⟨floor, K, Kfree, power, floorOne, Kpos, KfreePos, ?_⟩
  intro P D A q B η rules backstep u forward domain analytic realBackground bg rows gaps lead modes band v height
    z hit r rOrder
  let rank : Fin (order + 1) := ⟨r, Nat.lt_succ_of_le rOrder⟩
  let f (i : Fin m) := P.referenceLog i u
  let disk (x : ℝ) := closedBall (u : ℂ) (1 / (1 + Real.log x) ^ order₀)
  have one (i : Fin m) := floorOne.trans (rows i)
  have nBound := nodes P D A q B η rules backstep u forward domain analytic realBackground bg
    (fun l => (le_max_left _ _).trans (rows l)) (fun l j order => (le_max_left _ _).trans (gaps l j order)) lead
  have realOrder (i j : Fin m) (index : i ≤ j) : f j ≤ f i := by
    rcases index.lt_or_eq with before | same
    · exact sub_nonneg.mp ((zero_le_one.trans floorOne).trans (gaps _ _ before))
    · rw [same]
  have fit (i : Fin m) (kept : band ≤ i) :
      z ∈ closedBall (u : ℂ) (1 / (1 + Real.log (f i)) ^ order₀ / 2) := by
    have pay := diskPay (f i) (((le_max_left _ _).trans (le_max_right _ _)).trans (rows i))
    have heightI := height.trans (div_le_div_of_nonneg_left (by norm_num)
      (zero_lt_one.trans_le (one i)) (realOrder _ _ kept))
    exact angularSegment_mem_preparedLogDisk order₀ (one i) (by linarith only [one i])
      (by norm_num : (0 : ℝ) ≤ 8) heightI (by linarith only [pay])
  have room (i : Fin m) : disk (f i) ⊆ D.domain := by
    rw [domain]
    have need : 2 / width ≤ 1 + Real.log (f i) := by
      have size : Real.exp (2 / width) ≤ f i :=
        ((le_max_right totalFloor _).trans ((le_max_right diskFloor _).trans (le_max_right floor₀ _))).trans (rows i)
      have bound := Real.log_le_log (Real.exp_pos (2 / width)) size
      rw [Real.log_exp] at bound
      linarith only [bound]
    exact preparedLogDisk_subset_nativeStrip widthPositive need (one i) orderPositive
  have analyticDisk (i : Fin m) : AnalyticOnNhd ℂ (D.logarithm i) (disk (f i)) :=
    (analytic i).mono (room i)
  refine ⟨?_, ?_, ?_⟩
  · intro i kept
    have h := norm_iteratedDeriv_le_of_preparedLogDisk (one i) Cnonnegative order₀ order
      (analyticDisk i) (nBound i) (fit i kept) r rOrder
    have base : 1 ≤ 1 + Real.log (f i) := by linarith only [Real.log_nonneg (one i)]
    have mon := pow_le_pow_right₀ base (show order₀ * order ≤ power by
      dsimp only [power]
      exact Nat.mul_le_mul_right _ (by omega))
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (one i)))
      mon (pow_nonneg (zero_le_one.trans base) _) (mul_nonneg Kpos.le (zero_le_one.trans (one i))))
  · intro i j kept ij
    have nativeFloor : gapFloor rank ≤ floor :=
      (covers rank).trans ((le_max_left totalFloor _).trans
        ((le_max_right diskFloor _).trans (le_max_right floor₀ _)))
    have bounds := (gap rank).choose_spec.choose_spec.2.2 P D A q B η rules backstep u v forward domain analytic
      realBackground bg (fun i => nativeFloor.trans (rows i))
      (fun i j order => nativeFloor.trans (gaps i j order)) modes nBound band height hit i j kept ij
    let x := f i - f j
    have xOne := floorOne.trans (gaps i j ij)
    have base : 1 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg xOne]
    have exponent : (order₀ + 3) * (rank : ℕ) ≤ power := Nat.mul_le_mul_left _ rOrder
    exact bounds.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right ((dominates rank).trans (le_max_right _ _)) (zero_le_one.trans xOne))
      (pow_le_pow_right₀ base exponent) (pow_nonneg (zero_le_one.trans base) _)
      (mul_nonneg Kpos.le (zero_le_one.trans xOne)))
  · intro l kept
    let i := F.freeNode l
    have atAngular : (Complex.I * (v : ℂ)) + (u : ℂ) * 1 ∈
        closedBall (u : ℂ) (1 / (1 + Real.log (f i)) ^ order₀ / 2) := by
      simpa only [mul_one, add_comm (Complex.I * (v : ℂ))] using fit i kept
    have h := norm_exp_realLineJet_le_of_preparedLogDisk (one i) order₀ order (analyticDisk i)
      (nBound i) atAngular (norm_one) r rOrder
    have visits : ∀ᶠ t : ℝ in 𝓝 u, (t : ℂ) + Complex.I * (v : ℂ) ∈ D.domain := by
      have cont : Continuous (fun t : ℝ => (t : ℂ) + Complex.I * (v : ℂ)) :=
        Complex.continuous_ofReal.add continuous_const
      exact cont.continuousAt.eventually (D.domain_open.mem_nhds hit)
    have localEq : (fun t : ℝ => Complex.exp (P.freeLog ((t : ℂ) + Complex.I * (v : ℂ)) l)) =ᶠ[𝓝 u]
        (fun t : ℝ => Complex.exp (D.logarithm i (Complex.I * (v : ℂ) + (t : ℂ) * 1))) := by
      filter_upwards [visits] with t ht
      rw [mul_one, add_comm (Complex.I * (v : ℂ)), D.free_identity _ ht l]
    have equal : realJet r (fun t : ℝ => Complex.exp (P.freeLog ((t : ℂ) + Complex.I * (v : ℂ)) l)) u =
        realJet r (fun t : ℝ => Complex.exp (D.logarithm i (Complex.I * (v : ℂ) + (t : ℂ) * 1))) u := by
      simpa only [realJet, ← iteratedDeriv_eq_iterate] using localEq.iteratedDeriv_eq r
    rw [equal]
    exact h

#print axioms nativeComplexJets

end Hilbert16.CleanRoom
