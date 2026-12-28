import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialGoodAngularDisplacement
import Hilbert16.ChartRoomContinuation.PointwiseLogPerturbation
import Hilbert16.PackageProofs.RetainedContours.Construction.GoodUnique
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.GoodPhase
/-! # Good-contour displacement from the background difference -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- At matched real logs and rates, a componentwise background bound at the
old good point bounds the increase in the good height. The comparison uses
the new determination on its broad angular range.
Source: `02-flags.tex:581–619,735–760`, `04-calculus.tex:795–812`. -/
theorem initialBand_good_height_le_of_background_difference
    {m k : ℕ} {F : FlagSignature m k} {P P' : FreePath F}
    {D : Bool → Fin m → BandDetermination P'} {N : ℕ} {width start : ℝ}
    (G : AngularGeometry P) (H : AngularGeometry P') (estimates : PathEstimates P' D N width start)
    (determination : ∀ sign j, H.determination sign j = D sign j) (widthLarge : 4 ≤ width)
    (sign : Bool) (j : Fin m) {u : ℝ} (pathLate : start < u)
    (oldLate : G.commonStart < u) (newLate : H.commonStart < u)
    (angle : G.epsilon j = H.epsilon j) (rate : P.rate j u = P'.rate j u)
    (reference : ∀ l, j ≤ l → P'.referenceLog l u = P.referenceLog l u)
    (oldError : G.error.value u ≤ 1 / 2) (newError : H.error.value u ≤ 1 / 2)
    (pathError : estimates.error.value u ≤ 1 / 2) (freeLog : P'.freeLog = P.freeLog)
    (rateOne : ∀ l, j ≤ l → 1 ≤ P.rate l u)
    {K B : ℝ} (Knonneg : 0 ≤ K) (Bnonneg : 0 ≤ B)
    (weighted : ∀ i, j ≤ i → i ∉ range F.freeNode →
      ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l u) * P.rate l u) ≤ K * P.rate i u)
    (background : ∀ i, j ≤ i → i ∉ range F.freeNode →
      let z := atHeight sign u ((G.room sign j).good u)
      ‖(D sign j).background z i - (G.determination sign j).background z i‖ ≤ B) :
    (H.room sign j).good u ≤ (G.room sign j).good u + 2 * (1 + Real.exp 1 * K) ^ m * B := by
  let a := (G.room sign j).good u
  let z := atHeight sign u a
  have real : z.re = u := atHeight_re sign u a
  have roomLate : (G.room sign j).start < u := by rwa [G.common_start]
  have oldRoom : z ∈ (G.room sign j).domain :=
    Hilbert16.Separation.good_height_mem_band (G.room sign j) roomLate
  obtain ⟨positive, narrow, _, _, _⟩ :=
    good_contour_facts G (D := G.determination) (fun _ _ => rfl) sign j oldLate oldError
  have ratePositive := rate_pos estimates j pathLate
  have broad : Real.pi / P'.rate j u < width / P'.rate j u :=
    div_lt_div_of_pos_right (by linarith [Real.pi_lt_four]) ratePositive
  have newRange : z ∈ angularRange P' j width start := by
    refine (mem_angularRange_atHeight sign).mpr ⟨pathLate, ?_⟩
    rw [abs_of_pos (show 0 < a from positive)]
    exact (rate ▸ narrow).trans broad
  have realParts (l : Fin m) (jl : j ≤ l) :
      ((D sign j).logarithm l z).re ≤ P.referenceLog l z.re + 1 ∧
      ((G.determination sign j).logarithm l z).re ≤ P.referenceLog l z.re + 1 := by
    have newReal := (abs_le.mp (estimates.angular_real sign j l z jl newRange)).2
    have oldReal := (abs_le.mp (G.angular_real sign j l z jl oldRoom)).2
    rw [real, reference l jl] at newReal
    rw [real] at oldReal ⊢
    constructor <;> linarith
  have logBound := logarithm_sub_le_of_weighted_children (G.determination sign j) (D sign j)
    (G.domain_inside sign j oldRoom) (estimates.determination_domain sign j newRange)
    (congrFun freeLog z) j realParts (by simpa only [real] using rateOne)
    Knonneg Bnonneg (by simpa only [real] using weighted) background j le_rfl
  let x := (D sign j).logarithm j z - (G.determination sign j).logarithm j z
  have phase : th (G.determination sign j) sign j u a - th (D sign j) sign j u a ≤ ‖x‖ := by
    have absPhase : |th (G.determination sign j) sign j u a - th (D sign j) sign j u a| = |x.im| := by
      unfold th lg x
      rw [← mul_sub, abs_mul, abs_lateralSign, one_mul, Complex.sub_im, abs_sub_comm]
    exact (le_abs_self _).trans (absPhase.le.trans (Complex.abs_im_le_norm x))
  apply initialBand_good_height_le_on_angular_range G H estimates determination widthLarge
    sign j pathLate oldLate newLate angle rate oldError newError pathError (by positivity)
  have logBound' : ‖x‖ ≤ (1 + Real.exp 1 * K) ^ m * P'.rate j u * B := by
    simpa only [real, rate] using logBound
  exact phase.trans (logBound'.trans_eq (by ring))

#print axioms initialBand_good_height_le_of_background_difference

end Hilbert16.FramePolynomial.ChartRoomAssembly
