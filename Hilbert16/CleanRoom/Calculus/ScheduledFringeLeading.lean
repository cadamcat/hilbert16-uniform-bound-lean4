import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ScheduledFringePhase
import Hilbert16.CleanRoom.Calculus.ScheduledFringeRatio
import Hilbert16.CleanRoom.Calculus.ScheduledFringeRoom
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.OuterPhase
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SourceGeometry
/-! # The leading child of a large cutoff logarithm

The positive leading coefficient pays a fixed fraction of
the mass of the real equation. On the extension the cosine
of every retained scale is at least the reciprocal speed
of the preceding band.
Source: `03-separation.tex:379–411,959–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {i : ι} {s : Bool} {j q r l : Fin m} {M δ : ℝ} {z : ℂ}

private theorem leadingScale (h : FringePhase (A.test i).geometry s j q z.re M)
    (big : 1026 ≤ M) (later : q ≤ l) (low : ((A.test i).geometry.room s j).good z.re ≤ signedHeight s z)
    (width : signedHeight s z ≤ ((A.test i).geometry.room s j).good z.re +
      256 / (A.test i).path.rate j z.re ^ 2) :
    let T := A.test i
    Real.exp (T.path.referenceLog l z.re) ≤ Real.exp 1 * T.path.rate j z.re *
      ((T.geometry.determination s q).scale l z).re := by
  intro T
  have inside := (h.room low width).1
  rw [atHeight_signedHeight] at inside
  let L := (T.geometry.determination s q).logarithm l z
  have lower : T.path.referenceLog l z.re ≤ 1 + L.re := by
    have le := (abs_le.mp (T.geometry.angular_real s q l z later inside)).1
    unfold L
    linarith [h.accurate]
  have high := h.cosineHigh later low (h.belowGood width).le width
  unfold phaseCos at high
  rw [atHeight_signedHeight] at high
  have angle : 1 ≤ T.path.rate j z.re * Real.cos L.im := by
    rw [mul_comm, ← div_le_iff₀ (h.positive j)]
    exact (div_le_div_of_nonneg_right (by linarith : 1 ≤ M) (h.positive j).le).trans
      ((le_add_of_nonneg_left (one_div_pos.mpr (h.positive q)).le).trans high.le)
  refine (Real.exp_le_exp.mpr lower).trans ?_
  rw [Real.exp_add, BandDetermination.scale, Complex.exp_re]
  exact (le_mul_of_one_le_right (by positivity : 0 ≤ Real.exp 1 * Real.exp L.re) angle).trans_eq
    (by unfold L; ring)

set_option maxHeartbeats 1500000 in
theorem fringeLeading (h : FringePhase (A.test i).geometry s j q z.re M) (big : 1026 ≤ M)
    (low : ((A.test i).geometry.room s j).good z.re ≤ signedHeight s z)
    (width : signedHeight s z ≤ ((A.test i).geometry.room s j).good z.re +
      256 / (A.test i).path.rate j z.re ^ 2)
    (ordered : Antitone (fun l => (A.test i).path.referenceLog l z.re))
    (strip : |z.im| ≤ 1) (pos : 0 < δ)
    (small : (2 * Real.exp 2) ^ 2 * (A.test i).geometry.error.value z.re ≤ δ)
    (coef : ∀ a c, 0 < F.coefficient a c → δ * (∑ l, |F.coefficient a l|) ≤ F.coefficient a c / 2)
    (dep : r ∉ Set.range F.freeNode) (clean : ∀ l, l < q → F.coefficient r l = 0) :
    let T := A.test i
    δ * (T.path.referenceLog r z.re - A.commonBound) ≤ Real.exp 1 * T.path.rate j z.re *
      ((((T.geometry.determination s q).logarithm r z).re) + (R.taylorOrder + 2 : ℝ) * A.commonBound) := by
  intro T
  obtain ⟨c, _, positive, prior⟩ := F.leading r dep
  have later : q ≤ c := le_of_not_gt fun lt => positive.ne' (clean c lt)
  have inside := (h.room low width).1
  rw [atHeight_signedHeight] at inside
  let x (l : Fin m) := ((T.geometry.determination s q).scale l z).re
  have nonneg (l) (hl : c ≤ l) : 0 ≤ x l :=
    (scale_re_pos_on_band T.geometry (later.trans hl) inside).le
  have sum := affine_sum_ge_half_leading (F.coefficient r) x c pos.le prior nonneg
    (fun l lt => (h.ratio big later lt low width).trans
      (mul_le_mul_of_nonneg_right small (nonneg c le_rfl))) (coef r c positive)
  have bg := (Complex.abs_re_le_norm _).trans (controlled_background_norm_le A (r := r) inside strip)
  have main := dependent_referenceLog_le_exp_leading A (sign := s) (j := q) h.past dep prior ordered
  have speed := h.positive j
  let a := Real.exp 1 * T.path.rate j z.re
  have a0 : 0 < a := mul_pos (Real.exp_pos _) speed
  have total : F.coefficient r c / 2 * x c ≤
      ((T.geometry.determination s q).logarithm r z).re + (R.taylorOrder + 2 : ℝ) * A.commonBound := by
    rw [dependent_real_equation T.geometry inside dep]
    unfold x at *
    linarith only [sum, (abs_le.mp bg).1]
  calc
    _ ≤ δ * ((∑ l, |F.coefficient r l|) * Real.exp (T.path.referenceLog c z.re)) :=
      mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr main) pos.le
    _ = (δ * ∑ l, |F.coefficient r l|) * Real.exp (T.path.referenceLog c z.re) := by ring
    _ ≤ (F.coefficient r c / 2) * (a * x c) :=
      mul_le_mul (coef r c positive) (leadingScale h big later low width) (Real.exp_pos _).le (by positivity)
    _ = a * (F.coefficient r c / 2 * x c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left total a0.le

#print axioms fringeLeading

end Hilbert16.CleanRoom.Route
