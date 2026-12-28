import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.LeftHeights
import Hilbert16.Separation.ReadinessClosure
/-!
Real-rate transport in the reference logarithmic coordinate. The small
second-rate bound controls the logarithmic rate derivative, and derivative
monotonicity integrates it without constructing an inverse coordinate.
Absolute coordinate errors preserve a fixed slack on a one-unit left
extension. Source: §3, lines 1017–1031.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Smooth reference logarithms give differentiable actual real rates. -/
theorem differentiable_path_rate (P : FreePath F) (j : Fin m) :
    Differentiable ℝ (P.rate j) := by
  have h : ContDiff ℝ 2 (P.referenceLog j) := (P.referenceLog_smooth j).of_le (by simp)
  exact h.differentiable_deriv_two

/-- The actual logarithmic-rate derivative is small relative to the
reference logarithm's derivative. -/
theorem abs_deriv_log_path_rate_le (geometry : AngularGeometry P) (j : Fin m)
    {u : ℝ} (hu : geometry.commonStart < u) :
    |deriv (fun v => Real.log (P.rate j v)) u| ≤ geometry.error.value u * P.rate j u := by
  have hroom : (geometry.room true j).start < u := by rwa [geometry.common_start]
  have hrate := geometry.rates_positive true j u hroom
  have hsecond := geometry.second_rate_small true j j u hroom
  rw [((differentiable_path_rate P j u).hasDerivAt.log hrate.ne').deriv,
    abs_div, abs_of_pos hrate]
  apply (div_le_iff₀ hrate).mpr
  nlinarith only [hsecond]

/-- On a closed real interval the actual log-rate variation is paid by
the reference-logarithm variation. No interval readiness is assumed. -/
theorem abs_log_path_rate_sub_le (geometry : AngularGeometry P) (j : Fin m)
    {a b η : ℝ} (ha : geometry.commonStart < a) (hab : a ≤ b)
    (herror : ∀ u ∈ Icc a b, geometry.error.value u ≤ η) :
    |Real.log (P.rate j b) - Real.log (P.rate j a)| ≤
      η * (P.referenceLog j b - P.referenceLog j a) := by
  have hstart (u : ℝ) (hu : u ∈ Icc a b) : geometry.commonStart < u := ha.trans_le hu.1
  have hrate (u : ℝ) (hu : u ∈ Icc a b) : 0 < P.rate j u :=
    geometry.rates_positive true j u (by rw [geometry.common_start]; exact hstart u hu)
  have hlog (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivAt (fun v => Real.log (P.rate j v))
        (deriv (fun v => Real.log (P.rate j v)) u) u :=
    ((differentiable_path_rate P j u).hasDerivAt.log (hrate u hu).ne').differentiableAt.hasDerivAt
  have href (u : ℝ) : HasDerivAt (P.referenceLog j) (P.rate j u) u :=
    ((P.referenceLog_smooth j).differentiable (by simp) u).hasDerivAt
  have hlogcont : ContinuousOn (fun u => Real.log (P.rate j u)) (Icc a b) :=
    fun u hu => (hlog u hu).continuousAt.continuousWithinAt
  have hrefcont : ContinuousOn (P.referenceLog j) (Icc a b) :=
    (P.referenceLog_smooth j).continuous.continuousOn
  have hbound (u : ℝ) (hu : u ∈ Icc a b) :
      |deriv (fun v => Real.log (P.rate j v)) u| ≤ η * P.rate j u :=
    (abs_deriv_log_path_rate_le geometry j (hstart u hu)).trans
      (mul_le_mul_of_nonneg_right (herror u hu) (hrate u hu).le)
  have hanti : AntitoneOn (fun u => Real.log (P.rate j u) - η * P.referenceLog j u) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (hlogcont.sub (continuousOn_const.mul hrefcont))
      (fun u hu => ((hlog u (interior_subset hu)).sub ((href u).const_mul η)).hasDerivWithinAt)
    intro u hu
    linarith only [(abs_le.mp (hbound u (interior_subset hu))).2]
  have hmono : MonotoneOn (fun u => Real.log (P.rate j u) + η * P.referenceLog j u) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (hlogcont.add (continuousOn_const.mul hrefcont))
      (fun u hu => ((hlog u (interior_subset hu)).add ((href u).const_mul η)).hasDerivWithinAt)
    intro u hu
    linarith only [(abs_le.mp (hbound u (interior_subset hu))).1]
  have hupper := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hlower := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  exact abs_le.mpr ⟨by linarith only [hlower], by linarith only [hupper]⟩

/-- The same estimate holds in either real direction on the actual
unordered interval between the two endpoints. -/
theorem abs_log_path_rate_sub_le_abs_referenceLog_sub (geometry : AngularGeometry P)
    (j : Fin m) {u v η : ℝ} (hu : geometry.commonStart < u) (hv : geometry.commonStart < v)
    (herror : ∀ w ∈ uIcc u v, geometry.error.value w ≤ η) :
    |Real.log (P.rate j v) - Real.log (P.rate j u)| ≤
      η * |P.referenceLog j v - P.referenceLog j u| := by
  rcases le_total u v with huv | hvu
  · have h := abs_log_path_rate_sub_le geometry j hu huv (by simpa only [uIcc_of_le huv] using herror)
    have href := (strictMonoOn_referenceLog geometry j).monotoneOn hu.le hv.le huv
    simpa only [abs_of_nonneg (sub_nonneg.mpr href)] using h
  · have h := abs_log_path_rate_sub_le geometry j hv hvu (by simpa only [uIcc_of_ge hvu] using herror)
    have href := (strictMonoOn_referenceLog geometry j).monotoneOn hv.le hu.le hvu
    rw [abs_sub_comm (Real.log (P.rate j u)) (Real.log (P.rate j v))] at h
    rw [abs_sub_comm (P.referenceLog j v) (P.referenceLog j u),
      abs_of_nonneg (sub_nonneg.mpr href)]
    exact h

/-- Exponentiating the actual log-rate comparison gives transport of
the positive rates themselves, with no inverse reference map. -/
theorem path_rate_le_mul_exp_abs_referenceLog_sub (geometry : AngularGeometry P)
    (j : Fin m) {u v η : ℝ} (hu : geometry.commonStart < u) (hv : geometry.commonStart < v)
    (herror : ∀ w ∈ uIcc u v, geometry.error.value w ≤ η) :
    P.rate j v ≤ P.rate j u * Real.exp (η * |P.referenceLog j v - P.referenceLog j u|) := by
  have hrateu := geometry.rates_positive true j u (by rwa [geometry.common_start])
  have hratev := geometry.rates_positive true j v (by rwa [geometry.common_start])
  have hlog := (abs_le.mp (abs_log_path_rate_sub_le_abs_referenceLog_sub geometry j hu hv herror)).2
  have h := Real.exp_le_exp.mpr hlog
  rw [Real.exp_sub, Real.exp_log hratev, Real.exp_log hrateu] at h
  simpa only [mul_comm] using (div_le_iff₀ hrateu).mp h

/-- Absolute coordinate errors and one unit of left extension cost only
a fixed additive slack in a forward exponential comparison. -/
theorem abs_reference_sub_le_forward_coordinate {f₀ f X₀ X ε₀ ε : ℝ}
    (hx : X₀ - 1 ≤ X) (h₀ : |f₀ - X₀| ≤ ε₀) (h : |f - X| ≤ ε) :
    |f - f₀| ≤ X - X₀ + (2 + ε₀ + ε) := by
  have hX : |X - X₀| ≤ X - X₀ + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ = |(f - X) + (X - X₀) + (X₀ - f₀)| := by congr 1; ring
    _ ≤ |f - X| + |X - X₀| + |X₀ - f₀| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ε + (X - X₀ + 2) + ε₀ := add_le_add (add_le_add h hX) (by rwa [abs_sub_comm])
    _ = _ := by ring

/-- Actual rate transport transfers to an approximate rectangle coordinate.
The error and left-extension slack precede every choice of harmonic weight. -/
theorem path_rate_le_mul_exp_of_coordinate_approximation (geometry : AngularGeometry P)
    (j : Fin m) {u v η X₀ X ε₀ ε : ℝ}
    (hu : geometry.commonStart < u) (hv : geometry.commonStart < v) (hη : 0 ≤ η)
    (herror : ∀ w ∈ uIcc u v, geometry.error.value w ≤ η)
    (hx : X₀ - 1 ≤ X) (h₀ : |P.referenceLog j u - X₀| ≤ ε₀)
    (h : |P.referenceLog j v - X| ≤ ε) :
    P.rate j v ≤ P.rate j u * Real.exp (η * (X - X₀) + η * (2 + ε₀ + ε)) := by
  have hrateu := geometry.rates_positive true j u (by rwa [geometry.common_start])
  have hcoordinate := abs_reference_sub_le_forward_coordinate hx h₀ h
  have hexponent : η * |P.referenceLog j v - P.referenceLog j u| ≤
      η * (X - X₀) + η * (2 + ε₀ + ε) := by
    nlinarith only [mul_le_mul_of_nonneg_left hcoordinate hη]
  exact (path_rate_le_mul_exp_abs_referenceLog_sub geometry j hu hv herror).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) hrateu.le)

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- One permitted threshold gives rate transport between every pair of
later real points. Readiness is used only at their common earlier cut. -/
theorem exists_coupled_rate_transport_threshold (base : CoupledFarThreshold G)
    {η : ℝ} (hη : 0 < η) :
    ∃ far : CoupledFarThreshold G,
      (∀ i t, far.threshold.Ready (A.test i).path t → base.threshold.Ready (A.test i).path t) ∧
      ∀ i t, (A.test i).geometry.commonStart < t → far.threshold.Ready (A.test i).path t →
        ∀ j u v, t ≤ u → t ≤ v →
          (A.test i).path.rate j v ≤ (A.test i).path.rate j u *
            Real.exp (η * |(A.test i).path.referenceLog j v - (A.test i).path.referenceLog j u|) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds hη))
  obtain ⟨far, hbase, hfloor⟩ := exists_coupled_threshold_real_floor base T
  refine ⟨far, hbase, ?_⟩
  intro i t hpath hready j u v htu htv
  have hroom := far.room_ready i t hpath hready true j
  have hstart : (A.test i).geometry.commonStart < t := by
    simpa only [(A.test i).geometry.common_start] using hroom
  have htail := (hfloor i t ((A.test i).geometry.path_start.trans_lt hpath).le hready).le
  apply path_rate_le_mul_exp_abs_referenceLog_sub (A.test i).geometry j
    (hstart.trans_le htu) (hstart.trans_le htv)
  intro w hw
  have htw : t ≤ w := (le_min htu htv).trans hw.1
  exact (A.geometry_error_bound i w
    ((A.test i).cut_lt_of_commonStart_lt (hstart.trans_le htw)).le).trans (hT w (htail.trans htw)).le

/-- The same common cut controls rate transport in every approximate
rectangle coordinate on its full forward real ray. Absolute coordinate
errors only enter the fixed exponent slack. -/
theorem exists_coupled_rectangle_rate_transport_threshold (base : CoupledFarThreshold G)
    {η : ℝ} (hη : 0 < η) :
    ∃ far : CoupledFarThreshold G,
      (∀ i t, far.threshold.Ready (A.test i).path t → base.threshold.Ready (A.test i).path t) ∧
      ∀ i t, (A.test i).geometry.commonStart < t → far.threshold.Ready (A.test i).path t →
        ∀ j u v X₀ X ε₀ ε, t ≤ u → t ≤ v → X₀ - 1 ≤ X →
          |(A.test i).path.referenceLog j u - X₀| ≤ ε₀ →
          |(A.test i).path.referenceLog j v - X| ≤ ε →
          (A.test i).path.rate j v ≤ (A.test i).path.rate j u *
            Real.exp (η * (X - X₀) + η * (2 + ε₀ + ε)) := by
  obtain ⟨far, hbase, htransport⟩ := exists_coupled_rate_transport_threshold base hη
  refine ⟨far, hbase, ?_⟩
  intro i t hpath hready j u v X₀ X ε₀ ε htu htv hx h₀ h
  have hroom := far.room_ready i t hpath hready true j
  have hstart : (A.test i).geometry.commonStart < u := by
    rw [(A.test i).geometry.common_start] at hroom
    exact hroom.trans_le htu
  have hrate := (A.test i).geometry.rates_positive true j u
    (by rwa [(A.test i).geometry.common_start])
  have hcoordinate := abs_reference_sub_le_forward_coordinate hx h₀ h
  have hexponent : η * |(A.test i).path.referenceLog j v - (A.test i).path.referenceLog j u| ≤
      η * (X - X₀) + η * (2 + ε₀ + ε) := by
    nlinarith only [mul_le_mul_of_nonneg_left hcoordinate hη.le]
  exact (htransport i t hpath hready j u v htu htv).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) hrate.le)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.differentiable_path_rate
#print axioms Hilbert16.Separation.abs_deriv_log_path_rate_le
#print axioms Hilbert16.Separation.abs_log_path_rate_sub_le
#print axioms Hilbert16.Separation.abs_log_path_rate_sub_le_abs_referenceLog_sub
#print axioms Hilbert16.Separation.path_rate_le_mul_exp_abs_referenceLog_sub
#print axioms Hilbert16.Separation.abs_reference_sub_le_forward_coordinate
#print axioms Hilbert16.Separation.path_rate_le_mul_exp_of_coordinate_approximation
#print axioms Hilbert16.Separation.exists_coupled_rate_transport_threshold
#print axioms Hilbert16.Separation.exists_coupled_rectangle_rate_transport_threshold
