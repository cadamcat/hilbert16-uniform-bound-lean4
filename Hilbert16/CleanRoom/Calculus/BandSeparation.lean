import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DeterminationComparison
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Numerics
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Thresholds
import Hilbert16.OneRateLayers.Pending.SourceLoss.RoomSeparation
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.FringeComparisons
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerSourceCosines
/-! # Separation of the angular rooms of a controlled family

Far out, a band room of positive index meets no room of the other side, and on its own side only the rooms of indices at
least the previous one. The determinations of two bands are compared by their Taylor controls, so no chart is assumed.
Source: `02-flags.tex:581–634`; `03-separation.tex:114–147`; `04-calculus.tex:110–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PrefixLeadModulus
open private owning_phase_of_lower_collar from Hilbert16.OneRateLayers.Pending.SourceLoss.RoomSeparation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- Far out, every rate is at most the square of its logarithm. Source: `02-flags.tex:305–322`. -/
theorem exists_rate_le_sq (A : ControlledPacketTests F b R ι) :
    ∃ L, ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → Far (A.test i).path L z.re →
      ∀ l, (A.test i).path.rate l z.re ≤ (A.test i).path.referenceLog l z.re ^ 2 := by
  obtain ⟨X, X1, hX⟩ := near_gap_polylog_threshold A.polylogBound
  have M0 := bound_pos A
  refine ⟨max (X ^ 2) (bound A ^ 2), fun i sign j z hz far l => ?_⟩
  let f := (A.test i).path.referenceLog l z.re
  have f0 : X ^ 2 ≤ f := (le_max_left _ _).trans (far.log l)
  have f1 : bound A ^ 2 ≤ f := (le_max_right _ _).trans (far.log l)
  have one : 1 ≤ f := (one_le_pow₀ X1).trans f0
  have root0 : X ≤ √f := Real.le_sqrt_of_sq_le f0
  have root1 : bound A ≤ √f := Real.le_sqrt_of_sq_le f1
  have sq : √f * √f = f := Real.mul_self_sqrt (by linarith)
  have poly := hX (√f) root0 f one (by rw [pow_two, sq])
  have poly' : (1 + Real.log f) ^ (A.test i).geometry.polylogPower ≤ √f :=
    (pow_le_pow_right₀ (by linarith [Real.log_nonneg one]) (A.polylog_bound i)).trans poly
  have log0 : 0 ≤ (1 + Real.log f) ^ (A.test i).geometry.polylogPower := pow_nonneg (by linarith [Real.log_nonneg one]) _
  calc (A.test i).path.rate l z.re ≤ (A.test i).geometry.constant * f * (1 + Real.log f) ^ (A.test i).geometry.polylogPower :=
        ((A.test i).geometry.real_rate_bounds sign j l z.re hz.1).2
    _ ≤ √f * f * √f := mul_le_mul (mul_le_mul_of_nonneg_right ((constant_le A i).trans root1) (by linarith)) poly' log0
        (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
    _ = f ^ 2 := by rw [mul_right_comm, sq, pow_two]

set_option maxHeartbeats 1600000 in
/-- Far out, rooms of positive index meet only the rooms of their own side of at least the previous index.
Source: `02-flags.tex:581–634`; `03-separation.tex:114–147`. -/
theorem exists_separation (A : ControlledPacketTests F b R ι) (rooms : A.InAngularRooms) (order : m + 2 ≤ R.taylorOrder) :
    ∃ L, ∀ i (sign sign' : Bool) (j j' : Fin m) z, 0 < j.val → z ∈ ((A.test i).geometry.room sign j).domain →
      z ∈ ((A.test i).geometry.room sign' j').domain → Far (A.test i).path L z.re → sign' = sign ∧ j.val ≤ j'.val + 1 := by
  classical
  let M := bound A
  have hM0 : 0 < M := bound_pos A
  let Emax : ℝ := ∑ l : Fin m, max 0 (R.maximumJoinEpsilon l)
  have hEmax0 : 0 ≤ Emax := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  let K : ℝ := Real.pi / 2 + 3 / 2 * M
  have hK0 : 0 < K := by dsimp only [K]; positivity
  let g : ℝ := 4 * M * (K * Emax + 1) + 1
  obtain ⟨L₁, h₁⟩ := exists_error A (ε := 1 / 20) (by norm_num)
  obtain ⟨L₂, h₂⟩ := exists_comparison A order
  obtain ⟨L₃, h₃⟩ := exists_rate_le_sq A
  obtain ⟨_, _, inside⟩ := rooms
  obtain ⟨L, hL1, hlevels⟩ := common_level [L₁, L₂, L₃, g, 4 * K * Emax]
  refine ⟨L, fun i sign sign' j j' z hj hz hz' far => ?_⟩
  have level (q : ℝ) (hq : q ∈ [L₁, L₂, L₃, g, 4 * K * Emax]) : Far (A.test i).path q z.re := far.mono (hlevels q hq)
  let P := (A.test i).path
  let geom := (A.test i).geometry
  set u := z.re with hu
  have hcs : geom.commonStart < u := after_start hz
  have hst : ∀ (s : Bool) (a : Fin m), (geom.room s a).start < u := fun s a => by
    rw [geom.common_start]; exact hcs
  have herr : geom.error.value u ≤ 1 / 20 := h₁ i sign j z hz (level L₁ (by simp))
  have herr0 : 0 ≤ geom.error.value u := geom.error.nonnegative u
  have hc0 := geom.constant_positive
  have hcM : geom.constant ≤ M := constant_le A i
  have hKc : Real.pi / 2 + 3 / 2 * geom.constant ≤ K := by dsimp only [K]; linarith
  have hKc0 : 0 ≤ Real.pi / 2 + 3 / 2 * geom.constant := by positivity
  have hεE (a : Fin m) : geom.epsilon a ≤ Emax := by
    refine ((A.test i).join_epsilon_guard a).trans ((le_max_right 0 _).trans ?_)
    exact Finset.single_le_sum (f := fun l : Fin m => max 0 (R.maximumJoinEpsilon l))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ a)
  have hratio : ∀ a : Fin m, (Real.pi / 2 + 3 / 2 * geom.constant) * (geom.epsilon a / P.rate a u) ≤ 1 / 4 := by
    intro a
    have hr := geom.rates_positive sign a u (hst sign a)
    have hL := (level (4 * K * Emax) (by simp)).rate a
    rw [← mul_div_assoc, div_le_iff₀ hr]
    have h1 := mul_le_mul hKc (hεE a) (geom.epsilon_positive a).le hK0.le
    change 4 * K * Emax ≤ P.rate a u at hL
    linarith
  -- heights above a lower collar edge exceed the inverse rate
  have hphase : ∀ (s : Bool) (a : Fin m) (h : ℝ), atHeight s u h ∈ (geom.room s a).domain →
      (geom.room s a).good u - (geom.room s a).collarWidth u ≤ h →
      Real.pi / 2 - signedPhase geom s a a u h ≤
        (Real.pi / 2 + 3 / 2 * geom.constant) * (geom.epsilon a / P.rate a u) ∧
      signedPhase geom s a a u h < Real.pi / 2 ∧ 1 < h * P.rate a u := by
    intro s a h hmem hlow
    obtain ⟨h1, h2⟩ := owning_phase_of_lower_collar geom hmem hlow (by linarith)
    have hsmall := (geom.room s a).collar_small u (hst s a)
    have hh0 : 0 ≤ h := by linarith
    have hb := (signedPhase_bounds geom hmem le_rfl hh0).2
    have hr := hratio a
    have hrate := geom.rates_positive s a u (hst s a)
    refine ⟨h1, h2, ?_⟩
    have h3 : Real.pi / 2 - 1 / 4 ≤ h * P.rate a u * (1 + geom.error.value u) := by linarith
    have h4 : h * P.rate a u * (1 + geom.error.value u) ≤ h * P.rate a u * (21 / 20) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hh0 hrate.le)
    linarith
  have hcollar_mem : ∀ (s : Bool) (a : Fin m), atHeight s u ((geom.room s a).good u -
      (geom.room s a).collarWidth u) ∈ (geom.room s a).domain := by
    intro s a
    have hord := (geom.room s a).ordered u (hst s a)
    have hcol := (geom.room s a).collar_positive u (hst s a)
    have hsw := (geom.room s a).side_positive u (hst s a)
    refine (atHeight_mem_band_iff _ _ _).mpr ⟨hst s a, hord.1, ?_⟩
    linarith [hord.2.1, hord.2.2]
  have hstep : ∀ (s : Bool) (c : Fin m) (hc : c.val + 1 < m),
      (geom.room s c).lower u < (geom.room s ⟨c.val + 1, hc⟩).lower u ∧
      (geom.room s ⟨c.val + 1, hc⟩).lower u =
        (geom.room s c).good u - (geom.room s c).collarWidth u := by
    intro s c hc
    have hb := geom.entering_boundary s ⟨c.val + 1, hc⟩ (Nat.succ_pos _) u hcs
    have hc' : (⟨c.val + 1 - 1, by omega⟩ : Fin m) = c := Fin.ext (by simp)
    rw [hc'] at hb
    rw [hb]
    exact ⟨((geom.room s c).ordered u (hst s c)).1, rfl⟩
  -- the two sides
  have hside : sign' = sign := by
    by_contra hs
    have hs' : sign' = !sign := by cases sign <;> cases sign' <;> simp_all
    have hv := signedHeight_positive_of_nonroot geom hj hz
    have hsh : signedHeight sign' z = -signedHeight sign z := by
      rw [hs']; cases sign <;> simp [signedHeight, lateralSign]
    by_cases hj'0 : 0 < j'.val
    · have := signedHeight_positive_of_nonroot geom hj'0 hz'
      linarith
    · have hj'0' : j'.val = 0 := by omega
      have h4 := (inside i).2.2.2.2 sign' j' hj'0' u hz'.1
      have h5 := hz'.2.1
      rw [hsh] at h5
      obtain ⟨l, hlv⟩ : ∃ l : Fin m, l.val = j.val - 1 := ⟨⟨j.val - 1, by omega⟩, rfl⟩
      have hjl : (⟨l.val + 1, by omega⟩ : Fin m) = j := Fin.ext (by simp only; omega)
      have hlow := (hstep sign l (by omega)).2
      rw [hjl] at hlow
      have h6 := hz.2.1
      change (geom.room sign j).lower u < signedHeight sign z at h6
      rw [hlow] at h6
      obtain ⟨-, -, h7⟩ := hphase sign l _ (hcollar_mem sign l) le_rfl
      have hrate_le : P.rate l u ≤ P.rate j' u := by
        rcases lt_or_eq_of_le (show j' ≤ l from Fin.le_def.mpr (by omega)) with hlt | heq
        · exact (geom.real_rate_order sign j j' l u hz.1 hlt).le
        · rw [heq]
      have hrate0 := geom.rates_positive sign' j' u hz'.1
      have hsmall := (geom.room sign l).collar_small u (hst sign l)
      have hh0 : 0 < (geom.room sign l).good u - (geom.room sign l).collarWidth u := by linarith
      have h8 : 1 < ((geom.room sign l).good u - (geom.room sign l).collarWidth u) *
          P.rate j' u := lt_of_lt_of_le h7 (mul_le_mul_of_nonneg_left hrate_le hh0.le)
      change -(1 / P.rate j' u) ≤ (geom.room sign' j').lower u at h4
      change (geom.room sign' j').lower u < -signedHeight sign z at h5
      have h9 : signedHeight sign z < 1 / P.rate j' u := by linarith
      have h10 : ((geom.room sign l).good u - (geom.room sign l).collarWidth u) < 1 / P.rate j' u :=
        lt_trans h6 h9
      rw [lt_div_iff₀ hrate0] at h10
      linarith
  subst hside
  refine ⟨rfl, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hl1 : j'.val + 1 < m := by omega
  set l : Fin m := ⟨j'.val + 1, hl1⟩ with hl
  have hj'l : j' < l := Fin.lt_def.mpr (by simp only [hl]; omega)
  set h₀ := (geom.room sign' l).good u - (geom.room sign' l).collarWidth u with hh₀
  -- the lower boundaries increase with the band
  have hmono : ∀ t : ℕ, ∀ ht : j'.val + 2 + t < m,
      (geom.room sign' ⟨j'.val + 2, by omega⟩).lower u ≤
        (geom.room sign' ⟨j'.val + 2 + t, ht⟩).lower u := by
    intro t
    induction t with
    | zero => intro ht; exact le_rfl
    | succ t ih =>
        intro ht
        exact (ih (by omega)).trans (hstep sign' ⟨j'.val + 2 + t, by omega⟩ ht).1.le
  have hjeq : (⟨j'.val + 2 + (j.val - (j'.val + 2)), by omega⟩ : Fin m) = j :=
    Fin.ext (by simp only; omega)
  have hlowj := hmono (j.val - (j'.val + 2)) (by omega)
  rw [hjeq] at hlowj
  have hlow2 := (hstep sign' l (by simp only [hl]; omega)).2
  have hl2 : (⟨l.val + 1, by simp only [hl]; omega⟩ : Fin m) = ⟨j'.val + 2, by omega⟩ :=
    Fin.ext (by simp only [hl])
  rw [hl2] at hlow2
  set v := signedHeight sign' z with hv
  have hv₀ : h₀ < v := by
    have h := hz.2.1
    change (geom.room sign' j).lower u < v at h
    linarith
  have hzv : atHeight sign' u v ∈ (geom.room sign' j').domain := by
    rw [hv, hu, atHeight_signedHeight]; exact hz'
  have hvmem := (atHeight_mem_band_iff _ _ _).mp hzv
  -- the lower collar edge of band `l` lies in room `j'`
  have hlow_j' : (geom.room sign' j').lower u < h₀ := by
    have hord := (geom.room sign' j').ordered u (hst sign' j')
    have hnest := geom.contours_nested sign' j' hl1 u hcs
    have hcol := (geom.room sign' j').collar_positive u (hst sign' j')
    have hsw := (geom.room sign' j').side_positive u (hst sign' j')
    rw [hh₀]
    linarith [hord.1, hord.2.1]
  have hw_j' : atHeight sign' u h₀ ∈ (geom.room sign' j').domain :=
    (atHeight_mem_band_iff _ _ _).mpr ⟨hst sign' j', hlow_j', lt_trans hv₀ hvmem.2.2⟩
  have hw_l : atHeight sign' u h₀ ∈ (geom.room sign' l).domain := hcollar_mem sign' l
  obtain ⟨hφl, -, hh₀rate⟩ := hphase sign' l h₀ hw_l le_rfl
  have hsmall := (geom.room sign' l).collar_small u (hst sign' l)
  have hh₀pos : 0 ≤ h₀ := by rw [hh₀]; linarith
  have hrl := geom.rates_positive sign' l u (hst sign' l)
  have hrord := geom.real_rate_order sign' j' j' l u (hst sign' j') hj'l
  -- the phases of `l` in the determinations of `j'` and `l` are close at the collar edge
  have hagree : |signedPhase geom sign' j' l u h₀ - signedPhase geom sign' l l u h₀| * P.rate l u ≤ 1 := by
    have re : (atHeight sign' u h₀).re = u := atHeight_re _ _ _
    have close := h₂ i sign' j' l (atHeight sign' u h₀) hw_j' hw_l (by rw [re]; exact level L₂ (by simp)) l hj'l.le
    rw [re] at close
    change _ * P.referenceLog j' u ^ 2 ≤ 1 at close
    have square : P.rate l u ≤ P.referenceLog j' u ^ 2 := hrord.le.trans (h₃ i sign' j' z hz' (level L₃ (by simp)) j')
    have im := Complex.abs_im_le_norm (((geom.determination sign' j').logarithm l (atHeight sign' u h₀)) -
      ((geom.determination sign' l).logarithm l (atHeight sign' u h₀)))
    have same : |signedPhase geom sign' j' l u h₀ - signedPhase geom sign' l l u h₀| =
        |(((geom.determination sign' j').logarithm l (atHeight sign' u h₀)) -
          ((geom.determination sign' l).logarithm l (atHeight sign' u h₀))).im| := by
      simp only [signedPhase, ← mul_sub, abs_mul, Complex.sub_im]
      cases sign' <;> simp [lateralSign]
    rw [same]
    exact (mul_le_mul im square hrl.le (norm_nonneg _)).trans close
  -- the phase of `l` grows up to `z` in room `j'`
  have hmonoφ : signedPhase geom sign' j' l u h₀ ≤ signedPhase geom sign' j' l u v :=
    ((signedPhase_strictMonoOn geom (hst sign' j') hj'l.le (by linarith)).monotoneOn
      ⟨hlow_j', lt_trans hv₀ hvmem.2.2⟩ ⟨hvmem.2.1, hvmem.2.2⟩ hv₀.le)
  have hvpos : 0 ≤ v := le_trans hh₀pos hv₀.le
  have hown := signedPhase_lt_pi_div_two geom hzv le_rfl (by linarith)
  have hgapb := (signedPhase_gap_bounds geom hzv hj'l hvpos).1
  have hgapL := (geom.real_gap_bounds sign' j' j' l u (hst sign' j') hj'l).1
  have hgapg : g ≤ P.referenceLog j' u - P.referenceLog l u := (level g (by simp)).gap j' l hj'l
  let d := |signedPhase geom sign' j' l u h₀ - signedPhase geom sign' l l u h₀|
  have hd : signedPhase geom sign' l l u h₀ - d ≤ signedPhase geom sign' j' l u h₀ := by
    have := neg_abs_le (signedPhase geom sign' j' l u h₀ - signedPhase geom sign' l l u h₀)
    dsimp only [d]
    linarith
  have hkey : v * (P.rate j' u - P.rate l u) * (1 - geom.error.value u) <
      (Real.pi / 2 + 3 / 2 * geom.constant) * (geom.epsilon l / P.rate l u) + d := by linarith
  have hvΛ : 1 < v * P.rate l u :=
    lt_of_lt_of_le hh₀rate (mul_le_mul_of_nonneg_right hv₀.le hrl.le)
  set D := P.rate j' u - P.rate l u with hD
  have hD0 : 0 < D := by rw [hD]; linarith
  have hεl := geom.epsilon_positive l
  -- multiply through by the rate of `l`
  have hk2 : D * (19 / 20) < (Real.pi / 2 + 3 / 2 * geom.constant) * geom.epsilon l + 1 := by
    have e1 : (Real.pi / 2 + 3 / 2 * geom.constant) * (geom.epsilon l / P.rate l u) * P.rate l u =
        (Real.pi / 2 + 3 / 2 * geom.constant) * geom.epsilon l := by
      have hrl' : P.rate l u ≠ 0 := hrl.ne'
      rw [mul_assoc, div_mul_cancel₀ _ hrl']
    have e2 : D * (19 / 20) ≤ v * D * (1 - geom.error.value u) * P.rate l u := by
      have : v * D * (1 - geom.error.value u) * P.rate l u =
          (v * P.rate l u) * D * (1 - geom.error.value u) := by ring
      rw [this]
      have h1 : D * (19 / 20) ≤ D * (1 - geom.error.value u) :=
        mul_le_mul_of_nonneg_left (by linarith) hD0.le
      have h2 : D * (1 - geom.error.value u) ≤ (v * P.rate l u) * (D * (1 - geom.error.value u)) :=
        le_mul_of_one_le_left (mul_nonneg hD0.le (by linarith)) hvΛ.le
      linarith
    have e3 := mul_lt_mul_of_pos_right hkey hrl
    rw [add_mul, e1] at e3
    change _ < _ + d * P.rate l u at e3
    linarith
  have hKe : (Real.pi / 2 + 3 / 2 * geom.constant) * geom.epsilon l ≤ K * Emax := mul_le_mul hKc (hεE l) hεl.le hK0.le
  have hLD : P.referenceLog j' u - P.referenceLog l u ≤ geom.constant * D := by
    rw [div_le_iff₀ hc0] at hgapL; linarith
  have hfin : geom.constant * D ≤ M * (2 * (K * Emax + 1)) := by
    have h0 : 0 ≤ K * Emax := mul_nonneg hK0.le hEmax0
    exact mul_le_mul hcM (by linarith) hD0.le hM0.le
  have hKE : 0 ≤ M * (K * Emax + 1) := mul_nonneg hM0.le (by have := mul_nonneg hK0.le hEmax0; linarith)
  dsimp only [g] at hgapg
  linarith

#print axioms exists_rate_le_sq
#print axioms exists_separation

end Hilbert16.CleanRoom.ScaleLoss
