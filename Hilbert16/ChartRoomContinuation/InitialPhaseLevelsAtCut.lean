import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialNormalizedContourRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Phase contours at the prescribed forward cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- All four phase-level contours extend continuously to the prescribed
cut. The normalized phase slope and the sign margins apply up to the
cut, where the actual chart determination is defined.
Source: `02-flags.tex:288–295,581–634`. -/
theorem initialSetup_levelRoot_at_cut {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) (level : Fin 4)
    (cutRate : 0 < P.rate j T.S0) (cutLog : 0 < P.referenceLog j T.S0)
    (cutDomain : ∀ t ∈ Icc (0 : ℝ) (2 / P.rate j T.S0), atHeight sign T.S0 t ∈ (D sign j).domain) :
    ∃ r : ℝ → ℝ, Continuous r ∧
      (∀ u, T.S0 ≤ u → r u ∈ Ioo (0 : ℝ) (2 / P.rate j u) ∧
        th (D sign j) sign j u (r u) = Real.arccos (T.level j level u)) ∧
      ∀ u, T.S0 < u → r u = T.lroot sign j level u := by
  let scale (u : ℝ) := 2 / P.rate j u
  let target (u : ℝ) := Real.arccos (T.level j level u)
  let eq (u t : ℝ) := th (D sign j) sign j u (t * scale u) - target u
  have positive (u : ℝ) (late : T.S0 ≤ u) : 0 < P.rate j u := by
    rcases late.eq_or_lt with same | after
    · exact same ▸ cutRate
    · exact (T.reg after).rate_pos' j
  have logPositive (u : ℝ) (late : T.S0 ≤ u) : 0 < P.referenceLog j u := by
    rcases late.eq_or_lt with same | after
    · exact same ▸ cutLog
    · linarith only [(T.reg after).f_ge j]
  have scalePos (u : ℝ) (late : T.S0 ≤ u) : 0 < scale u :=
    div_pos two_pos (positive u late)
  have scaleContinuous (u : ℝ) (late : T.S0 ≤ u) : ContinuousAt scale u :=
    continuousAt_const.div (rate_continuous P j).continuousAt (positive u late).ne'
  have targetContinuous (u : ℝ) (late : T.S0 ≤ u) : ContinuousAt target u := by
    apply ContinuousAt.comp' (f := T.level j level) Real.continuous_arccos.continuousAt
    have r := (rate_continuous P j).continuousAt (x := u)
    have f := (refLog_continuous P j).continuousAt (x := u)
    have pow := f.rpow_const (p := T.K + 1) (Or.inl (logPositive u late).ne')
    have powPos := Real.rpow_pos_of_pos (logPositive u late) (T.K + 1)
    fin_cases level
    · exact continuousAt_const.div r (positive u late).ne'
    · exact continuousAt_const.div (continuousAt_const.mul r) (by have := positive u late; positivity)
    · exact continuousAt_const.div (continuousAt_const.mul pow) (by positivity)
    · exact continuousAt_const.div (continuousAt_const.mul pow) (by positivity)
  have height (u t : ℝ) (late : T.S0 ≤ u) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 ≤ t * scale u ∧ t * scale u ≤ scale u :=
    ⟨mul_nonneg ht.1 (scalePos u late).le,
      (mul_le_mul_of_nonneg_right ht.2 (scalePos u late).le).trans_eq (one_mul _)⟩
  have domain (u t : ℝ) (late : T.S0 ≤ u) (ht : t ∈ Icc (0 : ℝ) 1) :
      atHeight sign u (t * scale u) ∈ (D sign j).domain := by
    rcases late.eq_or_lt with same | after
    · subst u
      exact cutDomain _ (height _ t le_rfl ht)
    · have h := height u t after.le ht
      exact mem_det H sign j (T.start_lt after) (in_range (T.reg after) T.hw
        (by rw [abs_of_nonneg h.1]; exact h.2))
  have joint (u t : ℝ) (late : T.S0 ≤ u) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContinuousAt (fun z : ℝ × ℝ => eq z.1 z.2) (u, t) := by
    have scaleAt := ContinuousAt.comp' (f := Prod.fst) (x := (u, t))
      (scaleContinuous u late) continuous_fst.continuousAt
    have frame : ContinuousAt (fun z : ℝ × ℝ => (z.1, z.2 * scale z.1)) (u, t) :=
      continuous_fst.continuousAt.prodMk (continuous_snd.continuousAt.mul scaleAt)
    exact (ContinuousAt.comp' (f := fun z : ℝ × ℝ => (z.1, z.2 * scale z.1)) (x := (u, t))
      (th_continuousAt₂ (D sign j) sign j (domain u t late ht)) frame).sub
      (ContinuousAt.comp' (f := Prod.fst) (x := (u, t))
        (targetContinuous u late) continuous_fst.continuousAt)
  have monotone (u : ℝ) (late : T.S0 < u) (a b : ℝ)
      (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (ab : a < b) :
      1 * (b - a) ≤ eq u b - eq u a := by
    have ⟨ha0, ha2⟩ := height u a late.le ha
    have ⟨hb0, hb2⟩ := height u b late.le hb
    have bound := (th_diff_bounds (T.reg late) T.hw sign (le_refl j)
      (mul_le_mul_of_nonneg_right ab.le (scalePos u late.le).le)
      (by rwa [abs_of_nonneg ha0]) (by rwa [abs_of_nonneg hb0])).1
    have cancel : P.rate j u * (b * scale u - a * scale u) = 2 * (b - a) := by
      dsimp only [scale]
      field_simp [(positive u late.le).ne']
    rw [mul_assoc, cancel] at bound
    have payment := mul_nonneg (show 0 ≤ 1 - 2 * H.error.value u by linarith [(T.reg late).err])
      (sub_nonneg.mpr ab.le)
    dsimp only [eq]
    nlinarith only [bound, payment]
  let margin := min (Real.arccos (1 / 100)) (1 / 10)
  have marginPositive : 0 < margin :=
    lt_min (Real.arccos_pos.mpr (by norm_num)) (by norm_num)
  have opposite (u : ℝ) (late : T.S0 < u) : eq u 0 ≤ -margin ∧ margin ≤ eq u 1 := by
    have lower : margin ≤ target u := (min_le_left _ _).trans
      (Real.arccos_le_arccos (T.level_le late j level))
    have upper : target u ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (T.level_pos late j level).le
    have speed : 2 * (1 - H.error.value u) ≤ th (D sign j) sign j u (scale u) := by
      have inside := in_range (T.reg late) T.hw
        (show |scale u| ≤ 2 / P.rate j u from (abs_of_pos (scalePos u late.le)).le)
      have bound := (height_le_of_th H sign (le_refl j) (T.start_lt late) inside
        (scalePos u late.le).le).1
      have cancel : scale u * P.rate j u = 2 := by dsimp [scale]; field_simp [(positive u late.le).ne']
      rwa [cancel] at bound
    have pi := Real.pi_lt_d2
    have marginLe : margin ≤ 1 / 10 := min_le_right _ _
    simp only [eq, zero_mul, one_mul, th_zero H (show 0 < width by linarith [T.hw])
      sign (le_refl j) (T.start_lt late), zero_sub]
    constructor <;> linarith only [lower, upper, speed, pi, marginLe, (T.reg late).err]
  obtain ⟨r, continuity, _, root⟩ :=
    initialNormalizedContourRoot_at_cut (S := T.S0) one_pos marginPositive joint monotone opposite
  let clampedScale (u : ℝ) := scale (max T.S0 u)
  have clampContinuous : Continuous clampedScale := by
    rw [continuous_iff_continuousAt]
    intro u
    exact ContinuousAt.comp' (f := fun v : ℝ => max T.S0 v) (x := u)
      (scaleContinuous _ (le_max_left _ _)) (continuous_const.max continuous_id).continuousAt
  refine ⟨fun u => r u * clampedScale u, continuity.mul clampContinuous, ?_, ?_⟩
  · intro u late
    obtain ⟨inside, equation, _⟩ := root u late
    change r u * clampedScale u ∈ Ioo 0 (scale u) ∧
      th (D sign j) sign j u (r u * clampedScale u) = target u
    rw [show clampedScale u = scale u by simp [clampedScale, max_eq_right late]]
    exact ⟨⟨mul_pos inside.1 (scalePos u late),
      (mul_lt_mul_of_pos_right inside.2 (scalePos u late)).trans_eq (one_mul _)⟩,
      sub_eq_zero.mp equation⟩
  intro u late
  obtain ⟨inside, equation, _⟩ := root u late.le
  have size := height u (r u) late.le ⟨inside.1.le, inside.2.le⟩
  change r u * clampedScale u = T.lroot sign j level u
  rw [show clampedScale u = scale u by simp [clampedScale, max_eq_right late.le]]
  have ours : th (D sign j) sign j u (r u * scale u) = target u := sub_eq_zero.mp equation
  have theirs := T.lroot_spec sign j level late
  exact (th_strictMonoOn H sign (le_refl j) (T.start_lt late) (by linarith [(T.reg late).err])).injOn
    (T.mem_Ioo_range late j (by rw [abs_of_nonneg size.1]; exact size.2))
    (T.mem_Ioo_range late j (T.abs_lroot_le sign j level late)) (ours.trans theirs.2.2.symm)

#print axioms initialSetup_levelRoot_at_cut

end Hilbert16.FramePolynomial.ChartRoomAssembly
