import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialBarrierSlope
import Hilbert16.ChartRoomContinuation.InitialContourSecantAtCut
import Hilbert16.ChartRoomContinuation.InitialShiftedSideContour
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.Room
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Continuity of the shifted side down to the prescribed cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- The shifted side extends to the cut once its two phase-bracket
contours do. At the endpoint either bracket equation is allowed to be
an equality. Source: `02-flags.tex:581–630,659–697` and
`04-calculus.tex:795–812`. -/
theorem initialSetup_shiftedSide_at_cut
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) (shift : ℝ → ℝ) (continuousShift : Continuous shift)
    (shiftBounds : ∀ u, T.S0 < u → 0 ≤ shift u ∧ shift u ≤ 1 / 100)
    (lo hi : ℝ → ℝ) (loContinuous : Continuous lo) (hiContinuous : Continuous hi)
    (loEq : ∀ u, T.S0 < u → lo u = T.lroot sign j 1 u)
    (hiEq : ∀ u, T.S0 < u → hi u = T.lroot sign j 2 u)
    (atCut : lo T.S0 < hi T.S0) (cutRate : 0 < P.rate j T.S0)
    (cutDomain : ∀ t ∈ Icc (lo T.S0) (hi T.S0),
      atHeight sign T.S0 t ∈ (D sign j).domain ∧ lg (D sign j) sign j T.S0 t ∈ Complex.slitPlane) :
    ∃ r : ℝ → ℝ, Continuous r ∧ ∀ u, T.S0 < u →
      T.lroot sign j 1 u < r u ∧ r u < T.lroot sign j 2 u ∧ T.side sign j u ≤ r u ∧
        ((D sign j).barrier j T.w T.K (atHeight sign u (r u))).re + shift u = 0 := by
  let δ (u : ℝ) := hi u - lo u
  let position (u t : ℝ) := lo u + t * δ u
  let barrier (u t : ℝ) := ((D sign j).barrier j T.w T.K (atHeight sign u t)).re
  let eq (u t : ℝ) := -(barrier u (position u t) + shift u)
  let slope (u : ℝ) := (Real.exp (P.referenceLog j u) * P.rate j u / 2) * δ u
  have bracket (u : ℝ) (late : T.S0 ≤ u) : lo u < hi u := by
    rcases late.eq_or_lt with same | after
    · exact same ▸ atCut
    · rw [loEq u after, hiEq u after]
      exact T.lroot_lt sign j (by decide) after
  have positive (u : ℝ) (late : T.S0 ≤ u) : 0 < P.rate j u := by
    rcases late.eq_or_lt with same | after
    · exact same ▸ cutRate
    · exact (T.reg after).rate_pos' j
  have slopePos (u : ℝ) (late : T.S0 ≤ u) : 0 < slope u :=
    mul_pos (div_pos (mul_pos (Real.exp_pos _) (positive u late)) two_pos)
      (sub_pos.mpr (bracket u late))
  have positionInside (u t : ℝ) (late : T.S0 ≤ u) (ht : t ∈ Icc (0 : ℝ) 1) :
      position u t ∈ Icc (lo u) (hi u) := by
    have nonnegative := (sub_pos.mpr (bracket u late)).le
    have lower := mul_nonneg ht.1 nonnegative
    have upper := mul_le_mul_of_nonneg_right ht.2 nonnegative
    dsimp only [position, δ]
    constructor <;> linarith only [lower, upper]
  have frameContinuous : Continuous (fun z : ℝ × ℝ => (z.1, position z.1 z.2)) :=
    continuous_fst.prodMk ((loContinuous.comp continuous_fst).add
      (continuous_snd.mul ((hiContinuous.sub loContinuous).comp continuous_fst)))
  have barrierAt (u t : ℝ) (late : T.S0 ≤ u) (inside : t ∈ Icc (lo u) (hi u)) :
      ContinuousAt (fun z : ℝ × ℝ => barrier z.1 z.2) (u, t) := by
    rcases late.eq_or_lt with same | after
    · subst u
      exact barrier_re_continuousAt₂ (D sign j) sign j T.w T.K
        (cutDomain t inside).1 (cutDomain t inside).2
    · have win : t ∈ Icc (T.lroot sign j 1 u) (T.lroot sign j 2 u) := by
        simpa only [loEq u after, hiEq u after] using inside
      have window := T.window_props sign j after win
      exact barrier_re_continuousAt₂ (D sign j) sign j T.w T.K
        (mem_det H sign j (T.start_lt after) (in_range (T.reg after) T.hw window.1))
        (T.slit_of_range after sign j window.1)
  have joint (u t : ℝ) (late : T.S0 ≤ u) (inside : t ∈ Icc (0 : ℝ) 1) :
      ContinuousAt (fun z : ℝ × ℝ => eq z.1 z.2) (u, t) := by
    have composed := ContinuousAt.comp' (f := fun z : ℝ × ℝ => (z.1, position z.1 z.2)) (x := (u, t))
      (barrierAt u (position u t) late (positionInside u t late inside)) frameContinuous.continuousAt
    exact (composed.add (continuousShift.comp continuous_fst).continuousAt).neg
  have slopeContinuous : ContinuousAt slope T.S0 :=
    ((((Real.continuous_exp.comp (refLog_continuous P j)).mul (rate_continuous P j)).div_const 2).mul
      (hiContinuous.sub loContinuous)).continuousAt
  have derivative (u : ℝ) (late : T.S0 < u) (t : ℝ) (inside : t ∈ Icc (lo u) (hi u)) :
      ∃ d, HasDerivAt (barrier u) d t ∧
        d ≤ -(Real.exp (P.referenceLog j u) * P.rate j u) / 2 := by
    have win : t ∈ Icc (T.lroot sign j 1 u) (T.lroot sign j 2 u) := by
      simpa only [loEq u late, hiEq u late] using inside
    obtain ⟨a, b, c, d⟩ := T.window_props sign j late win
    exact initialBarrier_deriv_upper (T.reg late) T.hC T.hP T.hw T.hwt (T.hε j).2 T.hεh
      (T.ε_pos j).le sign j T.hK2 T.hK4 a b c d
  have bound (u : ℝ) (late : T.S0 < u) (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
      (hb : b ∈ Icc (0 : ℝ) 1) (ab : a < b) :
      slope u * (b - a) ≤ eq u b - eq u a := by
    have δPositive : 0 < δ u := sub_pos.mpr (bracket u late.le)
    have order : position u a < position u b := by
      dsimp only [position]
      linarith only [mul_lt_mul_of_pos_right ab δPositive]
    have dh (t : ℝ) (inside : t ∈ Icc (position u a) (position u b)) :
        t ∈ Icc (lo u) (hi u) :=
      ⟨(positionInside u a late.le ha).1.trans inside.1, inside.2.trans (positionInside u b late.le hb).2⟩
    obtain ⟨v, hv, secant⟩ := exists_hasDerivAt_eq_slope (barrier u)
      (deriv (barrier u)) order
      (fun t ht => by
        obtain ⟨_, d, _⟩ := derivative u late t (dh t ht)
        exact d.continuousAt.continuousWithinAt)
      (fun t ht => by
        obtain ⟨_, d, _⟩ := derivative u late t (dh t (Ioo_subset_Icc_self ht))
        exact d.differentiableAt.hasDerivAt)
    obtain ⟨d, derivAt, dBound⟩ := derivative u late v (dh v (Ioo_subset_Icc_self hv))
    rw [← derivAt.deriv, secant, div_le_iff₀ (sub_pos.mpr order)] at dBound
    have difference : position u b - position u a = δ u * (b - a) := by dsimp [position]; ring
    rw [difference] at dBound
    dsimp only [eq, slope]
    linarith only [dBound]
  obtain ⟨old, _, oldSpec⟩ := initialSetup_exists_shifted_side T sign j shift continuousShift shiftBounds
  have oldPosition (u : ℝ) (late : T.S0 < u) :
      ∃ t ∈ Ioo (0 : ℝ) 1, position u t = old u ∧ eq u t = 0 := by
    obtain ⟨hlo, hhi, _, equation⟩ := oldSpec u late
    rw [← loEq u late] at hlo
    rw [← hiEq u late] at hhi
    let t := (old u - lo u) / δ u
    have d := sub_pos.mpr (bracket u late.le)
    have positiveT : 0 < t := div_pos (sub_pos.mpr hlo) d
    have upperT : t < 1 := (div_lt_one d).mpr (sub_lt_sub_right hhi _)
    have same : position u t = old u := by
      dsimp only [position, t]
      rw [div_mul_cancel₀ _ d.ne']
      ring
    exact ⟨t, ⟨positiveT, upperT⟩, same, by dsimp only [eq]; rw [same, equation, neg_zero]⟩
  have signs (u : ℝ) (late : T.S0 < u) : eq u 0 ≤ 0 ∧ 0 ≤ eq u 1 := by
    obtain ⟨t, inside, _, equation⟩ := oldPosition u late
    have lower := bound u late 0 t ⟨le_rfl, zero_le_one⟩ ⟨inside.1.le, inside.2.le⟩ inside.1
    have upper := bound u late t 1 ⟨inside.1.le, inside.2.le⟩ ⟨zero_le_one, le_rfl⟩ inside.2
    exact ⟨by linarith only [lower, equation, mul_pos (slopePos u late.le) (sub_pos.mpr inside.1)],
      by linarith only [upper, equation, mul_pos (slopePos u late.le) (sub_pos.mpr inside.2)]⟩
  obtain ⟨r, continuity, _, root⟩ :=
    initialContourRoot_at_cut_of_secant slopeContinuous slopePos joint bound signs
  refine ⟨fun u => position u (r u), loContinuous.add (continuity.mul (hiContinuous.sub loContinuous)), ?_⟩
  intro u late
  obtain ⟨t, inside, same, equation⟩ := oldPosition u late
  obtain ⟨_, _, unique⟩ := root u late.le
  change T.lroot sign j 1 u < position u (r u) ∧ position u (r u) < T.lroot sign j 2 u ∧
    T.side sign j u ≤ position u (r u) ∧
      ((D sign j).barrier j T.w T.K (atHeight sign u (position u (r u)))).re + shift u = 0
  rw [← unique t ⟨inside.1.le, inside.2.le⟩ equation, same]
  exact oldSpec u late

#print axioms initialSetup_shiftedSide_at_cut

end Hilbert16.FramePolynomial.ChartRoomAssembly
