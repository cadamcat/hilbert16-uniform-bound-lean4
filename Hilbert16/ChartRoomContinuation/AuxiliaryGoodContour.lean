import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.PhaseRoot
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagContours.Trig
import Hilbert16.OneRateLayers.PathSupply.GoodUnique
/-! # A good contour below an earlier collar -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Filter Set Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology

/-- On the broad angular determination, doubling the prescribed cosine
parameter gives a continuous good contour below the original lower collar edge.
It in fact lies below the original good contour by more than twice the old
collar width. The construction uses the cosine level directly, including when
the original parameter equals one half.
Source: `02-flags.tex:581–597,672–690`,
`03-separation.tex:114–118,1074–1092`. -/
theorem exists_good_contour_below_collar
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    (H : PathEstimates P D N width start) (wide : 4 ≤ width)
    (G : AngularGeometry P) (det : ∀ sign j, G.determination sign j = D sign j)
    (sign : Bool) (j : Fin m) (floor : ℝ) :
    ∃ S : ℝ, floor ≤ S ∧ ∃ g : ℝ → ℝ, ContinuousOn g (Ioi S) ∧
      ∀ u, S < u →
        0 < g u ∧
        g u < (G.room sign j).good u - 2 * (G.room sign j).collarWidth u ∧
        Real.cos (th (D sign j) sign j u (g u)) = 2 * G.epsilon j / P.rate j u := by
  obtain ⟨U, late⟩ := eventually_atTop.mp (show
      ∀ᶠ u in atTop, H.error.value u ≤ 1 / 10 ∧ G.error.value u ≤ 1 / 2 ∧
        2 * G.epsilon j < P.rate j u from by
    filter_upwards [
      H.error.tends_zero.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num)),
      G.error.tends_zero.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      (G.rate_diverges j).eventually (eventually_gt_atTop (2 * G.epsilon j))] with u ha hb hc
    exact ⟨ha, hb, hc⟩)
  let S := max floor (max start (max G.commonStart U))
  have floor_le : floor ≤ S := le_max_left _ _
  have start_le : start ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have old_le : G.commonStart ≤ S :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have lateS (u : ℝ) (hu : S < u) :=
    late u ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)) |>.trans hu.le)
  let level (u : ℝ) := 2 * G.epsilon j / P.rate j u
  have rateLate (u : ℝ) (hu : S < u) : 0 < P.rate j u := rate_pos H j (start_le.trans_lt hu)
  have levelRange (u : ℝ) (hu : S < u) : 0 < level u ∧ level u < 1 := by
    exact ⟨div_pos (mul_pos two_pos (G.epsilon_positive j)) (rateLate u hu),
      (div_lt_one (rateLate u hu)).2 (lateS u hu).2.2⟩
  have levelCont : ContinuousOn level (Ioi S) :=
    continuousOn_const.div (rate_continuous P j).continuousOn
      (fun u hu => (rateLate u hu).ne')
  obtain ⟨g, continuous, root⟩ := phase_root H wide sign j start_le (fun u hu => (lateS u hu).1)
    (Real.continuous_arccos.comp_continuousOn levelCont)
    (fun u hu => ⟨Real.arccos_pos.2 (levelRange u hu).2,
      Real.arccos_le_pi_div_two.2 (levelRange u hu).1.le⟩)
  refine ⟨S, floor_le, g, continuous, ?_⟩
  intro u hu
  let L := P.rate j u
  let top := (G.room sign j).good u
  let collar := (G.room sign j).collarWidth u
  let edge := top - 2 * collar
  let phase := th (D sign j) sign j u
  have hL : 0 < L := rateLate u hu
  have hOld := old_le.trans_lt hu
  have hRoom : (G.room sign j).start < u := (G.common_start sign j).symm ▸ hOld
  obtain ⟨topPos, topWide, _, topPhase, topCos⟩ :=
    good_contour_facts G det sign j hOld (lateS u hu).2.1
  obtain ⟨gPos, gWide, gPhase⟩ := root u hu
  have collarPos : 0 < collar := (G.room sign j).collar_positive u hRoom
  have small : collar < top / 4 := ((G.room sign j).collar_small u hRoom).2
  have edgePos : 0 < edge := by dsimp [edge]; linarith
  have edgeTop : edge < top := by dsimp [edge]; linarith
  have topRange : top < width / L :=
    topWide.trans (div_lt_div_of_pos_right (lt_of_lt_of_le Real.pi_lt_four wide) hL)
  have gRange : g u < width / L :=
    gWide.trans (div_lt_div_of_pos_right (by linarith) hL)
  have limitPos : 0 < width / L := div_pos (by linarith) hL
  have inRange {x : ℝ} (hx : 0 ≤ x) (hwide : x < width / L) :
      x ∈ Ioo (-(width / L)) (width / L) :=
    ⟨(neg_lt_zero.mpr limitPos).trans_le hx, hwide⟩
  have range_in (t : ℝ) (ht : t ∈ Icc edge top) : |t| < width / L := by
    rw [abs_of_nonneg (edgePos.le.trans ht.1)]
    exact ht.2.trans_lt topRange
  have speed (t : ℝ) (ht : t ∈ Icc edge top) :
      ∃ d, HasDerivAt phase d t ∧ |d - L| ≤ H.error.value u * L :=
    th_speed H sign le_rfl (start_le.trans_lt hu) (range_in t ht)
  obtain ⟨x, hx, slope⟩ := exists_deriv_eq_slope phase edgeTop
    (fun t ht => by
      obtain ⟨_, derivative, _⟩ := speed t ht
      exact derivative.continuousAt.continuousWithinAt)
    (fun t ht => by
      obtain ⟨_, derivative, _⟩ := speed t (Ioo_subset_Icc_self ht)
      exact derivative.differentiableAt.differentiableWithinAt)
  obtain ⟨d, derivative, close⟩ := speed x (Ioo_subset_Icc_self hx)
  rw [derivative.deriv] at slope
  have slopeMul : phase top - phase edge = d * (top - edge) :=
    ((eq_div_iff (sub_ne_zero.mpr edgeTop.ne')).mp slope).symm
  have hSpeed : d ≤ (3 / 2 : ℝ) * L := by
    have err := mul_le_mul_of_nonneg_right (lateS u hu).1 hL.le
    linarith [(abs_le.mp close).2]
  have diff : phase top - phase edge ≤ (3 / 4 : ℝ) * (G.epsilon j / L) := by
    calc
      phase top - phase edge = d * (2 * collar) := by
        rw [slopeMul]
        congr 1
        dsimp [edge]
        ring
      _ ≤ (3 / 2 : ℝ) * L * (2 * collar) :=
        mul_le_mul_of_nonneg_right hSpeed (by positivity)
      _ ≤ (3 / 2 : ℝ) * L * (2 * (G.epsilon j / (4 * L ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (G.collar_width_quarter sign j u hRoom)
          (by norm_num)) (by positivity)
      _ = (3 / 4 : ℝ) * (G.epsilon j / L) := by field_simp [hL.ne']
  have mono := th_strictMonoOn H sign (le_refl j) (start_le.trans_lt hu)
    ((lateS u hu).1.trans_lt (by norm_num))
  have phaseOrder : phase edge < phase top :=
    mono (inRange edgePos.le (edgeTop.trans topRange)) (inRange topPos.le topRange) edgeTop
  have phaseZero : phase 0 = 0 := th_zero H (by linarith) sign (le_refl j) (start_le.trans_lt hu)
  have edgePhasePos : 0 ≤ phase edge := by
    rw [← phaseZero]
    exact mono.monotoneOn (inRange le_rfl limitPos)
      (inRange edgePos.le (edgeTop.trans topRange)) edgePos.le
  have cosEdge : Real.cos (phase edge) < level u := by
    have bound := cos_le_cos_add (phase top) (phase edge)
    rw [abs_of_nonneg (sub_nonneg.mpr phaseOrder.le)] at bound
    have topEq : Real.cos (phase top) = G.epsilon j / L := topCos
    have targetEq : level u = 2 * (G.epsilon j / L) := by dsimp [level, L]; ring
    rw [topEq] at bound
    rw [targetEq]
    linarith [div_pos (G.epsilon_positive j) hL]
  have edgeArccos : Real.arccos (Real.cos (phase edge)) = phase edge :=
    Real.arccos_cos edgePhasePos (by linarith [topPhase, phaseOrder, Real.pi_pos])
  have phaseEarlier : phase (g u) < phase edge := by
    rw [show phase (g u) = Real.arccos (level u) from gPhase, ← edgeArccos]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) cosEdge (levelRange u hu).2.le
  refine ⟨gPos, ?_, ?_⟩
  · exact (mono.lt_iff_lt (inRange gPos.le gRange) (inRange edgePos.le (edgeTop.trans topRange))).mp phaseEarlier
  · rw [gPhase]
    exact cos_arccos_of (levelRange u hu).1.le (levelRange u hu).2.le

#print axioms exists_good_contour_below_collar

end Hilbert16.OneRateLayers.PathSupply
