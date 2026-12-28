import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorForwardStrip
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagContours.Regime
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.CommonGapModulus
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.ExpDominates
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FamilyStarts
noncomputable section

namespace Hilbert16.RawPackets.FrameDispersal

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets.FramePathSupply Hilbert16.FlagContours
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- Chosen later-order controls on the actual path and ordinary function.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
structure ContinueMemberControl {R : PacketRequest m n k b}
    (t : PacketTest F n b R) (N J : ℕ) (start width constant : ℝ)
    (power : ℕ) (error : VanishingModulus) (exceptional : ℕ → VanishingModulus)
    (jetModulus : VanishingModulus) where
  context : ChartPathContext E t.path t.ordinary.value
  determination : ∀ sign j, t.geometry.determination sign j =
    chartDetermination E t.path t.ordinary.value context.region context.region_open context.analytic
  estimates : PathEstimates t.path
    (fun _ _ => chartDetermination E t.path t.ordinary.value
      context.region context.region_open context.analytic) N width start
  constant_bound : estimates.constant ≤ constant
  power_bound : estimates.polylogPower ≤ power
  error_bound : ∀ u, estimates.error.value u ≤ error.value u
  exceptional_bound : ∀ p u, (estimates.exceptional_error p).value u ≤ (exceptional p).value u
  background : Fin m → Fin m → ControlledBackground J
  background_domain : ∀ j l, angularRange t.path j width start ⊆ (background j l).domain
  background_value : ∀ j l, Set.EqOn (background j l).value
    (fun z => E.background (t.ordinary.value z) l) (angularRange t.path j width start)
  background_reference : ∀ j l u, (background j l).reference u = (t.path.referenceBackground u l : ℂ)
  background_bound : ∀ j l, (background j l).constant ≤ constant
  ordinary : OrdinaryTest n b N
  ordinary_value : ordinary.value = t.ordinary.value
  ordinary_start_lower : start ≤ ordinary.start
  ordinary_start_upper : ordinary.start ≤ start + 1
  ordinary_domain : ordinary.domain ⊆ context.region
  ordinary_jets : ∀ j r, 0 < r → r ≤ N → ∀ u : ℝ, (u : ℂ) ∈ ordinary.domain →
    ‖realJet r (fun v => (ordinary.real_reference v j : ℂ)) u‖ ≤ jetModulus.value u
  derivative : ∀ j z, z ∈ angularRange t.path j width start → ‖deriv t.ordinary.value z‖ ≤ constant

/-- Common later-order data and the geometries at all sufficiently large shifts.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77. -/
structure ContinueAllShiftsGeometryData (X : FrameDispersal E)
    {V : PacketAvailability X.core X.plan} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V 2 R) (R' : PacketRequest m n k b) where
  order : ℕ
  offset : ℝ
  width : ℝ
  constant : ℝ
  power : ℕ
  error : VanishingModulus
  exceptional : ℕ → VanishingModulus
  jetModulus : VanishingModulus
  order_large : (X.plan R').working.jetOrder + (X.plan R').working.taylorOrder + 2 ≤ order
  offset_nonnegative : 0 ≤ offset
  width_large : 4 ≤ width
  constant_positive : 0 < constant
  controls : ∀ q, ContinueMemberControl (E := E) (S.family.test q)
    ((X.plan R').working.jetOrder + (X.plan R').working.taylorOrder) order
    ((S.family.test q).workingAnchor + offset) width constant power error exceptional jetModulus
  epsilon : Fin m → ℝ
  epsilon_positive : ∀ j, 0 < epsilon j
  epsilon_half : ∀ j, epsilon j ≤ 1 / 2
  epsilon_old : ∀ q j, epsilon j ≤ (S.family.test q).geometry.epsilon j
  epsilon_retained : ∀ q j, j ∈ R.retainedJoins → epsilon j = (S.family.test q).geometry.epsilon j
  epsilon_request : ∀ j, epsilon j ≤ (X.plan R').working.maximumJoinEpsilon j
  sideWeight : ℝ
  sideWeight_request : (X.plan R').working.minimumSideWeight ≤ sideWeight
  geometryConstant : ℝ
  bufferPower : ℕ
  buffer_large : 8 ≤ bufferPower
  geometryError : VanishingModulus
  time : ℝ
  error_small : ∀ u, time ≤ u → error.value u ≤ 1 / 100
  geometryError_small : ∀ u, time ≤ u → geometryError.value u ≤ 1 / 8
  jetModulus_small : ∀ u, time ≤ u → jetModulus.value u ≤ 1
  baseShift : ℝ
  baseShift_nonnegative : 0 ≤ baseShift
  backstep : (X.plan R').working.backstep ≤ R.backstep + baseShift
  far : ∀ x : {shift : ℝ // baseShift ≤ shift} × ℕ, ∀ u,
    (S.family.test x.2).workingAnchor + x.1.val - (X.plan R').working.backstep - 3 < u →
      (S.family.test x.2).workingAnchor - R.backstep < u ∧ time + 2 < u ∧
        (S.family.test x.2).workingAnchor + offset + 2 < u
  regime : ∀ x : {shift : ℝ // baseShift ≤ shift} × ℕ, ∀ u,
    (S.family.test x.2).workingAnchor + x.1.val - (X.plan R').working.backstep - 3 < u →
      Regime (controls x.2).estimates constant power sideWeight (posMin epsilon) u
  geometry : ∀ x : {shift : ℝ // baseShift ≤ shift} × ℕ, AngularGeometry (S.family.test x.2).path
  geometry_start : ∀ x, (geometry x).commonStart =
    (S.family.test x.2).workingAnchor + x.1.val - (X.plan R').working.backstep
  geometry_determination : ∀ x sign j, (geometry x).determination sign j =
    chartDetermination E (S.family.test x.2).path (S.family.test x.2).ordinary.value
      (controls x.2).context.region (controls x.2).context.region_open (controls x.2).context.analytic
  geometry_weight : ∀ x, (geometry x).sideWeight = sideWeight
  geometry_sidePower : ∀ x, (geometry x).sidePower = (S.family.test x.2).geometry.sidePower
  geometry_epsilon : ∀ x, (geometry x).epsilon = epsilon
  geometry_constant : ∀ x, (geometry x).constant = geometryConstant
  geometry_error : ∀ x, (geometry x).error = geometryError
  geometry_order : ∀ x, (geometry x).jetOrder =
    (X.plan R').working.jetOrder + (X.plan R').working.taylorOrder
  geometry_power : ∀ x, (geometry x).polylogPower = power
  geometry_buffer : ∀ x, (geometry x).bufferPower = bufferPower
  geometry_rooms : ∀ x sign j z, z ∈ ((geometry x).room sign j).domain →
    z ∈ ((S.family.test x.2).geometry.room sign j).domain ∧
      z ∈ angularRange (S.family.test x.2).path j width ((S.family.test x.2).workingAnchor + offset) ∧
        |z.im| < 1 ∧ 50 ≤ (S.family.test x.2).path.rate j z.re
  geometry_cut : ∀ x sign j u, (geometry x).commonStart < u →
    ((geometry x).room sign j).upper u ≤ ((geometry x).room sign j).side u +
      2 * ((geometry x).room sign j).sideWidth u ∧
    ((geometry x).room sign j).sideWidth u ≤
      2 / (geometryConstant * (S.family.test x.2).path.rate j u *
        (1 + (S.family.test x.2).path.referenceLog j u) ^ bufferPower) ∧
    ((S.family.test x.2).geometry.room sign j).lower u ≤ ((geometry x).room sign j).lower u
  geometry_good : ∀ x sign j, epsilon j = (S.family.test x.2).geometry.epsilon j →
    ∀ u, (geometry x).commonStart < u →
      ((geometry x).room sign j).good u = ((S.family.test x.2).geometry.room sign j).good u
  geometry_collar : ∀ x sign j, epsilon j = (S.family.test x.2).geometry.epsilon j →
    ∀ z ∈ ((geometry x).room sign j).collar, z ∈ ((S.family.test x.2).geometry.room sign j).collar

open private exists_memberGeometry uniform_large from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily

/- Proof sketch. Copy the fixed-order controls, common margins, gap/error modulus
and clock-free largeness preparation. Set the old coverage floor to zero, choose
one geometric shift floor, and apply exists_memberGeometry for every pair.
The fields retain the actual chosen contexts/estimates/backgrounds and geometry;
no new ordinary test, coverage threshold or evaluation is chosen here.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77. -/
/-- Common geometry data precede coverage for one later finite request.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77. -/
private theorem exists_continueAllShifts_geometryData_after (X : FrameDispersal E)
    {V : PacketAvailability X.core X.plan} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V 2 R)
    (hmem : ∀ q, SuppliedTest E (S.family.test q) (S.evaluation q).lift ∧
      ChartTestRooms E (S.family.test q))
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hkeep : (X.plan R').working.ordinary = R'.ordinary)
    (hstarts : ChartFamilyStarts E S.family.test) (floor : ℝ → ℝ) :
    ∃ D : ContinueAllShiftsGeometryData X S R', floor D.width ≤ D.baseShift := by
  classical
  -- The record stops before any ordinary enlargement, so these stay unused.
  have _ := hval
  have _ := hkeep
  have hlater : LaterRequestExtension R (X.plan R').working := X.plan_later R R' hext
  have hRb := R.backstep_nonnegative
  -- the controls of the later order from the base start `a_q + M`
  obtain ⟨J, M, width, Cst, p, err, exc, jm, hJ, hM, hwidth, hctrl⟩ :=
    hstarts.1 ((X.plan R').working.jetOrder + (X.plan R').working.taylorOrder)
  have hctrl0 : ∀ q, ChartPathControlFrom E (S.family.test q)
      ((X.plan R').working.jetOrder + (X.plan R').working.taylorOrder) J width Cst p err exc jm
      ((S.family.test q).workingAnchor + M) := fun q => hctrl q _ le_rfl
  unfold ChartPathControlFrom at hctrl0
  choose Cx hdet hHex hbg hOex hder using hctrl0
  choose H hH using hHex
  choose cbg hcbg using hbg
  choose O1 hO1 using hOex
  have hCst : 0 < Cst := lt_of_lt_of_le (H 0).constant_positive (hH 0).1
  -- the common margins
  have hεc : ∀ j, S.controls.epsilon j ≤ 1 / 2 := fun j => by
    rw [← S.controls.epsilon_fixed 0 j]
    exact (hmem 0).1.2.1 j
  obtain ⟨ε', hε'⟩ : ∃ ε' : Fin m → ℝ, ε' = fun j => if j ∈ R.retainedJoins then
      S.controls.epsilon j else min ((X.plan R').working.maximumJoinEpsilon j)
        (S.controls.epsilon j) := ⟨_, rfl⟩
  have hε'pos : ∀ j, 0 < ε' j := fun j => by
    rw [hε']
    dsimp only
    split_ifs
    · exact S.controls.epsilon_positive j
    · exact lt_min ((X.plan R').working.maximumJoinEpsilon_positive j)
        (S.controls.epsilon_positive j)
  have hε'le : ∀ j, ε' j ≤ S.controls.epsilon j := fun j => by
    rw [hε']
    dsimp only
    split_ifs
    · exact le_rfl
    · exact min_le_right _ _
  have hε'h : ∀ j, ε' j ≤ 1 / 2 := fun j => (hε'le j).trans (hεc j)
  have hε'0 : ∀ q j, ε' j ≤ (S.family.test q).geometry.epsilon j := fun q j => by
    rw [S.controls.epsilon_fixed q j]
    exact hε'le j
  have hε'ret : ∀ q j, j ∈ R.retainedJoins → ε' j = (S.family.test q).geometry.epsilon j :=
    fun q j hj => by
      rw [S.controls.epsilon_fixed q j, hε']
      dsimp only
      rw [ite_eq_left hj]
  have hε'R : ∀ j, ε' j ≤ (X.plan R').working.maximumJoinEpsilon j := fun j => by
    by_cases hj : j ∈ R.retainedJoins
    · rw [hε'ret 0 j hj]
      exact ((S.family.test 0).join_epsilon_guard j).trans (hlater.2.1 j hj)
    · rw [hε']
      dsimp only
      rw [ite_eq_right hj]
      exact min_le_left _ _
  have hεm := (posMin_spec hε'pos).1
  -- the common side weight, constants and powers
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = max (max (X.plan R').working.minimumSideWeight
      S.controls.sideWeight) (dominanceWeight F) := ⟨_, rfl⟩
  have hwd : dominanceWeight F ≤ w := by rw [hw]; exact le_max_right _ _
  have hwR : (X.plan R').working.minimumSideWeight ≤ w := by
    rw [hw]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hw0 : ∀ q, (S.family.test q).geometry.sideWeight ≤ w := fun q => by
    rw [hw]
    exact (S.controls.side_weight_bound q).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hwpos : 0 < w := lt_of_lt_of_le (by norm_num) ((dominanceWeight_ge F).trans hwd)
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = max (2 * (Cst + width + 100))
      (4 * S.family.commonBound) := ⟨_, rfl⟩
  have hC'1 : 2 * (Cst + width + 100) ≤ C' := by rw [hC']; exact le_max_left _ _
  have hC'2 : ∀ q, 4 * (S.family.test q).geometry.constant ≤ C' := fun q => by
    rw [hC']
    exact (mul_le_mul_of_nonneg_left (S.family.geometry_bound q) (by norm_num)).trans
      (le_max_right _ _)
  obtain ⟨b', hb'⟩ : ∃ b' : ℕ, b' = max 8 S.controls.bufferPower := ⟨_, rfl⟩
  have hb'8 : 8 ≤ b' := by rw [hb']; exact le_max_left _ _
  have hb'0 : ∀ q, (S.family.test q).geometry.bufferPower ≤ b' := fun q => by
    rw [hb']; exact (S.controls.buffer_bound q).trans (le_max_right _ _)
  -- uniform largeness of the reference logarithms and gaps
  obtain ⟨Lf, hLf⟩ := eventually_atTop.1 (eventually_Qf m (w := w) hCst.le hεm p)
  obtain ⟨Lg, hLg⟩ := eventually_atTop.1 (eventually_Qg m hCst.le hwpos hεm p)
  obtain ⟨Le, hLe⟩ := exists_exp_dominates (400 * S.family.commonBound) S.controls.bufferPower
  obtain ⟨Ub, hUb⟩ := uniform_large S.family S.forward (max (max Lf Lg) (max Le 1))
  have hLbig : Lf ≤ max (max Lf Lg) (max Le 1) ∧ Lg ≤ max (max Lf Lg) (max Le 1) ∧
      Le ≤ max (max Lf Lg) (max Le 1) ∧ 1 ≤ max (max Lf Lg) (max Le 1) := by
    simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  -- the common gap modulus and error modulus
  obtain ⟨Gm, hGm⟩ := exists_commonGapModulus (fun q => (S.family.test q).path)
    (fun q => max ((S.family.test q).workingAnchor + M) Ub) Cst p hCst.le
    (fun q u hu i l hil => by
      have h1 := (le_max_left _ _).trans_lt hu
      have h2 := (le_max_right _ _).trans_lt hu
      have := (hUb q u (by linarith [hM, hRb]) h2.le).2 i l hil
      linarith [hLbig.2.2.2])
    (fun c => by
      obtain ⟨U, hU⟩ := uniform_large S.family S.forward c
      exact ⟨U, fun q u hu hUu i l hil => (hU q u (by
        have h1 := (le_max_left _ _).trans_lt hu
        linarith [hM, hRb]) hUu).2 i l hil⟩)
  obtain ⟨Er, hEr⟩ : ∃ Er : VanishingModulus,
      ∀ u, Er.value u = err.value u + (exc 8).value u + Gm.value u :=
    ⟨{ value := fun u => err.value u + (exc 8).value u + Gm.value u
       nonnegative := fun u => by
         have := err.nonnegative u; have := (exc 8).nonnegative u; have := Gm.nonnegative u
         linarith
       tends_zero := by simpa using (err.tends_zero.add (exc 8).tends_zero).add Gm.tends_zero },
      fun _ => rfl⟩
  -- the remaining common times; the coverage clock is unused, so its floor is zero
  obtain ⟨Ue, hUe⟩ := eventually_atTop.1
    (err.tends_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)))
  obtain ⟨Ug, hUg⟩ := eventually_atTop.1
    (S.family.geometry_error.tends_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)))
  obtain ⟨UE, hUE⟩ := eventually_atTop.1
    (Er.tends_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  obtain ⟨Uj, hUj⟩ := eventually_atTop.1
    (jm.tends_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let Uc : ℝ := 0
  obtain ⟨Ua, hUa⟩ : ∃ U : ℝ, Ub ≤ U ∧ Uc ≤ U ∧ Ue ≤ U ∧ Ug ≤ U ∧ UE ≤ U ∧ Uj ≤ U :=
    ⟨max (max (max Ub Uc) (max Ue Ug)) (max UE Uj), by
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  -- the common shift threshold
  let oldFloor := max (max 0 ((X.plan R').working.backstep - R.backstep + 3))
    (max (M + (X.plan R').working.backstep + 5)
      (Ua + S.family.anchorFloor + (X.plan R').working.backstep + 5))
  let ms := max oldFloor (floor width)
  have old_le_ms : oldFloor ≤ ms := le_max_left _ _
  have hms0 : 0 ≤ ms := (le_max_left _ _).trans ((le_max_left _ _).trans old_le_ms)
  have hms1 : (X.plan R').working.backstep - R.backstep + 3 ≤ ms :=
    (le_max_right _ _).trans ((le_max_left _ _).trans old_le_ms)
  have hms2 : M + (X.plan R').working.backstep + 5 ≤ ms :=
    (le_max_left _ _).trans ((le_max_right _ _).trans old_le_ms)
  have hms3 : Ua + S.family.anchorFloor + (X.plan R').working.backstep + 5 ≤ ms :=
    (le_max_right _ _).trans ((le_max_right _ _).trans old_le_ms)
  -- basic inequalities of the members
  have hanchor : ∀ q, -S.family.anchorFloor ≤ (S.family.test q).workingAnchor := fun q =>
    (S.family.anchor_floor q).trans (S.family.test q).working_anchor_after_tuning
  have hold : ∀ q, (S.family.test q).geometry.commonStart ≤
      (S.family.test q).workingAnchor - R.backstep := fun q =>
    (S.family.test q).geometry_backstep.le
  -- every point beyond the moved floor minus one is past every common time
  have hfar : ∀ (x : {shift : ℝ // ms ≤ shift} × ℕ) (u : ℝ),
      (S.family.test x.2).workingAnchor + x.1.val - (X.plan R').working.backstep - 3 < u →
        (S.family.test x.2).workingAnchor - R.backstep < u ∧ Ua + 2 < u ∧
          (S.family.test x.2).workingAnchor + M + 2 < u := by
    intro x u hu
    have hshift : ms ≤ x.1.val := x.1.property
    have := hanchor x.2
    refine ⟨by linarith, by linarith, by linarith⟩
  -- the regime of the later-order estimates, for every shift past the floor
  have hreg : ∀ (x : {shift : ℝ // ms ≤ shift} × ℕ) (u : ℝ),
      (S.family.test x.2).workingAnchor + x.1.val - (X.plan R').working.backstep - 3 < u →
        Regime (H x.2) Cst p w (posMin ε') u := by
    intro x u hu
    obtain ⟨hu1, hu2, hu3⟩ := hfar x u hu
    obtain ⟨hf, hg⟩ := hUb x.2 u hu1.le (by linarith [hUa.1])
    exact ⟨by linarith, ((hH x.2).2.2.1 u).trans (hUe u (by linarith [hUa.2.2.1])),
      fun i => hLf _ (hLbig.1.trans (hf i)), fun i l hil => hLg _ (hLbig.2.1.trans (hg i l hil))⟩
  -- the later geometries, one for each pair, from the same chosen estimates
  have hgeom := fun (x : {shift : ℝ // ms ≤ shift} × ℕ) =>
    have hshift : ms ≤ x.1.val := x.1.property
    exists_memberGeometry (H x.2) (S.family.test x.2).geometry (hdet x.2) Cst p w ε'
      Er C' b' ((S.family.test x.2).workingAnchor + x.1.val - (X.plan R').working.backstep)
      (hH x.2).1 (hH x.2).2.1 hwidth hwd (hw0 x.2) hε'pos hε'h (hε'0 x.2)
      (by linarith [hms2]) (by linarith [(S.family.test x.2).path_backstep, hms1])
      (by linarith [hold x.2, hms1])
      (fun u hu => hreg x u (by linarith))
      (fun u _ => by
        rw [hEr]
        have := (hH x.2).2.2.1 u; have := (exc 8).nonnegative u; have := Gm.nonnegative u
        linarith)
      (fun u _ => by
        rw [hEr]
        have := (hH x.2).2.2.2 8 u; have := err.nonnegative u; have := Gm.nonnegative u
        linarith)
      (fun u hu i l hil => by
        rw [hEr]
        obtain ⟨-, hu2, hu3⟩ := hfar x u (by linarith)
        have h1 := gapRatio_le_gapSum Cst p (S.family.test x.2).path u hil
        have h2 := hGm x.2 u (max_lt (by linarith) (by linarith [hUa.1]))
        have := err.nonnegative u; have := (exc 8).nonnegative u
        linarith)
      (fun u hu => by
        obtain ⟨hu1, hu2, -⟩ := hfar x u (by linarith)
        exact (S.family.geometry_error_bound x.2 u hu1.le).trans (hUg u (by linarith [hUa.2.2.2.1])))
      (fun u hu j => by
        obtain ⟨hu1, hu2, -⟩ := hfar x u (by linarith)
        have hfj := (hUb x.2 u hu1.le (by linarith [hUa.1])).1 j
        have hLej : Le ≤ (S.family.test x.2).path.referenceLog j u := hLbig.2.2.1.trans hfj
        have h1 : (1 : ℝ) ≤ 1 + (S.family.test x.2).path.referenceLog j u := by
          linarith [hLbig.2.2.2]
        have hpow : (1 + (S.family.test x.2).path.referenceLog j u) ^
            (S.family.test x.2).geometry.bufferPower ≤
            (1 + (S.family.test x.2).path.referenceLog j u) ^ S.controls.bufferPower :=
          pow_le_pow_right₀ h1 (S.controls.buffer_bound x.2)
        have hc0 := (S.family.test x.2).geometry.constant_positive
        have hcb := S.family.geometry_bound x.2
        have hp0 : 0 ≤ (1 + (S.family.test x.2).path.referenceLog j u) ^
            (S.family.test x.2).geometry.bufferPower := by positivity
        calc 400 * (S.family.test x.2).geometry.constant *
              (1 + (S.family.test x.2).path.referenceLog j u) ^
                (S.family.test x.2).geometry.bufferPower
            ≤ 400 * S.family.commonBound *
              (1 + (S.family.test x.2).path.referenceLog j u) ^ S.controls.bufferPower := by
              apply mul_le_mul (by linarith) hpow hp0 (by linarith)
          _ ≤ Real.exp ((S.family.test x.2).path.referenceLog j u) := hLe _ hLej)
      hC'1 (hC'2 x.2) hb'8 (hb'0 x.2)
  choose G hGs hGd hGw hGp hGe hGc hGerr hGj hGpl hGb hGroom hGcut hGgood hGcol using hgeom
  let ctrl : ∀ q, ContinueMemberControl (E := E) (S.family.test q)
      ((X.plan R').working.jetOrder + (X.plan R').working.taylorOrder) J
      ((S.family.test q).workingAnchor + M) width Cst p err exc jm := fun q =>
    { context := Cx q
      determination := hdet q
      estimates := H q
      constant_bound := (hH q).1
      power_bound := (hH q).2.1
      error_bound := (hH q).2.2.1
      exceptional_bound := (hH q).2.2.2
      background := cbg q
      background_domain := fun j l => (hcbg q j l).1
      background_value := fun j l => (hcbg q j l).2.1
      background_reference := fun j l => (hcbg q j l).2.2.1
      background_bound := fun j l => (hcbg q j l).2.2.2
      ordinary := O1 q
      ordinary_value := (hO1 q).1
      ordinary_start_lower := (hO1 q).2.1
      ordinary_start_upper := (hO1 q).2.2.1
      ordinary_domain := (hO1 q).2.2.2.1
      ordinary_jets := (hO1 q).2.2.2.2
      derivative := hder q }
  exact ⟨{
    order := J
    offset := M
    width := width
    constant := Cst
    power := p
    error := err
    exceptional := exc
    jetModulus := jm
    order_large := hJ
    offset_nonnegative := hM
    width_large := hwidth
    constant_positive := hCst
    controls := ctrl
    epsilon := ε'
    epsilon_positive := hε'pos
    epsilon_half := hε'h
    epsilon_old := hε'0
    epsilon_retained := hε'ret
    epsilon_request := hε'R
    sideWeight := w
    sideWeight_request := hwR
    geometryConstant := C'
    bufferPower := b'
    buffer_large := hb'8
    geometryError := Er
    time := Ua
    error_small := fun u hu => hUe u (hUa.2.2.1.trans hu)
    geometryError_small := fun u hu => hUE u (hUa.2.2.2.2.1.trans hu)
    jetModulus_small := fun u hu => hUj u (hUa.2.2.2.2.2.trans hu)
    baseShift := ms
    baseShift_nonnegative := hms0
    backstep := by linarith
    far := hfar
    regime := hreg
    geometry := G
    geometry_start := hGs
    geometry_determination := hGd
    geometry_weight := hGw
    geometry_sidePower := hGp
    geometry_epsilon := hGe
    geometry_constant := hGc
    geometry_error := hGerr
    geometry_order := hGj
    geometry_power := hGpl
    geometry_buffer := hGb
    geometry_rooms := hGroom
    geometry_cut := fun x sign j u hu => hGcut x sign j u (hGs x ▸ hu)
    geometry_good := fun x sign j hj u hu => hGgood x sign j hj u (hGs x ▸ hu)
    geometry_collar := hGcol
  }, le_max_right _ _⟩


/-- Common geometry data precede coverage for a later finite request. -/
theorem exists_continueAllShifts_geometryData (X : FrameDispersal E)
    {V : PacketAvailability X.core X.plan} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V 2 R)
    (hmem : ∀ q, SuppliedTest E (S.family.test q) (S.evaluation q).lift ∧
      ChartTestRooms E (S.family.test q))
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hkeep : (X.plan R').working.ordinary = R'.ordinary)
    (hstarts : ChartFamilyStarts E S.family.test) :
    Nonempty (ContinueAllShiftsGeometryData X S R') := by
  obtain ⟨D, _⟩ := exists_continueAllShifts_geometryData_after X S hmem R' hext hval hkeep hstarts
    (fun _ => 0)
  exact ⟨D⟩

/-- The selected geometries can start far enough for the unit-strip controls
of the retained ordinary functions to pay every requested comparison. -/
theorem exists_continueAllShifts_geometryData_withTaylor (X : FrameDispersal E)
    {V : PacketAvailability X.core X.plan} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V 2 R)
    (hmem : ∀ q, SuppliedTest E (S.family.test q) (S.evaluation q).lift ∧
      ChartTestRooms E (S.family.test q))
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hkeep : (X.plan R').working.ordinary = R'.ordinary)
    (hstarts : ChartFamilyStarts E S.family.test) :
    ∃ D : ContinueAllShiftsGeometryData X S R',
      OrdinaryDerivativeTaylor
        (fun x : {shift : ℝ // D.baseShift ≤ shift} × ℕ => (S.family.test x.2).ordinary)
        (fun x sign j => ((D.geometry x).room sign j).domain) (X.plan R').working.taylorOrder := by
  obtain ⟨offset, bound, _, nonnegative, strip⟩ := hstarts.2
  let backstep := (X.plan R').working.backstep
  let floor (width : ℝ) := max (offset + backstep + 1)
    (Real.log (2 * width) + S.family.anchorFloor + backstep)
  obtain ⟨D, late⟩ := exists_continueAllShifts_geometryData_after X S hmem R' hext hval hkeep hstarts floor
  refine ⟨D, OrdinaryDerivativeTaylor.of_forwardUnitStrip
    (fun i => (S.family.test i).ordinary) (fun x : {shift : ℝ // D.baseShift ≤ shift} × ℕ => x.2) _
    (fun i => (S.family.test i).workingAnchor + offset) (X.plan R').working.taylorOrder nonnegative
    (fun i z front thin => (strip i z front thin).1) (fun i z front thin => (strip i z front thin).2) ?_⟩
  intro x sign j z inside
  have front : (D.geometry x).commonStart < z.re := by
    have h := inside.1
    rwa [(D.geometry x).common_start sign j] at h
  have room := front
  rw [D.geometry_start x] at room
  have shift : floor D.width ≤ x.1.val := late.trans x.1.property
  have after : offset + backstep + 1 ≤ x.1.val := (le_max_left _ _).trans shift
  have afterWidth : Real.log (2 * D.width) + S.family.anchorFloor + backstep ≤ x.1.val :=
    (le_max_right _ _).trans shift
  have anchor := (S.family.anchor_floor x.2).trans (S.family.test x.2).working_anchor_after_tuning
  have log_le : Real.log (2 * D.width) ≤ z.re := by linarith
  have rate := exp_le_rate (D.geometry x) sign j front
  have positive := (Real.exp_pos _).trans_le rate
  have widthPositive : 0 < 2 * D.width := by linarith [D.width_large]
  have boundWidth : 2 * D.width ≤ (S.family.test x.2).path.rate j z.re := by
    rw [← Real.exp_log widthPositive]
    exact (Real.exp_le_exp.mpr log_le).trans rate
  have half : D.width / (S.family.test x.2).path.rate j z.re ≤ 1 / 2 :=
    (div_le_iff₀ positive).mpr (by linarith)
  exact ⟨by linarith, (D.geometry_rooms x sign j z inside).2.1.2.le.trans half⟩

#print axioms exists_continueAllShifts_geometryData_withTaylor

end Hilbert16.RawPackets.FrameDispersal
