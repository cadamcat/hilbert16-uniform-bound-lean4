import Batteries.Tactic.OpenPrivate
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
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.CommonGapModulus
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.ExpDominates
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CommonGeometryData
/-! # Uniform geometric shifts from actual later-order controls -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.FlagContours
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

open private exists_memberGeometry uniform_large
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily

variable {E : FlagChartExtension C} {Tag : Type} {core : PacketCore Tag F n b}
  {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R}
  {Av : PacketAvailability core plan}

set_option maxHeartbeats 800000 in
/-- One common shift prepares the later-order geometry of every member on
its original path, retaining the requested good contours and collars. -/
private theorem commonContinuationGeometry_exists_after (hm : 0 < m)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily Av 2 R)
    (heps : ∀ q j, (S.family.test q).geometry.epsilon j ≤ 1 / 2)
    (W : PacketRequest m n k b) (hlater : LaterRequestExtension R W)
    (hstarts : ChartFamilyStarts E S.family.test) (floor : ℝ → ℝ) :
    ∃ D : CommonContinuationGeometry E S W, floor D.width ≤ D.baseShift := by
  classical
  have hRb := R.backstep_nonnegative
  obtain ⟨J, M, width, Cst, p, err, exc, jm, hJ, hM, hwidth, hctrl⟩ :=
    hstarts.1 (W.jetOrder + W.taylorOrder)
  have hctrl0 : ∀ q, ChartPathControlFrom E (S.family.test q)
      (W.jetOrder + W.taylorOrder) J width Cst p err exc jm
      ((S.family.test q).workingAnchor + M) := fun q => hctrl q _ le_rfl
  unfold ChartPathControlFrom at hctrl0
  choose Cx hdet hHex hbg hOex hder using hctrl0
  choose H hH using hHex
  choose cbg hcbg using hbg
  choose O1 hO1 using hOex
  have hCst : 0 < Cst := lt_of_lt_of_le (H 0).constant_positive (hH 0).1
  have hεc : ∀ j, S.controls.epsilon j ≤ 1 / 2 := fun j => by
    rw [← S.controls.epsilon_fixed 0 j]
    exact heps 0 j
  obtain ⟨ε', hε'⟩ : ∃ ε' : Fin m → ℝ, ε' = fun j => if j ∈ R.retainedJoins then
      S.controls.epsilon j else min (W.maximumJoinEpsilon j)
        (S.controls.epsilon j) := ⟨_, rfl⟩
  have hε'pos : ∀ j, 0 < ε' j := fun j => by
    rw [hε']
    dsimp only
    split_ifs
    · exact S.controls.epsilon_positive j
    · exact lt_min (W.maximumJoinEpsilon_positive j)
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
  have hε'R : ∀ j, ε' j ≤ W.maximumJoinEpsilon j := fun j => by
    by_cases hj : j ∈ R.retainedJoins
    · rw [hε'ret 0 j hj]
      exact ((S.family.test 0).join_epsilon_guard j).trans (hlater.2.1 j hj)
    · rw [hε']
      dsimp only
      rw [ite_eq_right hj]
      exact min_le_left _ _
  have hεm := (posMin_spec hε'pos).1
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = max (max W.minimumSideWeight
      S.controls.sideWeight) (dominanceWeight F) := ⟨_, rfl⟩
  have hwd : dominanceWeight F ≤ w := by rw [hw]; exact le_max_right _ _
  have hwR : W.minimumSideWeight ≤ w := by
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
  obtain ⟨Lf, hLf⟩ := eventually_atTop.1 (eventually_Qf m (w := w) hCst.le hεm p)
  obtain ⟨Lg, hLg⟩ := eventually_atTop.1 (eventually_Qg m hCst.le hwpos hεm p)
  obtain ⟨Le, hLe⟩ := exists_exp_dominates (400 * S.family.commonBound) S.controls.bufferPower
  obtain ⟨Ub, hUb⟩ := uniform_large S.family S.forward (max (max Lf Lg) (max Le 1))
  have hLbig : Lf ≤ max (max Lf Lg) (max Le 1) ∧ Lg ≤ max (max Lf Lg) (max Le 1) ∧
      Le ≤ max (max Lf Lg) (max Le 1) ∧ 1 ≤ max (max Lf Lg) (max Le 1) := by
    simp only [le_max_iff, le_refl, true_or, or_true, and_self]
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
  let oldFloor := max (max 0 (W.backstep - R.backstep + 3))
    (max (M + W.backstep + 5) (Ua + S.family.anchorFloor + W.backstep + 5))
  let ms := max oldFloor (floor width)
  have old_le_ms : oldFloor ≤ ms := le_max_left _ _
  have hms0 : 0 ≤ ms := (le_max_left _ _).trans ((le_max_left _ _).trans old_le_ms)
  have hms1 : W.backstep - R.backstep + 3 ≤ ms :=
    (le_max_right _ _).trans ((le_max_left _ _).trans old_le_ms)
  have hms2 : M + W.backstep + 5 ≤ ms :=
    (le_max_left _ _).trans ((le_max_right _ _).trans old_le_ms)
  have hms3 : Ua + S.family.anchorFloor + W.backstep + 5 ≤ ms :=
    (le_max_right _ _).trans ((le_max_right _ _).trans old_le_ms)
  have hanchor : ∀ q, -S.family.anchorFloor ≤ (S.family.test q).workingAnchor := fun q =>
    (S.family.anchor_floor q).trans (S.family.test q).working_anchor_after_tuning
  have hold : ∀ q, (S.family.test q).geometry.commonStart ≤
      (S.family.test q).workingAnchor - R.backstep := fun q =>
    (S.family.test q).geometry_backstep.le
  have hfar : ∀ (x : {shift : ℝ // ms ≤ shift} × ℕ) (u : ℝ),
      (S.family.test x.2).workingAnchor + x.1.val - W.backstep - 3 < u →
        (S.family.test x.2).workingAnchor - R.backstep < u ∧ Ua + 2 < u ∧
          (S.family.test x.2).workingAnchor + M + 2 < u := by
    intro x u hu
    have hshift : ms ≤ x.1.val := x.1.property
    have := hanchor x.2
    refine ⟨by linarith, by linarith, by linarith⟩
  have hreg : ∀ (x : {shift : ℝ // ms ≤ shift} × ℕ) (u : ℝ),
      (S.family.test x.2).workingAnchor + x.1.val - W.backstep - 3 < u →
        Regime (H x.2) Cst p w (posMin ε') u := by
    intro x u hu
    obtain ⟨hu1, hu2, hu3⟩ := hfar x u hu
    obtain ⟨hf, hg⟩ := hUb x.2 u hu1.le (by linarith [hUa.1])
    exact ⟨by linarith, ((hH x.2).2.2.1 u).trans (hUe u (by linarith [hUa.2.2.1])),
      fun i => hLf _ (hLbig.1.trans (hf i)), fun i l hil => hLg _ (hLbig.2.1.trans (hg i l hil))⟩
  have hgeom := fun (x : {shift : ℝ // ms ≤ shift} × ℕ) =>
    have hshift : ms ≤ x.1.val := x.1.property
    exists_memberGeometry (H x.2) (S.family.test x.2).geometry (hdet x.2) Cst p w ε'
      Er C' b' ((S.family.test x.2).workingAnchor + x.1.val - W.backstep)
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
  let ctrl : ∀ q, CommonPathControl E (S.family.test q)
      (W.jetOrder + W.taylorOrder) J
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


/-- Common later geometries on every original member. -/
theorem commonContinuationGeometry_exists (hm : 0 < m)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily Av 2 R)
    (heps : ∀ q j, (S.family.test q).geometry.epsilon j ≤ 1 / 2)
    (W : PacketRequest m n k b) (hlater : LaterRequestExtension R W)
    (hstarts : ChartFamilyStarts E S.family.test) :
    Nonempty (CommonContinuationGeometry E S W) := by
  obtain ⟨D, _⟩ := commonContinuationGeometry_exists_after hm S heps W hlater hstarts (fun _ => 0)
  exact ⟨D⟩

/-- Common later geometries whose actual rooms fit the differentiated
comparison supplied by the unchanged ordinary functions' unit strips. -/
theorem commonContinuationGeometry_exists_withTaylor (hm : 0 < m)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily Av 2 R)
    (heps : ∀ q j, (S.family.test q).geometry.epsilon j ≤ 1 / 2)
    (W : PacketRequest m n k b) (hlater : LaterRequestExtension R W)
    (hstarts : ChartFamilyStarts E S.family.test) :
    ∃ D : CommonContinuationGeometry E S W,
      OrdinaryDerivativeTaylor
        (fun x : {shift : ℝ // D.baseShift ≤ shift} × ℕ => (S.family.test x.2).ordinary)
        (fun x sign j => ((D.geometry x).room sign j).domain) W.taylorOrder := by
  obtain ⟨offset, bound, _, nonnegative, strip⟩ := hstarts.2
  let floor (width : ℝ) := max (offset + W.backstep + 1)
    (Real.log (2 * width) + S.family.anchorFloor + W.backstep)
  obtain ⟨D, late⟩ := commonContinuationGeometry_exists_after hm S heps W hlater hstarts floor
  refine ⟨D, OrdinaryDerivativeTaylor.of_forwardUnitStrip (fun i => (S.family.test i).ordinary)
    (fun x : {shift : ℝ // D.baseShift ≤ shift} × ℕ => x.2) _
    (fun i => (S.family.test i).workingAnchor + offset) W.taylorOrder nonnegative
    (fun i z front thin => (strip i z front thin).1) (fun i z front thin => (strip i z front thin).2) ?_⟩
  intro x sign j z inside
  have front : (D.geometry x).commonStart < z.re := by
    have h := inside.1
    rwa [(D.geometry x).common_start sign j] at h
  have room := front
  rw [D.geometry_start x] at room
  have shift : floor D.width ≤ x.1.val := late.trans x.1.property
  have after : offset + W.backstep + 1 ≤ x.1.val := (le_max_left _ _).trans shift
  have afterWidth : Real.log (2 * D.width) + S.family.anchorFloor + W.backstep ≤ x.1.val :=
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

#print axioms commonContinuationGeometry_exists_withTaylor

end Hilbert16.TerminalAtlas.InitialChartData
