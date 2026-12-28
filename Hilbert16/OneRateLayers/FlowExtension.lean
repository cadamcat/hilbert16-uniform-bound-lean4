import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.OneRateLayers.Pending.CompactComplexExtension
/-!
# Complex extension of a regular base flow

The actual real-analytic regular base flow extends holomorphically to one
common complex room around the closed slow interval, the state disk and the
ordinary parameter box. There its state derivative stays uniformly away from
zero and its values stay inside the field's state room.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Metric Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ComplexExtension
open scoped Topology

/-- A holomorphic extension of the actual base flow on a common complex box,
with a uniform lower bound on its state derivative and with values inside
the field's state room. Source: `07-regular.tex:29–40,68–75`. -/
structure LayerFlowExtension (S : LayerSpec) where
  timeRadius : ℝ
  time_positive : 0 < timeRadius
  time_inside : 16 * timeRadius < S.base.stateSlack
  stateRadius : ℝ
  state_positive : 0 < stateRadius
  state_inside : 16 * stateRadius < S.base.stateRadius
  parameterRadius : ℝ
  parameter_positive : 0 < parameterRadius
  parameter_inside : 16 * parameterRadius < S.base.parameterRadius
  flow : OneRatePoint S.ordinaryDimension → ℂ
  flow_analytic : AnalyticOnNhd ℂ flow (oneRateBox S.base.stateCenter
    S.base.parameterCenter timeRadius stateRadius parameterRadius)
  flow_real : ∀ (s z : ℝ) (η : Space S.ordinaryDimension),
    ((s : ℂ), (z : ℂ), complexify η) ∈ oneRateBox S.base.stateCenter
      S.base.parameterCenter timeRadius stateRadius parameterRadius →
    flow ((s : ℂ), (z : ℂ), complexify η) = (S.base.flow (η, s, z) : ℂ)
  flow_initial : ∀ z η, (0, z, η) ∈ oneRateBox S.base.stateCenter
    S.base.parameterCenter timeRadius stateRadius parameterRadius → flow (0, z, η) = z
  derivativeLower : ℝ
  derivativeLower_positive : 0 < derivativeLower
  derivative_lower : ∀ x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
    timeRadius stateRadius parameterRadius,
    derivativeLower ≤ ‖deriv (fun z => flow (x.1, z, x.2.2)) x.2.1‖
  flow_room : ∀ x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
    timeRadius stateRadius parameterRadius,
    ‖flow x - (S.base.stateCenter : ℂ)‖ < S.base.stateBound

/-- Coordinates of a one-rate point: time, state, then the ordinary parameters. -/
def oneRateEncode (p : ℕ) : OneRatePoint p →L[ℂ] (Fin (p + 2) → ℂ) :=
  ContinuousLinearMap.pi fun i => Fin.cases (motive := fun _ => OneRatePoint p →L[ℂ] ℂ)
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × ComplexSpace p))
    (Fin.cases (motive := fun _ => OneRatePoint p →L[ℂ] ℂ)
      ((ContinuousLinearMap.fst ℂ ℂ (ComplexSpace p)).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × ComplexSpace p)))
      (fun j => (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℂ ℂ (ComplexSpace p)).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × ComplexSpace p))))) i

@[simp] theorem oneRateEncode_zero (p : ℕ) (x : OneRatePoint p) : oneRateEncode p x 0 = x.1 := rfl

@[simp] theorem oneRateEncode_one (p : ℕ) (x : OneRatePoint p) :
    oneRateEncode p x (0 : Fin (p + 1)).succ = x.2.1 := rfl

@[simp] theorem oneRateEncode_param (p : ℕ) (x : OneRatePoint p) (j : Fin p) :
    oneRateEncode p x j.succ.succ = x.2.2 j := rfl

/-- Real coordinates of a real triple (parameters, time, state). -/
def oneRateDecode (p : ℕ) : (Fin (p + 2) → ℝ) →L[ℝ] Space p × ℝ × ℝ :=
  (ContinuousLinearMap.pi fun j : Fin p => ContinuousLinearMap.proj j.succ.succ).prod
    ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj (0 : Fin (p + 1)).succ))

theorem oneRateEncode_real (p : ℕ) (s z : ℝ) (η : Space p) :
    oneRateEncode p ((s : ℂ), (z : ℂ), complexify η) =
      realIntoComplex (Fin.cons s (Fin.cons z η) : Fin (p + 2) → ℝ) := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
  · rfl
  · rfl
  · rfl

theorem oneRateDecode_cons (p : ℕ) (s z : ℝ) (η : Space p) :
    oneRateDecode p (Fin.cons s (Fin.cons z η) : Fin (p + 2) → ℝ) = (η, s, z) := rfl

theorem oneRate_dist_encode_lt {p : ℕ} {x : OneRatePoint p} {s z : ℝ} {η : Space p} {ρ : ℝ}
    (hρ : 0 < ρ) (h1 : ‖x.1 - (s : ℂ)‖ < ρ) (h2 : ‖x.2.1 - (z : ℂ)‖ < ρ)
    (h3 : ‖x.2.2 - complexify η‖ < ρ) :
    dist (oneRateEncode p x) (realIntoComplex (Fin.cons s (Fin.cons z η) : Fin (p + 2) → ℝ)) < ρ := by
  rw [← oneRateEncode_real, dist_eq_norm, ← map_sub]
  refine (pi_norm_lt_iff hρ).2 fun i => ?_
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
  · exact h1
  · exact h2
  · exact (pi_norm_lt_iff hρ).1 h3 j

/-- The real-analytic regular base flow has a holomorphic extension on a
common complex room, with uniformly regular state derivative and values in
the state room. The real flow is analytic on an open set containing the
compact closed sub-box, and it is regular with a margin there.
Source: `07-regular.tex:29–40,68–75`. -/
theorem exists_layerFlowExtension (S : LayerSpec) : Nonempty (LayerFlowExtension S) := by
  classical
  set p := S.ordinaryDimension
  set B := S.base
  have hRz : 0 < B.stateRadius := B.stateRadius_positive
  have hRη : 0 < B.parameterRadius := B.parameterRadius_positive
  let D := oneRateDecode p
  let f : (Fin (p + 2) → ℝ) → ℝ := fun y => B.flow (D y)
  let U : Set (Fin (p + 2) → ℝ) := D ⁻¹' B.largerDomain
  have hUo : IsOpen U := B.larger_open.preimage D.continuous
  have hf : AnalyticOnNhd ℝ f U := fun y hy => (B.flow_analytic _ hy).comp (D.analyticAt y)
  let I : Fin (p + 2) → Set ℝ := fun i => Fin.cases (motive := fun _ => Set ℝ) (Icc 0 1)
    (Fin.cases (motive := fun _ => Set ℝ) (Icc (B.stateCenter - B.stateRadius / 2) (B.stateCenter + B.stateRadius / 2))
      (fun j => Icc (B.parameterCenter j - B.parameterRadius / 2) (B.parameterCenter j + B.parameterRadius / 2))) i
  let K : Set (Fin (p + 2) → ℝ) := univ.pi I
  have hK : IsCompact K := isCompact_univ_pi fun i => by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · exact isCompact_Icc
    · exact isCompact_Icc
    · exact isCompact_Icc
  have hKmem : ∀ (s z : ℝ) (η : Space p), s ∈ Icc (0 : ℝ) 1 → |z - B.stateCenter| ≤ B.stateRadius / 2 →
      ‖η - B.parameterCenter‖ ≤ B.parameterRadius / 2 → (Fin.cons s (Fin.cons z η) : Fin (p + 2) → ℝ) ∈ K := by
    intro s z η hs hz hη
    refine mem_univ_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · exact hs
    · change z ∈ Icc (B.stateCenter - B.stateRadius / 2) (B.stateCenter + B.stateRadius / 2)
      exact ⟨by linarith [(abs_le.1 hz).1], by linarith [(abs_le.1 hz).2]⟩
    · change η j ∈ Icc (B.parameterCenter j - B.parameterRadius / 2)
        (B.parameterCenter j + B.parameterRadius / 2)
      have hj := (pi_norm_le_iff_of_nonneg (by positivity)).1 hη j
      rw [Pi.sub_apply, Real.norm_eq_abs] at hj
      exact ⟨by linarith [(abs_le.1 hj).1], by linarith [(abs_le.1 hj).2]⟩
  have hKcons : ∀ y ∈ K, ∃ (s z : ℝ) (η : Space p), y = Fin.cons s (Fin.cons z η) ∧
      s ∈ Icc (0 : ℝ) 1 ∧ |z - B.stateCenter| < B.stateRadius ∧ ‖η - B.parameterCenter‖ < B.parameterRadius := by
    intro y hy
    have hy' := mem_univ_pi.1 hy
    refine ⟨y 0, y (0 : Fin (p + 1)).succ, fun j => y j.succ.succ, ?_, hy' 0, ?_, ?_⟩
    · funext i
      refine Fin.cases rfl (fun i => Fin.cases rfl (fun j => rfl) i) i
    · have h := hy' (0 : Fin (p + 1)).succ
      simp only [I, Fin.cases_succ, Fin.cases_zero, mem_Icc] at h
      rw [abs_lt]; constructor <;> linarith
    · refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_)
        (half_lt_self hRη)
      have h := hy' j.succ.succ
      simp only [I, Fin.cases_succ, mem_Icc] at h
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hKU : K ⊆ U := by
    intro y hy
    obtain ⟨s, z, η, rfl, hs, hz, hη⟩ := hKcons y hy
    exact B.room η z s hη hz hs
  obtain ⟨W, V, hWo, hKW, hV, hVreal⟩ := exists_complexExtension_near_compact hUo hf hK hKU
  let E := oneRateEncode p
  let e₁ : Fin (p + 2) → ℂ := E (0, 1, 0)
  let D' : (Fin (p + 2) → ℂ) → ℂ := fun w => fderiv ℂ V w e₁
  have hD'c : ContinuousOn D' W := (hV.fderiv.continuousOn).clm_apply continuousOn_const
  have hVc : ContinuousOn V W := hV.continuousOn
  -- the state derivative along the encoding
  have hderiv : ∀ x : OneRatePoint p, E x ∈ W →
      HasDerivAt (fun z => V (E (x.1, z, x.2.2))) (D' (E x)) x.2.1 := by
    intro x hx
    have h1 : HasFDerivAt V (fderiv ℂ V (E x)) (E x) :=
      (hV _ hx).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun z : ℂ => (x.1, z, x.2.2)) ((0 : ℂ), (1 : ℂ), (0 : ComplexSpace p))
        x.2.1 := (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    have h3 := E.hasFDerivAt.comp_hasDerivAt x.2.1 h2
    exact h1.comp_hasDerivAt x.2.1 h3
  let KC : Set (Fin (p + 2) → ℂ) := realIntoComplex '' K
  have hRC : Continuous (realIntoComplex : (Fin (p + 2) → ℝ) → (Fin (p + 2) → ℂ)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hKC : IsCompact KC := hK.image hRC
  have hKCW : KC ⊆ W := by rintro _ ⟨y, hy, rfl⟩; exact hKW y hy
  have hKne : KC.Nonempty := ⟨_, Fin.cons 0 (Fin.cons B.stateCenter B.parameterCenter), hKmem 0 B.stateCenter B.parameterCenter ⟨le_rfl, zero_le_one⟩
    (by simp only [sub_self, abs_zero]; positivity) (by simp only [sub_self, norm_zero]; positivity), rfl⟩
  -- real derivative at real points
  have hDreal : ∀ y ∈ K, D' (realIntoComplex y) ≠ 0 := by
    intro y hy
    obtain ⟨s, z, η, rfl, hs, hz, hη⟩ := hKcons y hy
    set x : OneRatePoint p := ((s : ℂ), (z : ℂ), complexify η)
    have hEx : E x = realIntoComplex (Fin.cons s (Fin.cons z η)) := oneRateEncode_real p s z η
    have hxW : E x ∈ W := hEx ▸ hKW _ hy
    have hd := (hderiv x hxW).comp_ofReal (z := z)
    have hev : (fun v : ℝ => V (E (x.1, (v : ℂ), x.2.2))) =ᶠ[𝓝 z]
        fun v : ℝ => ((B.flow (η, s, v) : ℝ) : ℂ) := by
      have hcont : Continuous fun v : ℝ => E (x.1, (v : ℂ), x.2.2) :=
        E.continuous.comp (continuous_const.prodMk (Complex.continuous_ofReal.prodMk continuous_const))
      have hopen : IsOpen ((fun v : ℝ => E (x.1, (v : ℂ), x.2.2)) ⁻¹' W) := hWo.preimage hcont
      filter_upwards [hopen.mem_nhds (by simpa [x] using hxW)] with v hv
      have hv' : realIntoComplex (Fin.cons s (Fin.cons v η) : Fin (p + 2) → ℝ) ∈ W := by
        rw [← oneRateEncode_real]; exact hv
      have := (hVreal _ hv').2
      simp only [x]
      rw [oneRateEncode_real, this]
      rfl
    have hd' := hd.congr_of_eventuallyEq hev.symm
    have hdf : DifferentiableAt ℝ (fun v => B.flow (η, s, v)) z :=
      (B.flow_analytic _ (B.room η z s hη hz hs)).differentiableAt.comp z (by fun_prop)
    have hreal := (hdf.hasDerivAt.ofReal_comp)
    have heq := hd'.unique hreal
    simp only [hEx] at heq
    rw [heq]
    exact Complex.ofReal_ne_zero.2 (B.regular η z s (B.room η z s hη hz hs))
  obtain ⟨w₀, hw₀, hmin⟩ := hKC.exists_isMinOn hKne ((hD'c.mono hKCW).norm)
  set m := ‖D' w₀‖
  have hm : 0 < m := by
    obtain ⟨y, hy, rfl⟩ := hw₀
    exact norm_pos_iff.2 (hDreal y hy)
  let O : Set (Fin (p + 2) → ℂ) :=
    (W ∩ V ⁻¹' {w | ‖w - (B.stateCenter : ℂ)‖ < B.stateBound}) ∩ D' ⁻¹' {w | m / 2 < ‖w‖}
  have hOo : IsOpen O := by
    have ho1 : IsOpen {w : ℂ | ‖w - (B.stateCenter : ℂ)‖ < B.stateBound} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    have ho2 : IsOpen {w : ℂ | m / 2 < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have h1 := hVc.isOpen_inter_preimage hWo ho1
    exact (hD'c.mono inter_subset_left).isOpen_inter_preimage h1 ho2
  have hKCO : KC ⊆ O := by
    rintro _ ⟨y, hy, rfl⟩
    have hyW := hKW y hy
    refine ⟨⟨hyW, ?_⟩, ?_⟩
    · obtain ⟨s, z, η, rfl, hs, hz, hη⟩ := hKcons y hy
      have hval := (hVreal _ hyW).2
      change ‖V _ - (B.stateCenter : ℂ)‖ < B.stateBound
      rw [hval, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have := B.trajectory_room η z s (B.room η z s hη hz hs)
      have hsl := B.stateSlack_positive
      change |B.flow (η, s, z) - B.stateCenter| < B.stateBound
      linarith
    · change m / 2 < ‖D' (realIntoComplex y)‖
      have h1 : m ≤ ‖D' (realIntoComplex y)‖ := hmin ⟨y, hy, rfl⟩
      linarith
  obtain ⟨δ, hδ, hδO⟩ := hKC.exists_thickening_subset_open hOo hKCO
  have hsl := B.stateSlack_positive
  set ρ := min (δ / 2) (min (B.stateSlack / 32) (min (B.stateRadius / 32) (B.parameterRadius / 32))) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρδ : ρ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hρs : 16 * ρ < B.stateSlack := by
    have : ρ ≤ B.stateSlack / 32 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hρz : 16 * ρ < B.stateRadius := by
    have : ρ ≤ B.stateRadius / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hρη : 16 * ρ < B.parameterRadius := by
    have : ρ ≤ B.parameterRadius / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  -- every box point is encoded into the good open set
  have hbox : ∀ x ∈ oneRateBox B.stateCenter B.parameterCenter ρ ρ ρ, E x ∈ O := by
    rintro x ⟨⟨s, hs, h1⟩, h2, h3⟩
    apply hδO
    rw [mem_thickening_iff]
    refine ⟨_, ⟨_, hKmem s B.stateCenter B.parameterCenter hs (by simp only [sub_self, abs_zero]; positivity) (by simp only [sub_self, norm_zero]; positivity), rfl⟩, ?_⟩
    exact (oneRate_dist_encode_lt hρ h1 h2 h3).trans hρδ
  refine ⟨{
    timeRadius := ρ
    time_positive := hρ
    time_inside := hρs
    stateRadius := ρ
    state_positive := hρ
    state_inside := hρz
    parameterRadius := ρ
    parameter_positive := hρ
    parameter_inside := hρη
    flow := fun x => V (E x)
    flow_analytic := fun x hx => (hV _ (hbox x hx).1.1).comp (E.analyticAt x)
    flow_real := ?_
    flow_initial := ?_
    derivativeLower := m / 2
    derivativeLower_positive := half_pos hm
    derivative_lower := ?_
    flow_room := fun x hx => (hbox x hx).1.2 }⟩
  · intro s z η hx
    have hW := (hbox _ hx).1.1
    change V (E _) = _
    rw [oneRateEncode_real] at hW ⊢
    exact (hVreal _ hW).2
  · intro z η hx
    -- identity theorem on the time-zero slice
    let c' : Fin (p + 1) → ℝ := Fin.cons B.stateCenter B.parameterCenter
    let h : (Fin (p + 1) → ℂ) → ℂ := fun w => V (Fin.cons 0 w) - w 0
    have hslice : ∀ w : Fin (p + 1) → ℂ, dist w (realIntoComplex c') < ρ →
        (Fin.cons 0 w : Fin (p + 2) → ℂ) ∈ O := by
      intro w hw
      apply hδO
      rw [mem_thickening_iff]
      refine ⟨_, ⟨_, hKmem 0 B.stateCenter B.parameterCenter ⟨le_rfl, zero_le_one⟩ (by simp only [sub_self, abs_zero]; positivity) (by simp only [sub_self, norm_zero]; positivity),
        rfl⟩, ?_⟩
      refine lt_of_le_of_lt ?_ (hw.trans hρδ)
      rw [dist_pi_le_iff dist_nonneg]
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [realIntoComplex]
      · exact (dist_le_pi_dist _ _ i).trans_eq' (by rfl)
    have hcons_an : AnalyticOnNhd ℂ (fun w : Fin (p + 1) → ℂ => (Fin.cons 0 w : Fin (p + 2) → ℂ))
        univ := by
      intro w _
      have : (fun w : Fin (p + 1) → ℂ => (Fin.cons 0 w : Fin (p + 2) → ℂ)) =
          ContinuousLinearMap.pi (fun i => Fin.cases (motive := fun _ => (Fin (p + 1) → ℂ) →L[ℂ] ℂ)
            0 (fun j => ContinuousLinearMap.proj j) i) := by
        funext w i
        refine Fin.cases rfl (fun j => rfl) i
      rw [this]
      exact ContinuousLinearMap.analyticAt _ _
    have hhan : AnalyticOnNhd ℂ h (ball (fun i => (c' i : ℂ)) ρ) := by
      intro w hw
      exact ((hV _ (hslice w hw).1.1).comp (hcons_an w (mem_univ _))).sub
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (p + 1) => ℂ)
          (0 : Fin (p + 1))).analyticAt w)
    have hzero : ∀ w : Fin (p + 1) → ℂ, (∀ i, ‖w i - (c' i : ℂ)‖ < ρ) → h w = (fun _ => 0) w :=
      analytic_eq_of_real_eq c' hρ le_rfl hhan analyticOnNhd_const (by
        intro y hy
        have hyb : dist (fun i => (y i : ℂ)) (realIntoComplex c') < ρ := by
          rw [dist_pi_lt_iff hρ]; intro i; rw [dist_eq_norm]; exact hy i
        have hW := (hslice _ hyb).1.1
        have hcons : (Fin.cons 0 (fun i => (y i : ℂ)) : Fin (p + 2) → ℂ) =
            realIntoComplex (Fin.cons 0 y) := by
          funext i; refine Fin.cases ?_ (fun j => rfl) i; simp [realIntoComplex]
        rw [hcons] at hW
        have hU := (hVreal _ hW).1
        obtain ⟨hη', hz'⟩ : ‖(fun j => y j.succ) - B.parameterCenter‖ < B.parameterRadius ∧ |y 0 - B.stateCenter| < B.stateRadius := by
          constructor
          · refine (pi_norm_lt_iff hRη).2 fun j => ?_
            have := hy j.succ
            have hlt : ‖(y j.succ : ℂ) - (B.parameterCenter j : ℂ)‖ < B.parameterRadius := this.trans (by linarith)
            rw [← Complex.ofReal_sub, Complex.norm_real] at hlt
            simpa using hlt
          · have := hy 0
            have hlt : ‖(y 0 : ℂ) - (B.stateCenter : ℂ)‖ < B.stateRadius := this.trans (by linarith)
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hlt
            simpa using hlt
        simp only [h]
        rw [hcons, (hVreal _ hW).2]
        have hinit := B.initial (fun j => y j.succ) (y 0) hU
        change ((B.flow (D (Fin.cons 0 y)) : ℝ) : ℂ) - (y 0 : ℂ) = 0
        have hD : D (Fin.cons 0 y) = ((fun j => y j.succ), 0, y 0) := rfl
        rw [hD, hinit, sub_self])
    obtain ⟨_, h2, h3⟩ := hx
    have hw : ∀ i, ‖(Fin.cons z η : Fin (p + 1) → ℂ) i - (c' i : ℂ)‖ < ρ := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [c'] using h2
      · have := (pi_norm_lt_iff hρ).1 h3 j
        simpa [c', complexify] using this
    have := hzero _ hw
    simp only [h, sub_eq_zero] at this
    change V (E (0, z, η)) = z
    have hE : E (0, z, η) = Fin.cons 0 (Fin.cons z η) := by
      funext i; refine Fin.cases rfl (fun i => Fin.cases rfl (fun j => rfl) i) i
    rw [hE]
    simpa using this
  · intro x hx
    have hO := hbox x hx
    rw [(hderiv x hO.1.1).deriv]
    exact hO.2.le

end Hilbert16.OneRateLayers
