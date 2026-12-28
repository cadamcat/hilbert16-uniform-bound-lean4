import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.SwapBase
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# Positive-amplitude power-swap subarcs do not cross the root

For `k > 0` the ratio `r = k T / U` is attracted to the root `r ≈ 1/F` and
cannot pass from below `δ` to above `1/δ` or back along a subarc, for
`δ, ε ≤ 1/4`.
Source: 10-terminal.tex:404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

private theorem positive_swap_clock_dynamics {ε : ℝ} (N : AnnulusData P ε)
    (hc : N.clockPower = 1) (hm : N.statePower = 0) (V : PolynomialVectorField)
    (hV : V.DegreeLE d) (curve : ℝ → Plane) (s : ℝ)
    (hsol : HasDerivAt curve (V.toFun (curve s)) s)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    HasDerivAt (fun t => clockAt P V (curve t))
      (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))) s ∧
    HasDerivAt (fun t => stateAt P V (curve t))
      (N.amplitude (A.parameter V) *
        N.factor.value (A.parameter V)
          (N.profiles.value (A.parameter V) (clockAt P V (curve s))
            (stateAt P V (curve s))) 0 *
        P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))) s := by
  obtain ⟨hτ, hu⟩ := Hilbert16.TerminalAnnuli.chartAlong_hasDerivAt P V hV curve s hsol hs
  have hclock : HasDerivAt (fun t => clockAt P V (curve t))
      (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))) s := by
    simpa [clockAt, Hilbert16.TerminalAnnuli.chartAlong] using hτ
  have hstate : HasDerivAt (fun t => stateAt P V (curve t))
      (fderiv ℝ (fun w : Plane =>
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates w))).2)
        (curve s) (V.toFun (curve s))) s := by
    simpa [stateAt, Hilbert16.TerminalAnnuli.chartAlong] using hu
  refine ⟨hclock, ?_⟩
  set x := Fin.append (A.parameter V) (planeCoordinates (curve s)) with hx
  have hp : (fun j : Fin a => x (Fin.castAdd 2 j)) = A.parameter V := by
    rw [hx]
    exact Hilbert16.TerminalAnnuli.append_castAdd_param _ _
  have hid := N.identity x hs
  simp only at hid
  rw [hp, Prod.mk.eta, hc, hm] at hid
  simp only [Rat.cast_one, Real.rpow_eq_pow, zpow_zero, mul_one] at hid
  have hfi := P.field_identity (A.parameter V) (curve s) hs
  simp only at hfi
  rw [← hx, A.recovery V hV, hid] at hfi
  rw [Real.rpow_one] at hfi
  have hτx : (Hilbert16.TerminalAnnuli.chartAlong P V curve s).1 = (P.coordinate x).1 := rfl
  have hux : (Hilbert16.TerminalAnnuli.chartAlong P V curve s).2 = (P.coordinate x).2 := rfl
  have hvalue :
      fderiv ℝ (fun w : Plane =>
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates w))).2)
          (curve s) (V.toFun (curve s)) =
        N.amplitude (A.parameter V) *
          N.factor.value (A.parameter V)
            (N.profiles.value (A.parameter V) (P.coordinate x).1 (P.coordinate x).2) 0 *
          P.clockVelocity x := by
    have hτpos : 0 < (P.coordinate x).1 := P.positive_clock x hs
    apply mul_left_cancel₀ hτpos.ne'
    calc
      (P.coordinate x).1 *
          fderiv ℝ (fun w : Plane =>
            (P.coordinate (Fin.append (A.parameter V) (planeCoordinates w))).2)
              (curve s) (V.toFun (curve s)) =
          P.clockVelocity x * (N.amplitude (A.parameter V) *
            (P.coordinate x).1 *
            N.factor.value (A.parameter V)
              (N.profiles.value (A.parameter V) (P.coordinate x).1 (P.coordinate x).2) 0) := hfi
      _ = (P.coordinate x).1 *
          (N.amplitude (A.parameter V) *
            N.factor.value (A.parameter V)
              (N.profiles.value (A.parameter V) (P.coordinate x).1 (P.coordinate x).2) 0 *
            P.clockVelocity x) := by ring
  convert hstate using 1
  simpa [clockAt, stateAt, hx] using hvalue.symm

private theorem positive_swap_increment_bounds
    {α β ta tb : ℝ} {θ U W G : ℝ → ℝ} {lo hi : ℝ}
    (hta : ta ∈ Icc α β) (htb : tb ∈ Icc α β)
    (htab : θ ta < θ tb)
    (hrange : ∀ x ∈ Icc (θ ta) (θ tb), ∃ s ∈ Icc α β, θ s = x)
    (hW : ∀ s ∈ Icc α β, W (θ s) = U s)
    (hW' : ∀ s ∈ Icc α β, HasDerivAt W (G s) (θ s))
    (hGlo : ∀ s ∈ Icc α β, lo ≤ G s)
    (hGhi : ∀ s ∈ Icc α β, G s ≤ hi) :
    lo * (θ tb - θ ta) ≤ U tb - U ta ∧ U tb - U ta ≤ hi * (θ tb - θ ta) := by
  classical
  let pre : ℝ → ℝ := fun x =>
    if hx : x ∈ Icc (θ ta) (θ tb) then Classical.choose (hrange x hx) else α
  have hpre : ∀ x ∈ Icc (θ ta) (θ tb), pre x ∈ Icc α β ∧ θ (pre x) = x := by
    intro x hx
    simp only [pre, dite_eq_left hx]
    exact Classical.choose_spec (hrange x hx)
  let Gclock : ℝ → ℝ := fun x => G (pre x)
  have hdercc : ∀ x ∈ Icc (θ ta) (θ tb), HasDerivAt W (Gclock x) x := by
    intro x hx
    obtain ⟨hs, hθs⟩ := hpre x hx
    simpa [Gclock, hθs] using hW' (pre x) hs
  have hder : ∀ x ∈ Ioo (θ ta) (θ tb), HasDerivAt W (Gclock x) x :=
    fun x hx => hdercc x ⟨hx.1.le, hx.2.le⟩
  have hcont : ContinuousOn W (Icc (θ ta) (θ tb)) := by
    intro x hx
    exact (hdercc x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope W Gclock htab hcont hder
  obtain ⟨hsc, hθc⟩ := hpre c ⟨hc.1.le, hc.2.le⟩
  have hGlo' := hGlo (pre c) hsc
  have hGhi' := hGhi (pre c) hsc
  have hWa : W (θ ta) = U ta := hW ta hta
  have hWb : W (θ tb) = U tb := hW tb htb
  have hlo : lo ≤ (U tb - U ta) / (θ tb - θ ta) := by
    calc
      lo ≤ Gclock c := hGlo'
      _ = (W (θ tb) - W (θ ta)) / (θ tb - θ ta) := hslope
      _ = (U tb - U ta) / (θ tb - θ ta) := by rw [hWb, hWa]
  have hhi : (U tb - U ta) / (θ tb - θ ta) ≤ hi := by
    calc
      _ = (W (θ tb) - W (θ ta)) / (θ tb - θ ta) := by rw [hWb, hWa]
      _ = Gclock c := hslope.symm
      _ ≤ hi := hGhi'
  constructor
  · exact (le_div_iff₀ (sub_pos.mpr htab)).mp hlo
  · exact (div_le_iff₀ (sub_pos.mpr htab)).mp hhi

private theorem positive_swap_small_to_huge_false
    {δ ε k Ta Tb Ua Ub : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hε : ε ≤ 1 / 4) (hεpos : 0 < ε) (hk : 0 < k)
    (hTa : 0 < Ta) (hTb : 0 < Tb) (hUa : 0 < Ua) (hUb : 0 < Ub)
    (hsmall : k * Ta / Ua < δ)
    (hhuge : 1 / δ < k * Tb / Ub)
    (hinc : (1 - ε) * k * (Tb - Ta) ≤ Ub - Ua) : False := by
  have hδlt1 : δ < 1 := by linarith
  have hεcoeff : 0 ≤ 1 - ε := by linarith
  have hεcoeffle : 1 - ε ≤ 1 := by linarith
  have hktapos : 0 < k * Ta := mul_pos hk hTa
  have hktbpos : 0 < k * Tb := mul_pos hk hTb
  have hratioSmall : k * Ta < δ * Ua := (div_lt_iff₀ hUa).mp hsmall
  have hktalt : k * Ta < Ua := by
    have hmul : (1 - δ) * Ua > 0 := mul_pos (sub_pos.mpr hδlt1) hUa
    nlinarith
  have hcoefTa : (1 - ε) * (k * Ta) < Ua := by
    calc
      (1 - ε) * (k * Ta) ≤ 1 * (k * Ta) := mul_le_mul_of_nonneg_right hεcoeffle hktapos.le
      _ = k * Ta := one_mul _
      _ < Ua := hktalt
  have hcoefTb : (1 - ε) * (k * Tb) < Ub := by
    calc
      (1 - ε) * (k * Tb) = (1 - ε) * k * (Tb - Ta) + (1 - ε) * (k * Ta) := by ring
      _ < (Ub - Ua) + Ua := add_lt_add_of_le_of_lt hinc hcoefTa
      _ = Ub := by ring
  have hratioHuge : (1 / δ) * Ub < k * Tb := (lt_div_iff₀ hUb).mp hhuge
  have hUbUpper : Ub < δ * (k * Tb) := by
    calc
      Ub = δ * ((1 / δ) * Ub) := by field_simp
      _ < δ * (k * Tb) := mul_lt_mul_of_pos_left hratioHuge hδ
  have hcoefflt : 1 - ε < δ := by
    exact lt_of_mul_lt_mul_right (lt_trans hcoefTb hUbUpper) hktbpos.le
  linarith

private theorem positive_swap_huge_to_small_false
    {δ ε k Ta Tb Ua Ub : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hε : ε ≤ 1 / 4) (hεpos : 0 < ε) (hk : 0 < k)
    (hTa : 0 < Ta) (hUa : 0 < Ua) (hUb : 0 < Ub)
    (hTab : Ta < Tb) (hhuge : 1 / δ < k * Ta / Ua)
    (hsmall : k * Tb / Ub < δ)
    (hinc : Ub - Ua ≤ (1 + ε) * k * (Tb - Ta)) : False := by
  have hratioHuge : (1 / δ) * Ua < k * Ta := (lt_div_iff₀ hUa).mp hhuge
  have hUaUpper : Ua < δ * (k * Ta) := by
    calc
      Ua = δ * ((1 / δ) * Ua) := by field_simp
      _ < δ * (k * Ta) := mul_lt_mul_of_pos_left hratioHuge hδ
  have hTaTb : k * Ta < k * Tb := mul_lt_mul_of_pos_left hTab hk
  have hUaUpperTb : Ua < δ * (k * Tb) :=
    lt_of_lt_of_le hUaUpper (mul_le_mul_of_nonneg_left hTaTb.le hδ.le)
  have hcoefnonneg : 0 ≤ (1 + ε) * k := mul_nonneg (by linarith) hk.le
  have htime : (1 + ε) * k * (Tb - Ta) ≤ (1 + ε) * k * Tb :=
    mul_le_mul_of_nonneg_left (sub_le_self Tb hTa.le) hcoefnonneg
  have hUbUpper : Ub < (1 + ε + δ) * (k * Tb) := by
    calc
      Ub = (Ub - Ua) + Ua := by ring
      _ ≤ (1 + ε) * k * (Tb - Ta) + Ua := add_le_add hinc le_rfl
      _ < (1 + ε) * k * Tb + δ * (k * Tb) :=
        add_lt_add_of_le_of_lt htime hUaUpperTb
      _ = (1 + ε + δ) * (k * Tb) := by ring
  have hratioSmall : k * Tb < δ * Ub := (div_lt_iff₀ hUb).mp hsmall
  have hfactor : δ * (1 + ε + δ) < 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ4) hδ.le,
      mul_nonneg (sub_nonneg.mpr hε) hδ.le]
  have hfactorPos : 0 < 1 + ε + δ := by linarith
  have hUbUpper' : Ub < δ * (1 + ε + δ) * Ub := by
    calc
      Ub < (1 + ε + δ) * (k * Tb) := hUbUpper
      _ < (1 + ε + δ) * (δ * Ub) := mul_lt_mul_of_pos_left hratioSmall hfactorPos
      _ = δ * (1 + ε + δ) * Ub := by ring
  have hfactorMul : δ * (1 + ε + δ) * Ub < Ub := by
    calc
      δ * (1 + ε + δ) * Ub < 1 * Ub := mul_lt_mul_of_pos_right hfactor hUb
      _ = Ub := one_mul _
  exact lt_asymm hfactorMul hUbUpper'

/- Proof sketch. The chart derivative and the two identities give `dU/dT = k F`
with `F ∈ (1 - ε, 1 + ε)`, and `clock_reparam_Icc` makes `U` a function of `T`.
Let `a, b` be the ends of smaller and larger clock, so
`U_b ≥ U_a` and `(1 - ε) k (T_b - T_a) ≤ U_b - U_a ≤ (1 + ε) k (T_b - T_a)`.
If `r_a < δ` and `r_b > 1/δ`: `U_b ≥ U_a + (1 - ε)(k T_b - k T_a)` and
`k T_a = r_a U_a < δ U_a ≤ U_a` give `U_b ≥ (1 - ε) k T_b`, i.e.
`r_b ≤ 1/(1 - ε) ≤ 4/3 < 4 ≤ 1/δ`. If `r_a > 1/δ` and `r_b < δ`:
`U_b ≤ U_a + (1 + ε) k T_b < U_a + (5/4) δ U_b` and
`U_a = k T_a / r_a < δ k T_a ≤ δ k T_b < δ² U_b`, so `1 - (5/4) δ < δ²`,
false for `δ ≤ 1/4`. Both orientations of the subarc reduce to these. -/
theorem positive_not_tiny_huge {ε δ : ℝ} (hε : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (N : AnnulusData P ε) (hc : N.clockPower = 1) (hm : N.statePower = 0)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) (hk : 0 < N.amplitude (A.parameter V)) :
    ¬ tinyHugeClass δ (ratioAt N V (curve start)) (ratioAt N V (curve finish)) := by
  classical
  intro hth
  unfold tinyHugeClass at hth
  rcases hth with ⟨hmin, hmax⟩
  let θ : ℝ → ℝ := fun s => clockAt P V (curve s)
  let U : ℝ → ℝ := fun s => stateAt P V (curve s)
  let k : ℝ := N.amplitude (A.parameter V)
  let F : ℝ → ℝ := fun s =>
    N.factor.value (A.parameter V)
      (N.profiles.value (A.parameter V) (θ s) (U s)) 0
  let G : ℝ → ℝ := fun s => k * F s
  let θdot : ℝ → ℝ := fun s =>
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))
  let rs := ratioAt N V (curve start)
  let rf := ratioAt N V (curve finish)
  change min rs rf < δ at hmin
  change 1 / δ < max rs rf at hmax
  have hsmall : rs < δ ∨ rf < δ := by
    by_contra hn
    have hs : δ ≤ rs := le_of_not_gt (fun hs => hn (Or.inl hs))
    have hf : δ ≤ rf := le_of_not_gt (fun hf => hn (Or.inr hf))
    exact (not_lt_of_ge (le_min hs hf)) hmin
  have hlarge : 1 / δ < rs ∨ 1 / δ < rf := by
    by_contra hn
    have hs : rs ≤ 1 / δ := le_of_not_gt (fun hs => hn (Or.inl hs))
    have hf : rf ≤ 1 / δ := le_of_not_gt (fun hf => hn (Or.inr hf))
    exact (not_lt_of_ge (max_le hs hf)) hmax
  have hδinv : 1 ≤ 1 / δ := (le_div_iff₀ hδ).2 (by linarith [hδ4])
  have hδltinv : δ < 1 / δ := lt_of_lt_of_le (by linarith [hδ4]) hδinv
  have hnotSameStart : ¬ (rs < δ ∧ 1 / δ < rs) := by
    rintro ⟨hs, hh⟩
    exact (not_lt_of_ge hδltinv.le) (lt_trans hh hs)
  have hnotSameFinish : ¬ (rf < δ ∧ 1 / δ < rf) := by
    rintro ⟨hs, hh⟩
    exact (not_lt_of_ge hδltinv.le) (lt_trans hh hs)
  have hratioStart : rs = k * θ start / U start := by
    simp [rs, k, θ, U, ratioAt, swapRatio, clockAt, stateAt, abs_of_pos hk]
  have hratioFinish : rf = k * θ finish / U finish := by
    simp [rf, k, θ, U, ratioAt, swapRatio, clockAt, stateAt, abs_of_pos hk]
  have hstartI : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfinishI : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hregStart := h.admissible start hstartI
  have hregFinish := h.admissible finish hfinishI
  have hθstart : 0 < θ start := P.positive_clock _ hregStart
  have hθfinish : 0 < θ finish := P.positive_clock _ hregFinish
  have hUstart : 0 < U start := N.positive_state _ hregStart
  have hUfinish : 0 < U finish := N.positive_state _ hregFinish
  have hDyn (s : ℝ) (hs : s ∈ Icc start finish) :=
    positive_swap_clock_dynamics N hc hm V h.degree curve s
      (h.solution s) (h.admissible s hs)
  have hθder : ∀ s ∈ Icc start finish, HasDerivAt θ (θdot s) s := by
    intro s hs
    simpa [θ, θdot] using (hDyn s hs).1
  have hθnonzero : ∀ s ∈ Icc start finish, θdot s ≠ 0 := by
    intro s hs
    exact P.clock_nonzero _ (h.admissible s hs)
  have hUder : ∀ s ∈ Icc start finish,
      HasDerivAt U (G s * θdot s) s := by
    intro s hs
    simpa [U, G, F, k, θ, θdot] using (hDyn s hs).2
  have hθcont : ContinuousOn θ (Icc start finish) := by
    intro s hs
    exact (hθder s hs).continuousAt.continuousWithinAt
  have hFdev : ∀ s ∈ Icc start finish, |F s - 1| < ε := by
    intro s hs
    have hb := (N.bounds _ (h.admissible s hs)).2.2
    simpa [F, θ, U, clockAt, stateAt,
      Hilbert16.TerminalAnnuli.append_castAdd_param] using hb
  have hεpos : 0 < ε := by
    have hdev := hFdev start hstartI
    have habs := abs_nonneg (F start - 1)
    linarith
  have hFlow (s : ℝ) (hs : s ∈ Icc start finish) : 1 - ε < F s := by
    have hh := abs_lt.mp (hFdev s hs)
    linarith [hh.1]
  have hFhigh (s : ℝ) (hs : s ∈ Icc start finish) : F s < 1 + ε := by
    have hh := abs_lt.mp (hFdev s hs)
    linarith [hh.2]
  have hGlo (s : ℝ) (hs : s ∈ Icc start finish) : (1 - ε) * k ≤ G s := by
    apply le_of_lt
    calc
      (1 - ε) * k = k * (1 - ε) := by ring
      _ < k * F s := mul_lt_mul_of_pos_left (hFlow s hs) hk
      _ = G s := rfl
  have hGhi (s : ℝ) (hs : s ∈ Icc start finish) : G s ≤ (1 + ε) * k := by
    apply le_of_lt
    calc
      G s = k * F s := rfl
      _ < k * (1 + ε) := mul_lt_mul_of_pos_left (hFhigh s hs) hk
      _ = (1 + ε) * k := by ring
  obtain ⟨W, hmono, hW, hW'⟩ :=
    clock_reparam_Icc h.ordered hθder hθnonzero hUder
  rcases hsmall with hs | hf
  · rcases hlarge with hh | hfH
    · exact hnotSameStart ⟨hs, hh⟩
    · rcases hmono with hinc | hdec
      · have hclockOrder : θ start < θ finish :=
          hinc hstartI hfinishI h.ordered
        have hrange : ∀ x ∈ Icc (θ start) (θ finish),
            ∃ s ∈ Icc start finish, θ s = x := by
          intro x hx
          rcases intermediate_value_Icc h.ordered.le hθcont hx with ⟨s, hsI, hxs⟩
          exact ⟨s, hsI, hxs⟩
        obtain ⟨hincLo, hincHi⟩ := positive_swap_increment_bounds
          hstartI hfinishI hclockOrder hrange hW hW' hGlo hGhi
        have hs' : k * θ start / U start < δ := by simpa [rs, hratioStart] using hs
        have hh' : 1 / δ < k * θ finish / U finish := by
          simpa [rf, hratioFinish] using hfH
        exact positive_swap_small_to_huge_false hδ hδ4 hε hεpos hk
          hθstart hθfinish hUstart hUfinish hs' hh' hincLo
      · have hclockOrder : θ finish < θ start :=
          hdec hstartI hfinishI h.ordered
        have hrange : ∀ x ∈ Icc (θ finish) (θ start),
            ∃ s ∈ Icc start finish, θ s = x := by
          intro x hx
          rcases intermediate_value_Icc' h.ordered.le hθcont hx with ⟨s, hsI, hxs⟩
          exact ⟨s, hsI, hxs⟩
        obtain ⟨hincLo, hincHi⟩ := positive_swap_increment_bounds
          hfinishI hstartI hclockOrder hrange hW hW' hGlo hGhi
        have hs' : k * θ start / U start < δ := by simpa [rs, hratioStart] using hs
        have hh' : 1 / δ < k * θ finish / U finish := by
          simpa [rf, hratioFinish] using hfH
        exact positive_swap_huge_to_small_false hδ hδ4 hε hεpos hk
          hθfinish hUfinish hUstart hclockOrder hh' hs' hincHi
  · rcases hlarge with hh | hfH
    · rcases hmono with hinc | hdec
      · have hclockOrder : θ start < θ finish :=
          hinc hstartI hfinishI h.ordered
        have hrange : ∀ x ∈ Icc (θ start) (θ finish),
            ∃ s ∈ Icc start finish, θ s = x := by
          intro x hx
          rcases intermediate_value_Icc h.ordered.le hθcont hx with ⟨s, hsI, hxs⟩
          exact ⟨s, hsI, hxs⟩
        obtain ⟨hincLo, hincHi⟩ := positive_swap_increment_bounds
          hstartI hfinishI hclockOrder hrange hW hW' hGlo hGhi
        have hh' : 1 / δ < k * θ start / U start := by
          simpa [rs, hratioStart] using hh
        have hs' : k * θ finish / U finish < δ := by
          simpa [rf, hratioFinish] using hf
        exact positive_swap_huge_to_small_false hδ hδ4 hε hεpos hk
          hθstart hUstart hUfinish hclockOrder hh' hs' hincHi
      · have hclockOrder : θ finish < θ start :=
          hdec hstartI hfinishI h.ordered
        have hrange : ∀ x ∈ Icc (θ finish) (θ start),
            ∃ s ∈ Icc start finish, θ s = x := by
          intro x hx
          rcases intermediate_value_Icc' h.ordered.le hθcont hx with ⟨s, hsI, hxs⟩
          exact ⟨s, hsI, hxs⟩
        obtain ⟨hincLo, hincHi⟩ := positive_swap_increment_bounds
          hfinishI hstartI hclockOrder hrange hW hW' hGlo hGhi
        have hh' : 1 / δ < k * θ start / U start := by
          simpa [rs, hratioStart] using hh
        have hs' : k * θ finish / U finish < δ := by
          simpa [rf, hratioFinish] using hf
        exact positive_swap_small_to_huge_false hδ hδ4 hε hεpos hk
          hθfinish hθstart hUfinish hUstart hs' hh' hincLo
    · exact hnotSameFinish ⟨hf, hfH⟩

end Hilbert16.PowerAnnuli
