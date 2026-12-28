import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Path
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Readings
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Pending.DomainGood
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Pending.ForcingActual
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Spec
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ReparamIcc
import Hilbert16.TerminalModels.AdditiveActionCoordinate
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.ScalarKernelUniqueness
import Hilbert16.TerminalModels.StableCoordinates
import Hilbert16.TerminalModels.StableRealField
/-!
# Stable passages along actual paths of a root branch

Between a time `t_q` of smaller action `q` and a time `t_p` of larger action
`p` of an actual path segment on the branch, the stable point with length
`S = Q - q`, the actual linear state at the input end and the parameters
`(ω, χ, γ/q, S/q)` is transferred by every admitted stable room to the actual
linear state at the output end: in the normalized clock
`(q + γ log(w/q) + w - q) / S` (reversed for `σ = 1`) the actual linear state
solves the stable equation.
Source: 10-terminal.tex:331–349.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

namespace SimpleNonzeroForm

variable (Fm : SimpleNonzeroForm N)

/-- The stable point of an actual passage. -/
def stPointAt (V : PolynomialVectorField) (curve : ℝ → Plane) (tq tp ti : ℝ) :
    Space (StDim N + 1 + 1) :=
  stOfAdd (Fm.addPointAt V curve tq tp ti)

theorem stPointAt_eq (V : PolynomialVectorField) (curve : ℝ → Plane) (tq tp ti : ℝ) :
    Fm.stPointAt V curve tq tp ti =
      stPoint (Fm.outerAt V curve tq tp - Fm.actionAt V curve tq) (Fm.vAt V curve ti)
        (slowActionParameter (N.factor.ordinary (A.parameter V)) (Fm.ampAt V curve tq tp)
          (Fm.gammaAt V curve tq / Fm.actionAt V curve tq)
          ((Fm.outerAt V curve tq tp - Fm.actionAt V curve tq) / Fm.actionAt V curve tq)) := by
  unfold stPointAt stOfAdd addPointAt
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := addPoint_blocks (s := N.profiles.count + 1)
    (p := N.factor.ordinaryCount) (Fm.actionAt V curve tq) (Fm.outerAt V curve tq tp)
    (Fm.gammaAt V curve tq / Fm.actionAt V curve tq) (Fm.ampAt V curve tq tp)
    (Fm.vAt V curve ti) (N.factor.ordinary (A.parameter V))
  rw [h1, h2, h3, h4, h5, h6]

end SimpleNonzeroForm

/-- What an admitted stable point gives: a length above `1`, an input below the
amplitude, a small ratio `δ` and parameters close to the center. -/
theorem StRoom.mem_nz {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0} {rev : Bool}
    {C : StCenter Fm hlam} (M : StRoom (nzStableSpec Fm hlam rev C)) {Sq v δ Mv : ℝ}
    {ω : Space N.factor.ordinaryCount} {χ : Space (N.profiles.count + 1)}
    (hx : stPoint Sq v (slowActionParameter ω χ δ Mv) ∈ M.domain) :
    1 < Sq ∧ |v| < M.amp ∧ |δ| < 1 / 16 ∧
      ‖(slowActionParameter ω χ δ Mv : Space (StDim N)) - C.pt‖ < stParamR Fm hlam / 2 := by
  obtain ⟨h1, h2, h3⟩ := hx
  erw [stPoint_layout] at h1 h2 h3
  have hthr : 1 < M.thr := by
    have := M.thr_ge
    have hb : 0 < 4 * (nzStableSpec Fm hlam rev C).field.bound /
        (nzStableSpec Fm hlam rev C).stateRadius :=
      div_pos (mul_pos (by norm_num) (nzStableSpec Fm hlam rev C).field.bound_positive)
        (nzStableSpec Fm hlam rev C).stateRadius_positive
    unfold stableThreshold at this
    linarith
  have hsl : M.slack ≤ stParamR Fm hlam / 2 := M.slack_le
  have hη : ‖(slowActionParameter ω χ δ Mv : Space (StDim N)) - C.pt‖ < stParamR Fm hlam / 2 :=
    lt_of_lt_of_le h3 hsl
  refine ⟨hthr.trans h1, h2, ?_, hη⟩
  have hc := norm_le_pi_norm ((slowActionParameter ω χ δ Mv : Space (StDim N)) - C.pt)
    (Fin.natAdd (N.factor.ordinaryCount + (N.profiles.count + 1)) (0 : Fin 2))
  have e : ((slowActionParameter ω χ δ Mv : Space (StDim N)) - C.pt)
      (Fin.natAdd (N.factor.ordinaryCount + (N.profiles.count + 1)) (0 : Fin 2)) = δ - C.δ0 := by
    simp [StCenter.pt, slowActionParameter, Fin.append_right]
  rw [e, Real.norm_eq_abs] at hc
  have hρ : stParamR Fm hlam ≤ 1 / 64 := min_le_left _ _
  have h0 := C.hδ0
  have := abs_sub_abs_le_abs_sub δ C.δ0
  linarith

/-- Along a bounded-ratio passage on the branch, in the damped orientation, the
actual linear state in the normalized clock solves the stable vector field of an
explicit stable spec whose center is close to the parameters of the passage. -/
theorem nz_stable_ode (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) {σ : ℝ}
    {rev : Bool} (C : StCenter Fm hlam)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (start finish : ℝ)
    (hγ : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s)
    (hsupp : ∀ s ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ Fm.supp)
    {tq tp t₁ t₂ : ℝ} (hq : tq ∈ Icc start finish) (hp : tp ∈ Icc start finish)
    (hdir : (σ = -1 ∧ rev = false ∧ t₁ = tq ∧ t₂ = tp) ∨ (σ = 1 ∧ rev = true ∧ t₁ = tp ∧ t₂ = tq))
    (hlt : Fm.actionAt V curve tq < Fm.actionAt V curve tp)
    (hsig : Fm.sigAt V curve tq = σ)
    (hδ : |Fm.gammaAt V curve tq / Fm.actionAt V curve tq| < 1 / 16)
    (hSpos : 0 < Fm.outerAt V curve tq tp - Fm.actionAt V curve tq)
    (hηc : ‖(slowActionParameter (N.factor.ordinary (A.parameter V)) (Fm.ampAt V curve tq tp)
      (Fm.gammaAt V curve tq / Fm.actionAt V curve tq)
      ((Fm.outerAt V curve tq tp - Fm.actionAt V curve tq) / Fm.actionAt V curve tq) :
        Space (StDim N)) - C.pt‖ < stParamR Fm hlam) :
    ∃ W : ℝ → ℝ, W 0 = Fm.vAt V curve t₁ ∧ W 1 = Fm.vAt V curve t₂ ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivAt W (stableVectorField (nzStableSpec Fm hlam rev C)
        (Fin.init (Fm.stPointAt V curve tq tp t₁), u, fun _ => W u) 0) u ∧
      (Fin.init (Fm.stPointAt V curve tq tp t₁), u, fun _ : Fin 1 => W u) ∈
        stableVectorDomain (nzStableSpec Fm hlam rev C) := by
  have h₁ : t₁ ∈ Icc start finish := by
    rcases hdir with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ <;> rw [h] <;> assumption
  have h₂ : t₂ ∈ Icc start finish := by
    rcases hdir with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ <;> rw [h] <;> assumption
  have hne : t₁ ≠ t₂ := by
    intro h
    rcases hdir with ⟨-, -, e1, e2⟩ | ⟨-, -, e1, e2⟩
    · rw [e1, e2] at h; rw [h] at hlt; exact lt_irrefl _ hlt
    · rw [e1, e2] at h; rw [h] at hlt; exact lt_irrefl _ hlt
  set q := Fm.actionAt V curve tq with hqdef
  set γ := Fm.gammaAt V curve tq with hγdef
  set Q := Fm.outerAt V curve tq tp with hQdef
  set ω := N.factor.ordinary (A.parameter V) with hω
  set η : Space (StDim N) := slowActionParameter ω (Fm.ampAt V curve tq tp) (γ / q) ((Q - q) / q)
    with hηdef
  have hXe := Fm.stPointAt_eq V curve tq tp t₁
  have hq0 : 0 < q := Fm.actionAt_pos V curve (hsupp _ hq)
  have hsub : uIcc t₁ t₂ ⊆ Icc start finish := uIcc_subset_Icc h₁ h₂
  have hdyn : ∀ s ∈ uIcc t₁ t₂, ∃ a' : ℝ, HasDerivAt (Fm.actionAt V curve) a' s ∧ a' ≠ 0 ∧
      HasDerivAt (Fm.vAt V curve) (Fm.addG V curve σ γ s * a') s := by
    intro s hs
    have h := Fm.dyn_frozen V hV curve start finish hγ hsupp hq (hsub hs)
    rw [hsig] at h
    exact h
  choose! a' ha' ha'0 hva' using hdyn
  -- the action stays between its end values on the segment
  have hab : min t₁ t₂ < max t₁ t₂ := min_lt_max.mpr hne
  have hI : uIcc t₁ t₂ = Icc (min t₁ t₂) (max t₁ t₂) := rfl
  obtain ⟨-, hmono, -, -⟩ := clock_reparam_Icc (v := fun _ => (0 : ℝ)) (G := fun _ => 0) hab
    (fun s hs => ha' s (hI ▸ hs)) (fun s hs => ha'0 s (hI ▸ hs))
    (fun s _ => by simpa using hasDerivAt_const s (0 : ℝ))
  have hqI : tq ∈ uIcc t₁ t₂ := by
    rcases hdir with ⟨-, -, e1, -⟩ | ⟨-, -, -, e2⟩
    · rw [e1]; exact left_mem_uIcc
    · rw [e2]; exact right_mem_uIcc
  have hpI : tp ∈ uIcc t₁ t₂ := by
    rcases hdir with ⟨-, -, -, e2⟩ | ⟨-, -, e1, -⟩
    · rw [e2]; exact right_mem_uIcc
    · rw [e1]; exact left_mem_uIcc
  have hwq : ∀ s ∈ uIcc t₁ t₂, q ≤ Fm.actionAt V curve s := by
    intro s hs
    have hu12 : uIcc t₁ t₂ = uIcc tq tp := by
      rcases hdir with ⟨-, -, e1, e2⟩ | ⟨-, -, e1, e2⟩
      · rw [e1, e2]
      · rw [e1, e2, uIcc_comm]
    rw [hu12] at hs
    rw [hI] at hqI hpI
    rcases hmono with hm | hm
    · have htqp : tq ≤ tp := by
        by_contra hc
        have := hm hpI hqI (lt_of_not_ge hc)
        linarith
      rw [uIcc_of_le htqp] at hs
      have hsI : s ∈ Icc (min t₁ t₂) (max t₁ t₂) := by
        rw [← hI, hu12, uIcc_of_le htqp]; exact hs
      exact hm.monotoneOn hqI hsI hs.1
    · have htqp : tp ≤ tq := by
        by_contra hc
        have := hm hqI hpI (lt_of_not_ge hc)
        linarith
      rw [uIcc_of_ge htqp] at hs
      have hsI : s ∈ Icc (min t₁ t₂) (max t₁ t₂) := by
        rw [← hI, hu12, uIcc_of_ge htqp]; exact hs
      exact hm.antitoneOn hsI hqI hs.2
  have hw0 : ∀ s ∈ uIcc t₁ t₂, 0 < Fm.actionAt V curve s := fun s hs =>
    hq0.trans_le (hwq s hs)
  have hγw : ∀ s ∈ uIcc t₁ t₂, |γ / Fm.actionAt V curve s| < 1 / 16 := by
    intro s hs
    have hw := hw0 s hs
    rw [abs_div, abs_of_pos hw]
    rw [abs_div, abs_of_pos hq0] at hδ
    calc |γ| / Fm.actionAt V curve s ≤ |γ| / q :=
          div_le_div_of_nonneg_left (abs_nonneg _) hq0 (hwq s hs)
      _ < 1 / 16 := hδ
  have h1γ : ∀ s ∈ uIcc t₁ t₂, 0 < 1 + γ / Fm.actionAt V curve s := by
    intro s hs
    have := (abs_lt.mp (hγw s hs)).1
    linarith
  -- the normalized clock
  set θ : ℝ → ℝ := fun s => additiveAction q γ (Fm.actionAt V curve s) with hθdef
  have hθ : ∀ s ∈ uIcc t₁ t₂, HasDerivAt θ ((1 + γ / Fm.actionAt V curve s) * a' s) s := by
    intro s hs
    exact (hasDerivAt_additiveAction q γ _ hq0.ne' (hw0 s hs).ne').comp s (ha' s hs)
  have hθ0 : ∀ s ∈ uIcc t₁ t₂, (1 + γ / Fm.actionAt V curve s) * a' s ≠ 0 := fun s hs =>
    mul_ne_zero (h1γ s hs).ne' (ha'0 s hs)
  set G : ℝ → ℝ := fun s => Fm.addG V curve σ γ s / (1 + γ / Fm.actionAt V curve s) with hGdef
  have hz : ∀ s ∈ uIcc t₁ t₂, HasDerivAt (Fm.vAt V curve)
      (G s * ((1 + γ / Fm.actionAt V curve s) * a' s)) s := by
    intro s hs
    have e : G s * ((1 + γ / Fm.actionAt V curve s) * a' s) = Fm.addG V curve σ γ s * a' s := by
      simp only [hGdef]; field_simp [(h1γ s hs).ne']
    rw [e]; exact hva' s hs
  obtain ⟨-, W, hW0, hW1, hWd⟩ := normalized_clock hne hθ hθ0 hz
  have hθq : θ tq = q := by
    show q + γ * Real.log (q / q) = q
    rw [div_self hq0.ne', Real.log_one, mul_zero, add_zero]
  have hθp : θ tp = Q := rfl
  -- the stable spec and the kernel point
  set X := Fm.stPointAt V curve tq tp t₁ with hXdef
  obtain ⟨hXq, hXv, hXη⟩ := stPoint_init (Q - q) (Fm.vAt V curve t₁) η
  rw [← hXe] at hXq hXv hXη
  have hηS : ‖η - C.pt‖ < stParamR Fm hlam := hηc
  have hvroom : ∀ s ∈ uIcc t₁ t₂, |Fm.vAt V curve s| < (nzStableSpec Fm hlam rev C).stateRadius := by
    intro s hs
    have h1 := Fm.vAt_le V curve (hsupp s (hsub hs))
    have h2 := Fm.size_room
    have h3 := Fm.size_positive
    show _ < Fm.radius / 2
    linarith
  have hfield : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivAt W (stableVectorField (nzStableSpec Fm hlam rev C) (Fin.init X, u, fun _ => W u) 0) u ∧
      (Fin.init X, u, fun _ : Fin 1 => W u) ∈ stableVectorDomain (nzStableSpec Fm hlam rev C) := by
    intro u hu
    obtain ⟨s, hs, hsu, hWs, hd⟩ := hWd u hu
    have hsS := hsupp s (hsub hs)
    have hroomC : complexify (stableSlowArgument η u (W u)) ∈ (nzStableSpec Fm hlam rev C).field.domain := by
      rw [hWs]; exact stableSlowArgument_room (nzStableSpec Fm hlam rev C) η hηS u _ hu (hvroom s hs)
    have hdom := (stDom_good Fm hlam rev C hroomC).1
    have hreal := slowComplexActionForcing_real rev (nzExp N hlam) Fm.remA _ hdom
    have hclock : actionClock rev u = (θ s - q) / (Q - q) := by
      rcases hdir with ⟨-, hr, e1, e2⟩ | ⟨-, hr, e1, e2⟩
      · rw [hr]; simp only [actionClock, Bool.false_eq_true, ite_false]
        rw [← hsu, e1, e2, hθq, hθp]
      · rw [hr]; simp only [actionClock, ite_true]
        rw [← hsu, e1, e2, hθq, hθp]
        field_simp [hSpos.ne', (show q - Q ≠ 0 by linarith)]
        ring
    have hforce := st_forcing_actual Fm hlam rev V curve (hsupp _ hq) (hsupp _ hp) hsS hlt
      (hwq s hs) (by linarith [hδ, abs_nonneg (γ / q)]) (by linarith) hclock (v := W u)
    have hval : (nzStableSpec Fm hlam rev C).field.realValue (stableSlowArgument η u (W u)) =
        actionOrientation rev * ((Q - q) / (Fm.actionAt V curve s + γ)) *
          Fm.remA.realValue (mkArg ω (Fin.snoc (Fm.yAt V curve s) (γ / Fm.actionAt V curve s))
            (W u)) := by
      show (slowComplexActionForcing rev (nzExp N hlam) Fm.remA
        (complexify (stableSlowArgument η u (W u)))).re = _
      rw [hreal, Complex.ofReal_re]
      exact hforce
    have hkf : stableVectorField (nzStableSpec Fm hlam rev C) (Fin.init X, u, fun _ => W u) 0 =
        -(Q - q) * W u + (nzStableSpec Fm hlam rev C).field.realValue (stableSlowArgument η u (W u)) := by
      show -Fin.init X 0 * W u + (nzStableSpec Fm hlam rev C).field.realValue
        (stableSlowArgument (Fin.tail (Fin.init X)) u (W u)) = _
      rw [hXq, hXη]
    refine ⟨?_, ?_⟩
    · rw [hkf, hval]
      convert hd using 1
      have hws := hw0 s hs
      have h1 := (h1γ s hs).ne'
      have hwγ : Fm.actionAt V curve s + γ ≠ 0 := by
        have := (abs_lt.mp (hγw s hs)).1
        have : 0 < Fm.actionAt V curve s + γ := by
          have e : Fm.actionAt V curve s + γ =
              Fm.actionAt V curve s * (1 + γ / Fm.actionAt V curve s) := by field_simp
          rw [e]; exact mul_pos hws (h1γ s hs)
        exact this.ne'
      rw [hWs]
      simp only [hGdef, SimpleNonzeroForm.addG]
      rcases hdir with ⟨hσ1, hr, e1, e2⟩ | ⟨hσ1, hr, e1, e2⟩
      · rw [e1, e2, hθq, hθp, hr, hσ1]
        simp only [actionOrientation, Bool.false_eq_true, ite_false]
        field_simp
        ring
      · rw [e1, e2, hθq, hθp, hr, hσ1]
        simp only [actionOrientation, ite_true]
        field_simp
        ring
    · show (Fin.init X, u, fun _ : Fin 1 => W u) ∈ stableVectorDomain (nzStableSpec Fm hlam rev C)
      refine ⟨?_, ?_⟩
      · show complexify (stableSlowArgument (Fin.tail (Fin.init X)) u (W u)) ∈ (nzStableSpec Fm hlam rev C).field.domain
        rw [hXη]; exact hroomC
      · show |W u| < (nzStableSpec Fm hlam rev C).stateRadius
        rw [hWs]; exact hvroom s hs
  exact ⟨W, hW0, hW1, hfield⟩

/-- Every admitted stable room of an explicit stable spec, oriented in the damped
direction, transfers the actual linear state of the input end to the actual
linear state of the output end. -/
theorem nz_stable_transfer (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) {σ : ℝ}
    {rev : Bool} {C : StCenter Fm hlam} (M : StRoom (nzStableSpec Fm hlam rev C))
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (start finish : ℝ)
    (hγ : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s)
    (hsupp : ∀ s ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ Fm.supp)
    {tq tp t₁ t₂ : ℝ} (hq : tq ∈ Icc start finish) (hp : tp ∈ Icc start finish)
    (hdir : (σ = -1 ∧ rev = false ∧ t₁ = tq ∧ t₂ = tp) ∨ (σ = 1 ∧ rev = true ∧ t₁ = tp ∧ t₂ = tq))
    (hlt : Fm.actionAt V curve tq < Fm.actionAt V curve tp)
    (hsig : Fm.sigAt V curve tq = σ)
    (hx : Fm.stPointAt V curve tq tp t₁ ∈ M.domain) :
    M.kernel.transfer (Fm.stPointAt V curve tq tp t₁) = Fm.vAt V curve t₂ := by
  have hXe := Fm.stPointAt_eq V curve tq tp t₁
  have hx' := hx
  rw [hXe] at hx'
  obtain ⟨hS1, -, hδ, hηc⟩ := M.mem_nz hx'
  obtain ⟨W, hW0, hW1, hW⟩ := nz_stable_ode Fm hlam C V hV curve start finish hγ hsupp hq hp
    hdir hlt hsig hδ (by linarith) (by linarith [stParamR_pos Fm hlam])
  have hstart : W 0 = M.kernel.input (Fm.stPointAt V curve tq tp t₁) := by
    show W 0 = Fm.stPointAt V curve tq tp t₁ (Fin.last _)
    rw [hW0, hXe]; exact (stPoint_init _ _ _).2.1.symm
  rw [scalar_kernel_transfer_eq M.kernel _ hx W (fun u hu => (hW u hu).1)
    (fun u hu => (hW u hu).2) hstart, hW1]

end Hilbert16.BoxKernels
