import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Endpoint
import Hilbert16.BoxKernels.AdditiveKernel.Field
import Hilbert16.BoxKernels.AdditiveKernel.Kernel
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Pending.OuterEndSpec
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Pending.ProfileRatio
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Readings
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Spec
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Damped additive passages along actual paths of a root branch

Between a time `t_q` of smaller action `q` and a time `t_p` of larger action
`p` of an actual path segment on the branch, the damped additive point with
inner action `q`, outer value `Q = p + γ log(p/q)`, `δ = γ/q`, the anchored
amplitudes, the actual linear state at the input end (the inner end for
`σ = -1`, the outer end for `σ = 1`) and the ordinary block is transferred by
every room of the spec to the actual linear state at the output end.
Source: 10-terminal.tex:281–330.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

namespace SimpleNonzeroForm

variable (Fm : SimpleNonzeroForm N)

theorem actionAt_pos (V : PolynomialVectorField) (curve : ℝ → Plane) {s : ℝ}
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ Fm.supp) :
    0 < Fm.actionAt V curve s := by
  have hreg := Fm.supp_sub hs
  have hB : 0 < N.amplitude (A.parameter V) := by
    have := N.amplitude_positive _ hreg
    rwa [append_castAdd_param] at this
  obtain ⟨K, -, hKd, hK⟩ := Fm.phys_dom
  have hd := hKd (hK _ hs)
  rw [append_castAdd_param] at hd
  have hτ : 0 < (chartAlong P V curve s).1 := P.positive_clock _ hreg
  unfold actionAt
  exact mul_pos (mul_pos hB (abs_pos.mpr (Fm.base_ne _ hd)))
    (Real.rpow_pos_of_pos (mul_pos hτ (Fm.shift_pos _ hd)) _)

theorem vAt_le (V : PolynomialVectorField) (curve : ℝ → Plane) {s : ℝ}
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ Fm.supp) :
    |Fm.vAt V curve s| ≤ Fm.size := by
  have := Fm.phys_lin _ hs
  rwa [append_castAdd_param] at this

/-- The outer action value `Q = p + γ log (p/q)` of two times. -/
def outerAt (V : PolynomialVectorField) (curve : ℝ → Plane) (tq tp : ℝ) : ℝ :=
  Fm.actionAt V curve tp + Fm.gammaAt V curve tq *
    Real.log (Fm.actionAt V curve tp / Fm.actionAt V curve tq)

/-- The anchored slow amplitudes of two times. -/
def ampAt (V : PolynomialVectorField) (curve : ℝ → Plane) (tq tp : ℝ) :
    Space (N.profiles.count + 1) :=
  Fin.snoc (fun j => if ((N.profiles.clockPower j / N.clockPower : ℚ)) < 0 then Fm.yAt V curve tq j
      else Fm.yAt V curve tp j * (Fm.outerAt V curve tq tp / Fm.actionAt V curve tp) ^
        (((N.profiles.clockPower j / N.clockPower : ℚ)) : ℝ))
    (Fm.gammaAt V curve tq / Fm.actionAt V curve tq)

/-- The damped additive point of an actual passage. -/
def addPointAt (V : PolynomialVectorField) (curve : ℝ → Plane) (tq tp ti : ℝ) :
    Space (addDim (N.profiles.count + 1) N.factor.ordinaryCount) :=
  addPoint (Fm.actionAt V curve tq) (Fm.outerAt V curve tq tp)
    (Fm.gammaAt V curve tq / Fm.actionAt V curve tq) (Fm.ampAt V curve tq tp)
    (Fm.vAt V curve ti) (N.factor.ordinary (A.parameter V))

/-- Along the passage the slow profiles of the model are the realized profiles
and the ratio `γ / w`. -/
theorem slowProfiles_at (hlam : N.clockPower ≠ 0) (V : PolynomialVectorField) (curve : ℝ → Plane)
    {tq tp s : ℝ}
    (hq : Fin.append (A.parameter V) (planeCoordinates (curve tq)) ∈ Fm.supp)
    (hp : Fin.append (A.parameter V) (planeCoordinates (curve tp)) ∈ Fm.supp)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ Fm.supp)
    (hQ : 0 < Fm.outerAt V curve tq tp) :
    slowProfiles (nonzeroSlow N hlam) (Fm.actionAt V curve tq) (Fm.outerAt V curve tq tp)
        (Fm.actionAt V curve s) (Fm.ampAt V curve tq tp) =
      Fin.snoc (Fm.yAt V curve s) (Fm.gammaAt V curve tq / Fm.actionAt V curve s) := by
  have haq := Fm.actionAt_pos V curve hq
  have hap := Fm.actionAt_pos V curve hp
  have has := Fm.actionAt_pos V curve hs
  funext m
  refine Fin.lastCases ?_ (fun j => ?_) m
  · simp only [slowProfiles, ampAt, Fin.snoc_last, nonzeroSlow, Real.rpow_eq_pow]
    norm_num
    rw [Real.rpow_neg_one]
    field_simp
  · simp only [slowProfiles, ampAt, Fin.snoc_castSucc, nonzeroSlow, Real.rpow_eq_pow]
    split_ifs with h
    · rw [Fm.yAt_ratio hlam V curve hs hq j]
    · rw [Fm.yAt_ratio hlam V curve hs hp j, mul_assoc, ← Real.mul_rpow (by positivity)
        (by positivity)]
      congr 2
      field_simp

end SimpleNonzeroForm

/-- Every room of the spec transfers the actual linear state of the input end
to the actual linear state of the output end, in the damped direction. -/
theorem nz_additive_transfer (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) {σ : ℝ}
    {hσ : σ = -1 ∨ σ = 1} {ω0 : Space N.factor.ordinaryCount}
    {hω0 : ∃ x ∈ Fm.supp,
      ‖ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 2}
    (M : AddRoom (nonzeroAddSpec Fm hlam σ hσ ω0 hω0))
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (start finish : ℝ)
    (hγ : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s)
    (hsupp : ∀ s ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ Fm.supp)
    {tq tp t₁ t₂ : ℝ} (hq : tq ∈ Icc start finish) (hp : tp ∈ Icc start finish)
    (hdir : (σ = -1 ∧ t₁ = tq ∧ t₂ = tp) ∨ (σ = 1 ∧ t₁ = tp ∧ t₂ = tq))
    (hlt : Fm.actionAt V curve tq < Fm.actionAt V curve tp)
    (hsig : Fm.sigAt V curve tq = σ)
    (hx : Fm.addPointAt V curve tq tp t₁ ∈ M.domain) :
    M.solution (Fm.addPointAt V curve tq tp t₁) 1 = Fm.vAt V curve t₂ := by
  have hSs : (nonzeroAddSpec Fm hlam σ hσ ω0 hω0).sign = σ := rfl
  obtain ⟨hXq, hXQ, hXδ, hXχ, hXv, hXη⟩ := addPoint_blocks (s := (nonzeroAddSpec Fm hlam σ hσ ω0 hω0).slow.count)
    (p := (nonzeroAddSpec Fm hlam σ hσ ω0 hω0).ordinaryDimension) (Fm.actionAt V curve tq) (Fm.outerAt V curve tq tp)
    (Fm.gammaAt V curve tq / Fm.actionAt V curve tq) (Fm.ampAt V curve tq tp)
    (Fm.vAt V curve t₁) (N.factor.ordinary (A.parameter V))
  have hXdef : Fm.addPointAt V curve tq tp t₁ = addPoint (s := (nonzeroAddSpec Fm hlam σ hσ ω0 hω0).slow.count)
      (p := (nonzeroAddSpec Fm hlam σ hσ ω0 hω0).ordinaryDimension) (Fm.actionAt V curve tq) (Fm.outerAt V curve tq tp)
      (Fm.gammaAt V curve tq / Fm.actionAt V curve tq) (Fm.ampAt V curve tq tp)
      (Fm.vAt V curve t₁) (N.factor.ordinary (A.parameter V)) := rfl
  rw [hXdef] at hx ⊢
  have h₁ : t₁ ∈ Icc start finish := by
    rcases hdir with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> assumption
  have h₂ : t₂ ∈ Icc start finish := by
    rcases hdir with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] <;> assumption
  have hne : t₁ ≠ t₂ := by
    intro h
    rcases hdir with ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩
    · rw [e1, e2] at h; rw [h] at hlt; exact lt_irrefl _ hlt
    · rw [e1, e2] at h; rw [h] at hlt; exact lt_irrefl _ hlt
  have hq0 : 0 < Fm.actionAt V curve tq := Fm.actionAt_pos V curve (hsupp _ hq)
  have hp0 : 0 < Fm.actionAt V curve tp := Fm.actionAt_pos V curve (hsupp _ hp)
  have hxd := hx
  obtain ⟨hthr, h4, hδ, -, -, -⟩ := hxd
  rw [hXq] at hthr h4
  rw [hXQ] at h4
  rw [hXδ] at hδ
  have hamp := M.amp_small
  have hδ4 : |Fm.gammaAt V curve tq / Fm.actionAt V curve tq| < 1 / 4 :=
    hδ.trans (lt_of_lt_of_le hamp ((min_le_right _ _).trans (min_le_right _ _)))
  have hQ0 : 0 < Fm.outerAt V curve tq tp := by linarith
  set X := addPoint (s := (nonzeroAddSpec Fm hlam σ hσ ω0 hω0).slow.count) (p := (nonzeroAddSpec Fm hlam σ hσ ω0 hω0).ordinaryDimension) (Fm.actionAt V curve tq)
    (Fm.outerAt V curve tq tp) (Fm.gammaAt V curve tq / Fm.actionAt V curve tq)
    (Fm.ampAt V curve tq tp) (Fm.vAt V curve t₁) (N.factor.ordinary (A.parameter V)) with hX
  -- the outer endpoint is the outer action
  have hend : addEnd (nonzeroAddSpec Fm hlam σ hσ ω0 hω0) X = Fm.actionAt V curve tp := by
    have hqQ : Fm.actionAt V curve tq < Fm.outerAt V curve tq tp := by linarith
    have := (outerEnd_spec hq0 hqQ hδ4).2.2.2 _ hlt (by
      unfold action SimpleNonzeroForm.outerAt
      rw [div_mul_cancel₀ _ hq0.ne'])
    unfold addEnd
    rw [hXq, hXQ, hXδ]
    exact this.symm
  -- the frozen dynamics on the segment between the two times
  have hsub : uIcc t₁ t₂ ⊆ Icc start finish := uIcc_subset_Icc h₁ h₂
  have hdyn : ∀ s ∈ uIcc t₁ t₂, ∃ a' : ℝ, HasDerivAt (Fm.actionAt V curve) a' s ∧ a' ≠ 0 ∧
      HasDerivAt (Fm.vAt V curve) (Fm.addG V curve σ (Fm.gammaAt V curve tq) s * a') s := by
    intro s hs
    have h := Fm.dyn_frozen V hV curve start finish hγ hsupp hq (hsub hs)
    rw [hsig] at h
    exact h
  choose! a' ha' ha'0 hva' using hdyn
  obtain ⟨-, W, hW0, hW1, hWd⟩ := normalized_clock hne ha' ha'0 hva'
  have hfield : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt W (addField (nonzeroAddSpec Fm hlam σ hσ ω0 hω0) X u (W u)) u := by
    intro u hu
    obtain ⟨s, hs, hsu, hWs, hd⟩ := hWd u hu
    have hsS := hsupp s (hsub hs)
    have has := Fm.actionAt_pos V curve hsS
    convert hd using 1
    have hden : Fm.actionAt V curve t₂ - Fm.actionAt V curve t₁ ≠ 0 := by
      rcases hdir with ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩ <;> rw [e1, e2] <;> intro h0 <;> linarith
    have hs' : Fm.actionAt V curve s = Fm.actionAt V curve t₁ +
        u * (Fm.actionAt V curve t₂ - Fm.actionAt V curve t₁) := by
      rw [← hsu]; field_simp; ring
    have hw : addW (nonzeroAddSpec Fm hlam σ hσ ω0 hω0) X u = Fm.actionAt V curve s := by
      unfold addW
      rw [hend, hXq]
      rcases hdir with ⟨hσ1, e1, e2⟩ | ⟨hσ1, e1, e2⟩
      · rw [if_pos (by rw [hSs, hσ1])]
        rw [hs', e1, e2]
      · rw [if_neg (by rw [hSs, hσ1]; norm_num)]
        rw [hs', e1, e2]; ring
    have hval : (nonzeroAddSpec Fm hlam σ hσ ω0 hω0).field.realValue (addArg (nonzeroAddSpec Fm hlam σ hσ ω0 hω0) X u (W u)) =
        Fm.remA.realValue (mkArg (N.factor.ordinary (A.parameter V))
          (Fin.snoc (Fm.yAt V curve s) (Fm.gammaAt V curve tq / Fm.actionAt V curve s))
          (Fm.vAt V curve s)) := by
      have e1 : addArg (nonzeroAddSpec Fm hlam σ hσ ω0 hω0) X u (W u) =
          (Fin.append (Fin.append (Fin.snoc (Fm.yAt V curve s)
            (Fm.gammaAt V curve tq / Fm.actionAt V curve s)) (fun _ : Fin 1 => Fm.vAt V curve s))
            (N.factor.ordinary (A.parameter V)) :
            Space (N.profiles.count + 1 + 1 + N.factor.ordinaryCount)) := by
        unfold addArg
        rw [hw, hXq, hXQ, hXχ, hXη, hWs]
        rw [← Fm.slowProfiles_at hlam V curve (hsupp _ hq) (hsupp _ hp) hsS hQ0]
        rfl
      calc (nonzeroAddSpec Fm hlam σ hσ ω0 hω0).field.realValue
            (addArg (nonzeroAddSpec Fm hlam σ hσ ω0 hω0) X u (W u))
          = (fieldPull Fm.remA (addPerm N.factor.ordinaryCount (N.profiles.count + 1))
              (addPerm_real _ _)).realValue
              (Fin.append (Fin.append (Fin.snoc (Fm.yAt V curve s)
                (Fm.gammaAt V curve tq / Fm.actionAt V curve s)) (fun _ : Fin 1 => Fm.vAt V curve s))
                (N.factor.ordinary (A.parameter V))) := by rw [e1]; rfl
        _ = _ := by rw [fieldPull_realValue, addPerm_re_append]
    have hdq : Fm.gammaAt V curve tq / Fm.actionAt V curve tq * Fm.actionAt V curve tq =
        Fm.gammaAt V curve tq := div_mul_cancel₀ _ hq0.ne'
    unfold addField
    rw [hval, hw, hend, hXq, hXδ, hdq, hWs]
    unfold SimpleNonzeroForm.addG
    rcases hdir with ⟨hσ1, e1, e2⟩ | ⟨hσ1, e1, e2⟩
    · rw [e1, e2, hSs, hσ1]; ring
    · rw [e1, e2, hSs, hσ1]; ring
  have h0 : W 0 = addInput X := by rw [hW0, hXv]
  have hb : ∀ u ∈ Icc (0 : ℝ) 1, |W u| < (nonzeroAddSpec Fm hlam σ hσ ω0 hω0).stateRadius := by
    intro u hu
    obtain ⟨s, hs, -, hWs, -⟩ := hWd u hu
    rw [hWs]
    have h1 := Fm.vAt_le V curve (hsupp s (hsub hs))
    have h2 := Fm.size_room
    have h3 := Fm.size_positive
    show _ < Fm.radius / 2
    linarith
  have hu := M.actual_unique hx W h0 hfield hb
  have := hu (right_mem_Icc.mpr zero_le_one)
  rw [hW1] at this
  exact this.symm

end Hilbert16.BoxKernels
