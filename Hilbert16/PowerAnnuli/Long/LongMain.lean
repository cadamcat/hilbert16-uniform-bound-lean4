import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Long.LongFactor
import Hilbert16.PowerAnnuli.Long.LongLayer
import Hilbert16.PowerAnnuli.Pending.UnitClockDynamics
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
/-!
# One-rate passages along actual paths of power annuli

Between two times of an actual path of annulus data with time power one,
oriented so that `θ = σ log T` increases, the one-rate layer point of the long
factor with rate `(θ₂ - θ₁)/D`, the decaying monomials normalized at a
reference state at their amplitude ends, the actual normalized start state and
the ordinary block with the profile constants is transferred by every layer
room to the actual normalized end state.
Source: 10-terminal.tex:160-194, 430-468.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

theorem exp_mul_log_zpow {u : ℝ} (hu : 0 < u) (m : ℤ) :
    Real.exp (((m : ℝ) - 1) * Real.log u) = u ^ (m - 1) := by
  have h : ((m - 1 : ℤ) : ℝ) = (m : ℝ) - 1 := by push_cast; ring
  rw [← h, mul_comm, ← Real.rpow_def_of_pos hu, Real.rpow_intCast]

theorem exp_mul_log_rpow {u : ℝ} (hu : 0 < u) (q : ℝ) :
    Real.exp (q * Real.log u) = u ^ q := by
  rw [Real.rpow_def_of_pos hu, mul_comm]

/-- Compatibility of long room data with annulus data. -/
structure LongFit (N : AnnulusData P ε) (W : LongRoom N.profiles.count N.factor.ordinaryCount) :
    Prop where
  F : W.F = N.factor.field
  aq : W.aq = N.profiles.clockPower
  e : W.e = (N.statePower : ℝ) - 1
  β : W.β = fun j => (N.profiles.statePower j : ℝ)

/-- The monomials and constants at an actual point recombine to the coefficient
and the profiles. -/
theorem lm_recombine (N : AnnulusData P ε) (p : Space a) {T u : ℝ} (hT : 0 < T) (hu : 0 < u)
    (v : ℝ) :
    lmVal N.profiles.clockPower ((N.statePower : ℝ) - 1) (fun j => (N.profiles.statePower j : ℝ))
        (N.amplitude p) (fun j => N.profiles.coefficient j p) (Real.log T) v 0 *
        Real.exp (((N.statePower : ℝ) - 1) * (Real.log u - v)) =
      N.amplitude p * T * u ^ (N.statePower - 1) ∧
    (fun j => (lmVal N.profiles.clockPower ((N.statePower : ℝ) - 1)
        (fun j => (N.profiles.statePower j : ℝ)) (N.amplitude p)
        (fun j => N.profiles.coefficient j p) (Real.log T) v j.succ +
      lmConst N.profiles.clockPower (fun j => (N.profiles.statePower j : ℝ))
        (fun j => N.profiles.coefficient j p) v j) *
        Real.exp ((N.profiles.statePower j : ℝ) * (Real.log u - v))) =
      N.profiles.value p T u := by
  constructor
  · simp only [lmVal, lmCoef, lmRate, lmSexp, Fin.cons_zero, Rat.cast_one, one_mul]
    rw [mul_assoc, ← Real.exp_add]
    have : Real.log T + ((N.statePower : ℝ) - 1) * v + ((N.statePower : ℝ) - 1) * (Real.log u - v) =
        Real.log T + ((N.statePower : ℝ) - 1) * Real.log u := by ring
    rw [this, Real.exp_add, Real.exp_log hT, exp_mul_log_zpow hu]
    ring
  · funext j
    simp only [lmVal, lmCoef, lmRate, lmSexp, lmConst, Fin.cons_succ, ScalarProfiles.value,
      Real.rpow_eq_pow]
    by_cases h0 : N.profiles.clockPower j = 0
    · simp only [h0, if_true, zero_mul, zero_add, Rat.cast_zero]
      rw [mul_assoc, ← Real.exp_add, Real.rpow_zero, mul_one]
      have : (N.profiles.statePower j : ℝ) * v + (N.profiles.statePower j : ℝ) * (Real.log u - v) =
          (N.profiles.statePower j : ℝ) * Real.log u := by ring
      rw [this, exp_mul_log_rpow hu]
    · simp only [h0, if_false, add_zero]
      rw [mul_assoc, ← Real.exp_add]
      have : (N.profiles.clockPower j : ℝ) * Real.log T + (N.profiles.statePower j : ℝ) * v +
          (N.profiles.statePower j : ℝ) * (Real.log u - v) =
          (N.profiles.clockPower j : ℝ) * Real.log T + (N.profiles.statePower j : ℝ) * Real.log u := by
        ring
      rw [this, Real.exp_add, exp_mul_log_rpow hT, exp_mul_log_rpow hu]
      ring

set_option maxHeartbeats 1000000 in
/-- The one-rate layer room transfers the actual normalized state between two
times of an actual path, oriented so that `σ log T` increases. -/
theorem long_main_transfer (N : AnnulusData P ε) (hc : N.clockPower = 1)
    (W : LongRoom N.profiles.count N.factor.ordinaryCount) (hW : LongFit N W)
    (σ : ℝ) (hσ : σ * σ = 1) (cc : ℝ × Space N.factor.ordinaryCount × Space N.profiles.count)
    (hcc : cc ∈ W.centerSet) (M : LayerRoom (W.layerAt σ cc hcc).spec)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (γ : ℝ → Plane) (α β : ℝ)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc α β) (h₂ : t₂ ∈ Icc α β) (hne : t₁ ≠ t₂) (v : ℝ)
    (hx : longPoint (W.layerAt σ cc hcc) W.aq W.e W.β (lmDen W.aq) σ (N.amplitude (A.parameter V))
      (fun j => N.profiles.coefficient j (A.parameter V)) (N.factor.ordinary (A.parameter V))
      (Real.log (clockAt P V (γ t₁))) (Real.log (clockAt P V (γ t₂))) v
      (Real.log (stateAt P V (γ t₁)) - v) ∈ M.domain) :
    M.solution (longPoint (W.layerAt σ cc hcc) W.aq W.e W.β (lmDen W.aq) σ
      (N.amplitude (A.parameter V)) (fun j => N.profiles.coefficient j (A.parameter V))
      (N.factor.ordinary (A.parameter V)) (Real.log (clockAt P V (γ t₁)))
      (Real.log (clockAt P V (γ t₂))) v (Real.log (stateAt P V (γ t₁)) - v)) 1 =
      Real.log (stateAt P V (γ t₂)) - v := by
  set p := A.parameter V with hp
  set D : ℝ := (lmDen W.aq : ℝ) with hD
  have hDpos : 0 < D := by rw [hD]; exact_mod_cast lmDen_pos W.aq
  set x := longPoint (W.layerAt σ cc hcc) W.aq W.e W.β (lmDen W.aq) σ (N.amplitude p)
    (fun j => N.profiles.coefficient j p) (N.factor.ordinary p) (Real.log (clockAt P V (γ t₁)))
    (Real.log (clockAt P V (γ t₂))) v (Real.log (stateAt P V (γ t₁)) - v) with hxdef
  have hsub : uIcc t₁ t₂ ⊆ Icc α β := uIcc_subset_Icc h₁ h₂
  set τf : ℝ → ℝ := fun s => clockAt P V (γ s) with hτf
  set uf : ℝ → ℝ := fun s => stateAt P V (γ s) with huf
  set θ : ℝ → ℝ := fun s => σ * Real.log (τf s) with hθ
  set zf : ℝ → ℝ := fun s => Real.log (uf s) - v with hzf
  set cv : ℝ → ℝ := fun s => P.clockVelocity (Fin.append p (planeCoordinates (γ s))) with hcv
  set G : ℝ → ℝ := fun s => σ * (coefAt N V (γ s) *
    N.factor.value p (N.profiles.value p (τf s) (uf s)) 0) with hG
  have hτpos : ∀ s ∈ Icc α β, 0 < τf s := fun s hs => P.positive_clock _ (hreg s hs)
  have hupos : ∀ s ∈ Icc α β, 0 < uf s := fun s hs => N.positive_state _ (hreg s hs)
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  have hdyn : ∀ s ∈ uIcc t₁ t₂, HasDerivAt θ (σ * (cv s / τf s)) s ∧ σ * (cv s / τf s) ≠ 0 ∧
      HasDerivAt zf (G s * (σ * (cv s / τf s))) s := by
    intro s hs
    obtain ⟨hτd, hcv0, hud⟩ := unit_clock_dynamics N hc V hV γ s (hγ s (hsub hs)) (hreg s (hsub hs))
    refine ⟨hτd.const_mul σ, mul_ne_zero hσ0 hcv0, ?_⟩
    convert hud.sub_const v using 1
    simp only [hG]
    linear_combination (coefAt N V (γ s) * N.factor.value p (N.profiles.value p (τf s) (uf s)) 0 *
      (cv s / τf s)) * hσ
  obtain ⟨hθne, Wf, hW0, hW1, hWd⟩ := normalized_clock hne (fun s hs => (hdyn s hs).1)
    (fun s hs => (hdyn s hs).2.1) (fun s hs => (hdyn s hs).2.2)
  have hLne : σ * (Real.log (τf t₂) - Real.log (τf t₁)) ≠ 0 := by
    intro h; apply hθne; simp only [hθ]; linarith [mul_sub σ (Real.log (τf t₂)) (Real.log (τf t₁))]
  have hbase := (W.layerAt σ cc hcc).spec_base_zero
  have hfield : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt Wf (layerField (W.layerAt σ cc hcc).spec x u (Wf u)) u := by
    intro u hu
    obtain ⟨s, hs, hsu, hWs, hd⟩ := hWd u hu
    convert hd using 1
    set E : Space (N.profiles.count + 1) :=
      layerProfiles (W.layerAt σ cc hcc).spec.left (layerRate _ _ _ x) u (layerLeft _ _ _ x) with hE
    set H : Space (N.profiles.count + 1) :=
      layerProfiles (W.layerAt σ cc hcc).spec.right (layerRate _ _ _ x) (1 - u) (layerRight _ _ _ x) with hH
    have hsum : ∀ i : Fin (N.profiles.count + 1), E i + H i =
        lmVal W.aq W.e W.β (N.amplitude p) (fun j => N.profiles.coefficient j p)
          (Real.log (τf s)) v i := by
      intro i
      simp only [hE, hH, layerProfiles, hxdef, longPoint_rate, longPoint_left, longPoint_right]
      show _ * Real.exp (-(((W.layerAt σ cc hcc).weight i : ℕ) : ℝ) * _ * u) +
        _ * Real.exp (-(((W.layerAt σ cc hcc).weight i : ℕ) : ℝ) * _ * (1 - u)) = _
      by_cases hr : lmRate W.aq i = 0
      · have h0 := lmCoef_of_rate_zero W.aq (N.amplitude p) (fun j => N.profiles.coefficient j p) i hr
        simp only [lmVal, h0, zero_mul, hr, Rat.cast_zero, mul_zero, lt_irrefl, if_false]
        ring
      · have hw : (((W.layerAt σ cc hcc).weight i : ℕ) : ℝ) = D * |(lmRate W.aq i : ℝ)| := by
          rw [hD]; exact lmWeight_eq W.aq i hr
        rw [hw, ← hsu]
        have hexp : ∀ l, lmVal W.aq W.e W.β (N.amplitude p) (fun j => N.profiles.coefficient j p)
            l v i = (lmCoef W.aq (N.amplitude p) (fun j => N.profiles.coefficient j p) i *
              Real.exp (lmSexp W.e W.β i * v)) * Real.exp ((lmRate W.aq i : ℝ) * l) := by
          intro l
          simp only [lmVal]
          rw [mul_assoc, ← Real.exp_add, add_comm]
        simp only [hexp, hθ]
        have hρ : σ * (lmRate W.aq i : ℝ) ≠ 0 := mul_ne_zero hσ0 (by exact_mod_cast hr)
        exact lm_layer_sum hσ hDpos hρ hLne
    have hval : (boxLayerField (W.layerAt σ cc hcc).factor (W.layerAt σ cc hcc).κ (W.layerAt σ cc hcc).Amax (W.layerAt σ cc hcc).Amax_pos).realValue
        (layerArgs (W.layerAt σ cc hcc).spec x u (Wf u)) = (W.layerAt σ cc hcc).κ * (E 0 + H 0) * (W.layerAt σ cc hcc).factor.realValue
          (Fin.append (Fin.append (layerParam _ _ _ x) (fun j => E j.succ + H j.succ))
            (fun _ : Fin 1 => Wf u)) :=
      boxLayerField_realValue (W.layerAt σ cc hcc).factor (W.layerAt σ cc hcc).κ (W.layerAt σ cc hcc).Amax (W.layerAt σ cc hcc).Amax_pos u E H (Wf u) (layerParam _ _ _ x)
    simp only [layerField, hbase, zero_add]
    show layerRate _ _ _ x * (boxLayerField (W.layerAt σ cc hcc).factor (W.layerAt σ cc hcc).κ (W.layerAt σ cc hcc).Amax (W.layerAt σ cc hcc).Amax_pos).realValue
      (layerArgs (W.layerAt σ cc hcc).spec x u (Wf u)) = _
    rw [hval]
    have hpar : layerParam _ _ _ x = Fin.append (N.factor.ordinary p)
        (lmConst W.aq W.β (fun j => N.profiles.coefficient j p) v) := by
      rw [hxdef]; exact longPoint_param _ _ _ _ _ _ _ _ _ _ _ _ _
    have hfac : (W.layerAt σ cc hcc).factor = longFactor W.F W.e W.β W.Z := rfl
    erw [hpar]
    rw [hfac, longFactor_realValue]
    have hτs := hτpos s (hsub hs)
    have hus := hupos s (hsub hs)
    obtain ⟨hrc, hrp⟩ := lm_recombine N p hτs hus v
    rw [hW.aq, hW.e, hW.β] at hsum
    rw [hW.F, hW.aq, hW.e, hW.β]
    have hX : (fun j => (E j.succ + H j.succ + lmConst N.profiles.clockPower
        (fun j => (N.profiles.statePower j : ℝ)) (fun j => N.profiles.coefficient j p) v j) *
        Real.exp ((N.profiles.statePower j : ℝ) * Wf u)) = N.profiles.value p (τf s) (uf s) := by
      rw [← hrp]
      funext j
      rw [hsum j.succ, hWs]
    rw [hX, hsum 0, hWs]
    have hκ : (W.layerAt σ cc hcc).κ = D * σ := rfl
    rw [hκ, hxdef, longPoint_rate]
    have hc0 : lmVal N.profiles.clockPower ((N.statePower : ℝ) - 1)
        (fun j => (N.profiles.statePower j : ℝ)) (N.amplitude p)
        (fun j => N.profiles.coefficient j p) (Real.log (τf s)) v 0 *
        Real.exp (((N.statePower : ℝ) - 1) * zf s) = coefAt N V (γ s) := by
      rw [hzf, hrc]; rfl
    simp only [hG, hθ]
    have hDne : D ≠ 0 := hDpos.ne'
    have hF : N.factor.value p (N.profiles.value p (τf s) (uf s)) 0 =
        N.factor.field.realValue (Fin.append (Fin.append (N.factor.ordinary p)
          (N.profiles.value p (τf s) (uf s))) fun _ : Fin 1 => (0 : ℝ)) := rfl
    rw [hF, ← hc0]
    rw [← hD]
    field_simp
    ring
  have h0 : Wf 0 = layerInput _ _ _ x := by rw [hW0, hxdef, longPoint_input]
  have hu := M.actual_unique x hx Wf h0 hfield
  have h1 := hu (right_mem_Icc.mpr zero_le_one)
  rw [hW1] at h1
  exact h1.symm

#print axioms long_main_transfer

end Hilbert16.PowerAnnuli
