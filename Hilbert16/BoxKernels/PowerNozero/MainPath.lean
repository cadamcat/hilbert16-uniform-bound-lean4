import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
/-!
# One-rate passages along actual box paths

Between two times of an actual path of a nozero box with nonzero time
exponent, oriented so that `θ = σ log τ` increases, the one-rate layer point
with rate `(θ₂ - θ₁)/D`, the decaying monomials at their amplitude ends, the
actual start state and the ordinary block is transferred by every layer room
of the box layer spec to the actual end state.
Source: 10-terminal.tex:179-194.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The rates of the monomials: the time exponent, then the profile clock
powers. -/
def monoRate {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε) :
    Fin (N.profiles.count + 1) → ℝ :=
  Fin.cons (N.clockPower : ℝ) (fun j => (N.profiles.clockPower j : ℝ))

/-- The monomial coefficients: the amplitude, then the profile coefficients. -/
def monoCoef {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε) (p : Space a) :
    Fin (N.profiles.count + 1) → ℝ :=
  Fin.cons (N.amplitude p) (fun j => N.profiles.coefficient j p)

/-- The monomials at a clock value. -/
def monoAt {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε) (p : Space a) (τ : ℝ) :
    Space (N.profiles.count + 1) := fun i => monoCoef N p i * Real.rpow τ (monoRate N i)

theorem monoAt_zero {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε) (p : Space a)
    (τ : ℝ) : monoAt N p τ 0 = N.amplitude p * Real.rpow τ (N.clockPower : ℝ) := by
  simp [monoAt, monoCoef, monoRate]

theorem monoAt_succ {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε) (p : Space a)
    (τ : ℝ) (j : Fin N.profiles.count) :
    monoAt N p τ j.succ = N.profiles.value p τ 1 j := by
  simp [monoAt, monoCoef, monoRate, ScalarProfiles.value, Real.rpow_eq_pow, Real.one_rpow]

/-- The left amplitudes: monomials decaying from the left, at the left end. -/
def leftAmp {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε) (σ : ℝ) (p : Space a)
    (τ₁ : ℝ) : Space (N.profiles.count + 1) := fun i =>
  if σ * monoRate N i < 0 then monoAt N p τ₁ i else 0

/-- The right amplitudes: monomials decaying from the right, at the right end. -/
def rightAmp {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε) (σ : ℝ) (p : Space a)
    (τ₂ : ℝ) : Space (N.profiles.count + 1) := fun i =>
  if σ * monoRate N i < 0 then 0 else monoAt N p τ₂ i

/-- The one-rate layer point of a passage from `(τ₁, z₁)` to clock `τ₂`. -/
def mainPoint {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (L : BoxLayerData N.profiles.count N.factor.ordinaryCount) (D σ : ℝ) (p : Space a)
    (τ₁ z₁ τ₂ : ℝ) : LayerPoint L.spec :=
  (layerEquiv (N.profiles.count + 1) (N.profiles.count + 1) N.factor.ordinaryCount).symm
    ((σ * (Real.log τ₂ - Real.log τ₁)) / D, leftAmp N σ p τ₁, rightAmp N σ p τ₂, z₁,
      N.factor.ordinary p)

section Proj

variable {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
  (L : BoxLayerData N.profiles.count N.factor.ordinaryCount) (D σ : ℝ) (p : Space a)
  (τ₁ z₁ τ₂ : ℝ)

@[simp] theorem mainPoint_rate :
    layerRate _ _ _ (mainPoint N L D σ p τ₁ z₁ τ₂) = (σ * (Real.log τ₂ - Real.log τ₁)) / D := by
  have h := (layerEquiv (N.profiles.count + 1) (N.profiles.count + 1)
    N.factor.ordinaryCount).apply_symm_apply
    ((σ * (Real.log τ₂ - Real.log τ₁)) / D, leftAmp N σ p τ₁, rightAmp N σ p τ₂, z₁,
      N.factor.ordinary p)
  exact congrArg (fun w => w.1) h

@[simp] theorem mainPoint_left :
    layerLeft _ _ _ (mainPoint N L D σ p τ₁ z₁ τ₂) = leftAmp N σ p τ₁ := by
  have h := (layerEquiv (N.profiles.count + 1) (N.profiles.count + 1)
    N.factor.ordinaryCount).apply_symm_apply
    ((σ * (Real.log τ₂ - Real.log τ₁)) / D, leftAmp N σ p τ₁, rightAmp N σ p τ₂, z₁,
      N.factor.ordinary p)
  exact congrArg (fun w => w.2.1) h

@[simp] theorem mainPoint_right :
    layerRight _ _ _ (mainPoint N L D σ p τ₁ z₁ τ₂) = rightAmp N σ p τ₂ := by
  have h := (layerEquiv (N.profiles.count + 1) (N.profiles.count + 1)
    N.factor.ordinaryCount).apply_symm_apply
    ((σ * (Real.log τ₂ - Real.log τ₁)) / D, leftAmp N σ p τ₁, rightAmp N σ p τ₂, z₁,
      N.factor.ordinary p)
  exact congrArg (fun w => w.2.2.1) h

@[simp] theorem mainPoint_input :
    layerInput _ _ _ (mainPoint N L D σ p τ₁ z₁ τ₂) = z₁ := by
  have h := (layerEquiv (N.profiles.count + 1) (N.profiles.count + 1)
    N.factor.ordinaryCount).apply_symm_apply
    ((σ * (Real.log τ₂ - Real.log τ₁)) / D, leftAmp N σ p τ₁, rightAmp N σ p τ₂, z₁,
      N.factor.ordinary p)
  exact congrArg (fun w => w.2.2.2.1) h

@[simp] theorem mainPoint_param :
    layerParam _ _ _ (mainPoint N L D σ p τ₁ z₁ τ₂) = N.factor.ordinary p := by
  have h := (layerEquiv (N.profiles.count + 1) (N.profiles.count + 1)
    N.factor.ordinaryCount).apply_symm_apply
    ((σ * (Real.log τ₂ - Real.log τ₁)) / D, leftAmp N σ p τ₁, rightAmp N σ p τ₂, z₁,
      N.factor.ordinary p)
  exact congrArg (fun w => w.2.2.2.2) h

end Proj

/-- A monomial is the sum of its two layer profiles at every intermediate clock. -/
theorem mono_layer_sum {c ρ σ D τ₁ τ₂ τ : ℝ} (hσ : σ * σ = 1) (hD : 0 < D)
    (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) (hτ : 0 < τ) (hρ : σ * ρ ≠ 0)
    (hL : σ * (Real.log τ₂ - Real.log τ₁) ≠ 0) :
    (if σ * ρ < 0 then c * Real.rpow τ₁ ρ else 0) *
        Real.exp (-(D * |ρ|) * ((σ * (Real.log τ₂ - Real.log τ₁)) / D) *
          ((σ * Real.log τ - σ * Real.log τ₁) / (σ * Real.log τ₂ - σ * Real.log τ₁))) +
      (if σ * ρ < 0 then 0 else c * Real.rpow τ₂ ρ) *
        Real.exp (-(D * |ρ|) * ((σ * (Real.log τ₂ - Real.log τ₁)) / D) *
          (1 - (σ * Real.log τ - σ * Real.log τ₁) / (σ * Real.log τ₂ - σ * Real.log τ₁))) =
      c * Real.rpow τ ρ := by
  have hL' : σ * Real.log τ₂ - σ * Real.log τ₁ ≠ 0 := by rw [← mul_sub]; exact hL
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  have hd : Real.log τ₂ - Real.log τ₁ ≠ 0 := by intro h; apply hL; rw [h, mul_zero]
  have hDne : D ≠ 0 := hD.ne'
  have hpow : ∀ x : ℝ, 0 < x → Real.rpow x ρ = Real.exp (ρ * Real.log x) := fun x hx => by
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hx, mul_comm]
  have e1 : -(D * |ρ|) * ((σ * (Real.log τ₂ - Real.log τ₁)) / D) *
      ((σ * Real.log τ - σ * Real.log τ₁) / (σ * Real.log τ₂ - σ * Real.log τ₁)) =
      -(|ρ| * σ) * (Real.log τ - Real.log τ₁) := by
    field_simp
  have e2 : -(D * |ρ|) * ((σ * (Real.log τ₂ - Real.log τ₁)) / D) *
      (1 - (σ * Real.log τ - σ * Real.log τ₁) / (σ * Real.log τ₂ - σ * Real.log τ₁)) =
      -(|ρ| * σ) * (Real.log τ₂ - Real.log τ) := by
    field_simp; ring
  rw [e1, e2, hpow τ hτ, hpow τ₁ h₁, hpow τ₂ h₂]
  have hσabs : |σ| = 1 := by
    have h1 : |σ| * |σ| = 1 := by rw [← abs_mul, hσ, abs_one]
    nlinarith [abs_nonneg σ]
  have hρabs : |ρ| = |σ * ρ| := by rw [abs_mul, hσabs, one_mul]
  split_ifs with hneg
  · have h1 : |ρ| * σ = -ρ := by
      rw [hρabs, abs_of_neg hneg]
      linear_combination (-ρ) * hσ
    rw [h1, zero_mul, add_zero, mul_assoc, ← Real.exp_add]
    congr 2; ring
  · have hpos : 0 < σ * ρ := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hρ)
    have h1 : |ρ| * σ = ρ := by
      rw [hρabs, abs_of_pos hpos]
      linear_combination ρ * hσ
    rw [h1, zero_mul, zero_add, mul_assoc, ← Real.exp_add]
    congr 2; ring

#print axioms mono_layer_sum

/-- The one-rate layer room transfers the actual state between two times of an
actual path, oriented so that `σ log τ` increases. -/
theorem box_main_transfer {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (hlam : N.clockPower ≠ 0)
    (L : BoxLayerData N.profiles.count N.factor.ordinaryCount) (D σ : ℝ) (hD : 0 < D)
    (hσ : σ * σ = 1) (hLf : L.factor = N.factor.field) (hLκ : L.κ = D * σ)
    (hLw : ∀ i, (L.weight i : ℝ) = D * |monoRate N i|) (hrate : ∀ i, monoRate N i ≠ 0)
    (M : LayerRoom L.spec)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (γ : ℝ → Plane) (α β : ℝ)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc α β) (h₂ : t₂ ∈ Icc α β) (hne : t₁ ≠ t₂)
    (hx : mainPoint N L D σ (A.parameter V) (chartAlong P V γ t₁).1 (chartAlong P V γ t₁).2
      (chartAlong P V γ t₂).1 ∈ M.domain) :
    M.solution (mainPoint N L D σ (A.parameter V) (chartAlong P V γ t₁).1
      (chartAlong P V γ t₁).2 (chartAlong P V γ t₂).1) 1 = (chartAlong P V γ t₂).2 := by
  set p := A.parameter V with hp
  set x := mainPoint N L D σ p (chartAlong P V γ t₁).1 (chartAlong P V γ t₁).2
    (chartAlong P V γ t₂).1 with hxdef
  have hsub : uIcc t₁ t₂ ⊆ Icc α β := uIcc_subset_Icc h₁ h₂
  set τf : ℝ → ℝ := fun s => (chartAlong P V γ s).1 with hτf
  set zf : ℝ → ℝ := fun s => (chartAlong P V γ s).2 with hzf
  set θ : ℝ → ℝ := fun s => σ * Real.log (τf s) with hθ
  set cv : ℝ → ℝ := fun s => P.clockVelocity (Fin.append p (planeCoordinates (γ s))) with hcv
  set G : ℝ → ℝ := fun s => σ * (N.amplitude p * Real.rpow (τf s) (N.clockPower : ℝ) *
    N.factor.value p (N.profiles.value p (τf s) 1) (zf s)) with hG
  have hτpos : ∀ s ∈ Icc α β, 0 < τf s := fun s hs => P.positive_clock _ (hreg s hs)
  have hdyn : ∀ s ∈ uIcc t₁ t₂, HasDerivAt θ (σ * (cv s / τf s)) s ∧ σ * (cv s / τf s) ≠ 0 ∧
      HasDerivAt zf (G s * (σ * (cv s / τf s))) s := by
    intro s hs
    obtain ⟨hτd, hcv0, hzd⟩ := box_chart_dynamics N V hV γ s (hγ s (hsub hs)) (hreg s (hsub hs))
    have hτ := hτpos s (hsub hs)
    have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
    refine ⟨?_, mul_ne_zero hσ0 (div_ne_zero hcv0 hτ.ne'), ?_⟩
    · exact ((hτd.log hτ.ne').const_mul σ)
    · convert hzd using 1
      simp only [hG]
      linear_combination (N.amplitude p * Real.rpow (τf s) (N.clockPower : ℝ) *
        N.factor.value p (N.profiles.value p (τf s) 1) (zf s) * (cv s / τf s)) * hσ
  obtain ⟨hθne, W, hW0, hW1, hWd⟩ := normalized_clock hne (fun s hs => (hdyn s hs).1)
    (fun s hs => (hdyn s hs).2.1) (fun s hs => (hdyn s hs).2.2)
  have hLne : σ * (Real.log (τf t₂) - Real.log (τf t₁)) ≠ 0 := by
    intro h; apply hθne; simp only [hθ]; linarith [mul_sub σ (Real.log (τf t₂)) (Real.log (τf t₁))]
  have hfield : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt W (layerField L.spec x u (W u)) u := by
    intro u hu
    obtain ⟨s, hs, hsu, hWs, hd⟩ := hWd u hu
    convert hd using 1
    set E : Space (N.profiles.count + 1) :=
      layerProfiles L.spec.left (layerRate _ _ _ x) u (layerLeft _ _ _ x) with hE
    set H : Space (N.profiles.count + 1) :=
      layerProfiles L.spec.right (layerRate _ _ _ x) (1 - u) (layerRight _ _ _ x) with hH
    have hsum : ∀ i : Fin (N.profiles.count + 1), E i + H i = monoAt N p (τf s) i := by
      intro i
      simp only [hE, hH, layerProfiles, hxdef, mainPoint_rate, mainPoint_left, mainPoint_right,
        leftAmp, rightAmp, monoAt]
      show _ * Real.exp (-((L.weight i : ℕ) : ℝ) * _ * u) +
        _ * Real.exp (-((L.weight i : ℕ) : ℝ) * _ * (1 - u)) = _
      rw [hLw i, ← hsu]
      exact mono_layer_sum hσ hD (hτpos t₁ h₁) (hτpos t₂ h₂) (hτpos s (hsub hs))
        (mul_ne_zero (by rintro rfl; simp at hσ) (hrate i)) hLne
    have hval : (boxLayerField L.factor L.κ L.Amax L.Amax_pos).realValue
        (layerArgs L.spec x u (W u)) = L.κ * (E 0 + H 0) * L.factor.realValue
          (Fin.append (Fin.append (layerParam _ _ _ x) (fun j => E j.succ + H j.succ))
            (fun _ : Fin 1 => W u)) :=
      boxLayerField_realValue L.factor L.κ L.Amax L.Amax_pos u E H (W u) (layerParam _ _ _ x)
    have hbase := L.spec_base_zero
    simp only [layerField, hbase, zero_add]
    show layerRate _ _ _ x * (boxLayerField L.factor L.κ L.Amax L.Amax_pos).realValue
      (layerArgs L.spec x u (W u)) = _
    rw [hval, hsum 0]
    have hX : (fun j : Fin N.profiles.count => E j.succ + H j.succ) =
        N.profiles.value p (τf s) 1 := by
      funext j; rw [hsum j.succ, monoAt_succ]
    rw [hX, monoAt_zero, hxdef, mainPoint_rate]
    erw [mainPoint_param]
    rw [hLf, hLκ, hWs]
    simp only [hG, hθ, ScalarFactor.value, ScalarFactor.arguments]
    have hDne : D ≠ 0 := hD.ne'
    field_simp
    ring
  have hyc : ContinuousOn W (Icc 0 1) := fun u hu => (hfield u hu).continuousAt.continuousWithinAt
  have h0 : W 0 = layerInput _ _ _ x := by rw [hW0, hxdef, mainPoint_input]
  have hu := M.actual_unique x hx W h0 hfield
  have h1 := hu (right_mem_Icc.mpr zero_le_one)
  rw [hW1] at h1
  exact h1.symm

#print axioms box_main_transfer

end Hilbert16.BoxKernels
