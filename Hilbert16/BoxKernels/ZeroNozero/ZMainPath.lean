import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.BaseLayer.BaseRoom
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.PowerNozero.MainPath
import Hilbert16.BoxKernels.ZeroNozero.LogPath
import Hilbert16.BoxKernels.ZeroNozero.ZLayerSpec
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
/-!
# Zero-exponent one-rate passages along actual box paths

Between two times of an actual path of a nozero box with zero time
exponent, oriented so that `θ = σ log τ` increases, the one-rate layer point
with rate `(θ₂ - θ₁)/D`, the decaying profiles at their amplitude ends, the
actual start state and the extended ordinary block `(η, B Δℓ, σ B)` is
transferred by every small-base room of the zero-exponent spec to the actual
end state.
Source: 10-terminal.tex:159-178.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The extended ordinary block `(η, b, b')`. -/
def extPar {k : ℕ} (η : Space k) (b b' : ℝ) : Space (k + 2) := Fin.append η ![b, b']

@[simp] theorem extEta_extPar {k : ℕ} (η : Space k) (b b' : ℝ) : extEta (extPar η b b') = η := by
  funext l; simp [extEta, extPar]

@[simp] theorem extPar_b {k : ℕ} (η : Space k) (b b' : ℝ) :
    extPar η b b' (Fin.natAdd k 0) = b := by simp [extPar]

@[simp] theorem extPar_b' {k : ℕ} (η : Space k) (b b' : ℝ) :
    extPar η b b' (Fin.natAdd k 1) = b' := by simp [extPar]

/-- The left amplitudes: profiles decaying from the left, at the left end. -/
def leftAmp0 {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε) (σ : ℝ) (p : Space a)
    (τ₁ : ℝ) : Space N.profiles.count := fun j =>
  if σ * (N.profiles.clockPower j : ℝ) < 0 then N.profiles.value p τ₁ 1 j else 0

/-- The right amplitudes: profiles decaying from the right, at the right end. -/
def rightAmp0 {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε) (σ : ℝ) (p : Space a)
    (τ₂ : ℝ) : Space N.profiles.count := fun j =>
  if σ * (N.profiles.clockPower j : ℝ) < 0 then 0 else N.profiles.value p τ₂ 1 j

/-- The extended ordinary block of a passage from clock `τ₁` to `τ₂`. -/
def zPar {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε) (σ : ℝ) (p : Space a)
    (τ₁ τ₂ : ℝ) : Space (N.factor.ordinaryCount + 2) :=
  extPar (N.factor.ordinary p) (N.amplitude p * (Real.log τ₂ - Real.log τ₁)) (σ * N.amplitude p)

/-- The one-rate layer point of a passage from `(τ₁, z₁)` to clock `τ₂`. -/
def zMainPoint {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (L : ZLayerData N.profiles.count N.factor.ordinaryCount) (D σ : ℝ) (p : Space a)
    (τ₁ z₁ τ₂ : ℝ) : LayerPoint L.spec :=
  (layerEquiv N.profiles.count N.profiles.count (N.factor.ordinaryCount + 2)).symm
    ((σ * (Real.log τ₂ - Real.log τ₁)) / D, leftAmp0 N σ p τ₁, rightAmp0 N σ p τ₂, z₁,
      zPar N σ p τ₁ τ₂)

section Proj

variable {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
  (L : ZLayerData N.profiles.count N.factor.ordinaryCount) (D σ : ℝ) (p : Space a)
  (τ₁ z₁ τ₂ : ℝ)

theorem zMainPoint_apply :
    layerEquiv N.profiles.count N.profiles.count (N.factor.ordinaryCount + 2)
      (zMainPoint N L D σ p τ₁ z₁ τ₂) =
      ((σ * (Real.log τ₂ - Real.log τ₁)) / D, leftAmp0 N σ p τ₁, rightAmp0 N σ p τ₂, z₁,
        zPar N σ p τ₁ τ₂) :=
  (layerEquiv N.profiles.count N.profiles.count (N.factor.ordinaryCount + 2)).apply_symm_apply _

@[simp] theorem zMainPoint_rate :
    layerRate _ _ _ (zMainPoint N L D σ p τ₁ z₁ τ₂) = (σ * (Real.log τ₂ - Real.log τ₁)) / D :=
  congrArg (fun w => w.1) (zMainPoint_apply N L D σ p τ₁ z₁ τ₂)

@[simp] theorem zMainPoint_left :
    layerLeft _ _ _ (zMainPoint N L D σ p τ₁ z₁ τ₂) = leftAmp0 N σ p τ₁ :=
  congrArg (fun w => w.2.1) (zMainPoint_apply N L D σ p τ₁ z₁ τ₂)

@[simp] theorem zMainPoint_right :
    layerRight _ _ _ (zMainPoint N L D σ p τ₁ z₁ τ₂) = rightAmp0 N σ p τ₂ :=
  congrArg (fun w => w.2.2.1) (zMainPoint_apply N L D σ p τ₁ z₁ τ₂)

@[simp] theorem zMainPoint_input :
    layerInput _ _ _ (zMainPoint N L D σ p τ₁ z₁ τ₂) = z₁ :=
  congrArg (fun w => w.2.2.2.1) (zMainPoint_apply N L D σ p τ₁ z₁ τ₂)

@[simp] theorem zMainPoint_param :
    layerParam _ _ _ (zMainPoint N L D σ p τ₁ z₁ τ₂) = zPar N σ p τ₁ τ₂ :=
  congrArg (fun w => w.2.2.2.2) (zMainPoint_apply N L D σ p τ₁ z₁ τ₂)

end Proj

/-- The small-base layer room transfers the actual state between two times of
an actual path, oriented so that `σ log τ` increases. -/
theorem box_zmain_transfer {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (hlam : N.clockPower = 0)
    (L : ZLayerData N.profiles.count N.factor.ordinaryCount) (D σ : ℝ) (hD : 0 < D)
    (hσ : σ * σ = 1) (hLf : L.factor = N.factor.field) (hLκ : L.κ = D)
    (hLw : ∀ j, (L.weight j : ℝ) = D * |(N.profiles.clockPower j : ℝ)|)
    (hrate : ∀ j, (N.profiles.clockPower j : ℝ) ≠ 0)
    (M : BaseRoom L.spec)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (γ : ℝ → Plane) (α β : ℝ)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc α β) (h₂ : t₂ ∈ Icc α β) (hne : t₁ ≠ t₂)
    (hx : zMainPoint N L D σ (A.parameter V) (chartAlong P V γ t₁).1 (chartAlong P V γ t₁).2
      (chartAlong P V γ t₂).1 ∈ M.domain) :
    M.solution (zMainPoint N L D σ (A.parameter V) (chartAlong P V γ t₁).1
      (chartAlong P V γ t₁).2 (chartAlong P V γ t₂).1) 1 = (chartAlong P V γ t₂).2 := by
  set p := A.parameter V with hp
  set x := zMainPoint N L D σ p (chartAlong P V γ t₁).1 (chartAlong P V γ t₁).2
    (chartAlong P V γ t₂).1 with hxdef
  have hsub : uIcc t₁ t₂ ⊆ Icc α β := uIcc_subset_Icc h₁ h₂
  set τf : ℝ → ℝ := fun s => (chartAlong P V γ s).1 with hτf
  set zf : ℝ → ℝ := fun s => (chartAlong P V γ s).2 with hzf
  set θ : ℝ → ℝ := fun s => σ * Real.log (τf s) with hθ
  set cv : ℝ → ℝ := fun s => P.clockVelocity (Fin.append p (planeCoordinates (γ s))) with hcv
  set G : ℝ → ℝ := fun s => σ * (N.amplitude p *
    N.factor.value p (N.profiles.value p (τf s) 1) (zf s)) with hG
  have hτpos : ∀ s ∈ Icc α β, 0 < τf s := fun s hs => P.positive_clock _ (hreg s hs)
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  have hdyn : ∀ s ∈ uIcc t₁ t₂, HasDerivAt θ (σ * (cv s / τf s)) s ∧ σ * (cv s / τf s) ≠ 0 ∧
      HasDerivAt zf (G s * (σ * (cv s / τf s))) s := by
    intro s hs
    obtain ⟨hτd, hcv0, hzd⟩ := box_chart_dynamics N V hV γ s (hγ s (hsub hs)) (hreg s (hsub hs))
    have hτ := hτpos s (hsub hs)
    refine ⟨?_, mul_ne_zero hσ0 (div_ne_zero hcv0 hτ.ne'), ?_⟩
    · exact ((hτd.log hτ.ne').const_mul σ)
    · convert hzd using 1
      simp only [hG]
      rw [hlam]
      simp only [Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one]
      linear_combination (N.amplitude p *
        N.factor.value p (N.profiles.value p (τf s) 1) (zf s) * (cv s / τf s)) * hσ
  obtain ⟨hθne, W, hW0, hW1, hWd⟩ := normalized_clock hne (fun s hs => (hdyn s hs).1)
    (fun s hs => (hdyn s hs).2.1) (fun s hs => (hdyn s hs).2.2)
  have hLne : σ * (Real.log (τf t₂) - Real.log (τf t₁)) ≠ 0 := by
    intro h; apply hθne; simp only [hθ]; linarith [mul_sub σ (Real.log (τf t₂)) (Real.log (τf t₁))]
  have hfield : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt W (layerField L.spec x u (W u)) u := by
    intro u hu
    obtain ⟨s, hs, hsu, hWs, hd⟩ := hWd u hu
    convert hd using 1
    set E : Space N.profiles.count :=
      layerProfiles L.spec.left (layerRate _ _ _ x) u (layerLeft _ _ _ x) with hE
    set H : Space N.profiles.count :=
      layerProfiles L.spec.right (layerRate _ _ _ x) (1 - u) (layerRight _ _ _ x) with hH
    have hsum : ∀ j : Fin N.profiles.count, E j + H j = N.profiles.value p (τf s) 1 j := by
      intro j
      simp only [hE, hH, layerProfiles, hxdef, zMainPoint_rate, zMainPoint_left,
        zMainPoint_right, leftAmp0, rightAmp0]
      show _ * Real.exp (-((L.weight j : ℕ) : ℝ) * _ * u) +
        _ * Real.exp (-((L.weight j : ℕ) : ℝ) * _ * (1 - u)) = _
      rw [hLw j, ← hsu, profiles_rpow_form, profiles_rpow_form, profiles_rpow_form]
      exact mono_layer_sum hσ hD (hτpos t₁ h₁) (hτpos t₂ h₂) (hτpos s (hsub hs))
        (mul_ne_zero hσ0 (hrate j)) hLne
    have hval : (zLayerField L.factor L.κ L.Bmax L.Bmax_pos).realValue
        (layerArgs L.spec x u (W u)) = L.κ * (layerParam _ _ _ x) (Fin.natAdd _ 1) *
          (L.factor.realValue (Fin.append (Fin.append (extEta (layerParam _ _ _ x))
            (fun j => E j + H j)) (fun _ : Fin 1 => W u)) -
           L.factor.realValue (Fin.append (Fin.append (extEta (layerParam _ _ _ x))
            (0 : Space N.profiles.count)) (fun _ : Fin 1 => W u))) :=
      zLayerField_realValue L.factor L.κ L.Bmax L.Bmax_pos u E H (W u) (layerParam _ _ _ x)
    have hbase : L.spec.base.field.realValue (Fin.append (Fin.append (fun _ : Fin 1 => u)
        (fun _ : Fin 1 => W u)) (layerParam _ _ _ x)) =
        (layerParam _ _ _ x) (Fin.natAdd _ 0) * L.factor.realValue
          (Fin.append (Fin.append (extEta (layerParam _ _ _ x)) (0 : Space N.profiles.count))
            (fun _ : Fin 1 => W u)) :=
      L.spec_base_realValue u (W u) (layerParam _ _ _ x)
    simp only [layerField]
    rw [hbase]
    show _ + layerRate _ _ _ x * (zLayerField L.factor L.κ L.Bmax L.Bmax_pos).realValue
      (layerArgs L.spec x u (W u)) = _
    rw [hval]
    have hX : (fun j : Fin N.profiles.count => E j + H j) = N.profiles.value p (τf s) 1 :=
      funext hsum
    rw [hX, hxdef]
    erw [zMainPoint_param, zMainPoint_rate]
    simp only [zPar, extEta_extPar, extPar_b, extPar_b']
    rw [hLf, hLκ, hWs]
    simp only [hG, hθ, ScalarFactor.value, ScalarFactor.arguments]
    have hDne : D ≠ 0 := hD.ne'
    field_simp
    linear_combination (-(N.amplitude p * (Real.log (τf t₂) - Real.log (τf t₁)) *
      N.factor.field.realValue (Fin.append (Fin.append (N.factor.ordinary p)
        (0 : Space N.profiles.count)) (fun _ : Fin 1 => zf s)))) * hσ
  have h0 : W 0 = layerInput _ _ _ x := by rw [hW0, hxdef, zMainPoint_input]
  have hu := M.actual_unique x hx W h0 hfield
  have h1 := hu (right_mem_Icc.mpr zero_le_one)
  rw [hW1] at h1
  exact h1.symm

#print axioms box_zmain_transfer

end Hilbert16.BoxKernels
