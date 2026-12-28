import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.HolomorphicStableRoom
import Hilbert16.TerminalModels.StableRealField
/-! # Independent stable families after an initial fast segment -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.TerminalModels

def stableResidualParameter {𝕜 : Type*} {p : ℕ} (η : Fin p → 𝕜) (δ : 𝕜) :
    Fin (p + 1) → 𝕜 := Fin.append η (fun _ : Fin 1 => δ)

def stableResidualShift {𝕜 : Type*} {p : ℕ} (x : Fin (2 + (p + 1)) → 𝕜) : 𝕜 :=
  x (((0 : Fin 1).natAdd p).natAdd 2)

def stableResidualArgument {𝕜 : Type*} [CommRing 𝕜] {p : ℕ}
    (x : Fin (2 + (p + 1)) → 𝕜) : Fin (2 + p) → 𝕜 :=
  Fin.append ![stableResidualShift x + (1 - stableResidualShift x) *
    x ((0 : Fin 2).castAdd (p + 1)), x ((1 : Fin 2).castAdd (p + 1))]
      (fun j => x ((j.castAdd 1).natAdd 2))

theorem stableResidualArgument_analytic {p : ℕ} (x : ComplexSpace (2 + (p + 1))) :
    AnalyticAt ℂ (stableResidualArgument (𝕜 := ℂ) (p := p)) x := by
  have hp (j : Fin (2 + (p + 1))) : AnalyticAt ℂ
      (fun w : ComplexSpace (2 + (p + 1)) => w j) x :=
    (ContinuousLinearMap.proj j : ComplexSpace (2 + (p + 1)) →L[ℂ] ℂ).analyticAt x
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · fin_cases i
    · exact (hp _).add ((analyticAt_const.sub (hp _)).mul (hp _))
    · exact hp _
  · simpa only [stableResidualArgument, Fin.append_right] using hp ((i.castAdd 1).natAdd 2)

theorem stableResidualArgument_complexify {p : ℕ} (x : Space (2 + (p + 1))) :
    stableResidualArgument (complexify x) = complexify (stableResidualArgument x) := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · fin_cases i <;> simp [stableResidualArgument, stableResidualShift, complexify]
  · simp [stableResidualArgument, complexify]

theorem stableResidualParameter_complexify {p : ℕ} (η : Space p) (δ : ℝ) :
    complexify (stableResidualParameter η δ) =
      stableResidualParameter (complexify η) (δ : ℂ) := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp [stableResidualParameter, complexify]

theorem stableResidualShift_slow {p : ℕ} (η : ComplexSpace p) (δ t z : ℂ) :
    stableResidualShift (complexSlowArgument (stableResidualParameter η δ) t z) = δ := by
  simp [stableResidualShift, complexSlowArgument, stableResidualParameter]

theorem stableResidualArgument_slow {p : ℕ} (η : ComplexSpace p) (δ t z : ℂ) :
    stableResidualArgument (complexSlowArgument (stableResidualParameter η δ) t z) =
      complexSlowArgument η (δ + (1 - δ) * t) z := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · fin_cases i <;> simp only [stableResidualArgument, Fin.append_left,
      Matrix.cons_val_zero, Matrix.cons_val_one, stableResidualShift_slow] <;> rfl
  · simp [stableResidualArgument, complexSlowArgument, stableResidualParameter]

def stableResidualDomain (S : StableSpec) : Set (ComplexSpace (2 + (S.ordinaryDimension + 1))) :=
  stableResidualArgument ⁻¹' S.field.domain

def stableResidualForcing (S : StableSpec) (x : ComplexSpace (2 + (S.ordinaryDimension + 1))) :
    ℂ := (1 - stableResidualShift x) * S.field.value (stableResidualArgument x)

theorem stableResidualDomain_open (S : StableSpec) : IsOpen (stableResidualDomain S) :=
  S.field.domain_open.preimage (continuous_iff_continuousAt.mpr fun x =>
    (stableResidualArgument_analytic x).continuousAt)

theorem stableResidualForcing_analytic (S : StableSpec) :
    AnalyticOnNhd ℂ (stableResidualForcing S) (stableResidualDomain S) := by
  intro x hx
  have hδ : AnalyticAt ℂ (stableResidualShift (p := S.ordinaryDimension)) x :=
    (ContinuousLinearMap.proj (((0 : Fin 1).natAdd S.ordinaryDimension).natAdd 2) :
      ComplexSpace (2 + (S.ordinaryDimension + 1)) →L[ℂ] ℂ).analyticAt x
  exact (analyticAt_const.sub hδ).mul
    ((S.field.analytic _ hx).comp (stableResidualArgument_analytic x))

theorem stableResidualForcing_real (S : StableSpec)
    (x : Space (2 + (S.ordinaryDimension + 1)))
    (hx : complexify x ∈ stableResidualDomain S) :
    stableResidualForcing S (complexify x) =
      ((1 - stableResidualShift x) * S.field.realValue (stableResidualArgument x) : ℝ) := by
  have hmem : complexify (stableResidualArgument x) ∈ S.field.domain := by
    rw [← stableResidualArgument_complexify]
    exact hx
  have hfield : S.field.value (complexify (stableResidualArgument x)) =
      (S.field.realValue (stableResidualArgument x) : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using! S.field.real_values _ hmem
  unfold stableResidualForcing
  rw [stableResidualArgument_complexify, hfield]
  simp only [stableResidualShift, complexify, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one]

structure StableResidualField (S : StableSpec) (η : Space S.ordinaryDimension) where
  field : BoundedAnalyticField (2 + (S.ordinaryDimension + 1))
  value : field.value = stableResidualForcing S
  source_domain : field.domain ⊆ stableResidualDomain S
  radius : ℝ
  radius_positive : 0 < radius
  larger_room : ∀ (t z : ℂ) (ξ : ComplexSpace (S.ordinaryDimension + 1)),
    (∃ r ∈ Icc (0 : ℝ) 1, ‖t - (r : ℂ)‖ < radius) →
    ‖z‖ < radius → ‖ξ - complexify (stableResidualParameter η 0)‖ < radius →
    complexSlowArgument ξ t z ∈ field.domain

/-- A shifted residual family is chosen before any fast cut length. Its
ordinary parameters are the old field parameters and an independent time
shift. The bounded holomorphic field retains the exact forcing
`(1-δ) F(δ+(1-δ)t,z,η)` on one larger product room.
Source: 07-regular.tex:41–45,119–129; 10-terminal.tex:890–945,973–1029. -/
theorem stable_residual_field_exists (S : StableSpec) (η : Space S.ordinaryDimension)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    Nonempty (StableResidualField S η) := by
  have hbase (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      complexSlowArgument (complexify (stableResidualParameter η 0)) (t : ℂ) 0 ∈
        stableResidualDomain S := by
    change stableResidualArgument _ ∈ S.field.domain
    rw [stableResidualParameter_complexify, stableResidualArgument_slow]
    simp only [Complex.ofReal_zero, sub_zero, one_mul, zero_add]
    exact S.larger_room (t : ℂ) 0 (complexify η)
      ⟨t, ht, by simpa using S.timeSlack_positive⟩
      (by simpa using S.stateRadius_positive) (by rwa [norm_complexify_sub])
  obtain ⟨b, ρ, hb, hdomain, hρ, hroom⟩ := holomorphic_stable_room
    (stableResidualParameter η 0) (stableResidualDomain S) (stableResidualDomain_open S)
    (stableResidualForcing S) (stableResidualForcing_analytic S)
    (fun x hx => by rw [stableResidualForcing_real S x hx]; exact Complex.ofReal_im _)
    hbase
  exact ⟨⟨b, hb, hdomain, ρ, hρ, hroom⟩⟩

/-- The independent time shift is an ordinary parameter; the damping
clock is absent from the bounded forcing. -/
def StableResidualField.spec {S : StableSpec} {η : Space S.ordinaryDimension}
    (b : StableResidualField S η) : StableSpec where
  ordinaryDimension := S.ordinaryDimension + 1
  field := b.field
  stateRadius := b.radius
  stateRadius_positive := b.radius_positive
  parameterCenter := stableResidualParameter η 0
  parameterRadius := b.radius
  parameterRadius_positive := b.radius_positive
  timeSlack := b.radius
  timeSlack_positive := b.radius_positive
  larger_room := b.larger_room

end Hilbert16.RawPackets
