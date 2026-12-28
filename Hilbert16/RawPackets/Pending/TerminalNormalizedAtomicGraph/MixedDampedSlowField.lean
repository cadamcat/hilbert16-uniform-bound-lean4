import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowHolomorphic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.HolomorphicStableRoom
import Hilbert16.TerminalModels.StableRealField
/-! # A stable forcing room about the actual bounded mixed length -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

structure MixedDampedSlowField (S : MixedSpec) (center : Space (mixedDampedParameterCount S)) where
  field : BoundedAnalyticField (2 + mixedDampedParameterCount S)
  value : field.value = mixedDampedSlowForcing S
  source_domain : field.domain ⊆ mixedDampedSlowDomain S
  radius : ℝ
  radius_positive : 0 < radius
  larger_room : ∀ (t z : ℂ) (η : ComplexSpace (mixedDampedParameterCount S)),
    (∃ s ∈ Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < radius) →
    ‖z‖ < radius → ‖η - complexify center‖ < radius → complexSlowArgument η t z ∈ field.domain

def MixedDampedSlowField.spec {S : MixedSpec} {center : Space (mixedDampedParameterCount S)}
    (b : MixedDampedSlowField S center) : StableSpec where
  ordinaryDimension := mixedDampedParameterCount S
  field := b.field
  stateRadius := b.radius
  stateRadius_positive := b.radius_positive
  parameterCenter := center
  parameterRadius := b.radius
  parameterRadius_positive := b.radius_positive
  timeSlack := b.radius
  timeSlack_positive := b.radius_positive
  larger_room := b.larger_room

theorem MixedDampedSlowField.realValue {S : MixedSpec} {center : Space (mixedDampedParameterCount S)}
    (b : MixedDampedSlowField S center) (x : Space (2 + mixedDampedParameterCount S))
    (hx : complexify x ∈ b.field.domain) :
    b.field.realValue x = mixedDampedLength S x * S.field.realValue (mixedDampedSourceArgument Real.exp S x) := by
  change (b.field.value (complexify x)).re = _
  rw [b.value, mixedDampedSlowForcing_real S x (b.source_domain hx), Complex.ofReal_re]

/-- Every actual nonzero limiting amplitude is retained in the slow
tuple. At a finite nonnegative length, its whole compact time interval
lies in the original larger field box, before a fast cut is selected.
Source: 08-mixed.tex:3–39; 10-terminal.tex:973–1029,1085–1105. -/
theorem mixed_damped_slow_field_exists (S : MixedSpec) (hdamp : S.damped = true)
    (L : ℝ) (hL : 0 ≤ L) (e : Space S.left.count) (d : Space S.right.count) (η : Space S.ordinaryDimension)
    (he : ‖e‖ < S.profileRadius) (hd : ‖d‖ < S.profileRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    Nonempty (MixedDampedSlowField S (mixedDampedParameter S L e d η)) := by
  have hleft (j : Fin S.left.count) : 0 ≤ (S.left.intercept j : ℝ) * L + (S.left.slope j : ℝ) * 0 := by
    have hi : (0 : ℝ) < (S.left.intercept j : ℝ) := by exact_mod_cast ((S.damped_rates hdamp).1 j).2.1
    simpa only [mul_zero, add_zero] using mul_nonneg hi.le hL
  have hright (j : Fin S.right.count) : 0 ≤ (S.right.intercept j : ℝ) * L + (S.right.slope j : ℝ) * 0 := by
    have hi : (0 : ℝ) < (S.right.intercept j : ℝ) := by exact_mod_cast ((S.damped_rates hdamp).2 j).2.1
    simpa only [mul_zero, add_zero] using mul_nonneg hi.le hL
  have hprofiles (R : MixedRateList) (s : ℝ) (v : Space R.count) :
      (fun j => v j * Real.exp (-(R.intercept j : ℝ) * L * s)) = mixedFiniteProfiles R L 0 s v := by
    funext j
    simp [mixedFiniteProfiles, neg_mul]
  have hbase (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      complexSlowArgument (complexify (mixedDampedParameter S L e d η)) (t : ℂ) 0 ∈ mixedDampedSlowDomain S := by
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl, complexSlowArgument_real]
    change mixedDampedSourceArgument Complex.exp S (complexify (stableSlowArgument (mixedDampedParameter S L e d η) t 0)) ∈ S.field.domain
    rw [mixedDampedSourceArgument_complexify]
    change complexify (mixedDampedSourceArgument Real.exp S (Fin.append ![t, 0] (mixedDampedParameter S L e d η))) ∈ S.field.domain
    rw [mixedDampedSourceArgument_slow, Hilbert16.TerminalAnnuli.complexify_append,
      Hilbert16.TerminalAnnuli.complexify_append, Hilbert16.TerminalAnnuli.complexify_append]
    apply S.larger_room
    · rw [Hilbert16.TerminalModels.norm_complexify]
      rw [hprofiles]
      exact (mixedFiniteProfiles_norm_le S.left L 0 t e hleft ht.1).trans_lt he
    · rw [Hilbert16.TerminalModels.norm_complexify]
      rw [hprofiles]
      exact (mixedFiniteProfiles_norm_le S.right L 0 (1 - t) d hright (sub_nonneg.mpr ht.2)).trans_lt hd
    · rw [S.damped_center hdamp]
      have hzero : (⟨0, 0⟩ : ℂ) - ((0 : ℝ) : ℂ) = 0 := by
        apply Complex.ext <;> norm_num
      rw [hzero, norm_zero]
      exact S.stateRadius_positive
    · rwa [Hilbert16.TerminalModels.norm_complexify_sub]
  obtain ⟨b, ρ, hb, hsource, hρ, hroom⟩ := holomorphic_stable_room
    (mixedDampedParameter S L e d η) (mixedDampedSlowDomain S) (mixedDampedSlowDomain_open S)
    (mixedDampedSlowForcing S) (mixedDampedSlowForcing_analytic S)
    (fun x hx => by rw [mixedDampedSlowForcing_real S x hx]; exact Complex.ofReal_im _) hbase
  exact ⟨⟨b, hb, hsource, ρ, hρ, hroom⟩⟩

end Hilbert16.RawPackets
