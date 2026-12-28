import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Group.Bounded
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Bounded holomorphic product rooms about a compact slow-time interval -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Metric

def complexSlowArgument {p : ℕ} (η : ComplexSpace p) (t v : ℂ) : ComplexSpace (1 + 1 + p) :=
  Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => v)) η

/-- An actual holomorphic forcing on a neighborhood of the full compact
zero-state interval has a single bounded complex product room. Its value is
retained exactly, rather than replaced by unrelated local extensions.
Source: 07-regular.tex:26–45; 10-terminal.tex:333–347. -/
theorem holomorphic_stable_room {p : ℕ} (center : Space p)
    (G : Set (ComplexSpace (1 + 1 + p))) (hG : IsOpen G)
    (f : ComplexSpace (1 + 1 + p) → ℂ) (hf : AnalyticOnNhd ℂ f G)
    (hreal : ∀ x : Space (1 + 1 + p), complexify x ∈ G → (f (complexify x)).im = 0)
    (hbase : ∀ s ∈ Icc (0 : ℝ) 1, complexSlowArgument (complexify center) (s : ℂ) 0 ∈ G) :
    ∃ (b : BoundedAnalyticField (1 + 1 + p)) (ρ : ℝ), b.value = f ∧ b.domain ⊆ G ∧ 0 < ρ ∧
      ∀ (t v : ℂ) (η : ComplexSpace p),
        (∃ s ∈ Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < ρ) →
        ‖v‖ < ρ → ‖η - complexify center‖ < ρ →
        complexSlowArgument η t v ∈ b.domain := by
  let e : ℝ → ComplexSpace (1 + 1 + p) := fun s =>
    complexSlowArgument (complexify center) (s : ℂ) 0
  have he : Continuous e := by
    apply continuous_pi
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · fin_cases i <;> dsimp [e, complexSlowArgument] <;> fun_prop
    · simpa only [e, complexSlowArgument, Fin.append_right] using
        (continuous_const : Continuous (fun _ : ℝ => complexify center i))
  let K := e '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image he
  have hKG : K ⊆ G := by
    rintro _ ⟨s, hs, rfl⟩
    exact hbase s hs
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (fun x hx => (hf x (hKG hx)).continuousAt.continuousWithinAt)
  let C := |B| + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  let U := G ∩ f ⁻¹' ball 0 C
  have hc : ContinuousOn f G := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hU : IsOpen U := hc.isOpen_inter_preimage hG isOpen_ball
  have hKU : K ⊆ U := by
    intro x hx
    refine ⟨hKG hx, ?_⟩
    change dist (f x) 0 < C
    rw [dist_zero_right]
    have hb := hB x hx
    have hab := le_abs_self B
    dsimp only [C]
    linarith only [hb, hab]
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_thickening_subset_open hU hKU
  let b : BoundedAnalyticField (1 + 1 + p) := {
    domain := U
    domain_open := hU
    value := f
    analytic := fun x hx => hf x hx.1
    bound := C
    bound_positive := hC
    bounded := fun x hx => (by simpa only [mem_preimage, mem_ball, dist_zero_right]
      using hx.2 : ‖f x‖ < C).le
    real_values := fun x hx => hreal x hx.1 }
  refine ⟨b, ρ, rfl, (fun _ hx => hx.1), hρ, ?_⟩
  intro t v η ht hv hη
  obtain ⟨s, hs, hts⟩ := ht
  apply hρU
  apply mem_thickening_iff.mpr
  refine ⟨e s, mem_image_of_mem e hs, ?_⟩
  rw [dist_eq_norm]
  have hmax : max ‖t - (s : ℂ)‖ (max ‖v‖ ‖η - complexify center‖) < ρ :=
    max_lt hts (max_lt hv hη)
  apply lt_of_le_of_lt ?_ hmax
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · fin_cases i
    · exact le_max_left _ _
    · change ‖v - 0‖ ≤ _
      rw [sub_zero]
      exact (le_max_left _ _).trans (le_max_right _ _)
  · simpa only [complexSlowArgument, e, Pi.sub_apply, Fin.append_right] using
      (norm_le_pi_norm (η - complexify center) i).trans
        ((le_max_right ‖v‖ _).trans (le_max_right ‖t - (s : ℂ)‖ _))

#print axioms holomorphic_stable_room

end Hilbert16.TerminalModels
