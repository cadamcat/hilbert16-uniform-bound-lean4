import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteVisibleCenterScales
import Hilbert16.CleanRoom.Recursion
/-! # The selected numerical floor at the prepared derivative center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Hilbert16.Blueprint.Elimination
open scoped Topology

/-- On a strict reference clock the center floor is either the visible
transverse magnitude, or the inherited floor when the transverse value
is negligible. These are choices of numerical samples.
Source: `05-elimination.tex:593–605,737–748`. -/
theorem prepared_center_floor_choice (δ : NumericalWidth) (w : ℕ → ℝ)
    (decay : Tendsto w atTop (𝓝 0)) :
    ∃ (s : ℕ → ℕ) (strict : StrictMono s) (θ : NumericalWidth),
      ((∀ a, θ.value a = |w (s a)|) ∧
        Visible ⟨δ.value ∘ s, fun a => δ.positive (s a), fun a => δ.small (s a),
          δ.tends_zero.comp strict.tendsto_atTop⟩ (w ∘ s)) ∨
      (θ.value = δ.value ∘ s ∧ PreparedNumericallyNegligible θ (w ∘ s)) := by
  rcases prepared_visible_or_negligible δ w with ⟨s, strict, K, hK, bound⟩ | negligible
  · have absDecay : Tendsto (fun a => |w (s a)|) atTop (𝓝 0) := by
      simpa only [abs_zero, Function.comp_apply] using (decay.comp strict.tendsto_atTop).abs
    obtain ⟨N, near⟩ := eventually_atTop.mp (absDecay.eventually (gt_mem_nhds one_pos))
    let t (a : ℕ) := a + N
    let clock := s ∘ t
    have clockStrict : StrictMono clock := strict.comp fun _ _ hab => Nat.add_lt_add_right hab _
    let θ : NumericalWidth := ⟨fun a => |w (clock a)|,
      fun a => (pow_pos (δ.positive (clock a)) K).trans_le (bound (t a)),
      fun a => (near (t a) (Nat.le_add_left _ _)).le,
      absDecay.comp (show StrictMono t from fun _ _ hab => Nat.add_lt_add_right hab _).tendsto_atTop⟩
    exact ⟨clock, clockStrict, θ, Or.inl ⟨fun _ => rfl, K, hK, Eventually.of_forall fun a => bound (t a)⟩⟩
  · exact ⟨id, strictMono_id, δ, Or.inr ⟨rfl, negligible⟩⟩

/-- The selected even-sum samples either enter the smaller visible call
or enter the smaller deferred-floor call. The same strict clock carries
the entire selected numerical floor.
Source: `05-elimination.tex:737–759,836–852,870–876`. -/
theorem prepared_selected_center_floor_modes (θ : NumericalWidth) (H : ℕ → ℝ) :
    ∃ (s : ℕ → ℕ) (strict : StrictMono s),
      let floor : NumericalWidth := ⟨θ.value ∘ s, fun a => θ.positive (s a), fun a => θ.small (s a),
        θ.tends_zero.comp strict.tendsto_atTop⟩
      Visible floor (H ∘ s) ∨ PreparedNumericallyNegligible floor (H ∘ s) := by
  rcases prepared_visible_or_negligible θ H with ⟨s, strict, K, hK, bound⟩ | negligible
  · exact ⟨s, strict, Or.inl ⟨K, hK, Eventually.of_forall bound⟩⟩
  · exact ⟨id, strictMono_id, Or.inr negligible⟩

#print axioms prepared_center_floor_choice
#print axioms prepared_selected_center_floor_modes

end Hilbert16.CleanRoom.Route
