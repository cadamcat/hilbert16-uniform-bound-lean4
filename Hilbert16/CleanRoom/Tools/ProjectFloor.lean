import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
/-! # Numerical floor choices at a projected center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- On a sufficiently late tail a convergent nonzero transverse
coordinate itself supplies a positive numerical width. -/
theorem absolute_width_tail {w : ℕ → ℝ} (lim : Tendsto w atTop (𝓝 0))
    (nz : ∀ᶠ a in atTop, w a ≠ 0) :
    ∃ (s : ℕ → ℕ) (hs : StrictMono s) (θ : NumericalWidth),
      ∀ a, θ.value a = |w (s a)| := by
  have ab := lim.abs
  rw [abs_zero] at ab
  obtain ⟨N,hN⟩ := eventually_atTop.mp (nz.and (ab.eventually (gt_mem_nhds zero_lt_one)))
  let s (a : ℕ) := a + N
  have hs : StrictMono s := fun _ _ hab => Nat.add_lt_add_right hab _
  let θ : NumericalWidth :=
    { value := fun a => |w (s a)|
      positive := fun a => abs_pos.mpr (hN (s a) (Nat.le_add_left _ _)).1
      small := fun a => (hN (s a) (Nat.le_add_left _ _)).2.le
      tends_zero := ab.comp hs.tendsto_atTop }
  exact ⟨s,hs,θ,fun _ => rfl⟩

theorem floorChoice_reindex {mode : Mode} {s : ℕ → ℕ} {w : ℕ → ℝ} {θ : NumericalWidth}
    (h : floorChoice mode s w θ) (t : ℕ → ℕ) (ht : StrictMono t) :
    floorChoice mode (s ∘ t) (w ∘ t) (alongFloor θ t ht) := by
  rcases h with ⟨value, direct⟩ | ⟨⟨δ,eq,read⟩,small⟩
  · left
    refine ⟨fun a => value (t a),?_⟩
    rcases direct with exactMode | ⟨δ, hs, eq, vis⟩
    · exact Or.inl exactMode
    · exact Or.inr ⟨δ, hs.comp ht, eq, vis.reindex t ht⟩
  · exact Or.inr ⟨⟨δ,eq,congrArg (· ∘ t) read⟩, negligible_reindex small t ht⟩

theorem transverse_or_inherited {mode : Mode} {δ : NumericalWidth}
    (modeEq : mode = .visible δ ∨ mode = .coarse δ)
    {s : ℕ → ℕ} (hs : StrictMono s) {w : ℕ → ℝ} (lim : Tendsto w atTop (𝓝 0)) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (θ : NumericalWidth),
      floorChoice mode (s ∘ t) (w ∘ t) θ := by
  rcases floor_alternative (alongFloor δ s hs) w with small | ⟨t,ht,visible⟩
  · refine ⟨id,strictMono_id,alongFloor δ s hs,Or.inr ?_⟩
    exact ⟨⟨δ,modeEq,rfl⟩,small⟩
  · obtain ⟨v,hv,θ,read⟩ := absolute_width_tail (lim.comp ht.tendsto_atTop) visible.nonzero
    refine ⟨t ∘ v,ht.comp hv,θ,Or.inl ⟨read,Or.inr ⟨δ,hs.comp (ht.comp hv),modeEq,?_⟩⟩⟩
    exact visible.reindex v hv

/-- The selected indices are used simultaneously for the transverse
coordinate, the center field and the inherited numerical floor. -/
theorem choose_project_floor (mode : Mode) {s : ℕ → ℕ} (hs : StrictMono s)
    {w : ℕ → ℝ} (lim : Tendsto w atTop (𝓝 0)) (v : ℕ → ℝ)
    (nonzero : mode = .zeros → ∀ᶠ a in atTop, w a ≠ 0) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (θ : NumericalWidth),
      floorChoice mode (s ∘ t) (w ∘ t) θ ∧
        (Visible θ (v ∘ t) ∨ FloorNegligible θ (v ∘ t)) := by
  have first : ∃ (t : ℕ → ℕ) (ht : StrictMono t) (θ : NumericalWidth),
      floorChoice mode (s ∘ t) (w ∘ t) θ := by
    cases mode with
    | zeros =>
      obtain ⟨t,ht,θ,read⟩ := absolute_width_tail lim (nonzero rfl)
      exact ⟨t,ht,θ,Or.inl ⟨read,Or.inl rfl⟩⟩
    | visible δ => exact transverse_or_inherited (Or.inl rfl : Mode.visible δ = .visible δ ∨ Mode.visible δ = .coarse δ) hs lim
    | coarse δ => exact transverse_or_inherited (Or.inr rfl : Mode.coarse δ = .visible δ ∨ Mode.coarse δ = .coarse δ) hs lim
  obtain ⟨t,ht,θ,pick⟩ := first
  rcases floor_alternative θ (v ∘ t) with small | ⟨a,ha,seen⟩
  · exact ⟨t,ht,θ,pick,Or.inr small⟩
  · exact ⟨t ∘ a,ht.comp ha,alongFloor θ a ha,floorChoice_reindex pick a ha,Or.inl seen⟩

#print axioms choose_project_floor

end Hilbert16.CleanRoom.InductionCases
