import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.CompactProfileRooms
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
/-! # Finite uniform complex rooms around compact real argument sets -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem compact_real_field_room_cover {N : ℕ} (E : BoundedAnalyticField N)
    {K : Set (Space N)} (hK : IsCompact K)
    (hKD : ∀ y ∈ K, complexify y ∈ E.domain) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ q : ℕ, ∃ center : Fin q → Space N,
      (∀ k, center k ∈ K ∧ Metric.ball (complexify (center k)) (2 * ρ) ⊆ E.domain) ∧
      ∀ y ∈ K, ∃ k, dist (complexify y) (complexify (center k)) < ρ / 2 := by
  classical
  have hC := hK.image (complexify_continuous N)
  have hCD : complexify '' K ⊆ E.domain := by
    rintro _ ⟨y, hy, rfl⟩
    exact hKD y hy
  obtain ⟨η, hη, hthick⟩ := hC.exists_thickening_subset_open E.domain_open hCD
  let ρ := η / 4
  have hρ : 0 < ρ := by positivity
  have hroom (y : K) : Metric.ball (complexify y.val) (2 * ρ) ⊆ E.domain := by
    intro z hz
    apply hthick
    apply Metric.mem_thickening_iff.mpr
    refine ⟨complexify y.val, ⟨y.val, y.property, rfl⟩, ?_⟩
    have hd : dist z (complexify y.val) < 2 * ρ := hz
    dsimp only [ρ] at hd
    linarith
  have hcover : complexify '' K ⊆ ⋃ y : K, Metric.ball (complexify y.val) (ρ / 2) := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos hρ)⟩
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover
    (fun y : K => Metric.ball (complexify y.val) (ρ / 2)) (fun _ => Metric.isOpen_ball) hcover
  let I := {y : K // y ∈ s}
  let e := Fintype.equivFin I
  refine ⟨ρ, hρ, Fintype.card I, fun k => (e.symm k).val.val,
    fun k => ⟨(e.symm k).val.property, hroom _⟩, ?_⟩
  intro y hy
  obtain ⟨v, hv⟩ := mem_iUnion.mp (hs ⟨y, hy, rfl⟩)
  obtain ⟨hvs, hyv⟩ := mem_iUnion.mp hv
  refine ⟨e ⟨v, hvs⟩, ?_⟩
  have heq := e.symm_apply_apply (⟨v, hvs⟩ : I)
  dsimp only
  rw [heq]
  exact hyv

#print axioms compact_real_field_room_cover

end Hilbert16.ScalarSubdivision
