import Mathlib.Topology.MetricSpace.Thickening
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
/-! # Finite uniform analytic rooms around a compact zero-profile slice -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- Compact ordinary arguments have finitely many real-centered balls
of one radius, with twice-radius complex balls still in the field domain.
The centers and radius precede every later profile tolerance.
Source: 09-subdivision.tex:138–146,243–261. -/
theorem compact_profile_room_cover {n r : ℕ} (E : BoundedAnalyticField (n + r))
    {S : Set (Space n)} (hS : IsCompact S)
    (hSD : ∀ y ∈ S, complexify (Fin.append y (0 : Space r)) ∈ E.domain) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ q : ℕ, ∃ center : Fin q → Space n,
      (∀ k, center k ∈ S ∧
        Metric.ball (complexify (Fin.append (center k) (0 : Space r))) (2 * ρ) ⊆ E.domain) ∧
      ∀ y ∈ S, ∃ k, dist (complexify (Fin.append y (0 : Space r)))
        (complexify (Fin.append (center k) (0 : Space r))) < ρ / 2 := by
  classical
  let J : Space n → ComplexSpace (n + r) := fun y => complexify (Fin.append y (0 : Space r))
  have happend : Continuous (fun y : Space n => Fin.append y (0 : Space r)) :=
    (continuous_iff_continuousAt.mpr (fun q =>
      (appendPair_real_analytic n r q).continuousAt)).comp (continuous_id.prodMk continuous_const)
  have hJ : Continuous J := (complexify_continuous _).comp happend
  have hC : IsCompact (J '' S) := hS.image hJ
  have hCD : J '' S ⊆ E.domain := by
    rintro _ ⟨y, hy, rfl⟩
    exact hSD y hy
  obtain ⟨η, hη, hthick⟩ := hC.exists_thickening_subset_open E.domain_open hCD
  let ρ : ℝ := η / 4
  have hρ : 0 < ρ := div_pos hη (by norm_num)
  have hroom (y : S) : Metric.ball (J y.val) (2 * ρ) ⊆ E.domain := by
    intro z hz
    apply hthick
    apply Metric.mem_thickening_iff.mpr
    refine ⟨J y.val, ⟨y.val, y.property, rfl⟩, ?_⟩
    have hd : dist z (J y.val) < 2 * ρ := hz
    dsimp [ρ] at hd
    linarith
  have hcover : J '' S ⊆ ⋃ y : S, Metric.ball (J y.val) (ρ / 2) := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos hρ)⟩
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover
    (fun y : S => Metric.ball (J y.val) (ρ / 2)) (fun _ => Metric.isOpen_ball) hcover
  let I := {y : S // y ∈ s}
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

#print axioms compact_profile_room_cover

end Hilbert16.ScalarSubdivision
