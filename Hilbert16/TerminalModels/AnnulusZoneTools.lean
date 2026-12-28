import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnnulusMasterFamily
/-! # Composed analytic fields and center covers

A bounded analytic field composed with an analytic map that preserves real
points is a bounded analytic field. A compact set inside an open set has a
finite cover by balls whose eightfold enlargements stay in the open set.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint

/-- A bounded analytic field composed with an analytic real-preserving map. -/
def compMapField {m n : ℕ} (M : BoundedAnalyticField n)
    (L : ComplexSpace m → ComplexSpace n) (hL : ∀ y, AnalyticAt ℂ L y)
    (Lr : Space m → Space n) (hLr : ∀ x, L (complexify x) = complexify (Lr x)) :
    BoundedAnalyticField m where
  domain := L ⁻¹' M.domain
  domain_open := M.domain_open.preimage
    (continuous_iff_continuousAt.mpr fun y => (hL y).continuousAt)
  value := fun y => M.value (L y)
  analytic := fun y hy => (M.analytic _ hy).comp (hL y)
  bound := M.bound
  bound_positive := M.bound_positive
  bounded := fun y hy => M.bounded _ hy
  real_values := fun x hx => by
    have hx' : L (complexify x) ∈ M.domain := hx
    rw [hLr] at hx'
    show (M.value (L (complexify x))).im = 0
    rw [hLr]
    exact M.real_values _ hx'

theorem compMapField_realValue {m n : ℕ} (M : BoundedAnalyticField n)
    (L : ComplexSpace m → ComplexSpace n) (hL : ∀ y, AnalyticAt ℂ L y)
    (Lr : Space m → Space n) (hLr : ∀ x, L (complexify x) = complexify (Lr x)) (x : Space m) :
    (compMapField M L hL Lr hLr).realValue x = M.realValue (Lr x) := by
  show (M.value (L (complexify x))).re = _
  rw [hLr]; rfl

/-- A finite cover of a compact set by balls whose eightfold enlargements stay
in an open superset. -/
theorem exists_center_cover {n : ℕ} {S D : Set (ComplexSpace n)} (hS : IsCompact S)
    (hD : IsOpen D) (hSD : S ⊆ D) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ (m : ℕ) (c : Fin m → ComplexSpace n), (∀ i, c i ∈ S) ∧
      S ⊆ (⋃ i, ball (c i) ρ) ∧ ∀ i, ball (c i) (8 * ρ) ⊆ D := by
  classical
  obtain ⟨δ, hδ, hthick⟩ := hS.exists_cthickening_subset_open hD hSD
  have hρ : 0 < δ / 8 := by positivity
  obtain ⟨t, ht, hcov⟩ := hS.elim_nhds_subcover (fun β => ball β (δ / 8))
    (fun β _ => ball_mem_nhds β hρ)
  let c : Fin t.card → ComplexSpace n := fun i => (t.equivFin.symm i).1
  refine ⟨δ / 8, hρ, t.card, c, fun i => ht _ (t.equivFin.symm i).2, ?_, fun i => ?_⟩
  · intro β hβ
    obtain ⟨γ, hγ, hβγ⟩ := mem_iUnion₂.mp (hcov hβ)
    refine mem_iUnion.mpr ⟨t.equivFin ⟨γ, hγ⟩, ?_⟩
    simpa [c] using hβγ
  · have hci : c i ∈ S := ht _ (t.equivFin.symm i).2
    refine subset_trans ?_ hthick
    rw [show 8 * (δ / 8) = δ by ring]
    exact (ball_subset_thickening hci δ).trans (thickening_subset_cthickening δ _)

end Hilbert16.TerminalModels
