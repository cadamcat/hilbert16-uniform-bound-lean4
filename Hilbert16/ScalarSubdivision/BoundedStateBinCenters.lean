import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.StateBins
/-! # Finite real state bins with bounded centers -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- The centers belong to the interval being covered, so a bound for the
original states also bounds every chosen constant center.
Source: 09-subdivision.tex:345–347. -/
theorem exists_bounded_real_bins (lo hi : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ center : Fin n → ℝ, (∀ k, center k ∈ Icc lo hi) ∧
      ∀ z ∈ Icc lo hi, ∃ k, |z - center k| < δ := by
  classical
  have hcover : Icc lo hi ⊆ ⋃ x : Icc lo hi, Metric.ball (x : ℝ) δ := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self hδ⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Icc lo hi => Metric.ball (x : ℝ) δ) (fun _ => Metric.isOpen_ball) hcover
  let I := {x : Icc lo hi // x ∈ s}
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, fun k => (e.symm k).val.val,
    fun k => (e.symm k).val.property, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := mem_iUnion.mp (hs hz)
  obtain ⟨hxs, hx⟩ := mem_iUnion.mp hx
  refine ⟨e ⟨x, hxs⟩, ?_⟩
  simpa only [e.symm_apply_apply, Metric.mem_ball, Real.dist_eq] using hx

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- These recentered bins cover every point of the old physical region,
and therefore also give a subdivision retaining its actual frontiers.
Source: 09-subdivision.tex:345–347. -/
def centeredStateBins (P : ScalarIdentityPiece A) {n : ℕ} (center : Fin n → ℝ)
    (δ : ℝ) (hcover : ∀ x ∈ P.region, ∃ k, |(P.coordinate x).2 - center k| < δ) :
    ScalarPieceSubdivision P where
  count := n
  piece k := centeredStateBinPiece P (center k) δ
  subset _ _ hx := hx.1
  dense p z hz := by
    obtain ⟨k, hk⟩ := hcover _ hz
    refine mem_iUnion.mpr ⟨k, subset_closure ⟨hz, ?_, ?_⟩⟩ <;>
      linarith [(abs_lt.mp hk).1, (abs_lt.mp hk).2]

theorem centeredStateBins_cover (P : ScalarIdentityPiece A) {n : ℕ} (center : Fin n → ℝ)
    (δ : ℝ) (hcover : ∀ x ∈ P.region, ∃ k, |(P.coordinate x).2 - center k| < δ)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    ∃ k, x ∈ ((centeredStateBins P center δ hcover).piece k).region := by
  obtain ⟨k, hk⟩ := hcover x hx
  refine ⟨k, hx, ?_, ?_⟩ <;> linarith [(abs_lt.mp hk).1, (abs_lt.mp hk).2]

#print axioms exists_bounded_real_bins
#print axioms centeredStateBins
#print axioms centeredStateBins_cover

end Hilbert16.ScalarSubdivision
