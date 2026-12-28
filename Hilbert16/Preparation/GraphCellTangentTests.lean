import Hilbert16.Preparation.CellFibers
import Hilbert16.Preparation.DerivativeDefinabilityStatement
import Hilbert16.Preparation.GraphTangentTests
import Hilbert16.Preparation.ScalarCellTopology
import Hilbert16.Preparation.Statements
/-!
# Tangent tests on all fibers of analytic graph cells

A regular analytic arc has more than one image point. Consequently,
a scalar analytic base supporting a graph arc must be open, and the
global graph tangent test applies without an extra openness hypothesis.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology

/-- The image of a regular analytic arc cannot be a subsingleton. -/
theorem IsRegularAnalyticArc.not_subsingleton_image
    {I : Set ℝ} {γ : ℝ → Space 2} (hγ : IsRegularAnalyticArc I γ) :
    ¬ (γ '' I).Subsingleton := by
  rcases hγ with ⟨hIo, _hIc, ⟨t, ht⟩, _ha, _hinj, hne, _hdef⟩
  intro hsub
  have heq : γ =ᶠ[𝓝 t] (fun _ : ℝ => γ t) := by
    filter_upwards [hIo.mem_nhds ht] with s hs
    exact hsub ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  apply hne t ht
  exact heq.deriv_eq.trans (deriv_const t (γ t))

/-- One global definable test controls tangent signs on every fiber of an analytic graph cell. -/
theorem IsAnalyticCell.exists_graph_tangent_test_on_fibers
    {k : ℕ} {B : Set (Space (k + 1))} (hB : IsAnalyticCell B)
    (f : Space (k + 1) → ℝ) (hf : GloballySubanalyticOn B f)
    (ha : AnalyticOn ℝ f B) (hderiv : DefinableDirectionalDerivatives)
    (V : Space (k + 2) → Space 2)
    (hV : ∀ i, GloballySubanalyticOn univ (fun z => V z i)) :
    ∃ T : Space (k + 2) → ℝ, GloballySubanalyticOn univ T ∧
      ∀ (p : Space k) (I : Set ℝ) (γ : ℝ → Space 2),
        IsRegularAnalyticArc I γ →
        (∀ t ∈ I, Fin.snoc p (γ t 0) ∈ B ∧
          γ t 1 = f (Fin.snoc p (γ t 0))) →
        HasConstantSign (fun t => T (Fin.append p (γ t))) I →
        HasConstantSign (fun t =>
          V (Fin.append p (γ t)) 0 * deriv γ t 1 -
            V (Fin.append p (γ t)) 1 * deriv γ t 0) I := by
  obtain ⟨T, hT, hcontrol⟩ := hB.exists_graph_tangent_test f hf ha hderiv V hV
  refine ⟨T, hT, ?_⟩
  intro p I γ hγ hgraph htest
  have hmem (t : ℝ) (ht : t ∈ I) :
      (fun _ : Fin 1 => γ t 0) ∈ {y : Space 1 | Fin.append p y ∈ B} := by
    simpa only [mem_ofPred_eq, Fin.append_right_eq_snoc] using (hgraph t ht).1
  have hBo : IsOpen {y : Space 1 | Fin.append p y ∈ B} := by
    rcases IsAnalyticCell.fixedParameters (k := k) (n := 1) hB p with hempty | hcell
    · obtain ⟨t, ht⟩ := hγ.2.2.1
      have hbad := hmem t ht
      rw [hempty] at hbad
      exact hbad.elim
    · rcases hcell.isOpen_or_singleton with hopen | ⟨a, ha⟩
      · exact hopen
      · exfalso
        apply hγ.not_subsingleton_image
        have hfirst (t : ℝ) (ht : t ∈ I) : γ t 0 = a 0 := by
          have hm := hmem t ht
          rw [ha, mem_singleton_iff] at hm
          exact congrFun hm 0
        rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩
        have heq0 : γ s 0 = γ t 0 := (hfirst s hs).trans (hfirst t ht).symm
        have heq1 : γ s 1 = γ t 1 := by
          rw [(hgraph s hs).2, (hgraph t ht).2, heq0]
        ext j
        fin_cases j
        · exact heq0
        · exact heq1
  exact hcontrol p I γ hγ hBo hgraph htest

end Hilbert16.Preparation
