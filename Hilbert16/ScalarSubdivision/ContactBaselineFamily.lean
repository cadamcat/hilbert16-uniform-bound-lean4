import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ContactBaselineDomains
/-! # Compact contact families with separate pole-direction bounds -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube)

def contactBaselineFamily {n : ℕ} (q : ℕ) (S : Set (Space n)) (M : ℝ) :
    Set (Space (n + (q + q))) :=
  (fun z : Space n × Space (q + q) => Fin.append z.1 z.2) ''
    (S ×ˢ Icc (fun _ => -M) (fun _ => M))

theorem contactBaselineFamily_isCompact {n q : ℕ} {S : Set (Space n)}
    (hS : IsCompact S) (M : ℝ) : IsCompact (contactBaselineFamily q S M) := by
  exact (hS.prod isCompact_Icc).image
    (continuous_iff_continuousAt.mpr (fun z =>
      (appendPair_real_analytic n (q + q) z).continuousAt))

theorem mem_contactBaselineFamily_iff {n q : ℕ} {S : Set (Space n)} {M : ℝ}
    (B : Space (n + (q + q))) :
    B ∈ contactBaselineFamily q S M ↔
      (fun k => B (Fin.castAdd (q + q) k)) ∈ S ∧
        ∀ k, |B (Fin.natAdd n k)| ≤ M := by
  constructor
  · rintro ⟨⟨Y, D⟩, ⟨hY, hD⟩, rfl⟩
    simp only [Fin.append_left, Fin.append_right]
    exact ⟨hY, fun k => abs_le.mpr ⟨hD.1 k, hD.2 k⟩⟩
  · rintro ⟨hY, hD⟩
    refine ⟨((fun k => B (Fin.castAdd (q + q) k)), (fun k => B (Fin.natAdd n k))),
      ⟨hY, fun k => (abs_le.mp (hD k)).1, fun k => (abs_le.mp (hD k)).2⟩, ?_⟩
    ext k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      simp only [Fin.append_left, Fin.append_right]

/-- The preparation block stays in a compact subset of the actual unit
domain, while the two direction blocks have only a fixed size bound.
This family and its contact width precede every individual contact bin.
Source: 09-subdivision.tex:130–146,243–261. -/
theorem ComplexStrongUnits.exists_full_contact_baseline_family
    {n N : ℕ} {U : Fin N → Space n → ℝ} (E : ComplexStrongUnits U)
    (q : ℕ) (r : Fin (n + (q + q)) → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ S : Set (Space (n + (q + q))), IsCompact S ∧
      (∀ B ∈ S, complexify (fun k => B (Fin.castAdd (q + q) k)) ∈ E.domain) ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
        ∀ B : Space (n + (q + q)), ‖B‖ ≤ M → ∀ y : ℝ, 0 ≤ y → y < η →
          (fun k => B (Fin.castAdd (q + q) k) *
            Real.rpow (1 + y) (r (Fin.castAdd (q + q) k))) ∈ argumentCube n → B ∈ S := by
  obtain ⟨S, hS, hSD, η, hη, hηhalf, hb⟩ :=
    E.exists_contact_baseline_domain (fun k => r (Fin.castAdd (q + q) k)) hM
  refine ⟨contactBaselineFamily q S M, contactBaselineFamily_isCompact hS M,
    fun B hB => hSD _ ((mem_contactBaselineFamily_iff B).mp hB).1,
    η, hη, hηhalf, fun B hB y hy hyη hY => ?_⟩
  apply (mem_contactBaselineFamily_iff B).mpr
  refine ⟨hb _ ?_ y hy hyη hY, fun k => ?_⟩
  · exact (pi_norm_le_iff_of_nonneg hM).mpr (fun k =>
      (norm_le_pi_norm B (Fin.castAdd (q + q) k)).trans hB)
  · simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm B (Fin.natAdd n k)).trans hB

#print axioms contactBaselineFamily_isCompact
#print axioms mem_contactBaselineFamily_iff
#print axioms ComplexStrongUnits.exists_full_contact_baseline_family

end Hilbert16.ScalarSubdivision
