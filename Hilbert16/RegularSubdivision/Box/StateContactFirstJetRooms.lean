import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RegularSubdivision.Box.FirstJetTerminalRooms
import Hilbert16.RegularSubdivision.Box.StateTerminalRooms
import Hilbert16.RegularSubdivision.RegularRooms
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.PairedStateFirstJets
import Hilbert16.ScalarSubdivision.StateContactArguments
import Hilbert16.ScalarSubdivision.StateContactBaselineRooms
import Hilbert16.ScalarSubdivision.StateContactFields
import Hilbert16.ScalarSubdivision.StateFieldDerivatives
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Compact contact rooms retaining a first-jet margin -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- First-jet regularity is included in the admissible contact baseline
domain before thickening. The same finite nozero or simple-root rooms
then cover every sufficiently narrow contact bin.
Source: 09-subdivision.tex:138–146,384–401. -/
theorem exists_stateContactFirstJetRooms_reg {n : ℕ}
    (E : BoundedAnalyticField (n + 1)) (power : ℝ) (r : Fin n → ℝ)
    {S : Set (Space n × ℝ)} (hS : IsCompact S)
    (hSD : ∀ v ∈ S, complexify (Fin.append v.1 (fun _ : Fin 1 => v.2)) ∈ E.domain)
    {c : ℝ} (hc : 0 < c) (hmargin : ∀ v ∈ S, c ≤ pairedStateFirstJet E v)
    {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (Space n × ℝ), IsCompact K ∧
      ∃ G : BoundedAnalyticField (n + 1 + 1),
        G.value = stateContactLeadingFunction E power r ∧
        (∀ v ∈ K, complexify (stateContactArguments v.1 0 v.2) ∈ G.domain) ∧
        (∀ v ∈ K, c / 2 ≤ |stateFieldValue G v.1 0 v.2| +
          |stateFieldDerivative G ((v.1, 0), v.2)|) ∧
        ∃ count : ℕ, ∃ rooms : Fin count → StateTerminalRoom_reg G ε,
          ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ η ≤ ε ∧
            ∀ B : Space n, ‖B‖ ≤ M → ∀ s y : ℝ, 0 ≤ y → y < η →
              ((fun j => B j * Real.rpow (1 + y) (r j)), s) ∈ S →
              (B, s) ∈ K ∧ ∃ k, complexify (stateContactArguments B y s) ∈
                Metric.ball (rooms k).center (rooms k).radius := by
  let J : Space n × ℝ → Space (n + 1) := fun v => Fin.append v.1 (fun _ : Fin 1 => v.2)
  have hJ : Continuous J := by
    apply continuous_pi
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [J, Fin.append_left]
      exact (continuous_apply j).comp continuous_fst
    · simp only [J, Fin.append_right]
      exact continuous_snd
  let D := (fun v => complexify (J v)) ⁻¹' E.domain
  have hD : IsOpen D := E.domain_open.preimage ((complexify_continuous _).comp hJ)
  have hcont : ContinuousOn (pairedStateFirstJet E) D :=
    fun v hv => (pairedStateFirstJet_continuousAt E v hv).continuousWithinAt
  let O := D ∩ (pairedStateFirstJet E) ⁻¹' Ioi (c / 2)
  have hO : IsOpen O := hcont.isOpen_inter_preimage hD isOpen_Ioi
  have hSO : S ⊆ O := fun v hv => ⟨hSD v hv, (half_lt_self hc).trans_le (hmargin v hv)⟩
  obtain ⟨K, hK, hKO, η₀, hη₀, hη₀half, hbase⟩ :=
    compact_state_contact_baseline_room hS hO hSO r hM
  obtain ⟨G, hG, _, hKG⟩ := exists_stateContactLeadingField E power r hK
    (fun v hv => (hKO hv).1)
  have hjet (v : Space n × ℝ) (hv : v ∈ K) :
      c / 2 ≤ |stateFieldValue G v.1 0 v.2| + |stateFieldDerivative G ((v.1, 0), v.2)| := by
    rw [stateContactField_firstJet_zero E power r G hG]
    exact (hKO hv).2.le
  obtain ⟨δ, hδ, hδε, count, rooms, hrooms⟩ :=
    exists_compactStateTerminalRooms_of_firstJet_reg G hK hKG (half_pos hc) hjet hε
  refine ⟨K, hK, G, hG, hKG, hjet, count, rooms, min η₀ δ, lt_min hη₀ hδ,
    (min_le_left _ _).trans hη₀half, (min_le_right _ _).trans hδε, ?_⟩
  intro B hB s y hy hyη hactual
  have hBK := hbase B hB s y hy (hyη.trans_le (min_le_left _ _)) hactual
  have hX : ‖(fun _ : Fin 1 => y)‖ < δ := by
    apply (pi_norm_lt_iff hδ).mpr
    intro j
    simpa only [Real.norm_eq_abs, abs_of_nonneg hy] using hyη.trans_le (min_le_right η₀ δ)
  exact ⟨hBK, hrooms (B, s) hBK _ hX⟩

#print axioms exists_stateContactFirstJetRooms_reg

end Hilbert16.ScalarSubdivision
