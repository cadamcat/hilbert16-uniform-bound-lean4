import Mathlib.Topology.MetricSpace.Thickening
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RegularSubdivision.Box.CompactStateTerminalRooms
import Hilbert16.RegularSubdivision.Box.StateTerminalRooms
import Hilbert16.RegularSubdivision.RegularRooms
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.StateFieldDerivatives
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Finite mixed terminal rooms over compact first-jet baselines -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- A positive first-jet sum permits a nonvanishing room or a regular
root room without a global derivative lower bound.
Source: 09-subdivision.tex:365–401. -/
theorem exists_stateTerminalRoom_of_firstJet_reg {n r : ℕ}
    (E : BoundedAnalyticField (n + r + 1)) (q : Space n × ℝ)
    (hD : complexify (stateProfileArguments q.1 (0 : Space r) q.2) ∈ E.domain)
    {c : ℝ} (hc : 0 < c)
    (hm : c ≤ |stateFieldValue E q.1 0 q.2| + |stateFieldDerivative E ((q.1, 0), q.2)|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : StateTerminalRoom_reg E ε,
      R.center = complexify (stateProfileArguments q.1 (0 : Space r) q.2) := by
  by_cases hz : stateFieldValue E q.1 0 q.2 = 0
  · rw [hz, abs_zero, zero_add] at hm
    exact exists_stateTerminalRoom_reg E q hD hc hm hε
  · exact exists_stateNozeroRoom_reg E q hD hz hε

/-- Finitely many nonvanishing or simple-root rooms cover every small
profile perturbation of a compact first-jet baseline. The rooms
are fixed before the uniform profile tolerance.
Source: 09-subdivision.tex:365–401. -/
theorem exists_compactStateTerminalRooms_of_firstJet_reg {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    {K : Set (Space n × ℝ)} (hK : IsCompact K)
    (hKD : ∀ q ∈ K, complexify (stateProfileArguments q.1 (0 : Space r) q.2) ∈ E.domain)
    {c : ℝ} (hc : 0 < c)
    (hmargin : ∀ q ∈ K, c ≤ |stateFieldValue E q.1 0 q.2| +
      |stateFieldDerivative E ((q.1, 0), q.2)|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ count : ℕ,
      ∃ rooms : Fin count → StateTerminalRoom_reg E ε,
        ∀ q ∈ K, ∀ X : Space r, ‖X‖ < δ →
          ∃ k, complexify (stateProfileArguments q.1 X q.2) ∈
            Metric.ball (rooms k).center (rooms k).radius := by
  classical
  choose R hR using (fun q : K => exists_stateTerminalRoom_of_firstJet_reg E q.val (hKD q.val q.property)
    hc (hmargin q.val q.property) hε)
  let C := (fun q : Space n × ℝ => complexify (stateProfileArguments q.1 (0 : Space r) q.2)) '' K
  have hC : IsCompact C := hK.image ((complexify_continuous _).comp
    (zeroStateProfileArguments_continuous n r))
  have hcover : C ⊆ ⋃ q : K, Metric.ball (R q).center (R q).radius := by
    rintro _ ⟨q, hq, rfl⟩
    apply mem_iUnion.mpr
    refine ⟨⟨q, hq⟩, ?_⟩
    rw [hR ⟨q, hq⟩]
    exact Metric.mem_ball_self (R ⟨q, hq⟩).radius_positive
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover
    (fun q : K => Metric.ball (R q).center (R q).radius) (fun _ => Metric.isOpen_ball) hcover
  let I := {q : K // q ∈ s}
  let e := Fintype.equivFin I
  let rooms : Fin (Fintype.card I) → StateTerminalRoom_reg E ε := fun k => R (e.symm k).val
  let U := ⋃ k, Metric.ball (rooms k).center (rooms k).radius
  have hUC : C ⊆ U := by
    intro z hz
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hs hz)
    obtain ⟨hqs, hzq⟩ := mem_iUnion.mp hq
    apply mem_iUnion.mpr
    refine ⟨e ⟨q, hqs⟩, ?_⟩
    change z ∈ Metric.ball (R (e.symm (e ⟨q, hqs⟩)).val).center
      (R (e.symm (e ⟨q, hqs⟩)).val).radius
    simpa only [e.symm_apply_apply] using hzq
  obtain ⟨ζ, hζ, hsub⟩ := hC.exists_thickening_subset_open
    (isOpen_iUnion fun _ => Metric.isOpen_ball) hUC
  refine ⟨min ζ ε, lt_min hζ hε, min_le_right _ _, Fintype.card I, rooms, ?_⟩
  intro q hq X hX
  have hball : complexify (stateProfileArguments q.1 X q.2) ∈
      Metric.ball (complexify (stateProfileArguments q.1 (0 : Space r) q.2)) ζ :=
    (stateProfileArguments_profile_distance q.1 X q.2).trans_lt
      (hX.trans_le (min_le_left _ _))
  exact mem_iUnion.mp (hsub (Metric.mem_thickening_iff.mpr
    ⟨complexify (stateProfileArguments q.1 (0 : Space r) q.2), ⟨q, hq, rfl⟩, hball⟩))

#print axioms exists_stateTerminalRoom_of_firstJet_reg
#print axioms exists_compactStateTerminalRooms_of_firstJet_reg

end Hilbert16.ScalarSubdivision
