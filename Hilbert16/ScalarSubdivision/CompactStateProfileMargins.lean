import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.CompactRationalNozeroFields
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Nozero margins on compact ordinary-state families -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- A compact family of paired ordinary and state arguments retains its
nozero margin under uniformly small profiles. Source: 09-subdivision.tex:384–401. -/
theorem compact_state_profile_nozero_margin {n r : ℕ}
    (E : BoundedAnalyticField (n + r + 1))
    {K : Set (Space n × ℝ)} (hK : IsCompact K)
    (hKD : ∀ q ∈ K, complexify (stateProfileArguments q.1 (0 : Space r) q.2) ∈ E.domain)
    {c : ℝ} (hc : 0 < c) (hmargin : ∀ q ∈ K, c ≤ |stateFieldValue E q.1 0 q.2|) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ K, ∀ X : Space r, ‖X‖ < δ →
      complexify (stateProfileArguments q.1 X q.2) ∈ E.domain ∧
        c / 2 < |stateFieldValue E q.1 X q.2| := by
  let arguments : (Space n × ℝ) × Space r → Space (n + r + 1) :=
    fun q => stateProfileArguments q.1.1 q.2 q.1.2
  have hargs : Continuous arguments := (stateProfileArguments_continuous n r).comp
    ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)
  let W := {q : (Space n × ℝ) × Space r | complexify (arguments q) ∈ E.domain}
  have hW : IsOpen W := E.domain_open.preimage ((complexify_continuous _).comp hargs)
  let F : (Space n × ℝ) × Space r → ℝ := fun q => stateFieldValue E q.1.1 q.2 q.1.2
  have hF : ContinuousOn F W := by
    intro q hq
    exact ((boundedField_realValue_analytic E _ hq).continuousAt.comp
      (f := arguments) hargs.continuousAt).continuousWithinAt
  have hslice : K ×ˢ ({0} : Set (Space r)) ⊆ W ∩ (fun q => |F q|) ⁻¹' Ioi (c / 2) := by
    rintro ⟨q, X⟩ ⟨hq, hX⟩
    have hzero : X = 0 := mem_singleton_iff.mp hX
    subst X
    exact ⟨hKD q hq, (half_lt_self hc).trans_le (hmargin q hq)⟩
  have hopen : IsOpen (W ∩ (fun q => |F q|) ⁻¹' Ioi (c / 2)) :=
    hF.abs.isOpen_inter_preimage hW isOpen_Ioi
  obtain ⟨U, V, _, hV, hKU, h0V, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hopen hslice
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV 0 (h0V (mem_singleton 0))
  refine ⟨δ, hδ, fun q hq X hX => ?_⟩
  have hXV : X ∈ V := hball (by simpa only [Metric.mem_ball, dist_zero_right] using hX)
  exact hUV (show (q, X) ∈ U ×ˢ V from ⟨hKU hq, hXV⟩)

/-- Nonvanishing on the compact paired baseline supplies the positive
margin before the profile tolerance is chosen. Source: 09-subdivision.tex:384–401. -/
theorem compact_state_profile_nonvanishing {n r : ℕ}
    (E : BoundedAnalyticField (n + r + 1))
    {K : Set (Space n × ℝ)} (hK : IsCompact K)
    (hKD : ∀ q ∈ K, complexify (stateProfileArguments q.1 (0 : Space r) q.2) ∈ E.domain)
    (hnonzero : ∀ q ∈ K, stateFieldValue E q.1 0 q.2 ≠ 0) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ q ∈ K, ∀ X : Space r, ‖X‖ < δ →
      complexify (stateProfileArguments q.1 X q.2) ∈ E.domain ∧
        c < |stateFieldValue E q.1 X q.2| := by
  let J : Space n × ℝ → Space (n + r + 1) :=
    fun q => stateProfileArguments q.1 (0 : Space r) q.2
  obtain ⟨c, hc, hmargin⟩ := compact_real_field_nozero_margin E
    (hK.image (zeroStateProfileArguments_continuous n r)) (by
      rintro _ ⟨q, hq, rfl⟩
      exact hKD q hq) (by
      rintro _ ⟨q, hq, rfl⟩ hz
      apply hnonzero q hq
      change (E.value (complexify (J q))).re = 0
      rw [hz]
      rfl)
  have hm : ∀ q ∈ K, c ≤ |stateFieldValue E q.1 0 q.2| :=
    fun q hq => hmargin _ ⟨q, hq, rfl⟩
  obtain ⟨δ, hδ, hbound⟩ := compact_state_profile_nozero_margin E hK hKD hc hm
  exact ⟨c / 2, δ, half_pos hc, hδ, hbound⟩

#print axioms compact_state_profile_nozero_margin
#print axioms compact_state_profile_nonvanishing

end Hilbert16.ScalarSubdivision
