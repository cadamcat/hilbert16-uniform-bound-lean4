import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.ChildExtraction
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.RawChildren
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.RetainedCharge
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # The finite charge sum at the leading transition -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem chargePart_congr (X : MixedChargeChart G c₀ word A) {ν₁ ν₂ : ℝ}
    (h₁ : 0 ≤ ν₁) (h₂ : 0 ≤ ν₂) (hν : ν₁ = ν₂) (x : ComplexSpace (n + k)) :
    (X.pres ν₁ h₁).chargePart x = (X.pres ν₂ h₂).chargePart x := by
  subst hν
  rfl

/-- The leading transition equals the central function minus the low-charge sum wherever the
retained child extractions are defined. Only the support of the summand needs to be finite;
negative charges may form an infinite set and contribute zero. -/
theorem transition_eq_chargeSum (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions) (harray : array = X.array)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = mixedLeadNode A) (hpre : t.prefixValues = 0) (x : ComplexSpace (n + k))
    (hx : t.band.val + 1 ≠ m ∨ complexOrdinaryPart x ∈ X.planRoom array
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working)
    (hdom : ∀ c ∈ ((X.plan array R').truncation t ht).terms, ∀ ν (hν : 0 ≤ ν),
      ν = c / mixedLeadCoeff A → x ∈ (X.pres ν hν).extractDomain (t.band.val + 1)) :
    X.transitionFun array t ((X.plan array R').truncation t ht).terms x =
      mixedComplexJet X.passage C word (X.data.point x) -
        ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < (max 0 t.budget + 1) / mixedLeadCoeff A},
          (if hν : 0 ≤ ν then (X.pres ν hν).chargePart x else 0) := by
  classical
  let terms := ((X.plan array R').truncation t ht).terms
  have hA : 0 < mixedLeadCoeff A := mixedLeadCoeff_pos A
  have hA0 : mixedLeadCoeff A ≠ 0 := hA.ne'
  have hterms : ∀ c, c ∈ terms ↔
      c ∈ (X.jet array).tree.children t.sign t.band t.prefixValues ∧ c < max 0 t.budget + 1 := by
    intro c
    exact (sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree
      t.sign t.band t.prefixValues t.budget).exact_terms c
  have hcover := charge_retained X array R' t ht hj hpre
  have hterm : ∀ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales X.extension x t.band) *
      X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x =
        (if hν : 0 ≤ c / mixedLeadCoeff A then (X.pres (c / mixedLeadCoeff A) hν).chargePart x
          else 0) := by
    intro c hc
    have hrc := child_raw_eq_extract X array R' t ht harray hj c hc x hx
    have hcharge := charge_snoc_zero (A := A) t.band hj t.prefixValues hpre c
    rw [hrc]
    by_cases hν : 0 ≤ c / mixedLeadCoeff A
    · have hν' : 0 ≤ mixedLeadCharge A (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) := by
        rw [hcharge]
        exact hν
      rw [dif_pos hν', dif_pos hν]
      exact (child_band X t.band hj t.prefixValues hpre c hν' t.band.isLt x
        (hdom c hc _ hν' hcharge)).trans (chargePart_congr X hν' hν hcharge x)
    · have hν' : ¬ 0 ≤ mixedLeadCharge A (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) := by
        rw [hcharge]
        exact hν
      rw [dif_neg hν', dif_neg hν]
      simp
  have hsumT : ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales X.extension x t.band) *
      X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x =
        ∑ c ∈ terms, (if hν : 0 ≤ c / mixedLeadCoeff A then
          (X.pres (c / mixedLeadCoeff A) hν).chargePart x else 0) :=
    Finset.sum_congr rfl hterm
  have himage : ∑ c ∈ terms, (if hν : 0 ≤ c / mixedLeadCoeff A then
      (X.pres (c / mixedLeadCoeff A) hν).chargePart x else 0) =
      ∑ ν ∈ terms.image (fun c => c / mixedLeadCoeff A),
        (if hν : 0 ≤ ν then (X.pres ν hν).chargePart x else 0) := by
    rw [Finset.sum_image]
    intro c₁ _ c₂ _ h
    exact (div_left_inj' hA0).mp h
  have hfin : ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < (max 0 t.budget + 1) / mixedLeadCoeff A},
      (if hν : 0 ≤ ν then (X.pres ν hν).chargePart x else 0) =
      ∑ ν ∈ terms.image (fun c => c / mixedLeadCoeff A),
        (if hν : 0 ≤ ν then (X.pres ν hν).chargePart x else 0) := by
    apply finsum_mem_eq_sum_of_inter_support_eq
    ext ν
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Function.mem_support, Finset.mem_coe,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hmem, hlt⟩, hne⟩
      have hnn : 0 ≤ ν := by
        by_contra h
        exact hne (dif_neg h)
      refine ⟨⟨ν * mixedLeadCoeff A, hcover ν hnn hmem hlt, ?_⟩, hne⟩
      exact mul_div_cancel_right₀ ν hA0
    · rintro ⟨⟨c, hc, hcν⟩, hne⟩
      have hnn : 0 ≤ ν := by
        by_contra h
        exact hne (dif_neg h)
      have hmem : ν ∈ X.chargeSet := by
        by_contra hnot
        apply hne
        have hz : (X.pres ν hnn).chargePart x = 0 := by
          rw [FlagPresentation.chargePart, X.value_zero ν hnn hnot]
          rfl
        rw [dif_pos hnn, hz]
      have hlt : ν < (max 0 t.budget + 1) / mixedLeadCoeff A := by
        rw [← hcν]
        exact div_lt_div_of_pos_right ((hterms c).mp hc).2 hA
      exact ⟨⟨hmem, hlt⟩, hne⟩
  unfold MixedChargeChart.transitionFun
  change X.rawFun array t.sign ⟨t.band.castSucc, t.prefixValues⟩ x -
    (∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales X.extension x t.band) *
      X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x) = _
  rw [congrFun (rawFun_parent X array t hj hpres) x, hsumT, himage, hfin]

end Hilbert16.MixedLayers.ChargeLeadTransition
