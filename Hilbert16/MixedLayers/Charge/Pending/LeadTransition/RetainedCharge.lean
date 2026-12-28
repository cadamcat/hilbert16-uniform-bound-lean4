import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.PacketDesign.ProductTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Charges retained at the leading node
-/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Every charge below the cutoff supplies a retained child at the leading node. -/
theorem charge_retained (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions)
    (hj : t.band = mixedLeadNode A) (hpre : t.prefixValues = 0) :
    ∀ ν (hν : 0 ≤ ν), ν ∈ X.chargeSet → ν < (max 0 t.budget + 1) / mixedLeadCoeff A →
      ν * mixedLeadCoeff A ∈ ((X.plan array R').truncation t ht).terms := by
  intro ν hν hmem hlt
  have hA : 0 < mixedLeadCoeff A := mixedLeadCoeff_pos A
  have hcut : ν * mixedLeadCoeff A < max 0 t.budget + 1 := (lt_div_iff₀ hA).mp hlt
  have hchild : ν * mixedLeadCoeff A ∈
      ((X.jet array).toCore X.nodes_pos).tree.children t.sign t.band t.prefixValues := by
    change ν * mixedLeadCoeff A ∈
      PacketDesign.supportNext (Function.support ((array t.sign).coeff) ∪ X.monoid)
        t.band t.prefixValues
    rcases hν.eq_or_lt with hzero | hpos
    · subst hzero
      have hmonoid : exponentOfCoordinates m (0 : Space m) ∈ X.monoid := by
        rw [exponentOfCoordinates_zero]
        exact (AddSubmonoid.closure _).zero_mem
      refine ⟨0, Or.inr hmonoid, ?_, ?_⟩
      · rw [hpre]
        rfl
      · simp
    · obtain ⟨s, hs⟩ := X.charge_slot ν hmem hpos
      let e : Space m := (X.pres ν hν).exponent s
      have hmonoid : exponentOfCoordinates m e ∈ X.monoid := by
        apply AddSubmonoid.subset_closure
        exact ⟨ν, hmem, hν, s, rfl⟩
      refine ⟨e, Or.inr hmonoid, ?_, ?_⟩
      · funext q
        change e ⟨q.val, lt_trans q.isLt t.band.isLt⟩ = t.prefixValues q
        rw [hpre]
        apply X.exponent_before ν hν s
        apply Fin.lt_iff_val_lt_val.mpr
        have hb : t.band.val = (mixedLeadNode A).val := congrArg Fin.val hj
        have hq := q.isLt
        change q.val < (mixedLeadNode A).val
        omega
      · simpa only [e, hj] using hs
  have htrunc : ((X.plan array R').truncation t ht) =
      sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree
        t.sign t.band t.prefixValues t.budget := rfl
  have hex : ν * mixedLeadCoeff A ∈ ((X.plan array R').truncation t ht).terms ↔
      ν * mixedLeadCoeff A ∈ ((X.jet array).toCore X.nodes_pos).tree.children t.sign t.band
        t.prefixValues ∧ ν * mixedLeadCoeff A < max 0 t.budget + 1 := by
    rw [htrunc, PrefixTruncation.exact_terms]
    rfl
  exact hex.mpr ⟨hchild, hcut⟩

end Hilbert16.MixedLayers.ChargeLeadTransition
