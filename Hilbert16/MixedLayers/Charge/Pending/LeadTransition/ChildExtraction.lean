import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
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
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.RawChildren
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.TerminalExtraction
import Hilbert16.MixedLayers.Charge.Pending.TerminalCoefficient
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedRawFacts
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.InitialPlanUses
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.PrefixValueSmooth
import Hilbert16.Retest.FormalArray
/-! # Extraction identities for retained leading children -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Every retained leading child is its charge extraction. For a terminal child the identity
holds on the open plan room, where its coefficient agrees with the terminal value. -/
theorem child_raw_eq_extract (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions) (harray : array = X.array)
    (hj : t.band = mixedLeadNode A) (c : ℝ)
    (hc : c ∈ ((X.plan array R').truncation t ht).terms) (x : ComplexSpace (n + k))
    (hx : t.band.val + 1 ≠ m ∨ complexOrdinaryPart x ∈ X.planRoom array
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working) :
    X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x =
      (if hν : 0 ≤ mixedLeadCharge A (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) then
        (X.pres _ hν).extract (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) x
      else 0) := by
  classical
  let P0 := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest
  have htrunc : (X.plan array R').truncation t ht =
      sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree
        t.sign t.band t.prefixValues t.budget := rfl
  have hchild : c ∈ (X.jet array).tree.children t.sign t.band t.prefixValues := by
    rw [htrunc] at hc
    exact (((sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree
      t.sign t.band t.prefixValues t.budget).exact_terms c).mp hc).1
  have habs := not_absent_child (X.jet array).tree t.sign t.band t.prefixValues c hchild
  by_cases hterm : t.band.val + 1 = m
  · have hord : complexOrdinaryPart x ∈ X.planRoom array P0.working := by
      rcases hx with hne | hmem
      · exact False.elim (hne hterm)
      · exact hmem
    set lab : PacketLabel m := PacketLabel.child t.band t.prefixValues c
    have hlast : lab.1 = Fin.last m := by
      apply Fin.ext
      simp [lab, PacketLabel.child, hterm]
    have h0 : lab.1 ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      simp [lab, PacketLabel.child] at hv
    have hlabW : P0.working.RequestedMainLabel t.sign lab := by
      have ht0 : t ∈ P0.working.transitions := ht
      have hc0 : c ∈ (P0.truncation t ht0).terms := hc
      exact initialPlan_childRequested ((X.jet array).toCore X.nodes_pos) R' t ht0 c hc0
    have hcoeff := X.coefficient_eq_leafValue_of_requested array harray P0.working t.sign lab hlast hlabW hord
    have hleaf : (flagCoefficient (((X.jet array).tree.array t.sign).coeff
        (exponentOfCoordinates m (leafExponent lab hlast)))).value (complexOrdinaryPart x) =
        X.leafValue (leafExponent lab hlast) (complexOrdinaryPart x) := hcoeff.2
    change X.rawFun array t.sign lab x = _
    unfold MixedChargeChart.rawFun
    rw [if_neg h0, if_neg habs, dif_pos hlast, hleaf]
    let e : Space m := leafExponent lab hlast
    have hlead : (mixedLeadNode A).val < t.band.val + 1 := by
      have heq := congrArg Fin.val hj
      omega
    have hcharge : mixedLeadCharge A e =
        mixedLeadCharge A (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) := by
      unfold mixedLeadCharge
      rw [dif_pos (mixedLeadNode A).isLt, dif_pos hlead]
      rfl
    change X.leafValue e (complexOrdinaryPart x) = _
    simp only [MixedChargeChart.leafValue, hcharge]
    split_ifs with hν
    · have hordAppend : complexOrdinaryPart
          (Fin.append (complexOrdinaryPart x) (0 : ComplexSpace k)) = complexOrdinaryPart x := by
        funext i
        exact Fin.append_left _ _ i
      rw [extract_band_ordinary (X.pres _ hν) e _ x hordAppend]
      apply extract_reindex (X.pres _ hν) hterm le_rfl t.band.isLt
      funext i
      rw [cast_space_apply]
      rfl
    · rfl
  · have hfun := congrFun (rawFun_child X array t hj c habs hterm) x
    by_cases hν : 0 ≤ mixedLeadCharge A (Fin.snoc t.prefixValues c : Space (t.band.val + 1))
    · simpa only [dif_pos hν] using hfun
    · simpa only [dif_neg hν] using hfun

end Hilbert16.MixedLayers.ChargeLeadTransition
