import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.ProductGrowth
import Hilbert16.OwningSymbols.Pending.ProductOccurrences
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.Retest.JetProduct
/-! # Products on the safe column of the selected family

Source: 03-separation.tex:149–172 and 04-calculus.tex:46–77,245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest
open private product_jet_log_le rootPair_mem_prodFiber derivativePartitions_sublist absorb_scale
  one_le_belowSide_scale from Hilbert16.OwningSymbols.Pending.ProductGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {W R : PacketRequest m n k b} {C : PacketCore Tag F n b} {T : PacketTest F n b W}
  {E : PacketEvaluation C T} {p : Fin m} {π π' : Space p.val} {V₁ V₂ : PacketAtlas Tag F n b}

/-- One logarithm comparison for each band absorbs the finite multiplicity
in a product. Source: 03-separation.tex:91–112 and 04-calculus.tex:245–268. -/
def productColumnThreshold {ι : Type} (A : ControlledPacketTests F b W ι) : RateThreshold m :=
  ⟨(List.finRange m).map fun j => (RateExpression.logarithm j, 720 * A.commonBound + 1)⟩

/-- The family already uses every one of these comparisons.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77. -/
theorem productColumnThreshold_expressions {ι : Type} (A : ControlledPacketTests F b W ι)
    (e) (he : e ∈ (productColumnThreshold A).comparisons) :
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
  obtain ⟨t, ht, eq⟩ := A.logarithm_comparisons j
  exact ⟨t, ht, eq.symm⟩

/-- On the ready band, the current scale absorbs a fixed sum of logarithms.
Source: 03-separation.tex:91–112 and 04-calculus.tex:245–268. -/
theorem productColumnThreshold_scale {ι : Type} (A : ControlledPacketTests F b W ι)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room sign j).belowSide)
    (hr : (productColumnThreshold A).Ready (A.test i).path z.re) :
    1 ≤ (((A.test i).geometry.determination sign j).scale j z).re := by
  have he : (RateExpression.logarithm j, 720 * A.commonBound + 1) ∈
      (productColumnThreshold A).comparisons :=
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  exact one_le_belowSide_scale _ hz (A.geometry_bound i) (hr _ he)

set_option maxHeartbeats 800000 in
/-- Each positional split uses two subwords at the same occurrence.
Both factors are therefore controlled at the very same column and on
its exceptional entering collar.
Source: 03-separation.tex:91–112,149–172 and 04-calculus.tex:95–109,245–313. -/
theorem productColumnBound (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    (L₁ : TailEvalOn (tailRequested p π (factorRequest V₁ V₂ true R)) V₁ E)
    (L₂ : TailEvalOn (tailRequested p π' (factorRequest V₁ V₂ false R)) V₂ E)
    (Lp : TailEvalOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) E)
    (spec : ProductEvalSpec hN₁ hN₂ L₁ L₂ Lp) {H H₁ H₂ : RateThreshold m} {K₁ K₂ u : ℝ}
    (left : TailColumnBound L₁ H₁ K₁ u) (right : TailColumnBound L₂ H₂ K₂ u)
    (r₁ : ∀ t, H.Ready T.path t → H₁.Ready T.path t)
    (r₂ : ∀ t, H.Ready T.path t → H₂.Ready T.path t)
    (scale : ∀ sign j z, z ∈ (T.geometry.room sign j).belowSide → H.Ready T.path z.re →
      1 ≤ ((T.geometry.determination sign j).scale j z).re)
    (dom : ∀ sign α (z : ℂ),
      (T.workingAnchor - R.backstep ≤ z.re ∧ H.Ready T.path z.re) →
      T.MainDemandAt (tailRequested p (π + π') R) sign α z → z ∈ Lp.domain sign α) :
    TailColumnBound Lp H
      (|K₁| + |K₂| + prodGrowthExtra V₁ V₂ (tailRequested p (π + π') R)) u := by
  classical
  intro sign j α word hw z hz point
  let S := tailRequested p (π + π') R
  let Y := ((T.geometry.determination sign j).scale j z).re
  have hY : 1 ≤ Y := scale sign j z (T.ownerRegion_onTail_subset Lp.room sign j .band hz.1.1) hz.1.2.2
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  have used : T.MainDemandAt S sign ⟨j.castSucc, α⟩ z :=
    PacketTest.mainDemandAt_mono (T.ownerRegion_onTail_subset Lp.room) hz.2
  have hdom := dom sign _ z hz.1.2 used
  have pair (q : Space j.val × Space j.val) (hq : q ∈ prodFiber V₁ V₂ sign j.castSucc α)
      (s : List (ComplexDerivativeSlot (n+k)) × List (ComplexDerivativeSlot (n+k)))
      (hs : s ∈ derivativePartitions word) :
      logPlusNorm ((L₁.raw sign ⟨j.castSucc, q.1⟩).jet s.1 z) ≤ |K₁| * Y ∧
      logPlusNorm ((L₂.raw sign ⟨j.castSucc, q.2⟩).jet s.2 z) ≤ |K₂| * Y := by
    have parts := derivativePartitions_sublist word hs
    exact ⟨(left sign j q.1 s.1 (S.derivatives_sublist word hw _ parts.1) z
        ⟨⟨hz.1.1, hz.1.2.1, r₁ _ hz.1.2.2⟩, product_factor_demand hN₁ hN₂ true hq hz.2⟩ point).trans
        (mul_le_mul_of_nonneg_right (le_abs_self K₁) hY0),
      (right sign j q.2 s.2 (S.derivatives_sublist word hw _ parts.2) z
        ⟨⟨hz.1.1, hz.1.2.1, r₂ _ hz.1.2.2⟩, product_factor_demand hN₁ hN₂ false hq hz.2⟩ point).trans
        (mul_le_mul_of_nonneg_right (le_abs_self K₂) hY0)⟩
  have root (heq : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, π + π'⟩) :
      ∀ s ∈ derivativePartitions word,
      logPlusNorm ((L₁.raw sign ⟨p.castSucc, π⟩).jet s.1 z) ≤ |K₁| * Y ∧
      logPlusNorm ((L₂.raw sign ⟨p.castSucc, π'⟩).jet s.2 z) ≤ |K₂| * Y := by
    obtain ⟨hfst, hsnd⟩ := Sigma.ext_iff.mp heq
    have hj : j = p := Fin.castSucc_inj.mp hfst
    subst j
    have ha : α = π + π' := eq_of_heq hsnd
    subst α
    exact pair (π, π') (rootPair_mem_prodFiber hN₁ hN₂ sign)
  have size := product_jet_log_le hN₁ hN₂ L₁ L₂ Lp spec S sign j α
    (mem_tailGrowthLabels used.requestedMainLabel) word hw hdom
    (mul_nonneg (abs_nonneg K₁) hY0) (mul_nonneg (abs_nonneg K₂) hY0)
    root (fun _ q => pair q.val q.property)
  have extra : 0 ≤ prodGrowthExtra V₁ V₂ S := by
    unfold prodGrowthExtra
    exact add_nonneg (add_nonneg
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one
  apply absorb_scale (abs_nonneg K₁) (abs_nonneg K₂) extra hY
  exact size.trans_eq (by ring)

end Hilbert16.OwningSymbols
