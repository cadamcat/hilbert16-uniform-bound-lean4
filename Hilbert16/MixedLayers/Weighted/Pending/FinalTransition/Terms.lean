import Hilbert16.Blueprint.ComplexGerms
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
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.SameStage
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Retained children of a final presentation -/

noncomputable section
namespace Hilbert16.MixedLayers.FinalTransitionProof
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem finalTerms_exponentOfCoordinates_add (q : ℕ) (x y : Space q) :
    exponentOfCoordinates q (x + y) =
      exponentOfCoordinates q x + exponentOfCoordinates q y := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change toLex ((x + y) 0, exponentOfCoordinates q (Fin.tail (x + y))) =
      toLex (x 0, exponentOfCoordinates q (Fin.tail x)) +
        toLex (y 0, exponentOfCoordinates q (Fin.tail y))
    rw [show Fin.tail (x + y) = Fin.tail x + Fin.tail y by rfl, ih]
    simp only [Pi.add_apply]
    rw [← Prod.mk_add_mk]
    exact toLex_add _ _

/-- Coordinate exponents commute with natural scaling. -/
private theorem finalTerms_exponentOfCoordinates_nsmul (q c : ℕ) (x : Space q) :
    exponentOfCoordinates q (c • x) = c • exponentOfCoordinates q x := by
  induction c with
  | zero => simp [exponentOfCoordinates_zero]
  | succ c ih =>
    rw [succ_nsmul, finalTerms_exponentOfCoordinates_add, ih, succ_nsmul]

/-- Coordinate exponents commute with finite sums. -/
private theorem finalTerms_exponentOfCoordinates_sum {ι : Type*} (q : ℕ) (s : Finset ι)
    (f : ι → Space q) :
    exponentOfCoordinates q (∑ i ∈ s, f i) = ∑ i ∈ s, exponentOfCoordinates q (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [exponentOfCoordinates_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, finalTerms_exponentOfCoordinates_add, ih]

/-- A multi-index matching a snoc prefix is a monoid child of that prefix. -/
private theorem finalTerms_child_of_match (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (ν : ℝ) (hν : 0 ≤ ν) (hmem : ν ∈ X.chargeSet)
    (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (β : Fin (X.basePres ν hν).count → ℕ)
    (hβ : (X.basePres ν hν).Matches (j.val + 1) j.isLt (Fin.snoc α a) β) :
    a ∈ (X.jet array).tree.children sign j α := by
  classical
  let P := X.basePres ν hν
  let v : Space m := fun l => ∑ t, (β t : ℝ) * P.exponent t l
  have hv : v = ∑ t, (β t) • P.exponent t := by
    funext l
    simp only [v]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Pi.smul_apply, nsmul_eq_mul]
  let S : AddSubmonoid (Retest.FlagExponent m) :=
    AddSubmonoid.closure {e | ∃ ν ∈ X.chargeSet, ∃ hν : 0 ≤ ν, ∃ t,
      e = exponentOfCoordinates m ((X.basePres ν hν).exponent t)}
  have hmon : exponentOfCoordinates m v ∈ S := by
    rw [hv, finalTerms_exponentOfCoordinates_sum]
    refine AddSubmonoid.sum_mem S fun t _ => ?_
    rw [finalTerms_exponentOfCoordinates_nsmul]
    exact AddSubmonoid.nsmul_mem S
      (AddSubmonoid.subset_closure ⟨ν, hmem, hν, t, rfl⟩) (β t)
  have hmon' : exponentOfCoordinates m v ∈ X.monoid := by
    simpa [MixedWeightedChart.monoid, S] using hmon
  have hpre : PacketLabel.takePrefix v j = α := by
    funext q
    simp only [PacketLabel.takePrefix, v]
    have hsum := hβ.2 (Fin.castSucc q)
    have hidx : (⟨(Fin.castSucc q).val, lt_of_lt_of_le (Fin.castSucc q).isLt j.isLt⟩ : Fin m) =
        ⟨q.val, lt_trans q.isLt j.isLt⟩ := by
      apply Fin.ext
      simp [Fin.coe_castSucc]
    rw [show ∑ t, (β t : ℝ) * P.exponent t ⟨q.val, lt_trans q.isLt j.isLt⟩ =
        ∑ t, (β t : ℝ) * P.exponent t
          ⟨(Fin.castSucc q).val, lt_of_lt_of_le (Fin.castSucc q).isLt j.isLt⟩ from
      congrArg (fun i : Fin m => ∑ t, (β t : ℝ) * P.exponent t i) hidx.symm]
    rw [hsum, Fin.snoc_castSucc]
  have ha : v j = a := by
    simp only [v]
    have hl : j.val < j.val + 1 := by omega
    have hsum := hβ.2 ⟨j.val, hl⟩
    have hidx : (⟨j.val, lt_of_lt_of_le hl j.isLt⟩ : Fin m) = ⟨j.val, j.isLt⟩ := Fin.ext rfl
    have hlast : (⟨j.val, hl⟩ : Fin (j.val + 1)) = Fin.last j.val := by
      apply Fin.ext
      simp [Fin.last]
    rw [show ∑ t, (β t : ℝ) * P.exponent t ⟨j.val, j.isLt⟩ =
        ∑ t, (β t : ℝ) * P.exponent t ⟨j.val, lt_of_lt_of_le hl j.isLt⟩ from
      congrArg (fun i : Fin m => ∑ t, (β t : ℝ) * P.exponent t i) hidx.symm]
    rw [hsum, hlast, Fin.snoc_last]
  have htree : (X.jet array).tree = supportPacketTree array X.monoid X.monoid_finite := rfl
  rw [htree]
  change a ∈ PacketDesign.supportNext
    (Function.support ((array sign).coeff) ∪ X.monoid) j α
  refine ⟨v, Or.inr hmon', hpre, ha⟩

/-- A matching child below the budget cutoff is one of the plan's retained terms. -/
theorem term_of_match (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (ν : ℝ) (hν : 0 ≤ ν) (hmem : ν ∈ X.chargeSet) (a : ℝ)
    (ha : a < max 0 t.budget + 1)
    (hβ : ∃ β, (X.basePres ν hν).Matches (t.band.val + 1) t.band.isLt
      (Fin.snoc t.prefixValues a) β) :
    a ∈ ((X.plan array R').truncation t ht).terms := by
  rcases hβ with ⟨β, hβ⟩
  have hchild := finalTerms_child_of_match X array ν hν hmem t.sign t.band t.prefixValues a β hβ
  have htrunc : (X.plan array R').truncation t ht =
      sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree
        t.sign t.band t.prefixValues t.budget := rfl
  have htree : ((X.jet array).toCore X.nodes_pos).tree = (X.jet array).tree := rfl
  have hex : a ∈ ((X.plan array R').truncation t ht).terms ↔
      a ∈ ((X.jet array).toCore X.nodes_pos).tree.children t.sign t.band t.prefixValues ∧
        a < max 0 t.budget + 1 := by
    rw [htrunc, PrefixTruncation.exact_terms]
    rfl
  exact hex.mpr ⟨by simpa [htree] using hchild, ha⟩

/-- The finitely many positive leading exponents have a common positive lower bound. -/
theorem minimum_exponent {E : FlagChartExtension D} (P : FlagPresentation E) :
    ∃ mu : ℝ, 0 < mu ∧ ∀ s : Fin P.count, mu ≤
      P.exponent s ⟨flagFirstIndex (P.exponent s), sameStage_flagFirstIndex_lt (P.exponent_positive s)⟩ := by
  classical
  let coord : Fin P.count → ℝ := fun s =>
    P.exponent s ⟨flagFirstIndex (P.exponent s), sameStage_flagFirstIndex_lt (P.exponent_positive s)⟩
  by_cases h0 : P.count = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    intro s
    exact Fin.elim0 (Fin.cast h0 s)
  · have hne : (Finset.univ : Finset (Fin P.count)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero h0⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne coord, ?_, ?_⟩
    · exact (Finset.lt_inf'_iff hne).mpr fun s _ => sameStage_flagFirstIndex_pos (P.exponent_positive s)
    · intro s
      exact Finset.inf'_le coord (Finset.mem_univ s)

end Hilbert16.MixedLayers.FinalTransitionProof
