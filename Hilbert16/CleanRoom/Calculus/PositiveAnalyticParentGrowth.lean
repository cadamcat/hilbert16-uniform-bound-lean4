import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberCuts
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentLetters
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
/-! # The growth of the parent letters

At a uniform transition of a packet at a prefix, the parent is its remainder over the cut plus the weighted children of
the cut (`PositiveAnalytic.parent_norm_le_of_cut`). On the fringe the scale is positive, so the remainder at a
nonnegative budget is bounded, and a weighted child `c` which loses at most `ρ` of its exponent grows at most like
`exp ((ρ - c) Re Z_(j,j))`. Hence the parent grows at most like `exp (γ Re Z_(j,j))` for every `γ ≥ 0` above all
`ρ - c` (`PositiveAnalytic.parent_growth_of_cut`), with one constant and one threshold on the admitted fringe
(`PositiveAnalytic.parent_growth_on_fringe`). At a member prefix of a transition of the output and a rate `ρ ≤ 1` the
growth margin of the members' prefixes is such a `γ` (`PositiveAnalytic.parent_growth_at_margin`).
Source: `03-separation.tex:132–147`; `04-calculus.tex:285–306,623–640`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

section Family

variable {R' : PacketRequest m n k b} {ι : Type} {famT : ControlledPacketTests F b R' ι}
  {C' : PacketCore Tag F n b} {E : ∀ q, PacketEvaluation C' (famT.test q)}

/-- **A parent's growth from its cut.** At a uniform transition with a nonnegative constant and budget, where every
weighted child `c` of the cut is at most `Mc exp (-(c - ρ) Re Z_(j,j))` and `ρ - c ≤ γ` with `γ ≥ 0`, the parent is at
most `(K + #cut · Mc) exp (γ Re Z_(j,j))` at a point of the fringe in the transition's window. -/
theorem parent_growth_of_cut {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    {H : RateThreshold m} {K : ℝ} (U : UniformTransition famT E ⟨sign, j, α, M⟩ H K)
    (hK : 0 ≤ K) (hM : 0 ≤ M) {Mc ρ γ : ℝ} (hMc : 0 ≤ Mc) (hγ : 0 ≤ γ)
    (rate : ∀ c ∈ U.truncation.terms, ρ - c ≤ γ)
    (q : ι) (w : List (ComplexDerivativeSlot (n + k))) (hw : w ∈ R'.derivatives) {z : ℂ}
    (hz : z ∈ ((famT.test q).geometry.room sign j).fringe) (hr : (famT.test q).InWindow H z.re)
    (weighted : ∀ c ∈ U.truncation.terms,
      ‖((wordSplits w).map fun qp => transitionWeightJet (E q) sign j c qp.1 z *
        ((E q).raw sign (PacketLabel.child j α c)).jet qp.2 z).sum‖ ≤
          Mc * Real.exp (-(c - ρ) * (((famT.test q).geometry.determination sign j).scale j z).re)) :
    ‖((E q).raw sign ⟨j.castSucc, α⟩).jet w z‖ ≤
      (K + U.truncation.terms.card * Mc) *
        Real.exp (γ * (((famT.test q).geometry.determination sign j).scale j z).re) := by
  have hX0 : 0 ≤ (((famT.test q).geometry.determination sign j).scale j z).re :=
    (scale_re_pos_of_fringe q hz).le
  have base := parent_norm_le_of_cut U q w hw hz hr
  have rem : K * Real.exp (-M * (((famT.test q).geometry.determination sign j).scale j z).re) ≤
      K * Real.exp (γ * (((famT.test q).geometry.determination sign j).scale j z).re) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hM hX0, mul_nonneg hγ hX0])) hK
  have each : ∀ c ∈ U.truncation.terms,
      ‖((wordSplits w).map fun qp => transitionWeightJet (E q) sign j c qp.1 z *
        ((E q).raw sign (PacketLabel.child j α c)).jet qp.2 z).sum‖ ≤
          Mc * Real.exp (γ * (((famT.test q).geometry.determination sign j).scale j z).re) := by
    intro c hc
    refine (weighted c hc).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hMc)
    nlinarith [mul_nonneg (sub_nonneg.mpr (rate c hc)) hX0]
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_const, nsmul_eq_mul] at sum
  calc _ ≤ _ := base
    _ ≤ K * Real.exp (γ * (((famT.test q).geometry.determination sign j).scale j z).re) +
          U.truncation.terms.card *
            (Mc * Real.exp (γ * (((famT.test q).geometry.determination sign j).scale j z).re)) :=
        add_le_add rem sum
    _ = _ := by ring

/-- **A parent's growth on the admitted fringe.** As `parent_growth_of_cut`, with the weighted children bounded past one
threshold of the family: the parent grows at most like `Mg exp (γ Re Z_(j,j))`, `Mg ≥ 1`, on the admitted fringe past
one threshold in the family's expressions, along every word of the family's request. -/
theorem parent_growth_on_fringe {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    {H : RateThreshold m} {K : ℝ} (U : UniformTransition famT E ⟨sign, j, α, M⟩ H K)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hH : ∀ d ∈ H.comparisons, ∃ u ∈ famT.threshold.comparisons, d.1 = u.1)
    {ρ γ : ℝ} (hγ : 0 ≤ γ) (rate : ∀ c ∈ U.truncation.terms, ρ - c ≤ γ) {H' : RateThreshold m}
    (hH' : ∀ d ∈ H'.comparisons, ∃ u ∈ famT.threshold.comparisons, d.1 = u.1)
    (weighted : ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ d ∈ Hw.comparisons, ∃ u ∈ famT.threshold.comparisons, d.1 = u.1) ∧
      ∀ q, ∀ c ∈ U.truncation.terms, ∀ z ∈ (famT.test q).admittedRegion H' sign j .fringe,
        Hw.Ready (famT.test q).path z.re → ∀ w ∈ R'.derivatives,
          ‖((wordSplits w).map fun qp => transitionWeightJet (E q) sign j c qp.1 z *
            ((E q).raw sign (PacketLabel.child j α c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - ρ) * (((famT.test q).geometry.determination sign j).scale j z).re)) :
    ∃ (Mg : ℝ) (Hp : RateThreshold m), 1 ≤ Mg ∧
      (∀ d ∈ Hp.comparisons, ∃ u ∈ famT.threshold.comparisons, d.1 = u.1) ∧
      ∀ q, ∀ z ∈ (famT.test q).admittedRegion Hp sign j .fringe, ∀ w ∈ R'.derivatives,
        ‖((E q).raw sign ⟨j.castSucc, α⟩).jet w z‖ ≤
          Mg * Real.exp (γ * (((famT.test q).geometry.determination sign j).scale j z).re) := by
  obtain ⟨Mc, Hw, hMc, hHw, hwt⟩ := weighted
  let Hp : RateThreshold m := ⟨H.comparisons ++ (H'.comparisons ++ Hw.comparisons)⟩
  refine ⟨max 1 (K + U.truncation.terms.card * Mc), Hp, le_max_left _ _, ?_, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · exact hH d h1
    rcases List.mem_append.mp h2 with h3 | h4
    · exact hH' d h3
    · exact hHw d h4
  intro q z hz w hw
  have rH : H.Ready (famT.test q).path z.re := fun d hd => hz.2.2 d (List.mem_append_left _ hd)
  have rH' : H'.Ready (famT.test q).path z.re := fun d hd =>
    hz.2.2 d (List.mem_append_right _ (List.mem_append_left _ hd))
  have rHw : Hw.Ready (famT.test q).path z.re := fun d hd =>
    hz.2.2 d (List.mem_append_right _ (List.mem_append_right _ hd))
  have fringe : z ∈ ((famT.test q).geometry.room sign j).fringe := hz.1
  have bound := parent_growth_of_cut U hK hM hMc hγ rate q w hw fringe ⟨hz.2.1, rH⟩
    fun c hc => hwt q c hc z ⟨hz.1, hz.2.1, rH'⟩ rHw w hw
  exact bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

end Family

section Members

variable {C : PacketCore Tag F n b} {A : PacketTuple C s}

/-- The growth margin is at least one. -/
theorem one_le_parentGrowthMargin (t : TransitionRequest m) : 1 ≤ parentGrowthMargin A t := by
  classical
  have total : parentGrowthMargin A t = 1 + ∑ e : Fin s, ∑ ν ∈ sourcePrefixes A t.sign t.band.castSucc
      t.prefixValues, |(insert 0 (sourcePrefixTruncation (A.core e).tree t.sign t.band ν 0).terms).min'
        (Finset.insert_nonempty _ _)| := by
    unfold parentGrowthMargin
    rfl
  rw [total]
  have : 0 ≤ ∑ e : Fin s, ∑ ν ∈ sourcePrefixes A t.sign t.band.castSucc t.prefixValues,
      |(insert 0 (sourcePrefixTruncation (A.core e).tree t.sign t.band ν 0).terms).min'
        (Finset.insert_nonempty _ _)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

/-- **A member's parent at the growth margin.** At a member prefix of a transition of the output, a uniform transition of
a member there with a nonnegative constant and budget, whose weighted children lose at most a rate `ρ ≤ 1` of their
exponents past one threshold of the family, bounds the parent on the admitted fringe by `Mg exp (γ Re Z_(j,j))` at the
growth margin `γ` of the members' prefixes. -/
theorem parent_growth_at_margin (t : TransitionRequest m) (e : Fin s)
    {ν : Space t.band.val} (hν : ν ∈ sourcePrefixes A t.sign t.band.castSucc t.prefixValues)
    {R' : PacketRequest m n k b} {ι : Type} {famT : ControlledPacketTests F b R' ι}
    {E : ∀ q, PacketEvaluation (A.core e) (famT.test q)} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformTransition famT E ⟨t.sign, t.band, ν, M⟩ H K) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hH : ∀ d ∈ H.comparisons, ∃ u ∈ famT.threshold.comparisons, d.1 = u.1)
    {ρ : ℝ} (hρ : ρ ≤ 1) {H' : RateThreshold m}
    (hH' : ∀ d ∈ H'.comparisons, ∃ u ∈ famT.threshold.comparisons, d.1 = u.1)
    (weighted : ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ d ∈ Hw.comparisons, ∃ u ∈ famT.threshold.comparisons, d.1 = u.1) ∧
      ∀ q, ∀ c ∈ U.truncation.terms, ∀ z ∈ (famT.test q).admittedRegion H' t.sign t.band .fringe,
        Hw.Ready (famT.test q).path z.re → ∀ w ∈ R'.derivatives,
          ‖((wordSplits w).map fun qp => transitionWeightJet (E q) t.sign t.band c qp.1 z *
            ((E q).raw t.sign (PacketLabel.child t.band ν c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - ρ) *
                (((famT.test q).geometry.determination t.sign t.band).scale t.band z).re)) :
    ∃ (Mg : ℝ) (Hp : RateThreshold m), 1 ≤ Mg ∧
      (∀ d ∈ Hp.comparisons, ∃ u ∈ famT.threshold.comparisons, d.1 = u.1) ∧
      ∀ q, ∀ z ∈ (famT.test q).admittedRegion Hp t.sign t.band .fringe, ∀ w ∈ R'.derivatives,
        ‖((E q).raw t.sign ⟨t.band.castSucc, ν⟩).jet w z‖ ≤
          Mg * Real.exp (parentGrowthMargin A t *
            (((famT.test q).geometry.determination t.sign t.band).scale t.band z).re) := by
  have rate : ∀ c ∈ U.truncation.terms, ρ - c ≤ parentGrowthMargin A t := by
    intro c hc
    have child := ((U.truncation.exact_terms c).mp hc).1
    have := one_sub_child_le_parentGrowthMargin t e hν child
    linarith
  exact parent_growth_on_fringe U hK hM hH (zero_le_one.trans (one_le_parentGrowthMargin t)) rate hH' weighted

end Members

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.parent_growth_of_cut
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.parent_growth_on_fringe
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.one_le_parentGrowthMargin
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.parent_growth_at_margin
