import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumberBoundedSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberChainRates
import Hilbert16.CleanRoom.Calculus.NumberChildUpgrade
import Hilbert16.CleanRoom.Calculus.NumberColumnTransfer
import Hilbert16.CleanRoom.Calculus.NumberExplicitRatios
import Hilbert16.CleanRoom.Calculus.NumberLargeSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberRateBounds
import Hilbert16.CleanRoom.Calculus.NumberRectangleCosts
import Hilbert16.CleanRoom.Calculus.NumberRectangleUpgrades
import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.CleanRoom.Calculus.NumberSpeedPremise
import Hilbert16.CleanRoom.Calculus.NumberStepComparison
import Hilbert16.CleanRoom.Calculus.NumberStoppedRectangle
import Hilbert16.CleanRoom.Calculus.NumberSuccessorNumbers
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafPackage
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.FiniteFold
/-! # The earlier upgrades of one level at precisions fixed by numbers

The upgrades of the earlier zero children of a uniform prefix family (as `exists_uniform_earlier_upgrades`) are built
in the order of the children; the upgrade of a child reads the precisions and angles of the upgrades below it
(`exists_uniform_child_upgrade_explicit`). The numbers `earlierBounds f g k` bound the precision and the angle of
the upgrade of a child with `k` earlier children: they start at `1` and take at each rank the least of the previous
bound and the bound of one step, `f` for the precision and `g` for the angle. The positivity of the step uses the
positivity of the stopped rate (`stoppedShape_pos`, `weightedUpgradeRate_pos`).
Source: `03-separation.tex:901–907,1065–1116,1240–1256,1336–1427`. -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The angular shape factor of the stopped rate is positive. -/
theorem stoppedShape_pos {ν : ℝ} (hν : 0 < ν) :
    0 < Real.sinh (rectangleKappa Real.pi ν / 2) * Real.cos (rectangleKappa Real.pi ν * (Real.pi + 1 / 2)) := by
  have hκ := rectangleKappa_pi_pos hν
  have hκle := rectangleKappa_pi_le ν
  have hpi := Real.pi_pos
  have hs : 0 < Real.sinh (rectangleKappa Real.pi ν / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hc : 0 < Real.cos (rectangleKappa Real.pi ν * (Real.pi + 1 / 2)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · nlinarith
    · have h1 : rectangleKappa Real.pi ν * (Real.pi + 1 / 2) ≤
          Real.pi / (4 * (Real.pi + 1)) * (Real.pi + 1 / 2) :=
        mul_le_mul_of_nonneg_right hκle (by linarith)
      have h2 : Real.pi / (4 * (Real.pi + 1)) * (Real.pi + 1 / 2) < Real.pi / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
  exact mul_pos hs hc

/-- The stopped rate is positive. -/
theorem stoppedRate_pos {σ elow ν r : ℝ} (hσ : 0 < σ) (he : 0 < elow) (hν : 0 < ν) (hr : 0 < r) :
    0 < stoppedRate σ elow ν r := by
  rw [stoppedRate_eq hσ he]
  exact mul_pos (lt_min (rectangleAmplitude_pos hσ he) (by positivity)) (stoppedShape_pos hν)

/-- The precision of the upgrade from the weighted estimate is positive. -/
theorem weightedUpgradeRate_pos (m : ℕ) {σ e c N acoef Sall εs : ℝ} (hσ : 0 < σ) (he : 0 < e) (hc : 0 < c)
    (hacoef : 0 < acoef) (hSall : 0 ≤ Sall) (hεs : 0 ≤ εs) :
    0 < weightedUpgradeRate m σ e c N acoef Sall εs := by
  unfold weightedUpgradeRate upgradeRate
  have hν : 0 < min (largeSlopeSourceFactor N c (1 / 4) acoef Sall) 1 / 2 :=
    half_pos (lt_min (largeSlopeSourceFactor_pos hc (by norm_num) hacoef hSall) one_pos)
  have hsrc := sourceRatioComparison_pos c
  refine lt_min (stoppedRate_pos hσ he hν ?_) ?_
  · exact div_pos (div_pos (mul_pos (half_pos hσ) (boundedCentralSlopeFactor_pos hσ hεs he)) hsrc) two_pos
  · exact div_pos (div_pos (mul_pos (half_pos hσ) (boundedSlopeFactor_pos hσ hεs he)) hsrc) two_pos

/-- The comparison of the proxies at a side-weight bound is positive. -/
theorem weightComparison_pos (m : ℕ) (w : ℝ) : 0 < weightComparison m w := by
  unfold weightComparison
  have := Real.exp_pos 1
  positivity

/-- The angle of the upgrade of a child whose earlier upgrades have precisions at least `κ` and angles at least
`e`. -/
noncomputable def childStepAngle (θ capLow Δ κ e : ℝ) : ℝ :=
  θ * min capLow (nextJoinAngle e κ Δ)

/-- The precision of that upgrade. -/
noncomputable def childStepPrecision (m : ℕ) (θ ρ σ capLow capSum Δ δ w N acoef Sall κ e : ℝ) : ℝ :=
  weightedUpgradeRate m
    (childCouplingRate σ ρ ρ (isolationRateFree (childStepAngle θ capLow Δ κ e) δ ((5 / 8) * κ)))
    (childStepAngle θ capLow Δ κ e) (weightComparison m w) N acoef Sall capSum

/-- The bounds of the precision and the angle of the upgrades by the rank of the child. -/
noncomputable def earlierBounds (f g : ℝ → ℝ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | k + 1 => (min (earlierBounds f g k).1 (f (earlierBounds f g k).1 (earlierBounds f g k).2),
      min (earlierBounds f g k).2 (g (earlierBounds f g k).1 (earlierBounds f g k).2))

/-- The bounds decrease with the rank. -/
theorem earlierBounds_anti (f g : ℝ → ℝ → ℝ) {k k' : ℕ} (h : k ≤ k') :
    (earlierBounds f g k').1 ≤ (earlierBounds f g k).1 ∧ (earlierBounds f g k').2 ≤ (earlierBounds f g k).2 := by
  induction k', h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ k' _ ih =>
    exact ⟨(min_le_left _ _).trans ih.1, (min_le_left _ _).trans ih.2⟩

/-- The bounds are positive when one step keeps positive numbers positive. -/
theorem earlierBounds_pos (f g : ℝ → ℝ → ℝ) (hf : ∀ κ e, 0 < κ → 0 < e → 0 < f κ e)
    (hg : ∀ κ e, 0 < κ → 0 < e → 0 < g κ e) (k : ℕ) :
    0 < (earlierBounds f g k).1 ∧ 0 < (earlierBounds f g k).2 := by
  induction k with
  | zero => exact ⟨one_pos, one_pos⟩
  | succ k ih =>
    exact ⟨lt_min ih.1 (hf _ _ ih.1 ih.2), lt_min ih.2 (hg _ _ ih.1 ih.2)⟩

/-- The earlier upgrades of one level on numbered successor families, with precisions and angles at least the bounds
of the number of earlier children. -/
theorem exists_uniform_earlier_upgrades_explicit (D : PacketData C) {θ W ρ shiftMax : ℝ}
    (succ : NumberedSuccessorFamilies D θ W ρ shiftMax) (hθ : 0 < θ) (hρ : 0 < ρ)
    (N : ℝ) (hN : 0 ≤ N) (speed : DatumGapSpeed D N)
    (acoef : ℝ) (hacoefpos : 0 < acoef)
    (hacoeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    {p : Fin m} {ell : Space m} (P : UniformPrefixFamily D p ell) (a : ℝ) (hp : p.val + 1 < m)
    (zero : ∀ c ∈ earlierChildSet C p ell a,
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (hfits : ∀ c ∈ earlierChildSet C p ell a, ∀ ε (hε : 0 < ε),
      OrdinaryRoomFits C P.request (childRequestAt C P.request p ell c ε hε))
    (δ : ℝ) (hδ : 0 < δ)
    (hδtree : ∀ c ∈ earlierChildSet C p ell a, ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) →
      c < t → t < max 0 (childBudget c) + 1 → c + δ ≤ t)
    (Δ : ℝ) (hΔ : 0 < Δ) (hΔc : ∀ c ∈ earlierChildSet C p ell a, ∀ c' ∈ earlierChildSet C p ell c, c - c' ≤ Δ)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ : σ ≤ P.coupling.coupled.sourcePrecision)
    (capLow : ℝ) (hcapLow : 0 < capLow) (hcap : ∀ j, capLow ≤ P.request.maximumJoinEpsilon j)
    (capSum : ℝ) (hcapSum : ∑ j, P.request.maximumJoinEpsilon j ≤ capSum)
    (sideMax : ℝ) (hside : P.request.minimumSideWeight ≤ sideMax)
    (wU : ℝ) (hwU : ∀ c ∈ earlierChildSet C p ell a, max W (childSideMinimum F sideMax ell p c) ≤ wU) :
    ∃ U : UniformEarlierUpgrades P a, ∀ c (hc : c ∈ earlierChildSet C p ell a),
      (earlierBounds (childStepPrecision m θ ρ σ capLow capSum Δ δ wU N acoef (∑ r, ∑ l, |F.coefficient r l|))
          (childStepAngle θ capLow Δ) (earlierChildSet_finite C p ell a).toFinset.card).1 ≤ (U c hc).precision ∧
      (earlierBounds (childStepPrecision m θ ρ σ capLow capSum Δ δ wU N acoef (∑ r, ∑ l, |F.coefficient r l|))
          (childStepAngle θ capLow Δ) (earlierChildSet_finite C p ell a).toFinset.card).2 ≤ (U c hc).epsilon := by
  classical
  set Sall : ℝ := ∑ r, ∑ l, |F.coefficient r l| with hSalldef
  set f := childStepPrecision m θ ρ σ capLow capSum Δ δ wU N acoef Sall with hfdef
  set g := childStepAngle θ capLow Δ with hgdef
  have hfin := earlierChildSet_finite C p ell a
  set S := hfin.toFinset with hSdef
  have hSall : 0 ≤ Sall := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hcapSum0 : 0 ≤ capSum :=
    (Finset.sum_nonneg fun j _ => (P.request.maximumJoinEpsilon_positive j).le).trans hcapSum
  have hg : ∀ κ e, 0 < κ → 0 < e → 0 < g κ e := by
    intro κ e hκ he
    exact mul_pos hθ (lt_min hcapLow (lt_min one_pos (lt_min (half_pos he) (div_pos hκ (by positivity)))))
  have hf : ∀ κ e, 0 < κ → 0 < e → 0 < f κ e := by
    intro κ e hκ he
    exact weightedUpgradeRate_pos m (childCouplingRate_pos hσ0 hρ hρ
      (isolationRateFree_pos (hg κ e hκ he) hδ (by positivity))) (hg κ e hκ he) (weightComparison_pos m wU)
      hacoefpos hSall hcapSum0
  let rank : ℝ → ℕ := fun c => (S.filter (· < c)).card
  have hrank_lt : ∀ c' ∈ S, ∀ c ∈ S, c' < c → rank c' < rank c := by
    intro c' hc' c hc hlt
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset fun x hx => ?_).mpr ⟨c', ?_, ?_⟩
    · simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans hlt⟩
    · simp only [Finset.mem_filter]
      exact ⟨hc', hlt⟩
    · simp [Finset.mem_filter]
  have hrank_le : ∀ c ∈ S, rank c + 1 ≤ S.card := by
    intro c hc
    exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨c, hc, lt_irrefl c⟩)
  have hfold := Hilbert16.ZeroTargets.finset_strong_induction (S := S)
    (P := fun c => ∃ Uc : UniformChildUpgrade P c, (earlierBounds f g (rank c + 1)).1 ≤ Uc.precision ∧
      (earlierBounds f g (rank c + 1)).2 ≤ Uc.epsilon) (by
      intro c hc below
      have hcS : c ∈ earlierChildSet C p ell a := hfin.mem_toFinset.mp hc
      have hlt : c < a := Set.mem_Iio.mp hcS.2
      have hsub : ∀ c' ∈ earlierChildSet C p ell c, c' ∈ S := fun c' hc' =>
        hfin.mem_toFinset.mpr ⟨hc'.1, Set.mem_Iio.mpr (lt_trans (Set.mem_Iio.mp hc'.2) hlt)⟩
      let belowU : UniformEarlierUpgrades P c := fun c' hc' =>
        Classical.choose (below c' (hsub c' hc') (Set.mem_Iio.mp hc'.2))
      have hbelow : ∀ c' (hc' : c' ∈ earlierChildSet C p ell c),
          (earlierBounds f g (rank c)).1 ≤ (belowU c' hc').precision ∧
            (earlierBounds f g (rank c)).2 ≤ (belowU c' hc').epsilon := by
        intro c' hc'
        have hspec := Classical.choose_spec (below c' (hsub c' hc') (Set.mem_Iio.mp hc'.2))
        have hanti := earlierBounds_anti f g (Nat.succ_le_of_lt
          (hrank_lt c' (hsub c' hc') c hc (Set.mem_Iio.mp hc'.2)))
        exact ⟨hanti.1.trans hspec.1, hanti.2.trans hspec.2⟩
      have hpos := earlierBounds_pos f g hf hg (rank c)
      obtain ⟨Uc, hprec, heps⟩ := exists_uniform_child_upgrade_explicit D succ hθ hρ N hN speed acoef hacoefpos hacoeff
        P c hp belowU (zero c hcS) (hfits c hcS) δ hδ (hδtree c hcS)
        (earlierBounds f g (rank c)).1 hpos.1 (fun c' hc' => (hbelow c' hc').1)
        (earlierBounds f g (rank c)).2 hpos.2 (fun c' hc' => (hbelow c' hc').2)
        Δ hΔ (hΔc c hcS) σ hσ0 hσ capLow hcapLow hcap capSum hcapSum sideMax hside wU (hwU c hcS)
      exact ⟨Uc, (min_le_right _ _).trans hprec, (min_le_right _ _).trans heps⟩)
  refine ⟨fun c hc => Classical.choose (hfold c (hfin.mem_toFinset.mpr hc)), fun c hc => ?_⟩
  have hspec := Classical.choose_spec (hfold c (hfin.mem_toFinset.mpr hc))
  have hanti := earlierBounds_anti f g (hrank_le c (hfin.mem_toFinset.mpr hc))
  exact ⟨hanti.1.trans hspec.1, hanti.2.trans hspec.2⟩

#print axioms stoppedShape_pos
#print axioms weightedUpgradeRate_pos
#print axioms earlierBounds_anti
#print axioms earlierBounds_pos
#print axioms exists_uniform_earlier_upgrades_explicit

end Hilbert16.CleanRoom
