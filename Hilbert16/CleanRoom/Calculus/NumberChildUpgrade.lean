import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumberChainRates
import Hilbert16.CleanRoom.Calculus.NumberChildStep
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.NumberSpeedPremise
import Hilbert16.CleanRoom.Calculus.NumberStepComparison
import Hilbert16.CleanRoom.Calculus.NumberSuccessorNumbers
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The upgrade of an earlier zero child at a precision fixed by numbers

On numbered successor families
(`NumberedSuccessorFamilies D θ W ρ shiftMax`) with the speed number `N` of the datum, the
upgrade of an earlier zero child `c` along a uniform prefix family (as `exists_uniform_child_upgrade`) has precision
at least a number of: a lower bound `σ` of the source precision of the coupling, lower bounds `e`, `κ` of the angles
and precisions of the upgrades of the children below `c`, a bound `Δ` of their distances to `c`, a gap `δ` of the tree
children above `c`, a lower bound and the sum of the angle ceilings of the request, an upper bound of its side
minimum, and the numbers of the datum. Its angle is at least `θ` times the least of the ceiling bound and the angle
`nextJoinAngle e κ Δ` of the next join. Source: `03-separation.tex:901–907,1065–1116,1240–1256,1336–1427`. -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The angle of the next join: small against the angles `e` and the precisions `κ` of the earlier upgrades, whose
children lie within `Δ` of the chosen child. -/
noncomputable def nextJoinAngle (e κ Δ : ℝ) : ℝ :=
  min 1 (min (e / 2) (κ / (4 * Δ)))

/-- The isolation rate without the tail of the transition above the child: the budget lies at least one above it. -/
noncomputable def isolationRateFree (ε δ κ : ℝ) : ℝ :=
  min (Real.exp (-((1 : ℝ) / 100)) * ε / 2) (min (ε * δ / 16) κ)

/-- The free isolation rate is at most the isolation rate of every child. -/
theorem isolationRateFree_le (c : ℝ) {ε δ κ : ℝ} (hε : 0 ≤ ε) : isolationRateFree ε δ κ ≤ isolationRate c ε δ κ := by
  unfold isolationRateFree isolationRate
  apply min_le_min _ le_rfl
  have h1 : 1 ≤ childBudget c - c := by
    unfold childBudget
    linarith [le_max_left c 0]
  have h0 : 0 ≤ Real.exp (-((1 : ℝ) / 100)) * ε / 2 := by positivity
  calc Real.exp (-((1 : ℝ) / 100)) * ε / 2 = 1 * (Real.exp (-((1 : ℝ) / 100)) * ε / 2) := by ring
    _ ≤ (childBudget c - c) * (Real.exp (-((1 : ℝ) / 100)) * ε / 2) := mul_le_mul_of_nonneg_right h1 h0

/-- The free isolation rate is positive. -/
theorem isolationRateFree_pos {ε δ κ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hκ : 0 < κ) : 0 < isolationRateFree ε δ κ := by
  unfold isolationRateFree
  exact lt_min (by positivity) (lt_min (by positivity) hκ)

/-- The side minimum of the child request at `c`. -/
noncomputable def childSideMinimum (F : FlagSignature m k) (s : ℝ) (ell : Space m) (p : Fin m) (c : ℝ) : ℝ :=
  max s (max (Hilbert16.RootTargets.leadingSideWeight F) (2 + ∑ j, |Function.update ell p c j|))

/-- The upgrade of an earlier zero child on numbered successor families at a precision fixed by numbers. -/
theorem exists_uniform_child_upgrade_explicit (D : PacketData C) {θ W ρ shiftMax : ℝ}
    (succ : NumberedSuccessorFamilies D θ W ρ shiftMax) (hθ : 0 < θ) (hρ : 0 < ρ)
    (N : ℝ) (hN : 0 ≤ N) (speed : DatumGapSpeed D N)
    (acoef : ℝ) (hacoefpos : 0 < acoef)
    (hacoeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    {p : Fin m} {ell : Space m} (P : UniformPrefixFamily D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (below : UniformEarlierUpgrades P c)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (hfits : ∀ ε (hε : 0 < ε),
      OrdinaryRoomFits C P.request (childRequestAt C P.request p ell c ε hε))
    (δ : ℝ) (hδ : 0 < δ)
    (hδtree : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → c < t →
      t < max 0 (childBudget c) + 1 → c + δ ≤ t)
    (κ : ℝ) (hκ : 0 < κ) (hκU : ∀ c' (hc : c' ∈ earlierChildSet C p ell c), κ ≤ (below c' hc).precision)
    (e : ℝ) (he : 0 < e) (heU : ∀ c' (hc : c' ∈ earlierChildSet C p ell c), e ≤ (below c' hc).epsilon)
    (Δ : ℝ) (hΔ : 0 < Δ) (hΔc : ∀ c' ∈ earlierChildSet C p ell c, c - c' ≤ Δ)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ : σ ≤ P.coupling.coupled.sourcePrecision)
    (capLow : ℝ) (hcapLow : 0 < capLow) (hcap : ∀ j, capLow ≤ P.request.maximumJoinEpsilon j)
    (capSum : ℝ) (hcapSum : ∑ j, P.request.maximumJoinEpsilon j ≤ capSum)
    (sideMax : ℝ) (hside : P.request.minimumSideWeight ≤ sideMax)
    (wU : ℝ) (hwU : max W (childSideMinimum F sideMax ell p c) ≤ wU) :
    ∃ Uchild : UniformChildUpgrade P c,
      weightedUpgradeRate m
          (childCouplingRate σ ρ ρ (isolationRateFree (θ * min capLow (nextJoinAngle e κ Δ)) δ ((5 / 8) * κ)))
          (θ * min capLow (nextJoinAngle e κ Δ))
          (weightComparison m wU)
          N acoef (∑ r, ∑ l, |F.coefficient r l|) capSum ≤ Uchild.precision ∧
        θ * min capLow (nextJoinAngle e κ Δ) ≤ Uchild.epsilon := by
  classical
  have hκ58 : 0 < (5 / 8) * κ := by positivity
  obtain ⟨P', I, hnext, hprec, hcaps, hsidemin, -, -, hnum, -⟩ :=
    exists_uniform_child_step_keeping_explicit D P c hp below hfits
      (fun _ S' => FamilyNumbers S' θ W ρ) shiftMax
      (fun R' hext hroom hfit => by
        obtain ⟨R'', hrefines, extension, _, joins, window, hcapsEq, hsideEq, minShift, hshift, hmax, backstep,
          next⟩ := succ P.request P.source P.certified R' hext hroom hfit
        refine ⟨R'', hrefines, extension, joins, window, hcapsEq, hsideEq, minShift, hshift, hmax, backstep, ?_⟩
        intro ρ' hρ'
        obtain ⟨S', hexact, hfloor, hrelation, hexpr, hclock, hphase, hcert, hnumbers⟩ := next ρ' hρ'
        exact ⟨S', hexact, hfloor, hrelation, hexpr, hclock, hphase, hcert, hnumbers⟩)
      δ hδ hδtree ((5 / 8) * κ) hκ58
      (fun c' hc => mul_le_mul_of_nonneg_left (hκU c' hc) (by norm_num))
      e κ Δ he hκ hΔ heU hκU hΔc
  obtain ⟨hangles, hsides, hsp, hjp⟩ := hnum
  -- the angle ceilings of the next request
  have hεn : 0 < nextJoinAngle e κ Δ :=
    lt_min one_pos (lt_min (half_pos he) (div_pos hκ (by positivity)))
  set e' : ℝ := θ * min capLow (nextJoinAngle e κ Δ) with he'
  have he'pos : 0 < e' := mul_pos hθ (lt_min hcapLow hεn)
  have hcapNext : ∀ j, min capLow (nextJoinAngle e κ Δ) ≤ P'.request.maximumJoinEpsilon j := by
    intro j
    rw [hcaps j]
    split_ifs with hj
    · exact min_le_min (hcap p) le_rfl
    · exact (min_le_left _ _).trans (hcap j)
  have hcapNextLe : ∀ j, P'.request.maximumJoinEpsilon j ≤ P.request.maximumJoinEpsilon j := by
    intro j
    rw [hcaps j]
    split_ifs with hj
    · rw [hj]
      exact min_le_left _ _
    · exact le_rfl
  have heps : ∀ q j, e' ≤ (P'.source.family.test q).geometry.epsilon j := fun q j =>
    (mul_le_mul_of_nonneg_left (hcapNext j) hθ.le).trans (hangles q j)
  have hepsGeom : ∀ j, e' ≤ P'.source.geometry.epsilon j := by
    intro j
    have h := heps 0 j
    rw [P'.source.controls.epsilon_fixed 0 j] at h
    exact h
  -- the side weights of the next family
  have hw : ∀ q, (P'.source.family.test q).geometry.sideWeight ≤ wU := by
    intro q
    refine (hsides q).trans ((max_le_max le_rfl ?_).trans hwU)
    rw [hsidemin]
    exact max_le_max hside le_rfl
  -- the source precision of the next coupling
  have hσ' : childCouplingRate σ ρ ρ (isolationRateFree e' δ ((5 / 8) * κ)) ≤
      P'.coupling.coupled.sourcePrecision := by
    rw [hprec]
    exact childCouplingRate_mono hσ hsp hjp ((isolationRateFree_le c he'pos.le).trans
      (isolationRate_mono he'pos.le hδ.le (hepsGeom p) le_rfl le_rfl))
  have hσ'pos : 0 < childCouplingRate σ ρ ρ (isolationRateFree e' δ ((5 / 8) * κ)) :=
    childCouplingRate_pos hσ0 hρ hρ (isolationRateFree_pos he'pos hδ hκ58)
  -- the sum of the angle bounds of the next control
  have hε : ∑ j, P'.coupling.control.epsilon j ≤ capSum := by
    refine le_trans ?_ hcapSum
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← P'.coupling.control.epsilon_fixed 0 j]
    exact ((P'.source.family.test 0).join_epsilon_guard j).trans (hcapNextLe j)
  obtain ⟨L₀, hspeed⟩ := speed P'.request P'.source
  obtain ⟨Uchild, hU, hepsU, -⟩ := exists_uniform_child_upgrade_of_step_weight D P c hp below zero P' I hnext
    e' he'pos heps wU hw N L₀ hN hspeed acoef hacoefpos hacoeff
    (childCouplingRate σ ρ ρ (isolationRateFree e' δ ((5 / 8) * κ))) capSum hσ'pos hσ' hε
  refine ⟨Uchild, hU, ?_⟩
  rw [hepsU]
  exact Finset.le_inf' _ _ fun j _ => hepsGeom j

#print axioms isolationRateFree_le
#print axioms exists_uniform_child_upgrade_explicit

end Hilbert16.CleanRoom
