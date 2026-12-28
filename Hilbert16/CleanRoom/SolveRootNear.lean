import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BranchCenter
import Hilbert16.CleanRoom.BranchReplayEventually
/-! # A lifted solve root is close to the center solve root

A center solve and a lifted solve, both regular branches read along affine
maps of norm at most one of a common source, with equations close to a high
power on source balls about the anchors, have roots that are `C^k`-close to
any accuracy on source balls of a power fixed before the problems. The lifted
root is recognized through the uniqueness of its own branch, once the center
root at the anchors lies within half its radius of its root.
Source: `05-elimination.tex:319–332,475–571`, `04-calculus.tex:675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

/-- A lifted solve root is `C^k`-close to the center solve root. -/
theorem solve_root_near (k a : ℕ) :
    ∃ (a' : ℕ) (d : ℕ → ℕ), a ≤ a' ∧ ∀ (n w : ℕ) (r : NumericalWidth),
    ∃ (sourceExponent : ℕ) (derivativeExponent : ℕ → ℕ) (neededAccuracy : ℕ → ℕ),
    ∀ {pU pW : ℕ} (PU : RealRegularImplicitProblem pU w) (BU : RealOrdinaryBranch PU)
      (PW : RealRegularImplicitProblem pW w) (BW : RealOrdinaryBranch PW)
      (ΦU : Space n →L[ℝ] Space pU) (cU : ℕ → Space pU)
      (ΦW : Space n →L[ℝ] Space pW) (cW : ℕ → Space pW) (α : ℕ → Space n)
      {s C M : ℝ} (T₀ : ℕ), 0 < s → 0 < C → 0 ≤ M → ‖ΦU‖ ≤ 1 → ‖ΦW‖ ≤ 1 →
      (∀ᶠ q in atTop,
        MapsTo (fun x => ΦU x + cU q) (ball (α q) (s * r.value q ^ a)) PU.sourceDomain) →
      (∀ᶠ q in atTop, ∀ y ∈ ball (α q) (s * r.value q ^ a),
        ‖fderiv ℝ (fun z => PU.equation (Fin.append (ΦU z + cU q) (BU.value (ΦU y + cU q)))) y‖ ≤
          M) →
      (∀ᶠ q in atTop,
        ball (Fin.append (α q) (BU.value (ΦU (α q) + cU q))) (s * r.value q ^ a) ⊆
          alongDomain PU.ambient ΦU (cU q) ∧
        ∀ j, 1 ≤ j → j ≤ max k 2 + 1 →
          ∀ z ∈ ball (Fin.append (α q) (BU.value (ΦU (α q) + cU q))) (s * r.value q ^ a),
            ‖iteratedFDeriv ℝ j (alongField PU.equation ΦU (cU q)) z‖ ≤ C) →
      (∀ᶠ q in atTop,
        MapsTo (fun x => ΦW x + cW q) (ball (α q) (s * r.value q ^ a)) PW.sourceDomain) →
      (∀ᶠ q in atTop,
        ball (Fin.append (α q) (BU.value (ΦU (α q) + cU q))) (s * r.value q ^ a) ⊆
          alongDomain PW.ambient ΦW (cW q)) →
      (∀ᶠ q in atTop, ‖BU.value (ΦU (α q) + cU q) - PW.root‖ ≤ PW.radius / 2) →
      (∀ᶠ q in atTop, ∀ j ≤ max k 2 + 1,
        ∀ z ∈ ball (Fin.append (α q) (BU.value (ΦU (α q) + cU q))) (s * r.value q ^ a),
          ‖iteratedFDeriv ℝ j (fun y => alongField PW.equation ΦW (cW q) y -
            alongField PU.equation ΦU (cU q) y) z‖ ≤ C * r.value q ^ T₀) →
      ∀ accuracy, neededAccuracy accuracy ≤ T₀ →
        ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ q in atTop,
          ∀ x ∈ ball (α q) (c * r.value q ^ sourceExponent),
            (∀ j ≤ k, ‖iteratedFDeriv ℝ j
              (fun y => BW.value (ΦW y + cW q) - BU.value (ΦU y + cU q)) x‖ ≤
                K * r.value q ^ accuracy) ∧
            (∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j (fun y => BW.value (ΦW y + cW q)) x‖ ≤
              K * (r.value q ^ derivativeExponent j)⁻¹) := by
  obtain ⟨a', d, haa', hbc⟩ := branch_center k a
  refine ⟨a', d, haa', fun n w r => ?_⟩
  obtain ⟨sE, dE, needed, hbr⟩ := branch_replay_eventually n w k a' d r
  refine ⟨sE, dE, needed, ?_⟩
  intro pU pW PU BU PW BW ΦU cU ΦW cW α s C M T₀ hs hC hM hΦU _hΦW cMaps cBound cJets wMaps
    wRoom wRoot close acc hacc
  obtain ⟨s', C', L, hs', hs's, hC', hL, center⟩ :=
    hbc PU BU r ΦU cU α hs hC hM hΦU cMaps cBound cJets
  have rpos := r.positive
  have rle := r.small
  set C'' : ℝ := max C' C with hC''
  have h1 : C' ≤ C'' := le_max_left _ _
  have h2 : C ≤ C'' := le_max_right _ _
  refine hbr α (fun q => alongField PU.equation ΦU (cU q)) (fun q => alongField PW.equation ΦW (cW q))
    (fun q => alongDomain PU.ambient ΦU (cU q)) (fun q => alongDomain PW.ambient ΦW (cW q))
    (fun q x => BU.value (ΦU x + cU q)) (fun q x => BW.value (ΦW x + cW q)) (s := s') (C := C'')
    (L := L) (ε := PW.radius / 2) T₀ hs' (lt_of_lt_of_le hC' h1) hL (half_pos PW.radius_positive)
    ?_ acc hacc
  filter_upwards [center, wMaps, wRoom, wRoot, close] with q hc hwm hwr hwroot hcl
  obtain ⟨o, an, sub, ana, eqn, jac, jets, roots⟩ := hc
  have rq := rpos q
  have le1 : s' * r.value q ^ a' ≤ s * r.value q ^ a :=
    mul_le_mul hs's (pow_le_pow_of_le_one rq.le (rle q) haa') (pow_nonneg rq.le _) hs.le
  have smx : ∀ {x : Space n}, x ∈ ball (α q) (s' * r.value q ^ a') →
      x ∈ ball (α q) (s * r.value q ^ a) := fun hx => ball_subset_ball le1 hx
  have smz : ∀ {z y : Space (n + w)}, z ∈ ball y (s' * r.value q ^ a') →
      z ∈ ball y (s * r.value q ^ a) := fun hz => ball_subset_ball le1 hz
  have openW : IsOpen (alongDomain PW.ambient ΦW (cW q)) :=
    PW.ambient_open.preimage ((sourceAlong ΦW).continuous.add continuous_const)
  refine ⟨o, openW, an, fun z hz => ?_, fun z hz => ⟨sub hz, ?_⟩, ana, eqn,
    fun x hx => ?_, fun j hj1 hj z hz => (jets j hj1 hj z hz).trans h1,
    fun j hj1 hj x hx => (roots j hj1 hj x hx).trans
      (mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 (pow_nonneg rq.le _))),
    fun j hj z hz => (hcl j hj z (smz hz)).trans
      (mul_le_mul_of_nonneg_right h2 (pow_nonneg rq.le _)),
    fun x hx => ⟨?_, fun v hv heq => ?_⟩⟩
  · exact AnalyticAt.comp (g := PW.equation) (f := fun z => sourceAlong ΦW z + Fin.append (cW q) 0)
      (PW.analytic _ hz) (((sourceAlong ΦW).analyticAt z).add analyticAt_const)
  · exact hwr (smz hz)
  · obtain ⟨e, he, hb⟩ := jac x hx
    exact ⟨e, he, hb.trans h1⟩
  · show alongField PW.equation ΦW (cW q) (Fin.append x (BW.value (ΦW x + cW q))) = 0
    rw [alongField_append]
    exact BW.equation _ (hwm (smx hx))
  · have heq' : PW.equation (Fin.append (ΦW x + cW q) v) = 0 := by
      have := heq
      rwa [alongField_append] at this
    refine BW.unique _ (hwm (smx hx)) v ?_ heq'
    rw [mem_closedBall, dist_eq_norm]
    calc ‖v - PW.root‖ ≤ ‖v - BU.value (ΦU (α q) + cU q)‖ +
          ‖BU.value (ΦU (α q) + cU q) - PW.root‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ PW.radius / 2 + PW.radius / 2 := add_le_add hv hwroot
      _ = PW.radius := by ring

#print axioms solve_root_near

end Hilbert16.CleanRoom
