import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.CollarChoice
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.ChildNewJoinError
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.ChildOldJoinErrors
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Thresholds
import Hilbert16.PackageProofs.FiniteChildIsolation.Request
import Hilbert16.PackageProofs.FiniteChildIsolation.RequestExtension
/-!
# One precision for the retained and new child joins

The new isolation estimate and the finitely many preceding normalized joins
use one enlarged threshold, a maximum constant and a minimum precision.
Source: 03-separation.tex:270–294,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
open Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

private theorem weaken_join_bound {x K₀ c₀ K c J : ℝ}
    (h : x ≤ K₀ * Real.exp (-c₀ * J)) (hK : K₀ ≤ K) (hc : c ≤ c₀)
    (hK0 : 0 ≤ K) (hJ : 0 ≤ J) : x ≤ K * Real.exp (-c * J) := by
  refine h.trans (mul_le_mul hK ?_ (Real.exp_pos _).le hK0)
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hc hJ])

theorem exists_child_piece_join_errors {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (earlier : EarlierChildrenUpgraded G a) (hp : p.val + 1 < m) (ε : ℝ) (hε : 0 < ε)
    (hchoice : ChildCollarChoice G a earlier
      (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))) :
    ∃ H₀ : RateThreshold m, familyGate (V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family H₀ ∧
      ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ H : RateThreshold m, ThresholdAbove (V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family H H₀ →
      ∀ (sign : Bool) (piece : ∀ j : Fin m, j ≤ ⟨p.val + 1, hp⟩ → FormulaEvaluation
          ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).evaluation ())
          (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a))
          ((((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).geometry.room sign j).domain ∩
            ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).evaluation ()).domain sign
              ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩))
        (j : Fin m) (hj : j < (⟨p.val + 1, hp⟩ : Fin m)) (z : ℂ),
        z ∈ (((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).geometry.room sign j).collar →
        H.Ready ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).path z.re →
        ‖(piece j hj.le).jet [] z -
          (piece ⟨j.val + 1, by omega⟩ (by change j.val + 1 ≤ p.val + 1; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
          K * Real.exp (-c * ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).path.joinCost j z.re) := by
  let h := V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)
  let S := V.state h
  obtain ⟨Hn, hgateN, Kn, cn, hKn, hcn, hnew⟩ := child_new_join_error G a earlier hp ε hε hchoice
  obtain ⟨Ho, hgateO, Ko, co, hKo, hco, hold⟩ := child_old_join_errors G a ε hε hp
  obtain ⟨H₀, hgate, hN, hO⟩ := exists_gated_threshold_above S.family hgateN hgateO
  let K := max Kn Ko
  let c := min cn co
  have hK : 0 < K := hKn.trans_le (le_max_left _ _)
  refine ⟨H₀, hgate, K, c, hK, lt_min hcn hco, ?_⟩
  intro H hAbove sign piece j hj z hz hready
  have hJ : 0 ≤ (S.family.test ()).path.joinCost j z.re :=
    (div_pos (Real.exp_pos _) ((S.family.test ()).geometry.rates_positive sign j z.re hz.1.1)).le
  by_cases heq : j = p
  · subst j
    exact weaken_join_bound (hnew H (thresholdAbove_trans hAbove hN) sign piece z hz hready)
      (le_max_left _ _) (min_le_left _ _) hK.le hJ
  · have hjold : j < p := by change j.val < p.val; have := hj; change j.val < p.val + 1 at this; have hne : j.val ≠ p.val := fun h => heq (Fin.ext h); omega
    exact weaken_join_bound (hold H (thresholdAbove_trans hAbove hO) sign piece j hjold z hz hready)
      (le_max_right _ _) (min_le_right _ _) hK.le hJ

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
