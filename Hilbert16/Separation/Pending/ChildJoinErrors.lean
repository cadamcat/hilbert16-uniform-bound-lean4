import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ChildCollarChoice
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.Pending.ChildIsolationEstimate
import Hilbert16.Separation.Pending.ChildNewJoinError
import Hilbert16.Separation.Pending.ChildOldJoinErrors
import Hilbert16.Separation.Pending.ChildRequestExtension
import Hilbert16.Separation.Pending.GatedThresholdAbove
import Hilbert16.Separation.Pending.StatePacket
import Hilbert16.Separation.UniformFamilies
/-!
# Join errors of the child coupling on the later state

On the later state of the child request, adjacent pieces of the coupling at
level `p + 1` differ on every collar by `O(exp (−c · joinCost))`: at the new join
`p` the difference is the isolation formula (`exists_child_isolation_estimate`);
at an old join `j < p` it is the join error of the parent coupling transported
to the later state (same path, same lifts, the backgrounds agree to Taylor
order two), times the common normalization factor.
Source: 03-separation.tex:270–294, 1065–1111.
-/

noncomputable section

namespace Hilbert16.Separation

open Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/- The new join estimate `child_new_join_error` and the old join estimates
`child_old_join_errors` use possibly different gated thresholds and exponential constants. Refine
the thresholds with `exists_gated_threshold_above`, then take the maximum of the constants and the
minimum of the precisions. Every join below `p + 1` is either the new join at `p` or an old join
below `p`; nonnegativity of join cost lets both bounds use the common precision. -/
/-- Assembly: the new join from the isolation estimate (`child_new_join_error`) and the old joins
(`child_old_join_errors`), with a common maximum constant and minimum precision. -/
theorem exists_child_piece_join_errors {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (earlier : EarlierChildrenUpgraded G a)
    (hp : p.val + 1 < m) (ε : ℝ) (hε : 0 < ε)
    (hchoice : ChildCollarChoice G a earlier (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))) :
    ∃ H₀ : RateThreshold m, familyGate (V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family H₀ ∧
      ∃ K β : ℝ, 0 < K ∧ 0 < β ∧
      ∀ H : RateThreshold m, ThresholdAbove (V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family H H₀ →
      ∀ (sign : Bool) (piece : ∀ j : Fin m, j ≤ ⟨p.val + 1, hp⟩ → FormulaEvaluation
          ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).evaluation ())
          (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a))
          ((((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).geometry.room sign j).domain ∩
            ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).evaluation ()).domain sign
              ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩)),
        ∃ J : PieceJoinErrors piece H, J.joinConstant ≤ K ∧ β ≤ J.joinPrecision := by
  classical
  let h : V.History :=
    V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)
  let S : PacketPathState C := V.state h
  let T := S.family.test ()
  obtain ⟨Hn, hgateN, Kn, cn, hKn, hcn, hnew⟩ :=
    child_new_join_error G a earlier hp ε hε hchoice
  obtain ⟨Ho, hgateO, Ko, co, hKo, hco, hold⟩ :=
    child_old_join_errors G a ε hε hp
  obtain ⟨H₀, hgate, hAboveN, hAboveO⟩ :=
    exists_gated_threshold_above (A := S.family) hgateN hgateO
  let K : ℝ := max Kn Ko
  let β : ℝ := min cn co
  have hK : 0 < K := by
    exact lt_of_lt_of_le hKn (le_max_left _ _)
  have hβ : 0 < β := by
    exact lt_min hcn hco
  refine ⟨H₀, hgate, K, β, hK, hβ, ?_⟩
  intro H hAbove sign piece
  have hAboveN' :
      ThresholdAbove S.family H Hn := fun i u hready => hAboveN i u (hAbove i u hready)
  have hAboveO' :
      ThresholdAbove S.family H Ho := fun i u hready => hAboveO i u (hAbove i u hready)
  let J : PieceJoinErrors piece H := {
    joinConstant := K
    joinConstant_positive := hK
    joinPrecision := β
    joinPrecision_positive := hβ
    join_error := by
      intro j hj z hz hready
      have hcost : 0 ≤ T.path.joinCost j z.re :=
        div_nonneg (Real.exp_pos _).le
          (T.geometry.rates_positive sign j z.re hz.1.1).le
      by_cases hjnew : j.val = p.val
      · have hjp : j = p := Fin.ext hjnew
        subst j
        have hbound := hnew H hAboveN' sign piece z hz hready.2
        have hprec : β * T.path.joinCost p z.re ≤
            cn * T.path.joinCost p z.re :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hcost
        have hneg : -cn * T.path.joinCost p z.re ≤
            -β * T.path.joinCost p z.re := by
          calc
            -cn * T.path.joinCost p z.re = -(cn * T.path.joinCost p z.re) := by ring
            _ ≤ -(β * T.path.joinCost p z.re) := neg_le_neg hprec
            _ = -β * T.path.joinCost p z.re := by ring
        have hexp : Real.exp (-cn * T.path.joinCost p z.re) ≤
            Real.exp (-β * T.path.joinCost p z.re) :=
          Real.exp_le_exp.mpr hneg
        have hfactor : Kn * Real.exp (-cn * T.path.joinCost p z.re) ≤
            K * Real.exp (-β * T.path.joinCost p z.re) :=
          mul_le_mul (le_max_left _ _) hexp (Real.exp_pos _).le hK.le
        exact hbound.trans hfactor
      · have hjold : j < p := by
          change j.val < p.val
          have h : j.val < p.val + 1 := by
            change j.val < p.val + 1 at hj
            exact hj
          omega
        have hbound := hold H hAboveO' sign piece j hjold z hz hready.2
        have hprec : β * T.path.joinCost j z.re ≤
            co * T.path.joinCost j z.re :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hcost
        have hneg : -co * T.path.joinCost j z.re ≤
            -β * T.path.joinCost j z.re := by
          calc
            -co * T.path.joinCost j z.re = -(co * T.path.joinCost j z.re) := by ring
            _ ≤ -(β * T.path.joinCost j z.re) := neg_le_neg hprec
            _ = -β * T.path.joinCost j z.re := by ring
        have hexp : Real.exp (-co * T.path.joinCost j z.re) ≤
            Real.exp (-β * T.path.joinCost j z.re) :=
          Real.exp_le_exp.mpr hneg
        have hfactor : Ko * Real.exp (-co * T.path.joinCost j z.re) ≤
            K * Real.exp (-β * T.path.joinCost j z.re) :=
          mul_le_mul (le_max_right _ _) hexp (Real.exp_pos _).le hK.le
        exact hbound.trans hfactor
  }
  exact ⟨J, le_rfl, le_rfl⟩

end Hilbert16.Separation
