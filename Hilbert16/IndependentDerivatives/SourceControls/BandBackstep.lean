import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Tails
/-! # Backward intervals for the finite demands of a band expansion

Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77,101–109,291–313.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols
open private unionReq joinReqs demandParts childDemand childReq_isPrefix bandSide realSup labelLive
  bandEval_dom_re bandEval_dom_child requested_live joinReqs_refines_part
  from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem bandJoin_backstep (R : PacketRequest m n k b) (ps : List (PacketRequest m n k b))
    (c : ℝ) (hc : 0 < c) :
    joinReqs { R with backstep := c, backstep_positive := hc }
      (ps.map fun Q => { Q with backstep := c, backstep_positive := hc }) =
      { joinReqs R ps with backstep := c, backstep_positive := hc } := by
  classical
  induction ps generalizing R with
  | nil => rfl
  | cons Q ps ih =>
    have step : unionReq { R with backstep := c, backstep_positive := hc }
        { Q with backstep := c, backstep_positive := hc } =
        { unionReq R Q with backstep := c, backstep_positive := hc } := by
      cases R
      cases Q
      simp only [unionReq, max_self]
    change joinReqs (unionReq _ _) _ = _
    rw [step]
    exact ih (unionReq R Q)

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)

set_option maxHeartbeats 1600000 in
/-- The extension preserves the finite list of children. Each requested
evaluation uses either the given root or the same child as before.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77,101–109,245–313,315–354. -/
theorem bandTail_backstep (hr : RootBackstepStable RE)
    (ht : ∀ a, TailBackstepStable (BD.tail a)) : TailBackstepStable (bandTailCoreOf BA RE) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R hR c hc hX
    let X := R.withBackstep c hc
    have parts : demandParts BA RE X hX = (demandParts BA RE R hR).map
        (fun Q => { Q with backstep := c, backstep_positive := R.backstep_positive.trans_le hc }) := by
      unfold demandParts
      rw [List.map_cons, List.map_map]
      refine congrArg₂ List.cons (hr.demand R hR c hc hX) ?_
      apply List.map_congr_left
      intro a _
      exact (ht a).demand (childReq i π a R) (childReq_isPrefix i hi π a R) c hc
        (childReq_isPrefix i hi π a X)
    change joinReqs (tailRequested i π X) (demandParts BA RE X hX) = _
    rw [parts]
    exact bandJoin_backstep (tailRequested i π R) (demandParts BA RE R hR) c
      (R.backstep_positive.trans_le hc)
  · intro R hR c hc hX W hW hW' T E
    let X := R.withBackstep c hc
    have hre : (reEval BA RE X hX W hW' T E).domain =
        (reEval BA RE R hR W hW T E).domain := by
      unfold reEval
      exact hr.domain R hR c hc hX W _ _ T E
    have hchild (a : ℝ) (ha : a ∈ bandChildKeys i R) :
        (childEval BA RE X hX a ha W hW' T E).domain =
          (childEval BA RE R hR a ha W hW T E).domain := by
      unfold childEval
      exact (ht a).domain (childReq i π a R) (childReq_isPrefix i hi π a R) c hc
        (childReq_isPrefix i hi π a X) W _ _ T E
    change (bandEval BA RE X hX W hW' T E).domain = (bandEval BA RE R hR W hW T E).domain
    funext sign α
    unfold bandEval
    dsimp only
    have hk : bandChildKeys i X = bandChildKeys i R := rfl
    have hl : labelLive i π X sign α = labelLive i π R sign α := rfl
    simp only [hk, hl]
    split_ifs <;> try rfl
    · exact congrFun (congrFun hre sign) α
    · exact congrFun (congrFun (hchild _ _) sign) α
  · intro R c hc K
    change bandSide BA RE (R.withBackstep c hc) K = bandSide BA RE R K
    unfold bandSide
    refine congrArg₂ realSup (hr.side R c hc K) ?_
    apply List.map_congr_left
    intro a _
    exact (ht a).side (childReq i π a R) c hc K
  · intro R hR W hW T E z cover sign α used
    change z ∈ (bandEval BA RE R hR W hW T E).domain sign α
    by_cases hband : α.1.val = i.val
    · rw [bandEval_dom_re BA RE R hR W hW E sign α hband]
      have le := joinReqs_refines_part (tailRequested i π R) (demandParts BA RE R hR)
        (p := RE.demand R hR) List.mem_cons_self
      exact hr.covers R hR W (le.trans hW) T E z cover sign α (bandPart_occurrence used hband)
    · have live := requested_live used.requestedMainLabel
      by_cases hlt : i.val < α.1.val
      · let a := α.2 ⟨i.val, hlt⟩
        by_cases hin : InChild i π a α
        · have ha := (bandChild_requested hi used.requestedMainLabel hin).1
          rw [bandEval_dom_child BA RE R hR W hW E sign α hband hlt ha hin]
          have le := joinReqs_refines_part (tailRequested i π R) (demandParts BA RE R hR)
            (p := childDemand BD a R) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
          exact (ht a).covers (childReq i π a R) (childReq_isPrefix i hi π a R)
            W (le.trans hW) T E z cover sign α (bandChild_occurrence hi used hin)
        · dsimp [a] at hin
          simp only [bandEval, if_neg hband, dif_pos hlt, dif_neg hin, dif_pos live, Set.mem_univ]
      · simp only [bandEval, if_neg hband, dif_neg hlt, dif_pos live, Set.mem_univ]

end Hilbert16.IndependentDerivatives
