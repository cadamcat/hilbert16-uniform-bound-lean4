import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundAtlas
import Hilbert16.OwningSymbols.BackgroundEval
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.Pending.BackgroundDemandMono
import Hilbert16.OwningSymbols.Pending.BackgroundLabelBounds
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
/-! # Original sources for a background tail

Source: 03-separation.tex:91–205; 04-calculus.tex:101–158,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open private backgroundSources requestedSourceObject_of_demand requestedBackground_use
  from Hilbert16.OwningSymbols.Pending.BackgroundLabelBounds

/-- At the analytic threshold the original packet comparisons already hold.
On the prefix take the original source index and its cutoff on each active
occurrence. Its precision and cost therefore have factor one, with the packet's
own join reserve. The jets vanish outside the prefix.
Source: 03-separation.tex:91–205 and 04-calculus.tex:101–158,356–402,407–429. -/
theorem backgroundLabelBounds_select_sources (C : PacketCore Tag F n b)
    (l p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (W : PacketRequest m n k b)
    (hW : (backgroundRoomDemand (C.backgroundAtlas l) l p π R).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (LB : TailLabelBoundsOn (backgroundDemand l p π R) (restrictedAtlas C l p π) A E B
      (fun a => backgroundEval C l p π R hR W ((backgroundRoomDemand_refines _ _ _ _ _).trans hW)
        (A.test a) (E a))) :
    Nonempty { LB' : TailLabelBoundsOn (backgroundDemand l p π R) (restrictedAtlas C l p π) A E B
        (fun a => backgroundEval C l p π R hR W ((backgroundRoomDemand_refines _ _ _ _ _).trans hW)
          (A.test a) (E a)) //
      TailSourceFactorOutput B LB' 1 ∧
        LB'.sourcePrecision = B.sourcePrecision ∧ LB'.sourceCount = B.sourceCount ∧
        LB'.lossFactor = LB.lossFactor ∧ LB'.lossOffset = LB.lossOffset } := by
  have hW_bg : (backgroundDemand l p π R).Refines W := (backgroundRoomDemand_refines _ _ _ _ _).trans hW
  let L := fun a => backgroundEval C l p π R hR W hW_bg (A.test a) (E a)
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset (L i).room
  have hL := fun a => backgroundEval_spec C l p π R hR W hW_bg (A.test a) (E a)
  let K := max LB.constant B.constant
  have h_LB_le : LB.constant ≤ K := le_max_left _ _
  have h_B_le : B.constant ≤ K := le_max_right _ _
  have off := fun i => backgroundEval_domain_outside C l p π R hR W hW_bg (A.test i) (E i)
  have back : R.backstep ≤ W.backstep := hW_bg.2.2.2.2.2.2.2.2.2.2.1
  have hready_B : ∀ i u, LB.threshold.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u :=
    fun _ _ h e he => h e (LB.threshold_base e he)
  let LB' : TailLabelBoundsOn (backgroundDemand l p π R) (restrictedAtlas C l p π) A E B L := {
    constant := K
    constant_positive := LB.constant_positive.trans_le h_LB_le
    threshold := LB.threshold
    threshold_expressions := LB.threshold_expressions
    threshold_base := LB.threshold_base
    cap_control := LB.cap_control
    coverage := LB.coverage
    growth := fun i sign j α word hword z hz => by
      have hg := LB.growth i sign j α word hword z hz
      have hzdom : z ∈ ((A.test i).geometry.room sign j).domain :=
        (orig i sign j .band hz.1.1).1
      have hs : 0 ≤ (((A.test i).geometry.determination sign j).scale j z).re :=
        ((A.test i).geometry.scale_re_positive le_rfl hzdom).le
      have he : 0 ≤ (A.test i).path.enteringExceptional j :=
        (A.test i).path.enteringExceptional_nonnegative j
      have h1 : LB.constant * (((A.test i).geometry.determination sign j).scale j z).re ≤
          K * (((A.test i).geometry.determination sign j).scale j z).re :=
        mul_le_mul_of_nonneg_right h_LB_le hs
      have h2 : LB.constant * (A.test i).path.enteringExceptional j ≤
          K * (A.test i).path.enteringExceptional j :=
        mul_le_mul_of_nonneg_right h_LB_le he
      exact hg.trans (add_le_add h1 h2)
    side_growth := fun i sign j α word hword z hz ha => by
      have hsg := LB.side_growth i sign j α word hword z hz ha
      have hzdom : z ∈ ((A.test i).geometry.room sign j).domain :=
        (orig i sign j .fringe hz.1).1
      have hs : 0 ≤ (((A.test i).geometry.determination sign j).scale j z).re :=
        ((A.test i).geometry.scale_re_positive le_rfl hzdom).le
      have h1 : LB.constant * (((A.test i).geometry.determination sign j).scale j z).re ≤
          K * (((A.test i).geometry.determination sign j).scale j z).re :=
        mul_le_mul_of_nonneg_right h_LB_le hs
      exact hsg.trans h1
    sourceCount := B.sourceCount
    sourcePrecision := B.sourcePrecision
    sourcePrecision_positive := B.sourcePrecision_positive
    sources := fun i sign j α ha word hw direction =>
      backgroundSources (C := C) hW_bg A E B LB.threshold hready_B L hL off
        i sign j α ha word hw direction
    source_count := by
      intro i sign j α ha word hw direction
      by_cases hp : UnderPrefix p π ⟨j.castSucc, α⟩
      · unfold backgroundSources
        rw [dite_eq_left hp]
        exact B.source_count i sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
          (requestedSourceObject_of_demand C hW_bg ha) word (hW_bg.2.2.1 hw) direction
      · unfold backgroundSources
        rw [dite_eq_right hp]
        exact Nat.zero_le _
    source_precision := by
      intro i sign j α ha word hw direction
      by_cases hp : UnderPrefix p π ⟨j.castSucc, α⟩
      · unfold backgroundSources
        rw [dite_eq_left hp]
        intro q
        exact B.source_precision i sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
          (requestedSourceObject_of_demand C hW_bg ha) word (hW_bg.2.2.1 hw) direction q
      · unfold backgroundSources
        rw [dite_eq_right hp]
        intro q
        exact q.elim0
    source_prefactor := by
      intro i sign j α ha word hw direction
      by_cases hp : UnderPrefix p π ⟨j.castSucc, α⟩
      · unfold backgroundSources
        rw [dite_eq_left hp]
        intro q
        exact (B.source_prefactor i sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
          (requestedSourceObject_of_demand C hW_bg ha) word (hW_bg.2.2.1 hw) direction q).trans h_B_le
      · unfold backgroundSources
        rw [dite_eq_right hp]
        intro q
        exact q.elim0
    source_cost := by
      intro i sign j α ha word hw direction
      by_cases hp : UnderPrefix p π ⟨j.castSucc, α⟩
      · unfold backgroundSources
        rw [dite_eq_left hp]
        intro q
        exact B.source_cost_lower i sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
          (requestedSourceObject_of_demand C hW_bg ha) word (hW_bg.2.2.1 hw) direction q
      · unfold backgroundSources
        rw [dite_eq_right hp]
        intro q
        exact q.elim0
    lossFactor := LB.lossFactor
    lossFactor_nonnegative := LB.lossFactor_nonnegative
    lossOffset := LB.lossOffset
    lossOffset_nonnegative := LB.lossOffset_nonnegative
    safe_columns := fun i u col => (LB.safe_columns i u col).mono (fun _ hw => hw) h_LB_le
    losses := LB.losses
    join_losses := LB.join_losses
  }
  have hFactor : TailSourceFactorOutput B LB' 1 := {
    factor_nonnegative := zero_le_one
    common_precision := by rw [one_mul]
    reserve_dominates := by
      refine ⟨B.joinReserve, le_rfl, B.joinReserve_lt_one, ?_⟩
      intro i sign j α ha word hw direction
      by_cases hp : UnderPrefix p π ⟨j.castSucc, α⟩
      · dsimp only [LB']
        unfold backgroundSources
        rw [dite_eq_left hp]
        intro q v hjoin
        have hreq : RequestedSourceObject (C := C) W sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩) :=
          requestedSourceObject_of_demand C hW_bg ha
        refine ⟨⟨i, sign, j, .backgroundRaw l sign ⟨j.castSucc, α⟩, hreq, word,
          hW_bg.2.2.1 hw, direction, q⟩, hjoin, rfl, rfl, rfl, ?_, le_rfl⟩
        intro z hz
        exact ⟨⟨⟨orig i sign j .band hz.1.1.1, (sub_le_sub_left back _).trans hz.1.1.2.1,
          hready_B i z.re hz.1.1.2.2⟩, requestedBackground_use (T := A.test i) hW_bg
            (PacketTest.mainDemandAt_mono (orig i) hz.1.2)⟩, hz.2⟩
      · dsimp only [LB']
        unfold backgroundSources
        rw [dite_eq_right hp]
        intro q
        exact q.elim0
    sources_retained := by
      intro i sign j α ha word hw direction
      by_cases hp : UnderPrefix p π ⟨j.castSucc, α⟩
      · dsimp only [LB']
        unfold backgroundSources
        rw [dite_eq_left hp]
        intro q
        have hhw : word ∈ W.derivatives := hW_bg.2.2.1 hw
        have hreq : RequestedSourceObject (C := C) W sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩) :=
          requestedSourceObject_of_demand C hW_bg ha
        refine ⟨⟨i, sign, j, .backgroundRaw l sign ⟨j.castSucc, α⟩, hreq, word, hhw, direction, q⟩,
          rfl, rfl, rfl, heq_of_eq rfl, rfl, ?_, ?_, ?_⟩
        · rw [one_mul]
          exact le_rfl
        · rw [one_mul]
          exact le_rfl
        · intro z hz
          exact ⟨⟨⟨orig i sign j .band hz.1.1.1, (sub_le_sub_left back _).trans hz.1.1.2.1,
            hready_B i z.re hz.1.1.2.2⟩, requestedBackground_use (T := A.test i) hW_bg
              (PacketTest.mainDemandAt_mono (orig i) hz.1.2)⟩, hz.2⟩
      · dsimp only [LB']
        unfold backgroundSources
        rw [dite_eq_right hp]
        intro q
        exact q.elim0
  }
  exact ⟨⟨LB', hFactor, rfl, rfl, rfl, rfl⟩⟩

end Hilbert16.IndependentDerivatives
