import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.FiniteDecay
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.FiniteRequests
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.NoSource
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.SomeSource
import Hilbert16.MixedLayers.Weighted.Pending.Sources.CurrentCost
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.InitialUses
/-! # A common precision for finitely requested weighted defects -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

theorem assemble (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (hzero : ∀ i sign (j : Fin m) (α : Space j.val),
      (X.plan array R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      (¬ X.LabelWeighted array sign j α ∨ ¬ (0 ≤ X.charge α)) →
      ∀ w direction z, z ∈ ((T.test i).geometry.room sign j).domain →
        z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ →
        liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w direction z = 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ EventuallyInThreshold T fun Kbound H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (X.plan array R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ w ∈ (X.plan array R').working.derivatives, ∀ direction z,
          z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w direction z‖ ≤
            match X.sourceMechanism j.val with
            | none => 0
            | some (node, cos) => Kbound * Real.exp
                (-(c₀ * mechanismCost X.extension node cos ((T.test i).input z))) := by
  classical
  let Rw := (X.plan array R').working
  have hsingle (sign : Bool) (j : Fin m) (α : Space j.val)
      (hmem : Rw.RequestedMainLabel sign ⟨j.castSucc, α⟩) :
      ∃ c : ℝ, 0 < c ∧ EventuallyInThreshold T fun Kbound H =>
        ∀ i w, w ∈ Rw.derivatives → ∀ direction z,
          z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w direction z‖ ≤
            match X.sourceMechanism j.val with
            | none => 0
            | some (node, cos) => Kbound * Real.exp
                (-(c * mechanismCost X.extension node cos ((T.test i).input z))) := by
    by_cases hbad : ¬ X.LabelWeighted array sign j α ∨ ¬ (0 ≤ X.charge α)
    · refine ⟨1, one_pos, 1, ⟨[]⟩, ?_, ?_⟩
      · intro e he; simp at he
      · intro Kbound H hK _hKeep i w _hw direction z hz admitted _hready
        rw [hzero i sign j α hmem hbad w direction z hz admitted, norm_zero]
        split
        · exact le_rfl
        · exact mul_nonneg (by linarith) (Real.exp_pos _).le
    · have hp : X.LabelWeighted array sign j α := by
        by_contra h; exact hbad (Or.inl h)
      have hν : 0 ≤ X.charge α := by
        by_contra h; exact hbad (Or.inr h)
      cases hsrc : X.sourceMechanism j.val with
      | none =>
        obtain ⟨K₁, H₁, hH₁, hvanish⟩ := no_source_label X array R' T hrooms seed E' hE sign j α hmem hp hν hsrc
        refine ⟨1, one_pos, K₁, H₁, hH₁, ?_⟩
        intro Kbound H hK hKeep i w hw direction z hz admitted hready
        have hz₀ := hvanish Kbound H hK hKeep i w hw direction z hz admitted hready
        simpa only [hsrc, hz₀, norm_zero] using (le_rfl : (0 : ℝ) ≤ 0)
      | some p =>
        rcases p with ⟨node, cos⟩
        obtain ⟨c, hc, K₁, H₁, hH₁, hbound⟩ := source_label X array R' T hrooms seed E' hE
          sign j α hmem hp hν node cos hsrc
        refine ⟨c, hc, K₁, H₁, hH₁, ?_⟩
        intro Kbound H hK hKeep i w hw direction z hz admitted hready
        simpa only [hsrc] using hbound Kbound H hK hKeep i w hw direction z hz admitted hready
  let L := (requestedMainLabels Rw).toList
  let P (l : Bool × PacketLabel m) (c Kbound : ℝ) (H : RateThreshold m) : Prop :=
    ∀ sign (j : Fin m) (α : Space j.val), l = (sign, ⟨j.castSucc, α⟩) →
      ∀ i w, w ∈ Rw.derivatives → ∀ direction z,
        z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w direction z‖ ≤
            match X.sourceMechanism j.val with
            | none => 0
            | some (node, cos) => Kbound * Real.exp
                (-(c * mechanismCost X.extension node cos ((T.test i).input z)))
  have hper (l : Bool × PacketLabel m) : ∃ c : ℝ, 0 < c ∧ (l ∈ L → EventuallyInThreshold T (P l c)) := by
    by_cases hl : l ∈ L
    · by_cases hband : l.2.1.val < m
      · let j₀ : Fin m := ⟨l.2.1.val, hband⟩
        let α₀ : Space j₀.val := l.2.2
        have hid : l = (l.1, ⟨j₀.castSucc, α₀⟩) := by
          apply Prod.ext rfl
          apply Sigma.ext
          · exact Fin.ext rfl
          · rfl
        have hmem : Rw.RequestedMainLabel l.1 ⟨j₀.castSucc, α₀⟩ := by
          have asked := Finset.mem_toList.mp hl
          rw [hid] at asked
          exact mem_requestedMainLabels.mp asked
        obtain ⟨c, hc, K₁, H₁, hH₁, hbound⟩ := hsingle l.1 j₀ α₀ hmem
        refine ⟨c, hc, fun _ => ⟨K₁, H₁, hH₁, ?_⟩⟩
        intro Kbound H hK hKeep sign j α heq i w hw direction z hz admitted hready
        obtain ⟨hsign, hj, hα⟩ := labelComponents l hband heq
        subst sign
        subst j
        have ha : α = α₀ := eq_of_heq hα
        subst α
        exact hbound Kbound H hK hKeep i w hw direction z hz admitted hready
      · refine ⟨1, one_pos, fun _ => ⟨0, ⟨[]⟩, ?_, ?_⟩⟩
        · intro e he; simp at he
        · intro Kbound H _hK _hKeep sign j α heq
          have hindex : l.2.1.val = j.val := congrArg (fun u : Bool × PacketLabel m => u.2.1.val) heq
          exact (hband (hindex.le.trans_lt j.isLt)).elim
    · exact ⟨1, one_pos, fun h => (hl h).elim⟩
  choose c hc hlocal using hper
  let c₀ := L.foldr (fun l b => min (c l) b) 1
  have hc₀ : 0 < c₀ := foldr_min_pos L c 1 one_pos (fun l _ => hc l)
  have hlow (l : Bool × PacketLabel m) (hl : l ∈ L) : c₀ ≤ c l := foldr_min_le L c 1 hl
  have hlower (l : Bool × PacketLabel m) (hl : l ∈ L) : EventuallyInThreshold T (P l c₀) := by
    obtain ⟨K₁, H₁, hH₁, hbound⟩ := hlocal l hl
    refine ⟨max 1 K₁, H₁, hH₁, ?_⟩
    intro Kbound H hK hKeep sign j α heq i w hw direction z hz admitted hready
    have hb := hbound Kbound H ((le_max_right 1 K₁).trans hK) hKeep sign j α heq i w hw direction z hz admitted hready
    have hK₀ : 0 ≤ Kbound := zero_le_one.trans ((le_max_left 1 K₁).trans hK)
    cases hsrc : X.sourceMechanism j.val with
    | none => simpa only [hsrc] using hb
    | some p =>
      rcases p with ⟨node, cos⟩
      have hcost : 0 ≤ mechanismCost X.extension node cos ((T.test i).input z) :=
        (SourceFactory.mechanismCost_positive X.extension (T.test i) (hrooms i) hz node cos
          (X.sourceMechanism_spec j node cos hsrc).2.2.2).le
      have hExp : Real.exp (-(c l * mechanismCost X.extension node cos ((T.test i).input z))) ≤
          Real.exp (-(c₀ * mechanismCost X.extension node cos ((T.test i).input z))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hlow l hl) hcost))
      have hb' := hb
      simp only [hsrc] at hb'
      have hnext := hb'.trans (mul_le_mul_of_nonneg_left hExp hK₀)
      simpa only [hsrc] using hnext
  obtain ⟨K₀, H₀, hH₀, hall⟩ := eventuallyForallMem T L (fun l _ Kbound H => P l c₀ Kbound H) hlower
  refine ⟨c₀, hc₀, K₀, H₀, hH₀, ?_⟩
  intro Kbound H hK hKeep i sign j α hmem w hw direction z hz admitted hready
  have hl : (sign, ⟨j.castSucc, α⟩) ∈ L := Finset.mem_toList.mpr (mem_requestedMainLabels.mpr hmem)
  exact hall Kbound H hK hKeep (sign, ⟨j.castSucc, α⟩) hl sign j α rfl i w hw direction z hz admitted hready

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
