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
import Hilbert16.CleanRoom.Calculus.AngularMixedDefectLabel
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.FiniteDecay
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.FiniteRequests
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.NoSource
import Hilbert16.MixedLayers.Weighted.Pending.Sources.CurrentCost
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.InitialUses
/-! # The common prescribed rate of mixed defects

The finite label set and the finite derivative order fix a positive
minimum of the cutoff decay rates. The unsourced raw labels contribute
zero defect. The estimates are uniform from the combined threshold.
Source: 08-mixed.tex:707–768,1041–1071,1185–1222; 04-calculus.tex:42–77.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

open private raw_defect_zero_of_not_weighted from Hilbert16.MixedLayers.Weighted.Pending.DefectBound

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private def LabelDefectBound (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R).working ι)
    (E : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (sign : Bool) (j : Fin m) (α : Space j.val) (c Kbound : ℝ) (H : RateThreshold m) : Prop :=
  ∀ i w, w ∈ (X.plan array R).working.derivatives → ∀ direction z,
    z ∈ ((T.test i).geometry.room sign j).domain →
    z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
    ‖liftedDefect ((E i).raw sign ⟨j.castSucc, α⟩) w direction z‖ ≤
      match X.sourceMechanism j.val with
      | none => 0
      | some (node, cos) => Kbound * Real.exp
          (-(c * mechanismCost X.extension node cos ((T.test i).input z)))

private theorem labelDefectRate (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (sign : Bool) (j : Fin m) (α : Space j.val) (J : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (R : PacketRequest m n k b),
      (X.plan array R).working.derivatives.sup List.length + 1 ≤ J →
      (X.plan array R).working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      ∀ {ι : Type} (T : ControlledPacketTests F b (X.plan array R).working ι)
      (seed E : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i)),
      (∀ i, ChartTestRooms X.extension (T.test i)) →
      (∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E i)) →
      EventuallyInThreshold T (LabelDefectBound X array R T E sign j α c) := by
  classical
  by_cases bad : ¬ X.LabelWeighted array sign j α ∨ ¬ (0 ≤ X.charge α)
  · refine ⟨1, one_pos, ?_⟩
    intro R _ hmem ι T seed E hrooms hE
    refine ⟨1, ⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    · intro bound H hK _ i w _ direction z hz admitted _
      rw [raw_defect_zero_of_not_weighted X array R T E hmem bad i w direction hz admitted, norm_zero]
      split
      · exact le_rfl
      · exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have weighted : X.LabelWeighted array sign j α := by
    by_contra h
    exact bad (Or.inl h)
  have charge : 0 ≤ X.charge α := by
    by_contra h
    exact bad (Or.inr h)
  cases hsrc : X.sourceMechanism j.val with
  | none =>
    refine ⟨1, one_pos, ?_⟩
    intro R _ hmem ι T seed E hrooms hE
    obtain ⟨bound, H, listed, vanishes⟩ :=
      no_source_label X array R T hrooms seed E hE sign j α hmem weighted charge hsrc
    refine ⟨bound, H, listed, ?_⟩
    intro Kbound H' hK retained i w hw direction z hz admitted ready
    have hz₀ := vanishes Kbound H' hK retained i w hw direction z hz admitted ready
    simpa only [LabelDefectBound, hsrc, hz₀, norm_zero] using (le_rfl : (0 : ℝ) ≤ 0)
  | some pair =>
    obtain ⟨node, cos⟩ := pair
    obtain ⟨c, hc, read⟩ := source_label_fixed X array sign j α weighted charge node cos hsrc J
    refine ⟨c, hc, ?_⟩
    intro R hJ hmem ι T seed E hrooms hE
    obtain ⟨K₁, H₁, listed, bounded⟩ := read R hJ hmem T seed E hrooms hE
    refine ⟨K₁, H₁, listed, ?_⟩
    intro Kbound H hK retained i w hw direction z hz admitted ready
    simpa only [LabelDefectBound, hsrc] using
      bounded Kbound H hK retained i w hw direction z hz admitted ready

/-- A fixed finite label set and derivative order supply a positive
cutoff exponent for every controlled family. -/
theorem defectBound_of_labels (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (labels : Finset (Bool × PacketLabel m)) (J : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (R : PacketRequest m n k b),
      requestedMainLabels (X.plan array R).working ⊆ labels →
      (X.plan array R).working.derivatives.sup List.length + 1 ≤ J →
      ∀ {ι : Type} (T : ControlledPacketTests F b (X.plan array R).working ι)
      (seed E : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i)),
      (∀ i, ChartTestRooms X.extension (T.test i)) →
      (∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E i)) →
      EventuallyInThreshold T fun Kbound H =>
        ∀ sign (j : Fin m) (α : Space j.val),
          (X.plan array R).working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
          LabelDefectBound X array R T E sign j α c₀ Kbound H := by
  classical
  choose perRate perPositive perRead using fun sign j α => labelDefectRate X array sign j α J
  let c (label : Bool × PacketLabel m) : ℝ :=
    if h : label.2.1.val < m then perRate label.1 ⟨label.2.1.val, h⟩ label.2.2 else 1
  have cpos (label : Bool × PacketLabel m) : 0 < c label := by
    unfold c
    split_ifs
    · exact perPositive _ _ _
    · exact one_pos
  let c₀ := labels.toList.foldr (fun label acc => min (c label) acc) 1
  refine ⟨c₀, foldr_min_pos _ c 1 one_pos (fun l _ => cpos l), ?_⟩
  intro R subset hJ ι T seed E hrooms hE
  let L := (requestedMainLabels (X.plan array R).working).toList
  let Wanted (label : Bool × PacketLabel m) (Kbound : ℝ) (H : RateThreshold m) : Prop :=
    ∀ sign (j : Fin m) (α : Space j.val), label = (sign, ⟨j.castSucc, α⟩) →
      LabelDefectBound X array R T E sign j α c₀ Kbound H
  have hlabel (label : Bool × PacketLabel m) (hmem : label ∈ L) :
      EventuallyInThreshold T (Wanted label) := by
    by_cases hband : label.2.1.val < m
    · let j₀ : Fin m := ⟨label.2.1.val, hband⟩
      let α₀ : Space j₀.val := label.2.2
      have hid : label = (label.1, ⟨j₀.castSucc, α₀⟩) := by
        apply Prod.ext rfl
        apply Sigma.ext
        · exact Fin.ext rfl
        · rfl
      have requested : (X.plan array R).working.RequestedMainLabel label.1 ⟨j₀.castSucc, α₀⟩ := by
        apply mem_requestedMainLabels.mp
        rw [← hid]
        exact Finset.mem_toList.mp hmem
      obtain ⟨K₁, H₁, listed, bounded⟩ :=
        perRead label.1 j₀ α₀ R hJ requested T seed E hrooms hE
      have hrate : c₀ ≤ perRate label.1 j₀ α₀ := by
        have h := foldr_min_le labels.toList c 1
          (Finset.mem_toList.mpr (subset (Finset.mem_toList.mp hmem)))
        simpa only [c, dif_pos hband, j₀, α₀] using h
      refine ⟨max 1 K₁, H₁, listed, ?_⟩
      intro Kbound H hK retained sign j α equal
      obtain ⟨hsign, hj, hα⟩ := labelComponents label hband equal
      subst sign
      subst j
      have ha : α = α₀ := eq_of_heq hα
      subst α
      intro i w hw direction z hz admitted ready
      have hp := bounded Kbound H ((le_max_right 1 K₁).trans hK) retained i w hw direction z hz admitted ready
      have hK0 : 0 ≤ Kbound := zero_le_one.trans ((le_max_left 1 K₁).trans hK)
      cases hsrc : X.sourceMechanism j₀.val with
      | none => simpa only [LabelDefectBound, hsrc] using hp
      | some pair =>
        obtain ⟨node, cos⟩ := pair
        have hcost : 0 ≤ mechanismCost X.extension node cos ((T.test i).input z) :=
          (SourceFactory.mechanismCost_positive X.extension (T.test i) (hrooms i) hz node cos
            (X.sourceMechanism_spec j₀ node cos hsrc).2.2.2).le
        simp only [LabelDefectBound, hsrc] at hp ⊢
        exact hp.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hrate hcost))) hK0)
    · refine ⟨0, ⟨[]⟩, ?_, ?_⟩
      · intro e he
        simp at he
      · intro Kbound H _ _ sign j α heq
        have index : label.2.1.val = j.val :=
          congrArg (fun u : Bool × PacketLabel m => u.2.1.val) heq
        exact (hband (index.le.trans_lt j.isLt)).elim
  obtain ⟨K₀, H₀, listed, all⟩ := eventuallyForallMem T L (fun l _ => Wanted l) hlabel
  refine ⟨K₀, H₀, listed, ?_⟩
  intro Kbound H hK retained sign j α requested
  have member : (sign, ⟨j.castSucc, α⟩) ∈ L := Finset.mem_toList.mpr (mem_requestedMainLabels.mpr requested)
  exact all Kbound H hK retained _ member sign j α rfl

#print axioms defectBound_of_labels

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
