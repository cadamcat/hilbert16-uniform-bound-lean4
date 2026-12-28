import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.LocalIdentity
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.SameStage
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.TransitionDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.Retest.FormalArray
/-! # Final transitions of negative charge -/

noncomputable section
namespace Hilbert16.MixedLayers.FinalTransitionProof
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem finalZero_complexIndependentJet_zero {d : ℕ} (wd : List (ComplexDerivativeSlot d)) :
    complexIndependentJet wd (0 : ComplexSpace d → ℂ) = 0 := by
  induction wd with
  | nil => rfl
  | cons slot rest ih =>
    funext x
    obtain ⟨j, im⟩ := slot
    change fderiv ℝ (complexIndependentJet rest (0 : ComplexSpace d → ℂ)) x _ = 0
    rw [ih]
    change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
    rw [fderiv_const_apply]
    rfl

/-- The ordinary germ of the zero function is zero. -/

private theorem finalZero_ordinaryGermAt_zero :
    ordinaryGermAt b (fun _ : Space n => (0 : ℂ)) = 0 := by
  unfold ordinaryGermAt
  rw [dif_pos (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => (0 : ℂ)) b)]
  apply Subtype.ext
  rfl

/-- The lead charge of a child label after the lead node is the lead charge of its parent. -/
private theorem finalZero_charge_snoc (X : MixedWeightedChart word A) (t : TransitionRequest m)
    (hj : X.lead < t.band) (c : ℝ) :
    X.charge (Fin.snoc t.prefixValues c) = X.charge t.prefixValues := by
  unfold MixedWeightedChart.charge weightedCharge
  have hlt : X.lead.val < t.band.val + 1 := by
    have := Fin.lt_def.mp hj
    omega
  rw [dif_pos hlt, dif_pos (Fin.lt_def.mp hj)]
  congr 1
  have hidx : (⟨X.lead.val, hlt⟩ : Fin (t.band.val + 1)) =
      Fin.castSucc ⟨X.lead.val, Fin.lt_def.mp hj⟩ := Fin.ext rfl
  rw [hidx, Fin.snoc_castSucc]

/-- At a negative lead charge the raw value at the parent label vanishes. -/
private theorem finalZero_rawFun_parent_neg (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (t : TransitionRequest m)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : X.lead < t.band) (hν : ¬ 0 ≤ X.charge t.prefixValues) (x : ComplexSpace (n + k)) :
    X.rawFun array t.sign ⟨t.band.castSucc, t.prefixValues⟩ x = 0 := by
  classical
  have hl : X.lead.val < t.band.val := Fin.lt_def.mp hj
  unfold MixedWeightedChart.rawFun
  have h0 : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  rw [if_neg h0, if_neg hpres]
  have hlast : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 ≠ Fin.last m := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    have := t.band.isLt
    omega
  rw [dif_neg hlast]
  have hle : ¬ ((⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1.val ≤ X.lead.val) := by
    simp only [Fin.val_castSucc]
    omega
  dsimp only
  rw [if_neg hle, dif_neg hν]

/-- At a negative lead charge the raw values at the children of a transition vanish. -/
private theorem finalZero_rawFun_child_neg (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (t : TransitionRequest m) (hj : X.lead < t.band)
    (hν : ¬ 0 ≤ X.charge t.prefixValues) (harray : array = X.array)
    (c : ℝ) (x : ComplexSpace (n + k)) :
    X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x = 0 := by
  classical
  have hl : X.lead.val < t.band.val := Fin.lt_def.mp hj
  set lab : PacketLabel m := PacketLabel.child t.band t.prefixValues c
  have hlab : lab = ⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ := rfl
  unfold MixedWeightedChart.rawFun
  rw [hlab]
  have h0 : (⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  rw [if_neg h0]
  by_cases habs : labelAbsent (X.jet array).tree t.sign
      ⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩
  · simp [habs]
  · rw [if_neg habs]
    by_cases hlast : (⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m).1 =
        Fin.last m
    · rw [dif_pos hlast]
      set e : Space m := leafExponent
        (⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m) hlast
      have hdim : t.band.val + 1 = m := by
        have hv := congrArg Fin.val hlast
        simp only [Fin.val_last] at hv
        exact hv
      have hlt : X.lead.val < m := by omega
      have hcoord : e ⟨X.lead.val, hlt⟩ = t.prefixValues ⟨X.lead.val, hl⟩ := by
        simp only [e, leafExponent]
        have hidx (p : X.lead.val < t.band.val + 1) :
            (⟨X.lead.val, p⟩ : Fin (t.band.val + 1)) = Fin.castSucc ⟨X.lead.val, hl⟩ :=
          Fin.ext rfl
        rw [hidx, Fin.snoc_castSucc]
      have heq : weightedCharge X.lead X.leadCoeff e = X.charge t.prefixValues := by
        unfold MixedWeightedChart.charge
        unfold weightedCharge
        rw [dif_pos hlt, dif_pos hl, hcoord]
      have hcharge : ¬ 0 ≤ weightedCharge X.lead X.leadCoeff e := by
        rw [heq]
        exact hν
      have hgerm : ((X.jet array).tree.array t.sign).coeff (exponentOfCoordinates m e) = 0 := by
        rw [(X.jet array).tree_array, harray, X.leaf t.sign e]
        simp only [dif_neg hcharge]
        exact finalZero_ordinaryGermAt_zero
      rw [flagCoefficient_value_of_eq_zero hgerm]
    · rw [dif_neg hlast]
      have hle : ¬ ((⟨⟨t.band.val + 1, by omega⟩,
          Fin.snoc t.prefixValues c⟩ : PacketLabel m).1.val ≤ X.lead.val) := by
        simp only
        omega
      rw [if_neg hle]
      have hneg : ¬ 0 ≤ X.charge (Fin.snoc t.prefixValues c) := by
        rw [finalZero_charge_snoc X t hj c]
        exact hν
      simp [hneg]

/-- At a negative lead charge the transition remainder vanishes identically. -/
theorem transition_of_neg (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (t : TransitionRequest m) (terms : Finset ℝ)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : X.lead < t.band) (hν : ¬ 0 ≤ X.charge t.prefixValues) (harray : array = X.array)
    (x : ComplexSpace (n + k)) :
    X.transitionFun array t terms x = 0 := by
  have hparent := finalZero_rawFun_parent_neg X array t hpres hj hν x
  unfold MixedWeightedChart.transitionFun
  rw [hparent, sub_eq_zero]
  exact (Finset.sum_eq_zero fun c _ => by
    rw [finalZero_rawFun_child_neg X array t hj hν harray c x, mul_zero]).symm

/-- A transition remainder that vanishes identically has zero jets, so the threshold bound holds with
constant zero. -/
theorem eventually_of_zero (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hzero : X.transitionFun array t ((X.plan array R').truncation t ht).terms = 0) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (X.plan array R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (X.transitionFun array t ((X.plan array R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  refine ⟨0, ⟨[]⟩, ?_, ?_⟩
  · intro e he
    simp at he
  · intro K H hK _ i word' _ z _ _
    rw [hzero, finalZero_complexIndependentJet_zero]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg hK (le_of_lt (Real.exp_pos _))

end Hilbert16.MixedLayers.FinalTransitionProof
