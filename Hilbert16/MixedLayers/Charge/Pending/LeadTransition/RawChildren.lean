import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.Retest.FormalArray
/-! # Raw children at the leading node -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- A recorded child is a present label. -/
theorem not_absent_child (T : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (c : ℝ) (hc : c ∈ T.children sign j α) :
    ¬ labelAbsent T sign (PacketLabel.child j α c) := by
  rintro ⟨i, hi, hmiss⟩
  have hij : i = j := by
    apply Fin.ext
    change i.val + 1 = j.val + 1 at hi
    omega
  subst i
  apply hmiss
  change Fin.snoc (α := fun _ => ℝ) α c (Fin.last j.val) ∈
    T.children sign j (fun i => Fin.snoc (α := fun _ => ℝ) α c i.castSucc)
  simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hc

/-- A zero-prefix child has charge equal to its last entry over the leading coefficient. -/
theorem charge_snoc_zero (band : Fin m) (hj : band = mixedLeadNode A)
    (α : Space band.val) (hα : α = 0) (c : ℝ) :
    mixedLeadCharge A (Fin.snoc α c : Space (band.val + 1)) = c / mixedLeadCoeff A := by
  subst hj
  subst hα
  unfold mixedLeadCharge
  have hlt : (mixedLeadNode A).val < (mixedLeadNode A).val + 1 := Nat.lt_succ_self _
  rw [dif_pos hlt]
  have hidx : (⟨(mixedLeadNode A).val, hlt⟩ : Fin ((mixedLeadNode A).val + 1)) =
      Fin.last (mixedLeadNode A).val := Fin.ext rfl
  rw [hidx, Fin.snoc_last]

/-- The leading-child identity transported to a band equal to the leading node. -/
theorem child_band (X : MixedChargeChart G c₀ word A) (band : Fin m)
    (hj : band = mixedLeadNode A) (α : Space band.val) (hα : α = 0) (c : ℝ)
    (hν : 0 ≤ mixedLeadCharge A (Fin.snoc α c : Space (band.val + 1)))
    (hm : band.val + 1 ≤ m) (x : ComplexSpace (n + k))
    (hx : x ∈ (X.pres _ hν).extractDomain (band.val + 1)) :
    Complex.exp (-(c : ℂ) * flagScales X.baseExtension x band) *
        (X.pres _ hν).extract (band.val + 1) hm (Fin.snoc α c : Space (band.val + 1)) x =
      (X.pres _ hν).chargePart x := by
  subst hj
  subst hα
  exact X.lead_child c hν hm x hx

/-- A present parent at the leading node carries the central function. -/
theorem rawFun_parent (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (t : TransitionRequest m) (hj : t.band = mixedLeadNode A)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩) :
    X.rawFun array t.sign ⟨t.band.castSucc, t.prefixValues⟩ =
      fun x => mixedComplexJet X.passage C word (X.data.point x) := by
  funext x
  unfold MixedChargeChart.rawFun
  by_cases h0 : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 = 0
  · rw [if_pos h0]
  · rw [if_neg h0, if_neg hpres]
    have hlast : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 ≠ Fin.last m := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      have := t.band.isLt
      omega
    rw [dif_neg hlast]
    have hle : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1.val ≤
        (mixedLeadNode A).val := by
      simp only [Fin.val_castSucc]
      exact le_of_eq (congrArg Fin.val hj)
    rw [if_pos hle]

/-- A present nonterminal child at the leading node is the extraction of its own charge. -/
theorem rawFun_child (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (t : TransitionRequest m) (hj : t.band = mixedLeadNode A) (c : ℝ)
    (habs : ¬ labelAbsent (X.jet array).tree t.sign (PacketLabel.child t.band t.prefixValues c))
    (hnt : t.band.val + 1 ≠ m) :
    X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) =
      (if hν : 0 ≤ mixedLeadCharge A (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) then
        (X.pres _ hν).extract (t.band.val + 1) (by omega)
          (Fin.snoc t.prefixValues c : Space (t.band.val + 1))
      else fun _ => 0) := by
  funext x
  have hchild : (PacketLabel.child t.band t.prefixValues c : PacketLabel m) =
      ⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ := rfl
  rw [hchild] at habs ⊢
  unfold MixedChargeChart.rawFun
  have h0 : (⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  rw [if_neg h0, if_neg habs]
  have hlast : (⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m).1 ≠
      Fin.last m := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    exact hnt hv
  rw [dif_neg hlast]
  have hle : ¬ ((⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m).1.val ≤
      (mixedLeadNode A).val) := by
    simp only
    have := congrArg Fin.val hj
    omega
  rw [if_neg hle]
  rfl

end Hilbert16.MixedLayers.ChargeLeadTransition
