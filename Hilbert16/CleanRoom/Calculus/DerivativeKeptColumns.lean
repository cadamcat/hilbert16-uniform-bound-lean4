import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeColumns
import Hilbert16.CleanRoom.Calculus.DerivativeItems
import Hilbert16.CleanRoom.Calculus.DerivativeKept
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeWindow
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
/-! # The columns of the derivative construction at one point

At one point where the scales of the bands below their sides are at least one, the evaluation of the derivative of a scalar on a
prepared family has no exceptional growth when the evaluation of the scalar has none there and the owning symbols of the slot, read
along the same evaluation, have none there either. The raws of the derivative are those of its fringe tail at the window of the
request; its backgrounds are those of the scalar.
Source: `03-separation.tex:149–172`; `04-calculus.tex:95–127,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Demands

variable {W : PacketRequest m n k b} {S S' : PacketRequest m n k b}

theorem mainDemandAt_of_subset (T : PacketTest F n b W) (hl : S.labels ⊆ S'.labels)
    (hu : ∀ u ∈ S.domainUses, u ∈ S'.domainUses) {sign : Bool} {α : PacketLabel m} {z : ℂ} (h : T.MainDemandAt S sign α z) :
    T.MainDemandAt S' sign α z := by
  rcases h with ⟨j, p, hα, hlab, hz⟩ | ⟨v, hv, hb, hs, hlab, ho, hz⟩
  · exact Or.inl ⟨j, p, hα, hl hlab, hz⟩
  · exact Or.inr ⟨v, hu v hv, hb, hs, hlab, ho, hz⟩

theorem backgroundDemandAt_weaken {O : PacketRequest m n k b} (T : PacketTest F n b O) (h : W.Refines O)
    (hu : ∀ u ∈ S.domainUses, u ∈ S'.domainUses) {l : Fin m} {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (hd : (T.weaken h).BackgroundDemandAt S l sign α z) : T.BackgroundDemandAt S' l sign α z := by
  obtain ⟨v, hv, hs, hb, hlab, ho, hz⟩ := hd
  exact ⟨v, hu v hv, hs, hb, hlab, ho, T.ownerRegion_weaken_subset h _ _ _ hz⟩

theorem requestedBackgroundLabel_of_subset (hu : ∀ u ∈ S.domainUses, u ∈ S'.domainUses) {sign : Bool} {j : Fin m}
    {α : Space j.val} {l : Fin m} (h : RequestedBackgroundLabel S sign j α l) : RequestedBackgroundLabel S' sign j α l := by
  obtain ⟨u, hu', rest⟩ := h
  exact ⟨u, hu u hu', rest⟩

theorem belowSide_weaken {O : PacketRequest m n k b} (T : PacketTest F n b O) (h : W.Refines O) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((T.weaken h).geometry.room sign j).belowSide) : z ∈ (T.geometry.room sign j).belowSide :=
  ⟨T.weaken_domain_subset h hz.1, hz.2⟩

end Demands

/-- The fringe request of a request at an atlas: its labels and uses with those of its transitions. -/
def fringeRequestOf (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    labels := R.labels ∪ (R.transitions.flatMap (transitionLabels V)).toFinset
    domainUses := R.domainUses ++ R.transitions.flatMap (transitionChildUses V) }

variable (C : PacketCore Tag F n b) (D : PacketData C) (hm : 0 < m) (S : OwningDerivativeSymbols C)
  (slot : ComplexDerivativeSlot (n + k)) (hsource : SymbolSources C S slot) (hheld : DerivativeTailHeld D S slot)

/-- At one point where the scales below the sides are at least one, the evaluation of the derivative on a prepared family has no
exceptional growth when the evaluation of the scalar and the raws of the owning symbols read along it have none there.
Source: `03-separation.tex:149–172`; `04-calculus.tex:95–127,356–402`. -/
theorem derivativeKept_columnAt (R O : PacketRequest m n k b)
    (paid : ((derivativeKept C D hm S slot hsource hheld).evaluationMap.prepare R).Refines O) {ι : Type}
    (A : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (A.test i)) (c : ℝ) : ∃ c' : ℝ, ∀ i z,
      (∀ sign (j : Fin m), z ∈ ((A.test i).geometry.room sign j).belowSide →
        1 ≤ (((A.test i).geometry.determination sign j).scale j z).re) →
      ColumnGrowth O (E i) c z →
      (∀ q (R₁ : PacketRequest m n k b) (hR₁ : TailRequest q R₁) (hW : ((S q slot).demand R₁ hR₁).Refines O) sign (j : Fin m)
        (β : Space j.val) v, v ∈ R₁.derivatives → z ∈ ((A.test i).geometry.room sign j).belowSide →
        (A.test i).MainDemandAt (requestedTailRequest q R₁) sign ⟨j.castSucc, β⟩ z →
        logPlusNorm ((((S q slot).evaluate R₁ hR₁ O hW (A.test i) (E i)).raw sign ⟨j.castSucc, β⟩).jet v z) ≤
          c * (((A.test i).geometry.determination sign j).scale j z).re) →
      ColumnGrowth (R.overlay O) ((derivativeKept C D hm S slot hsource hheld).evaluationMap.evaluateOn R O paid (A.test i) (E i)) c' z := by
  obtain ⟨K', hK'⟩ := derivativeTail_point hm slot (keptSymbols C hm S slot) (keptRoot C D hm) (keptControl C D hm S slot hsource)
    (fringeRequestOf (derivativeTail C D hm S slot hsource).atlas (derivativeWindow R O)) (max c 0)
  have spec := keptEvaluate_spec C D hm S slot hsource
  have stable := keptStable C D hm S slot hsource
  have hRO : R.Refines O := (rootPrepare_refines hm (derivativeFringeTail C D hm S slot hsource) R).trans paid
  refine ⟨max K' (max c 0), fun i z hscale col symb => ⟨?_, ?_⟩⟩
  · intro sign j α word hw hz hd hdom
    have hzo : z ∈ ((A.test i).geometry.room sign j).belowSide := belowSide_weaken (A.test i) _ hz
    have hs := hscale sign j hzo
    have jet : ((keptEvaluate C D hm S slot hsource R O paid (A.test i) (E i)).raw sign ⟨j.castSucc, α⟩).jet word z =
        (((derivativeFringeTail C D hm S slot hsource).evaluate (derivativeWindow R O) (rootTailRequest hm _) O
          (derivativeWindow_demand hm (derivativeFringeTail C D hm S slot hsource) stable paid) (A.test i) (E i)).raw sign
          ⟨j.castSucc, α⟩).jet word z :=
      derivOutputRaw_jet_label hm (derivativeFringeTail C D hm S slot hsource) (keptCore C D hm S slot hsource) rfl
        (keptEvaluate C D hm S slot hsource) spec.1 spec.2.2.1 stable paid A E i sign _ word z hdom
    have hdomBase : z ∈ ((derivativeFringeTail C D hm S slot hsource).evaluate (derivativeWindow R O) (rootTailRequest hm _) O
        (derivativeWindow_demand hm (derivativeFringeTail C D hm S slot hsource) stable paid) (A.test i) (E i)).domain sign
        ⟨j.castSucc, α⟩ := by
      rw [← derivOutput_domain_eq hm (derivativeFringeTail C D hm S slot hsource) (keptCore C D hm S slot hsource)
        (keptEvaluate C D hm S slot hsource) spec.2.2.1 stable paid A E i sign _]
      exact hdom
    have h1 : (A.test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z := PacketTest.mainDemandAt_mono
      ((A.test i).ownerRegion_weaken_subset (PacketRequest.overlay_refines_right hRO)) hd
    have hα : (A.test i).MainDemandAt (tailRequested ⟨0, hm⟩ 0
        (fringeRequestOf (derivativeTail C D hm S slot hsource).atlas (derivativeWindow R O))) sign ⟨j.castSucc, α⟩ z :=
      mainDemandAt_of_subset (A.test i) (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx))
        (fun u hu => List.mem_append_left _ hu) (derivativeWindow_used O h1)
    have bound := hK' (rootTailRequest hm _) (derivativeWindow_demand hm (derivativeFringeTail C D hm S slot hsource) stable paid)
      (E i) _ (le_max_right _ _) hs hα hdomBase
      (fun β v hv hdβ hdomβ => by
        have href : (tailRequested ⟨0, hm⟩ 0 (derivTailRequest (packetTailCoreOfBase C D hm).atlas
            (symAtlas (packetTailCoreOfBase C D hm).atlas (keptSymbols C hm S slot)) ⟨0, hm⟩ 0 slot
            (fringeRequestOf (derivativeTail C D hm S slot hsource).atlas (derivativeWindow R O)))).Refines O :=
          (derivTailLeafDemand_refines (packetTailCoreOfBase C D hm) slot (keptSymbols C hm S slot) _ (rootTailRequest hm _)).trans
            (derivativeWindow_demand hm (derivativeFringeTail C D hm S slot hsource) stable paid)
        exact (col.raw sign j β v (href.2.2.1 hv) hzo (mainDemandAt_of_subset (A.test i) href.1 href.2.2.2.1 hdβ) hdomβ).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hs)))
      (fun q hq hq' hWq β v hv hdq =>
        (symb q _ hq' hWq sign j β v hv hzo hdq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hs)))
      word hw
    change logPlusNorm ((((keptEvaluate C D hm S slot hsource) R O paid (A.test i) (E i)).raw sign ⟨j.castSucc, α⟩).jet word z) ≤ _
    rw [jet]
    exact bound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hs))
  · intro sign j α l hl word hw hz hd hdom
    have hzo : z ∈ ((A.test i).geometry.room sign j).belowSide := belowSide_weaken (A.test i) _ hz
    have hs := hscale sign j hzo
    have back := spec.1.2.2.1 R O paid (A.test i) (E i) l sign ⟨j.castSucc, α⟩
    have hdom' : z ∈ (E i).backgroundRawDomain l sign ⟨j.castSucc, α⟩ := (congrArg (fun s => z ∈ s) back.1).mp hdom
    refine (le_of_eq (congrArg logPlusNorm (back.2 word z))).trans ?_
    exact (col.background sign j α l (requestedBackgroundLabel_of_subset hRO.2.2.2.1 hl) word (hRO.2.2.1 hw) hzo
      (backgroundDemandAt_weaken (A.test i) (PacketRequest.overlay_refines_right hRO) hRO.2.2.2.1 hd) hdom').trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (zero_le_one.trans hs))

/-- The floor of the reference logarithm past which the scales of a geometry of bounded buffer power are at least one. -/
def scaleFloor (B : ℕ) : ℝ := ((Nat.factorial (B + 1) : ℕ) : ℝ) * (2 : ℝ) ^ B

/-- Past the floor of the reference logarithm the scale is at least one. Source: `02-flags.tex:470–487`. -/
theorem one_le_scale_of_floor {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) {B : ℕ} (hB : G.bufferPower ≤ B) (hf : scaleFloor B ≤ P.referenceLog j z.re) :
    1 ≤ ((G.determination sign j).scale j z).re := by
  set f := P.referenceLog j z.re
  have hf1 : 1 < f := G.reference_positive sign j j z.re hz.1
  have hf0 : 0 < f := lt_trans zero_lt_one hf1
  have hbuf := G.retained_buffer sign j j z (le_refl j) hz
  have hfac := Real.pow_div_factorial_le_exp f hf0.le (B + 1)
  have hpow : f ^ (B + 1) = f * f ^ B := by ring
  have hexp_ge : f * f ^ B / (Nat.factorial (B + 1) : ℝ) ≤ Real.exp f := by
    rw [← hpow]; exact hfac
  have htwo : (2 : ℝ) ^ B * f ^ B ≤ f * f ^ B / (Nat.factorial (B + 1) : ℝ) := by
    have hco : (Nat.factorial (B + 1) : ℝ) * (2 : ℝ) ^ B ≤ f := hf
    have hfB : 0 ≤ f ^ B := by positivity
    calc (2 : ℝ) ^ B * f ^ B
        = ((Nat.factorial (B + 1) : ℝ) * (2 : ℝ) ^ B) * f ^ B / (Nat.factorial (B + 1) : ℝ) := by field_simp
      _ ≤ f * f ^ B / (Nat.factorial (B + 1) : ℝ) := by gcongr
  have hden : (2 : ℝ) ^ B * f ^ B ≤ Real.exp f := htwo.trans hexp_ge
  have h1f : 1 + f ≤ 2 * f := by linarith
  have hbase : (1 : ℝ) ≤ 1 + f := by linarith
  have hpow1 : (1 + f) ^ G.bufferPower ≤ (1 + f) ^ B := pow_le_pow_right₀ hbase hB
  have hpow2 : (1 + f) ^ B ≤ (2 * f) ^ B := pow_le_pow_left₀ (by linarith) h1f B
  have hmul : (2 * f) ^ B = (2 : ℝ) ^ B * f ^ B := mul_pow _ _ _
  have hdiv : 1 ≤ Real.exp f / (1 + f) ^ G.bufferPower := by
    rw [le_div_iff₀ (by positivity)]
    calc 1 * (1 + f) ^ G.bufferPower = (1 + f) ^ G.bufferPower := one_mul _
      _ ≤ (1 + f) ^ B := hpow1
      _ ≤ (2 * f) ^ B := hpow2
      _ = (2 : ℝ) ^ B * f ^ B := hmul
      _ ≤ Real.exp f := hden
  calc (1 : ℝ) ≤ P.scale j z.re / (1 + f) ^ G.bufferPower := by
        rw [show P.scale j z.re = Real.exp f from rfl]
        exact hdiv
    _ ≤ ((G.determination sign j).scale j z).re := hbuf

/-- The comparisons of every reference logarithm with the floor. -/
def scaleThreshold (B : ℕ) : RateThreshold m := ⟨List.ofFn fun j : Fin m => (RateExpression.logarithm j, scaleFloor B)⟩

theorem scaleThreshold_expressions {O : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b O ι) :
    ∀ d ∈ (scaleThreshold (m := m) A.bufferBound).comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1 := by
  intro d hd
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
  obtain ⟨t, ht, ht1⟩ := A.logarithm_comparisons j
  exact ⟨t, ht, ht1.symm⟩

theorem one_le_scale_of_ready {O : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b O ι) (i : ι) {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hr : (scaleThreshold (m := m) A.bufferBound).Ready (A.test i).path z.re) :
    1 ≤ (((A.test i).geometry.determination sign j).scale j z).re := by
  have hcmp : scaleFloor A.bufferBound ≤ (RateExpression.logarithm j).eval (A.test i).path z.re :=
    hr _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  rw [RateExpression.eval] at hcmp
  exact one_le_scale_of_floor _ hz (A.buffer_bound i) hcmp

/-- The column clause of the derivative construction: past one threshold read on the expressions of the family's threshold, at every
point where the evaluation of the scalar and the raws of the owning symbols read along it have no exceptional growth, the evaluation
of the derivative has none either, at a constant fixed with the family.
Source: `03-separation.tex:149–172`; `04-calculus.tex:95–127,356–402`. -/
theorem derivativeKept_columns (R O : PacketRequest m n k b)
    (paid : ((derivativeKept C D hm S slot hsource hheld).evaluationMap.prepare R).Refines O) {ι : Type}
    (A : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (A.test i)) :
    ∃ tail : RateThreshold m, (∀ d ∈ tail.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
      ∀ c : ℝ, ∃ c' : ℝ, ∀ i z, tail.Ready (A.test i).path z.re → ColumnGrowth O (E i) c z →
        (∀ q (R₁ : PacketRequest m n k b) (hR₁ : TailRequest q R₁) (hW : ((S q slot).demand R₁ hR₁).Refines O) sign (j : Fin m)
          (β : Space j.val) v, v ∈ R₁.derivatives → z ∈ ((A.test i).geometry.room sign j).belowSide →
          (A.test i).MainDemandAt (requestedTailRequest q R₁) sign ⟨j.castSucc, β⟩ z →
          logPlusNorm ((((S q slot).evaluate R₁ hR₁ O hW (A.test i) (E i)).raw sign ⟨j.castSucc, β⟩).jet v z) ≤
            c * (((A.test i).geometry.determination sign j).scale j z).re) →
        ColumnGrowth (R.overlay O) ((derivativeKept C D hm S slot hsource hheld).evaluationMap.evaluateOn R O paid (A.test i) (E i)) c'
          z := by
  refine ⟨scaleThreshold A.bufferBound, scaleThreshold_expressions A, fun c => ?_⟩
  obtain ⟨c', hc'⟩ := derivativeKept_columnAt C D hm S slot hsource hheld R O paid A E c
  exact ⟨c', fun i z ready col symb =>
    hc' i z (fun sign j hz => one_le_scale_of_ready A i (BandRoom.belowSide_subset_domain _ hz) ready) col symb⟩

/-- The independent derivative of a scalar in one slot whose evaluations keep the growth of the columns at one point, where the owning
symbols of the slot, read along the evaluation of the scalar, keep it too.
Source: `03-separation.tex:149–172`; `04-calculus.tex:95–127,356–402`. -/
def DerivativeColumnGrowthWithSymbols (P : PacketCore Tag F n b) (slot : ComplexDerivativeSlot (n + k)) : Prop :=
  ∃ (S : OwningDerivativeSymbols P) (K : DerivativeConstruction P S slot),
    (∀ R R' : PacketRequest m n k b, R.SameItems R' →
      (K.evaluationMap.prepare R).SameItems (K.evaluationMap.prepare R')) ∧
    (∀ R R' : PacketRequest m n k b, R.SameBeforeCeiling R' →
      (K.evaluationMap.prepare R).SameBeforeCeiling (K.evaluationMap.prepare R')) ∧
    ∀ {ι : Type} (R O : PacketRequest m n k b) (paid : (K.evaluationMap.prepare R).Refines O)
      (A : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation P (A.test i)) (B : DifferentiatedPacketBounds A E)
      (size : ℝ), PacketLabelGrowth A E (K.evaluationMap.prepare R) size →
      ∃ tail : RateThreshold m, (∀ d ∈ tail.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
        ∀ c : ℝ, ∃ c' : ℝ, ∀ i z, (A.test i).workingAnchor - O.backstep ≤ z.re → tail.Ready (A.test i).path z.re →
          ColumnGrowth O (E i) c z →
          (∀ q (R₁ : PacketRequest m n k b) (hR₁ : TailRequest q R₁) (hW : ((S q slot).demand R₁ hR₁).Refines O) sign
            (j : Fin m) (β : Space j.val) v, v ∈ R₁.derivatives → z ∈ ((A.test i).geometry.room sign j).belowSide →
            (A.test i).MainDemandAt (requestedTailRequest q R₁) sign ⟨j.castSucc, β⟩ z →
            logPlusNorm ((((S q slot).evaluate R₁ hR₁ O hW (A.test i) (E i)).raw sign ⟨j.castSucc, β⟩).jet v z) ≤
              c * (((A.test i).geometry.determination sign j).scale j z).re) →
          ColumnGrowth (R.overlay O) (K.evaluationMap.evaluateOn R O paid (A.test i) (E i)) c' z

include D hm hsource hheld in
/-- The derivative construction pays it when the owning symbols read only the items of their requests and agree before the ceiling.
Source: `03-separation.tex:91–112,149–172,1107–1116`; `04-calculus.tex:34–77,95–127,356–402`. -/
theorem derivativeColumnGrowthWithSymbols (items : ∀ q, SymbolItemsRead (S q slot))
    (ceiling : ∀ q, SymbolCeilingRead (S q slot)) : DerivativeColumnGrowthWithSymbols C slot := by
  obtain ⟨sameItems, sameCeiling⟩ := exists_derivativeConstruction_items C D hm S slot hsource hheld items ceiling
  refine ⟨S, derivativeKept C D hm S slot hsource hheld, sameItems, sameCeiling, fun R O paid A E _ _ _ => ?_⟩
  obtain ⟨tail, expr, cols⟩ := derivativeKept_columns C D hm S slot hsource hheld R O paid A E
  exact ⟨tail, expr, fun c => (cols c).imp fun c' h i z _ ready col symb => h i z ready col symb⟩

#print axioms derivativeKept_columnAt
#print axioms derivativeColumnGrowthWithSymbols
#print axioms derivativeKept_columns

end Hilbert16.CleanRoom.JointGrowth
