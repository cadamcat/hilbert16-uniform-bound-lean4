import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Pending.BoundsTransfer
import Hilbert16.PreparedSourceFactors.Pending.BoundsAgreement.FormulaCopy
/-! # Source and safe-column transfer for agreeing evaluations

A smaller demand inherits requested labels, background labels and source
objects. Agreeing cutoff data keep source regions, decompositions and safe
columns, with the entering window controlled by the larger collar constant.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–452.
-/

noncomputable section

namespace Hilbert16.PreparedSourceFactors.BoundsAgreement

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem exceptionalNonnegative {m k : ℕ}
    {F : FlagSignature m k} (P : FreePath F) (i : Fin m) :
    0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp [FreePath.exceptional, h]
  | some x =>
    simp only [FreePath.exceptional, h]
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

theorem enteringExceptionalNonnegative {m k : ℕ}
    {F : FlagSignature m k} (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with hj
  · exact exceptionalNonnegative P ⟨j.val - 1, by omega⟩
  · exact le_rfl

theorem transferRequestedBackgroundLabel {m n k : ℕ} {b : Space n}
    {S W : PacketRequest m n k b} (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m}
    (h : RequestedBackgroundLabel W sign j α l) :
    RequestedBackgroundLabel S sign j α l := by
  rcases h with ⟨u, hu, hsign, hbackground, hlabel⟩
  exact ⟨u, huses u hu, hsign, hbackground, hlabel⟩

theorem transferRequestedSourceObject {Q : PacketCore Tag F n b}
    {S W : PacketRequest m n k b} (hlabels : W.labels ⊆ S.labels)
    (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    {sign : Bool} {j : Fin m} {a : PacketAtom Q}
    (h : RequestedSourceObject W sign j a) : RequestedSourceObject S sign j a := by
  rcases h with hraw | hbackground | hbackgroundRaw
  · rcases hraw with ⟨α, rfl, hlabel | ⟨v, hv, hrest⟩⟩
    · exact Or.inl ⟨α, rfl, Or.inl (hlabels hlabel)⟩
    · exact Or.inl ⟨α, rfl, Or.inr ⟨v, huses v hv, hrest⟩⟩
  · exact Or.inr (Or.inl hbackground)
  · rcases hbackgroundRaw with ⟨l, α, rfl, hlabel⟩
    exact Or.inr (Or.inr ⟨l, α, rfl, transferRequestedBackgroundLabel huses hlabel⟩)

/-- A main demand of the smaller request, on a weakening of the same test, is one of the larger
request. Source: 03-separation.tex:91–147 and 04-calculus.tex:34–39,95–109. -/
private theorem mainDemandAt_copy {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O} (hback : W.backstep ≤ S.backstep) (hlabels : W.labels ⊆ S.labels)
    (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses) {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (hd : (T.weaken hW).MainDemandAt W sign α z) : (T.weaken hS).MainDemandAt S sign α z := by
  rcases hd with ⟨j, p, hα, hl, hz⟩ | ⟨v, hv, hb, hs, hl, ho, hz⟩
  · exact Or.inl ⟨j, p, hα, hlabels hl, T.ownerRegion_weaken_mono hW hS hback _ _ _ hz⟩
  · exact Or.inr ⟨v, huses v hv, hb, hs, hl, ho, T.ownerRegion_weaken_mono hW hS hback _ _ _ hz⟩

private theorem backgroundDemandAt_copy {S W O : PacketRequest m n k b}
    {T : PacketTest F n b O} {hS : S.Refines O} {hW : W.Refines O} (hback : W.backstep ≤ S.backstep)
    (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses) {l : Fin m} {sign : Bool}
    {α : PacketLabel m} {z : ℂ} (hd : (T.weaken hW).BackgroundDemandAt W l sign α z) :
    (T.weaken hS).BackgroundDemandAt S l sign α z := by
  obtain ⟨v, hv, hb, hs, hl, ho, hz⟩ := hd
  exact ⟨v, huses v hv, hb, hs, hl, ho, T.ownerRegion_weaken_mono hW hS hback _ _ _ hz⟩

/-- The window of the smaller request lies in that of the larger one when its backstep is no
larger. Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77. -/
private theorem inWindow_copy {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O} (hback : W.backstep ≤ S.backstep)
    {H : RateThreshold m} {u : ℝ} (hw : (T.weaken hW).InWindow H u) :
    (T.weaken hS).InWindow H u :=
  ⟨(sub_le_sub_left hback T.workingAnchor).trans hw.1, hw.2⟩

private theorem sourceRegion_copy {Q : PacketCore Tag F n b} {S W O : PacketRequest m n k b}
    {T : PacketTest F n b O} {hS : S.Refines O} {hW : W.Refines O}
    (hlabels : W.labels ⊆ S.labels) (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    (hback : W.backstep ≤ S.backstep) {H : RateThreshold m} {sign : Bool} {j : Fin m}
    {a : PacketAtom Q} :
    (T.weaken hW).sourceRegion H sign j a ⊆ (T.weaken hS).sourceRegion H sign j a := by
  intro z hz
  refine ⟨⟨T.ownerRegion_weaken_mono hW hS hback _ _ _ hz.1.1, inWindow_copy (hS := hS) (hW := hW) hback hz.1.2⟩, ?_⟩
  have hd := hz.2
  cases a with
  | raw sign α => exact mainDemandAt_copy (hS := hS) (hW := hW) hback hlabels huses hd
  | backgroundRaw l sign α => exact backgroundDemandAt_copy (hS := hS) (hW := hW) hback huses hd
  | background => trivial
  | logarithm => trivial
  | cutoff => trivial

theorem regionAgree {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    {j : Fin m} (h : EvaluationAgreement E₁ E₂)
    (hgeometry : (T.weaken hW).geometry = (T.weaken hS).geometry)
    (mechanism : SourceMechanism Q j) (sign : Bool) :
    mechanism.region E₂ sign = mechanism.region E₁ sign := by
  cases mechanism <;> ext z <;>
    simp [SourceMechanism.region, hgeometry, h.cutoffDomain, h.cutoff_jet]

def transferPacketSource {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (h : EvaluationAgreement E₁ E₂)
    (hgeometry : (T.weaken hW).geometry = (T.weaken hS).geometry)
    (hpath : (T.weaken hW).path = (T.weaken hS).path)
    (P : PacketSource E₁ sign j H) :
    PacketSource E₂ sign j H := by
  have hregion := regionAgree h hgeometry P.mechanism sign
  refine
    { mechanism := P.mechanism
      value := P.value
      support := ?_
      cost := P.cost
      costLower := P.costLower
      costLower_positive := P.costLower_positive
      cost_comparison := ?_
      cost_positive := ?_
      prefactor := P.prefactor
      prefactor_positive := P.prefactor_positive
      precision := P.precision
      precision_positive := P.precision_positive
      estimate := ?_ }
  · intro z hz
    simpa only [hregion] using P.support hz
  · intro z hz hready hv
    have hz' : z ∈ ((T.weaken hS).geometry.room sign j).domain := by simpa [hgeometry] using hz
    have hready' : H.Ready (T.weaken hS).path z.re := by simpa [hpath] using hready
    have hbase := P.cost_comparison z hz' hready' hv
    simpa [SourceMechanism.baseline, hgeometry, hpath] using hbase
  · intro z hz hready hv
    have hz' : z ∈ ((T.weaken hS).geometry.room sign j).domain := by simpa [hgeometry] using hz
    have hready' : H.Ready (T.weaken hS).path z.re := by simpa [hpath] using hready
    exact P.cost_positive z hz' hready' hv
  · intro z hz hready
    have hz' : z ∈ ((T.weaken hS).geometry.room sign j).domain := by simpa [hgeometry] using hz
    have hready' : H.Ready (T.weaken hS).path z.re := by simpa [hpath] using hready
    exact P.estimate z hz' hready'

def transferSourceDecomposition {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    {sign : Bool} {j : Fin m} {a : PacketAtom Q}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m}
    (h : EvaluationAgreement E₁ E₂)
    (hgeometry : (T.weaken hW).geometry = (T.weaken hS).geometry)
    (hpath : (T.weaken hW).path = (T.weaken hS).path)
    (hlabels : W.labels ⊆ S.labels) (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    (hback : W.backstep ≤ S.backstep)
    (D : SourceDecomposition E₁ sign j a word direction H) :
    SourceDecomposition E₂ sign j a word direction H := by
  refine
    { count := D.count
      source := fun q => transferPacketSource
        h hgeometry hpath (D.source q)
      atom_domain := ?_
      exact_sum := ?_
      root_count := D.root_count }
  · intro z hz
    have hdom := D.atom_domain (sourceRegion_copy (hS := hS) (hW := hW) hlabels huses hback hz)
    simpa only [atomDomainAgree h hgeometry a] using hdom
  · intro z hz
    have hsum := D.exact_sum z (sourceRegion_copy (hS := hS) (hW := hW) hlabels huses hback hz)
    have hjetfun (w : List (ComplexDerivativeSlot (n + k))) :
        (a.evaluation E₂).jet w = (a.evaluation E₁).jet w := by
      funext z
      exact atomJetAgree h a w z
    simpa [liftedDefect, hjetfun,
      transferPacketSource] using hsum

theorem transferSafeColumn {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    {H : RateThreshold m} {K u : ℝ}
    (ha : EvaluationAgreement E₁ E₂)
    (hgeometry : (T.weaken hW).geometry = (T.weaken hS).geometry)
    (hpath : (T.weaken hW).path = (T.weaken hS).path) (hlabels : W.labels ⊆ S.labels)
    (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    (hderiv : W.derivatives ⊆ S.derivatives)
    (hcollar : W.collarWindowConstant ≤ S.collarWindowConstant)
    (hback : W.backstep ≤ S.backstep)
    (D : SafeColumn E₁ H K u) : SafeColumn E₂ H K u := by
  have hlog_nonnegative (j : Fin m) :
      0 ≤ Real.log (2 + (T.weaken hS).path.enteringExceptional j) := by
    apply Real.log_nonneg
    have henter := enteringExceptionalNonnegative (T.weaken hS).path j
    linarith
  have window_le (j : Fin m) :
      W.collarWindowConstant * Real.log (2 + (T.weaken hS).path.enteringExceptional j) ≤
        S.collarWindowConstant * Real.log (2 + (T.weaken hS).path.enteringExceptional j) :=
    mul_le_mul_of_nonneg_right hcollar (hlog_nonnegative j)
  refine
    { growth := ?_
      entering := ?_
      background_growth := ?_
      background_entering := ?_ }
  · intro sign j α word hword z hz hzu hwin hdem
    have hbound := D.growth sign j α word (hderiv hword) z (by rw [hgeometry] at hz; exact hz) hzu
      (inWindow_copy (hS := hS) (hW := hW) hback hwin)
      (mainDemandAt_copy (hS := hS) (hW := hW) hback hlabels huses hdem)
    rw [rawJetAt ha sign ⟨j.castSucc, α⟩ word z]
    exact hbound
  · intro sign j hj α hsize word hword z hcollar' hdomain hwin hdem hwindow
    have hwindow₂ :
        |(T.weaken hS).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
          (T.weaken hS).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
          W.collarWindowConstant * Real.log (2 + (T.weaken hS).path.enteringExceptional j) := by
      simpa [hpath] using hwindow
    have hwindow' :
        |(T.weaken hS).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
          (T.weaken hS).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
          S.collarWindowConstant * Real.log (2 + (T.weaken hS).path.enteringExceptional j) :=
      le_trans hwindow₂ (window_le j)
    have hbound := D.entering sign j hj α hsize word (hderiv hword) z (by rw [hgeometry] at hcollar'; exact hcollar')
      (by rw [hgeometry] at hdomain; exact hdomain)
      (inWindow_copy (hS := hS) (hW := hW) hback hwin)
      (mainDemandAt_copy (hS := hS) (hW := hW) hback hlabels huses hdem)
      (by simpa [hpath] using hwindow')
    rw [rawJetAt ha sign ⟨j.castSucc, α⟩ word z]
    exact hbound
  · intro sign j α l hlabel word hword z hz hzu hwin hdem
    have hbound := D.background_growth sign j α l
      (transferRequestedBackgroundLabel huses hlabel) word (hderiv hword) z (by rw [hgeometry] at hz; exact hz) hzu
      (inWindow_copy (hS := hS) (hW := hW) hback hwin)
      (backgroundDemandAt_copy (hS := hS) (hW := hW) hback huses hdem)
    rw [backgroundRawJetAt ha l sign ⟨j.castSucc, α⟩ word z]
    exact hbound
  · intro sign j hj α l hlabel hsize word hword z hcollar' hdomain hwin hdem hwindow
    have hwindow₂ :
        |(T.weaken hS).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
          (T.weaken hS).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
          W.collarWindowConstant * Real.log (2 + (T.weaken hS).path.enteringExceptional j) := by
      simpa [hpath] using hwindow
    have hwindow' :
        |(T.weaken hS).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
          (T.weaken hS).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
          S.collarWindowConstant * Real.log (2 + (T.weaken hS).path.enteringExceptional j) :=
      le_trans hwindow₂ (window_le j)
    have hbound := D.background_entering sign j hj α l
      (transferRequestedBackgroundLabel huses hlabel) hsize word (hderiv hword) z (by rw [hgeometry] at hcollar'; exact hcollar')
      (by rw [hgeometry] at hdomain; exact hdomain) (inWindow_copy (hS := hS) (hW := hW) hback hwin)
      (backgroundDemandAt_copy (hS := hS) (hW := hW) hback huses hdem)
      (by simpa [hpath] using hwindow')
    rw [backgroundRawJetAt ha l sign ⟨j.castSucc, α⟩ word z]
    exact hbound

end Hilbert16.PreparedSourceFactors.BoundsAgreement
