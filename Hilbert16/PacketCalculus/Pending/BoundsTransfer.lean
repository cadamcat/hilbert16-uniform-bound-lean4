import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
/-!
# Differentiated bounds for agreeing evaluations of a smaller demand

Two evaluations on two weakenings of the same base tests that agree on every
atom (domains, lifts and independent jets) carry the same differentiated
bounds, for any demand with fewer labels, uses, transitions, words and
normalizations and the same numerical controls.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Two evaluations of the same core on two weakenings of one base test agree on
every atom. -/
structure EvaluationAgreement {Q : PacketCore Tag F n b} {S W O : PacketRequest m n k b}
    {T : PacketTest F n b O} {hS : S.Refines O} {hW : W.Refines O}
    (E₁ : PacketEvaluation Q (T.weaken hS)) (E₂ : PacketEvaluation Q (T.weaken hW)) : Prop where
  domain : E₂.domain = E₁.domain
  raw_lift : ∀ sign α, (E₂.raw sign α).lift = (E₁.raw sign α).lift
  raw_jet : ∀ sign α, (E₂.raw sign α).jet = (E₁.raw sign α).jet
  lift : E₂.lift = E₁.lift
  background_lift : ∀ sign j l, (E₂.background sign j l).lift = (E₁.background sign j l).lift
  background_jet : ∀ sign j l, (E₂.background sign j l).jet = (E₁.background sign j l).jet
  logarithm_lift : ∀ sign j l, (E₂.logarithm sign j l).lift = (E₁.logarithm sign j l).lift
  logarithm_jet : ∀ sign j l, (E₂.logarithm sign j l).jet = (E₁.logarithm sign j l).jet
  backgroundRawDomain : E₂.backgroundRawDomain = E₁.backgroundRawDomain
  backgroundRaw_lift : ∀ l sign α,
    (E₂.backgroundRaw l sign α).lift = (E₁.backgroundRaw l sign α).lift
  backgroundRaw_jet : ∀ l sign α,
    (E₂.backgroundRaw l sign α).jet = (E₁.backgroundRaw l sign α).jet
  cutoffDomain : E₂.cutoffDomain = E₁.cutoffDomain
  cutoff_lift : ∀ c, (E₂.cutoff c).lift = (E₁.cutoff c).lift
  cutoff_jet : ∀ c, (E₂.cutoff c).jet = (E₁.cutoff c).jet

private theorem EvaluationAgreement.atom_domain {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    (h : EvaluationAgreement E₁ E₂)
    (hgeometry : (T.weaken hW).geometry = (T.weaken hS).geometry)
    (a : PacketAtom Q) : a.domain E₂ = a.domain E₁ := by
  cases a <;> simp [PacketAtom.domain, h.domain, h.backgroundRawDomain,
    h.cutoffDomain, hgeometry]

private theorem EvaluationAgreement.atom_lift {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    (h : EvaluationAgreement E₁ E₂) (a : PacketAtom Q) :
    (a.evaluation E₂).lift = (a.evaluation E₁).lift := by
  cases a with
  | raw sign α => exact h.raw_lift sign α
  | backgroundRaw l sign α => exact h.backgroundRaw_lift l sign α
  | background sign j l => exact h.background_lift sign j l
  | logarithm sign j l => exact h.logarithm_lift sign j l
  | cutoff c => exact h.cutoff_lift c

private theorem EvaluationAgreement.atom_jet {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    (h : EvaluationAgreement E₁ E₂) (a : PacketAtom Q)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (a.evaluation E₂).jet word z = (a.evaluation E₁).jet word z := by
  cases a with
  | raw sign α => exact congrFun (congrFun (h.raw_jet sign α) word) z
  | backgroundRaw l sign α =>
      exact congrFun (congrFun (h.backgroundRaw_jet l sign α) word) z
  | background sign j l =>
      exact congrFun (congrFun (h.background_jet sign j l) word) z
  | logarithm sign j l =>
      exact congrFun (congrFun (h.logarithm_jet sign j l) word) z
  | cutoff c => exact congrFun (congrFun (h.cutoff_jet c) word) z

private theorem EvaluationAgreement.raw_jet_at {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    (h : EvaluationAgreement E₁ E₂) (sign : Bool) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (E₂.raw sign α).jet word z = (E₁.raw sign α).jet word z :=
  congrFun (congrFun (h.raw_jet sign α) word) z

private theorem EvaluationAgreement.backgroundRaw_jet_at {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    (h : EvaluationAgreement E₁ E₂) (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (E₂.backgroundRaw l sign α).jet word z = (E₁.backgroundRaw l sign α).jet word z :=
  congrFun (congrFun (h.backgroundRaw_jet l sign α) word) z

private theorem EvaluationAgreement.background_jet_at {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    (h : EvaluationAgreement E₁ E₂) (sign : Bool) (j l : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (E₂.background sign j l).jet word z = (E₁.background sign j l).jet word z :=
  congrFun (congrFun (h.background_jet sign j l) word) z

private theorem EvaluationAgreement.cutoff_jet_at {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    (h : EvaluationAgreement E₁ E₂) (c : Q.Cutoff)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (E₂.cutoff c).jet word z = (E₁.cutoff c).jet word z :=
  congrFun (congrFun (h.cutoff_jet c) word) z

/-- A formula evaluation on a set is one on every smaller set. -/
private def FormulaEvaluation.ofSubset {Q : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation Q T} {f : PacketFormula Q} {D D' : Set ℂ}
    (FE : FormulaEvaluation E f D) (h : D' ⊆ D) : FormulaEvaluation E f D' where
  atom_domains := fun a ha => h.trans (FE.atom_domains a ha)
  jet := FE.jet
  local_formula := fun z hz => FE.local_formula z (h hz)

private def FormulaEvaluation.transferAgreement {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    {f : PacketFormula Q} {D : Set ℂ}
    (h : EvaluationAgreement E₁ E₂)
    (hgeometry : (T.weaken hW).geometry = (T.weaken hS).geometry)
    (hinput : (T.weaken hW).input = (T.weaken hS).input)
    (FE : FormulaEvaluation E₁ f D) :
    FormulaEvaluation E₂ f D := by
  refine { atom_domains := ?_, jet := FE.jet, local_formula := ?_ }
  · intro a ha
    rw [h.atom_domain hgeometry a]
    exact FE.atom_domains a ha
  · intro z hz
    obtain ⟨V, v, hVopen, hVinput, hrepresentatives, hregular, hjet⟩ := FE.local_formula z hz
    refine ⟨V, v, hVopen, ?_, ?_, hregular, ?_⟩
    · simpa only [hinput] using hVinput
    · simpa only [h.atom_lift] using hrepresentatives
    · intro word
      rw [hjet word, hinput]

private theorem FormulaEvaluation.transferAgreement_jet {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    {f : PacketFormula Q} {D : Set ℂ} (h : EvaluationAgreement E₁ E₂)
    (hgeometry : (T.weaken hW).geometry = (T.weaken hS).geometry)
    (hinput : (T.weaken hW).input = (T.weaken hS).input)
    (FE : FormulaEvaluation E₁ f D) :
    (FormulaEvaluation.transferAgreement h hgeometry hinput FE).jet = FE.jet := rfl

private theorem FreePath.exceptional_nonnegative_local {m k : ℕ}
    {F : FlagSignature m k} (P : FreePath F) (i : Fin m) :
    0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp [FreePath.exceptional, h]
  | some x =>
    simp only [FreePath.exceptional, h]
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

private theorem FreePath.enteringExceptional_nonnegative_local {m k : ℕ}
    {F : FlagSignature m k} (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with hj
  · exact FreePath.exceptional_nonnegative_local P ⟨j.val - 1, by omega⟩
  · exact le_rfl

private theorem RequestedBackgroundLabel.transfer {m n k : ℕ} {b : Space n}
    {S W : PacketRequest m n k b} (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m}
    (h : RequestedBackgroundLabel W sign j α l) :
    RequestedBackgroundLabel S sign j α l := by
  rcases h with ⟨u, hu, hsign, hbackground, hlabel⟩
  exact ⟨u, huses u hu, hsign, hbackground, hlabel⟩

private theorem RequestedSourceObject.transfer {Q : PacketCore Tag F n b}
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
    exact Or.inr (Or.inr ⟨l, α, rfl, RequestedBackgroundLabel.transfer huses hlabel⟩)

/-- A main demand of the smaller request, on a weakening of the same test, is one of the larger
request. Source: 03-separation.tex:91–147 and 04-calculus.tex:34–39,95–109. -/
private theorem mainDemandAt_transfer {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O} (hback : W.backstep ≤ S.backstep) (hlabels : W.labels ⊆ S.labels)
    (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses) {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (hd : (T.weaken hW).MainDemandAt W sign α z) : (T.weaken hS).MainDemandAt S sign α z := by
  rcases hd with ⟨j, p, hα, hl, hz⟩ | ⟨v, hv, hrest⟩
  · exact Or.inl ⟨j, p, hα, hlabels hl, T.ownerRegion_weaken_mono hW hS hback _ _ _ hz⟩
  · obtain ⟨hb,hs,hl,ho,hz⟩ := hrest
    exact Or.inr ⟨v, huses v hv, hb, hs, hl, ho, T.ownerRegion_weaken_mono hW hS hback _ _ _ hz⟩

private theorem mainLossDemandAt_transfer {S W O : PacketRequest m n k b}
    {T : PacketTest F n b O} {hS : S.Refines O} {hW : W.Refines O} (hback : W.backstep ≤ S.backstep)
    (hlabels : W.labels ⊆ S.labels) (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (hd : (T.weaken hW).MainLossDemandAt W sign α z) :
    (T.weaken hS).MainLossDemandAt S sign α z := by
  rcases hd with hd | ⟨ht, hl⟩
  · exact Or.inl (mainDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hd)
  · exact Or.inr ⟨ht, hlabels hl⟩

private theorem backgroundDemandAt_transfer {S W O : PacketRequest m n k b}
    {T : PacketTest F n b O} {hS : S.Refines O} {hW : W.Refines O} (hback : W.backstep ≤ S.backstep)
    (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses) {l : Fin m} {sign : Bool}
    {α : PacketLabel m} {z : ℂ} (hd : (T.weaken hW).BackgroundDemandAt W l sign α z) :
    (T.weaken hS).BackgroundDemandAt S l sign α z := by
  obtain ⟨v, hv, hs, hb, hl, ho, hz⟩ := hd
  exact ⟨v, huses v hv, hs, hb, hl, ho, T.ownerRegion_weaken_mono hW hS hback _ _ _ hz⟩

/-- The window of the smaller request lies in that of the larger one when its backstep is no
larger. Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77. -/
private theorem inWindow_transfer {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O} (hback : W.backstep ≤ S.backstep)
    {H : RateThreshold m} {u : ℝ} (hw : (T.weaken hW).InWindow H u) :
    (T.weaken hS).InWindow H u :=
  ⟨(sub_le_sub_left hback T.workingAnchor).trans hw.1, hw.2⟩

private theorem admittedRegion_transfer {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O} (hback : W.backstep ≤ S.backstep)
    {H : RateThreshold m} {sign : Bool} {j : Fin m} {r : PacketRegion} :
    (T.weaken hW).admittedRegion H sign j r ⊆ (T.weaken hS).admittedRegion H sign j r :=
  fun _ hz => ⟨T.ownerRegion_weaken_mono hW hS hback _ _ _ hz.1, inWindow_transfer (hS := hS) (hW := hW) hback hz.2⟩

private theorem sourceRegion_transfer {Q : PacketCore Tag F n b} {S W O : PacketRequest m n k b}
    {T : PacketTest F n b O} {hS : S.Refines O} {hW : W.Refines O}
    (hlabels : W.labels ⊆ S.labels) (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    (hback : W.backstep ≤ S.backstep) {H : RateThreshold m} {sign : Bool} {j : Fin m}
    {a : PacketAtom Q} :
    (T.weaken hW).sourceRegion H sign j a ⊆ (T.weaken hS).sourceRegion H sign j a := by
  intro z hz
  refine ⟨admittedRegion_transfer (hS := hS) (hW := hW) hback hz.1, ?_⟩
  have hd := hz.2
  cases a with
  | raw sign α => exact mainDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hd
  | backgroundRaw l sign α => exact backgroundDemandAt_transfer (hS := hS) (hW := hW) hback huses hd
  | background => trivial
  | logarithm => trivial
  | cutoff => trivial

private theorem SourceMechanism.region_agree {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    {j : Fin m} (h : EvaluationAgreement E₁ E₂)
    (hgeometry : (T.weaken hW).geometry = (T.weaken hS).geometry)
    (mechanism : SourceMechanism Q j) (sign : Bool) :
    mechanism.region E₂ sign = mechanism.region E₁ sign := by
  cases mechanism <;> ext z <;>
    simp [SourceMechanism.region, hgeometry, h.cutoffDomain, h.cutoff_jet]

private def PacketSource.transferAgreement {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (h : EvaluationAgreement E₁ E₂)
    (hgeometry : (T.weaken hW).geometry = (T.weaken hS).geometry)
    (hpath : (T.weaken hW).path = (T.weaken hS).path)
    (P : PacketSource E₁ sign j H) :
    PacketSource E₂ sign j H := by
  have hregion := SourceMechanism.region_agree h hgeometry P.mechanism sign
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

private def SourceDecomposition.transferAgreement {Q : PacketCore Tag F n b}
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
      source := fun q => Hilbert16.PacketCalculus.PacketSource.transferAgreement
        h hgeometry hpath (D.source q)
      atom_domain := ?_
      exact_sum := ?_
      root_count := D.root_count }
  · intro z hz
    have hdom := D.atom_domain (sourceRegion_transfer (hS := hS) (hW := hW) hlabels huses hback hz)
    simpa only [h.atom_domain hgeometry a] using hdom
  · intro z hz
    have hsum := D.exact_sum z (sourceRegion_transfer (hS := hS) (hW := hW) hlabels huses hback hz)
    have hjetfun (w : List (ComplexDerivativeSlot (n + k))) :
        (a.evaluation E₂).jet w = (a.evaluation E₁).jet w := by
      funext z
      exact h.atom_jet a w z
    simpa [liftedDefect, hjetfun,
      Hilbert16.PacketCalculus.PacketSource.transferAgreement] using hsum

private theorem SafeColumn.transferAgreement {Q : PacketCore Tag F n b}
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
    have henter := FreePath.enteringExceptional_nonnegative_local (T.weaken hS).path j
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
      (inWindow_transfer (hS := hS) (hW := hW) hback hwin) (mainDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hdem)
    rw [ha.raw_jet_at sign ⟨j.castSucc, α⟩ word z]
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
    have hbound := D.entering sign j hj α hsize word (hderiv hword) z (by rw [hgeometry] at hcollar'; exact hcollar') (by rw [hgeometry] at hdomain; exact hdomain)
      (inWindow_transfer (hS := hS) (hW := hW) hback hwin) (mainDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hdem)
      (by simpa [hpath] using hwindow')
    rw [ha.raw_jet_at sign ⟨j.castSucc, α⟩ word z]
    exact hbound
  · intro sign j α l hlabel word hword z hz hzu hwin hdem
    have hbound := D.background_growth sign j α l
      (RequestedBackgroundLabel.transfer huses hlabel) word (hderiv hword) z (by rw [hgeometry] at hz; exact hz) hzu
      (inWindow_transfer (hS := hS) (hW := hW) hback hwin) (backgroundDemandAt_transfer (hS := hS) (hW := hW) hback huses hdem)
    rw [ha.backgroundRaw_jet_at l sign ⟨j.castSucc, α⟩ word z]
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
      (RequestedBackgroundLabel.transfer huses hlabel) hsize word (hderiv hword) z (by rw [hgeometry] at hcollar'; exact hcollar')
      (by rw [hgeometry] at hdomain; exact hdomain) (inWindow_transfer (hS := hS) (hW := hW) hback hwin) (backgroundDemandAt_transfer (hS := hS) (hW := hW) hback huses hdem)
      (by simpa [hpath] using hwindow')
    rw [ha.backgroundRaw_jet_at l sign ⟨j.castSucc, α⟩ word z]
    exact hbound

/-- Weakenings of one test to requests with the same backstep have the same geometry. -/
theorem weaken_geometry_eq_of_backstep {S W O : PacketRequest m n k b}
    (T : PacketTest F n b O) (hS : S.Refines O) (hW : W.Refines O)
    (hB : W.backstep = S.backstep) : (T.weaken hW).geometry = (T.weaken hS).geometry := by
  have key : ∀ (s t : ℝ) (hs : T.geometry.commonStart ≤ s) (ht : T.geometry.commonStart ≤ t),
      s = t → T.geometry.restrictStart s hs = T.geometry.restrictStart t ht := by
    intro s t hs ht h
    subst h
    rfl
  exact key _ _ _ _ (by rw [hB])

/-- Differentiated bounds pass to an agreeing evaluation of a smaller demand
with the same numerical controls.
Sketch: copy every field of `B` with the same constants, threshold and fixed
source data, including the join weight and reserve. Membership hypotheses send the labels, requested
background labels, requested source objects, words, transitions and
normalizations of `W` to those of `S`. Each `FormulaEvaluation` (normalization,
transition and background transitions) is rebuilt for `E₂` with the same `jet`,
using `domain`, `backgroundRawDomain`, `cutoffDomain` for `atom_domains` and the
lift equalities for `local_formula`. Each `PacketSource` keeps mechanism, value,
cost and constants (`SourceMechanism.region` and `baseline` only read the
cutoff domain and jets and the geometry); each `SourceDecomposition` keeps its
terms, `liftedDefect` depending only on `.jet`. A `PacketSourceIndex` of the
new bounds is sent to the base index with the same data. Safe columns use
`hsafe` to shrink the search interval and `hcollar` for the entering windows. -/
theorem DifferentiatedPacketBounds.transferAgreement_retains_threshold {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b O ι)
    (hS : S.Refines O) (hW : W.Refines O)
    (htS : S.taylorOrder = O.taylorOrder) (htW : W.taylorOrder = O.taylorOrder)
    (hlabels : W.labels ⊆ S.labels) (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    (htrans : ∀ t ∈ W.transitions, t ∈ S.transitions)
    (hderiv : W.derivatives ⊆ S.derivatives)
    (hnorm : W.normalizations ⊆ S.normalizations)
    (hsafe : S.safeIntervalLength ≤ W.safeIntervalLength)
    (hcollar : W.collarWindowConstant ≤ S.collarWindowConstant)
    (hB : W.backstep = S.backstep)
    (E₁ : ∀ i, PacketEvaluation Q ((A.test i).weaken hS))
    (E₂ : ∀ i, PacketEvaluation Q ((A.test i).weaken hW))
    (hagree : ∀ i, EvaluationAgreement (E₁ i) (E₂ i))
    (B : DifferentiatedPacketBounds (A.weaken hS htS) E₁) :
    ∃ B₂ : DifferentiatedPacketBounds (A.weaken hW htW) E₂,
      PreparedBoundsOutput B B₂ ∧
      (∀ (t : TransitionRequest m) (ht : t ∈ W.transitions),
        (B₂.transition t ht).truncation = (B.transition t (htrans t ht)).truncation) ∧
      (∀ s' : PacketSourceIndex B₂.toUniformPacketBounds,
        ∃ s : PacketSourceIndex B.toUniformPacketBounds,
          s.member = s'.member ∧ s.sign = s'.sign ∧ s.band = s'.band ∧
          s.term.mechanism.joinIndex = s'.term.mechanism.joinIndex ∧
          s'.active ⊆ s.active ∧ (∀ z ∈ s'.active, s'.term.cost z = s.term.cost z) ∧
          s.term.precision = s'.term.precision ∧ s.term.costLower = s'.term.costLower) ∧
      B₂.sourcePrecision = B.sourcePrecision ∧ B₂.joinPrecision = B.joinPrecision ∧
      B₂.joinWeight = B.joinWeight ∧ B₂.joinReserve = B.joinReserve ∧
      (∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ i sign (j : Fin m) z cost,
        B.LossControlledAt eta c i sign j z cost →
        B₂.LossControlledAt eta c i sign j z cost) ∧
      (∀ i j z V, JoinFactorsBoundedAt (A.weaken hS htS) E₁ i j z V →
        JoinFactorsBoundedAt (A.weaken hW htW) E₂ i j z V) ∧
      B₂.threshold = B.threshold ∧
      (∀ ε K H, NumericalSourceLossBounds (A.weaken hS htS) E₁ B.toUniformPacketBounds
        B.fixedSourceLossData ε K H →
        NumericalSourceLossBounds (A.weaken hW htW) E₂ B₂.toUniformPacketBounds
          B₂.fixedSourceLossData ε K H) := by
  have hback : W.backstep ≤ S.backstep := hB.le
  classical
  have hgeomW : ∀ i, ((A.test i).weaken hW).geometry = ((A.test i).weaken hS).geometry :=
    fun i => weaken_geometry_eq_of_backstep (A.test i) hS hW hB
  have hgeomF : ∀ i, ((A.weaken hW htW).test i).geometry = ((A.weaken hS htS).test i).geometry :=
    hgeomW
  let U : UniformPacketBounds (A.weaken hW htW) E₂ :=
    { constant := B.constant
      constant_positive := B.constant_positive
      threshold := B.threshold
      threshold_expressions := by
        simpa [ControlledPacketTests.weaken] using B.threshold_expressions
      comparisons_diverge := by
        intro i e he
        simpa [ControlledPacketTests.weaken, PacketTest.weaken, hB] using
          B.comparisons_diverge i e he
      coverage := by
        intro i z hwin
        have hc := B.coverage i z (inWindow_transfer (hS := hS) (hW := hW) hback hwin)
        refine ⟨fun sign α hd => ?_, fun v hv l hl ho hz => ?_⟩
        · have h := hc.1 sign α (mainDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hd)
          rw [← (hagree i).domain] at h
          exact h
        · have h := hc.2 v (huses v hv) l hl ho ((A.test i).ownerRegion_weaken_mono hW hS hback _ _ _ hz)
          rw [← (hagree i).backgroundRawDomain] at h
          exact h
      raw_growth := by
        intro i sign j α word hword z hz
        have hbound := B.raw_growth i sign j α word (hderiv hword) z
          ⟨admittedRegion_transfer (hS := hS) (hW := hW) hback hz.1, mainDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hz.2⟩
        rw [(hagree i).raw_jet_at sign ⟨j.castSucc, α⟩ word z]
        exact hbound
      side_growth := by
        intro i sign j α word hword z hz hdem
        have hbound := B.side_growth i sign j α word (hderiv hword) z
          (admittedRegion_transfer (hS := hS) (hW := hW) hback hz) (mainDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hdem)
        rw [(hagree i).raw_jet_at sign ⟨j.castSucc, α⟩ word z]
        exact hbound
      background_raw_growth := by
        intro i sign j α l hlabel word hword z hz hwin hdem
        have hbound := B.background_raw_growth i sign j α l
          (RequestedBackgroundLabel.transfer huses hlabel) word (hderiv hword) z (by rw [hgeomF i] at hz; exact hz)
          (inWindow_transfer (hS := hS) (hW := hW) hback hwin) (backgroundDemandAt_transfer (hS := hS) (hW := hW) hback huses hdem)
        rw [(hagree i).backgroundRaw_jet_at l sign ⟨j.castSucc, α⟩ word z]
        exact hbound
      background_raw_side := by
        intro i sign j α l hlabel word hword z hz hwin hdem
        have hbound := B.background_raw_side i sign j α l
          (RequestedBackgroundLabel.transfer huses hlabel) word (hderiv hword) z (by rw [hgeomF i] at hz; exact hz)
          (inWindow_transfer (hS := hS) (hW := hW) hback hwin) (backgroundDemandAt_transfer (hS := hS) (hW := hW) hback huses hdem)
        rw [(hagree i).backgroundRaw_jet_at l sign ⟨j.castSucc, α⟩ word z]
        exact hbound
      background_jets := by
        obtain ⟨K, hK⟩ := B.background_jets
        refine ⟨K, ?_⟩
        intro i sign j l word hword z hz hready
        have hzS : z ∈ (((A.weaken hS htS).test i).geometry.room sign j).belowSide := by
          simpa [ControlledPacketTests.weaken, PacketTest.weaken, hB] using hz
        have hreadyS : B.threshold.Ready ((A.weaken hS htS).test i).path z.re := by
          simpa [ControlledPacketTests.weaken, PacketTest.weaken, hB] using hready
        rw [(hagree i).background_jet_at sign j l word z]
        exact hK i sign j l word (hderiv hword) z hzS hreadyS
      safe_columns := by
        intro i a ha hready
        have hreadyS : ∀ u ∈ Set.Icc a (a + S.safeIntervalLength),
            B.threshold.Ready ((A.weaken hS htS).test i).path u := by
          intro u hu
          apply hready u
          refine ⟨hu.1, ?_⟩
          exact le_trans hu.2 (by nlinarith [hsafe])
        obtain ⟨u, huS, D⟩ := B.safe_columns i a
          (by simpa [ControlledPacketTests.weaken, PacketTest.weaken, hB] using ha) hreadyS
        have huW : u ∈ Set.Icc a (a + W.safeIntervalLength) := by
          refine ⟨huS.1, ?_⟩
          exact le_trans huS.2 (by nlinarith [hsafe])
        refine ⟨u, huW, ?_⟩
        exact SafeColumn.transferAgreement (hagree i) (hgeomW i) rfl hlabels huses hderiv hcollar hback D
      transition := by
        intro t ht
        let V := B.transition t (htrans t ht)
        refine
          { truncation := V.truncation
            truncation_terms := V.truncation_terms
            evaluation := fun i =>
              Hilbert16.PacketCalculus.FormulaEvaluation.transferAgreement
                (hagree i) (hgeomW i) rfl ((V.evaluation i).restrict (admittedRegion_transfer (hS := hS) (hW := hW) hback))
            estimate := ?_ }
        intro i word hword z hz
        change ‖(V.evaluation i).jet word z‖ ≤ _
        exact V.estimate i word (hderiv hword) z (admittedRegion_transfer (hS := hS) (hW := hW) hback hz)
      joinPrecision := B.joinPrecision
      joinPrecision_positive := B.joinPrecision_positive
      fringePrecision := B.fringePrecision
      fringePrecision_positive := B.fringePrecision_positive
      background_join := by
        intro i sign j hj l z hz hready
        have hbound := B.background_join i sign j hj l z (by first | (rw [hgeomF i] at hz; exact hz) | exact hz) hready
        rw [(hagree i).background_jet_at sign j l [] z,
          (hagree i).background_jet_at sign ⟨j.val + 1, hj⟩ l [] z]
        exact hbound
      background_fringe := by
        intro i sign j hj l z hz hready
        have hbound := B.background_fringe i sign j hj l z (by first | (rw [hgeomF i] at hz; exact hz) | exact hz) hready
        rw [(hagree i).background_jet_at sign j l [] z,
          (hagree i).background_jet_at sign ⟨j.val + 1, hj⟩ l [] z]
        exact hbound
      sourceCount := B.sourceCount
      sourcePrecision := B.sourcePrecision
      sourcePrecision_positive := B.sourcePrecision_positive
      sources := by
        intro i sign j a ha word hword direction
        exact Hilbert16.PacketCalculus.SourceDecomposition.transferAgreement
          (hagree i) (hgeomW i) rfl hlabels huses hback
          (B.sources i sign j a (RequestedSourceObject.transfer hlabels huses ha)
            word (hderiv hword) direction)
      source_count := by
        intro i sign j a ha word hword direction
        simpa [Hilbert16.PacketCalculus.SourceDecomposition.transferAgreement] using
          (B.source_count i sign j a (RequestedSourceObject.transfer hlabels huses ha)
            word (hderiv hword) direction)
      source_precision := by
        intro i sign j a ha word hword direction q
        simpa [Hilbert16.PacketCalculus.SourceDecomposition.transferAgreement,
          Hilbert16.PacketCalculus.PacketSource.transferAgreement] using
          (B.source_precision i sign j a (RequestedSourceObject.transfer hlabels huses ha)
            word (hderiv hword) direction q)
      source_prefactor := by
        intro i sign j a ha word hword direction q
        simpa [Hilbert16.PacketCalculus.SourceDecomposition.transferAgreement,
          Hilbert16.PacketCalculus.PacketSource.transferAgreement] using
          (B.source_prefactor i sign j a (RequestedSourceObject.transfer hlabels huses ha)
            word (hderiv hword) direction q)
      source_cost_lower := by
        intro i sign j a ha word hword direction q
        simpa [Hilbert16.PacketCalculus.SourceDecomposition.transferAgreement,
          Hilbert16.PacketCalculus.PacketSource.transferAgreement] using
          (B.source_cost_lower i sign j a (RequestedSourceObject.transfer hlabels huses ha)
            word (hderiv hword) direction q) }
  let mapIndex : PacketSourceIndex U → PacketSourceIndex B.toUniformPacketBounds := fun s =>
      { member := s.member
        sign := s.sign
        band := s.band
        atom := s.atom
        requested := RequestedSourceObject.transfer hlabels huses s.requested
        word := s.word
        word_requested := hderiv s.word_requested
        direction := s.direction
        index := s.index }
  have hmember (s : PacketSourceIndex U) : (mapIndex s).member = s.member := rfl
  have hsign (s : PacketSourceIndex U) : (mapIndex s).sign = s.sign := rfl
  have hindexBand (s : PacketSourceIndex U) : (mapIndex s).band = s.band := rfl
  have hmech (s : PacketSourceIndex U) :
      s.term.mechanism = (mapIndex s).term.mechanism := by
    simp [PacketSourceIndex.term, mapIndex, U,
      Hilbert16.PacketCalculus.SourceDecomposition.transferAgreement,
      Hilbert16.PacketCalculus.PacketSource.transferAgreement]
  have hvalue (s : PacketSourceIndex U) : s.term.value = (mapIndex s).term.value := by
    simp [PacketSourceIndex.term, mapIndex, U,
      Hilbert16.PacketCalculus.SourceDecomposition.transferAgreement,
      Hilbert16.PacketCalculus.PacketSource.transferAgreement]
  have hcost (s : PacketSourceIndex U) : s.term.cost = (mapIndex s).term.cost := by
    simp [PacketSourceIndex.term, mapIndex, U,
      Hilbert16.PacketCalculus.SourceDecomposition.transferAgreement,
      Hilbert16.PacketCalculus.PacketSource.transferAgreement]
  have hprecision (s : PacketSourceIndex U) :
      s.term.precision = (mapIndex s).term.precision := by
    simp [PacketSourceIndex.term, mapIndex, U,
      Hilbert16.PacketCalculus.SourceDecomposition.transferAgreement,
      Hilbert16.PacketCalculus.PacketSource.transferAgreement]
  have hcostLower (s : PacketSourceIndex U) :
      s.term.costLower = (mapIndex s).term.costLower := by
    simp [PacketSourceIndex.term, mapIndex, U,
      Hilbert16.PacketCalculus.SourceDecomposition.transferAgreement,
      Hilbert16.PacketCalculus.PacketSource.transferAgreement]
  have hactive (s : PacketSourceIndex U) : s.active ⊆ (mapIndex s).active := by
    intro z hz
    refine ⟨sourceRegion_transfer (hS := hS) (hW := hW) hlabels huses hback hz.1, fun h0 => hz.2 ?_⟩
    rw [hvalue s]
    exact h0
  have hJ : ∀ i j z V, JoinFactorsBoundedAt (A.weaken hS htS) E₁ i j z V →
      JoinFactorsBoundedAt (A.weaken hW htW) E₂ i j z V := by
    intro i j z V h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign l α hjl hdem word hw hzr hd
      rw [(hagree i).raw_jet_at sign ⟨l.castSucc, α⟩ word z]
      exact h1 sign l α hjl (mainDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hdem) word (hderiv hw) (by rw [hgeomF i] at hzr; exact hzr)
        (by simpa only [congrFun (congrFun (hagree i).domain sign) ⟨l.castSucc, α⟩] using hd)
    · intro sign l α l' hjl hl word hw hzr hdem hd
      rw [(hagree i).backgroundRaw_jet_at l' sign ⟨l.castSucc, α⟩ word z]
      have hdom := congrFun (congrFun (congrFun (hagree i).backgroundRawDomain l') sign)
        ⟨l.castSucc, α⟩
      exact h2 sign l α l' hjl (RequestedBackgroundLabel.transfer huses hl) word (hderiv hw) (by rw [hgeomF i] at hzr; exact hzr)
        (backgroundDemandAt_transfer (hS := hS) (hW := hW) hback huses hdem) (by simpa only [hdom] using hd)
    · intro sign l l' hjl word hw hzr
      rw [(hagree i).background_jet_at sign l l' word z]
      exact h3 sign l l' hjl word (hderiv hw) (by first | (rw [hgeomF i] at hzr; exact hzr) | exact hzr)
    · intro sign l l' hjl hll hzr
      exact h4 sign l l' hjl hll (by first | (rw [hgeomF i] at hzr; exact hzr) | exact hzr)
  let Dsrc : FixedSourceLossData (A.weaken hW htW) E₂ U := {
    normalization := by
      intro i sign r hr
      exact Hilbert16.PacketCalculus.FormulaEvaluation.ofSubset
        (Hilbert16.PacketCalculus.FormulaEvaluation.transferAgreement (hagree i) (hgeomW i) rfl
          (B.normalization i sign r (hnorm hr)))
        (fun z hz => by first | (rw [hgeomF i] at hz; exact hz) | exact hz)
    joinWeight := B.joinWeight
    joinWeight_nonnegative := B.joinWeight_nonnegative
    joinReserve := B.joinReserve
    joinReserve_positive := B.joinReserve_positive
    joinReserve_lt_one := B.joinReserve_lt_one
    join_precision_room := by
      intro s j hjoin
      have hjoin' : (mapIndex s).term.mechanism.joinIndex = some j := by
        simpa [hmech s] using hjoin
      have hbound := B.join_precision_room (mapIndex s) j hjoin'
      rw [← hprecision s, ← hcostLower s] at hbound
      first
        | (rw [hgeomF s.member]; exact hbound)
        | simpa [mapIndex, ControlledPacketTests.weaken, PacketTest.weaken, hB,
            AngularGeometry.restrictStart_epsilon, AngularGeometry.restrictStart_constant] using hbound
  }
  have hNumerical : ∀ epsilon K cut,
      NumericalSourceLossBounds (A.weaken hS htS) E₁ B.toUniformPacketBounds
        B.fixedSourceLossData epsilon K cut →
      NumericalSourceLossBounds (A.weaken hW htW) E₂ U Dsrc epsilon K cut := by
    intro epsilon K cut hNum
    refine {
      cost_large := ?_
      cutoff_raw_loss := by
        intro s hjoin sign α word hword z hz hready hdem hdomain
        have hjoin' : (mapIndex s).term.mechanism.joinIndex = none := by
          simpa [hmech s] using hjoin
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        have hdomain' : z ∈ (E₁ (mapIndex s).member).lossDomain sign α :=
          PacketEvaluation.lossDomain_mono (E₁ s.member) (E₂ s.member) (fun _ z hz => by rw [hgeomW _] at hz; exact hz)
            (by rw [(hagree s.member).domain]) hdomain
        have hbound := hNum.cutoff_raw_loss (mapIndex s) hjoin' sign α
          word (hderiv hword) z hz' hready (mainLossDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hdem) hdomain'
        simpa only [hmember s, hcost s,
          (hagree s.member).raw_jet_at sign α word z] using hbound
      cutoff_background_raw_loss := by
        intro s hjoin sign j α l hlabel word hword z hz hready hdem hdomain
        have hjoin' : (mapIndex s).term.mechanism.joinIndex = none := by
          simpa [hmech s] using hjoin
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        have hdomain' : z ∈ (E₁ (mapIndex s).member).backgroundRawDomain l sign ⟨j.castSucc, α⟩ := by
          simpa only [congrFun (congrFun (congrFun (hagree s.member).backgroundRawDomain l) sign)
            ⟨j.castSucc, α⟩] using hdomain
        have hbound := hNum.cutoff_background_raw_loss (mapIndex s) hjoin' sign j α l
          (RequestedBackgroundLabel.transfer huses hlabel) word (hderiv hword) z hz' hready
          (backgroundDemandAt_transfer (hS := hS) (hW := hW) hback huses hdem) hdomain'
        simpa only [hmember s, hcost s,
          (hagree s.member).backgroundRaw_jet_at l sign ⟨j.castSucc, α⟩ word z] using hbound
      cutoff_background_loss := by
        intro s hjoin l word hword z hz hready
        have hjoin' : (mapIndex s).term.mechanism.joinIndex = none := by
          simpa [hmech s] using hjoin
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        have hbound := hNum.cutoff_background_loss (mapIndex s) hjoin' l word (hderiv hword) z hz' hready
        simpa only [hmember s, hsign s, hindexBand s, hcost s,
          (hagree s.member).background_jet_at s.sign s.band l word z] using hbound
      cutoff_rule_loss := by
        intro s c r hr hd hl cos hc hmechanism word hword z hz hready
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        have hc' : (mapIndex s).term.mechanism = SourceMechanism.cutoff c r hr hd hl cos hc := by
          simpa [hmech s] using hmechanism
        have hbound := hNum.cutoff_rule_loss (mapIndex s) c r hr hd hl cos hc hc'
          word (hderiv hword) z hz' hready
        simpa only [hmember s, hcost s,
          (hagree s.member).cutoff_jet_at c word z] using hbound
      cutoff_normalization_loss := by
        intro s hjoin r hr hband word hword z hz hready
        have hjoin' : (mapIndex s).term.mechanism.joinIndex = none := by
          simpa [hmech s] using hjoin
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        have hbound := hNum.cutoff_normalization_loss (mapIndex s) hjoin' r (hnorm hr)
          hband word (hderiv hword) z hz' hready
        simpa [hmember s, hsign s, hindexBand s, hcost s,
          Dsrc, Hilbert16.PacketCalculus.FormulaEvaluation.transferAgreement,
          Hilbert16.PacketCalculus.FormulaEvaluation.ofSubset] using hbound
      cutoff_scale_loss := by
        intro s hjoin sign j l hjl z hz hready hdomain
        have hjoin' : (mapIndex s).term.mechanism.joinIndex = none := by
          simpa [hmech s] using hjoin
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        have hbound := hNum.cutoff_scale_loss (mapIndex s) hjoin' sign j l hjl z hz' hready
          (by simpa [ControlledPacketTests.weaken, PacketTest.weaken, hB] using hdomain)
        rw [hcost s]
        simpa [ControlledPacketTests.weaken, PacketTest.weaken, hB] using hbound
      join_normalization_loss := by
        intro s j hjoin r hr hband word hword z hz hready hcollar
        have hjoin' : (mapIndex s).term.mechanism.joinIndex = some j := by
          simpa [hmech s] using hjoin
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        have hbound := hNum.join_normalization_loss (mapIndex s) j hjoin' r (hnorm hr)
          hband word (hderiv hword) z hz' hready (by simpa [ControlledPacketTests.weaken, PacketTest.weaken, hB] using hcollar)
        simpa [hmember s, hsign s, hindexBand s, hcost s,
          Dsrc, Hilbert16.PacketCalculus.FormulaEvaluation.transferAgreement,
          Hilbert16.PacketCalculus.FormulaEvaluation.ofSubset, hB,
          AngularGeometry.restrictStart_determination,
          ControlledPacketTests.weaken, PacketTest.weaken] using hbound
      later_join_normalization_loss := by
        intro s j hjoin r hr hband word hword z hz hready hdomain
        have hjoin' : (mapIndex s).term.mechanism.joinIndex = some j := by
          simpa [hmech s] using hjoin
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        have hbound := hNum.later_join_normalization_loss (mapIndex s) j hjoin' r (hnorm hr)
          hband word (hderiv hword) z hz' hready (by simpa [ControlledPacketTests.weaken, PacketTest.weaken, hB] using hdomain)
        simpa [hmember s, hsign s, hindexBand s, hcost s,
          Dsrc, Hilbert16.PacketCalculus.FormulaEvaluation.transferAgreement,
          Hilbert16.PacketCalculus.FormulaEvaluation.ofSubset, hB,
          AngularGeometry.restrictStart_determination,
          ControlledPacketTests.weaken, PacketTest.weaken] using hbound
      join_factor_loss := by
        intro s j hjoin z hz hready
        have hjoin' : (mapIndex s).term.mechanism.joinIndex = some j := by
          simpa [hmech s] using hjoin
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        exact hJ _ j z _ (hNum.join_factor_loss (mapIndex s) j hjoin' z hz' hready)
    }
    intro s z hz hready
    have hz' : z ∈ (mapIndex s).active := hactive s hz
    rw [hcost s]
    exact hNum.cost_large (mapIndex s) z hz' hready
  let B₂ : DifferentiatedPacketBounds (A.weaken hW htW) E₂ :=
    { toUniformPacketBounds := U
      fixedSourceLossData := Dsrc
      sourceLossEvent := by
        intro epsilon hε
        obtain ⟨K₀, H₀, hallowed, hlater⟩ := B.sourceLossEvent epsilon hε
        refine ⟨K₀, H₀, hallowed, ?_⟩
        intro K cut hK hcut
        obtain ⟨hKnn, hrest⟩ := hlater K cut hK hcut
        exact ⟨hKnn, fun hbaseline => hNumerical epsilon K cut (hrest hbaseline)⟩
      background_transition := by
        intro l sign j t ht hm
        let V := B.background_transition l sign j t (htrans t ht) hm
        refine
          { truncation := V.truncation
            truncation_terms := V.truncation_terms
            cutoff_positive := V.cutoff_positive
            evaluation := fun i =>
              Hilbert16.PacketCalculus.FormulaEvaluation.transferAgreement
                (hagree i) (hgeomW i) rfl ((V.evaluation i).restrict (admittedRegion_transfer (hS := hS) (hW := hW) hback))
            estimate := ?_
            zero_child := ?_ }
        · intro i word hword z hz
          change ‖(V.evaluation i).jet word z‖ ≤ _
          exact V.estimate i word (hderiv hword) z (admittedRegion_transfer (hS := hS) (hW := hW) hback hz)
        · intro i hj word hword z hz
          simpa only [(hagree i).backgroundRaw_jet_at l sign
              (PacketLabel.child j 0 0) word z,
            (hagree i).background_jet_at sign ⟨j.val + 1, hj⟩ l word z] using
              V.zero_child i hj word (hderiv hword) z (admittedRegion_transfer (hS := hS) (hW := hW) hback hz)
      background_label_transition := by
        intro l sign j α t ht hα hreq
        let V := B.background_label_transition l sign j α t (htrans t ht) hα
          (by obtain ⟨hm, v, hv, hrest⟩ := hreq; exact ⟨hm, v, huses v hv, hrest⟩)
        refine
          { truncation := V.truncation
            truncation_terms := V.truncation_terms
            evaluation := fun i =>
              Hilbert16.PacketCalculus.FormulaEvaluation.transferAgreement
                (hagree i) (hgeomW i) rfl ((V.evaluation i).restrict (admittedRegion_transfer (hS := hS) (hW := hW) hback))
            estimate := ?_ }
        intro i word hword z hz
        change ‖(V.evaluation i).jet word z‖ ≤ _
        exact V.estimate i word (hderiv hword) z (admittedRegion_transfer (hS := hS) (hW := hW) hback hz)
      differentiated_background_join := by
        intro i sign j hj l word hword z hz hready
        have hbound := B.differentiated_background_join i sign j hj l word
          (hderiv hword) z (by first | (rw [hgeomF i] at hz; exact hz) | exact hz) hready
        simpa only [ControlledPacketTests.weaken, PacketTest.weaken, PacketAtom.evaluation,
          (hagree i).background_jet_at sign j l word z,
          (hagree i).background_jet_at sign ⟨j.val + 1, hj⟩ l word z] using hbound }
  have hC : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ i sign (j : Fin m) z cost,
      B.LossControlledAt eta c i sign j z cost →
      B₂.LossControlledAt eta c i sign j z cost := by
    intro eta c _ _ i sign j z U' h
    unfold DifferentiatedPacketBounds.LossControlledAt
      SourceControlledPacketBounds.LossControlledAt NumericalLossFactorsAt at h ⊢
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro sign' α hα word hw hd
      rw [(hagree i).raw_jet_at sign' α word z]
      exact h1 sign' α (mainLossDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hα) word (hderiv hw)
        (PacketEvaluation.lossDomain_mono (E₁ i) (E₂ i) (fun j => by rw [hgeomW i])
          (by rw [(hagree i).domain]) hd)
    · intro sign' j' α l hl word hw hdem hd
      rw [(hagree i).backgroundRaw_jet_at l sign' ⟨j'.castSucc, α⟩ word z]
      have hdom := congrFun (congrFun (congrFun (hagree i).backgroundRawDomain l) sign')
        ⟨j'.castSucc, α⟩
      exact h2 sign' j' α l (RequestedBackgroundLabel.transfer huses hl) word (hderiv hw)
        (backgroundDemandAt_transfer (hS := hS) (hW := hW) hback huses hdem) (by simpa only [hdom] using hd)
    · intro l word hw
      rw [(hagree i).background_jet_at sign j l word z]
      exact h3 l word (hderiv hw)
    · intro r hr hb word hw
      simpa [B₂, Dsrc, Hilbert16.PacketCalculus.FormulaEvaluation.transferAgreement,
        Hilbert16.PacketCalculus.FormulaEvaluation.ofSubset] using
        h4 r (hnorm hr) hb word (hderiv hw)
    · intro sign' j' l hjl hd
      exact h5 sign' j' l hjl (by first | (rw [hgeomF i] at hd; exact hd) | exact hd)
  have retained (s' : PacketSourceIndex U) :
      ∃ s : PacketSourceIndex B.toUniformPacketBounds,
        s.member = s'.member ∧ s.sign = s'.sign ∧ s.band = s'.band ∧
        s.term.mechanism.joinIndex = s'.term.mechanism.joinIndex ∧
        s'.active ⊆ s.active ∧ (∀ z ∈ s'.active, s'.term.cost z = s.term.cost z) ∧
        s.term.precision = s'.term.precision ∧ s.term.costLower = s'.term.costLower :=
    ⟨mapIndex s', rfl, rfl, rfl, congrArg (fun mech => mech.joinIndex) (hmech s').symm,
      (hactive s').subset, fun z _ => congrFun (hcost s') z,
      (hprecision s').symm, (hcostLower s').symm⟩
  refine ⟨B₂, ?_, fun _ _ => rfl, retained, rfl, rfl, rfl, rfl, hC, hJ, rfl, hNumerical⟩
  refine {
    safe_columns := fun i u D =>
      SafeColumn.transferAgreement (hagree i) (hgeomW i) rfl hlabels huses hderiv hcollar hback D
    sources := ?_
    joins := ?_
    loss_transport := ?_
  }
  · intro s' hs'
    exact ⟨mapIndex s', by simpa [hmech s'] using hs', rfl, rfl, rfl, hactive s',
      fun z _ => congrFun (hcost s') z⟩
  · intro s' j hs'
    refine ⟨mapIndex s', by simpa [hmech s'] using hs', rfl, rfl, rfl, hactive s', ?_⟩
    exact le_of_eq (by rw [hprecision s', hcostLower s'])
  · refine ⟨1, 0, zero_le_one, le_rfl, ?_, ?_⟩
    · intro eta c heta hc i sign j z cost _ h
      simpa only [one_mul, add_zero] using hC eta c heta hc i sign j z cost h
    · intro eta c _ _ i j z h
      simpa only [one_mul, add_zero, ControlledPacketTests.weaken, PacketTest.weaken] using
        hJ i j z _ h


/-- Evaluation agreement carries the finite truncations and fixed source
coefficients along the selected bounds. -/
theorem DifferentiatedPacketBounds.transferAgreement_retained {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b O ι)
    (hS : S.Refines O) (hW : W.Refines O)
    (htS : S.taylorOrder = O.taylorOrder) (htW : W.taylorOrder = O.taylorOrder)
    (hlabels : W.labels ⊆ S.labels) (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    (htrans : ∀ t ∈ W.transitions, t ∈ S.transitions)
    (hderiv : W.derivatives ⊆ S.derivatives)
    (hnorm : W.normalizations ⊆ S.normalizations)
    (hsafe : S.safeIntervalLength ≤ W.safeIntervalLength)
    (hcollar : W.collarWindowConstant ≤ S.collarWindowConstant)
    (hB : W.backstep = S.backstep)
    (E₁ : ∀ i, PacketEvaluation Q ((A.test i).weaken hS))
    (E₂ : ∀ i, PacketEvaluation Q ((A.test i).weaken hW))
    (hagree : ∀ i, EvaluationAgreement (E₁ i) (E₂ i))
    (B : DifferentiatedPacketBounds (A.weaken hS htS) E₁) :
    ∃ B₂ : DifferentiatedPacketBounds (A.weaken hW htW) E₂,
      PreparedBoundsOutput B B₂ ∧
      (∀ (t : TransitionRequest m) (ht : t ∈ W.transitions),
        (B₂.transition t ht).truncation = (B.transition t (htrans t ht)).truncation) ∧
      (∀ s' : PacketSourceIndex B₂.toUniformPacketBounds,
        ∃ s : PacketSourceIndex B.toUniformPacketBounds,
          s.member = s'.member ∧ s.sign = s'.sign ∧ s.band = s'.band ∧
          s.term.mechanism.joinIndex = s'.term.mechanism.joinIndex ∧
          s'.active ⊆ s.active ∧ (∀ z ∈ s'.active, s'.term.cost z = s.term.cost z) ∧
          s.term.precision = s'.term.precision ∧ s.term.costLower = s'.term.costLower) ∧
      B₂.sourcePrecision = B.sourcePrecision ∧ B₂.joinPrecision = B.joinPrecision ∧
      B₂.joinWeight = B.joinWeight ∧ B₂.joinReserve = B.joinReserve ∧
      (∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ i sign (j : Fin m) z cost,
        B.LossControlledAt eta c i sign j z cost →
        B₂.LossControlledAt eta c i sign j z cost) ∧
      (∀ i j z V, JoinFactorsBoundedAt (A.weaken hS htS) E₁ i j z V →
        JoinFactorsBoundedAt (A.weaken hW htW) E₂ i j z V) := by
  obtain ⟨B₂, output, cuts, sources, sourcePrecision, joinPrecision, weight, reserve,
    losses, factors, _, _⟩ :=
    DifferentiatedPacketBounds.transferAgreement_retains_threshold A hS hW htS htW hlabels huses
      htrans hderiv hnorm hsafe hcollar hB E₁ E₂ hagree B
  exact ⟨B₂, output, cuts, sources, sourcePrecision, joinPrecision, weight, reserve, losses, factors⟩

/-- The selected bounds transport both loss controls and join factors. -/
theorem DifferentiatedPacketBounds.transferAgreement_loss {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b O ι)
    (hS : S.Refines O) (hW : W.Refines O)
    (htS : S.taylorOrder = O.taylorOrder) (htW : W.taylorOrder = O.taylorOrder)
    (hlabels : W.labels ⊆ S.labels) (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    (htrans : ∀ t ∈ W.transitions, t ∈ S.transitions)
    (hderiv : W.derivatives ⊆ S.derivatives)
    (hnorm : W.normalizations ⊆ S.normalizations)
    (hsafe : S.safeIntervalLength ≤ W.safeIntervalLength)
    (hcollar : W.collarWindowConstant ≤ S.collarWindowConstant)
    (hB : W.backstep = S.backstep)
    (E₁ : ∀ i, PacketEvaluation Q ((A.test i).weaken hS))
    (E₂ : ∀ i, PacketEvaluation Q ((A.test i).weaken hW))
    (hagree : ∀ i, EvaluationAgreement (E₁ i) (E₂ i))
    (B : DifferentiatedPacketBounds (A.weaken hS htS) E₁) :
    ∃ B₂ : DifferentiatedPacketBounds (A.weaken hW htW) E₂,
      PreparedBoundsOutput B B₂ ∧
      (∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ i sign (j : Fin m) z cost,
        B.LossControlledAt eta c i sign j z cost →
        B₂.LossControlledAt eta c i sign j z cost) ∧
      (∀ i j z V, JoinFactorsBoundedAt (A.weaken hS htS) E₁ i j z V →
        JoinFactorsBoundedAt (A.weaken hW htW) E₂ i j z V) := by
  obtain ⟨B₂, h, _, _, _, _, _, _, hloss, hj⟩ :=
    Hilbert16.PacketCalculus.DifferentiatedPacketBounds.transferAgreement_retained A hS hW
      htS htW hlabels huses htrans hderiv hnorm hsafe hcollar hB E₁ E₂ hagree B
  exact ⟨B₂, h, hloss, hj⟩

/-- Bounds transfer with the same numerical factor budgets. -/
theorem DifferentiatedPacketBounds.transferAgreement {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b O ι)
    (hS : S.Refines O) (hW : W.Refines O)
    (htS : S.taylorOrder = O.taylorOrder) (htW : W.taylorOrder = O.taylorOrder)
    (hlabels : W.labels ⊆ S.labels) (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    (htrans : ∀ t ∈ W.transitions, t ∈ S.transitions)
    (hderiv : W.derivatives ⊆ S.derivatives)
    (hnorm : W.normalizations ⊆ S.normalizations)
    (hsafe : S.safeIntervalLength ≤ W.safeIntervalLength)
    (hcollar : W.collarWindowConstant ≤ S.collarWindowConstant)
    (hB : W.backstep = S.backstep)
    (E₁ : ∀ i, PacketEvaluation Q ((A.test i).weaken hS))
    (E₂ : ∀ i, PacketEvaluation Q ((A.test i).weaken hW))
    (hagree : ∀ i, EvaluationAgreement (E₁ i) (E₂ i))
    (B : DifferentiatedPacketBounds (A.weaken hS htS) E₁) :
    ∃ B₂ : DifferentiatedPacketBounds (A.weaken hW htW) E₂, PreparedBoundsOutput B B₂ :=
  let ⟨B₂, h, _⟩ := DifferentiatedPacketBounds.transferAgreement_loss A hS hW htS htW hlabels huses
    htrans hderiv hnorm hsafe hcollar hB E₁ E₂ hagree B
  ⟨B₂, h⟩

#print axioms DifferentiatedPacketBounds.transferAgreement_retains_threshold

end Hilbert16.PacketCalculus
