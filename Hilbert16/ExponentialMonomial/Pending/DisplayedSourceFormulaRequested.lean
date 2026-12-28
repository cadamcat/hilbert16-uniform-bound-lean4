import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.DisplayedTermsLabelTerms
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceFormulaScope
import Hilbert16.ExponentialMonomial.Pending.TriangularSourceFormulaScope
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.MonomialFormula
/-! # Every atom of a displayed source formula is an original requested source -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Atoms of a finite product are the atoms of its factors. -/
private theorem mem_foldr_mul_atoms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (fs : List (PacketFormula C)) (a : PacketAtom C) :
    a ∈ (fs.foldr PacketFormula.mul (.constant 1)).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.atoms]
  | cons f fs ih =>
    constructor
    · intro h
      rw [List.foldr_cons, PacketFormula.atoms, List.mem_append] at h
      rcases h with h | h
      · exact ⟨f, List.mem_cons_self, h⟩
      · obtain ⟨g, hg, ha⟩ := ih.mp h
        exact ⟨g, List.mem_cons_of_mem _ hg, ha⟩
    · intro h
      rw [List.foldr_cons, PacketFormula.atoms, List.mem_append]
      obtain ⟨g, hg, ha⟩ := h
      rcases List.mem_cons.mp hg with rfl | hg
      · exact Or.inl ha
      · exact Or.inr (ih.mpr ⟨g, hg, ha⟩)

/-- A triangular scale formula contributes only current backgrounds. -/
private theorem sourceScaleFormula_background {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (sign : Bool) (band l : Fin m) {a : PacketAtom C}
    (ha : a ∈ (sourceScaleFormula C sign band l).atoms) :
    ∃ q : Fin m, a = PacketAtom.background sign band q := by
  obtain ⟨q, _, hq⟩ := (triangularSourceScaleFormula_scope C sign band m l).2 a ha
  exact ⟨q, hq⟩

/-- The tail monomial reads only current backgrounds of the same band. -/
private theorem sourceBandMonomial_background {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (sign : Bool) (band : Fin m) (mu : Space m) {a : PacketAtom C}
    (ha : a ∈ (sourceBandMonomialFormula C sign band mu).atoms) :
    ∃ q : Fin m, a = PacketAtom.background sign band q := by
  simp only [sourceBandMonomialFormula, PacketFormula.atoms] at ha
  obtain ⟨f, hf, ha⟩ := (formula_sum_atoms _ a).mp ha
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
  simp only [PacketFormula.atoms, List.nil_append] at ha
  exact sourceScaleFormula_background C sign band l ha

/-- Background powers in one Taylor term are current backgrounds. -/
private theorem sourceBackgroundPower_background {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (band : Fin m) (tau : TaylorTerm m band.val) {a : PacketAtom C}
    (ha : a ∈ (PacketFormula.exp (PacketFormula.sum (List.ofFn fun l : Fin m =>
      PacketFormula.mul (.constant (tau.background l : ℂ))
        (.atom (PacketAtom.background sign band l))))).atoms) :
    ∃ l : Fin m, a = PacketAtom.background sign band l := by
  simp only [PacketFormula.atoms] at ha
  obtain ⟨f, hf, ha⟩ := (formula_sum_atoms _ a).mp ha
  obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hf
  simp only [PacketFormula.atoms, List.nil_append, List.mem_singleton] at ha
  exact ⟨l, ha⟩

/-- Atlas factors in one Taylor term are exactly that term's factors. -/
private theorem sourceFactorProduct_factor {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (band : Fin m) (tau : TaylorTerm m band.val) {a : PacketAtom C}
    (ha : a ∈ ((tau.factors.map fun f =>
      PacketFormula.atom (PacketAtom.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩)).foldr
        PacketFormula.mul (.constant 1)).atoms) :
    ∃ f ∈ tau.factors, a = PacketAtom.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩ := by
  obtain ⟨g, hg, ha⟩ := (mem_foldr_mul_atoms _ a).mp ha
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  simp only [PacketFormula.atoms, List.mem_singleton] at ha
  exact ⟨f, hf, ha⟩

/-- A displayed Taylor series uses current backgrounds or its listed factors. -/
private theorem sourceTaylorSeriesFormula_atoms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (sign : Bool) (band : Fin m) (terms : List (TaylorTerm m band.val)) {a : PacketAtom C}
    (ha : a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms) :
    (∃ l : Fin m, a = PacketAtom.background sign band l) ∨
      ∃ f ∈ termFactors terms,
        a = PacketAtom.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩ := by
  rw [sourceTaylorSeriesFormula] at ha
  obtain ⟨g, hg, ha⟩ := (formula_sum_atoms _ a).mp ha
  obtain ⟨tau, htau, rfl⟩ := List.mem_map.mp hg
  have hsplit :
      a ∈ ((tau.factors.map fun f =>
          PacketFormula.atom (PacketAtom.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩)).foldr
            PacketFormula.mul (.constant 1)).atoms ∨
      a ∈ (PacketFormula.sum (List.ofFn fun l : Fin m =>
        PacketFormula.mul (.constant (tau.background l : ℂ))
          (.atom (PacketAtom.background sign band l)))).atoms ∨
      a ∈ (sourceBandMonomialFormula C sign band tau.rate).atoms := by
    simpa [sourceTaylorTermFormula, PacketFormula.atoms, List.nil_append, List.mem_append,
      List.mem_nil_iff, false_or, or_false] using ha
  rcases hsplit with hfac | hpow | hmono
  · obtain ⟨f, hf, rfl⟩ := sourceFactorProduct_factor sign band tau hfac
    exact Or.inr ⟨f, mem_termFactors htau hf, rfl⟩
  · exact Or.inl (sourceBackgroundPower_background sign band tau hpow)
  · exact Or.inl (sourceBandMonomial_background C sign band tau.rate hmono)

/-- The scope leaf gives current backgrounds or original term factors.
Backgrounds are always requested; for a factor, use displayedTerms_eq_labelTerms
and taylorFactorUses_subset_of_label, then h_src's domain-use clause.
This is the existing request, without adding any new source label.
Source: 04-calculus.tex:95–109,315–354,407–452. -/
theorem sourceDisplayedFormula_requested {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    (sign : Bool) (band : Fin m) (alpha : Space band.val)
    (hlabel : (sign, ⟨band.castSucc, alpha⟩) ∈
      displayedOutputLabels F C gamma scaleCoeff R) :
    ∀ a ∈ (sourceDisplayedFormula C gamma sign band alpha).atoms,
      RequestedSourceObject Q sign band a := by
  intro a ha
  rw [sourceDisplayedFormula] at ha
  rcases sourceTaylorSeriesFormula_atoms C sign band
      (displayedTerms C gamma sign band alpha) ha with ⟨l, rfl⟩ | ⟨f, hf, rfl⟩
  · exact Or.inr (Or.inl ⟨l, rfl⟩)
  · obtain ⟨_, _, _, hdom, _⟩ := h_src
    refine Or.inr (Or.inr ⟨f.1, f.2, rfl, ?_⟩)
    refine ⟨PacketDomainUse.mk sign ⟨band.castSucc, f.2⟩ (some f.1) band PacketRegion.band,
      hdom _ (taylorFactorUses_subset_of_label F C gamma scaleCoeff scaleRep R hlabel _ ?_),
      rfl, rfl, rfl, Or.inl rfl⟩
    unfold taylorFactorUses
    have hlt : (band.castSucc : Fin (m + 1)).val < m := band.isLt
    rw [dif_pos hlt]
    refine List.mem_append_left _ (List.mem_map.mpr ⟨f, Finset.mem_toList.mpr ?_, rfl⟩)
    let p : Bool × PacketLabel m := (sign, ⟨band.castSucc, alpha⟩)
    have hlist :
        labelTerms C gamma p.1 p.2.fst.val hlt.le p.2.snd =
        labelTerms C gamma sign band.val band.isLt.le alpha := by
      change labelTerms C gamma sign band.val hlt.le alpha =
        labelTerms C gamma sign band.val band.isLt.le alpha
      exact congrArg (fun hle : band.val ≤ m => labelTerms C gamma sign band.val hle alpha)
        (Subsingleton.elim hlt.le band.isLt.le)
    rw [hlist]
    rw [← displayedTerms_eq_labelTerms C gamma sign band alpha]
    exact hf

/-- Each source atom of a displayed occurrence is requested on the original
source, with the factor token supplied by that occurrence.
Source: 04-calculus.tex:95–109,315–354,407–452. -/
theorem sourceDisplayedFormula_requested_of_occurrence {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (sign : Bool) (band : Fin m) (α : Space band.val)
    (requested : (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).RequestedMainLabel
      sign ⟨band.castSucc, α⟩) :
    ∀ a ∈ (sourceDisplayedFormula C γ sign band α).atoms,
      RequestedSourceObject Q sign band a := by
  intro a ha
  rcases (sourceTaylorSeriesFormula_scope C sign band (displayedTerms C γ sign band α)).2 a ha
      with ⟨l, rfl⟩ | ⟨l, β, factor, rfl⟩
  · exact Or.inr (Or.inl ⟨l, rfl⟩)
  · exact Or.inr (Or.inr ⟨l, β, rfl, RequestedBackgroundLabel.mono h_src
      (displayedFactor_requested_of_occurrence F C γ scaleCoeff scaleRep requested (Or.inl factor))⟩)

end Hilbert16.ExponentialMonomial
