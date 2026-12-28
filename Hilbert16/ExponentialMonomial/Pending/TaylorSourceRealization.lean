import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceFormulaScope
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceFormulaValue
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.CurrentMonomial
/-! # Original Taylor rooms supply actual source-formula representatives -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

private theorem sourceAtoms_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (fs : List (PacketFormula C)) :
    (PacketFormula.sum fs).atoms = fs.flatMap PacketFormula.atoms := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms, List.flatMap_cons]
    rw [← PacketFormula.sum, ih]

private theorem sourceAtoms_foldr_mul_mem {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {a : PacketAtom C} {fs : List (PacketFormula C)}
    (h : ∃ f ∈ fs, a ∈ f.atoms) : a ∈ (fs.foldr PacketFormula.mul (.constant 1)).atoms := by
  induction fs with
  | nil =>
    rcases h with ⟨_, hmem, _⟩
    cases hmem
  | cons f fs ih =>
    rw [List.foldr_cons]
    rcases h with ⟨g, hg, ha⟩
    rcases List.mem_cons.mp hg with rfl | hgs
    · simp only [PacketFormula.atoms]
      exact List.mem_append_left _ ha
    · simp only [PacketFormula.atoms]
      exact List.mem_append_right _ (ih ⟨g, hgs, ha⟩)

private theorem taylorFactor_mem_sourceTermAtoms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {sign : Bool}
    {band : Fin m} {terms : List (TaylorTerm m band.val)}
    {tau : TaylorTerm m band.val} (htau : tau ∈ terms)
    {f : Fin m × Space band.val} (hf : f ∈ tau.factors) :
    PacketAtom.backgroundRaw (C := C) f.1 sign ⟨band.castSucc, f.2⟩ ∈
      (sourceTaylorTermFormula C sign band tau).atoms := by
  have hone : PacketAtom.backgroundRaw (C := C) f.1 sign ⟨band.castSucc, f.2⟩ ∈
      (PacketFormula.atom (.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩)).atoms := by
    simp only [PacketFormula.atoms]
    exact List.mem_cons_self
  have hfold : PacketAtom.backgroundRaw (C := C) f.1 sign ⟨band.castSucc, f.2⟩ ∈
      ((tau.factors.map fun g =>
        PacketFormula.atom (.backgroundRaw g.1 sign ⟨band.castSucc, g.2⟩)).foldr
          PacketFormula.mul (.constant 1)).atoms :=
    sourceAtoms_foldr_mul_mem ⟨_, List.mem_map.mpr ⟨f, hf, rfl⟩, hone⟩
  unfold sourceTaylorTermFormula
  simp only [PacketFormula.atoms]
  exact List.mem_append_left _ (List.mem_append_left _ hfold)

private theorem taylorFactor_mem_sourceFormula {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {sign : Bool}
    {band : Fin m} {terms : List (TaylorTerm m band.val)}
    (f : termFactors terms) :
    PacketAtom.backgroundRaw (C := C) f.1.1 sign ⟨band.castSucc, f.1.2⟩ ∈
      (sourceTaylorSeriesFormula C sign band terms).atoms := by
  have hf : f.1 ∈ terms.flatMap TaylorTerm.factors := by
    have hmem : f.1 ∈ termFactors terms := f.2
    unfold termFactors at hmem
    rwa [List.mem_toFinset] at hmem
  rw [List.mem_flatMap] at hf
  obtain ⟨tau, htau, hfactor⟩ := hf
  rw [sourceTaylorSeriesFormula, sourceAtoms_sum]
  apply List.mem_flatMap.mpr
  refine ⟨sourceTaylorTermFormula C sign band tau, ?_, ?_⟩
  · rw [List.mem_map]
    exact ⟨tau, htau, rfl⟩
  · exact taylorFactor_mem_sourceTermAtoms htau hfactor

private theorem taylorSource_atom_rep_exists {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {band : Fin m} {terms : List (TaylorTerm m band.val)}
    (S : TaylorRoom C sign band terms) :
    ∀ (a : PacketAtom C), a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms →
      ∃ r : a.function.Representative,
        a.function.tag r = S.room.lift ∧ S.domain ⊆ a.function.domain r := by
  intro a ha
  rcases (sourceTaylorSeriesFormula_scope C sign band terms).2 a ha with hbg | hfactor
  · rcases hbg with ⟨l, rfl⟩
    refine ⟨S.room.background l, S.room.background_lift l, ?_⟩
    intro x hx
    exact ((S.room.mem_domain x).mp (((S.mem_domain x).mp hx).1)).2 l
  · rcases hfactor with ⟨l, alpha, hf, rfl⟩
    let f : termFactors terms := ⟨(l, alpha), hf⟩
    refine ⟨S.factor f, S.factor_lift f, ?_⟩
    intro x hx
    exact ((S.mem_domain x).mp hx).2 f

/-- Scope selects only the room's current background representatives and its
listed factor representatives, all with the original lift. Choose one for each
occurring atom and extend its value by zero on unused atoms. On S.domain the
chosen representatives overlap the room's original ones. Their smoothness and
the exact Taylor value identity supply every certificate field.
Source: 04-calculus.tex:95–109,315–354,407–452. -/
theorem exists_taylorSourceRealization {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {band : Fin m} {terms : List (TaylorTerm m band.val)}
    (S : TaylorRoom C sign band terms) : Nonempty (TaylorSourceRealization S) := by
  classical
  have hrep := taylorSource_atom_rep_exists S
  let atomRep : ∀ (a : PacketAtom C),
      a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms → a.function.Representative :=
    fun a ha => Classical.choose (hrep a ha)
  let valuation : PacketAtom C → ComplexSpace (n + k) → ℂ := fun a x =>
    if ha : a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms then
      a.function.value (atomRep a ha) x
    else
      match a with
      | .background s j l =>
          if h : s = sign ∧ j = band then
            (C.background sign band l).value (S.room.background l) x
          else 0
      | _ => 0
  have hvalue : ∀ (a : PacketAtom C)
      (ha : a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms),
      Set.EqOn (valuation a) (a.function.value (atomRep a ha)) S.domain := by
    intro a ha x hx
    simp [valuation, atomRep, ha]
  refine ⟨⟨valuation, atomRep, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a ha
    exact (Classical.choose_spec (hrep a ha)).1
  · intro a ha
    exact (Classical.choose_spec (hrep a ha)).2
  · intro a ha x hx
    exact hvalue a ha hx
  · intro a ha
    exact ((a.function.smooth (atomRep a ha)).mono fun x hx =>
      (Classical.choose_spec (hrep a ha)).2 hx).congr fun x hx =>
        hvalue a ha hx
  · intro x hx
    apply sourceTaylorSeriesFormula_value S valuation x hx
    · intro l
      let a : PacketAtom C := .background sign band l
      by_cases ha : a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms
      · have hval := hvalue a ha hx
        have hdomA : x ∈ a.function.domain (atomRep a ha) :=
          (Classical.choose_spec (hrep a ha)).2 hx
        have hdomS : x ∈ (C.background sign band l).domain (S.room.background l) :=
          ((S.room.mem_domain x).mp (((S.mem_domain x).mp hx).1)).2 l
        have htag : a.function.tag (atomRep a ha) =
            a.function.tag (S.room.background l) := by
          exact (Classical.choose_spec (hrep a ha)).1 |>.trans
            (S.room.background_lift l).symm
        exact hval.trans
          (a.function.overlap (atomRep a ha) (S.room.background l) htag ⟨hdomA, hdomS⟩)
      · change valuation (.background sign band l) x =
          (C.background sign band l).value (S.room.background l) x
        simp [valuation, ha, a]
    · intro f hf
      let f' : termFactors terms := ⟨f, hf⟩
      let a : PacketAtom C :=
        .backgroundRaw f'.1.1 sign ⟨band.castSucc, f'.1.2⟩
      have ha : a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms :=
        taylorFactor_mem_sourceFormula f'
      have hval := hvalue a ha hx
      have hdomA : x ∈ a.function.domain (atomRep a ha) :=
        (Classical.choose_spec (hrep a ha)).2 hx
      have hdomS : x ∈ a.function.domain (S.factor f') :=
        ((S.mem_domain x).mp hx).2 f'
      have htag : a.function.tag (atomRep a ha) = a.function.tag (S.factor f') :=
        (Classical.choose_spec (hrep a ha)).1 |>.trans (S.factor_lift f').symm
      calc
        valuation a x = a.function.value (atomRep a ha) x := hval
        _ = a.function.value (S.factor f') x :=
          a.function.overlap (atomRep a ha) (S.factor f') htag ⟨hdomA, hdomS⟩
        _ = (S.valuation x).factor f := by
          have hsub : f' = (⟨f, hf⟩ : termFactors terms) := by
            apply Subtype.ext
            rfl
          simp only [TaylorRoom.valuation, dif_pos hf, TaylorRoom.factorValue, a]
          rw [hsub]
          rfl

end Hilbert16.ExponentialMonomial
