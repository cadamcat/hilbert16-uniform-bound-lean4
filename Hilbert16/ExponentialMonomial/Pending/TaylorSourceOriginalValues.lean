import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.CurrentMonomial
/-! # Source valuations agree with the original Taylor-room values -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

private theorem atoms_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (fs : List (PacketFormula C)) :
    (PacketFormula.sum fs).atoms = fs.flatMap PacketFormula.atoms := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms, List.flatMap_cons]
    rw [← PacketFormula.sum, ih]

private theorem mem_atoms_foldr_mul {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {a : PacketAtom C}
    {fs : List (PacketFormula C)} (hf : ∃ f ∈ fs, a ∈ f.atoms) :
    a ∈ (fs.foldr PacketFormula.mul (.constant 1)).atoms := by
  induction fs with
  | nil =>
    rcases hf with ⟨_, hf, _⟩
    cases hf
  | cons f fs ih =>
    rw [List.foldr_cons]
    rcases hf with ⟨g, hg, ha⟩
    rcases List.mem_cons.mp hg with rfl | hgs
    · simp only [PacketFormula.atoms]
      exact List.mem_append_left _ ha
    · simp only [PacketFormula.atoms]
      exact List.mem_append_right _ (ih ⟨g, hgs, ha⟩)

private theorem background_mem_sourceTaylorTermFormula {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {sign : Bool}
    {band : Fin m} (tau : TaylorTerm m band.val) (l : Fin m) :
    PacketAtom.background (C := C) sign band l ∈
      (sourceTaylorTermFormula C sign band tau).atoms := by
  have hpower : PacketAtom.background (C := C) sign band l ∈
      (PacketFormula.mul (.constant (tau.background l : ℂ))
        (.atom (.background sign band l))).atoms := by
    simp only [PacketFormula.atoms, List.nil_append]
    exact List.mem_cons_self
  have hsum : PacketAtom.background (C := C) sign band l ∈
      (PacketFormula.sum (List.ofFn fun i : Fin m =>
        PacketFormula.mul (.constant (tau.background i : ℂ))
          (.atom (.background sign band i)))).atoms := by
    rw [atoms_sum]
    exact List.mem_flatMap.mpr ⟨_, List.mem_ofFn.mpr ⟨l, rfl⟩, hpower⟩
  unfold sourceTaylorTermFormula
  simp only [PacketFormula.atoms]
  exact List.mem_append_left _ (List.mem_append_right _ hsum)

private theorem factor_mem_sourceTaylorTermFormula {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {sign : Bool}
    {band : Fin m} {tau : TaylorTerm m band.val} {p : Fin m × Space band.val}
    (hp : p ∈ tau.factors) :
    PacketAtom.backgroundRaw (C := C) p.1 sign ⟨band.castSucc, p.2⟩ ∈
      (sourceTaylorTermFormula C sign band tau).atoms := by
  have hone : PacketAtom.backgroundRaw (C := C) p.1 sign ⟨band.castSucc, p.2⟩ ∈
      (PacketFormula.atom (.backgroundRaw p.1 sign ⟨band.castSucc, p.2⟩)).atoms := by
    simp only [PacketFormula.atoms]
    exact List.mem_cons_self
  have hfold : PacketAtom.backgroundRaw (C := C) p.1 sign ⟨band.castSucc, p.2⟩ ∈
      ((tau.factors.map fun f =>
        PacketFormula.atom (.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩)).foldr
          PacketFormula.mul (.constant 1)).atoms :=
    mem_atoms_foldr_mul ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hone⟩
  unfold sourceTaylorTermFormula
  simp only [PacketFormula.atoms]
  exact List.mem_append_left _ (List.mem_append_left _ hfold)

private theorem background_mem_sourceTaylorSeriesFormula {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {sign : Bool}
    {band : Fin m} {terms : List (TaylorTerm m band.val)} (hne : terms ≠ [])
    (l : Fin m) :
    PacketAtom.background (C := C) sign band l ∈
      (sourceTaylorSeriesFormula C sign band terms).atoms := by
  obtain ⟨tau, htau⟩ := List.exists_mem_of_ne_nil terms hne
  rw [sourceTaylorSeriesFormula, atoms_sum]
  exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨tau, htau, rfl⟩,
    background_mem_sourceTaylorTermFormula tau l⟩

private theorem factor_mem_sourceTaylorSeriesFormula {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {sign : Bool}
    {band : Fin m} {terms : List (TaylorTerm m band.val)} (f : termFactors terms) :
    PacketAtom.backgroundRaw (C := C) f.1.1 sign ⟨band.castSucc, f.1.2⟩ ∈
      (sourceTaylorSeriesFormula C sign band terms).atoms := by
  have hf : f.1 ∈ terms.flatMap TaylorTerm.factors := by
    have hmem : f.1 ∈ termFactors terms := f.property
    unfold termFactors at hmem
    rwa [List.mem_toFinset] at hmem
  rw [List.mem_flatMap] at hf
  obtain ⟨tau, htau, hp⟩ := hf
  rw [sourceTaylorSeriesFormula, atoms_sum]
  exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨tau, htau, rfl⟩,
    factor_mem_sourceTaylorTermFormula hp⟩

/-- A nonempty Taylor list contains every current background atom, including
those with zero power. Every listed factor atom also occurs in the formula.
V.atom_value and same-lift representative overlap compare these values with
S.room.background and S.factor on the whole original open S.domain. Empty
lists need no background comparison and have no factor positions.
Source: 04-calculus.tex:95–109,315–354,407–452. -/
theorem TaylorSourceRealization.originalValues {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {band : Fin m} {terms : List (TaylorTerm m band.val)}
    (S : TaylorRoom C sign band terms) (V : TaylorSourceRealization S) :
    (terms ≠ [] → ∀ l : Fin m,
      Set.EqOn (V.valuation (.background sign band l))
        ((C.background sign band l).value (S.room.background l)) S.domain) ∧
      ∀ f : termFactors terms,
        Set.EqOn (V.valuation (.backgroundRaw f.1.1 sign ⟨band.castSucc, f.1.2⟩))
          (fun x => S.factorValue x f) S.domain := by
  constructor
  · intro hne l x hx
    have ha := background_mem_sourceTaylorSeriesFormula (C := C) (sign := sign)
      (band := band) hne l
    have hval := V.atom_value (.background sign band l) ha hx
    have hdomV : x ∈ (C.background sign band l).domain
        (V.atom_rep (.background sign band l) ha) :=
      V.contains (.background sign band l) ha hx
    have hroom : x ∈ S.room.domain := ((S.mem_domain x).mp hx).1
    have hdomS : x ∈ (C.background sign band l).domain (S.room.background l) :=
      ((S.room.mem_domain x).mp hroom).2 l
    exact hval.trans ((C.background sign band l).overlap
      (V.atom_rep (.background sign band l) ha) (S.room.background l)
      ((V.same_lift (.background sign band l) ha).trans (S.room.background_lift l).symm)
      ⟨hdomV, hdomS⟩)
  · intro f x hx
    let a : PacketAtom C := .backgroundRaw f.1.1 sign ⟨band.castSucc, f.1.2⟩
    have ha : a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms :=
      factor_mem_sourceTaylorSeriesFormula (C := C) (sign := sign) (band := band) f
    have hval := V.atom_value a ha hx
    have hdomV : x ∈ a.function.domain (V.atom_rep a ha) := V.contains a ha hx
    have hdomS : x ∈ a.function.domain (S.factor f) := ((S.mem_domain x).mp hx).2 f
    exact hval.trans (a.function.overlap (V.atom_rep a ha) (S.factor f)
      ((V.same_lift a ha).trans (S.factor_lift f).symm) ⟨hdomV, hdomS⟩)

end Hilbert16.ExponentialMonomial
