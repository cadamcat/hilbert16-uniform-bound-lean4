import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-!
# Displayed raws under a later band are local formulas

Source: 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem displayedFormulaEvalSum (C : PacketCore Tag F n b)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.eval v x + (PacketFormula.sum fs).eval v x = f.eval v x + _
    rw [ih]
    rfl

private theorem displayedFormulaMemAtomsSum (C : PacketCore Tag F n b)
    (a : PacketAtom C) (fs : List (PacketFormula C)) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ _
    simp only [List.mem_append, ih, List.mem_cons]
    aesop

private theorem displayedFormulaRegularSum (C : PacketCore Tag F n b)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).RegularAt v x ↔ ∀ f ∈ fs, f.RegularAt v x := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.RegularAt]
  | cons f fs ih =>
    change f.RegularAt v x ∧ (PacketFormula.sum fs).RegularAt v x ↔ _
    simp only [ih, List.mem_cons, forall_eq_or_imp]

private def displayedTaylorFactorFormula (C : PacketCore Tag F n b) (sign : Bool)
    (band : Fin m) (factors : List (Fin m × Space band.val)) : PacketFormula C :=
  (factors.map fun f => .atom (.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩)).foldr
    PacketFormula.mul (.constant 1)

private def displayedTaylorBackgroundFormula (C : PacketCore Tag F n b) (sign : Bool)
    (band : Fin m) (τ : TaylorTerm m band.val) : PacketFormula C :=
  .sum (List.ofFn fun l : Fin m =>
    .mul (.constant (τ.background l : ℂ)) (.atom (.background sign band l)))

private def displayedTaylorRateFormula (C : PacketCore Tag F n b) (sign : Bool)
    (band : Fin m) (τ : TaylorTerm m band.val) : PacketFormula C :=
  .sum ((Finset.univ.filter (fun l : Fin m => band ≤ l)).toList.map fun l =>
    .mul (.constant (τ.rate l : ℂ)) (.exp (.atom (.logarithm sign band l))))

private def displayedTaylorTermFormula (C : PacketCore Tag F n b) (sign : Bool)
    (band : Fin m) (τ : TaylorTerm m band.val) : PacketFormula C :=
  .mul
    (.mul
      (.mul (.constant τ.coeff)
        (displayedTaylorFactorFormula C sign band τ.factors))
      (.exp (displayedTaylorBackgroundFormula C sign band τ)))
    (.exp (.neg (displayedTaylorRateFormula C sign band τ)))

private def displayedTaylorFormula (C : PacketCore Tag F n b) (sign : Bool)
    (band : Fin m) (terms : List (TaylorTerm m band.val)) : PacketFormula C :=
  .sum (terms.map (displayedTaylorTermFormula C sign band))

private theorem displayedTaylorFactorFormula_atoms (C : PacketCore Tag F n b)
    (sign : Bool) (band : Fin m) (factors : List (Fin m × Space band.val))
    (a : PacketAtom C) :
    a ∈ (displayedTaylorFactorFormula C sign band factors).atoms ↔
      ∃ f ∈ factors, a = .backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩ := by
  induction factors with
  | nil => simp [displayedTaylorFactorFormula, PacketFormula.atoms]
  | cons f factors ih =>
    simp only [displayedTaylorFactorFormula, List.map_cons, List.foldr_cons,
      PacketFormula.atoms, List.mem_append, List.mem_singleton]
    constructor
    · rintro (ha | ha)
      · exact ⟨f, by simp, ha⟩
      · obtain ⟨g, hg, hga⟩ := ih.mp ha
        exact ⟨g, by simp [hg], hga⟩
    · rintro ⟨g, hg, hga⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · exact Or.inl hga
      · exact Or.inr (ih.mpr ⟨g, hg, hga⟩)

private theorem displayedTaylorTermFormula_atoms (C : PacketCore Tag F n b)
    (sign : Bool) (band : Fin m) (τ : TaylorTerm m band.val) (a : PacketAtom C)
    (ha : a ∈ (displayedTaylorTermFormula C sign band τ).atoms) :
    (∃ f ∈ τ.factors, a = .backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩) ∨
      (∃ l, a = .background sign band l) ∨ (∃ l, a = .logarithm sign band l) := by
  have hshape : a ∈
      ((displayedTaylorFactorFormula C sign band τ.factors).atoms ++
        (displayedTaylorBackgroundFormula C sign band τ).atoms) ++
        (displayedTaylorRateFormula C sign band τ).atoms := by
    simpa only [displayedTaylorTermFormula, PacketFormula.atoms, PacketFormula.neg,
      List.nil_append] using ha
  rcases List.mem_append.mp hshape with hleft | hrate
  · rcases List.mem_append.mp hleft with hfac | hbackground
    · exact Or.inl ((displayedTaylorFactorFormula_atoms C sign band τ.factors a).mp hfac)
    · have hsum : a ∈ (PacketFormula.sum (List.ofFn fun l : Fin m =>
          .mul (.constant (τ.background l : ℂ)) (.atom (.background sign band l)))).atoms := by
        simpa only [displayedTaylorBackgroundFormula] using hbackground
      obtain ⟨f, hf, hfa⟩ := (displayedFormulaMemAtomsSum C a _).mp hsum
      rw [List.mem_ofFn] at hf
      obtain ⟨l, rfl⟩ := hf
      simp only [PacketFormula.atoms, List.nil_append, List.mem_singleton] at hfa
      exact Or.inr (Or.inl ⟨l, hfa⟩)
  · have hsum : a ∈ (PacketFormula.sum
        (((Finset.univ.filter (fun l : Fin m => band ≤ l)).toList.map fun l =>
          .mul (.constant (τ.rate l : ℂ)) (.exp (.atom (.logarithm sign band l)))))).atoms := by
        simpa only [displayedTaylorRateFormula] using hrate
    obtain ⟨f, hf, hfa⟩ := (displayedFormulaMemAtomsSum C a _).mp hsum
    rw [List.mem_map] at hf
    obtain ⟨l, _, rfl⟩ := hf
    simp only [PacketFormula.atoms, List.nil_append, List.mem_singleton] at hfa
    exact Or.inr (Or.inr ⟨l, hfa⟩)

private theorem displayedTaylorFormula_atom_representative
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms : List (TaylorTerm m band.val)} (R : TaylorRoom C sign band terms)
    (a : PacketAtom C) (ha : a ∈ (displayedTaylorFormula C sign band terms).atoms) :
    ∃ r : a.function.Representative,
      a.function.tag r = R.room.lift ∧ R.domain ⊆ a.function.domain r := by
  have hmem := (displayedFormulaMemAtomsSum C a
    (terms.map (displayedTaylorTermFormula C sign band))).mp (by
      simpa only [displayedTaylorFormula] using ha)
  obtain ⟨f, hf, hfa⟩ := hmem
  rw [List.mem_map] at hf
  obtain ⟨τ, hτ, rfl⟩ := hf
  rcases displayedTaylorTermFormula_atoms C sign band τ a hfa with hfactor | hcurrent
  · obtain ⟨f, hf, rfl⟩ := hfactor
    let f' : termFactors terms := ⟨f, mem_termFactors hτ hf⟩
    refine ⟨R.factor f', R.factor_lift f', ?_⟩
    intro x hx
    exact ((R.mem_domain x).mp hx).2 f'
  · rcases hcurrent with hbackground | hlogarithm
    · obtain ⟨l, rfl⟩ := hbackground
      refine ⟨R.room.background l, R.room.background_lift l, ?_⟩
      intro x hx
      exact (((R.room.mem_domain x).mp ((R.mem_domain x).mp hx).1).2 l)
    · obtain ⟨l, rfl⟩ := hlogarithm
      refine ⟨R.room.logarithm l, R.room.logarithm_lift l, ?_⟩
      intro x hx
      exact (((R.room.mem_domain x).mp ((R.mem_domain x).mp hx).1).1 l)

private noncomputable def taylorRoomAtomRepresentative
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms : List (TaylorTerm m band.val)} (R : TaylorRoom C sign band terms)
    (a : PacketAtom C) : Option {r : a.function.Representative //
      a.function.tag r = R.room.lift ∧ R.domain ⊆ a.function.domain r} := by
  classical
  exact if h : ∃ r : a.function.Representative,
      a.function.tag r = R.room.lift ∧ R.domain ⊆ a.function.domain r then
    some ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩
  else none

private noncomputable def taylorRoomAtomValue
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms : List (TaylorTerm m band.val)} (R : TaylorRoom C sign band terms)
    (a : PacketAtom C) (x : ComplexSpace (n + k)) : ℂ :=
  (taylorRoomAtomRepresentative R a).elim 0 fun r => a.function.value r.1 x

private theorem taylorRoomAtomValue_eq
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms : List (TaylorTerm m band.val)} (R : TaylorRoom C sign band terms)
    (a : PacketAtom C) (r : a.function.Representative)
    (htag : a.function.tag r = R.room.lift)
    (hdom : R.domain ⊆ a.function.domain r) {x : ComplexSpace (n + k)}
    (hx : x ∈ R.domain) :
    taylorRoomAtomValue R a x = a.function.value r x := by
  classical
  have hex : ∃ q : a.function.Representative,
      a.function.tag q = R.room.lift ∧ R.domain ⊆ a.function.domain q := ⟨r, htag, hdom⟩
  have hqtag := (Classical.choose_spec hex).1
  have hqdom := (Classical.choose_spec hex).2
  have hoverlap := a.function.overlap (Classical.choose hex) r (hqtag.trans htag.symm)
  have hpoint : x ∈ a.function.domain (Classical.choose hex) ∩ a.function.domain r :=
    ⟨hqdom hx, hdom hx⟩
  have hval := hoverlap hpoint
  simpa [taylorRoomAtomValue, taylorRoomAtomRepresentative, hex] using hval

private theorem displayedTaylorFactorFormula_eval
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms : List (TaylorTerm m band.val)} (R : TaylorRoom C sign band terms)
    (τ : TaylorTerm m band.val) (hτ : τ ∈ terms)
    (x : ComplexSpace (n + k)) (hx : x ∈ R.domain) :
    (displayedTaylorFactorFormula C sign band τ.factors).eval (taylorRoomAtomValue R) x =
      (τ.factors.attach.map fun f =>
        R.factorValue x ⟨f.1, mem_termFactors hτ f.2⟩).prod := by
  have hfold : ∀ fs : List (PacketFormula C),
      (fs.foldr PacketFormula.mul (.constant 1)).eval (taylorRoomAtomValue R) x =
        (fs.map fun f => f.eval (taylorRoomAtomValue R) x).prod := by
    intro fs
    induction fs with
    | nil => rfl
    | cons f fs ih => simp [List.foldr_cons, PacketFormula.eval, ih]
  have hmap : (τ.factors.attach.map fun f =>
      taylorRoomAtomValue R (.backgroundRaw f.1.1 sign ⟨band.castSucc, f.1.2⟩) x) =
      (τ.factors.attach.map fun f => R.factorValue x ⟨f.1, mem_termFactors hτ f.2⟩) := by
    apply List.map_congr_left
    intro f hf
    have hval := taylorRoomAtomValue_eq R
      (.backgroundRaw f.1.1 sign ⟨band.castSucc, f.1.2⟩)
      (R.factor ⟨f.1, mem_termFactors hτ f.2⟩)
      (R.factor_lift ⟨f.1, mem_termFactors hτ f.2⟩)
      (fun y hy => (R.mem_domain y).mp hy |>.2 ⟨f.1, mem_termFactors hτ f.2⟩) hx
    simpa only [TaylorRoom.factorValue, PacketAtom.function] using hval
  rw [displayedTaylorFactorFormula, hfold]
  simp only [List.map_map, Function.comp_def, PacketFormula.eval]
  rw [← List.attach_map_val (l := τ.factors)
    (f := fun f => taylorRoomAtomValue R
      (.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩) x)]
  rw [hmap]

private theorem displayedTaylorTermFormula_eval
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms : List (TaylorTerm m band.val)} (R : TaylorRoom C sign band terms)
    (τ : TaylorTerm m band.val) (hτ : τ ∈ terms)
    (x : ComplexSpace (n + k)) (hx : x ∈ R.domain) :
    (displayedTaylorTermFormula C sign band τ).eval (taylorRoomAtomValue R) x =
      R.termValue x τ hτ := by
  classical
  have hbgatom (l : Fin m) :
      taylorRoomAtomValue R (.background sign band l) x =
        (C.background sign band l).value (R.room.background l) x :=
    taylorRoomAtomValue_eq R (.background sign band l) (R.room.background l)
      (R.room.background_lift l)
      (fun y hy => (((R.room.mem_domain y).mp ((R.mem_domain y).mp hy).1).2 l)) hx
  have hlogatom (l : Fin m) :
      taylorRoomAtomValue R (.logarithm sign band l) x =
        (C.logarithm sign band l).value (R.room.logarithm l) x :=
    taylorRoomAtomValue_eq R (.logarithm sign band l) (R.room.logarithm l)
      (R.room.logarithm_lift l)
      (fun y hy => (((R.room.mem_domain y).mp ((R.mem_domain y).mp hy).1).1 l)) hx
  have hfactor := displayedTaylorFactorFormula_eval R τ hτ x hx
  have hbackground : (displayedTaylorBackgroundFormula C sign band τ).eval
      (taylorRoomAtomValue R) x =
        ∑ l, (τ.background l : ℂ) *
          (C.background sign band l).value (R.room.background l) x := by
    rw [displayedTaylorBackgroundFormula, displayedFormulaEvalSum C]
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def,
      PacketFormula.eval, hbgatom]
  have hrate : (displayedTaylorRateFormula C sign band τ).eval
      (taylorRoomAtomValue R) x =
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => band ≤ l),
          (τ.rate l : ℂ) * Complex.exp
            ((C.logarithm sign band l).value (R.room.logarithm l) x) := by
    rw [displayedTaylorRateFormula, displayedFormulaEvalSum C]
    simp only [List.map_map, Function.comp_def, PacketFormula.eval, hlogatom]
    rw [Finset.sum_map_toList]
  simp only [displayedTaylorTermFormula, PacketFormula.eval, PacketFormula.neg,
    hfactor, hbackground, hrate, neg_one_mul]
  rfl

private theorem displayedTaylorFactorFormula_regular (C : PacketCore Tag F n b)
    (sign : Bool) (band : Fin m) (factors : List (Fin m × Space band.val))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (displayedTaylorFactorFormula C sign band factors).RegularAt v x := by
  induction factors with
  | nil => simp [displayedTaylorFactorFormula, PacketFormula.RegularAt]
  | cons f factors ih =>
    change (PacketFormula.mul (.atom (.backgroundRaw f.1 sign
      ⟨band.castSucc, f.2⟩)) (displayedTaylorFactorFormula C sign band factors)).RegularAt v x
    simp only [PacketFormula.RegularAt]
    exact ⟨trivial, ih⟩

private theorem displayedTaylorBackgroundFormula_regular (C : PacketCore Tag F n b)
    (sign : Bool) (band : Fin m) (τ : TaylorTerm m band.val)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (displayedTaylorBackgroundFormula C sign band τ).RegularAt v x := by
  rw [displayedTaylorBackgroundFormula, displayedFormulaRegularSum C]
  intro f hf
  rw [List.mem_ofFn] at hf
  obtain ⟨l, rfl⟩ := hf
  simp [PacketFormula.RegularAt]

private theorem displayedTaylorRateFormula_regular (C : PacketCore Tag F n b)
    (sign : Bool) (band : Fin m) (τ : TaylorTerm m band.val)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (displayedTaylorRateFormula C sign band τ).RegularAt v x := by
  rw [displayedTaylorRateFormula, displayedFormulaRegularSum C]
  intro f hf
  rw [List.mem_map] at hf
  obtain ⟨l, _, rfl⟩ := hf
  simp [PacketFormula.RegularAt]

private theorem displayedTaylorTermFormula_regular (C : PacketCore Tag F n b)
    (sign : Bool) (band : Fin m) (τ : TaylorTerm m band.val)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (displayedTaylorTermFormula C sign band τ).RegularAt v x := by
  simp only [displayedTaylorTermFormula, PacketFormula.RegularAt, PacketFormula.neg]
  exact ⟨⟨⟨trivial,
    displayedTaylorFactorFormula_regular C sign band τ.factors v x⟩,
    displayedTaylorBackgroundFormula_regular C sign band τ v x⟩,
    ⟨trivial, displayedTaylorRateFormula_regular C sign band τ v x⟩⟩

private theorem displayedTaylorFormula_local
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms : List (TaylorTerm m band.val)} :
    LocalPacketFormula C (taylorLifted C sign band terms)
      (displayedTaylorFormula C sign band terms) := by
  classical
  unfold taylorLifted
  constructor
  intro R x hx
  change x ∈ R.domain at hx
  refine ⟨R.domain, taylorRoomAtomValue R, R.domain_open, hx, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact hy
  · intro a ha
    obtain ⟨r, htag, hdom⟩ := displayedTaylorFormula_atom_representative R a ha
    refine ⟨r, htag, hdom, ?_⟩
    intro y hy
    exact taylorRoomAtomValue_eq R a r htag hdom hy
  · intro y hy
    change (PacketFormula.sum (terms.map (displayedTaylorTermFormula C sign band))).RegularAt
      (taylorRoomAtomValue R) y
    rw [displayedFormulaRegularSum C]
    intro f hf
    rw [List.mem_map] at hf
    obtain ⟨τ, hτ, rfl⟩ := hf
    exact displayedTaylorTermFormula_regular C sign band τ (taylorRoomAtomValue R) y
  · intro y hy
    change R.value y = (displayedTaylorFormula C sign band terms).eval
      (taylorRoomAtomValue R) y
    symm
    simp only [displayedTaylorFormula, displayedFormulaEvalSum C,
      List.map_map, Function.comp_def]
    rw [← List.attach_map_val (l := terms)
      (f := fun τ => (displayedTaylorTermFormula C sign band τ).eval
        (taylorRoomAtomValue R) y)]
    unfold TaylorRoom.value
    apply congrArg List.sum
    apply List.map_congr_left
    intro τ _
    exact displayedTaylorTermFormula_eval R τ.1 τ.2 y hy

/- Proof sketch. Under `⟨p, 0⟩` with `0 < p` the level of `α` is positive, and by `hm` it
is not terminal, so `displayedSpec` is `tail` or `offPath` (`displayedRaw_of_tail`,
`displayedRaw_of_offPath`). A path label is a band monomial: `exp(-∑ γ_i exp(log Z_i))`,
local formula `bandMonomial_local_formula` (atoms `logarithm sign band i`, tag the room's
lift). An off-path label is `taylorLifted C sign band terms`, whose representative is a
`TaylorRoom` (`TaylorRaws.lean`): a current room and one background-raw representative per
factor, all with the room's lift; its value `TaylorRoom.value` is the finite sum over
`terms` of `coeff * ∏ factors * exp(∑ background) * exp(-∑ rate * exp(log))`, i.e. the
evaluation of the formula built from `constant`, `atom (backgroundRaw …)`,
`atom (background …)`, `atom (logarithm …)`, `mul`, `add` and `exp` (induction on the
list of terms), with the room's representatives as atom representatives on
`TaylorRoom.domain`. -/
/-- Every non-terminal raw of the displayed core under the zero prefix of a positive band
is a local formula in the atoms of `C`. Source: 04-calculus.tex:315–354. -/
theorem displayedRaw_formula_under (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (p : Fin m) (hp : 0 < p.val) (sign : Bool) (α : PacketLabel m)
    (hα : UnderPrefix p 0 α) (hm : α.1.val ≠ m) :
    ∃ f : PacketFormula C,
      LocalPacketFormula C ((displayedCore F C γ scaleCoeff scaleRep).raw sign α) f := by
  have h0 : α.1.val ≠ 0 := by
    obtain ⟨hlevel, _⟩ := hα
    exact Nat.ne_of_gt (lt_of_lt_of_le hp hlevel)
  by_cases hagree : labelAgrees γ α
  · have hraw : (displayedCore F C γ scaleCoeff scaleRep).raw sign α =
        bandMonomial C sign (labelBand α hm) (tailExponent γ (labelBand α hm)) :=
      displayedRaw_of_tail F C γ scaleCoeff scaleRep sign α h0 hm hagree
    rw [hraw]
    refine ⟨PacketFormula.normalization sign (labelBand α hm)
      (fun i => -tailExponent γ (labelBand α hm) i), ?_⟩
    exact ⟨bandMonomial_local_formula C sign (labelBand α hm)
      (tailExponent γ (labelBand α hm))⟩
  · have hraw : (displayedCore F C γ scaleCoeff scaleRep).raw sign α =
        taylorLifted C sign (labelBand α hm)
          (labelTerms C γ sign α.1.val (Nat.le_of_lt_succ α.1.isLt) α.2) :=
      displayedRaw_of_offPath F C γ scaleCoeff scaleRep sign α h0 hm hagree
    rw [hraw]
    exact ⟨displayedTaylorFormula C sign (labelBand α hm)
      (labelTerms C γ sign α.1.val (Nat.le_of_lt_succ α.1.isLt) α.2),
      displayedTaylorFormula_local⟩

end Hilbert16.OwningSymbols
