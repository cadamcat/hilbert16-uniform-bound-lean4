import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
/-!
# Two couplings of the same prefix on the real ray

At a real point both couplings are their first band pieces. On the real ray
the band determinations of two states of the same path agree, and the raw
atoms have the same lifts, so the two coupled values agree there, whatever
their seams.
Source: 03-separation.tex:104–112,1104–1111.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

private theorem samePacketPath_input_eq {R R' : PacketRequest m n k b}
    (T : PacketTest F n b R) (U : PacketTest F n b R')
    (h : SamePacketPath T U) : T.input = U.input := by
  rcases h with ⟨hfree, _, _, _, _, hordinary⟩
  funext z
  funext x
  refine Fin.addCases ?_ ?_ x
  · intro i
    simp only [PacketTest.input, Fin.append_left]
    exact congrFun (congrFun hordinary z) i
  · intro i
    simp only [PacketTest.input, Fin.append_right]
    exact congrArg Complex.exp (congrFun (congrFun hfree z) i)

private def packetFormulaHasNoDerivatives {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} :
    PacketFormula C → Prop
  | .constant _ => True
  | .coordinate _ => True
  | .atom _ => True
  | .add f g => packetFormulaHasNoDerivatives f ∧ packetFormulaHasNoDerivatives g
  | .mul f g => packetFormulaHasNoDerivatives f ∧ packetFormulaHasNoDerivatives g
  | .inv f => packetFormulaHasNoDerivatives f
  | .exp f => packetFormulaHasNoDerivatives f
  | .differentiate _ _ => False

private theorem packetFormula_eval_eq_at_of_atom_values {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (f : PacketFormula C) (v w : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) (hnd : packetFormulaHasNoDerivatives f)
    (hval : ∀ a ∈ f.atoms, v a x = w a x) : f.eval v x = f.eval w x := by
  induction f with
  | constant c => rfl
  | coordinate j => rfl
  | atom a =>
      simp only [PacketFormula.eval]
      exact hval a (by simp [PacketFormula.atoms])
  | add f g ihf ihg =>
      rcases hnd with ⟨hf, hg⟩
      have hleft : ∀ a ∈ f.atoms, v a x = w a x := by
        intro a ha
        exact hval a (by simp [PacketFormula.atoms, ha])
      have hright : ∀ a ∈ g.atoms, v a x = w a x := by
        intro a ha
        exact hval a (by simp [PacketFormula.atoms, ha])
      simp only [PacketFormula.eval]
      rw [ihf hf hleft, ihg hg hright]
  | mul f g ihf ihg =>
      rcases hnd with ⟨hf, hg⟩
      have hleft : ∀ a ∈ f.atoms, v a x = w a x := by
        intro a ha
        exact hval a (by simp [PacketFormula.atoms, ha])
      have hright : ∀ a ∈ g.atoms, v a x = w a x := by
        intro a ha
        exact hval a (by simp [PacketFormula.atoms, ha])
      simp only [PacketFormula.eval]
      rw [ihf hf hleft, ihg hg hright]
  | inv f ih =>
      have hsub : ∀ a ∈ f.atoms, v a x = w a x := by
        intro a ha
        exact hval a (by simp [PacketFormula.atoms, ha])
      simp only [PacketFormula.eval]
      rw [ih hnd hsub]
  | exp f ih =>
      have hsub : ∀ a ∈ f.atoms, v a x = w a x := by
        intro a ha
        exact hval a (by simp [PacketFormula.atoms, ha])
      simp only [PacketFormula.eval]
      rw [ih hnd hsub]
  | differentiate slot f ih => exact False.elim hnd

private theorem formulaEvaluation_zero_jet_eq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    {f : PacketFormula C} {X Y : Set ℂ}
    (A : FormulaEvaluation E f X) (B : FormulaEvaluation E' f Y)
    {z : ℂ} (hzX : z ∈ X) (hzY : z ∈ Y)
    (hinput : T.input z = U.input z)
    (hlift : ∀ a ∈ f.atoms, (a.evaluation E).lift = (a.evaluation E').lift)
    (hnd : packetFormulaHasNoDerivatives f) : A.jet [] z = B.jet [] z := by
  obtain ⟨W, v, _, hxW, hrepresentatives, _, hjet⟩ := A.local_formula z hzX
  obtain ⟨W', w, _, hxW', hrepresentatives', _, hjet'⟩ := B.local_formula z hzY
  have hvalues : ∀ a ∈ f.atoms, v a (T.input z) = w a (T.input z) := by
    intro a ha
    obtain ⟨r, htag, hdomain, heq⟩ := hrepresentatives a ha
    obtain ⟨s, htag', hdomain', heq'⟩ := hrepresentatives' a ha
    have htagEq : a.function.tag r = a.function.tag s := by
      calc
        a.function.tag r = (a.evaluation E).lift := htag
        _ = (a.evaluation E').lift := hlift a ha
        _ = a.function.tag s := htag'.symm
    have hxW'common : T.input z ∈ W' := by rw [hinput]; exact hxW'
    calc
      v a (T.input z) = a.function.value r (T.input z) := heq hxW
      _ = a.function.value s (T.input z) :=
        a.function.overlap r s htagEq ⟨hdomain hxW, hdomain' hxW'common⟩
      _ = w a (T.input z) := (heq' hxW'common).symm
  have hjetA : A.jet [] z = f.eval v (T.input z) := by
    simpa only [complexIndependentJet] using hjet []
  have hjetB : B.jet [] z = f.eval w (U.input z) := by
    simpa only [complexIndependentJet] using hjet' []
  rw [hjetA, hjetB, ← hinput]
  exact packetFormula_eval_eq_at_of_atom_values f v w (T.input z) hnd hvalues

private theorem packetFormula_sum_hasNoDerivatives {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (fs : List (PacketFormula C))
    (hfs : ∀ f ∈ fs, packetFormulaHasNoDerivatives f) :
    packetFormulaHasNoDerivatives (PacketFormula.sum fs) := by
  induction fs with
  | nil => simp [PacketFormula.sum, packetFormulaHasNoDerivatives]
  | cons f fs ih =>
      have hf : packetFormulaHasNoDerivatives f := hfs f (by simp)
      have htail : ∀ g ∈ fs, packetFormulaHasNoDerivatives g := by
        intro g hg
        exact hfs g (by simp [hg])
      simpa [PacketFormula.sum, packetFormulaHasNoDerivatives] using
        And.intro hf (ih htail)

private theorem packetFormula_sum_atoms_mem {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (fs : List (PacketFormula C)) {a : PacketAtom C}
    (ha : a ∈ (PacketFormula.sum fs).atoms) : ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms] at ha
  | cons f fs ih =>
      simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms,
        List.mem_append] at ha
      rcases ha with ha | ha
      · exact ⟨f, by simp, ha⟩
      · rcases ih ha with ⟨g, hg, hga⟩
        exact ⟨g, by simp [hg], hga⟩

private theorem packetFormula_normalization_atom_mem {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (ν : Space m) {a : PacketAtom C}
    (ha : a ∈ (PacketFormula.normalization sign j ν).atoms) :
    ∃ i, a = .logarithm sign j i := by
  change a ∈ (PacketFormula.sum (List.ofFn (fun i : Fin m =>
    PacketFormula.mul (.constant (ν i : ℂ))
      (.exp (.atom (.logarithm sign j i)))))).atoms at ha
  obtain ⟨f, hf, hfa⟩ := packetFormula_sum_atoms_mem _ ha
  rcases List.mem_ofFn.mp hf with ⟨i, hi⟩
  rw [← hi] at hfa
  have hEq : a = .logarithm sign j i := by
    simpa [PacketFormula.atoms] using hfa
  exact ⟨i, hEq⟩

private theorem packetFormula_normalization_hasNoDerivatives {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (ν : Space m) :
    packetFormulaHasNoDerivatives (PacketFormula.normalization (C := C) sign j ν) := by
  simp only [PacketFormula.normalization, packetFormulaHasNoDerivatives]
  apply packetFormula_sum_hasNoDerivatives
  intro f hf
  rcases List.mem_ofFn.mp hf with ⟨i, rfl⟩
  simp [packetFormulaHasNoDerivatives]

private theorem coupledFormula_hasNoDerivatives {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (j p : Fin m) (ell : Space m) :
    packetFormulaHasNoDerivatives (coupledFormula (C := C) sign j p ell) := by
  unfold coupledFormula
  change True ∧ packetFormulaHasNoDerivatives
    (PacketFormula.normalization (C := C) sign j
      (fun i => if j ≤ i ∧ i < p then ell i else 0))
  exact ⟨trivial, packetFormula_normalization_hasNoDerivatives sign j _⟩

private theorem coupledFormula_atom_shape {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (j p : Fin m) (ell : Space m) {a : PacketAtom C}
    (ha : a ∈ (coupledFormula sign j p ell).atoms) :
    a = .raw sign ⟨j.castSucc, prefixCoefficients ell j⟩ ∨
      ∃ i, a = .logarithm sign j i := by
  simp only [coupledFormula, PacketFormula.atoms, PacketFormula.normalization,
    List.mem_append, List.mem_singleton] at ha
  rcases ha with hraw | hlog
  · exact Or.inl hraw
  · exact Or.inr (packetFormula_normalization_atom_mem sign j _ hlog)

private theorem coupledFormula_atom_lifts_eq {p : Fin m} {ell : Space m}
    (G next : SelectedCoupledPrefix V p ell)
    (hlifts : (next.evaluation ()).lift = (G.evaluation ()).lift)
    (sign : Bool) :
    ∀ a ∈ (coupledFormula sign C.firstBand p ell).atoms,
      (a.evaluation (G.evaluation ())).lift = (a.evaluation (next.evaluation ())).lift := by
  intro a ha
  rcases coupledFormula_atom_shape sign C.firstBand p ell ha with hraw | ⟨i, hlog⟩
  · subst a
    change ((G.evaluation ()).raw sign
      ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩).lift =
        ((next.evaluation ()).raw sign
          ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩).lift
    calc
      _ = (G.evaluation ()).lift sign C.firstBand :=
        (G.evaluation ()).raw_lift sign C.firstBand (prefixCoefficients ell C.firstBand)
      _ = (next.evaluation ()).lift sign C.firstBand :=
        (congrFun (congrFun hlifts sign) C.firstBand).symm
      _ = _ := ((next.evaluation ()).raw_lift sign C.firstBand
        (prefixCoefficients ell C.firstBand)).symm
  · subst a
    change ((G.evaluation ()).logarithm sign C.firstBand i).lift =
      ((next.evaluation ()).logarithm sign C.firstBand i).lift
    calc
      _ = (G.evaluation ()).lift sign C.firstBand :=
        (G.evaluation ()).logarithm_lift sign C.firstBand i
      _ = (next.evaluation ()).lift sign C.firstBand :=
        (congrFun (congrFun hlifts sign) C.firstBand).symm
      _ = _ := ((next.evaluation ()).logarithm_lift sign C.firstBand i).symm

/-- A real point of the first-band room in the window is admitted, below the top of the
first-band collar. -/
private theorem firstBand_real_admitted {R' : PacketRequest m n k b} (T : PacketTest F n b R')
    (H : RateThreshold m) (sign : Bool) {u : ℝ}
    (hroom : (u : ℂ) ∈ (T.geometry.room sign C.firstBand).domain)
    (hwin : T.InWindow H (u : ℂ).re) :
    (u : ℂ) ∈ T.admittedRegion H sign C.firstBand .band ∧
      signedHeight sign (u : ℂ) < (T.geometry.room sign C.firstBand).good (u : ℂ).re +
        (T.geometry.room sign C.firstBand).collarWidth (u : ℂ).re := by
  have hstart := hroom.1
  have hsh : signedHeight sign (u : ℂ) = 0 := by simp [signedHeight]
  have ho := (T.geometry.room sign C.firstBand).ordered (u : ℂ).re hstart
  have hsmall := (T.geometry.room sign C.firstBand).collar_small (u : ℂ).re hstart
  have hc := (T.geometry.room sign C.firstBand).collar_positive (u : ℂ).re hstart
  have hs := (T.geometry.room sign C.firstBand).side_positive (u : ℂ).re hstart
  exact ⟨⟨⟨hroom, hsh.le.trans (by linarith [ho.2.1, hsmall.1])⟩, hwin⟩,
    lt_of_eq_of_lt hsh (by linarith [hsmall.1])⟩

theorem coupled_real_value_eq {p : Fin m} {ell : Space m}
    (G next : SelectedCoupledPrefix V p ell)
    (hpath : SamePacketPath G.test next.test)
    (hlifts : (next.evaluation ()).lift = (G.evaluation ()).lift) :
    ∀ sign (u : ℝ), (u : ℂ) ∈ coupledDomain G.test.geometry sign p →
      (u : ℂ) ∈ coupledDomain next.test.geometry sign p →
      G.test.InWindow G.coupled.bounds.threshold u →
      next.test.InWindow next.coupled.bounds.threshold u →
      (next.coupled.packet () sign).value u = (G.coupled.packet () sign).value u := by
  intro sign u hG hnext hwinG hwinNext
  have hstartG : G.test.geometry.commonStart < u := by
    rcases hG with ⟨j, _, hroom, _⟩
    have hroomStart : (G.test.geometry.room sign j).start < u := by
      simpa using hroom.1
    simpa only [G.test.geometry.common_start] using hroomStart
  have hstartNext : next.test.geometry.commonStart < u := by
    rcases hnext with ⟨j, _, hroom, _⟩
    have hroomStart : (next.test.geometry.room sign j).start < u := by
      simpa using hroom.1
    simpa only [next.test.geometry.common_start] using hroomStart
  have hpfirst : C.firstBand ≤ p := by
    change C.firstBand.val ≤ p.val
    rw [C.firstBand_zero]
    exact Nat.zero_le _
  have hfirstStartG : (G.test.geometry.room sign C.firstBand).start < u := by
    rw [G.test.geometry.common_start]
    exact hstartG
  have hfirstStartNext : (next.test.geometry.room sign C.firstBand).start < u := by
    rw [next.test.geometry.common_start]
    exact hstartNext
  have hroomG := G.test.geometry.root_ray C.firstBand C.firstBand_zero sign u hfirstStartG
  have hroomNext := next.test.geometry.root_ray C.firstBand C.firstBand_zero sign u hfirstStartNext
  have hpositiveG : 0 < (G.test.geometry.room sign C.firstBand).good u -
      (G.test.geometry.room sign C.firstBand).collarWidth u := by
    rcases (G.test.geometry.room sign C.firstBand).collar_small u hfirstStartG with
      ⟨hgood, hwidth⟩
    nlinarith
  have hpositiveNext : 0 < (next.test.geometry.room sign C.firstBand).good u -
      (next.test.geometry.room sign C.firstBand).collarWidth u := by
    rcases (next.test.geometry.room sign C.firstBand).collar_small u hfirstStartNext with
      ⟨hgood, hwidth⟩
    nlinarith
  have hinteriorG : (u : ℂ) ∈ coupledInterior G.test.geometry sign C.firstBand p := by
    simp only [coupledInterior, Set.mem_setOf_eq]
    refine ⟨hroomG, ?_⟩
    constructor
    · intro h
      rw [C.firstBand_zero] at h
      omega
    · intro _
      simpa [signedHeight] using hpositiveG
  have hinteriorNext : (u : ℂ) ∈ coupledInterior next.test.geometry sign C.firstBand p := by
    simp only [coupledInterior, Set.mem_setOf_eq]
    refine ⟨hroomNext, ?_⟩
    constructor
    · intro h
      rw [C.firstBand_zero] at h
      omega
    · intro _
      simpa [signedHeight] using hpositiveNext
  have hinputs : G.test.input u = next.test.input u :=
    congrFun (samePacketPath_input_eq G.test next.test hpath) u
  obtain ⟨hadmG, htopG⟩ :=
    firstBand_real_admitted G.test G.coupled.bounds.threshold sign hroomG hwinG
  obtain ⟨hadmN, htopN⟩ :=
    firstBand_real_admitted next.test next.coupled.bounds.threshold sign hroomNext hwinNext
  have hpiece := formulaEvaluation_zero_jet_eq
    ((G.coupled.packet () sign).piece C.firstBand hpfirst)
    ((next.coupled.packet () sign).piece C.firstBand hpfirst)
    ⟨hroomG, (G.coupled.packet () sign).piece_domain C.firstBand hpfirst u hadmG (fun _ => htopG)⟩
    ⟨hroomNext, (next.coupled.packet () sign).piece_domain C.firstBand hpfirst u hadmN
      (fun _ => htopN)⟩
    hinputs
    (coupledFormula_atom_lifts_eq G next hlifts sign)
    (coupledFormula_hasNoDerivatives sign C.firstBand p ell)
  calc
    (next.coupled.packet () sign).value u =
        ((next.coupled.packet () sign).piece C.firstBand hpfirst).jet [] u :=
      (next.coupled.packet () sign).interior_identity C.firstBand hpfirst u hinteriorNext hnext
        hwinNext
    _ = ((G.coupled.packet () sign).piece C.firstBand hpfirst).jet [] u := hpiece.symm
    _ = (G.coupled.packet () sign).value u :=
      (G.coupled.packet () sign).interior_identity C.firstBand hpfirst u hinteriorG hG hwinG
        |>.symm

end Hilbert16.Separation
