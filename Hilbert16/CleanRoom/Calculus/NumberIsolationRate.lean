import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.ChildIsolation.FiniteBudget
import Hilbert16.CleanRoom.Calculus.NumberEarlierTerms
import Hilbert16.CleanRoom.Calculus.NumberLaterTerms
/-!
# The isolation estimate on the new collars of a successor family, at a displayed precision

As `uniform_child_isolation_estimate`, with the precision displayed: for a gap `δ` of the tree children above `a`
below the cut of the transition and a precision `κ` at most `5/8` of the precisions of the common earlier upgrades,
the precision is `isolationRate a ε δ κ` with `ε` the angle of the successor family at the band. The auxiliary
lemmas are those of the source file.

On the band-`p` collars of a successor family at a request refining the common child request, the
isolation formula `exp (a exp (L_{p,p})) S^p − S^{p+1}_a` of every member is `O(exp (−c V_p))` with one
constant and one precision, on the working interval after one gated threshold: earlier children are
absorbed by the common collar choice, later children suppressed by their gaps, the transition tail by
the budget above `a`.
Source: 03-separation.tex:1065–1102,1336–1427.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Classical Set Filter Hilbert16.Blueprint Hilbert16.ChildIsolation Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem isolation_child_label_eq_castSucc {p : Fin m} {ell : Space m}
    (hp : p.val + 1 < m) (t : ℝ) :
    PacketLabel.child p (prefixCoefficients ell p) t =
      ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, Fin.snoc (prefixCoefficients ell p) t⟩ :=
  rfl

private theorem isolation_formula_atom_cases (sign : Bool) (p : Fin m) (ell : Space m)
    (a : ℝ) (atom : PacketAtom C) (ha : atom ∈ (childIsolationFormula C sign p ell a).atoms) :
    atom = PacketAtom.logarithm sign p p ∨
      atom = PacketAtom.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∨
      atom = PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a) := by
  simpa [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms,
    List.mem_append, List.mem_cons, List.mem_singleton] using ha

private noncomputable def isolationFormulaEvaluation {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (p : Fin m)
    (ell : Space m) (a : ℝ) {D : Set ℂ}
    (hDlog : D ⊆ (T.geometry.room sign p).domain)
    (hDprefix : D ⊆ E.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩)
    (hDchild : D ⊆ E.domain sign (PacketLabel.child p (prefixCoefficients ell p) a)) :
    FormulaEvaluation E (childIsolationFormula C sign p ell a) D := by
  have logSpec : ∀ z, z ∈ D → ∃ r : (C.logarithm sign p p).Representative,
      (C.logarithm sign p p).tag r = (E.logarithm sign p p).lift ∧
        T.input z ∈ (C.logarithm sign p p).domain r := by
    intro z hz
    obtain ⟨_W, r, _, hzW, htag, hlocal⟩ :=
      (E.logarithm sign p p).locally_represented z (hDlog hz)
    exact ⟨r, htag, (hlocal z ⟨hzW, hDlog hz⟩).1⟩
  have prefixSpec : ∀ z, z ∈ D →
      ∃ r : (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).Representative,
      (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).tag r =
          (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).lift ∧
        T.input z ∈ (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).domain r := by
    intro z hz
    obtain ⟨_W, r, _, hzW, htag, hlocal⟩ :=
      (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).locally_represented z
        (hDprefix hz)
    exact ⟨r, htag, (hlocal z ⟨hzW, hDprefix hz⟩).1⟩
  have childSpec : ∀ z, z ∈ D →
      ∃ r : (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).Representative,
      (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).tag r =
          (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).lift ∧
        T.input z ∈ (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).domain r := by
    intro z hz
    obtain ⟨_W, r, _, hzW, htag, hlocal⟩ :=
      (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).locally_represented z
        (hDchild hz)
    exact ⟨r, htag, (hlocal z ⟨hzW, hDchild hz⟩).1⟩
  let rLog : ∀ z, z ∈ D → (C.logarithm sign p p).Representative :=
    fun z hz => Classical.choose (logSpec z hz)
  let rPrefix : ∀ z, z ∈ D →
      (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).Representative :=
    fun z hz => Classical.choose (prefixSpec z hz)
  let rChild : ∀ z, z ∈ D →
      (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).Representative :=
    fun z hz => Classical.choose (childSpec z hz)
  have htagLog : ∀ z (hz : z ∈ D),
      (C.logarithm sign p p).tag (rLog z hz) = (E.logarithm sign p p).lift :=
    fun z hz => (Classical.choose_spec (logSpec z hz)).1
  have hmemLog : ∀ z (hz : z ∈ D),
      T.input z ∈ (C.logarithm sign p p).domain (rLog z hz) :=
    fun z hz => (Classical.choose_spec (logSpec z hz)).2
  have htagPrefix : ∀ z (hz : z ∈ D),
      (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).tag (rPrefix z hz) =
        (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).lift :=
    fun z hz => (Classical.choose_spec (prefixSpec z hz)).1
  have hmemPrefix : ∀ z (hz : z ∈ D),
      T.input z ∈ (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).domain
        (rPrefix z hz) :=
    fun z hz => (Classical.choose_spec (prefixSpec z hz)).2
  have htagChild : ∀ z (hz : z ∈ D),
      (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).tag (rChild z hz) =
        (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).lift :=
    fun z hz => (Classical.choose_spec (childSpec z hz)).1
  have hmemChild : ∀ z (hz : z ∈ D),
      T.input z ∈ (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).domain
        (rChild z hz) :=
    fun z hz => (Classical.choose_spec (childSpec z hz)).2
  let v : ∀ z, z ∈ D → PacketAtom C → ComplexSpace (n + k) → ℂ := fun z hz atom =>
    match atom with
    | .logarithm s j l =>
        if s = sign ∧ j = p ∧ l = p then
          (C.logarithm sign p p).value (rLog z hz) else 0
    | .raw s label =>
        if s = sign ∧ label = ⟨p.castSucc, prefixCoefficients ell p⟩ then
          (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).value (rPrefix z hz)
        else if s = sign ∧ label = PacketLabel.child p (prefixCoefficients ell p) a then
          (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).value
            (rChild z hz)
        else 0
    | _ => 0
  refine {
    atom_domains := ?_
    jet := fun word z => if hz : z ∈ D then
      complexIndependentJet word
        ((childIsolationFormula C sign p ell a).eval (v z hz)) (T.input z) else 0
    local_formula := ?_ }
  · intro atom ha
    rcases isolation_formula_atom_cases sign p ell a atom ha with rfl | rfl | rfl
    · simpa [PacketAtom.domain] using hDlog
    · simpa [PacketAtom.domain] using hDprefix
    · simpa [PacketAtom.domain] using hDchild
  · intro z hz
    let rL := rLog z hz
    let rP := rPrefix z hz
    let rC := rChild z hz
    let W : Set (ComplexSpace (n + k)) :=
      (C.logarithm sign p p).domain rL ∩
        (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).domain rP ∩
          (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).domain rC
    refine ⟨W, v z hz, ?_, ?_, ?_, ?_, ?_⟩
    · exact IsOpen.inter (IsOpen.inter ((C.logarithm sign p p).domain_open rL)
        ((C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).domain_open rP))
        ((C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).domain_open rC)
    · exact ⟨⟨hmemLog z hz, hmemPrefix z hz⟩, hmemChild z hz⟩
    · intro atom ha
      rcases isolation_formula_atom_cases sign p ell a atom ha with rfl | rfl | rfl
      · refine ⟨rL, ?_, ?_, ?_⟩
        · simpa [PacketAtom.function, PacketAtom.evaluation] using htagLog z hz
        · intro _ hy
          exact hy.1.1
        · intro y _
          simp only [v, PacketAtom.function]
          rfl
      · refine ⟨rP, ?_, ?_, ?_⟩
        · simpa [PacketAtom.function, PacketAtom.evaluation] using htagPrefix z hz
        · intro _ hy
          exact hy.1.2
        · intro y _
          simp only [v, PacketAtom.function]
          rfl
      · refine ⟨rC, ?_, ?_, ?_⟩
        · simpa [PacketAtom.function, PacketAtom.evaluation] using htagChild z hz
        · intro _ hy
          exact hy.2
        · intro y _
          have hne : PacketLabel.child p (prefixCoefficients ell p) a ≠
              ⟨p.castSucc, prefixCoefficients ell p⟩ := by
            intro h
            have hval := congrArg (fun lab : PacketLabel m => lab.1.val) h
            simp [PacketLabel.child, Fin.val_castSucc] at hval
          simp only [v, PacketAtom.function, true_and, ite_true]
          rw [ite_eq_right hne]
    · intro x _
      simp [childIsolationFormula, PacketFormula.RegularAt, PacketFormula.sub,
        PacketFormula.neg]
    · intro word
      rw [dite_eq_left hz]

private def isolationTransitionTerm (sign : Bool) (p : Fin m) (α : Space p.val) (t : ℝ) :
    PacketFormula C :=
  .mul
    (.exp (.mul (.constant (-(t : ℂ))) (.exp (.atom (.logarithm sign p p)))))
    (.atom (.raw sign (PacketLabel.child p α t)))

private theorem isolationTransition_eq_term_sum (sign : Bool) (p : Fin m)
    (α : Space p.val) (terms : List ℝ) :
    PacketFormula.transition (C := C) sign p α terms =
      (PacketFormula.sub (PacketFormula.atom (PacketAtom.raw sign ⟨p.castSucc, α⟩))
        (PacketFormula.sum (terms.map (isolationTransitionTerm (C := C) sign p α))) :
          PacketFormula C) := by
  unfold PacketFormula.transition isolationTransitionTerm
  rfl

private theorem isolationSum_atoms_mem {fs : List (PacketFormula C)} {f : PacketFormula C}
    {atom : PacketAtom C} (hf : f ∈ fs) (ha : atom ∈ f.atoms) :
    atom ∈ (PacketFormula.sum fs).atoms := by
  induction fs with
  | nil => cases hf
  | cons g gs ih =>
    rcases List.mem_cons.mp hf with hfg | hgs
    · subst hfg
      simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms]
      exact List.mem_append_left _ ha
    · simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms]
      exact List.mem_append_right _ (ih hgs)

private theorem isolationTransitionTerm_log_mem (sign : Bool) (p : Fin m)
    (α : Space p.val) (t : ℝ) :
    PacketAtom.logarithm (C := C) sign p p ∈
      (isolationTransitionTerm (C := C) sign p α t).atoms := by
  simp [isolationTransitionTerm, PacketFormula.atoms, List.mem_cons]

private theorem isolationTransitionTerm_child_mem (sign : Bool) (p : Fin m)
    (α : Space p.val) (t : ℝ) :
    PacketAtom.raw sign (PacketLabel.child p α t) ∈
      (isolationTransitionTerm (C := C) sign p α t).atoms := by
  simp [isolationTransitionTerm, PacketFormula.atoms, List.mem_cons]

private theorem isolationTransition_of_term_mem (sign : Bool) (p : Fin m)
    (α : Space p.val) (terms : List ℝ) {t : ℝ} {atom : PacketAtom C}
    (ht : t ∈ terms) (ha : atom ∈ (isolationTransitionTerm (C := C) sign p α t).atoms) :
    atom ∈ (PacketFormula.transition (C := C) sign p α terms).atoms := by
  rw [isolationTransition_eq_term_sum]
  have hmap : isolationTransitionTerm (C := C) sign p α t ∈
      terms.map (isolationTransitionTerm (C := C) sign p α) := List.mem_map_of_mem ht
  have hsum := isolationSum_atoms_mem hmap ha
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  exact List.mem_append_right _ hsum

private theorem isolationTransition_prefix_mem_atoms (sign : Bool) (p : Fin m)
    (α : Space p.val) (terms : List ℝ) :
    PacketAtom.raw sign ⟨p.castSucc, α⟩ ∈
      (PacketFormula.transition (C := C) sign p α terms).atoms := by
  rw [isolationTransition_eq_term_sum]
  simp only [PacketFormula.sub, PacketFormula.neg]
  exact List.mem_append_left _ (by simp [PacketFormula.atoms])

private theorem isolationTransition_child_mem_atoms (sign : Bool) (p : Fin m)
    (α : Space p.val) (terms : List ℝ) {t : ℝ} (ht : t ∈ terms) :
    PacketAtom.raw sign (PacketLabel.child p α t) ∈
      (PacketFormula.transition (C := C) sign p α terms).atoms :=
  isolationTransition_of_term_mem sign p α terms ht
    (isolationTransitionTerm_child_mem sign p α t)

private theorem isolationEval_sum (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.eval]
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval,
      List.map_cons, List.sum_cons]
    rw [← PacketFormula.sum, ih]

private theorem isolationTransition_eval (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (p : Fin m) (α : Space p.val) (terms : List ℝ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign p α terms).eval v x =
      v (.raw sign ⟨p.castSucc, α⟩) x -
        (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * Complex.exp (v (.logarithm sign p p) x)) *
            v (.raw sign (PacketLabel.child p α t)) x).sum := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.eval, isolationEval_sum, List.map_map, Function.comp_def]
  ring

private theorem isolationTransition_jet_on_collar {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (i : ι) (sign : Bool) (p : Fin m) (α : Space p.val) (terms : List ℝ)
    {H : RateThreshold m}
    (U : FormulaEvaluation (E i)
      (PacketFormula.transition sign p α terms) ((A.test i).admittedRegion H sign p .collar))
    {z : ℂ} (hz : z ∈ (A.test i).admittedRegion H sign p .collar) :
    U.jet [] z =
      ((E i).raw sign ⟨p.castSucc, α⟩).jet [] z -
        (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) *
              (((A.test i).geometry.determination sign p).scale p z)) *
            ((E i).raw sign (PacketLabel.child p α t)).jet [] z).sum := by
  let T := A.test i
  let Ev := E i
  obtain ⟨v, hv, hatom⟩ := formulaEvaluation_empty_at_atoms U hz
  rw [hv, isolationTransition_eval v sign p α terms (T.input z)]
  have hprefix : v (PacketAtom.raw sign ⟨p.castSucc, α⟩) (T.input z) =
      (Ev.raw sign ⟨p.castSucc, α⟩).jet [] z := by
    rw [hatom _ (isolationTransition_prefix_mem_atoms sign p α terms)]
    simp [PacketAtom.evaluation]
    rfl
  rw [hprefix]
  refine congrArg (fun s => (Ev.raw sign ⟨p.castSucc, α⟩).jet [] z - s) ?_
  refine congrArg List.sum (List.map_congr_left ?_)
  intro t ht
  rw [hatom _ (isolationTransition_of_term_mem sign p α terms ht
      (isolationTransitionTerm_log_mem sign p α t)),
    hatom _ (isolationTransition_of_term_mem sign p α terms ht
      (isolationTransitionTerm_child_mem sign p α t))]
  simp only [PacketAtom.evaluation]
  rw [Ev.logarithm_identity sign p p z hz.1.1, ← BandDetermination.scale]

private theorem isolation_filter_ne_of_not_mem {a : ℝ} {l : List ℝ} (h : a ∉ l) :
    l.filter (· ≠ a) = l := by
  rw [List.filter_eq_self]
  intro t ht
  exact decide_eq_true (fun hta => h (hta ▸ ht))

private theorem isolation_list_mul_sum (c : ℂ) (xs : List ℂ) :
    c * xs.sum = (xs.map fun z => c * z).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih => simp only [List.sum_cons, List.map_cons, mul_add, ih]

private theorem isolation_scaled_child_factor {Z : ℂ} {a t : ℝ} :
    Complex.exp ((a : ℂ) * Z) * Complex.exp ((-(t : ℂ)) * Z) =
      Complex.exp (((a - t : ℝ) : ℂ) * Z) := by
  rw [← Complex.exp_add]
  congr 1
  have hsub : ((a - t : ℝ) : ℂ) = (a : ℂ) + -(t : ℂ) := by
    simp [sub_eq_add_neg]
  calc
    (a : ℂ) * Z + (-(t : ℂ)) * Z = ((a : ℂ) + -(t : ℂ)) * Z := by ring
    _ = ((a - t : ℝ) : ℂ) * Z := by rw [← hsub]

private theorem isolation_norm_list_sum (xs : List ℂ) :
    ‖xs.sum‖ ≤ (xs.map fun z => ‖z‖).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.sum_cons, List.map_cons, List.sum_cons]
    exact (norm_add_le z zs.sum).trans (add_le_add le_rfl ih)

private theorem isolation_list_mapped_sum_le {α : Type*} (l : List α) (f : α → ℝ) {M : ℝ}
    (h : ∀ t ∈ l, f t ≤ M) : (l.map f).sum ≤ (l.length : ℝ) * M := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    have ht : f t ≤ M := h t (by simp)
    have hts := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have hlen : ((t :: ts).length : ℝ) = (ts.length : ℝ) + 1 := by
      simp [List.length_cons, Nat.cast_add]
    calc
      ((t :: ts).map f).sum = f t + (ts.map f).sum := by simp
      _ ≤ M + (ts.length : ℝ) * M := add_le_add ht hts
      _ = ((t :: ts).length : ℝ) * M := by rw [hlen]; ring

private theorem isolation_absent_collar_norm {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (i : ι) (sign : Bool) (p : Fin m)
    (ell : Space m) (a budget K : ℝ) {H : RateThreshold m}
    (Tr : UniformTransition A E
      (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) H K)
    (S : FormulaEvaluation (E i) (childIsolationFormula C sign p ell a)
      ((A.test i).admittedRegion H sign p .collar))
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign p).collar)
    (hthin : (1 + (A.test i).geometry.error.value z.re) *
        (A.test i).path.rate p z.re *
        ((A.test i).geometry.room sign p).collarWidth z.re ≤
          (A.test i).geometry.epsilon p /
            (2 * (A.test i).path.rate p z.re))
    (hchild0 : ((E i).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z = 0)
    (hnot : a ∉ Tr.truncation.terms.toList) (hderiv : [] ∈ R.derivatives)
    (hready : (A.test i).InWindow H z.re) (hbudget : a ≤ budget) (hK : 0 ≤ K) :
    ‖S.jet [] z‖ ≤
      K * Real.exp (-(budget - a) *
          (Real.exp (-(A.test i).geometry.error.value z.re) *
            (A.test i).geometry.epsilon p / 2) * (A.test i).path.joinCost p z.re) +
        ((Tr.truncation.terms.toList.filter (· ≠ a)).map fun (t : ℝ) =>
          ‖Complex.exp (((a - t : ℝ) : ℂ) *
              ((A.test i).geometry.determination sign p).scale p z) *
            ((E i).raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖).sum := by
  let T := A.test i
  let Ev := E i
  let α := prefixCoefficients ell p
  let terms := Tr.truncation.terms.toList
  let scale := (T.geometry.determination sign p).scale p z
  let prefixJet := (Ev.raw sign ⟨p.castSucc, α⟩).jet [] z
  let rawJet : ℝ → ℂ := fun t => (Ev.raw sign (PacketLabel.child p α t)).jet [] z
  let U := formulaEvaluation_subset (Tr.evaluation i)
    (fun z (hz : z ∈ T.admittedRegion H sign p .collar) =>
      ⟨BandRoom.collar_subset_fringe (T.geometry.room sign p) hz.1, hz.2⟩)
  have htail : ‖U.jet [] z‖ ≤ K * Real.exp
      (-budget * ((T.geometry.determination sign p).scale p z).re) :=
    uniformTransition_collar_jet Tr i hderiv hz hready
  have hS0 : S.jet [] z = Complex.exp ((a : ℂ) * scale) * prefixJet := by
    rw [childIsolation_empty_scalar sign p ell a S ⟨hz, hready⟩, Ev.logarithm_identity sign p p z hz.1,
      hchild0, sub_zero]
    rfl
  have hU := isolationTransition_jet_on_collar i sign p α terms U ⟨hz, hready⟩
  have hfactor : Complex.exp ((a : ℂ) * scale) * prefixJet =
      Complex.exp ((a : ℂ) * scale) * U.jet [] z +
        (terms.map fun t => Complex.exp (((a - t : ℝ) : ℂ) * scale) * rawJet t).sum := by
    rw [hU]
    have hsum : Complex.exp ((a : ℂ) * scale) *
        (terms.map fun (t : ℝ) => Complex.exp ((-(t : ℂ)) * scale) * rawJet t).sum =
        (terms.map fun (t : ℝ) => Complex.exp (((a - t : ℝ) : ℂ) * scale) * rawJet t).sum := by
      rw [isolation_list_mul_sum]
      simp only [List.map_map, Function.comp_def]
      refine congrArg List.sum (List.map_congr_left ?_)
      intro t _
      rw [← mul_assoc, isolation_scaled_child_factor]
    have hrw : Complex.exp ((a : ℂ) * scale) *
        (prefixJet - (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * scale) * rawJet t).sum) =
        Complex.exp ((a : ℂ) * scale) * prefixJet -
          Complex.exp ((a : ℂ) * scale) *
            (terms.map fun (t : ℝ) =>
              Complex.exp ((-(t : ℂ)) * scale) * rawJet t).sum := by ring
    rw [hrw, hsum]
    ring
  have hsumEq : S.jet [] z = Complex.exp ((a : ℂ) * scale) * U.jet [] z +
      (terms.map fun t => Complex.exp (((a - t : ℝ) : ℂ) * scale) * rawJet t).sum := by
    rw [hS0]
    exact hfactor
  rw [hsumEq, isolation_filter_ne_of_not_mem hnot]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ?_ ?_
  · exact thin_collar_scaled_remainder_const T.geometry sign p z hz hthin budget a K
      hbudget hK (U.jet [] z) htail
  · have hnorm := isolation_norm_list_sum
      (terms.map fun t => Complex.exp (((a - t : ℝ) : ℂ) * scale) * rawJet t)
    simpa only [List.map_map, Function.comp_def] using hnorm

private theorem isolation_readyFilter_of_atTop {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {Q : ℝ → Prop} (hQ : ∀ᶠ u in atTop, Q u) :
    ∀ᶠ x in readyFilter A, (A.test x.1).path.start < x.2 → Q x.2 := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hm : 0 < m := by
      have h := (A.test i₀).path.smallest_last
      omega
    let last : Fin m := ⟨m - 1, by omega⟩
    have hlast : ∀ P : FreePath F, P.smallestNode = last := by
      intro P
      apply Fin.ext
      show P.smallestNode.val = m - 1
      have h := P.smallest_last
      omega
    obtain ⟨e, he_mem, he_eq⟩ := A.logarithm_comparisons last
    obtain ⟨T, hT⟩ := eventually_atTop.1 hQ
    let H : RateThreshold m := ⟨[(.logarithm last, Real.exp T)]⟩
    have hgate : familyGate A H := by
      intro e' he'
      change e' ∈ [(.logarithm last, Real.exp T)] at he'
      have heq : e' = (.logarithm last, Real.exp T) := List.mem_singleton.mp he'
      subst e'
      exact ⟨e, he_mem, he_eq.symm⟩
    refine readyFilter_mem_of A H hgate (clockFree_singleton trivial) ?_
    intro i u _ _ hready
    simp only [Set.mem_setOf_eq]
    intro hstart
    have hc : Real.exp T ≤ (A.test i).path.referenceLog last u := by
      have h := hready (.logarithm last, Real.exp T) (by simp [H])
      simpa [H, RateExpression.eval] using h
    have hlog : (A.test i).path.referenceLog last u = Real.exp u := by
      rw [← hlast (A.test i).path]
      exact (A.test i).path.smallest_log u hstart
    rw [hlog] at hc
    exact hT u (Real.exp_le_exp.mp hc)
  · exact Eventually.of_forall fun x => by
      exact absurd ⟨x.1⟩ hι

/-- The precision of the isolation estimate: the tail of the transition above `a` at the angle `ε`, the later children
at least `δ` above `a`, and the earlier children at `κ`. -/
def isolationRate (a ε δ κ : ℝ) : ℝ :=
  min ((childBudget a - a) * (Real.exp (-((1 : ℝ) / 100)) * ε / 2)) (min (ε * δ / 16) κ)

end Hilbert16.CleanRoom
