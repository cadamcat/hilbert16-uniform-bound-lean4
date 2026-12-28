import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChildIsolation.FiniteBudget
import Hilbert16.CleanRoom.Calculus.NumberEarlierTerms
import Hilbert16.CleanRoom.Calculus.NumberLaterTerms
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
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

private theorem isolation_eventually_readyFilter {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : RateThreshold m) (hgate : familyGate A H)
    (hwithin : ClockWithin A H) :
    ∀ᶠ x in readyFilter A, H.Ready (A.test x.1).path x.2 :=
  readyFilter_ready A H hgate hwithin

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

/-- The isolation estimate on the new collars of a successor family with one constant and the precision
`isolationRate a ε δ κ`, along `readyFilter`. Source: 03-separation.tex:1065–1102,1336–1427. -/
theorem uniform_child_isolation_estimate_at {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (a : ℝ) (hp : p.val + 1 < m)
    (U : UniformEarlierUpgrades P a) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    (hrefines : (childRequestAt C P.request p ell a ε hε).Refines R'')
    {shift : ℝ} (hshift : 0 ≤ shift)
    (hrel : P.source.Successor shift S') (hexpr : ExpressionsKept P.source.family S'.family)
    (δ : ℝ) (hδ : 0 < δ)
    (hδtree : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a < t →
      t < max 0 (childBudget a) + 1 → a + δ ≤ t)
    (κ : ℝ) (hκ : 0 < κ)
    (hκU : ∀ c (hc : c ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U c hc).precision) :
    ∃ (evaluation : ∀ q sign, FormulaEvaluation (S'.evaluation q)
        (childIsolationFormula C sign p ell a) ((S'.family.test q).admittedRegion S'.bounds.threshold sign p .collar))
      (K c : ℝ), 0 < K ∧ 0 < c ∧ c = isolationRate a (S'.geometry.epsilon p) δ κ ∧ ∃ c' : ℝ,
      ∀ᶠ x in readyFilter S'.family, (S'.family.test x.1).path.anchor + c' ≤ x.2 →
        S'.bounds.threshold.Ready (S'.family.test x.1).path x.2 →
        (S'.family.test x.1).workingAnchor - R''.backstep ≤ x.2 → ∀ sign (z : ℂ),
        z ∈ ((S'.family.test x.1).geometry.room sign p).collar → z.re = x.2 →
          ‖(evaluation x.1 sign).jet [] z‖ ≤
            K * Real.exp (-c * (S'.family.test x.1).path.joinCost p x.2) := by
  have hzeroParent : [] ∈ P.request.derivatives := P.coupling.control.zeroth
  have hzeroChild : [] ∈ (childRequestAt C P.request p ell a ε hε).derivatives := by
    simpa [childRequestAt] using hzeroParent
  have hRefines := hrefines
  rcases hrefines with
    ⟨hlabels, _, hderivatives, _, _, _, htransitions, _, _, _, _, _, _⟩
  have hzeroth : [] ∈ R''.derivatives := hderivatives hzeroChild
  let α := prefixCoefficients ell p
  let budget : ℝ := childBudget a
  let next : Fin m := ⟨p.val + 1, hp⟩
  have hspec : ∀ sign,
      (⟨sign, p, α, budget⟩ : TransitionRequest m) ∈ R''.transitions := by
    intro sign
    apply htransitions
    have hmem : (⟨sign, p, α, budget⟩ : TransitionRequest m) ∈
        (childRequestAt C P.request p ell a ε hε).transitions := by
      dsimp [childRequestAt, budget, α]
      cases sign <;> simp
    exact hmem
  have hselectedLabel : ∀ sign,
      (sign, PacketLabel.child p α a) ∈ R''.labels := by
    intro sign
    apply hlabels
    have hmem : (sign, PacketLabel.child p α a) ∈
        (childRequestAt C P.request p ell a ε hε).labels := by
      dsimp [childRequestAt, α]
      cases sign <;> simp
    exact hmem
  have hlmem : ∀ (sign : Bool) (t : ℝ),
      t ∈ C.tree.children sign p α → a < t →
      t < max 0 budget + 1 →
      (sign, PacketLabel.child p α t) ∈ laterChildLabels C p ell a sign := by
    intro sign t hchild hat hcut
    refine Finset.mem_image.mpr ⟨t, ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, hat⟩
    exact (Set.Finite.mem_toFinset (C.tree.children_left_finite sign p α
      (max 0 budget + 1))).mpr ⟨hchild, Set.mem_Iic.mpr hcut.le⟩
  have hrequestLaterLabel : ∀ (sign : Bool) (t : ℝ),
      t ∈ C.tree.children sign p α → a < t → t < max 0 budget + 1 →
      (sign, PacketLabel.child p α t) ∈ R''.labels := by
    intro sign t hchild hat hcut
    apply hlabels
    have hmem : (sign, PacketLabel.child p α t) ∈
        (childRequestAt C P.request p ell a ε hε).labels := by
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ?_)))
      cases sign with
      | true => exact Finset.mem_union.mpr (Or.inl (hlmem true t hchild hat hcut))
      | false => exact Finset.mem_union.mpr (Or.inr (hlmem false t hchild hat hcut))
    exact hmem
  let Bnd := S'.bounds
  let Tr : ∀ sign, UniformTransition S'.family S'.evaluation
      (⟨sign, p, α, budget⟩ : TransitionRequest m) Bnd.threshold Bnd.constant :=
    fun sign => Bnd.transition (⟨sign, p, α, budget⟩ : TransitionRequest m) (hspec sign)
  have hDprefix : ∀ sign q,
      ((S'.family.test q).admittedRegion S'.bounds.threshold sign p .collar) ⊆
        (S'.evaluation q).domain sign ⟨p.castSucc, α⟩ := by
    intro sign q z hz
    have hatom : PacketAtom.raw sign ⟨p.castSucc, α⟩ ∈
        (PacketFormula.transition (C := C) sign p α
          (Tr sign).truncation.terms.toList).atoms :=
      isolationTransition_prefix_mem_atoms sign p α (Tr sign).truncation.terms.toList
    have hzF := BandRoom.collar_subset_fringe ((S'.family.test q).geometry.room sign p) hz.1
    have hmem := ((Tr sign).evaluation q).atom_domains _ hatom ⟨hzF, hz.2⟩
    simpa [PacketAtom.domain] using hmem
  have hDchild : ∀ sign q,
      ((S'.family.test q).admittedRegion S'.bounds.threshold sign p .collar) ⊆
        (S'.evaluation q).domain sign (PacketLabel.child p α a) := by
    intro sign q z hz
    have hin := collar_inward_next (S'.family.test q).geometry hp hz.1
    have hchildEq : PacketLabel.child p α a = ⟨next.castSucc, Fin.snoc α a⟩ := by
      simpa [α, next] using isolation_child_label_eq_castSucc hp a
    have hsel := hselectedLabel sign
    dsimp [α] at hsel
    rw [isolation_child_label_eq_castSucc hp a] at hsel
    rw [hchildEq]
    exact (Bnd.coverage q z hz.2).1 sign _
      (Or.inl ⟨next, _, rfl, hsel, hin.1, hin.2.2.le⟩)
  let isoEval : ∀ q sign, FormulaEvaluation (S'.evaluation q)
      (childIsolationFormula C sign p ell a)
      (((S'.family.test q).admittedRegion S'.bounds.threshold sign p .collar)) := fun q sign =>
    isolationFormulaEvaluation (S'.evaluation q) sign p ell a
      (fun z hz => hz.1.1) (hDprefix sign q) (hDchild sign q)
  let εlow : ℝ := S'.geometry.epsilon p
  have hεlow : 0 < εlow := S'.geometry.epsilon_positive p
  have hεfixed : ∀ q, εlow ≤ (S'.family.test q).geometry.epsilon p := by
    intro q
    change S'.geometry.epsilon p ≤ (S'.family.test q).geometry.epsilon p
    rw [S'.geometry.epsilon_fixed q p]
  -- the common bounds are read where they are ready: the ready filter restricted to those points
  obtain ⟨KLater, hKLater, hLater₀⟩ :=
    uniform_later_child_terms_decay_at S'.bounds
      (lf := readyFilter S'.family ⊓
        𝓟 {x | S'.bounds.threshold.Ready (S'.family.test x.1).path x.2}) inf_le_left
      (mem_inf_of_right (mem_principal_self _)) (ell := ell) hp a hzeroth hεlow hεfixed δ hδ
  have hLater := Filter.eventually_inf_principal.mp hLater₀
  let cLater : ℝ := εlow * δ / 16
  have hcLater : 0 < cLater := div_pos (mul_pos hεlow hδ) (by norm_num)
  obtain ⟨KEarlier, hKEarlier, cpos, hEarlier⟩ :=
    uniform_earlier_child_terms_decay_at P a hp U ε hε hsmall S' hRefines hshift hrel hexpr κ hκ hκU
  let cEarlier : ℝ := κ
  have hcEarlier : 0 < cEarlier := hκ
  let cTail : Bool → ℝ := fun sign =>
    (budget - a) * (Real.exp (-((1 : ℝ) / 100)) * εlow / 2)
  let cChild : ℝ := min cLater cEarlier
  let precision : ℝ := min (min (cTail true) (cTail false)) cChild
  let Kchild : ℝ := max KLater KEarlier
  let N : Bool → ℕ := fun sign => (Tr sign).truncation.terms.card
  let maxN : ℝ := max (N true : ℝ) (N false : ℝ)
  let constant : ℝ := Bnd.constant + maxN * Kchild
  have hbudget_gt : a < budget := by
    dsimp [budget, childBudget]
    exact lt_of_le_of_lt (le_max_left a 0) (lt_add_one _)
  have hcTail : ∀ sign, 0 < cTail sign := by
    intro sign
    exact mul_pos (sub_pos.mpr hbudget_gt)
      (div_pos (mul_pos (Real.exp_pos _) (S'.geometry.epsilon_positive p)) (by norm_num))
  have hprecPos : 0 < precision :=
    lt_min (lt_min (hcTail true) (hcTail false)) (lt_min hcLater hcEarlier)
  have hKchild0 : 0 ≤ Kchild := le_trans hKLater.le (le_max_left _ _)
  have hconstPos : 0 < constant := by
    have hnn : 0 ≤ maxN * Kchild :=
      mul_nonneg (le_trans (Nat.cast_nonneg _) (le_max_left _ _)) hKchild0
    exact add_pos_of_pos_of_nonneg Bnd.constant_positive hnn
  have herrAtTop : ∀ᶠ u in atTop, S'.family.geometry_error.value u ≤ (1 : ℝ) / 100 := by
    have hlt : ∀ᶠ u in atTop, S'.family.geometry_error.value u < (1 : ℝ) / 100 :=
      (tendsto_order.mp S'.family.geometry_error.tends_zero).2 _
        (by norm_num : (0 : ℝ) < 1 / 100)
    exact hlt.mono fun _ hu => hu.le
  have herrEvent := isolation_readyFilter_of_atTop S'.family herrAtTop
  have hprecEq : precision = isolationRate a εlow δ κ := by
    change min (min ((budget - a) * (Real.exp (-((1 : ℝ) / 100)) * εlow / 2))
      ((budget - a) * (Real.exp (-((1 : ℝ) / 100)) * εlow / 2))) (min (εlow * δ / 16) κ) = _
    rw [min_self]
    try rfl
  refine ⟨isoEval, constant, precision, hconstPos, hprecPos, hprecEq, cpos, ?_⟩
  filter_upwards [hLater, hEarlier, herrEvent] with x huLater₀ huEarlier₀ huErr
  intro hpos huReady hwStart sign z hz hre
  have huLater := huLater₀ huReady
  have huEarlier := huEarlier₀ hpos
  let T := S'.family.test x.1
  let Ev := S'.evaluation x.1
  let G := T.geometry
  let Path := T.path
  have hstart : Path.start < z.re := by
    calc
      Path.start ≤ G.commonStart := G.path_start
      _ = (G.room sign p).start := (G.common_start sign p).symm
      _ < z.re := hz.1.1
  have hstartAtTime : Path.start < x.2 := by rw [← hre]; exact hstart
  have herror : G.error.value z.re ≤ 1 / 100 := by
    calc
      G.error.value z.re ≤ S'.family.geometry_error.value z.re :=
        S'.family.geometry_error_le_of_mem_room hz.1
      _ ≤ 1 / 100 := by
        rw [hre]
        exact huErr hstartAtTime
  have hrate : 0 < Path.rate p z.re := G.rates_positive sign p z.re hz.1.1
  have hwidth := G.collar_width_quarter sign p z.re hz.1.1
  have hthin := quarter_collar_is_thin (Path.rate p z.re) (G.epsilon p)
    ((G.room sign p).collarWidth z.re) (G.error.value z.re) hrate
    (G.epsilon_positive p).le (G.error.nonnegative z.re) herror hwidth
  have hreadyZ : Bnd.threshold.Ready Path z.re := by
    rw [hre]
    exact huReady
  have hw : T.InWindow Bnd.threshold z.re := ⟨hre.symm ▸ hwStart, hreadyZ⟩
  let J : ℝ := Path.joinCost p z.re
  have hJdef : J = Path.joinCost p z.re := rfl
  have hJ0 : 0 ≤ J := by
    rw [hJdef, FreePath.joinCost, FreePath.scale]
    exact div_nonneg (Real.exp_pos _).le hrate.le
  have hJeq : J = Path.joinCost p x.2 := by
    rw [hJdef, hre]
  have hprecTail : precision ≤ cTail sign := by
    cases sign with
    | true =>
        exact (min_le_left (min (cTail true) (cTail false)) cChild).trans
          (min_le_left (cTail true) (cTail false))
    | false =>
        exact (min_le_left (min (cTail true) (cTail false)) cChild).trans
          (min_le_right (cTail true) (cTail false))
  have hprecLater : precision ≤ cLater :=
    (min_le_right (min (cTail true) (cTail false)) cChild).trans (min_le_left cLater cEarlier)
  have hprecEarlier : precision ≤ cEarlier :=
    (min_le_right (min (cTail true) (cTail false)) cChild).trans (min_le_right cLater cEarlier)
  let margin : ℝ := Real.exp (-G.error.value z.re) * G.epsilon p / 2
  have htailRelax : Bnd.constant * Real.exp (-(budget - a) * margin * J) ≤
      Bnd.constant * Real.exp (-precision * J) := by
    have hExp : Real.exp (-((1 : ℝ) / 100)) ≤ Real.exp (-G.error.value z.re) :=
      Real.exp_le_exp.mpr (neg_le_neg herror)
    have hmargin : Real.exp (-((1 : ℝ) / 100)) * G.epsilon p / 2 ≤ margin := by
      have hmul := mul_le_mul_of_nonneg_right hExp (G.epsilon_positive p).le
      simpa [margin] using div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 2)
    have hεGeom : εlow = G.epsilon p := by
      change S'.geometry.epsilon p = (S'.family.test x.1).geometry.epsilon p
      exact (S'.geometry.epsilon_fixed x.1 p).symm
    have hscaled : cTail sign ≤ (budget - a) * margin := by
      have hmul := mul_le_mul_of_nonneg_left hmargin (sub_pos.mpr hbudget_gt).le
      calc
        cTail sign = (budget - a) * (Real.exp (-((1 : ℝ) / 100)) * G.epsilon p / 2) := by
          simp [cTail, hεGeom]
        _ ≤ (budget - a) * margin := by simpa [margin] using hmul
    have hprod : precision * J ≤ ((budget - a) * margin) * J :=
      mul_le_mul_of_nonneg_right (hprecTail.trans hscaled) hJ0
    have harg : -(budget - a) * margin * J ≤ -precision * J := by
      have hL : -(budget - a) * margin * J = -((budget - a) * margin * J) := by ring
      have hR : -precision * J = -(precision * J) := by ring
      rw [hL, hR]
      exact neg_le_neg hprod
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) Bnd.constant_positive.le
  let terms := (Tr sign).truncation.terms.toList
  let rem := terms.filter (· ≠ a)
  have hEach : ∀ t ∈ rem,
      ‖Complex.exp (((a - t : ℝ) : ℂ) * (G.determination sign p).scale p z) *
        (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖ ≤
        Kchild * Real.exp (-precision * J) := by
    intro t ht
    have htne : t ≠ a := of_decide_eq_true (List.mem_filter.mp ht).2
    have htList : t ∈ terms := (List.mem_filter.mp ht).1
    have htFin : t ∈ (Tr sign).truncation.terms := Finset.mem_toList.mp htList
    obtain ⟨hchild, hcut⟩ := ((Tr sign).truncation.exact_terms t).mp htFin
    have hchild' : t ∈ C.tree.children sign p α := by
      simpa [Tr, α] using hchild
    rcases lt_trichotomy t a with hlt | heq | hgt
    · have hset : t ∈ earlierChildSet C p ell a := by
        change (t ∈ C.tree.children true p α ∨ t ∈ C.tree.children false p α) ∧ t < a
        refine ⟨?_, hlt⟩
        cases sign
        · exact Or.inr hchild'
        · exact Or.inl hchild'
      have hdom : z ∈ Ev.domain sign (PacketLabel.child p α t) := by
        have hzF := BandRoom.collar_subset_fringe (G.room sign p) hz
        have hatom : PacketAtom.raw sign (PacketLabel.child p α t) ∈
            (PacketFormula.transition (C := C) sign p α terms).atoms :=
          isolationTransition_child_mem_atoms sign p α terms htList
        have hmem := ((Tr sign).evaluation x.1).atom_domains _ hatom ⟨hzF, hw⟩
        simpa [PacketAtom.domain] using hmem
      have hraw := huEarlier sign t hset z hz hre hdom
      have hrawJ : ‖Complex.exp (((a - t : ℝ) : ℂ) *
            (G.determination sign p).scale p z) *
          (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖ ≤
          KEarlier * Real.exp (-cEarlier * J) := by
        simpa [J, hre, cEarlier] using hraw
      have hdec : Real.exp (-cEarlier * J) ≤ Real.exp (-precision * J) :=
        Real.exp_le_exp.mpr <| by
          have hL : -cEarlier * J = -(cEarlier * J) := by ring
          have hR : -precision * J = -(precision * J) := by ring
          rw [hL, hR]
          exact neg_le_neg (mul_le_mul_of_nonneg_right hprecEarlier hJ0)
      refine hrawJ.trans ?_
      calc
        KEarlier * Real.exp (-cEarlier * J) ≤ Kchild * Real.exp (-cEarlier * J) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
        _ ≤ Kchild * Real.exp (-precision * J) :=
          mul_le_mul_of_nonneg_left hdec hKchild0
    · exact absurd heq htne
    · have hcutoff := (Tr sign).truncation_terms t htFin
      have hlabel := hrequestLaterLabel sign t hchild' hgt hcutoff
      have hraw := huLater hwStart sign t (hδtree sign t hchild' hgt hcutoff) hlabel z hz hre
      have hrawJ : ‖Complex.exp (((a - t : ℝ) : ℂ) *
            (G.determination sign p).scale p z) *
          (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖ ≤
          KLater * Real.exp (-cLater * J) := by
        simpa [J, hre, cLater] using hraw
      have hdec : Real.exp (-cLater * J) ≤ Real.exp (-precision * J) :=
        Real.exp_le_exp.mpr <| by
          have hL : -cLater * J = -(cLater * J) := by ring
          have hR : -precision * J = -(precision * J) := by ring
          rw [hL, hR]
          exact neg_le_neg (mul_le_mul_of_nonneg_right hprecLater hJ0)
      refine hrawJ.trans ?_
      calc
        KLater * Real.exp (-cLater * J) ≤ Kchild * Real.exp (-cLater * J) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ Kchild * Real.exp (-precision * J) :=
          mul_le_mul_of_nonneg_left hdec hKchild0
  have hsumLe := isolation_list_mapped_sum_le rem
    (fun t => ‖Complex.exp (((a - t : ℝ) : ℂ) * (G.determination sign p).scale p z) *
      (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖) hEach
  have hlenR : (rem.length : ℝ) ≤ maxN := by
    have hlenNat : rem.length ≤ N sign := by
      simpa [rem, terms, N, Finset.length_toList] using
        List.length_filter_le (· ≠ a) (Tr sign).truncation.terms.toList
    have hcast : (rem.length : ℝ) ≤ (N sign : ℝ) := by exact_mod_cast hlenNat
    cases sign with
    | true => exact hcast.trans (le_max_left _ _)
    | false => exact hcast.trans (le_max_right _ _)
  have hsum2 : (rem.map fun t =>
      ‖Complex.exp (((a - t : ℝ) : ℂ) * (G.determination sign p).scale p z) *
        (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖).sum ≤
      maxN * Kchild * Real.exp (-precision * J) := by
    calc
      _ ≤ (rem.length : ℝ) * (Kchild * Real.exp (-precision * J)) := hsumLe
      _ ≤ maxN * (Kchild * Real.exp (-precision * J)) :=
        mul_le_mul_of_nonneg_right hlenR
          (mul_nonneg hKchild0 (Real.exp_pos _).le)
      _ = maxN * Kchild * Real.exp (-precision * J) := by ring
  have hsplit : ‖(isoEval x.1 sign).jet [] z‖ ≤
      Bnd.constant * Real.exp (-(budget - a) * margin * J) +
        (rem.map fun t =>
          ‖Complex.exp (((a - t : ℝ) : ℂ) * (G.determination sign p).scale p z) *
            (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖).sum := by
    by_cases haMem : a ∈ (Tr sign).truncation.terms
    · simpa [margin, J, rem, terms] using
        childIsolation_of_uniform_transition sign p ell a budget Bnd.constant
          (Tr sign) x.1 (isoEval x.1 sign) hz ⟨hz, hw⟩ hthin
          haMem hzeroth hw (le_of_lt hbudget_gt)
          Bnd.constant_positive.le
    · have hcutoff : a < (Tr sign).truncation.cutoff :=
        lt_trans hbudget_gt (Tr sign).truncation.deeper
      have hmiss : a ∉ C.tree.children sign p α := by
        intro hchild
        have hchild' : a ∈ C.tree.children sign p α := by
          simpa [Tr, α] using hchild
        exact haMem (((Tr sign).truncation.exact_terms a).2 ⟨hchild', hcutoff⟩)
      have hnot : a ∉ (Tr sign).truncation.terms.toList := by
        intro ht
        exact haMem (Finset.mem_toList.mp ht)
      have hchildAtom : PacketAtom.raw sign (PacketLabel.child p α a) ∈
          (childIsolationFormula C sign p ell a).atoms := by
        simp [α, childIsolationFormula, PacketFormula.sub, PacketFormula.neg,
          PacketFormula.atoms]
      have hzChild := (isoEval x.1 sign).atom_domains _ hchildAtom ⟨hz, hw⟩
      obtain ⟨_W, r, _, hzW, _, hlocal⟩ := (Ev.raw sign (PacketLabel.child p α a)).locally_represented
        z hzChild
      obtain ⟨hin, hjets⟩ := hlocal z ⟨hzW, hzChild⟩
      have hval0 := C.absent_raw sign p α a hmiss r (T.input z) hin
      have hchild0 : (Ev.raw sign (PacketLabel.child p α a)).jet [] z = 0 := by
        rw [hjets []]
        simp only [complexIndependentJet]
        exact hval0
      simpa [margin, J, rem, terms, α] using
        isolation_absent_collar_norm x.1 sign p ell a budget Bnd.constant
          (Tr sign) (isoEval x.1 sign) hz hthin hchild0 hnot hzeroth hw
          (le_of_lt hbudget_gt) Bnd.constant_positive.le
  have hfactor : Bnd.constant * Real.exp (-precision * J) +
      maxN * Kchild * Real.exp (-precision * J) = constant * Real.exp (-precision * J) := by
    simp only [constant]
    ring
  calc
    ‖(isoEval x.1 sign).jet [] z‖ ≤
        Bnd.constant * Real.exp (-(budget - a) * margin * J) +
          (rem.map fun t =>
            ‖Complex.exp (((a - t : ℝ) : ℂ) * (G.determination sign p).scale p z) *
              (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖).sum := hsplit
    _ ≤ Bnd.constant * Real.exp (-precision * J) +
          (rem.map fun t =>
            ‖Complex.exp (((a - t : ℝ) : ℂ) * (G.determination sign p).scale p z) *
              (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖).sum :=
        add_le_add htailRelax le_rfl
    _ ≤ Bnd.constant * Real.exp (-precision * J) +
          maxN * Kchild * Real.exp (-precision * J) := add_le_add le_rfl hsum2
    _ = constant * Real.exp (-precision * J) := hfactor
    _ = constant * Real.exp (-precision * Path.joinCost p x.2) := by rw [hJeq]

#print axioms uniform_child_isolation_estimate_at

end Hilbert16.CleanRoom
