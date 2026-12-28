import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChildIsolation.FiniteBudget
import Hilbert16.ChildIsolation.IsolationFormula
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.Separation.ChildCollarChoice
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.Pending.ChildEarlierTerms
import Hilbert16.Separation.Pending.ChildLaterTerms
import Hilbert16.Separation.Pending.EarlierCollarPlacement
/-!
# The isolation estimate on the new collar

On the level-`p` collar of the later state, the isolation formula
`exp (a exp(L_{p,p})) S^p − S^{p+1}_a` and all its requested jets are
`O(exp (−c V_p))`: earlier children are absorbed by the collar choice, later
children are suppressed by their positive gaps, and the transition tail by the
budget larger than `a`.
Source: 03-separation.tex:1065–1102.
-/

noncomputable section

namespace Hilbert16.Separation

open Classical Filter Hilbert16.Blueprint Hilbert16.ChildIsolation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

private theorem eventually_forall_list {α ι : Type*} {l : Filter α} {L : List ι}
    {p : ι → α → Prop} (h : ∀ e ∈ L, ∀ᶠ x in l, p e x) :
    ∀ᶠ x in l, ∀ e ∈ L, p e x := by
  induction L with
  | nil => exact Eventually.of_forall fun _ e he => by cases he
  | cons a L ih =>
    have ha := h a (by simp)
    have htail := ih fun e he => h e (List.mem_cons_of_mem _ he)
    filter_upwards [ha, htail] with x hxa hxt e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hxa
    · exact hxt e he

/-- The selected history has only finitely many comparisons. Beyond the
working start and their maximum threshold, the same history covers the
whole admitted collar. Source: 03-separation.tex:91–147,1065–1116,1380–1392. -/
theorem childIsolation_eventually_inWindow (hist : V.History) :
    ∀ᶠ u in atTop, ((V.state hist).family.test ()).InWindow (V.state hist).bounds.threshold u := by
  refine (eventually_ge_atTop _).and ?_
  apply eventually_forall_list
  intro e he
  exact ((V.state hist).bounds.comparisons_diverge () e he).eventually (eventually_ge_atTop e.2)

private theorem child_label_eq_castSucc {p : Fin m} {ell : Space m}
    (hp : p.val + 1 < m) (t : ℝ) :
    PacketLabel.child p (prefixCoefficients ell p) t =
      ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, Fin.snoc (prefixCoefficients ell p) t⟩ :=
  rfl

private def transitionTerm (sign : Bool) (j : Fin m) (α : Space j.val) (t : ℝ) :
    PacketFormula C :=
  .mul
    (.exp (.mul (.constant (-(t : ℂ)))
      (.exp (.atom (.logarithm sign j j)))))
    (.atom (.raw sign (PacketLabel.child j α t)))

private theorem transition_eq_term_sum (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) :
    PacketFormula.transition (C := C) sign j α terms =
      (PacketFormula.sub (PacketFormula.atom (PacketAtom.raw (C := C) sign ⟨j.castSucc, α⟩))
        (PacketFormula.sum (terms.map (transitionTerm (C := C) sign j α))) : PacketFormula C) := by
  unfold PacketFormula.transition transitionTerm
  rfl

private theorem sum_atoms_mem {fs : List (PacketFormula C)} {f : PacketFormula C}
    {a : PacketAtom C} (hf : f ∈ fs) (ha : a ∈ f.atoms) :
    a ∈ (PacketFormula.sum fs).atoms := by
  induction fs with
  | nil => cases hf
  | cons g gs ih =>
    rcases List.mem_cons.mp hf with hfg | hgs
    · subst hfg
      simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms]
      exact List.mem_append_left _ ha
    · simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms]
      exact List.mem_append_right _ (ih hgs)

private theorem transitionTerm_log_mem (sign : Bool) (j : Fin m) (α : Space j.val) (t : ℝ) :
    PacketAtom.logarithm (C := C) sign j j ∈ (transitionTerm (C := C) sign j α t).atoms := by
  simp [transitionTerm, PacketFormula.atoms, List.mem_cons]

private theorem transitionTerm_child_mem (sign : Bool) (j : Fin m) (α : Space j.val) (t : ℝ) :
    PacketAtom.raw (C := C) sign (PacketLabel.child j α t) ∈
      (transitionTerm (C := C) sign j α t).atoms := by
  simp [transitionTerm, PacketFormula.atoms, List.mem_cons]

private theorem transition_of_term_mem (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) {t : ℝ} {a : PacketAtom C} (ht : t ∈ terms)
    (ha : a ∈ (transitionTerm (C := C) sign j α t).atoms) :
    a ∈ (PacketFormula.transition (C := C) sign j α terms).atoms := by
  rw [transition_eq_term_sum]
  have hmap : transitionTerm (C := C) sign j α t ∈
      terms.map (transitionTerm (C := C) sign j α) :=
    List.mem_map_of_mem ht
  have hsum := sum_atoms_mem hmap ha
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  exact List.mem_append_right _ hsum

private theorem transition_prefix_mem_atoms (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) :
    PacketAtom.raw (C := C) sign ⟨j.castSucc, α⟩ ∈
      (PacketFormula.transition (C := C) sign j α terms).atoms := by
  rw [transition_eq_term_sum]
  simp only [PacketFormula.sub, PacketFormula.neg]
  exact List.mem_append_left _ (by simp [PacketFormula.atoms])

private theorem transition_child_mem_atoms (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) {t : ℝ} (ht : t ∈ terms) :
    PacketAtom.raw (C := C) sign (PacketLabel.child j α t) ∈
      (PacketFormula.transition (C := C) sign j α terms).atoms :=
  transition_of_term_mem sign j α terms ht (transitionTerm_child_mem sign j α t)

private theorem eval_sum (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.eval]
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval,
      List.map_cons, List.sum_cons]
    rw [← PacketFormula.sum, ih]

private theorem transition_eval (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (p : Fin m) (α : Space p.val) (terms : List ℝ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign p α terms).eval v x =
      v (.raw sign ⟨p.castSucc, α⟩) x -
        (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * Complex.exp (v (.logarithm sign p p) x)) *
            v (.raw sign (PacketLabel.child p α t)) x).sum := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.eval, eval_sum, List.map_map, Function.comp_def]
  ring

private theorem scaled_child_factor {Z : ℂ} {a t : ℝ} :
    Complex.exp ((a : ℂ) * Z) * Complex.exp ((-(t : ℂ)) * Z) =
      Complex.exp (((a - t : ℝ) : ℂ) * Z) := by
  rw [← Complex.exp_add]
  congr 1
  have hsub : ((a - t : ℝ) : ℂ) = (a : ℂ) + -(t : ℂ) := by
    simp [sub_eq_add_neg]
  calc (a : ℂ) * Z + (-(t : ℂ)) * Z
      = ((a : ℂ) + -(t : ℂ)) * Z := by ring
    _ = ((a - t : ℝ) : ℂ) * Z := by rw [← hsub]

private theorem list_mul_sum (c : ℂ) (xs : List ℂ) :
    c * xs.sum = (xs.map (fun z => c * z)).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.sum_cons, List.map_cons, mul_add, ih]

private theorem filter_ne_of_not_mem {a : ℝ} {l : List ℝ} (h : a ∉ l) :
    l.filter (· ≠ a) = l := by
  rw [List.filter_eq_self]
  intro c hc
  exact decide_eq_true (fun hca => h (hca ▸ hc))

private theorem norm_list_sum_le (xs : List ℂ) :
    ‖xs.sum‖ ≤ (xs.map fun z => ‖z‖).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.sum_cons, List.map_cons, List.sum_cons]
    exact (norm_add_le z zs.sum).trans (add_le_add le_rfl ih)

private theorem list_mapped_sum_le {α : Type*} (l : List α) (f : α → ℝ) {M : ℝ}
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

private theorem transition_jet_on_collar (hist : V.History) (sign : Bool) (p : Fin m)
    (α : Space p.val) (terms : List ℝ)
    {H : RateThreshold m} (U : FormulaEvaluation ((V.state hist).evaluation ())
      (PacketFormula.transition sign p α terms)
      (((V.state hist).family.test ()).admittedRegion H sign p .collar))
    {z : ℂ} (hz : z ∈ (((V.state hist).family.test ()).admittedRegion H sign p .collar)) :
    U.jet [] z =
      (((V.state hist).evaluation ()).raw sign ⟨p.castSucc, α⟩).jet [] z -
        (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) *
              (((V.state hist).family.test ()).geometry.determination sign p).scale p z) *
            (((V.state hist).evaluation ()).raw sign
              (PacketLabel.child p α t)).jet [] z).sum := by
  let T := (V.state hist).family.test ()
  let E := (V.state hist).evaluation ()
  obtain ⟨v, hv, hatom⟩ := formulaEvaluation_empty_at_atoms U hz
  rw [hv, transition_eval v sign p α terms (T.input z)]
  have hprefix : v (PacketAtom.raw sign ⟨p.castSucc, α⟩) (T.input z) =
      (E.raw sign ⟨p.castSucc, α⟩).jet [] z := by
    rw [hatom _ (transition_prefix_mem_atoms sign p α terms)]
    simp [PacketAtom.evaluation]
    rfl
  rw [hprefix]
  refine congrArg (fun s => (E.raw sign ⟨p.castSucc, α⟩).jet [] z - s) ?_
  refine congrArg List.sum (List.map_congr_left ?_)
  intro t ht
  rw [hatom _ (transition_of_term_mem sign p α terms ht (transitionTerm_log_mem sign p α t)),
    hatom _ (transition_of_term_mem sign p α terms ht (transitionTerm_child_mem sign p α t))]
  simp only [PacketAtom.evaluation]
  rw [E.logarithm_identity sign p p z hz.1.1, ← BandDetermination.scale]

/-- An absent selected child has raw value zero, so the isolation jet is the
scaled transition plus every retained truncation child. -/
private theorem isolation_absent_collar_norm (hist : V.History) {p : Fin m} {ell : Space m}
    (sign : Bool) (a budget K : ℝ) {H : RateThreshold m}
    (Tr : UniformTransition (V.state hist).family (V.state hist).evaluation
      (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) H K)
    (S : FormulaEvaluation ((V.state hist).evaluation ())
      (childIsolationFormula C sign p ell a)
      (((V.state hist).family.test ()).admittedRegion H sign p .collar))
    {z : ℂ} (hz : z ∈ (((V.state hist).family.test ()).geometry.room sign p).collar)
    (hthin : (1 + ((V.state hist).family.test ()).geometry.error.value z.re) *
        ((V.state hist).family.test ()).path.rate p z.re *
        (((V.state hist).family.test ()).geometry.room sign p).collarWidth z.re ≤
          ((V.state hist).family.test ()).geometry.epsilon p /
            (2 * ((V.state hist).family.test ()).path.rate p z.re))
    (hmiss : a ∉ C.tree.children sign p (prefixCoefficients ell p))
    (hnot : a ∉ Tr.truncation.terms.toList)
    (hderiv : [] ∈ (V.state hist).request.derivatives)
    (hready : ((V.state hist).family.test ()).InWindow H z.re)
    (hbudget : a ≤ budget) (hK : 0 ≤ K) :
    ‖S.jet [] z‖ ≤
      K * Real.exp (-(budget - a) *
          (Real.exp (-((V.state hist).family.test ()).geometry.error.value z.re) *
            ((V.state hist).family.test ()).geometry.epsilon p / 2) *
          ((V.state hist).family.test ()).path.joinCost p z.re) +
        ((Tr.truncation.terms.toList.filter (· ≠ a)).map fun (t : ℝ) =>
          ‖Complex.exp (((a - t : ℝ) : ℂ) *
              (((V.state hist).family.test ()).geometry.determination sign p).scale p z) *
            (((V.state hist).evaluation ()).raw sign
              (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖).sum := by
  let T := (V.state hist).family.test ()
  let E := (V.state hist).evaluation ()
  let α := prefixCoefficients ell p
  let terms := Tr.truncation.terms.toList
  let scale := (T.geometry.determination sign p).scale p z
  let prefixJet := (E.raw sign ⟨p.castSucc, α⟩).jet [] z
  let rawJet : ℝ → ℂ := fun t => (E.raw sign (PacketLabel.child p α t)).jet [] z
  let U := formulaEvaluation_subset (Tr.evaluation ())
    (fun z (hz : z ∈ T.admittedRegion H sign p .collar) =>
      ⟨BandRoom.collar_subset_fringe (T.geometry.room sign p) hz.1, hz.2⟩)
  have htail : ‖U.jet [] z‖ ≤ K * Real.exp
      (-budget * ((T.geometry.determination sign p).scale p z).re) :=
    uniformTransition_collar_jet Tr () hderiv hz hready
  have hchildAtom : PacketAtom.raw sign (PacketLabel.child p α a) ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms,
      List.mem_cons, α]
  have hzChild : z ∈ E.domain sign (PacketLabel.child p α a) := by
    simpa [PacketAtom.domain] using S.atom_domains _ hchildAtom ⟨hz, hready⟩
  obtain ⟨_W, r, _, hzW, _, hlocal⟩ :=
    (E.raw sign (PacketLabel.child p α a)).locally_represented z hzChild
  obtain ⟨hin, hjets⟩ := hlocal z ⟨hzW, hzChild⟩
  have hval0 := C.absent_raw sign p α a hmiss r (T.input z) hin
  have hchild0 : (E.raw sign (PacketLabel.child p α a)).jet [] z = 0 := by
    rw [hjets []]
    simp only [complexIndependentJet]
    exact hval0
  have hS0 : S.jet [] z = Complex.exp ((a : ℂ) * scale) * prefixJet := by
    rw [childIsolation_empty_scalar sign p ell a S ⟨hz, hready⟩,
      E.logarithm_identity sign p p z hz.1, hchild0, sub_zero]
    rfl
  have hU := transition_jet_on_collar hist sign p α terms U ⟨hz, hready⟩
  have hfactor : Complex.exp ((a : ℂ) * scale) * prefixJet =
      Complex.exp ((a : ℂ) * scale) * U.jet [] z +
        (terms.map fun t => Complex.exp (((a - t : ℝ) : ℂ) * scale) * rawJet t).sum := by
    rw [hU]
    have hsum : Complex.exp ((a : ℂ) * scale) *
        (terms.map fun (t : ℝ) => Complex.exp ((-(t : ℂ)) * scale) * rawJet t).sum =
        (terms.map fun (t : ℝ) => Complex.exp (((a - t : ℝ) : ℂ) * scale) * rawJet t).sum := by
      rw [list_mul_sum]
      simp only [List.map_map, Function.comp_def]
      refine congrArg List.sum ?_
      refine List.map_congr_left ?_
      intro t _
      rw [← mul_assoc, scaled_child_factor]
    have hrw : Complex.exp ((a : ℂ) * scale) *
        (prefixJet - (terms.map fun (t : ℝ) => Complex.exp ((-(t : ℂ)) * scale) * rawJet t).sum) =
        Complex.exp ((a : ℂ) * scale) * prefixJet -
          Complex.exp ((a : ℂ) * scale) *
            (terms.map fun (t : ℝ) => Complex.exp ((-(t : ℂ)) * scale) * rawJet t).sum := by
      ring
    rw [hrw, hsum]
    ring
  have hsumEq : S.jet [] z =
      Complex.exp ((a : ℂ) * scale) * U.jet [] z +
        (terms.map fun (t : ℝ) => Complex.exp (((a - t : ℝ) : ℂ) * scale) * rawJet t).sum := by
    rw [hS0]
    exact hfactor
  have hfilter : terms.filter (· ≠ a) = terms := filter_ne_of_not_mem hnot
  rw [hsumEq, hfilter]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ?_ ?_
  · exact thin_collar_scaled_remainder_const T.geometry sign p z hz hthin budget a K
      hbudget hK (U.jet [] z) htail
  · have hnorm := norm_list_sum_le
      (terms.map fun t => Complex.exp (((a - t : ℝ) : ℂ) * scale) * rawJet t)
    simpa only [List.map_map, Function.comp_def] using hnorm

/-- The prefix and its selected child are evaluated on the collar
within the selected comparison window. The estimate holds eventually
on the same collar. Source: 03-separation.tex:91–147,1065–1116 and
04-calculus.tex:46–77,95–109. -/
theorem exists_child_isolation_estimate {p : Fin m} {ell : Space m} (hp : p.val + 1 < m)
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (earlier : EarlierChildrenUpgraded G a)
    (h : V.History) (hpath : SamePacketPath G.test ((V.state h).family.test ()))
    (hlifts : ((V.state h).evaluation ()).lift = (G.evaluation ()).lift)
    (hchoice : ChildCollarChoice G a earlier h)
    (hzeroth : [] ∈ (V.state h).request.derivatives) :
    ∃ (evaluation : ∀ sign, FormulaEvaluation ((V.state h).evaluation ())
        (childIsolationFormula C sign p ell a)
        (((V.state h).family.test ()).admittedRegion (V.state h).bounds.threshold sign p .collar))
      (constant precision : ℝ), 0 < constant ∧ 0 < precision ∧
      ∀ᶠ u in atTop, ∀ sign z,
        z ∈ (((V.state h).family.test ()).geometry.room sign p).collar → z.re = u →
          ‖(evaluation sign).jet [] z‖ ≤
            constant * Real.exp (-precision * ((V.state h).family.test ()).path.joinCost p u) := by
  obtain ⟨KLater, cLater, hKLater, hcLater, hLater⟩ :=
    later_child_terms_decay hp a h hzeroth
  obtain ⟨KEarlier, cEarlier, hKEarlier, hcEarlier, hEarlier⟩ :=
    earlier_child_terms_decay hp G a earlier h hpath hlifts hchoice
  let Sstate := V.state h
  let T := Sstate.family.test ()
  let Ev := Sstate.evaluation ()
  let Bnd := Sstate.bounds
  let Ggeom := T.geometry
  let P := T.path
  let α := prefixCoefficients ell p
  let next : Fin m := ⟨p.val + 1, hp⟩
  let budget : Bool → ℝ := fun sign => Classical.choose (hchoice.transition sign)
  have hspec : ∀ sign, a < budget sign ∧
      (⟨sign, p, prefixCoefficients ell p, budget sign⟩ : TransitionRequest m) ∈
        (V.state h).request.transitions ∧
      ∀ c ∈ C.tree.children sign p (prefixCoefficients ell p), a < c →
        c < max 0 (budget sign) + 1 →
        (sign, PacketLabel.child p (prefixCoefficients ell p) c) ∈
          (V.state h).request.labels :=
    fun sign => Classical.choose_spec (hchoice.transition sign)
  let Tr : ∀ sign, UniformTransition Sstate.family Sstate.evaluation
      (⟨sign, p, prefixCoefficients ell p, budget sign⟩ : TransitionRequest m)
      Bnd.threshold Bnd.constant :=
    fun sign => Bnd.transition
      (⟨sign, p, prefixCoefficients ell p, budget sign⟩ : TransitionRequest m)
      (hspec sign).2.1
  let cTail : Bool → ℝ := fun sign =>
    (budget sign - a) * (Real.exp (-((1 : ℝ) / 100)) * Ggeom.epsilon p / 2)
  let cChild : ℝ := min cLater cEarlier
  let precision : ℝ := min (min (cTail true) (cTail false)) cChild
  let Kchild : ℝ := max KLater KEarlier
  let N : Bool → ℕ := fun sign => (Tr sign).truncation.terms.card
  let maxN : ℝ := max (N true : ℝ) (N false : ℝ)
  let constant : ℝ := Bnd.constant + maxN * Kchild
  have hcTail : ∀ sign, 0 < cTail sign := by
    intro sign
    exact mul_pos (sub_pos.mpr (hspec sign).1)
      (div_pos (mul_pos (Real.exp_pos _) (Ggeom.epsilon_positive p)) (by norm_num))
  have hprecPos : 0 < precision :=
    lt_min (lt_min (hcTail true) (hcTail false)) (lt_min hcLater hcEarlier)
  have hKchild0 : 0 ≤ Kchild := le_trans hKLater.le (le_max_left _ _)
  have hconstPos : 0 < constant := by
    have hnn : 0 ≤ maxN * Kchild :=
      mul_nonneg (le_trans (Nat.cast_nonneg _) (le_max_left _ _)) hKchild0
    exact add_pos_of_pos_of_nonneg Bnd.constant_positive hnn
  have hDprefix : ∀ sign, T.admittedRegion Bnd.threshold sign p .collar ⊆ Ev.domain sign ⟨p.castSucc, α⟩ := by
    intro sign z hz
    have hatom :=
      transition_prefix_mem_atoms (C := C) sign p α (Tr sign).truncation.terms.toList
    have hzF := BandRoom.collar_subset_fringe (Ggeom.room sign p) hz.1
    have hmem := ((Tr sign).evaluation ()).atom_domains _ hatom ⟨hzF, hz.2⟩
    simpa [PacketAtom.domain] using hmem
  have hDchild : ∀ sign,
      T.admittedRegion Bnd.threshold sign p .collar ⊆ Ev.domain sign (PacketLabel.child p α a) := by
    intro sign z hz
    have hsel := hchoice.selected sign
    rw [child_label_eq_castSucc hp a] at hsel
    have hin := collar_inward_next Ggeom hp hz.1
    have hband := (Bnd.coverage () z hz.2).1 sign _
      (Or.inl ⟨next, Fin.snoc α a, rfl, hsel, hin.1, hin.2.2.le⟩)
    have hlabel : PacketLabel.child p α a = ⟨next.castSucc, Fin.snoc α a⟩ := by
      simpa [α, next] using child_label_eq_castSucc hp a
    rw [hlabel]
    exact hband
  let isoEval : ∀ sign, FormulaEvaluation Ev (childIsolationFormula C sign p ell a)
      (T.admittedRegion Bnd.threshold sign p .collar) :=
    fun sign => childIsolationFormulaEvaluation Ev sign p ell a
      (fun z hz => hz.1.1) (hDprefix sign) (hDchild sign)
  refine ⟨isoEval, constant, precision, hconstPos, hprecPos, ?_⟩
  have herr : ∀ᶠ u in atTop, Ggeom.error.value u ≤ (1 : ℝ) / 100 := by
    have hlt : ∀ᶠ u in atTop, Ggeom.error.value u < (1 : ℝ) / 100 :=
      (tendsto_order.mp Ggeom.error.tends_zero).2 _ (by norm_num : (0 : ℝ) < 1 / 100)
    exact hlt.mono fun _ hu => hu.le
  have hReady : ∀ᶠ u in atTop, T.InWindow Bnd.threshold u :=
    childIsolation_eventually_inWindow (V := V) h
  have hLaterPin : ∀ᶠ u in atTop, ∀ sign (b : ℝ), a < b →
      (sign, PacketLabel.child p (prefixCoefficients ell p) b) ∈ (V.state h).request.labels →
      ∀ z ∈ (((V.state h).family.test ()).geometry.room sign p).collar, z.re = u →
        ‖Complex.exp (((a - b : ℝ) : ℂ) *
            (((V.state h).family.test ()).geometry.determination sign p).scale p z) *
          (((V.state h).evaluation ()).raw sign
            (PacketLabel.child p (prefixCoefficients ell p) b)).jet [] z‖ ≤
        KLater * Real.exp (-cLater * ((V.state h).family.test ()).path.joinCost p u) :=
    hLater
  refine (((hLaterPin.and hEarlier).and (herr.and hReady)).mono) ?_
  intro u hpack sign z hz hre
  have huLater := hpack.1.1
  have huEarlier := hpack.1.2
  have huErr := hpack.2.1
  have huReady := hpack.2.2
  have hstart : (Ggeom.room sign p).start < z.re := hz.1.1
  have hrate : 0 < P.rate p z.re := Ggeom.rates_positive sign p z.re hstart
  have hwidth := Ggeom.collar_width_quarter sign p z.re hstart
  have herror : Ggeom.error.value z.re ≤ 1 / 100 := by
    rw [hre]
    exact huErr
  have hthin := quarter_collar_is_thin (P.rate p z.re) (Ggeom.epsilon p)
    ((Ggeom.room sign p).collarWidth z.re) (Ggeom.error.value z.re) hrate
    (Ggeom.epsilon_positive p).le (Ggeom.error.nonnegative z.re) herror hwidth
  have hreadyZ : T.InWindow Bnd.threshold z.re := by
    rw [hre]
    exact huReady
  let J : ℝ := P.joinCost p z.re
  have hJdef : J = P.joinCost p z.re := rfl
  have hJ0 : 0 ≤ J := by
    rw [hJdef, FreePath.joinCost, FreePath.scale]
    exact div_nonneg (Real.exp_pos _).le hrate.le
  have hJeq : J = P.joinCost p u := by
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
  let margin : ℝ := Real.exp (-Ggeom.error.value z.re) * Ggeom.epsilon p / 2
  have htailRelax : Bnd.constant * Real.exp (-(budget sign - a) * margin * J) ≤
      Bnd.constant * Real.exp (-precision * J) := by
    have hExp : Real.exp (-((1 : ℝ) / 100)) ≤ Real.exp (-Ggeom.error.value z.re) :=
      Real.exp_le_exp.mpr (neg_le_neg herror)
    have hmargin : Real.exp (-((1 : ℝ) / 100)) * Ggeom.epsilon p / 2 ≤ margin := by
      have hmul := mul_le_mul_of_nonneg_right hExp (Ggeom.epsilon_positive p).le
      simpa [margin] using div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 2)
    have hscaled : cTail sign ≤ (budget sign - a) * margin := by
      have hmul := mul_le_mul_of_nonneg_left hmargin (sub_pos.mpr (hspec sign).1).le
      simpa [cTail, margin] using hmul
    have hprod : precision * J ≤ ((budget sign - a) * margin) * J :=
      mul_le_mul_of_nonneg_right (hprecTail.trans hscaled) hJ0
    have harg : -(budget sign - a) * margin * J ≤ -precision * J := by
      have hL : -(budget sign - a) * margin * J = -((budget sign - a) * margin * J) := by ring
      have hR : -precision * J = -(precision * J) := by ring
      rw [hL, hR]
      exact neg_le_neg hprod
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) Bnd.constant_positive.le
  let rem := (Tr sign).truncation.terms.toList.filter (· ≠ a)
  have hEach : ∀ t ∈ rem,
      ‖Complex.exp (((a - t : ℝ) : ℂ) * (Ggeom.determination sign p).scale p z) *
        (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖ ≤
        Kchild * Real.exp (-precision * J) := by
    intro t ht
    have htne : t ≠ a := of_decide_eq_true (List.mem_filter.mp ht).2
    have htList : t ∈ (Tr sign).truncation.terms.toList := (List.mem_filter.mp ht).1
    have htFin : t ∈ (Tr sign).truncation.terms := Finset.mem_toList.mp htList
    obtain ⟨hchild, _hcut⟩ := ((Tr sign).truncation.exact_terms t).mp htFin
    rcases lt_trichotomy t a with hlt | heq | hgt
    · have hset : t ∈ earlierChildSet C p ell a := by
        refine ⟨?_, hlt⟩
        cases sign with
        | false => exact Or.inr hchild
        | true => exact Or.inl hchild
      have hdom : z ∈ Ev.domain sign (PacketLabel.child p α t) := by
        have hzF := BandRoom.collar_subset_fringe (Ggeom.room sign p) hz
        have hatom := transition_child_mem_atoms (C := C) sign p α
          (Tr sign).truncation.terms.toList htList
        have hmem := ((Tr sign).evaluation ()).atom_domains _ hatom ⟨hzF, hreadyZ⟩
        simpa [PacketAtom.domain] using hmem
      have hraw := huEarlier sign t hset z hz hre hdom
      have hrawJ : ‖Complex.exp (((a - t : ℝ) : ℂ) *
            (Ggeom.determination sign p).scale p z) *
          (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖ ≤
          KEarlier * Real.exp (-cEarlier * J) := by
        simpa [hJdef, hre] using hraw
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
    · have hcap := (Tr sign).truncation_terms t htFin
      have hlab := (hspec sign).2.2 t hchild hgt hcap
      have hraw := huLater sign t hgt hlab z hz hre
      have hrawJ : ‖Complex.exp (((a - t : ℝ) : ℂ) *
            (Ggeom.determination sign p).scale p z) *
          (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖ ≤
          KLater * Real.exp (-cLater * J) := by
        simpa [hJdef, hre] using hraw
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
  have hsumLe := list_mapped_sum_le rem
    (fun t => ‖Complex.exp (((a - t : ℝ) : ℂ) * (Ggeom.determination sign p).scale p z) *
      (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖) hEach
  have hlenR : (rem.length : ℝ) ≤ maxN := by
    have hlenNat : rem.length ≤ N sign := by
      simpa [rem, N, Finset.length_toList] using
        List.length_filter_le (· ≠ a) (Tr sign).truncation.terms.toList
    have hcast : (rem.length : ℝ) ≤ (N sign : ℝ) := by exact_mod_cast hlenNat
    cases sign with
    | true => exact hcast.trans (le_max_left _ _)
    | false => exact hcast.trans (le_max_right _ _)
  have hsum2 : (rem.map fun t =>
      ‖Complex.exp (((a - t : ℝ) : ℂ) * (Ggeom.determination sign p).scale p z) *
        (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖).sum ≤
      maxN * Kchild * Real.exp (-precision * J) := by
    calc
      _ ≤ (rem.length : ℝ) * (Kchild * Real.exp (-precision * J)) := hsumLe
      _ ≤ maxN * (Kchild * Real.exp (-precision * J)) :=
          mul_le_mul_of_nonneg_right hlenR
            (mul_nonneg hKchild0 (Real.exp_pos _).le)
      _ = maxN * Kchild * Real.exp (-precision * J) := by ring
  have hsplit : ‖(isoEval sign).jet [] z‖ ≤
      Bnd.constant * Real.exp (-(budget sign - a) * margin * J) +
        (rem.map fun t =>
          ‖Complex.exp (((a - t : ℝ) : ℂ) * (Ggeom.determination sign p).scale p z) *
            (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖).sum := by
    by_cases haMem : a ∈ (Tr sign).truncation.terms
    · simpa [margin, hJdef, rem] using
        childIsolation_of_uniform_transition sign p ell a (budget sign) Bnd.constant
          (Tr sign) () (isoEval sign) hz ⟨hz, hreadyZ⟩ hthin haMem hzeroth hreadyZ
          (le_of_lt (hspec sign).1) Bnd.constant_positive.le
    · have hcutoff : a < (Tr sign).truncation.cutoff :=
        lt_trans (hspec sign).1 (Tr sign).truncation.deeper
      have hmiss : a ∉ C.tree.children sign p α := by
        intro hchild
        exact haMem (((Tr sign).truncation.exact_terms a).2 ⟨hchild, hcutoff⟩)
      have hnot : a ∉ (Tr sign).truncation.terms.toList := by
        intro ht
        exact haMem (Finset.mem_toList.mp ht)
      simpa [margin, hJdef, rem, α] using
        isolation_absent_collar_norm h sign a (budget sign) Bnd.constant (Tr sign)
          (isoEval sign) hz hthin hmiss hnot hzeroth hreadyZ
          (le_of_lt (hspec sign).1) Bnd.constant_positive.le
  have hfactor : Bnd.constant * Real.exp (-precision * J) +
      maxN * Kchild * Real.exp (-precision * J) =
      constant * Real.exp (-precision * J) := by
    simp only [constant]
    ring
  calc
    ‖(isoEval sign).jet [] z‖ ≤
        Bnd.constant * Real.exp (-(budget sign - a) * margin * J) +
          (rem.map fun t =>
            ‖Complex.exp (((a - t : ℝ) : ℂ) * (Ggeom.determination sign p).scale p z) *
              (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖).sum := hsplit
    _ ≤ Bnd.constant * Real.exp (-precision * J) +
          (rem.map fun t =>
            ‖Complex.exp (((a - t : ℝ) : ℂ) * (Ggeom.determination sign p).scale p z) *
              (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖).sum :=
        add_le_add htailRelax le_rfl
    _ ≤ Bnd.constant * Real.exp (-precision * J) +
          maxN * Kchild * Real.exp (-precision * J) := add_le_add le_rfl hsum2
    _ = constant * Real.exp (-precision * J) := hfactor
    _ = constant * Real.exp (-precision * P.joinCost p u) := by rw [hJeq]

end Hilbert16.Separation
