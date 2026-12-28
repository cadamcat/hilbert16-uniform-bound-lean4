import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Pending.UniformBoundsStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticCore
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticSources
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
/-! # Transitions of an analytic function of the ordinary coordinates

The constant tree has the single child `0` at every prefix, so the source truncation of every requested transition
retains exactly that child, and the transition remainder vanishes identically: the raw at a prefix equals the raw of
its zero child (`OrdinaryAnalytic.Datum.uniformTransition`). The transition formula is evaluated on the fringe through
the parent and zero-child uses of the prepared request.
Source: `03-separation.tex:132–147`; `04-calculus.tex:101–109,210–285`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.OrdinaryAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace Datum

variable (L : Datum n b) (K : PacketCore Tag F n b)
  (inside : ∀ x ∈ K.realDomain, (fun i => (x (Fin.castAdd k i) : ℂ)) ∈ L.domain)

/-- A path evaluation supplies an ambient representative at its point. -/
theorem sample' {s : ℕ} {g : LiftedFunction Tag s} {domain : Set ℂ}
    {input : ℂ → ComplexSpace s} (Ev : LiftedEvaluation g domain input) {z : ℂ}
    (hz : z ∈ domain) :
    ∃ r : RepresentativeAt g Ev.lift (input z),
      ∀ word, Ev.jet word z =
        complexIndependentJet word (g.value r.representative) (input z) := by
  obtain ⟨W, r, _, hW, hlift, hrep⟩ := Ev.locally_represented z hz
  exact ⟨⟨r, (hrep z ⟨hW, hz⟩).1, hlift⟩, (hrep z ⟨hW, hz⟩).2⟩

/-- Every independent derivative of the zero ambient function vanishes. -/
theorem jetZero' {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (0 : ComplexSpace d → ℂ) = 0 := by
  induction word with
  | nil => rfl
  | cons _ rest ih =>
    funext x
    change fderiv ℝ (complexIndependentJet rest (0 : ComplexSpace d → ℂ)) x _ = 0
    rw [ih]
    change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
    rw [fderiv_const_apply]
    rfl

/-- The constant tree has the single child `0` at every prefix. -/
theorem core_children (sign : Bool) (band : Fin m) (α : Space band.val) :
    (L.core K inside).tree.children sign band α = ({0} : Set ℝ) := rfl

/-- Every representative of a raw carries the raw value. -/
theorem core_raw_value (sign : Bool) (α : PacketLabel m)
    (r : ((L.core K inside).raw sign α).Representative) (x : ComplexSpace (n + k)) :
    ((L.core K inside).raw sign α).value r x = L.leafValue k α x := rfl

/-- Extending a prefix by the child `0` yields the zero prefix exactly when
the original prefix is zero. -/
theorem zero_child_prefix' (band : Fin m) (α : Space band.val) :
    (PacketLabel.child band α (0 : ℝ)).2 = 0 ↔ α = 0 := by
  change (Fin.snoc α (0 : ℝ) : Space (band.val + 1)) = 0 ↔ α = 0
  constructor
  · intro h
    funext i
    have hi := congrFun h i.castSucc
    rw [Fin.snoc_castSucc] at hi
    exact hi.trans (Pi.zero_apply (M := fun _ => ℝ) i.castSucc)
  · intro hα
    subst hα
    funext j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Fin.snoc_last]
      exact (Pi.zero_apply (M := fun _ => ℝ) (Fin.last band.val)).symm
    · rw [Fin.snoc_castSucc]
      exact (Pi.zero_apply (M := fun _ => ℝ) j').trans
        (Pi.zero_apply (M := fun _ => ℝ) j'.castSucc).symm

/-- The raw at a prefix equals the raw at its zero child: both are the function on the zero prefix and zero
elsewhere. -/
theorem leafValue_zero_child (band : Fin m) (α : Space band.val)
    (x : ComplexSpace (n + k)) :
    L.leafValue k (⟨band.castSucc, α⟩ : PacketLabel m) x =
      L.leafValue k (PacketLabel.child band α 0) x := by
  have hprefix := zero_child_prefix' band α
  by_cases hα : α = 0
  · have hc : (PacketLabel.child band α 0).2 = 0 := hprefix.mpr hα
    simp [leafValue, hα, hc]
  · have hc : (PacketLabel.child band α 0).2 ≠ 0 := fun h => hα (hprefix.mp h)
    simp [leafValue, hα, hc]

/-- At the single child `0`, the transition formula's atoms are the parent raw,
the current logarithm, and the zero child. -/
theorem transition_atoms' (C : PacketCore Tag F n b)
    (sign : Bool) (band : Fin m) (α : Space band.val) :
    (Blueprint.PacketFormula.transition (C := C) sign band α [0]).atoms =
      ([.raw sign ⟨band.castSucc, α⟩, .logarithm sign band band,
        .raw sign (PacketLabel.child band α 0)] : List (PacketAtom C)) := by
  simp [Blueprint.PacketFormula.transition, Blueprint.PacketFormula.sub, Blueprint.PacketFormula.neg, Blueprint.PacketFormula.sum,
    Blueprint.PacketFormula.atoms, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    List.append_nil, List.nil_append, List.cons_append]

/-- The transition remainder at the child `0` is identically zero when the two
raw atoms carry the raw values. The extracted factor is `exp(0) = 1`,
and the zero child agrees with its parent. -/
theorem transition_value_zero {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (band : Fin m) (α : Space band.val)
    (hparent : v (.raw sign ⟨band.castSucc, α⟩) =
      L.leafValue k ⟨band.castSucc, α⟩)
    (hchild : v (.raw sign (PacketLabel.child band α 0)) =
      L.leafValue k (PacketLabel.child band α 0))
    (x : ComplexSpace (n + k)) :
    (Blueprint.PacketFormula.transition sign band α [0]).eval v x = 0 := by
  have hcoord := L.leafValue_zero_child band α x
  simp only [Blueprint.PacketFormula.transition, Blueprint.PacketFormula.sub, Blueprint.PacketFormula.neg, Blueprint.PacketFormula.sum,
    List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Blueprint.PacketFormula.eval,
    hparent, hchild]
  have hexp : Complex.exp ((-((0 : ℝ) : ℂ)) *
      Complex.exp (v (.logarithm sign band band) x)) = 1 := by
    rw [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
  rw [hexp, hcoord]
  ring

/-- Every divisor in the zero-child transition is trivially regular. -/
theorem transition_regular' {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (band : Fin m) (α : Space band.val) (x : ComplexSpace (n + k)) :
    (Blueprint.PacketFormula.transition sign band α [0]).RegularAt v x := by
  simp only [Blueprint.PacketFormula.transition, Blueprint.PacketFormula.sub, Blueprint.PacketFormula.neg, Blueprint.PacketFormula.sum,
    Blueprint.PacketFormula.RegularAt, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  repeat constructor

/-- The source truncation of the constant tree retains exactly the child `0`. -/
theorem source_terms
    (t : TransitionRequest m) :
    (sourcePrefixTruncation (L.core K inside).tree t.sign t.band t.prefixValues
      t.budget).terms = {0} := by
  set Q := sourcePrefixTruncation (L.core K inside).tree t.sign t.band t.prefixValues
    t.budget
  ext a
  constructor
  · intro ha
    have h := (Q.exact_terms a).mp ha
    rw [L.core_children K inside] at h
    exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp h.1)
  · intro ha
    have ha0 : a = 0 := Finset.mem_singleton.mp ha
    subst ha0
    refine (Q.exact_terms 0).mpr ⟨?_, ?_⟩
    · rw [L.core_children K inside]
      exact Set.mem_singleton 0
    · change (0 : ℝ) < max 0 t.budget + 1
      have hmax := le_max_left (0 : ℝ) t.budget
      linarith

/-- The fringe use of the zero child of a requested transition. -/
def childUse' (t : TransitionRequest m) : PacketDomainUse m :=
  { sign := t.sign
    label := PacketLabel.child t.band t.prefixValues 0
    backgroundNode := none
    owner := t.band
    region := .fringe }

/-- The zero-child transition formula, evaluated on representatives, has every
independent jet equal to zero. -/
def zeroChildEvaluation
    {Rreq : PacketRequest m n k b} {T : PacketTest F n b Rreq}
    (E : PacketEvaluation (L.core K inside) T)
    (sign : Bool) (band : Fin m) (α : Space band.val) (terms : List ℝ) (hterms : terms = [0])
    (D : Set ℂ)
    (hparent : D ⊆ E.domain sign ⟨band.castSucc, α⟩)
    (hchild : D ⊆ E.domain sign (PacketLabel.child band α 0))
    (hlog : D ⊆ (T.geometry.room sign band).domain) :
    FormulaEvaluation E (Blueprint.PacketFormula.transition sign band α terms) D where
  atom_domains := by
    intro a ha
    have hatoms : (Blueprint.PacketFormula.transition sign band α terms).atoms =
        ([.raw sign ⟨band.castSucc, α⟩, .logarithm sign band band,
          .raw sign (PacketLabel.child band α 0)] : List (PacketAtom (L.core K inside))) := by
      simpa [hterms] using
        transition_atoms' (L.core K inside) sign band α
    rw [hatoms] at ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact hparent
    · exact hlog
    · exact hchild
  jet := fun _ _ => (0 : ℂ)
  local_formula := by
    classical
    intro z hz
    let C := L.core K inside
    let f : Blueprint.PacketFormula C := Blueprint.PacketFormula.transition sign band α terms
    have hatoms : f.atoms =
        ([.raw sign ⟨band.castSucc, α⟩, .logarithm sign band band,
          .raw sign (PacketLabel.child band α 0)] : List (PacketAtom C)) := by
      simpa [f, hterms] using transition_atoms' C sign band α
    let entries := f.atoms.toFinset
    let r : ∀ a : entries,
        RepresentativeAt a.val.function ((a.val.evaluation E).lift) (T.input z) :=
      fun a => Classical.choose (sample' (a.val.evaluation E) (by
        have ha : a.val ∈ f.atoms := by
          simpa only [entries, List.mem_toFinset] using a.property
        rw [hatoms] at ha
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with h | h | h
        · rw [h]; exact hparent hz
        · rw [h]; exact hlog hz
        · rw [h]; exact hchild hz))
    let W := ⋂ a : entries, a.val.function.domain (r a).representative
    have hW : IsOpen W :=
      isOpen_iInter_of_finite fun a => a.val.function.domain_open (r a).representative
    have hzW : T.input z ∈ W := mem_iInter.mpr fun a => (r a).contains
    let v : PacketAtom C → ComplexSpace (n + k) → ℂ := fun a x =>
      if h : a ∈ entries then a.function.value (r ⟨a, h⟩).representative x else 0
    refine ⟨W, v, hW, hzW, ?_, ?_, ?_⟩
    · intro a ha
      let a' : entries := ⟨a, by simpa only [entries, List.mem_toFinset] using ha⟩
      refine ⟨(r a').representative, (r a').same_lift, ?_, ?_⟩
      · intro x hx
        exact mem_iInter.mp hx a'
      · intro x _
        simp only [v]
        rw [dite_eq_left a'.property]
    · intro x _
      rw [hterms]
      exact transition_regular' v sign band α x
    · intro word
      have hparent_fun : v (.raw sign ⟨band.castSucc, α⟩) =
          L.leafValue k ⟨band.castSucc, α⟩ := by
        funext x
        have ha : (.raw sign ⟨band.castSucc, α⟩) ∈ entries := by
          have hmem : (.raw sign ⟨band.castSucc, α⟩) ∈ f.atoms := by
            simp [hatoms]
          simpa only [entries, List.mem_toFinset] using hmem
        simp only [v]
        rw [dite_eq_left ha]
        exact L.core_raw_value K inside sign ⟨band.castSucc, α⟩ _ x
      have hchild_fun : v (.raw sign (PacketLabel.child band α 0)) =
          L.leafValue k (PacketLabel.child band α 0) := by
        funext x
        have ha : (.raw sign (PacketLabel.child band α 0)) ∈ entries := by
          have hmem : (.raw sign (PacketLabel.child band α 0)) ∈ f.atoms := by
            simp [hatoms]
          simpa only [entries, List.mem_toFinset] using hmem
        simp only [v]
        rw [dite_eq_left ha]
        exact L.core_raw_value K inside sign (PacketLabel.child band α 0) _ x
      have hzero : (Blueprint.PacketFormula.transition sign band α terms).eval v = 0 := by
        rw [hterms]
        funext x
        exact L.transition_value_zero v sign band α hparent_fun hchild_fun x
      simp [hzero, jetZero']

/-- Every requested transition of the function has the source
truncation of the constant tree, whose only term is the child `0`, and a
transition remainder that vanishes identically: the raw at a prefix equals the
raw of its zero child (the function on zero prefixes, zero elsewhere). The
transition formula is evaluated on the fringe through the parent and zero-child
uses of the prepared request.
Source: 03-separation.tex:132–147; 04-calculus.tex:101–109,210–285. -/
theorem uniformTransition
    {ι : Type} {R O : PacketRequest m n k b} (hPO : (L.prepare R).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation K (A_base.test i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (H : RateThreshold m) {M : ℝ}
    (hM : 0 ≤ M)
    (cover : ∀ i (z : ℂ), (A_base.test i).InWindow H z.re →
      (A_base.test i).CoverAt (E_base i).domain (E_base i).backgroundRawDomain z) :
    ∃ U : UniformTransition (A_base.weaken (PacketRequest.overlay_refines_right ((L.prepare_refines R).trans hPO)) rfl)
        (fun i => L.overlayEvaluate K inside R O hPO _ (E_base i)) t H M,
      U.truncation = sourcePrefixTruncation (L.core K inside).tree t.sign t.band
        t.prefixValues t.budget := by
  classical
  let href := PacketRequest.overlay_refines_right ((L.prepare_refines R).trans hPO)
  let A := A_base.weaken href rfl
  let E := fun i => L.overlayEvaluate K inside R O hPO _ (E_base i)
  let Q := sourcePrefixTruncation (L.core K inside).tree t.sign t.band t.prefixValues t.budget
  have hterms : Q.terms = {0} := L.source_terms K inside t
  have hlist : Q.terms.toList = [0] := by
    simp [hterms, Finset.toList_singleton]
  have huses : ∀ u ∈ (L.prepare R).domainUses, u ∈ O.domainUses := by
    rcases hPO with ⟨_, _, _, hu, _⟩
    exact hu
  have hprepare := coordinateSource_transition ht
  have hparentO : (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ O.labels := hPO.1 hprepare.1
  have hchildO : childUse' t ∈ O.domainUses := huses _ hprepare.2
  let ev := fun i =>
    L.zeroChildEvaluation K inside (E i) t.sign t.band t.prefixValues Q.terms.toList hlist
      ((A.test i).admittedRegion H t.sign t.band .fringe)
      (fun z hz => ⟨(cover i z hz.2).1 _ _
        (Or.inl ⟨t.band, t.prefixValues, rfl, hparentO,
          BandRoom.fringe_subset_belowSide _ ((A_base.test i).weaken_fringe_subset href hz.1)⟩),
        mem_rooms ((A_base.test i).weaken_fringe_subset href hz.1).1⟩)
      (fun z hz => ⟨(cover i z hz.2).1 _ _
        (Or.inr ⟨childUse' t, hchildO, rfl, rfl, rfl,
          Or.inr (Or.inl ⟨rfl, rfl⟩), (A_base.test i).weaken_fringe_subset href hz.1⟩),
        mem_rooms ((A_base.test i).weaken_fringe_subset href hz.1).1⟩)
      (fun _ hz => hz.1.1)
  refine ⟨
    { truncation := Q
      truncation_terms := by
        intro a ha
        rw [hterms] at ha
        have ha0 : a = 0 := Finset.mem_singleton.mp ha
        subst ha0
        change (0 : ℝ) < max 0 t.budget + 1
        have hmax := le_max_left (0 : ℝ) t.budget
        linarith
      evaluation := ev
      estimate := by
        intro i word _ z _
        have hjet : (ev i).jet word z = 0 := rfl
        rw [hjet, norm_zero]
        exact mul_nonneg hM (Real.exp_pos _).le },
    rfl⟩

end Datum

#print axioms Datum.uniformTransition

end Hilbert16.CleanRoom.OrdinaryAnalytic
