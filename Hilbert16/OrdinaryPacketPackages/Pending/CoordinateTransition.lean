import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Overlay
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Coordinate.Values
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
/-! # Transitions of the coordinate leaf -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A path evaluation supplies an ambient representative at its point. -/
private theorem coordinate_sample {s : ℕ} {g : LiftedFunction Tag s} {domain : Set ℂ}
    {input : ℂ → ComplexSpace s} (Ev : LiftedEvaluation g domain input) {z : ℂ}
    (hz : z ∈ domain) :
    ∃ r : RepresentativeAt g Ev.lift (input z),
      ∀ word, Ev.jet word z =
        complexIndependentJet word (g.value r.representative) (input z) := by
  obtain ⟨W, r, _, hW, hlift, hrep⟩ := Ev.locally_represented z hz
  exact ⟨⟨r, (hrep z ⟨hW, hz⟩).1, hlift⟩, (hrep z ⟨hW, hz⟩).2⟩

/-- Every independent derivative of the zero ambient function vanishes. -/
private theorem coordinateJet_zero {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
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

/-- The coordinate tree has the single child `0` at every prefix. -/
private theorem coordinateCore_children (P : RealPacketField Tag F n b) (idx : Fin n)
    (sign : Bool) (band : Fin m) (α : Space band.val) :
    (coordinateCore P idx).tree.children sign band α = ({0} : Set ℝ) := by
  dsimp [coordinateCore, coordinateAtlas, coordinateTree]

/-- Every representative of a coordinate raw carries the coordinate value. -/
private theorem coordinateCore_raw_value (P : RealPacketField Tag F n b) (idx : Fin n)
    (sign : Bool) (α : PacketLabel m)
    (r : ((coordinateCore P idx).raw sign α).Representative) (x : ComplexSpace (n + k)) :
    ((coordinateCore P idx).raw sign α).value r x = coordinateValue k idx α x := by
  dsimp [coordinateCore, coordinateAtlas, coordinateRaw]

/-- Extending a prefix by the child `0` yields the zero prefix exactly when
the original prefix is zero. -/
private theorem coordinate_zero_child_prefix (band : Fin m) (α : Space band.val) :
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

/-- The coordinate raw at a prefix equals the coordinate raw at its zero child:
both are the coordinate on the zero prefix and zero elsewhere. -/
private theorem coordinateValue_zero_child (idx : Fin n) (band : Fin m) (α : Space band.val)
    (x : ComplexSpace (n + k)) :
    coordinateValue k idx (⟨band.castSucc, α⟩ : PacketLabel m) x =
      coordinateValue k idx (PacketLabel.child band α 0) x := by
  have hprefix := coordinate_zero_child_prefix band α
  by_cases hα : α = 0
  · have hc : (PacketLabel.child band α 0).2 = 0 := hprefix.mpr hα
    simp [coordinateValue, hα, hc]
  · have hc : (PacketLabel.child band α 0).2 ≠ 0 := fun h => hα (hprefix.mp h)
    simp [coordinateValue, hα, hc]

/-- At the single child `0`, the transition formula's atoms are the parent raw,
the current logarithm, and the zero child. -/
private theorem coordinate_transition_atoms (C : PacketCore Tag F n b)
    (sign : Bool) (band : Fin m) (α : Space band.val) :
    (PacketFormula.transition (C := C) sign band α [0]).atoms =
      ([.raw sign ⟨band.castSucc, α⟩, .logarithm sign band band,
        .raw sign (PacketLabel.child band α 0)] : List (PacketAtom C)) := by
  simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg, PacketFormula.sum,
    PacketFormula.atoms, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    List.append_nil, List.nil_append, List.cons_append]

/-- The transition remainder at the child `0` is identically zero when the two
raw atoms carry the coordinate values. The extracted factor is `exp(0) = 1`,
and the zero child agrees with its parent. -/
private theorem coordinate_transition_value_zero {C : PacketCore Tag F n b} (idx : Fin n)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (band : Fin m) (α : Space band.val)
    (hparent : v (.raw sign ⟨band.castSucc, α⟩) =
      coordinateValue k idx ⟨band.castSucc, α⟩)
    (hchild : v (.raw sign (PacketLabel.child band α 0)) =
      coordinateValue k idx (PacketLabel.child band α 0))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign band α [0]).eval v x = 0 := by
  have hcoord := coordinateValue_zero_child idx band α x
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg, PacketFormula.sum,
    List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, PacketFormula.eval,
    hparent, hchild]
  have hexp : Complex.exp ((-((0 : ℝ) : ℂ)) *
      Complex.exp (v (.logarithm sign band band) x)) = 1 := by
    rw [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
  rw [hexp, hcoord]
  ring

/-- Every divisor in the zero-child transition is trivially regular. -/
private theorem coordinate_transition_regular {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (band : Fin m) (α : Space band.val) (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign band α [0]).RegularAt v x := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg, PacketFormula.sum,
    PacketFormula.RegularAt, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  repeat constructor

/-- The source truncation of the coordinate tree retains exactly the child `0`. -/
private theorem coordinate_source_terms (P : RealPacketField Tag F n b) (idx : Fin n)
    (t : TransitionRequest m) :
    (sourcePrefixTruncation (coordinateCore P idx).tree t.sign t.band t.prefixValues
      t.budget).terms = {0} := by
  set Q := sourcePrefixTruncation (coordinateCore P idx).tree t.sign t.band t.prefixValues
    t.budget
  ext a
  constructor
  · intro ha
    have h := (Q.exact_terms a).mp ha
    rw [coordinateCore_children] at h
    exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp h.1)
  · intro ha
    have ha0 : a = 0 := Finset.mem_singleton.mp ha
    subst ha0
    refine (Q.exact_terms 0).mpr ⟨?_, ?_⟩
    · rw [coordinateCore_children]
      exact Set.mem_singleton 0
    · change (0 : ℝ) < max 0 t.budget + 1
      have hmax := le_max_left (0 : ℝ) t.budget
      linarith

/-- The selected child is read on the parent fringe. -/
private def coordinateChildUse (t : TransitionRequest m) : PacketDomainUse m :=
  { sign := t.sign
    label := PacketLabel.child t.band t.prefixValues 0
    backgroundNode := none
    owner := t.band
    region := .fringe }

/-- The zero-child transition formula, evaluated on representatives, has every
independent jet equal to zero. -/
private def coordinateZeroChildEvaluation (P : RealPacketField Tag F n b) (idx : Fin n)
    {Rreq : PacketRequest m n k b} {T : PacketTest F n b Rreq}
    (E : PacketEvaluation (coordinateCore P idx) T)
    (sign : Bool) (band : Fin m) (α : Space band.val) (terms : List ℝ) (hterms : terms = [0])
    (D : Set ℂ)
    (hparent : D ⊆ E.domain sign ⟨band.castSucc, α⟩)
    (hchild : D ⊆ E.domain sign (PacketLabel.child band α 0))
    (hlog : D ⊆ (T.geometry.room sign band).domain) :
    FormulaEvaluation E (PacketFormula.transition sign band α terms) D where
  atom_domains := by
    intro a ha
    have hatoms : (PacketFormula.transition sign band α terms).atoms =
        ([.raw sign ⟨band.castSucc, α⟩, .logarithm sign band band,
          .raw sign (PacketLabel.child band α 0)] : List (PacketAtom (coordinateCore P idx))) := by
      simpa [hterms] using
        coordinate_transition_atoms (coordinateCore P idx) sign band α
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
    let C := coordinateCore P idx
    let f : PacketFormula C := PacketFormula.transition sign band α terms
    have hatoms : f.atoms =
        ([.raw sign ⟨band.castSucc, α⟩, .logarithm sign band band,
          .raw sign (PacketLabel.child band α 0)] : List (PacketAtom C)) := by
      simpa [f, hterms] using coordinate_transition_atoms C sign band α
    let entries := f.atoms.toFinset
    let r : ∀ a : entries,
        RepresentativeAt a.val.function ((a.val.evaluation E).lift) (T.input z) :=
      fun a => Classical.choose (coordinate_sample (a.val.evaluation E) (by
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
      exact coordinate_transition_regular v sign band α x
    · intro word
      have hparent_fun : v (.raw sign ⟨band.castSucc, α⟩) =
          coordinateValue k idx ⟨band.castSucc, α⟩ := by
        funext x
        have ha : (.raw sign ⟨band.castSucc, α⟩) ∈ entries := by
          have hmem : (.raw sign ⟨band.castSucc, α⟩) ∈ f.atoms := by
            simp [hatoms]
          simpa only [entries, List.mem_toFinset] using hmem
        simp only [v]
        rw [dite_eq_left ha]
        exact coordinateCore_raw_value P idx sign ⟨band.castSucc, α⟩ _ x
      have hchild_fun : v (.raw sign (PacketLabel.child band α 0)) =
          coordinateValue k idx (PacketLabel.child band α 0) := by
        funext x
        have ha : (.raw sign (PacketLabel.child band α 0)) ∈ entries := by
          have hmem : (.raw sign (PacketLabel.child band α 0)) ∈ f.atoms := by
            simp [hatoms]
          simpa only [entries, List.mem_toFinset] using hmem
        simp only [v]
        rw [dite_eq_left ha]
        exact coordinateCore_raw_value P idx sign (PacketLabel.child band α 0) _ x
      have hzero : (PacketFormula.transition sign band α terms).eval v = 0 := by
        rw [hterms]
        funext x
        exact coordinate_transition_value_zero idx v sign band α hparent_fun hchild_fun x
      simp [hzero, coordinateJet_zero]

/-- Every requested transition of the coordinate leaf has the source
truncation of the coordinate tree, whose only term is the child `0`, and a
transition remainder that vanishes identically: the raw at a prefix equals the
raw of its zero child (the coordinate on zero prefixes, zero elsewhere). The
transition formula is evaluated on the fringe through the parent and zero-child
uses of the prepared request.
Source: 03-separation.tex:132–147; 04-calculus.tex:101–109,210–285. -/
theorem coordinate_uniformTransition (P : RealPacketField Tag F n b) (j : Fin n)
    {ι : Type} {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation P.core (A_base.test i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (H : RateThreshold m) {K : ℝ}
    (hK : 0 ≤ K)
    (cover : ∀ i (z : ℂ), (A_base.test i).InWindow H z.re →
      (A_base.test i).CoverAt (E_base i).domain (E_base i).backgroundRawDomain z) :
    ∃ U : UniformTransition (coordinateOverlayFamily hPO A_base)
        (fun i => coordinateOverlayEvaluation P j hPO (E_base i)) t H K,
      U.truncation = sourcePrefixTruncation (coordinateCore P j).tree t.sign t.band
        t.prefixValues t.budget := by
  classical
  let href := PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)
  let A := coordinateOverlayFamily hPO A_base
  let E := fun i => coordinateOverlayEvaluation P j hPO (E_base i)
  let Q := sourcePrefixTruncation (coordinateCore P j).tree t.sign t.band t.prefixValues t.budget
  have hterms : Q.terms = {0} := coordinate_source_terms P j t
  have hlist : Q.terms.toList = [0] := by
    simp [hterms, Finset.toList_singleton]
  have huses : ∀ u ∈ (coordinatePrepare R).domainUses, u ∈ O.domainUses := by
    rcases hPO with ⟨_, _, _, hu, _⟩
    exact hu
  have hprepare := coordinateSource_transition ht
  have hparentO : (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ O.labels := hPO.1 hprepare.1
  have hchildO : coordinateChildUse t ∈ O.domainUses := huses _ hprepare.2
  let ev := fun i =>
    coordinateZeroChildEvaluation P j (E i) t.sign t.band t.prefixValues Q.terms.toList hlist
      ((A.test i).admittedRegion H t.sign t.band .fringe)
      (fun z hz => (cover i z hz.2).1 _ _
        (Or.inl ⟨t.band, t.prefixValues, rfl, hparentO,
          BandRoom.fringe_subset_belowSide _ ((A_base.test i).weaken_fringe_subset href hz.1)⟩))
      (fun z hz => (cover i z hz.2).1 _ _
        (Or.inr ⟨coordinateChildUse t, hchildO, rfl, rfl, rfl,
          Or.inr (Or.inl ⟨rfl, rfl⟩), (A_base.test i).weaken_fringe_subset href hz.1⟩))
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
        exact mul_nonneg hK (Real.exp_pos _).le },
    rfl⟩

end Hilbert16.OrdinaryPacketPackages
