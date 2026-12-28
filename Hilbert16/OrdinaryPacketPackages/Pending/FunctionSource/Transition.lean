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
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Overlay
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.TransitionAlgebra
/-! # Exact vanishing transitions of ordinary function leaves -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The zero-child transition formula, evaluated on representatives, has every
independent jet equal to zero. -/
def zeroChildEvaluation (P : RealPacketField Tag F n b) (I : Input n b)
    {Rreq : PacketRequest m n k b} {T : PacketTest F n b Rreq}
    (E : PacketEvaluation (I.core P) T)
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
          .raw sign (PacketLabel.child band α 0)] : List (PacketAtom (I.core P))) := by
      simpa [hterms] using
        transition_atoms (I.core P) sign band α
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
    let C := I.core P
    let f : PacketFormula C := PacketFormula.transition sign band α terms
    have hatoms : f.atoms =
        ([.raw sign ⟨band.castSucc, α⟩, .logarithm sign band band,
          .raw sign (PacketLabel.child band α 0)] : List (PacketAtom C)) := by
      simpa [f, hterms] using transition_atoms C sign band α
    let entries := f.atoms.toFinset
    let r : ∀ a : entries,
        RepresentativeAt a.val.function ((a.val.evaluation E).lift) (T.input z) :=
      fun a => Classical.choose (sample (a.val.evaluation E) (by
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
      exact transition_regular v sign band α x
    · intro word
      have hparent_fun : v (.raw sign ⟨band.castSucc, α⟩) =
          I.rawValue k ⟨band.castSucc, α⟩ := by
        funext x
        have ha : (.raw sign ⟨band.castSucc, α⟩) ∈ entries := by
          have hmem : (.raw sign ⟨band.castSucc, α⟩) ∈ f.atoms := by
            simp [hatoms]
          simpa only [entries, List.mem_toFinset] using hmem
        simp only [v]
        rw [dite_eq_left ha]
        exact core_raw_value P I sign ⟨band.castSucc, α⟩ _ x
      have hchild_fun : v (.raw sign (PacketLabel.child band α 0)) =
          I.rawValue k (PacketLabel.child band α 0) := by
        funext x
        have ha : (.raw sign (PacketLabel.child band α 0)) ∈ entries := by
          have hmem : (.raw sign (PacketLabel.child band α 0)) ∈ f.atoms := by
            simp [hatoms]
          simpa only [entries, List.mem_toFinset] using hmem
        simp only [v]
        rw [dite_eq_left ha]
        exact core_raw_value P I sign (PacketLabel.child band α 0) _ x
      have hzero : (PacketFormula.transition sign band α terms).eval v = 0 := by
        rw [hterms]
        funext x
        exact transition_value_zero I v sign band α hparent_fun hchild_fun x
      simp [hzero, jet_zero]

/-- Every requested transition of the ordinary function leaf has the source
truncation of the constant tree, whose only term is the child `0`, and a
transition remainder that vanishes identically: the raw at a prefix equals the
raw of its zero child (the ordinary function on zero prefixes, zero elsewhere). The
transition formula is evaluated on the fringe through the parent and zero-child
uses of the prepared request.
Source: 03-separation.tex:132–147; 04-calculus.tex:101–109,210–285. -/
theorem uniformTransition (P : RealPacketField Tag F n b) (I : Input n b)
    {ι : Type} {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation P.core (A_base.test i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (H : RateThreshold m) {K : ℝ}
    (hK : 0 ≤ K)
    (cover : ∀ i (z : ℂ), (A_base.test i).InWindow H z.re →
      (A_base.test i).CoverAt (E_base i).domain (E_base i).backgroundRawDomain z) :
    ∃ U : UniformTransition (I.overlayFamily hPO A_base)
        (fun i => I.overlayEvaluation P hPO (E_base i)) t H K,
      U.truncation = sourcePrefixTruncation (I.core P).tree t.sign t.band
        t.prefixValues t.budget := by
  let Q := sourcePrefixTruncation (I.core P).tree t.sign t.band t.prefixValues t.budget
  have terms : Q.terms = {0} := source_terms P I t
  have zero : Q.terms.toList = [0] := by simp [terms]
  obtain ⟨par, child⟩ := prepare_transition_uses I R t ht
  have use := hPO.2.2.2.1
  have ref := PacketRequest.overlay_refines_right ((I.refines R).trans hPO)
  let D (i : ι) := ((I.overlayFamily hPO A_base).test i).admittedRegion H t.sign t.band .fringe
  have fringe (i : ι) {z : ℂ} (hz : z ∈ D i) :
      z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe :=
    (A_base.test i).weaken_fringe_subset ref hz.1
  let ev (i : ι) :=
    zeroChildEvaluation P I (I.overlayEvaluation P hPO (E_base i))
      t.sign t.band t.prefixValues Q.terms.toList zero (D i)
      (fun z hz => ⟨(cover i z hz.2).1 _ _
        (Or.inl ⟨t.band, t.prefixValues, rfl, hPO.1 par,
          BandRoom.fringe_subset_belowSide _ (fringe i hz)⟩),
        ((A_base.test i).room_ordinary_range (fringe i hz).1).1,
        I.closedBall_subset (I.input_mem_closedBall hPO (A_base.test i)
          t.sign t.band z (fringe i hz).1)⟩)
      (fun z hz => ⟨(cover i z hz.2).1 _ _
        (Or.inr ⟨childUse t, use _ child, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩),
          fringe i hz⟩),
        ((A_base.test i).room_ordinary_range (fringe i hz).1).1,
        I.closedBall_subset (I.input_mem_closedBall hPO (A_base.test i)
          t.sign t.band z (fringe i hz).1)⟩)
      (fun _ hz => hz.1.1)
  refine ⟨⟨Q, ?_, ev, ?_⟩, rfl⟩
  · intro a ha
    obtain rfl : a = 0 := Finset.mem_singleton.mp (terms ▸ ha)
    exact add_pos_of_nonneg_of_pos (le_max_left _ _) zero_lt_one
  · intro i word _ z _
    change ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]
    exact mul_nonneg hK (Real.exp_pos _).le

end Hilbert16.OrdinaryPacketPackages.FunctionSource
