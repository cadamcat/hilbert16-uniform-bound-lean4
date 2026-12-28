import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootEvaluation
/-!
# Evaluations of the actual coupled band pieces

Each requested raw prefix label has representatives where the evaluation
represents it, and the band logarithms on the whole band room. Their finite
local intersection supplies the coupled formula and every requested
independent jet before path substitution, on the piece domain.
Source: 03-separation.tex:270–294; 04-calculus.tex:101–109.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- A lifted evaluation supplies one representative of its function at the
input of its point, with all jets taken before the path is substituted. -/
theorem locallyRepresentativeAt {s : ℕ} {g : LiftedFunction Tag s} {D : Set ℂ}
    {input : ℂ → ComplexSpace s} (Ev : LiftedEvaluation g D input) {z : ℂ} (hz : z ∈ D) :
    ∃ r : RepresentativeAt g Ev.lift (input z),
      ∀ word, Ev.jet word z = complexIndependentJet word (g.value r.representative) (input z) := by
  obtain ⟨W, r, hW, hzW, hlift, hrep⟩ := Ev.locally_represented z hz
  exact ⟨⟨r, (hrep z ⟨hzW, hz⟩).1, hlift⟩, (hrep z ⟨hzW, hz⟩).2⟩

/-- The coupled band formula has an evaluation on the band room where the evaluation represents
its raw prefix label; this is the domain of a coupled piece.
Source: 03-separation.tex:91–112,270–294; 04-calculus.tex:46–77,101–109. -/
theorem exists_coupled_piece_evaluation (E : PacketEvaluation C T) (sign : Bool)
    (j p : Fin m) (ell : Space m)
    (_hraw : (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels) :
    Nonempty (FormulaEvaluation E (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) := by
  classical
  have hD : ∀ a ∈ (coupledFormula sign j p ell).atoms,
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) ⊆
        a.domain E := by
    intro a ha
    rcases Hilbert16.RootTargets.mem_coupledFormula_atoms sign j p ell ha with rfl | ⟨i, rfl⟩
    · exact fun _ hz => hz.2
    · exact fun _ hz => hz.1
  have hex : ∀ z : ℂ,
      ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom C → ComplexSpace (n + k) → ℂ),
        z ∈ ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) →
          IsOpen W ∧ T.input z ∈ W ∧
          (∀ a ∈ (coupledFormula sign j p ell).atoms, ∃ r : a.function.Representative,
            a.function.tag r = (a.evaluation E).lift ∧ W ⊆ a.function.domain r ∧
              Set.EqOn (v a) (a.function.value r) W) ∧
          (∀ x ∈ W, (coupledFormula sign j p ell).RegularAt v x) := by
    intro z
    by_cases hz : z ∈ ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    · let entries : Finset (PacketAtom C) :=
        (coupledFormula sign j p ell).atoms.toFinset
      have hmem : ∀ a : {x : PacketAtom C // x ∈ entries},
          a.val ∈ (coupledFormula sign j p ell).atoms := fun a =>
        by simpa only [entries, List.mem_toFinset] using a.property
      let r : ∀ a : {x : PacketAtom C // x ∈ entries},
          RepresentativeAt a.val.function ((a.val.evaluation E).lift) (T.input z) :=
        fun a => Classical.choose (locallyRepresentativeAt (a.val.evaluation E)
          (hD a.val (hmem a) hz))
      refine ⟨⋂ a : {x : PacketAtom C // x ∈ entries},
          a.val.function.domain (r a).representative,
        fun a => if h : a ∈ entries then a.function.value (r ⟨a, h⟩).representative
          else fun _ => 0, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
      · exact isOpen_iInter_of_finite fun a =>
          a.val.function.domain_open (r a).representative
      · exact Set.mem_iInter.mpr fun a => (r a).contains
      · intro a ha
        have hae : a ∈ entries := by simpa only [entries, List.mem_toFinset] using ha
        refine ⟨(r ⟨a, hae⟩).representative, (r ⟨a, hae⟩).same_lift,
          fun x hx => Set.mem_iInter.mp hx ⟨a, hae⟩, ?_⟩
        intro x _hx
        show (if h : a ∈ entries then a.function.value (r ⟨a, h⟩).representative
          else fun _ => 0) x = _
        rw [dif_pos hae]
      · intro x _hx
        exact Hilbert16.RootTargets.coupledFormula_regular sign j p ell _ x
    · exact ⟨∅, fun _ _ => 0, fun h => absurd h hz⟩
  choose Wz vz hWz using hex
  exact ⟨{
    atom_domains := hD,
    jet := fun word z =>
      complexIndependentJet word ((coupledFormula sign j p ell).eval (vz z)) (T.input z),
    local_formula := fun z hz => ⟨Wz z, vz z, (hWz z hz).1, (hWz z hz).2.1,
      (hWz z hz).2.2.1, (hWz z hz).2.2.2, fun _ => rfl⟩ }⟩

end Hilbert16.PackageProofs.TerminalIsolation
