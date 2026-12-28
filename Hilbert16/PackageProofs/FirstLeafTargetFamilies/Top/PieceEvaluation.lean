import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TransitionIdentity
import Hilbert16.RootTargets.RootEvaluation
/-!
# Actual formula evaluations for the coupled band pieces

The requested raw prefix and the band logarithms have local
representatives on the whole band room. Their finite intersection
constructs the coupled formula with its independent jets taken before
substitution along the path.
Source: 03-separation.tex:270–294; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

private theorem piece_local_formula (E : PacketEvaluation C T) (sign : Bool)
    (j p : Fin m) (ell : Space m)
    (requested : (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (z : ℂ) (hz : z ∈ (T.geometry.room sign j).domain ∩
      E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) :
    ∃ (W : Set (ComplexSpace (n + k)))
      (v : PacketAtom C → ComplexSpace (n + k) → ℂ),
      IsOpen W ∧ T.input z ∈ W ∧
      (∀ a ∈ (coupledFormula sign j p ell).atoms, ∃ r : a.function.Representative,
        a.function.tag r = (a.evaluation E).lift ∧ W ⊆ a.function.domain r ∧
          EqOn (v a) (a.function.value r) W) ∧
      ∀ x ∈ W, (coupledFormula sign j p ell).RegularAt v x := by
  classical
  let α : PacketLabel m := ⟨j.castSucc, prefixCoefficients ell j⟩
  obtain ⟨r, _⟩ := leaf_sample_representative (E.raw sign α)
    hz.2
  have logs := fun l => leaf_sample_representative (E.logarithm sign j l) hz.1
  choose L hL using logs
  let W := (C.raw sign α).domain r.representative ∩
    ⋂ l, (C.logarithm sign j l).domain (L l).representative
  let v : PacketAtom C → ComplexSpace (n + k) → ℂ
    | .raw s β => if s = sign ∧ β = α then (C.raw sign α).value r.representative else 0
    | .logarithm s q l => if s = sign ∧ q = j then
        (C.logarithm sign j l).value (L l).representative else 0
    | _ => 0
  refine ⟨W, v, ?_, ?_, ?_, fun x _ =>
    Hilbert16.RootTargets.coupledFormula_regular sign j p ell v x⟩
  · exact ((C.raw sign α).domain_open _).inter
      (isOpen_iInter_of_finite fun l => (C.logarithm sign j l).domain_open _)
  · exact ⟨r.contains, mem_iInter.mpr fun l => (L l).contains⟩
  · intro a ha
    rcases Hilbert16.RootTargets.mem_coupledFormula_atoms sign j p ell ha with rfl | ⟨l, rfl⟩
    · refine ⟨r.representative, r.same_lift, fun x hx => hx.1, ?_⟩
      intro x _
      simp [v, α, PacketAtom.function]
    · refine ⟨(L l).representative, (L l).same_lift,
        fun x hx => mem_iInter.mp hx.2 l, ?_⟩
      intro x _
      simp [v, PacketAtom.function]

/-- The actual raw prefix and logarithms supply every independent jet
of a coupled piece on the intersection of its room and the raw domain.
Source: 03-separation.tex:115–147,270–294. -/
def leafCoupledPieceEvaluation (E : PacketEvaluation C T) (sign : Bool)
    (j p : Fin m) (ell : Space m)
    (requested : (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels) :
    FormulaEvaluation E (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) := by
  classical
  choose W v hW hzW hatoms hregular using piece_local_formula E sign j p ell requested
  exact {
    atom_domains := by
      intro a ha
      rcases Hilbert16.RootTargets.mem_coupledFormula_atoms sign j p ell ha with rfl | ⟨l, rfl⟩
      · exact inter_subset_right
      · exact inter_subset_left
    jet := fun word z => if hz : z ∈ (T.geometry.room sign j).domain ∩
        E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ then
      complexIndependentJet word ((coupledFormula sign j p ell).eval (v z hz))
        (T.input z) else 0
    local_formula := fun z hz => ⟨W z hz, v z hz, hW z hz, hzW z hz,
      hatoms z hz, hregular z hz, fun word => by simp only [dite_eq_left hz]⟩ }

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
