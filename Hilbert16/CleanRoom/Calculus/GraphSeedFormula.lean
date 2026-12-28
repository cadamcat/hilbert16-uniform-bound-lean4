import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphListSeed
/-! # Finite formulas in the representatives of an admitted graph seed -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- Two evaluations on one test keep their paid atom domains and the same independent germs.
Source: `04-calculus.tex:95–109,223–241,927–939`. -/
structure SeedEvaluationAgreement (E out : PacketEvaluation C T) : Prop where
  domain : ∀ a : PacketAtom C, a.domain out = a.domain E
  jet : ∀ a : PacketAtom C, (a.evaluation out).jet = (a.evaluation E).jet
  germs : ∀ a : PacketAtom C, ∀ z ∈ a.domain E,
    ∃ (old : RepresentativeAt a.function (a.evaluation E).lift (T.input z))
      (new : RepresentativeAt a.function (a.evaluation out).lift (T.input z)),
      a.function.value old.representative =ᶠ[𝓝 (T.input z)] a.function.value new.representative

variable {E out : PacketEvaluation C T}

private theorem agree_atom_with_local_formula (h : SeedEvaluationAgreement E out)
    {D : Set ℂ} {f : Hilbert16.Blueprint.PacketFormula C} (V : FormulaEvaluation E f D)
    {z : ℂ} (hz : z ∈ D) (a : PacketAtom C) (ha : a ∈ f.atoms)
    {W : Set (ComplexSpace (n + k))} (openW : IsOpen W) (memW : T.input z ∈ W)
    (value : ComplexSpace (n + k) → ℂ)
    (rep : a.function.Representative)
    (tag : a.function.tag rep = (a.evaluation E).lift) (inside : W ⊆ a.function.domain rep)
    (eq : Set.EqOn value (a.function.value rep) W) :
    ∃ (U : Set (ComplexSpace (n + k))) (s : a.function.Representative),
      IsOpen U ∧ T.input z ∈ U ∧
      a.function.tag s = (a.evaluation out).lift ∧ U ⊆ a.function.domain s ∧
      Set.EqOn value (a.function.value s) U := by
  obtain ⟨old, new, same⟩ := h.germs a z (V.atom_domains a ha hz)
  have old_germ : a.function.value rep =ᶠ[𝓝 (T.input z)] a.function.value old.representative := by
    filter_upwards [openW.mem_nhds memW, (a.function.domain_open _).mem_nhds old.contains] with x hx hx'
    exact a.function.overlap rep old.representative (tag.trans old.same_lift.symm) ⟨inside hx, hx'⟩
  have g : value =ᶠ[𝓝 (T.input z)] a.function.value new.representative :=
    (Filter.eventuallyEq_of_mem (openW.mem_nhds memW) eq).trans (old_germ.trans same)
  have hits : {x | x ∈ a.function.domain new.representative ∧
      value x = a.function.value new.representative x} ∈ 𝓝 (T.input z) := by
    filter_upwards [(a.function.domain_open _).mem_nhds new.contains, g] with x hx hx'
    exact ⟨hx, hx'⟩
  obtain ⟨U, sub, openU, memU⟩ := mem_nhds_iff.mp hits
  exact ⟨U, new.representative, openU, memU, new.same_lift,
    fun _ hx => (sub hx).1, fun _ hx => (sub hx).2⟩

/-- All atoms of a finite formula can be read in a common smaller neighborhood at the
supplied evaluation. Its regularity and its exact differentiated jet function are preserved.
Source: `04-calculus.tex:95–109,223–241,407–429,1018–1030`. -/
def FormulaEvaluation.on_seed {D : Set ℂ} {f : Hilbert16.Blueprint.PacketFormula C} (V : FormulaEvaluation E f D)
    (h : SeedEvaluationAgreement E out) : FormulaEvaluation out f D where
  atom_domains := fun a ha => (h.domain a).symm ▸ V.atom_domains a ha
  jet := V.jet
  local_formula := by
    classical
    intro z hz
    obtain ⟨W, value, openW, memW, atoms, regular, read⟩ := V.local_formula z hz
    let I := {a // a ∈ f.atoms}
    let : Fintype I := f.atoms.finite_toSet.fintype
    have local_atom (i : I) : ∃ (U : Set (ComplexSpace (n + k))) (s : i.val.function.Representative),
        IsOpen U ∧ T.input z ∈ U ∧
        i.val.function.tag s = (i.val.evaluation out).lift ∧ U ⊆ i.val.function.domain s ∧
        Set.EqOn (value i.val) (i.val.function.value s) U := by
      obtain ⟨r, tag, domain, eq⟩ := atoms i.val i.property
      exact agree_atom_with_local_formula h V hz i.val i.property openW memW
        (value i.val) r tag domain eq
    choose U reps openU memU tags domains same using local_atom
    refine ⟨W ∩ ⋂ i : I, U i, value, openW.inter (isOpen_iInter_of_finite openU),
      ⟨memW, mem_iInter.mpr memU⟩, ?_, fun x hx => regular x hx.1, read⟩
    intro a ha
    let i : I := ⟨a, ha⟩
    have inRoom : ∀ x ∈ W ∩ ⋂ j : I, U j, x ∈ U i := fun _ hx => mem_iInter.mp hx.2 i
    exact ⟨reps i, tags i, fun x hx => domains i (inRoom x hx), fun x hx => same i (inRoom x hx)⟩

#print axioms SeedEvaluationAgreement
#print axioms FormulaEvaluation.on_seed

end Hilbert16.CleanRoom
